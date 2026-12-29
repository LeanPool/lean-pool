/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves53 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds53 data for the panel moves53 construction. -/
def ds53 : List Vec :=
  [(1, 23, 0), (1, 0, 23), (1, 0, 30), (1, 30, 0), (1, 36, 9), (1, 36, 44), (1, 9, 36), (1, 9,
    17), (1, 44, 36), (1, 44, 17), (1, 17, 9), (1, 17, 44), (1, 28, 40), (1, 28, 13), (1, 40,
    28), (1, 40, 25), (1, 13, 28), (1, 13, 25), (1, 25, 40), (1, 25, 13), (1, 6, 4), (1, 6, 49),
    (1, 4, 6), (1, 4, 47), (1, 49, 6), (1, 49, 47), (1, 47, 4), (1, 47, 49), (0, 1, 23), (0, 1,
    30), (1, 35, 24), (1, 3, 34), (1, 19, 3), (1, 24, 18), (1, 29, 35), (1, 34, 50), (1, 50, 19),
    (1, 18, 29), (1, 18, 24), (1, 24, 35), (1, 29, 18), (1, 35, 29), (1, 42, 39), (1, 14, 11),
    (1, 42, 14), (1, 39, 11), (1, 14, 42), (1, 11, 39), (1, 39, 42), (1, 11, 14), (1, 3, 19), (1,
    19, 50), (1, 34, 3), (1, 50, 34)]
/-- Rotation entry 0 in the panel certificates modulo 53. -/
def e53_0 : Entry := ⟨((795,0,0),(0,0,-795),(0,795,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 53. -/
def e53_1 : Entry := ⟨((0,0,-795),(-795,0,0),(0,-795,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 53. -/
def e53_2 : Entry := ⟨((530,-265,530),(-265,530,530),(530,530,-265)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 53. -/
def e53_3 : Entry := ⟨((530,-530,-265),(265,530,-530),(530,265,530)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 53. -/
def e53_4 : Entry := ⟨((265,530,530),(-530,-265,530),(530,-530,265)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 53. -/
def e53_5 : Entry := ⟨((477,636,0),(-636,477,0),(0,0,795)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 53. -/
def e53_6 : Entry := ⟨((477,0,636),(0,-795,0),(636,0,-477)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 53. -/
def e53_7 : Entry := ⟨((636,477,0),(-477,636,0),(0,0,-795)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 53. -/
def e53_8 : Entry := ⟨((795,0,0),(0,-477,-636),(0,-636,477)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 53. -/
def e53_9 : Entry := ⟨((265,-530,530),(106,-530,-583),(742,265,-106)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 53. -/
def e53_10 : Entry := ⟨((265,742,-106),(-530,265,530),(-530,106,-583)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 53. -/
def e53_11 : Entry := ⟨((530,-530,-265),(530,265,530),(265,530,-530)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 53. -/
def e53_12 : Entry := ⟨((0,-636,-477),(0,-477,636),(795,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 53. -/
def e53_13 : Entry := ⟨((106,530,-583),(-742,265,106),(265,530,530)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 53. -/
def e53_14 : Entry := ⟨((420,0,-675),(0,795,0),(675,0,420)),0,0,2⟩
/-- Rotation entry 15 in the panel certificates modulo 53. -/
def e53_15 : Entry := ⟨((675,0,-420),(0,-795,0),(-420,0,-675)),0,0,3⟩
/-- Rotation entry 16 in the panel certificates modulo 53. -/
def e53_16 : Entry := ⟨((180,120,-765),(-720,315,-120),(-285,-720,-180)),0,0,5⟩
/-- Rotation entry 17 in the panel certificates modulo 53. -/
def e53_17 : Entry := ⟨((720,-315,-120),(180,120,765),(285,720,-180)),0,0,6⟩
/-- Rotation entry 18 in the panel certificates modulo 53. -/
def e53_18 : Entry := ⟨((720,120,-315),(180,-765,120),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 19 in the panel certificates modulo 53. -/
def e53_19 : Entry := ⟨((285,180,-720),(-720,-120,-315),(-180,765,120)),0,0,8⟩
/-- Rotation entry 20 in the panel certificates modulo 53. -/
def e53_20 : Entry := ⟨((720,-120,-315),(-285,180,-720),(-180,-765,-120)),0,0,9⟩
/-- Rotation entry 21 in the panel certificates modulo 53. -/
def e53_21 : Entry := ⟨((720,-120,315),(-180,-765,120),(285,-180,-720)),0,0,10⟩
/-- Rotation entry 22 in the panel certificates modulo 53. -/
def e53_22 : Entry := ⟨((285,-720,180),(-180,120,765),(720,315,120)),0,0,11⟩
/-- Rotation entry 23 in the panel certificates modulo 53. -/
def e53_23 : Entry := ⟨((285,-720,-180),(180,-120,765),(720,315,-120)),0,0,12⟩
/-- Rotation entry 24 in the panel certificates modulo 53. -/
def e53_24 : Entry := ⟨((720,285,180),(-315,720,120),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 25 in the panel certificates modulo 53. -/
def e53_25 : Entry := ⟨((315,-120,-720),(-120,765,-180),(720,180,285)),0,0,15⟩
/-- Rotation entry 26 in the panel certificates modulo 53. -/
def e53_26 : Entry := ⟨((-315,120,-720),(-120,765,180),(720,180,-285)),0,0,16⟩
/-- Rotation entry 27 in the panel certificates modulo 53. -/
def e53_27 : Entry := ⟨((315,120,-720),(-720,180,-285),(120,765,180)),0,0,17⟩
/-- Rotation entry 28 in the panel certificates modulo 53. -/
def e53_28 : Entry := ⟨((120,765,-180),(-315,-120,-720),(720,-180,-285)),0,0,18⟩
/-- Rotation entry 29 in the panel certificates modulo 53. -/
def e53_29 : Entry := ⟨((720,-285,180),(-120,180,765),(315,720,-120)),0,0,19⟩
/-- Rotation entry 30 in the panel certificates modulo 53. -/
def e53_30 : Entry := ⟨((315,720,120),(-720,285,180),(-120,180,-765)),0,0,20⟩
/-- Rotation entry 31 in the panel certificates modulo 53. -/
def e53_31 : Entry := ⟨((765,-180,-120),(180,285,720),(120,720,-315)),0,0,21⟩
/-- Rotation entry 32 in the panel certificates modulo 53. -/
def e53_32 : Entry := ⟨((180,285,-720),(-765,180,-120),(-120,-720,-315)),0,0,22⟩
/-- Rotation entry 33 in the panel certificates modulo 53. -/
def e53_33 : Entry := ⟨((765,-120,180),(-120,315,720),(180,720,-285)),0,0,24⟩
/-- Rotation entry 34 in the panel certificates modulo 53. -/
def e53_34 : Entry := ⟨((765,120,180),(-180,720,285),(120,315,-720)),0,0,26⟩
/-- Rotation entry 35 in the panel certificates modulo 53. -/
def e53_35 : Entry := ⟨((765,180,-120),(-180,285,-720),(-120,720,315)),0,0,27⟩
/-- Rotation entry 36 in the panel certificates modulo 53. -/
def e53_36 : Entry := ⟨((180,-285,-720),(120,-720,315),(765,180,120)),0,0,28⟩
/-- Rotation entry 37 in the panel certificates modulo 53. -/
def e53_37 : Entry := ⟨((0,-675,-420),(0,420,-675),(795,0,0)),0,0,29⟩
/-- Rotation entry 38 in the panel certificates modulo 53. -/
def e53_38 : Entry := ⟨((795,0,0),(0,-675,420),(0,420,675)),0,0,30⟩
/-- Rotation entry 39 in the panel certificates modulo 53. -/
def e53_39 : Entry := ⟨((540,-180,-555),(-405,-660,-180),(420,-405,540)),0,0,31⟩
/-- Rotation entry 40 in the panel certificates modulo 53. -/
def e53_40 : Entry := ⟨((540,-555,180),(420,540,405),(405,180,-660)),0,0,34⟩
/-- Rotation entry 41 in the panel certificates modulo 53. -/
def e53_41 : Entry := ⟨((405,-180,660),(-420,540,405),(540,555,-180)),0,0,35⟩
/-- Rotation entry 42 in the panel certificates modulo 53. -/
def e53_42 : Entry := ⟨((405,-540,-420),(-180,-555,540),(-660,-180,-405)),0,0,36⟩
/-- Rotation entry 43 in the panel certificates modulo 53. -/
def e53_43 : Entry := ⟨((660,405,-180),(-180,540,555),(405,-420,540)),0,0,37⟩
/-- Rotation entry 44 in the panel certificates modulo 53. -/
def e53_44 : Entry := ⟨((405,-660,-180),(-540,-180,-555),(420,405,-540)),0,0,38⟩
/-- Rotation entry 45 in the panel certificates modulo 53. -/
def e53_45 : Entry := ⟨((405,-660,180),(420,405,540),(540,180,-555)),0,0,39⟩
/-- Rotation entry 46 in the panel certificates modulo 53. -/
def e53_46 : Entry := ⟨((420,540,-405),(-540,555,180),(405,180,660)),0,0,40⟩
/-- Rotation entry 47 in the panel certificates modulo 53. -/
def e53_47 : Entry := ⟨((540,555,180),(-420,540,-405),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 48 in the panel certificates modulo 53. -/
def e53_48 : Entry := ⟨((555,-540,-180),(-540,-420,-405),(180,405,-660)),0,0,45⟩
/-- Rotation entry 49 in the panel certificates modulo 53. -/
def e53_49 : Entry := ⟨((180,660,-405),(555,180,540),(540,-405,-420)),0,0,46⟩
/-- Rotation entry 50 in the panel certificates modulo 53. -/
def e53_50 : Entry := ⟨((540,-420,-405),(-555,-540,-180),(180,-405,660)),0,0,48⟩
/-- Rotation entry 51 in the panel certificates modulo 53. -/
def e53_51 : Entry := ⟨((540,-405,420),(180,660,405),(555,180,-540)),0,0,49⟩
/-- Rotation entry 52 in the panel certificates modulo 53. -/
def e53_52 : Entry := ⟨((180,540,-555),(405,420,540),(660,-405,-180)),0,0,51⟩
/-- Rotation entry 53 in the panel certificates modulo 53. -/
def e53_53 : Entry := ⟨((405,-540,420),(180,555,540),(660,180,-405)),0,0,53⟩
/-- Rotation entry 54 in the panel certificates modulo 53. -/
def e53_54 : Entry := ⟨((660,405,180),(180,-540,555),(405,-420,-540)),0,0,54⟩
/-- Rotation entry 55 in the panel certificates modulo 53. -/
def e53_55 : Entry := ⟨((730,-170,-265),(55,-590,530),(310,505,530)),2,0,1⟩
/-- Rotation entry 56 in the panel certificates modulo 53. -/
def e53_56 : Entry := ⟨((430,-665,-70),(-455,-230,-610),(490,370,-505)),2,0,23⟩
/-- Rotation entry 57 in the panel certificates modulo 53. -/
def e53_57 : Entry := ⟨((425,-670,-50),(-650,-425,170),(170,50,775)),2,0,33⟩
/-- Rotation entry 58 in the panel certificates modulo 53. -/
def e53_58 : Entry := ⟨((670,-215,-370),(-295,-730,-110),(310,-230,695)),2,0,43⟩
/-- Rotation entry 59 in the panel certificates modulo 53. -/
def e53_59 : Entry := ⟨((-50,-170,-775),(-670,425,-50),(425,650,-170)),2,0,47⟩
/-- Rotation entry 60 in the panel certificates modulo 53. -/
def e53_60 : Entry := ⟨((70,505,-610),(430,490,455),(665,-370,-230)),2,0,50⟩
/-- Rotation entry 61 in the panel certificates modulo 53. -/
def e53_61 : Entry := ⟨((-110,295,-730),(-370,-670,-215),(695,-310,-230)),2,0,52⟩
/-- Rotation entry 62 in the panel certificates modulo 53. -/
def e53_62 : Entry := ⟨((387,660,-216),(-684,405,12),(-120,-180,-765)),0,3,14⟩
/-- Rotation entry 63 in the panel certificates modulo 53. -/
def e53_63 : Entry := ⟨((684,285,288),(-180,720,-285),(-363,180,684)),0,3,25⟩
/-- Rotation entry 64 in the panel certificates modulo 53. -/
def e53_64 : Entry := ⟨((636,0,477),(-405,-420,540),(252,-675,-336)),0,3,32⟩
/-- Rotation entry 65 in the panel certificates modulo 53. -/
def e53_65 : Entry := ⟨((540,-180,555),(93,-720,-324),(576,285,-468)),0,3,42⟩
/-- Rotation entry 66 in the panel certificates modulo 53. -/
def e53_66 : Entry := ⟨((540,405,-420),(189,420,648),(552,-540,189)),0,3,44⟩
/-- Rotation entry 67 in the panel certificates modulo 53. -/
def e53_67 : Entry := ⟨((-265,530,-530),(-530,-530,-265),(530,-265,-530)),2,0,0⟩
/-- Rotation entry 68 in the panel certificates modulo 53. -/
def e53_68 : Entry := ⟨((530,-530,265),(-530,-583,-106),(265,-106,-742)),4,6,0⟩
/-- Rotation entry 69 in the panel certificates modulo 53. -/
def e53_69 : Entry := ⟨((-795,0,0),(0,0,-795),(0,795,0)),0,0,0⟩
/-- Rotation entry 70 in the panel certificates modulo 53. -/
def e53_70 : Entry := ⟨((0,0,-795),(795,0,0),(0,-795,0)),0,0,0⟩
/-- Rotation entry 71 in the panel certificates modulo 53. -/
def e53_71 : Entry := ⟨((-265,530,530),(530,-265,530),(-530,-530,265)),1,0,0⟩
/-- Rotation entry 72 in the panel certificates modulo 53. -/
def e53_72 : Entry := ⟨((-530,-530,-265),(-265,530,-530),(-530,265,530)),2,0,0⟩
/-- Rotation entry 73 in the panel certificates modulo 53. -/
def e53_73 : Entry := ⟨((-530,-265,530),(265,530,530),(-530,530,-265)),4,0,0⟩
/-- Rotation entry 74 in the panel certificates modulo 53. -/
def e53_74 : Entry := ⟨((-636,477,0),(477,636,0),(0,0,-795)),0,1,0⟩
/-- Rotation entry 75 in the panel certificates modulo 53. -/
def e53_75 : Entry := ⟨((-477,0,636),(0,-795,0),(-636,0,-477)),0,3,0⟩
/-- Rotation entry 76 in the panel certificates modulo 53. -/
def e53_76 : Entry := ⟨((-477,636,0),(636,477,0),(0,0,795)),0,4,0⟩
/-- Rotation entry 77 in the panel certificates modulo 53. -/
def e53_77 : Entry := ⟨((-795,0,0),(0,-477,-636),(0,-636,477)),0,5,0⟩
/-- Rotation entry 78 in the panel certificates modulo 53. -/
def e53_78 : Entry := ⟨((-265,-530,530),(-106,-530,-583),(-742,265,-106)),3,2,0⟩
/-- Rotation entry 79 in the panel certificates modulo 53. -/
def e53_79 : Entry := ⟨((-265,742,-106),(530,265,530),(530,106,-583)),3,6,0⟩
/-- Rotation entry 80 in the panel certificates modulo 53. -/
def e53_80 : Entry := ⟨((-530,-530,-265),(-530,265,530),(-265,530,-530)),2,0,0⟩
/-- Rotation entry 81 in the panel certificates modulo 53. -/
def e53_81 : Entry := ⟨((0,-636,-477),(0,-477,636),(-795,0,0)),0,6,0⟩
/-- Rotation entry 82 in the panel certificates modulo 53. -/
def e53_82 : Entry := ⟨((-106,530,-583),(742,265,106),(-265,530,530)),1,2,0⟩
/-- Rotation entry 83 in the panel certificates modulo 53. -/
def e53_83 : Entry := ⟨((-675,0,-420),(0,-795,0),(420,0,-675)),0,0,2⟩
/-- Rotation entry 84 in the panel certificates modulo 53. -/
def e53_84 : Entry := ⟨((-420,0,-675),(0,795,0),(-675,0,420)),0,0,3⟩
/-- Rotation entry 85 in the panel certificates modulo 53. -/
def e53_85 : Entry := ⟨((-285,-720,-180),(-180,-120,765),(-720,315,-120)),0,0,5⟩
/-- Rotation entry 86 in the panel certificates modulo 53. -/
def e53_86 : Entry := ⟨((-285,-720,180),(180,120,765),(-720,315,120)),0,0,6⟩
/-- Rotation entry 87 in the panel certificates modulo 53. -/
def e53_87 : Entry := ⟨((-720,-120,315),(180,-765,120),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 88 in the panel certificates modulo 53. -/
def e53_88 : Entry := ⟨((-720,-120,-315),(-285,-180,720),(180,-765,-120)),0,0,8⟩
/-- Rotation entry 89 in the panel certificates modulo 53. -/
def e53_89 : Entry := ⟨((-285,180,-720),(720,-120,-315),(180,765,120)),0,0,9⟩
/-- Rotation entry 90 in the panel certificates modulo 53. -/
def e53_90 : Entry := ⟨((-720,120,-315),(-180,-765,120),(285,-180,-720)),0,0,10⟩
/-- Rotation entry 91 in the panel certificates modulo 53. -/
def e53_91 : Entry := ⟨((-720,-315,-120),(-180,120,765),(-285,720,-180)),0,0,11⟩
/-- Rotation entry 92 in the panel certificates modulo 53. -/
def e53_92 : Entry := ⟨((-180,120,-765),(720,315,-120),(285,-720,-180)),0,0,12⟩
/-- Rotation entry 93 in the panel certificates modulo 53. -/
def e53_93 : Entry := ⟨((-315,720,120),(720,285,180),(120,180,-765)),0,0,13⟩
/-- Rotation entry 94 in the panel certificates modulo 53. -/
def e53_94 : Entry := ⟨((-720,-285,180),(120,180,765),(-315,720,-120)),0,0,14⟩
/-- Rotation entry 95 in the panel certificates modulo 53. -/
def e53_95 : Entry := ⟨((-120,765,-180),(315,-120,-720),(-720,-180,-285)),0,0,15⟩
/-- Rotation entry 96 in the panel certificates modulo 53. -/
def e53_96 : Entry := ⟨((-315,120,-720),(720,180,-285),(-120,765,180)),0,0,16⟩
/-- Rotation entry 97 in the panel certificates modulo 53. -/
def e53_97 : Entry := ⟨((315,120,-720),(120,765,180),(-720,180,-285)),0,0,17⟩
/-- Rotation entry 98 in the panel certificates modulo 53. -/
def e53_98 : Entry := ⟨((-315,-120,-720),(120,765,-180),(-720,180,285)),0,0,18⟩
/-- Rotation entry 99 in the panel certificates modulo 53. -/
def e53_99 : Entry := ⟨((-720,285,180),(315,720,120),(120,-180,765)),0,0,20⟩
/-- Rotation entry 100 in the panel certificates modulo 53. -/
def e53_100 : Entry := ⟨((-180,-285,-720),(-120,-720,315),(-765,180,120)),0,0,21⟩
/-- Rotation entry 101 in the panel certificates modulo 53. -/
def e53_101 : Entry := ⟨((-765,180,-120),(180,285,-720),(120,720,315)),0,0,22⟩
/-- Rotation entry 102 in the panel certificates modulo 53. -/
def e53_102 : Entry := ⟨((-765,120,180),(180,720,285),(-120,315,-720)),0,0,23⟩
/-- Rotation entry 103 in the panel certificates modulo 53. -/
def e53_103 : Entry := ⟨((-765,-120,180),(120,315,720),(-180,720,-285)),0,0,25⟩
/-- Rotation entry 104 in the panel certificates modulo 53. -/
def e53_104 : Entry := ⟨((-180,285,-720),(765,180,-120),(120,-720,-315)),0,0,27⟩
/-- Rotation entry 105 in the panel certificates modulo 53. -/
def e53_105 : Entry := ⟨((-765,-180,-120),(-180,285,720),(-120,720,-315)),0,0,28⟩
/-- Rotation entry 106 in the panel certificates modulo 53. -/
def e53_106 : Entry := ⟨((0,-675,-420),(0,420,-675),(-795,0,0)),0,0,29⟩
/-- Rotation entry 107 in the panel certificates modulo 53. -/
def e53_107 : Entry := ⟨((-795,0,0),(0,-675,420),(0,420,675)),0,0,30⟩
/-- Rotation entry 108 in the panel certificates modulo 53. -/
def e53_108 : Entry := ⟨((-405,-660,-180),(540,-180,-555),(-420,405,-540)),0,0,31⟩
/-- Rotation entry 109 in the panel certificates modulo 53. -/
def e53_109 : Entry := ⟨((-660,405,-180),(180,540,555),(-405,-420,540)),0,0,32⟩
/-- Rotation entry 110 in the panel certificates modulo 53. -/
def e53_110 : Entry := ⟨((-405,-540,-420),(180,-555,540),(660,-180,-405)),0,0,33⟩
/-- Rotation entry 111 in the panel certificates modulo 53. -/
def e53_111 : Entry := ⟨((-405,-180,660),(420,540,405),(-540,555,-180)),0,0,34⟩
/-- Rotation entry 112 in the panel certificates modulo 53. -/
def e53_112 : Entry := ⟨((-540,-555,180),(-420,540,405),(-405,180,-660)),0,0,35⟩
/-- Rotation entry 113 in the panel certificates modulo 53. -/
def e53_113 : Entry := ⟨((-540,-180,-555),(405,-660,-180),(-420,-405,540)),0,0,38⟩
/-- Rotation entry 114 in the panel certificates modulo 53. -/
def e53_114 : Entry := ⟨((-540,555,180),(420,540,-405),(-405,-180,-660)),0,0,40⟩
/-- Rotation entry 115 in the panel certificates modulo 53. -/
def e53_115 : Entry := ⟨((-420,540,-405),(540,555,180),(-405,180,660)),0,0,41⟩
/-- Rotation entry 116 in the panel certificates modulo 53. -/
def e53_116 : Entry := ⟨((-405,-660,180),(-420,405,540),(-540,180,-555)),0,0,42⟩
/-- Rotation entry 117 in the panel certificates modulo 53. -/
def e53_117 : Entry := ⟨((-540,-405,420),(-180,660,405),(-555,180,-540)),0,0,44⟩
/-- Rotation entry 118 in the panel certificates modulo 53. -/
def e53_118 : Entry := ⟨((-540,-420,-405),(555,-540,-180),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 119 in the panel certificates modulo 53. -/
def e53_119 : Entry := ⟨((-180,660,-405),(-555,180,540),(-540,-405,-420)),0,0,47⟩
/-- Rotation entry 120 in the panel certificates modulo 53. -/
def e53_120 : Entry := ⟨((-555,-540,-180),(540,-420,-405),(-180,405,-660)),0,0,48⟩
/-- Rotation entry 121 in the panel certificates modulo 53. -/
def e53_121 : Entry := ⟨((-660,405,180),(-180,-540,555),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 122 in the panel certificates modulo 53. -/
def e53_122 : Entry := ⟨((-405,-540,420),(-180,555,540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 123 in the panel certificates modulo 53. -/
def e53_123 : Entry := ⟨((-180,540,-555),(-405,420,540),(-660,-405,-180)),0,0,54⟩
/-- Rotation entry 124 in the panel certificates modulo 53. -/
def e53_124 : Entry := ⟨((-730,-170,-265),(-55,-590,530),(-310,505,530)),3,0,4⟩
/-- Rotation entry 125 in the panel certificates modulo 53. -/
def e53_125 : Entry := ⟨((-430,-665,-70),(455,-230,-610),(-490,370,-505)),3,0,26⟩
/-- Rotation entry 126 in the panel certificates modulo 53. -/
def e53_126 : Entry := ⟨((-425,-670,-50),(650,-425,170),(-170,50,775)),3,0,36⟩
/-- Rotation entry 127 in the panel certificates modulo 53. -/
def e53_127 : Entry := ⟨((-70,505,-610),(-430,490,455),(-665,-370,-230)),3,0,43⟩
/-- Rotation entry 128 in the panel certificates modulo 53. -/
def e53_128 : Entry := ⟨((50,-170,-775),(670,425,-50),(-425,650,-170)),3,0,46⟩
/-- Rotation entry 129 in the panel certificates modulo 53. -/
def e53_129 : Entry := ⟨((-670,-215,-370),(295,-730,-110),(-310,-230,695)),3,0,50⟩
/-- Rotation entry 130 in the panel certificates modulo 53. -/
def e53_130 : Entry := ⟨((110,295,-730),(370,-670,-215),(-695,-310,-230)),3,0,53⟩
/-- Rotation entry 131 in the panel certificates modulo 53. -/
def e53_131 : Entry := ⟨((-387,660,-216),(684,405,12),(120,-180,-765)),0,2,19⟩
/-- Rotation entry 132 in the panel certificates modulo 53. -/
def e53_132 : Entry := ⟨((-684,285,288),(180,720,-285),(363,180,684)),0,2,24⟩
/-- Rotation entry 133 in the panel certificates modulo 53. -/
def e53_133 : Entry := ⟨((-636,0,477),(405,-420,540),(-252,-675,-336)),0,2,37⟩
/-- Rotation entry 134 in the panel certificates modulo 53. -/
def e53_134 : Entry := ⟨((-540,-180,555),(-93,-720,-324),(-576,285,-468)),0,2,39⟩
/-- Rotation entry 135 in the panel certificates modulo 53. -/
def e53_135 : Entry := ⟨((-540,405,-420),(-189,420,648),(-552,-540,189)),0,2,49⟩
/-- Rotation entry 136 in the panel certificates modulo 53. -/
def e53_136 : Entry := ⟨((265,530,-530),(530,-530,-265),(-530,-265,-530)),3,0,0⟩
/-- Rotation entry 137 in the panel certificates modulo 53. -/
def e53_137 : Entry := ⟨((-530,-530,265),(530,-583,-106),(-265,-106,-742)),1,6,0⟩
/-- Rotation entry 138 in the panel certificates modulo 53. -/
def e53_138 : Entry := ⟨((530,530,-265),(265,-530,-530),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 139 in the panel certificates modulo 53. -/
def e53_139 : Entry := ⟨((-530,530,-265),(-265,-530,-530),(530,265,-530)),4,0,0⟩
/-- Rotation entry 140 in the panel certificates modulo 53. -/
def e53_140 : Entry := ⟨((265,-530,-530),(530,530,-265),(530,-265,530)),1,0,0⟩
/-- Rotation entry 141 in the panel certificates modulo 53. -/
def e53_141 : Entry := ⟨((530,265,530),(530,-530,-265),(-265,-530,530)),3,0,0⟩
/-- Rotation entry 142 in the panel certificates modulo 53. -/
def e53_142 : Entry := ⟨((0,0,795),(-636,477,0),(477,636,0)),0,1,0⟩
/-- Rotation entry 143 in the panel certificates modulo 53. -/
def e53_143 : Entry := ⟨((0,-795,0),(-477,0,636),(636,0,477)),0,3,0⟩
/-- Rotation entry 144 in the panel certificates modulo 53. -/
def e53_144 : Entry := ⟨((0,-477,636),(0,-636,-477),(795,0,0)),0,6,0⟩
/-- Rotation entry 145 in the panel certificates modulo 53. -/
def e53_145 : Entry := ⟨((-106,-742,265),(530,-265,-530),(-583,-106,-530)),2,4,0⟩
/-- Rotation entry 146 in the panel certificates modulo 53. -/
def e53_146 : Entry := ⟨((-583,-530,106),(-106,265,742),(530,-530,265)),4,2,0⟩
/-- Rotation entry 147 in the panel certificates modulo 53. -/
def e53_147 : Entry := ⟨((0,0,795),(-420,675,0),(-675,-420,0)),0,0,1⟩
/-- Rotation entry 148 in the panel certificates modulo 53. -/
def e53_148 : Entry := ⟨((0,-795,0),(-675,0,-420),(-420,0,675)),0,0,2⟩
/-- Rotation entry 149 in the panel certificates modulo 53. -/
def e53_149 : Entry := ⟨((0,-795,0),(675,0,-420),(420,0,675)),0,0,3⟩
/-- Rotation entry 150 in the panel certificates modulo 53. -/
def e53_150 : Entry := ⟨((675,-420,0),(420,675,0),(0,0,795)),0,0,4⟩
/-- Rotation entry 151 in the panel certificates modulo 53. -/
def e53_151 : Entry := ⟨((-180,-120,765),(-285,-720,-180),(720,-315,120)),0,0,5⟩
/-- Rotation entry 152 in the panel certificates modulo 53. -/
def e53_152 : Entry := ⟨((180,120,765),(-285,-720,180),(720,-315,-120)),0,0,6⟩
/-- Rotation entry 153 in the panel certificates modulo 53. -/
def e53_153 : Entry := ⟨((180,-765,120),(-720,-120,315),(285,180,720)),0,0,7⟩
/-- Rotation entry 154 in the panel certificates modulo 53. -/
def e53_154 : Entry := ⟨((-180,-765,120),(-720,120,-315),(-285,180,720)),0,0,10⟩
/-- Rotation entry 155 in the panel certificates modulo 53. -/
def e53_155 : Entry := ⟨((-180,120,765),(-720,-315,-120),(285,-720,180)),0,0,11⟩
/-- Rotation entry 156 in the panel certificates modulo 53. -/
def e53_156 : Entry := ⟨((120,180,765),(-720,-285,180),(315,-720,120)),0,0,14⟩
/-- Rotation entry 157 in the panel certificates modulo 53. -/
def e53_157 : Entry := ⟨((720,-180,-285),(315,120,720),(-120,-765,180)),0,0,18⟩
/-- Rotation entry 158 in the panel certificates modulo 53. -/
def e53_158 : Entry := ⟨((720,-285,-180),(315,720,120),(120,-180,765)),0,0,20⟩
/-- Rotation entry 159 in the panel certificates modulo 53. -/
def e53_159 : Entry := ⟨((180,285,720),(765,-180,-120),(-120,-720,315)),0,0,21⟩
/-- Rotation entry 160 in the panel certificates modulo 53. -/
def e53_160 : Entry := ⟨((-120,-720,-315),(180,285,-720),(765,-180,120)),0,0,22⟩
/-- Rotation entry 161 in the panel certificates modulo 53. -/
def e53_161 : Entry := ⟨((120,315,720),(-765,-120,180),(180,-720,285)),0,0,25⟩
/-- Rotation entry 162 in the panel certificates modulo 53. -/
def e53_162 : Entry := ⟨((120,-720,-315),(-180,285,-720),(-765,-180,120)),0,0,27⟩
/-- Rotation entry 163 in the panel certificates modulo 53. -/
def e53_163 : Entry := ⟨((-180,285,720),(-765,-180,-120),(120,-720,315)),0,0,28⟩
/-- Rotation entry 164 in the panel certificates modulo 53. -/
def e53_164 : Entry := ⟨((0,-675,420),(-795,0,0),(0,-420,-675)),0,0,30⟩
/-- Rotation entry 165 in the panel certificates modulo 53. -/
def e53_165 : Entry := ⟨((420,-405,540),(-540,180,555),(-405,-660,-180)),0,0,31⟩
/-- Rotation entry 166 in the panel certificates modulo 53. -/
def e53_166 : Entry := ⟨((660,-405,180),(405,420,-540),(180,540,555)),0,0,32⟩
/-- Rotation entry 167 in the panel certificates modulo 53. -/
def e53_167 : Entry := ⟨((180,-555,540),(-405,-540,-420),(-660,180,405)),0,0,33⟩
/-- Rotation entry 168 in the panel certificates modulo 53. -/
def e53_168 : Entry := ⟨((660,180,405),(405,-540,-420),(-180,-555,540)),0,0,36⟩
/-- Rotation entry 169 in the panel certificates modulo 53. -/
def e53_169 : Entry := ⟨((405,-180,-660),(540,555,180),(420,-540,405)),0,0,41⟩
/-- Rotation entry 170 in the panel certificates modulo 53. -/
def e53_170 : Entry := ⟨((-405,-660,180),(-420,405,540),(540,-180,555)),0,0,42⟩
/-- Rotation entry 171 in the panel certificates modulo 53. -/
def e53_171 : Entry := ⟨((555,-540,180),(-180,-405,-660),(-540,-420,405)),0,0,43⟩
/-- Rotation entry 172 in the panel certificates modulo 53. -/
def e53_172 : Entry := ⟨((555,-180,540),(540,405,-420),(180,-660,-405)),0,0,44⟩
/-- Rotation entry 173 in the panel certificates modulo 53. -/
def e53_173 : Entry := ⟨((555,180,540),(180,660,-405),(-540,405,420)),0,0,46⟩
/-- Rotation entry 174 in the panel certificates modulo 53. -/
def e53_174 : Entry := ⟨((-555,-540,180),(180,-405,-660),(540,-420,405)),0,0,50⟩
/-- Rotation entry 175 in the panel certificates modulo 53. -/
def e53_175 : Entry := ⟨((-180,-540,555),(-660,405,180),(405,420,540)),0,0,51⟩
/-- Rotation entry 176 in the panel certificates modulo 53. -/
def e53_176 : Entry := ⟨((180,-555,-540),(-660,180,-405),(-405,-540,420)),0,0,52⟩
/-- Rotation entry 177 in the panel certificates modulo 53. -/
def e53_177 : Entry := ⟨((180,-540,555),(660,405,180),(-405,420,540)),0,0,54⟩
/-- Rotation entry 178 in the panel certificates modulo 53. -/
def e53_178 : Entry := ⟨((230,215,730),(-310,-670,295),(695,-370,-110)),2,0,8⟩
/-- Rotation entry 179 in the panel certificates modulo 53. -/
def e53_179 : Entry := ⟨((-455,-50,650),(-350,-650,-295),(550,-455,350)),2,0,12⟩
/-- Rotation entry 180 in the panel certificates modulo 53. -/
def e53_180 : Entry := ⟨((-370,-490,505),(-665,430,-70),(230,455,610)),2,0,15⟩
/-- Rotation entry 181 in the panel certificates modulo 53. -/
def e53_181 : Entry := ⟨((-50,-650,455),(-455,-350,-550),(-650,295,350)),2,0,17⟩
/-- Rotation entry 182 in the panel certificates modulo 53. -/
def e53_182 : Entry := ⟨((455,230,610),(490,370,-505),(430,-665,-70)),2,0,23⟩
/-- Rotation entry 183 in the panel certificates modulo 53. -/
def e53_183 : Entry := ⟨((215,-730,-230),(670,295,-310),(370,-110,695)),2,0,24⟩
/-- Rotation entry 184 in the panel certificates modulo 53. -/
def e53_184 : Entry := ⟨((-185,-770,-70),(-770,190,-55),(70,55,-790)),2,0,37⟩
/-- Rotation entry 185 in the panel certificates modulo 53. -/
def e53_185 : Entry := ⟨((215,-670,370),(-730,-295,-110),(230,-310,-695)),2,0,40⟩
/-- Rotation entry 186 in the panel certificates modulo 53. -/
def e53_186 : Entry := ⟨((670,-425,50),(-50,-170,-775),(-425,-650,170)),2,0,47⟩
/-- Rotation entry 187 in the panel certificates modulo 53. -/
def e53_187 : Entry := ⟨((530,-530,265),(-310,55,730),(505,590,170)),4,0,16⟩
/-- Rotation entry 188 in the panel certificates modulo 53. -/
def e53_188 : Entry := ⟨((230,-455,610),(665,430,70),(-370,490,505)),4,0,17⟩
/-- Rotation entry 189 in the panel certificates modulo 53. -/
def e53_189 : Entry := ⟨((350,-455,550),(295,650,350),(650,-50,-455)),4,0,24⟩
/-- Rotation entry 190 in the panel certificates modulo 53. -/
def e53_190 : Entry := ⟨((610,-505,-70),(-455,-490,-430),(230,370,-665)),4,0,37⟩
/-- Rotation entry 191 in the panel certificates modulo 53. -/
def e53_191 : Entry := ⟨((490,-430,455),(370,665,230),(505,-70,-610)),4,0,40⟩
/-- Rotation entry 192 in the panel certificates modulo 53. -/
def e53_192 : Entry := ⟨((665,-230,370),(-70,610,505),(-430,-455,490)),4,0,47⟩
/-- Rotation entry 193 in the panel certificates modulo 53. -/
def e53_193 : Entry := ⟨((180,-765,-120),(747,204,-180),(204,-72,765)),0,4,8⟩
/-- Rotation entry 194 in the panel certificates modulo 53. -/
def e53_194 : Entry := ⟨((27,-336,-720),(-720,-315,120),(336,-648,315)),0,4,12⟩
/-- Rotation entry 195 in the panel certificates modulo 53. -/
def e53_195 : Entry := ⟨((765,-120,-180),(216,387,660),(-12,-684,405)),0,4,23⟩
/-- Rotation entry 196 in the panel certificates modulo 53. -/
def e53_196 : Entry := ⟨((636,0,-477),(0,795,0),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 197 in the panel certificates modulo 53. -/
def e53_197 : Entry := ⟨((636,477,0),(0,0,795),(477,-636,0)),0,4,0⟩
/-- Rotation entry 198 in the panel certificates modulo 53. -/
def e53_198 : Entry := ⟨((720,180,-285),(-315,120,-720),(120,-765,-180)),0,0,16⟩
/-- Rotation entry 199 in the panel certificates modulo 53. -/
def e53_199 : Entry := ⟨((765,-120,-180),(180,720,285),(-120,315,-720)),0,0,23⟩
/-- Rotation entry 200 in the panel certificates modulo 53. -/
def e53_200 : Entry := ⟨((-120,-315,-720),(-765,-120,180),(180,-720,285)),0,0,25⟩
/-- Rotation entry 201 in the panel certificates modulo 53. -/
def e53_201 : Entry := ⟨((405,-660,180),(420,405,540),(-540,-180,555)),0,0,39⟩
/-- Rotation entry 202 in the panel certificates modulo 53. -/
def e53_202 : Entry := ⟨((540,-405,-420),(180,660,-405),(-555,-180,-540)),0,0,46⟩
/-- Rotation entry 203 in the panel certificates modulo 53. -/
def e53_203 : Entry := ⟨((55,-530,590),(730,265,170),(310,-530,-505)),2,0,3⟩
/-- Rotation entry 204 in the panel certificates modulo 53. -/
def e53_204 : Entry := ⟨((265,-530,530),(-170,505,590),(730,310,-55)),2,0,5⟩
/-- Rotation entry 205 in the panel certificates modulo 53. -/
def e53_205 : Entry := ⟨((-310,-670,295),(-695,370,110),(230,215,730)),2,0,8⟩
/-- Rotation entry 206 in the panel certificates modulo 53. -/
def e53_206 : Entry := ⟨((665,-370,-230),(70,505,-610),(-430,-490,-455)),2,0,50⟩
/-- Rotation entry 207 in the panel certificates modulo 53. -/
def e53_207 : Entry := ⟨((-265,-530,-530),(-170,590,-505),(730,-55,-310)),4,0,8⟩
/-- Rotation entry 208 in the panel certificates modulo 53. -/
def e53_208 : Entry := ⟨((310,-295,-670),(230,730,-215),(695,-110,370)),4,0,12⟩
/-- Rotation entry 209 in the panel certificates modulo 53. -/
def e53_209 : Entry := ⟨((665,430,70),(-230,455,-610),(370,-490,-505)),4,0,17⟩
/-- Rotation entry 210 in the panel certificates modulo 53. -/
def e53_210 : Entry := ⟨((670,-310,-295),(-215,230,-730),(370,695,110)),4,0,28⟩
/-- Rotation entry 211 in the panel certificates modulo 53. -/
def e53_211 : Entry := ⟨((670,50,425),(-425,170,650),(-50,-775,170)),4,0,43⟩
/-- Rotation entry 212 in the panel certificates modulo 53. -/
def e53_212 : Entry := ⟨((790,-55,-70),(-55,190,-770),(-70,-770,-185)),4,0,50⟩
/-- Rotation entry 213 in the panel certificates modulo 53. -/
def e53_213 : Entry := ⟨((-69,-792,0),(0,0,-795),(-792,69,0)),0,1,1⟩
/-- Rotation entry 214 in the panel certificates modulo 53. -/
def e53_214 : Entry := ⟨((675,0,-420),(-252,-636,-405),(336,-477,540)),0,1,3⟩
/-- Rotation entry 215 in the panel certificates modulo 53. -/
def e53_215 : Entry := ⟨((720,-315,120),(-27,-336,-720),(336,648,-315)),0,1,5⟩
/-- Rotation entry 216 in the panel certificates modulo 53. -/
def e53_216 : Entry := ⟨((-315,-120,720),(528,504,315),(504,-603,120)),0,1,17⟩
/-- Rotation entry 217 in the panel certificates modulo 53. -/
def e53_217 : Entry := ⟨((-363,-684,180),(-180,285,720),(684,-288,285)),0,1,28⟩
/-- Rotation entry 218 in the panel certificates modulo 53. -/
def e53_218 : Entry := ⟨((432,-99,-660),(-660,-180,-405),(99,-768,180)),0,1,36⟩
/-- Rotation entry 219 in the panel certificates modulo 53. -/
def e53_219 : Entry := ⟨((180,-660,405),(-99,-432,-660),(768,99,-180)),0,1,47⟩
/-- Rotation entry 220 in the panel certificates modulo 53. -/
def e53_220 : Entry := ⟨((660,405,180),(216,-12,-765),(387,-684,120)),0,1,54⟩
/-- Rotation entry 221 in the panel certificates modulo 53. -/
def e53_221 : Entry := ⟨((-120,-720,315),(-180,-285,-720),(765,-180,-120)),0,0,21⟩
/-- Rotation entry 222 in the panel certificates modulo 53. -/
def e53_222 : Entry := ⟨((405,-540,-420),(660,180,405),(180,555,-540)),0,0,36⟩
/-- Rotation entry 223 in the panel certificates modulo 53. -/
def e53_223 : Entry := ⟨((-310,-730,55),(-505,170,-590),(530,-265,-530)),2,0,13⟩
/-- Rotation entry 224 in the panel certificates modulo 53. -/
def e53_224 : Entry := ⟨((-350,-455,-550),(-650,-50,455),(295,-650,350)),2,0,26⟩
/-- Rotation entry 225 in the panel certificates modulo 53. -/
def e53_225 : Entry := ⟨((670,-215,-370),(310,-230,695),(-295,-730,-110)),2,0,43⟩
/-- Rotation entry 226 in the panel certificates modulo 53. -/
def e53_226 : Entry := ⟨((650,-350,295),(455,550,-350),(50,-455,-650)),4,0,13⟩
/-- Rotation entry 227 in the panel certificates modulo 53. -/
def e53_227 : Entry := ⟨((670,-295,-310),(370,110,695),(-215,-730,230)),4,0,26⟩
/-- Rotation entry 228 in the panel certificates modulo 53. -/
def e53_228 : Entry := ⟨((336,-540,-477),(-252,405,-636),(-675,-420,0)),0,2,1⟩
/-- Rotation entry 229 in the panel certificates modulo 53. -/
def e53_229 : Entry := ⟨((747,-180,-204),(204,765,72),(-180,120,-765)),0,2,12⟩
/-- Rotation entry 230 in the panel certificates modulo 53. -/
def e53_230 : Entry := ⟨((720,180,285),(-324,555,468),(-93,-540,576)),0,2,15⟩
/-- Rotation entry 231 in the panel certificates modulo 53. -/
def e53_231 : Entry := ⟨((741,-288,0),(288,741,0),(0,0,795)),0,4,1⟩
/-- Rotation entry 232 in the panel certificates modulo 53. -/
def e53_232 : Entry := ⟨((252,-636,405),(-675,0,420),(-336,-477,-540)),0,4,3⟩
/-- Rotation entry 233 in the panel certificates modulo 53. -/
def e53_233 : Entry := ⟨((-285,-720,-180),(-576,93,540),(468,-324,555)),0,4,5⟩
/-- Rotation entry 234 in the panel certificates modulo 53. -/
def e53_234 : Entry := ⟨((315,-120,-720),(-504,-603,-120),(528,-504,315)),0,4,15⟩
/-- Rotation entry 235 in the panel certificates modulo 53. -/
def e53_235 : Entry := ⟨((-405,-252,636),(540,336,477),(420,-675,0)),0,6,1⟩
/-- Rotation entry 236 in the panel certificates modulo 53. -/
def e53_236 : Entry := ⟨((405,-636,-252),(540,477,-336),(-420,0,-675)),0,6,3⟩
/-- Rotation entry 237 in the panel certificates modulo 53. -/
def e53_237 : Entry := ⟨((-120,-504,-603),(-315,-528,504),(720,-315,120)),0,6,5⟩
/-- Rotation entry 238 in the panel certificates modulo 53. -/
def e53_238 : Entry := ⟨((285,-684,-288),(-720,-180,-285),(180,363,-684)),0,6,15⟩
/-- Rotation entry 239 in the panel certificates modulo 53. -/
def e53_239 : Entry := ⟨((-350,-650,-295),(-694,233,310),(167,-394,670)),2,1,12⟩
/-- Rotation entry 240 in the panel certificates modulo 53. -/
def e53_240 : Entry := ⟨((650,26,457),(-50,793,26),(455,50,-650)),2,6,12⟩
/-- Rotation entry 241 in the panel certificates modulo 53. -/
def e53_241 : Entry := ⟨((120,-720,315),(180,-285,-720),(-765,-180,-120)),0,0,28⟩
/-- Rotation entry 242 in the panel certificates modulo 53. -/
def e53_242 : Entry := ⟨((-530,-265,530),(-106,742,265),(583,-106,530)),4,1,0⟩
/-- Rotation entry 243 in the panel certificates modulo 53. -/
def e53_243 : Entry := ⟨((350,-650,295),(-455,50,650),(-550,-455,-350)),4,0,6⟩
/-- Rotation entry 244 in the panel certificates modulo 53. -/
def e53_244 : Entry := ⟨((-50,-775,170),(425,-170,-650),(-670,-50,-425)),4,0,43⟩
/-- Rotation entry 245 in the panel certificates modulo 53. -/
def e53_245 : Entry := ⟨((-27,-336,720),(-720,315,120),(336,648,315)),0,1,6⟩
/-- Rotation entry 246 in the panel certificates modulo 53. -/
def e53_246 : Entry := ⟨((747,180,-204),(-180,-120,-765),(204,-765,72)),0,2,6⟩
/-- Rotation entry 247 in the panel certificates modulo 53. -/
def e53_247 : Entry := ⟨((576,-93,540),(285,720,-180),(-468,324,555)),0,4,6⟩
/-- Rotation entry 248 in the panel certificates modulo 53. -/
def e53_248 : Entry := ⟨((-660,-387,216),(-180,-120,-765),(405,-684,12)),0,6,6⟩
/-- Rotation entry 249 in the panel certificates modulo 53. -/
def e53_249 : Entry := ⟨((720,120,315),(120,603,-504),(-315,504,528)),0,6,8⟩
/-- Rotation entry 250 in the panel certificates modulo 53. -/
def e53_250 : Entry := ⟨((550,-350,455),(350,-295,-650),(455,650,-50)),2,0,7⟩
/-- Rotation entry 251 in the panel certificates modulo 53. -/
def e53_251 : Entry := ⟨((-50,-455,650),(650,350,295),(455,-550,-350)),2,0,19⟩
/-- Rotation entry 252 in the panel certificates modulo 53. -/
def e53_252 : Entry := ⟨((455,-430,490),(610,70,-505),(-230,-665,-370)),2,0,36⟩
/-- Rotation entry 253 in the panel certificates modulo 53. -/
def e53_253 : Entry := ⟨((350,-650,295),(550,455,350),(455,-50,-650)),4,0,6⟩
/-- Rotation entry 254 in the panel certificates modulo 53. -/
def e53_254 : Entry := ⟨((70,-430,665),(-610,-455,-230),(-505,490,370)),4,0,7⟩
/-- Rotation entry 255 in the panel certificates modulo 53. -/
def e53_255 : Entry := ⟨((310,-730,-55),(530,265,-530),(505,170,590)),4,0,19⟩
/-- Rotation entry 256 in the panel certificates modulo 53. -/
def e53_256 : Entry := ⟨((370,-670,215),(695,310,-230),(-110,-295,-730)),4,0,36⟩
/-- Rotation entry 257 in the panel certificates modulo 53. -/
def e53_257 : Entry := ⟨((-455,-490,-430),(-610,505,70),(-230,-370,665)),4,0,37⟩
/-- Rotation entry 258 in the panel certificates modulo 53. -/
def e53_258 : Entry := ⟨((684,12,405),(-120,765,180),(387,216,-660)),0,1,16⟩
/-- Rotation entry 259 in the panel certificates modulo 53. -/
def e53_259 : Entry := ⟨((-252,-336,675),(405,540,420),(636,-477,0)),0,1,33⟩
/-- Rotation entry 260 in the panel certificates modulo 53. -/
def e53_260 : Entry := ⟨((315,-120,720),(648,-315,-336),(-336,-720,27)),0,2,16⟩
/-- Rotation entry 261 in the panel certificates modulo 53. -/
def e53_261 : Entry := ⟨((72,-540,-579),(-180,555,-540),(-771,-180,72)),0,2,33⟩
/-- Rotation entry 262 in the panel certificates modulo 53. -/
def e53_262 : Entry := ⟨((315,-120,720),(-528,504,315),(-504,-603,120)),0,4,16⟩
/-- Rotation entry 263 in the panel certificates modulo 53. -/
def e53_263 : Entry := ⟨((432,99,660),(660,-180,-405),(-99,-768,180)),0,4,33⟩
/-- Rotation entry 264 in the panel certificates modulo 53. -/
def e53_264 : Entry := ⟨((120,-765,-180),(-765,-72,-204),(-180,-204,747)),0,6,16⟩
/-- Rotation entry 265 in the panel certificates modulo 53. -/
def e53_265 : Entry := ⟨((730,-55,-310),(110,778,121),(295,-154,722)),4,6,8⟩
/-- Rotation entry 266 in the panel certificates modulo 53. -/
def e53_266 : Entry := ⟨((370,89,698),(230,730,-215),(665,-302,-314)),4,6,12⟩
/-- Rotation entry 267 in the panel certificates modulo 53. -/
def e53_267 : Entry := ⟨((-505,-218,574),(-310,-551,-482),(530,-530,265)),4,6,23⟩
/-- Rotation entry 268 in the panel certificates modulo 53. -/
def e53_268 : Entry := ⟨((-265,-530,-530),(-530,530,-265),(-530,-265,530)),4,0,0⟩
/-- Rotation entry 269 in the panel certificates modulo 53. -/
def e53_269 : Entry := ⟨((120,-315,-720),(765,-120,180),(-180,-720,285)),0,0,24⟩
/-- Rotation entry 270 in the panel certificates modulo 53. -/
def e53_270 : Entry := ⟨((-490,-505,370),(-455,610,230),(-430,-70,-665)),2,0,28⟩
/-- Rotation entry 271 in the panel certificates modulo 53. -/
def e53_271 : Entry := ⟨((-675,-420,0),(-252,405,-636),(336,-540,-477)),0,2,1⟩
/-- Rotation entry 272 in the panel certificates modulo 53. -/
def e53_272 : Entry := ⟨((-720,-180,-285),(-315,120,720),(120,-765,180)),0,0,15⟩
/-- Rotation entry 273 in the panel certificates modulo 53. -/
def e53_273 : Entry := ⟨((-555,-180,540),(-540,405,-420),(-180,-660,-405)),0,0,49⟩
/-- Rotation entry 274 in the panel certificates modulo 53. -/
def e53_274 : Entry := ⟨((-530,265,530),(-530,-530,-265),(265,-530,530)),2,0,0⟩
/-- Rotation entry 275 in the panel certificates modulo 53. -/
def e53_275 : Entry := ⟨((0,0,795),(636,477,0),(-477,636,0)),0,4,0⟩
/-- Rotation entry 276 in the panel certificates modulo 53. -/
def e53_276 : Entry := ⟨((0,-477,636),(0,-636,-477),(-795,0,0)),0,6,0⟩
/-- Rotation entry 277 in the panel certificates modulo 53. -/
def e53_277 : Entry := ⟨((180,120,765),(720,-315,-120),(-285,-720,180)),0,0,6⟩
/-- Rotation entry 278 in the panel certificates modulo 53. -/
def e53_278 : Entry := ⟨((180,-765,120),(720,120,-315),(285,180,720)),0,0,7⟩
/-- Rotation entry 279 in the panel certificates modulo 53. -/
def e53_279 : Entry := ⟨((720,-285,180),(120,-180,-765),(315,720,-120)),0,0,19⟩
/-- Rotation entry 280 in the panel certificates modulo 53. -/
def e53_280 : Entry := ⟨((775,-50,170),(170,425,-650),(-50,670,425)),2,0,41⟩
/-- Rotation entry 281 in the panel certificates modulo 53. -/
def e53_281 : Entry := ⟨((55,190,770),(790,55,-70),(70,-770,185)),2,0,45⟩
/-- Rotation entry 282 in the panel certificates modulo 53. -/
def e53_282 : Entry := ⟨((790,70,-55),(-55,770,190),(70,-185,770)),2,0,46⟩
/-- Rotation entry 283 in the panel certificates modulo 53. -/
def e53_283 : Entry := ⟨((55,-790,-70),(-770,-70,185),(-190,55,-770)),4,0,41⟩
/-- Rotation entry 284 in the panel certificates modulo 53. -/
def e53_284 : Entry := ⟨((-295,-110,730),(-310,-695,-230),(670,-370,215)),4,0,46⟩
/-- Rotation entry 285 in the panel certificates modulo 53. -/
def e53_285 : Entry := ⟨((-720,-315,120),(27,-336,-720),(336,-648,315)),0,4,12⟩
/-- Rotation entry 286 in the panel certificates modulo 53. -/
def e53_286 : Entry := ⟨((-72,-579,540),(180,-540,-555),(-771,-72,-180)),0,4,37⟩
/-- Rotation entry 287 in the panel certificates modulo 53. -/
def e53_287 : Entry := ⟨((324,93,720),(-468,-576,285),(555,-540,-180)),0,4,45⟩
/-- Rotation entry 288 in the panel certificates modulo 53. -/
def e53_288 : Entry := ⟨((-540,-579,72),(-555,540,180),(-180,72,-771)),0,6,45⟩
/-- Rotation entry 289 in the panel certificates modulo 53. -/
def e53_289 : Entry := ⟨((-675,-420,0),(-420,675,0),(0,0,795)),0,0,1⟩
/-- Rotation entry 290 in the panel certificates modulo 53. -/
def e53_290 : Entry := ⟨((-285,-180,720),(-720,-120,-315),(-180,765,120)),0,0,8⟩
/-- Rotation entry 291 in the panel certificates modulo 53. -/
def e53_291 : Entry := ⟨((285,-180,720),(720,-120,-315),(180,765,120)),0,0,9⟩
/-- Rotation entry 292 in the panel certificates modulo 53. -/
def e53_292 : Entry := ⟨((-120,315,720),(765,-120,180),(-180,-720,285)),0,0,24⟩
/-- Rotation entry 293 in the panel certificates modulo 53. -/
def e53_293 : Entry := ⟨((0,-675,420),(795,0,0),(0,-420,-675)),0,0,30⟩
/-- Rotation entry 294 in the panel certificates modulo 53. -/
def e53_294 : Entry := ⟨((-660,-405,180),(-405,420,-540),(-180,540,555)),0,0,37⟩
/-- Rotation entry 295 in the panel certificates modulo 53. -/
def e53_295 : Entry := ⟨((-55,310,730),(-530,530,-265),(-590,-505,170)),4,0,23⟩
/-- Rotation entry 296 in the panel certificates modulo 53. -/
def e53_296 : Entry := ⟨((315,-528,504),(120,-504,-603),(720,315,-120)),0,6,12⟩
/-- Rotation entry 297 in the panel certificates modulo 53. -/
def e53_297 : Entry := ⟨((-120,180,765),(720,-285,180),(-315,-720,120)),0,0,19⟩
/-- Rotation entry 298 in the panel certificates modulo 53. -/
def e53_298 : Entry := ⟨((-660,180,405),(-405,-540,-420),(180,-555,540)),0,0,33⟩
/-- Rotation entry 299 in the panel certificates modulo 53. -/
def e53_299 : Entry := ⟨((-420,-405,540),(540,180,555),(405,-660,-180)),0,0,38⟩
/-- Rotation entry 300 in the panel certificates modulo 53. -/
def e53_300 : Entry := ⟨((-110,-370,695),(730,215,230),(295,-670,-310)),4,0,18⟩
/-- Rotation entry 301 in the panel certificates modulo 53. -/
def e53_301 : Entry := ⟨((370,110,695),(215,730,-230),(670,-295,-310)),4,0,26⟩
/-- Rotation entry 302 in the panel certificates modulo 53. -/
def e53_302 : Entry := ⟨((505,-610,-70),(-370,-230,-665),(-490,-455,430)),4,0,31⟩
/-- Rotation entry 303 in the panel certificates modulo 53. -/
def e53_303 : Entry := ⟨((55,-790,-70),(-770,-70,185),(190,-55,770)),4,0,41⟩
/-- Rotation entry 304 in the panel certificates modulo 53. -/
def e53_304 : Entry := ⟨((-288,-285,684),(-285,720,180),(684,180,363)),0,3,12⟩
/-- Rotation entry 305 in the panel certificates modulo 53. -/
def e53_305 : Entry := ⟨((-336,-720,-27),(-648,315,-336),(315,-120,-720)),0,3,15⟩
/-- Rotation entry 306 in the panel certificates modulo 53. -/
def e53_306 : Entry := ⟨((-720,-180,285),(-93,-540,-576),(324,-555,468)),0,3,16⟩
/-- Rotation entry 307 in the panel certificates modulo 53. -/
def e53_307 : Entry := ⟨((-636,-405,-252),(-477,540,336),(0,-420,675)),0,3,29⟩
/-- Rotation entry 308 in the panel certificates modulo 53. -/
def e53_308 : Entry := ⟨((-315,-528,504),(-120,-504,-603),(-720,315,-120)),0,6,5⟩
/-- Rotation entry 309 in the panel certificates modulo 53. -/
def e53_309 : Entry := ⟨((0,-741,288),(-795,0,0),(0,-288,-741)),0,6,29⟩
/-- Rotation entry 310 in the panel certificates modulo 53. -/
def e53_310 : Entry := ⟨((743,-170,226),(274,590,-457),(70,-505,-610)),4,3,45⟩
/-- Rotation entry 311 in the panel certificates modulo 53. -/
def e53_311 : Entry := ⟨((583,-530,106),(106,265,742),(-530,-530,265)),1,3,0⟩
/-- Rotation entry 312 in the panel certificates modulo 53. -/
def e53_312 : Entry := ⟨((-720,-285,-180),(-315,720,120),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 313 in the panel certificates modulo 53. -/
def e53_313 : Entry := ⟨((110,-370,695),(-730,215,230),(-295,-670,-310)),1,0,15⟩
/-- Rotation entry 314 in the panel certificates modulo 53. -/
def e53_314 : Entry := ⟨((-230,-455,610),(-665,430,70),(370,490,505)),1,0,16⟩
/-- Rotation entry 315 in the panel certificates modulo 53. -/
def e53_315 : Entry := ⟨((-650,-350,295),(-455,550,-350),(-50,-455,-650)),1,0,20⟩
/-- Rotation entry 316 in the panel certificates modulo 53. -/
def e53_316 : Entry := ⟨((-370,110,695),(-215,730,-230),(-670,-295,-310)),1,0,23⟩
/-- Rotation entry 317 in the panel certificates modulo 53. -/
def e53_317 : Entry := ⟨((55,310,730),(530,530,-265),(590,-505,170)),1,0,26⟩
/-- Rotation entry 318 in the panel certificates modulo 53. -/
def e53_318 : Entry := ⟨((-505,-610,-70),(370,-230,-665),(490,-455,430)),1,0,38⟩
/-- Rotation entry 319 in the panel certificates modulo 53. -/
def e53_319 : Entry := ⟨((-55,-790,-70),(770,-70,185),(-190,-55,770)),1,0,40⟩
/-- Rotation entry 320 in the panel certificates modulo 53. -/
def e53_320 : Entry := ⟨((-490,-430,455),(-370,665,230),(-505,-70,-610)),1,0,41⟩
/-- Rotation entry 321 in the panel certificates modulo 53. -/
def e53_321 : Entry := ⟨((-665,-230,370),(70,610,505),(430,-455,490)),1,0,46⟩
/-- Rotation entry 322 in the panel certificates modulo 53. -/
def e53_322 : Entry := ⟨((295,-110,730),(310,-695,-230),(-670,-370,215)),1,0,47⟩
/-- Rotation entry 323 in the panel certificates modulo 53. -/
def e53_323 : Entry := ⟨((288,-285,684),(285,720,180),(-684,180,363)),0,2,5⟩
/-- Rotation entry 324 in the panel certificates modulo 53. -/
def e53_324 : Entry := ⟨((720,-180,285),(93,-540,-576),(-324,-555,468)),0,2,17⟩
/-- Rotation entry 325 in the panel certificates modulo 53. -/
def e53_325 : Entry := ⟨((336,-720,-27),(648,315,-336),(-315,-120,-720)),0,2,18⟩
/-- Rotation entry 326 in the panel certificates modulo 53. -/
def e53_326 : Entry := ⟨((636,-405,-252),(477,540,336),(0,-420,675)),0,2,29⟩
/-- Rotation entry 327 in the panel certificates modulo 53. -/
def e53_327 : Entry := ⟨((-120,-765,-180),(765,-72,-204),(180,-204,747)),0,6,17⟩
/-- Rotation entry 328 in the panel certificates modulo 53. -/
def e53_328 : Entry := ⟨((540,-579,72),(555,540,180),(180,72,-771)),0,6,48⟩
/-- Rotation entry 329 in the panel certificates modulo 53. -/
def e53_329 : Entry := ⟨((-743,-170,226),(-274,590,-457),(-70,-505,-610)),1,2,48⟩
/-- Rotation entry 330 in the panel certificates modulo 53. -/
def e53_330 : Entry := ⟨((0,-795,0),(477,0,636),(-636,0,477)),0,2,0⟩
/-- Rotation entry 331 in the panel certificates modulo 53. -/
def e53_331 : Entry := ⟨((180,-120,765),(285,-720,-180),(-720,-315,120)),0,0,12⟩
/-- Rotation entry 332 in the panel certificates modulo 53. -/
def e53_332 : Entry := ⟨((-720,-285,180),(-120,-180,-765),(-315,720,-120)),0,0,14⟩
/-- Rotation entry 333 in the panel certificates modulo 53. -/
def e53_333 : Entry := ⟨((-180,-555,540),(405,-540,-420),(660,180,405)),0,0,36⟩
/-- Rotation entry 334 in the panel certificates modulo 53. -/
def e53_334 : Entry := ⟨((-670,-295,-310),(-370,110,695),(215,-730,230)),1,0,23⟩
/-- Rotation entry 335 in the panel certificates modulo 53. -/
def e53_335 : Entry := ⟨((-55,-790,-70),(770,-70,185),(190,55,-770)),1,0,40⟩
/-- Rotation entry 336 in the panel certificates modulo 53. -/
def e53_336 : Entry := ⟨((106,-742,265),(-530,-265,-530),(583,-106,-530)),3,1,0⟩
/-- Rotation entry 337 in the panel certificates modulo 53. -/
def e53_337 : Entry := ⟨((0,0,795),(420,675,0),(675,-420,0)),0,0,4⟩
/-- Rotation entry 338 in the panel certificates modulo 53. -/
def e53_338 : Entry := ⟨((-720,-120,-315),(285,180,-720),(180,-765,-120)),0,0,8⟩
/-- Rotation entry 339 in the panel certificates modulo 53. -/
def e53_339 : Entry := ⟨((-350,-455,550),(-295,650,350),(-650,-50,-455)),1,0,25⟩
/-- Rotation entry 340 in the panel certificates modulo 53. -/
def e53_340 : Entry := ⟨((455,-50,650),(350,-650,-295),(-550,-455,350)),3,0,5⟩
/-- Rotation entry 341 in the panel certificates modulo 53. -/
def e53_341 : Entry := ⟨((310,-670,295),(695,370,110),(-230,215,730)),3,0,9⟩
/-- Rotation entry 342 in the panel certificates modulo 53. -/
def e53_342 : Entry := ⟨((50,-650,455),(455,-350,-550),(650,295,350)),3,0,16⟩
/-- Rotation entry 343 in the panel certificates modulo 53. -/
def e53_343 : Entry := ⟨((370,-490,505),(665,430,-70),(-230,455,610)),3,0,18⟩
/-- Rotation entry 344 in the panel certificates modulo 53. -/
def e53_344 : Entry := ⟨((310,-730,55),(505,170,-590),(-530,-265,-530)),3,0,20⟩
/-- Rotation entry 345 in the panel certificates modulo 53. -/
def e53_345 : Entry := ⟨((350,-455,-550),(650,-50,455),(-295,-650,350)),3,0,23⟩
/-- Rotation entry 346 in the panel certificates modulo 53. -/
def e53_346 : Entry := ⟨((-215,-730,-230),(-670,295,-310),(-370,-110,695)),3,0,25⟩
/-- Rotation entry 347 in the panel certificates modulo 53. -/
def e53_347 : Entry := ⟨((-455,230,610),(-490,370,-505),(-430,-665,-70)),3,0,26⟩
/-- Rotation entry 348 in the panel certificates modulo 53. -/
def e53_348 : Entry := ⟨((185,-770,-70),(770,190,-55),(-70,55,-790)),3,0,32⟩
/-- Rotation entry 349 in the panel certificates modulo 53. -/
def e53_349 : Entry := ⟨((-775,-50,170),(-170,425,-650),(50,670,425)),3,0,40⟩
/-- Rotation entry 350 in the panel certificates modulo 53. -/
def e53_350 : Entry := ⟨((-215,-670,370),(730,-295,-110),(-230,-310,-695)),3,0,41⟩
/-- Rotation entry 351 in the panel certificates modulo 53. -/
def e53_351 : Entry := ⟨((-670,-425,50),(50,-170,-775),(425,-650,170)),3,0,46⟩
/-- Rotation entry 352 in the panel certificates modulo 53. -/
def e53_352 : Entry := ⟨((-790,70,-55),(55,770,190),(-70,-185,770)),3,0,47⟩
/-- Rotation entry 353 in the panel certificates modulo 53. -/
def e53_353 : Entry := ⟨((-55,190,770),(-790,55,-70),(-70,-770,185)),3,0,48⟩
/-- Rotation entry 354 in the panel certificates modulo 53. -/
def e53_354 : Entry := ⟨((720,-315,120),(-27,-336,-720),(-336,-648,315)),0,1,5⟩
/-- Rotation entry 355 in the panel certificates modulo 53. -/
def e53_355 : Entry := ⟨((-180,-765,-120),(-747,204,-180),(-204,-72,765)),0,1,9⟩
/-- Rotation entry 356 in the panel certificates modulo 53. -/
def e53_356 : Entry := ⟨((-765,-120,-180),(-216,387,660),(12,-684,405)),0,1,26⟩
/-- Rotation entry 357 in the panel certificates modulo 53. -/
def e53_357 : Entry := ⟨((72,-579,540),(-180,-540,-555),(771,-72,-180)),0,1,32⟩
/-- Rotation entry 358 in the panel certificates modulo 53. -/
def e53_358 : Entry := ⟨((-324,93,720),(468,-576,285),(-555,-540,-180)),0,1,48⟩
/-- Rotation entry 359 in the panel certificates modulo 53. -/
def e53_359 : Entry := ⟨((-285,-684,-288),(720,-180,-285),(-180,363,-684)),0,6,18⟩
/-- Rotation entry 360 in the panel certificates modulo 53. -/
def e53_360 : Entry := ⟨((-370,89,698),(-230,730,-215),(-665,-302,-314)),1,6,5⟩
/-- Rotation entry 361 in the panel certificates modulo 53. -/
def e53_361 : Entry := ⟨((-730,-55,-310),(-110,778,121),(-295,-154,722)),1,6,9⟩
/-- Rotation entry 362 in the panel certificates modulo 53. -/
def e53_362 : Entry := ⟨((505,-218,574),(310,-551,-482),(-530,-530,265)),1,6,26⟩
/-- Rotation entry 363 in the panel certificates modulo 53. -/
def e53_363 : Entry := ⟨((-180,-765,120),(720,-120,315),(-285,180,720)),0,0,10⟩
/-- Rotation entry 364 in the panel certificates modulo 53. -/
def e53_364 : Entry := ⟨((-720,180,-285),(315,120,-720),(-120,-765,-180)),0,0,17⟩
/-- Rotation entry 365 in the panel certificates modulo 53. -/
def e53_365 : Entry := ⟨((-765,-120,-180),(-180,720,285),(120,315,-720)),0,0,26⟩
/-- Rotation entry 366 in the panel certificates modulo 53. -/
def e53_366 : Entry := ⟨((-405,-540,-420),(-660,180,405),(-180,555,-540)),0,0,33⟩
/-- Rotation entry 367 in the panel certificates modulo 53. -/
def e53_367 : Entry := ⟨((-405,-180,-660),(-540,555,180),(-420,-540,405)),0,0,40⟩
/-- Rotation entry 368 in the panel certificates modulo 53. -/
def e53_368 : Entry := ⟨((-540,-405,-420),(-180,660,-405),(555,-180,-540)),0,0,47⟩
/-- Rotation entry 369 in the panel certificates modulo 53. -/
def e53_369 : Entry := ⟨((-55,-530,590),(-730,265,170),(-310,-530,-505)),3,0,2⟩
/-- Rotation entry 370 in the panel certificates modulo 53. -/
def e53_370 : Entry := ⟨((-741,-288,0),(-288,741,0),(0,0,795)),0,1,4⟩
/-- Rotation entry 371 in the panel certificates modulo 53. -/
def e53_371 : Entry := ⟨((-27,-336,-720),(720,-315,120),(-336,-648,315)),0,1,5⟩
/-- Rotation entry 372 in the panel certificates modulo 53. -/
def e53_372 : Entry := ⟨((675,-420,0),(252,405,-636),(-336,-540,-477)),0,3,4⟩
/-- Rotation entry 373 in the panel certificates modulo 53. -/
def e53_373 : Entry := ⟨((-747,-180,-204),(-204,765,72),(180,120,-765)),0,3,5⟩
/-- Rotation entry 374 in the panel certificates modulo 53. -/
def e53_374 : Entry := ⟨((69,-792,0),(0,0,-795),(792,69,0)),0,4,4⟩
/-- Rotation entry 375 in the panel certificates modulo 53. -/
def e53_375 : Entry := ⟨((252,-336,675),(-405,540,420),(-636,-477,0)),0,4,36⟩
/-- Rotation entry 376 in the panel certificates modulo 53. -/
def e53_376 : Entry := ⟨((405,-252,636),(-540,336,477),(-420,-675,0)),0,6,4⟩
/-- Rotation entry 377 in the panel certificates modulo 53. -/
def e53_377 : Entry := ⟨((-650,26,457),(50,793,26),(-455,50,-650)),3,6,5⟩
/-- Rotation entry 378 in the panel certificates modulo 53. -/
def e53_378 : Entry := ⟨((-265,-530,530),(170,505,590),(-730,310,-55)),3,0,12⟩
/-- Rotation entry 379 in the panel certificates modulo 53. -/
def e53_379 : Entry := ⟨((490,-505,370),(455,610,230),(430,-70,-665)),3,0,21⟩
/-- Rotation entry 380 in the panel certificates modulo 53. -/
def e53_380 : Entry := ⟨((530,-265,530),(106,742,265),(-583,-106,530)),1,4,0⟩
/-- Rotation entry 381 in the panel certificates modulo 53. -/
def e53_381 : Entry := ⟨((-70,-430,665),(610,-455,-230),(505,490,370)),1,0,10⟩
/-- Rotation entry 382 in the panel certificates modulo 53. -/
def e53_382 : Entry := ⟨((-350,-650,295),(-550,455,350),(-455,-50,-650)),1,0,11⟩
/-- Rotation entry 383 in the panel certificates modulo 53. -/
def e53_383 : Entry := ⟨((-310,-730,-55),(-530,265,-530),(-505,170,590)),1,0,14⟩
/-- Rotation entry 384 in the panel certificates modulo 53. -/
def e53_384 : Entry := ⟨((-530,-530,265),(310,55,730),(-505,590,170)),1,0,17⟩
/-- Rotation entry 385 in the panel certificates modulo 53. -/
def e53_385 : Entry := ⟨((455,-490,-430),(610,505,70),(230,-370,665)),1,0,32⟩
/-- Rotation entry 386 in the panel certificates modulo 53. -/
def e53_386 : Entry := ⟨((-370,-670,215),(-695,310,-230),(110,-295,-730)),1,0,33⟩
/-- Rotation entry 387 in the panel certificates modulo 53. -/
def e53_387 : Entry := ⟨((50,-775,170),(-425,-170,-650),(670,-50,-425)),1,0,50⟩
/-- Rotation entry 388 in the panel certificates modulo 53. -/
def e53_388 : Entry := ⟨((-550,-350,455),(-350,-295,-650),(-455,650,-50)),3,0,10⟩
/-- Rotation entry 389 in the panel certificates modulo 53. -/
def e53_389 : Entry := ⟨((50,-455,650),(-650,350,295),(-455,-550,-350)),3,0,14⟩
/-- Rotation entry 390 in the panel certificates modulo 53. -/
def e53_390 : Entry := ⟨((-455,-430,490),(-610,70,-505),(230,-665,-370)),3,0,33⟩
/-- Rotation entry 391 in the panel certificates modulo 53. -/
def e53_391 : Entry := ⟨((-576,-93,540),(-285,720,-180),(468,324,555)),0,1,11⟩
/-- Rotation entry 392 in the panel certificates modulo 53. -/
def e53_392 : Entry := ⟨((-432,99,660),(-660,-180,-405),(99,-768,180)),0,1,36⟩
/-- Rotation entry 393 in the panel certificates modulo 53. -/
def e53_393 : Entry := ⟨((-336,-540,-477),(252,405,-636),(675,-420,0)),0,3,4⟩
/-- Rotation entry 394 in the panel certificates modulo 53. -/
def e53_394 : Entry := ⟨((-747,180,-204),(180,-120,-765),(-204,-765,72)),0,3,11⟩
/-- Rotation entry 395 in the panel certificates modulo 53. -/
def e53_395 : Entry := ⟨((-315,-120,720),(-648,-315,-336),(336,-720,27)),0,3,17⟩
/-- Rotation entry 396 in the panel certificates modulo 53. -/
def e53_396 : Entry := ⟨((-72,-540,-579),(180,555,-540),(771,-180,72)),0,3,36⟩
/-- Rotation entry 397 in the panel certificates modulo 53. -/
def e53_397 : Entry := ⟨((27,-336,720),(720,315,120),(-336,648,315)),0,4,11⟩
/-- Rotation entry 398 in the panel certificates modulo 53. -/
def e53_398 : Entry := ⟨((-684,12,405),(120,765,180),(-387,216,-660)),0,4,17⟩
/-- Rotation entry 399 in the panel certificates modulo 53. -/
def e53_399 : Entry := ⟨((660,-387,216),(180,-120,-765),(-405,-684,12)),0,6,11⟩
/-- Rotation entry 400 in the panel certificates modulo 53. -/
def e53_400 : Entry := ⟨((-180,120,765),(285,-720,180),(-720,-315,-120)),0,0,11⟩
/-- Rotation entry 401 in the panel certificates modulo 53. -/
def e53_401 : Entry := ⟨((-310,-295,-670),(-230,730,-215),(-695,-110,370)),1,0,5⟩
/-- Rotation entry 402 in the panel certificates modulo 53. -/
def e53_402 : Entry := ⟨((-610,-505,-70),(455,-490,-430),(-230,370,-665)),1,0,32⟩
/-- Rotation entry 403 in the panel certificates modulo 53. -/
def e53_403 : Entry := ⟨((-720,120,315),(-120,603,-504),(315,504,528)),0,6,9⟩
/-- Rotation entry 404 in the panel certificates modulo 53. -/
def e53_404 : Entry := ⟨((265,-530,-530),(170,590,-505),(-730,-55,-310)),1,0,9⟩
/-- Rotation entry 405 in the panel certificates modulo 53. -/
def e53_405 : Entry := ⟨((-350,-650,295),(455,50,650),(550,-455,-350)),1,0,11⟩
/-- Rotation entry 406 in the panel certificates modulo 53. -/
def e53_406 : Entry := ⟨((-636,477,0),(0,0,795),(-477,-636,0)),0,1,0⟩
/-- Rotation entry 407 in the panel certificates modulo 53. -/
def e53_407 : Entry := ⟨((-230,215,730),(310,-670,295),(-695,-370,-110)),3,0,9⟩
/-- Rotation entry 408 in the panel certificates modulo 53. -/
def e53_408 : Entry := ⟨((-180,-555,-540),(660,180,-405),(405,-540,420)),0,0,53⟩
/-- Rotation entry 409 in the panel certificates modulo 53. -/
def e53_409 : Entry := ⟨((-670,-310,-295),(215,230,-730),(-370,695,110)),1,0,21⟩
/-- Rotation entry 410 in the panel certificates modulo 53. -/
def e53_410 : Entry := ⟨((-670,50,425),(425,170,650),(50,-775,170)),1,0,50⟩
/-- Rotation entry 411 in the panel certificates modulo 53. -/
def e53_411 : Entry := ⟨((-670,-215,-370),(-310,-230,695),(295,-730,-110)),3,0,50⟩
/-- Rotation entry 412 in the panel certificates modulo 53. -/
def e53_412 : Entry := ⟨((-252,-636,405),(675,0,420),(336,-477,-540)),0,1,2⟩
/-- Rotation entry 413 in the panel certificates modulo 53. -/
def e53_413 : Entry := ⟨((285,-720,-180),(576,93,540),(-468,-324,555)),0,1,12⟩
/-- Rotation entry 414 in the panel certificates modulo 53. -/
def e53_414 : Entry := ⟨((-315,-120,-720),(504,-603,-120),(-528,-504,315)),0,1,18⟩
/-- Rotation entry 415 in the panel certificates modulo 53. -/
def e53_415 : Entry := ⟨((-720,180,285),(324,555,468),(93,-540,576)),0,3,18⟩
/-- Rotation entry 416 in the panel certificates modulo 53. -/
def e53_416 : Entry := ⟨((-675,0,-420),(252,-636,-405),(-336,-477,540)),0,4,2⟩
/-- Rotation entry 417 in the panel certificates modulo 53. -/
def e53_417 : Entry := ⟨((-720,-315,120),(27,-336,-720),(-336,648,-315)),0,4,12⟩
/-- Rotation entry 418 in the panel certificates modulo 53. -/
def e53_418 : Entry := ⟨((363,-684,180),(180,285,720),(-684,-288,285)),0,4,21⟩
/-- Rotation entry 419 in the panel certificates modulo 53. -/
def e53_419 : Entry := ⟨((-405,-636,-252),(-540,477,-336),(420,0,-675)),0,6,2⟩
/-- Rotation entry 420 in the panel certificates modulo 53. -/
def e53_420 : Entry := ⟨((120,-504,-603),(315,-528,504),(-720,-315,120)),0,6,12⟩
/-- Rotation entry 421 in the panel certificates modulo 53. -/
def e53_421 : Entry := ⟨((350,-650,-295),(694,233,310),(-167,-394,670)),3,4,5⟩
/-- Rotation entry 422 in the panel certificates modulo 53. -/
def e53_422 : Entry := ⟨((-636,0,-477),(0,795,0),(477,0,-636)),0,3,0⟩
/-- Rotation entry 423 in the panel certificates modulo 53. -/
def e53_423 : Entry := ⟨((-665,430,70),(230,455,-610),(-370,-490,-505)),1,0,16⟩
/-- Rotation entry 424 in the panel certificates modulo 53. -/
def e53_424 : Entry := ⟨((-790,-55,-70),(55,190,-770),(70,-770,-185)),1,0,43⟩
/-- Rotation entry 425 in the panel certificates modulo 53. -/
def e53_425 : Entry := ⟨((-665,-370,-230),(-70,505,-610),(430,-490,-455)),3,0,43⟩
/-- Rotation entry 426 in the panel certificates modulo 53. -/
def e53_426 : Entry := ⟨((-432,-99,-660),(660,-180,-405),(-99,-768,180)),0,4,33⟩
/-- Rotation entry 427 in the panel certificates modulo 53. -/
def e53_427 : Entry := ⟨((-180,-660,405),(99,-432,-660),(-768,99,-180)),0,4,46⟩
/-- Rotation entry 428 in the panel certificates modulo 53. -/
def e53_428 : Entry := ⟨((-660,405,180),(-216,-12,-765),(-387,-684,120)),0,4,51⟩
/-- Rotation entry 429 in the panel certificates modulo 53. -/
def e53_429 : Entry := ⟨((-555,180,540),(-180,660,-405),(540,405,420)),0,0,47⟩
/-- Rotation entry 430 in the panel certificates modulo 53. -/
def e53_430 : Entry := ⟨((-530,106,583),(-530,265,-530),(265,742,106)),1,5,0⟩
/-- Rotation entry 431 in the panel certificates modulo 53. -/
def e53_431 : Entry := ⟨((530,106,583),(530,265,-530),(-265,742,106)),4,5,0⟩
/-- Rotation entry 432 in the panel certificates modulo 53. -/
def e53_432 : Entry := ⟨((-420,675,0),(-675,-420,0),(0,0,-795)),0,0,1⟩
/-- Rotation entry 433 in the panel certificates modulo 53. -/
def e53_433 : Entry := ⟨((0,795,0),(420,0,-675),(-675,0,-420)),0,0,2⟩
/-- Rotation entry 434 in the panel certificates modulo 53. -/
def e53_434 : Entry := ⟨((0,795,0),(-420,0,-675),(675,0,-420)),0,0,3⟩
/-- Rotation entry 435 in the panel certificates modulo 53. -/
def e53_435 : Entry := ⟨((420,675,0),(675,-420,0),(0,0,-795)),0,0,4⟩
/-- Rotation entry 436 in the panel certificates modulo 53. -/
def e53_436 : Entry := ⟨((720,315,-120),(-180,120,-765),(-285,720,180)),0,0,12⟩
/-- Rotation entry 437 in the panel certificates modulo 53. -/
def e53_437 : Entry := ⟨((-315,720,120),(-720,-285,-180),(120,180,-765)),0,0,13⟩
/-- Rotation entry 438 in the panel certificates modulo 53. -/
def e53_438 : Entry := ⟨((-315,120,720),(-720,-180,-285),(-120,765,-180)),0,0,15⟩
/-- Rotation entry 439 in the panel certificates modulo 53. -/
def e53_439 : Entry := ⟨((-120,765,180),(-315,120,-720),(-720,-180,285)),0,0,16⟩
/-- Rotation entry 440 in the panel certificates modulo 53. -/
def e53_440 : Entry := ⟨((120,765,180),(315,120,-720),(720,-180,285)),0,0,17⟩
/-- Rotation entry 441 in the panel certificates modulo 53. -/
def e53_441 : Entry := ⟨((315,120,720),(720,-180,-285),(120,765,-180)),0,0,18⟩
/-- Rotation entry 442 in the panel certificates modulo 53. -/
def e53_442 : Entry := ⟨((315,720,120),(720,-285,-180),(-120,180,-765)),0,0,20⟩
/-- Rotation entry 443 in the panel certificates modulo 53. -/
def e53_443 : Entry := ⟨((180,720,285),(765,-120,-180),(120,-315,720)),0,0,23⟩
/-- Rotation entry 444 in the panel certificates modulo 53. -/
def e53_444 : Entry := ⟨((-180,720,285),(-765,-120,-180),(-120,-315,720)),0,0,26⟩
/-- Rotation entry 445 in the panel certificates modulo 53. -/
def e53_445 : Entry := ⟨((-540,180,555),(420,-405,540),(405,660,180)),0,0,31⟩
/-- Rotation entry 446 in the panel certificates modulo 53. -/
def e53_446 : Entry := ⟨((420,540,405),(540,-555,180),(-405,-180,660)),0,0,34⟩
/-- Rotation entry 447 in the panel certificates modulo 53. -/
def e53_447 : Entry := ⟨((-420,540,405),(-540,-555,180),(405,-180,660)),0,0,35⟩
/-- Rotation entry 448 in the panel certificates modulo 53. -/
def e53_448 : Entry := ⟨((540,180,555),(-420,-405,540),(-405,660,180)),0,0,38⟩
/-- Rotation entry 449 in the panel certificates modulo 53. -/
def e53_449 : Entry := ⟨((420,405,540),(405,-660,180),(-540,-180,555)),0,0,39⟩
/-- Rotation entry 450 in the panel certificates modulo 53. -/
def e53_450 : Entry := ⟨((-540,555,180),(-405,-180,-660),(420,540,-405)),0,0,40⟩
/-- Rotation entry 451 in the panel certificates modulo 53. -/
def e53_451 : Entry := ⟨((540,555,180),(405,-180,-660),(-420,540,-405)),0,0,41⟩
/-- Rotation entry 452 in the panel certificates modulo 53. -/
def e53_452 : Entry := ⟨((-420,405,540),(-405,-660,180),(540,-180,555)),0,0,42⟩
/-- Rotation entry 453 in the panel certificates modulo 53. -/
def e53_453 : Entry := ⟨((-180,660,405),(-540,-405,420),(555,-180,540)),0,0,44⟩
/-- Rotation entry 454 in the panel certificates modulo 53. -/
def e53_454 : Entry := ⟨((555,540,-180),(180,-405,-660),(540,-420,405)),0,0,50⟩
/-- Rotation entry 455 in the panel certificates modulo 53. -/
def e53_455 : Entry := ⟨((405,420,540),(180,540,-555),(-660,405,180)),0,0,51⟩
/-- Rotation entry 456 in the panel certificates modulo 53. -/
def e53_456 : Entry := ⟨((-180,555,540),(-405,-540,420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 457 in the panel certificates modulo 53. -/
def e53_457 : Entry := ⟨((180,555,540),(405,-540,420),(-660,-180,405)),0,0,53⟩
/-- Rotation entry 458 in the panel certificates modulo 53. -/
def e53_458 : Entry := ⟨((-405,420,540),(-180,540,-555),(660,405,180)),0,0,54⟩
/-- Rotation entry 459 in the panel certificates modulo 53. -/
def e53_459 : Entry := ⟨((-230,-215,730),(-310,-670,-295),(-695,370,-110)),1,0,7⟩
/-- Rotation entry 460 in the panel certificates modulo 53. -/
def e53_460 : Entry := ⟨((505,490,370),(70,430,-665),(610,-455,-230)),1,0,10⟩
/-- Rotation entry 461 in the panel certificates modulo 53. -/
def e53_461 : Entry := ⟨((-295,350,650),(350,-550,455),(650,455,50)),1,0,22⟩
/-- Rotation entry 462 in the panel certificates modulo 53. -/
def e53_462 : Entry := ⟨((650,170,425),(425,50,-670),(170,-775,50)),1,0,37⟩
/-- Rotation entry 463 in the panel certificates modulo 53. -/
def e53_463 : Entry := ⟨((70,505,610),(-665,370,-230),(430,490,-455)),1,0,48⟩
/-- Rotation entry 464 in the panel certificates modulo 53. -/
def e53_464 : Entry := ⟨((-70,185,770),(790,70,55),(55,-770,190)),1,0,49⟩
/-- Rotation entry 465 in the panel certificates modulo 53. -/
def e53_465 : Entry := ⟨((-505,490,370),(-70,430,-665),(-610,-455,-230)),4,0,7⟩
/-- Rotation entry 466 in the panel certificates modulo 53. -/
def e53_466 : Entry := ⟨((695,370,-110),(230,-215,730),(-310,670,295)),4,0,10⟩
/-- Rotation entry 467 in the panel certificates modulo 53. -/
def e53_467 : Entry := ⟨((430,-70,665),(490,-505,-370),(-455,-610,230)),4,0,22⟩
/-- Rotation entry 468 in the panel certificates modulo 53. -/
def e53_468 : Entry := ⟨((-70,505,610),(665,370,-230),(-430,490,-455)),4,0,45⟩
/-- Rotation entry 469 in the panel certificates modulo 53. -/
def e53_469 : Entry := ⟨((-425,650,170),(-670,-425,-50),(50,-170,775)),4,0,49⟩
/-- Rotation entry 470 in the panel certificates modulo 53. -/
def e53_470 : Entry := ⟨((795,0,0),(0,-741,288),(0,288,741)),0,6,29⟩
/-- Rotation entry 471 in the panel certificates modulo 53. -/
def e53_471 : Entry := ⟨((-765,-12,216),(120,-684,387),(180,405,660)),0,6,43⟩
/-- Rotation entry 472 in the panel certificates modulo 53. -/
def e53_472 : Entry := ⟨((555,540,180),(540,-579,72),(-180,-72,771)),0,6,48⟩
/-- Rotation entry 473 in the panel certificates modulo 53. -/
def e53_473 : Entry := ⟨((765,-120,180),(120,-315,-720),(180,720,-285)),0,0,24⟩
/-- Rotation entry 474 in the panel certificates modulo 53. -/
def e53_474 : Entry := ⟨((730,310,55),(-170,505,-590),(-265,530,530)),1,0,6⟩
/-- Rotation entry 475 in the panel certificates modulo 53. -/
def e53_475 : Entry := ⟨((-430,-70,665),(-490,-505,-370),(455,-610,230)),1,0,27⟩
/-- Rotation entry 476 in the panel certificates modulo 53. -/
def e53_476 : Entry := ⟨((770,-70,185),(-55,-790,-70),(-190,-55,770)),1,0,40⟩
/-- Rotation entry 477 in the panel certificates modulo 53. -/
def e53_477 : Entry := ⟨((-370,665,230),(490,430,-455),(505,70,610)),1,0,41⟩
/-- Rotation entry 478 in the panel certificates modulo 53. -/
def e53_478 : Entry := ⟨((-295,-730,110),(310,-230,-695),(670,-215,370)),1,0,45⟩
/-- Rotation entry 479 in the panel certificates modulo 53. -/
def e53_479 : Entry := ⟨((55,-770,190),(790,70,55),(-70,185,770)),1,0,49⟩
/-- Rotation entry 480 in the panel certificates modulo 53. -/
def e53_480 : Entry := ⟨((425,170,650),(-670,50,425),(-50,775,-170)),1,0,50⟩
/-- Rotation entry 481 in the panel certificates modulo 53. -/
def e53_481 : Entry := ⟨((-455,430,490),(-230,-665,370),(610,70,505)),1,0,53⟩
/-- Rotation entry 482 in the panel certificates modulo 53. -/
def e53_482 : Entry := ⟨((0,-795,0),(741,0,-288),(288,0,741)),0,3,2⟩
/-- Rotation entry 483 in the panel certificates modulo 53. -/
def e53_483 : Entry := ⟨((0,-420,675),(477,-540,-336),(636,405,252)),0,3,29⟩
/-- Rotation entry 484 in the panel certificates modulo 53. -/
def e53_484 : Entry := ⟨((-189,540,552),(-420,405,-540),(-648,-420,189)),0,3,31⟩
/-- Rotation entry 485 in the panel certificates modulo 53. -/
def e53_485 : Entry := ⟨((-93,-720,324),(-540,-180,-555),(-576,285,468)),0,3,38⟩
/-- Rotation entry 486 in the panel certificates modulo 53. -/
def e53_486 : Entry := ⟨((-215,370,670),(-446,505,-422),(622,490,-71)),1,3,39⟩
/-- Rotation entry 487 in the panel certificates modulo 53. -/
def e53_487 : Entry := ⟨((-180,720,285),(765,120,180),(-120,-315,720)),0,0,26⟩
/-- Rotation entry 488 in the panel certificates modulo 53. -/
def e53_488 : Entry := ⟨((265,-170,730),(530,-505,-310),(-530,-590,55)),1,0,30⟩
/-- Rotation entry 489 in the panel certificates modulo 53. -/
def e53_489 : Entry := ⟨((-505,-530,310),(590,-530,55),(170,265,730)),4,0,2⟩
/-- Rotation entry 490 in the panel certificates modulo 53. -/
def e53_490 : Entry := ⟨((-370,505,490),(665,70,430),(-230,-610,455)),4,0,14⟩
/-- Rotation entry 491 in the panel certificates modulo 53. -/
def e53_491 : Entry := ⟨((-265,-170,730),(-530,-505,-310),(530,-590,55)),4,0,30⟩
/-- Rotation entry 492 in the panel certificates modulo 53. -/
def e53_492 : Entry := ⟨((370,665,230),(-490,430,-455),(-505,70,610)),4,0,40⟩
/-- Rotation entry 493 in the panel certificates modulo 53. -/
def e53_493 : Entry := ⟨((295,-730,110),(-310,-230,-695),(-670,-215,370)),4,0,48⟩
/-- Rotation entry 494 in the panel certificates modulo 53. -/
def e53_494 : Entry := ⟨((-603,-120,504),(-504,315,-528),(-120,-720,-315)),0,3,22⟩
/-- Rotation entry 495 in the panel certificates modulo 53. -/
def e53_495 : Entry := ⟨((216,-660,387),(-12,-405,-684),(765,180,-120)),0,3,27⟩
/-- Rotation entry 496 in the panel certificates modulo 53. -/
def e53_496 : Entry := ⟨((387,120,684),(216,-765,12),(660,180,-405)),0,3,53⟩
/-- Rotation entry 497 in the panel certificates modulo 53. -/
def e53_497 : Entry := ⟨((170,-505,590),(730,310,55),(265,-530,-530)),1,0,6⟩
/-- Rotation entry 498 in the panel certificates modulo 53. -/
def e53_498 : Entry := ⟨((-695,-110,370),(230,-730,215),(310,295,670)),1,0,5⟩
/-- Rotation entry 499 in the panel certificates modulo 53. -/
def e53_499 : Entry := ⟨((-610,230,455),(-70,665,-430),(505,370,490)),1,0,12⟩
/-- Rotation entry 500 in the panel certificates modulo 53. -/
def e53_500 : Entry := ⟨((370,505,490),(-665,70,430),(230,-610,455)),1,0,19⟩
/-- Rotation entry 501 in the panel certificates modulo 53. -/
def e53_501 : Entry := ⟨((190,-770,55),(-55,-70,-790),(-770,-185,70)),1,0,31⟩
/-- Rotation entry 502 in the panel certificates modulo 53. -/
def e53_502 : Entry := ⟨((-190,-770,55),(55,-70,-790),(770,-185,70)),4,0,38⟩
/-- Rotation entry 503 in the panel certificates modulo 53. -/
def e53_503 : Entry := ⟨((648,-315,336),(-336,-720,-27),(-315,120,720)),0,3,15⟩
/-- Rotation entry 504 in the panel certificates modulo 53. -/
def e53_504 : Entry := ⟨((324,555,468),(-720,180,285),(93,-540,576)),0,3,18⟩
/-- Rotation entry 505 in the panel certificates modulo 53. -/
def e53_505 : Entry := ⟨((540,420,405),(477,0,-636),(336,-675,252)),0,3,45⟩
/-- Rotation entry 506 in the panel certificates modulo 53. -/
def e53_506 : Entry := ⟨((-720,315,-120),(180,120,-765),(285,720,180)),0,0,5⟩
/-- Rotation entry 507 in the panel certificates modulo 53. -/
def e53_507 : Entry := ⟨((-555,540,-180),(-180,-405,-660),(-540,-420,405)),0,0,43⟩
/-- Rotation entry 508 in the panel certificates modulo 53. -/
def e53_508 : Entry := ⟨((180,660,405),(540,-405,420),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 509 in the panel certificates modulo 53. -/
def e53_509 : Entry := ⟨((-695,370,-110),(-230,-215,730),(310,670,295)),1,0,7⟩
/-- Rotation entry 510 in the panel certificates modulo 53. -/
def e53_510 : Entry := ⟨((425,650,170),(670,-425,-50),(-50,-170,775)),1,0,44⟩
/-- Rotation entry 511 in the panel certificates modulo 53. -/
def e53_511 : Entry := ⟨((230,-215,730),(310,-670,-295),(695,370,-110)),4,0,10⟩
/-- Rotation entry 512 in the panel certificates modulo 53. -/
def e53_512 : Entry := ⟨((295,350,650),(-350,-550,455),(-650,455,50)),4,0,27⟩
/-- Rotation entry 513 in the panel certificates modulo 53. -/
def e53_513 : Entry := ⟨((-650,170,425),(-425,50,-670),(-170,-775,50)),4,0,32⟩
/-- Rotation entry 514 in the panel certificates modulo 53. -/
def e53_514 : Entry := ⟨((70,185,770),(-790,70,55),(-55,-770,190)),4,0,44⟩
/-- Rotation entry 515 in the panel certificates modulo 53. -/
def e53_515 : Entry := ⟨((-795,0,0),(0,-741,288),(0,288,741)),0,6,29⟩
/-- Rotation entry 516 in the panel certificates modulo 53. -/
def e53_516 : Entry := ⟨((-555,540,180),(-540,-579,72),(180,-72,771)),0,6,45⟩
/-- Rotation entry 517 in the panel certificates modulo 53. -/
def e53_517 : Entry := ⟨((765,-12,216),(-120,-684,387),(-180,405,660)),0,6,50⟩
/-- Rotation entry 518 in the panel certificates modulo 53. -/
def e53_518 : Entry := ⟨((-765,-120,180),(-120,-315,-720),(-180,720,-285)),0,0,25⟩
/-- Rotation entry 519 in the panel certificates modulo 53. -/
def e53_519 : Entry := ⟨((505,-530,310),(-590,-530,55),(-170,265,730)),1,0,3⟩
/-- Rotation entry 520 in the panel certificates modulo 53. -/
def e53_520 : Entry := ⟨((-770,-70,185),(55,-790,-70),(190,-55,770)),4,0,41⟩
/-- Rotation entry 521 in the panel certificates modulo 53. -/
def e53_521 : Entry := ⟨((455,430,490),(230,-665,370),(-610,70,505)),4,0,52⟩
/-- Rotation entry 522 in the panel certificates modulo 53. -/
def e53_522 : Entry := ⟨((0,-795,0),(-741,0,-288),(-288,0,741)),0,2,3⟩
/-- Rotation entry 523 in the panel certificates modulo 53. -/
def e53_523 : Entry := ⟨((-216,-660,387),(12,-405,-684),(-765,180,-120)),0,2,22⟩
/-- Rotation entry 524 in the panel certificates modulo 53. -/
def e53_524 : Entry := ⟨((603,-120,504),(504,315,-528),(120,-720,-315)),0,2,27⟩
/-- Rotation entry 525 in the panel certificates modulo 53. -/
def e53_525 : Entry := ⟨((0,-420,675),(-477,-540,-336),(-636,405,252)),0,2,29⟩
/-- Rotation entry 526 in the panel certificates modulo 53. -/
def e53_526 : Entry := ⟨((93,-720,324),(540,-180,-555),(576,285,468)),0,2,31⟩
/-- Rotation entry 527 in the panel certificates modulo 53. -/
def e53_527 : Entry := ⟨((189,540,552),(420,405,-540),(648,-420,189)),0,2,38⟩
/-- Rotation entry 528 in the panel certificates modulo 53. -/
def e53_528 : Entry := ⟨((-387,120,684),(-216,-765,12),(-660,180,-405)),0,2,52⟩
/-- Rotation entry 529 in the panel certificates modulo 53. -/
def e53_529 : Entry := ⟨((-170,-505,590),(-730,310,55),(-265,-530,-530)),4,0,11⟩
/-- Rotation entry 530 in the panel certificates modulo 53. -/
def e53_530 : Entry := ⟨((610,230,455),(70,665,-430),(-505,370,490)),4,0,5⟩
/-- Rotation entry 531 in the panel certificates modulo 53. -/
def e53_531 : Entry := ⟨((695,-110,370),(-230,-730,215),(-310,295,670)),4,0,12⟩
/-- Rotation entry 532 in the panel certificates modulo 53. -/
def e53_532 : Entry := ⟨((-730,310,55),(170,505,-590),(265,530,530)),4,0,11⟩
/-- Rotation entry 533 in the panel certificates modulo 53. -/
def e53_533 : Entry := ⟨((-425,170,650),(670,50,425),(50,775,-170)),4,0,43⟩
/-- Rotation entry 534 in the panel certificates modulo 53. -/
def e53_534 : Entry := ⟨((-55,-770,190),(-790,70,55),(70,185,770)),4,0,44⟩
/-- Rotation entry 535 in the panel certificates modulo 53. -/
def e53_535 : Entry := ⟨((215,370,670),(446,505,-422),(-622,490,-71)),4,2,42⟩
/-- Rotation entry 536 in the panel certificates modulo 53. -/
def e53_536 : Entry := ⟨((-324,555,468),(720,180,285),(-93,-540,576)),0,2,15⟩
/-- Rotation entry 537 in the panel certificates modulo 53. -/
def e53_537 : Entry := ⟨((-648,-315,336),(336,-720,-27),(315,120,720)),0,2,18⟩
/-- Rotation entry 538 in the panel certificates modulo 53. -/
def e53_538 : Entry := ⟨((-540,420,405),(-477,0,-636),(-336,-675,252)),0,2,48⟩
/-- Rotation entry 539 in the panel certificates modulo 53. -/
def e53_539 : Entry := ⟨((530,530,265),(-265,-106,742),(530,-583,106)),2,5,0⟩
/-- Rotation entry 540 in the panel certificates modulo 53. -/
def e53_540 : Entry := ⟨((583,-106,-530),(-530,-265,-530),(106,-742,265)),3,1,0⟩
/-- Rotation entry 541 in the panel certificates modulo 53. -/
def e53_541 : Entry := ⟨((530,265,-530),(530,106,583),(265,-742,-106)),4,5,0⟩
/-- Rotation entry 542 in the panel certificates modulo 53. -/
def e53_542 : Entry := ⟨((-530,265,-530),(-530,106,583),(-265,-742,-106)),1,5,0⟩
/-- Rotation entry 543 in the panel certificates modulo 53. -/
def e53_543 : Entry := ⟨((-583,-106,-530),(530,-265,-530),(-106,-742,265)),2,4,0⟩
/-- Rotation entry 544 in the panel certificates modulo 53. -/
def e53_544 : Entry := ⟨((-530,530,265),(265,-106,742),(-530,-583,106)),3,5,0⟩
/-- Rotation entry 545 in the panel certificates modulo 53. -/
def e53_545 : Entry := ⟨((-93,-720,-324),(540,180,-555),(576,-285,468)),0,2,39⟩
/-- Rotation entry 546 in the panel certificates modulo 53. -/
def e53_546 : Entry := ⟨((720,-180,285),(324,555,-468),(-93,540,576)),0,2,17⟩
/-- Rotation entry 547 in the panel certificates modulo 53. -/
def e53_547 : Entry := ⟨((765,180,120),(-72,-204,765),(204,-747,-180)),0,4,28⟩
/-- Rotation entry 548 in the panel certificates modulo 53. -/
def e53_548 : Entry := ⟨((-120,-765,-180),(-180,204,-747),(-765,72,204)),0,6,17⟩
/-- Rotation entry 549 in the panel certificates modulo 53. -/
def e53_549 : Entry := ⟨((70,-505,-610),(-430,490,-455),(-665,-370,230)),4,0,45⟩
/-- Rotation entry 550 in the panel certificates modulo 53. -/
def e53_550 : Entry := ⟨((477,0,636),(540,420,-405),(336,-675,-252)),0,2,43⟩
/-- Rotation entry 551 in the panel certificates modulo 53. -/
def e53_551 : Entry := ⟨((120,-684,387),(-765,-12,216),(-180,-405,-660)),0,6,43⟩
/-- Rotation entry 552 in the panel certificates modulo 53. -/
def e53_552 : Entry := ⟨((-120,-180,-765),(-720,-285,180),(315,-720,120)),0,0,14⟩
/-- Rotation entry 553 in the panel certificates modulo 53. -/
def e53_553 : Entry := ⟨((405,180,660),(-660,-99,432),(180,-768,99)),0,6,40⟩
/-- Rotation entry 554 in the panel certificates modulo 53. -/
def e53_554 : Entry := ⟨((505,-590,170),(530,530,265),(-310,-55,730)),2,0,18⟩
/-- Rotation entry 555 in the panel certificates modulo 53. -/
def e53_555 : Entry := ⟨((455,-650,-50),(550,350,455),(-350,-295,650)),4,0,9⟩
/-- Rotation entry 556 in the panel certificates modulo 53. -/
def e53_556 : Entry := ⟨((336,315,648),(-720,120,315),(27,-720,336)),0,2,9⟩
/-- Rotation entry 557 in the panel certificates modulo 53. -/
def e53_557 : Entry := ⟨((540,-555,-180),(579,540,72),(72,-180,771)),0,2,40⟩
/-- Rotation entry 558 in the panel certificates modulo 53. -/
def e53_558 : Entry := ⟨((-336,315,648),(720,120,315),(-27,-720,336)),0,3,8⟩
/-- Rotation entry 559 in the panel certificates modulo 53. -/
def e53_559 : Entry := ⟨((-180,-720,-285),(-684,285,-288),(363,180,-684)),0,3,23⟩
/-- Rotation entry 560 in the panel certificates modulo 53. -/
def e53_560 : Entry := ⟨((-315,120,720),(-528,504,-315),(-504,-603,-120)),0,4,15⟩
/-- Rotation entry 561 in the panel certificates modulo 53. -/
def e53_561 : Entry := ⟨((180,-555,540),(285,-468,-576),(720,324,93)),0,6,33⟩
/-- Rotation entry 562 in the panel certificates modulo 53. -/
def e53_562 : Entry := ⟨((-180,-660,405),(120,387,684),(-765,216,12)),0,6,46⟩
/-- Rotation entry 563 in the panel certificates modulo 53. -/
def e53_563 : Entry := ⟨((-455,-650,-50),(-550,350,455),(350,-295,650)),1,0,8⟩
/-- Rotation entry 564 in the panel certificates modulo 53. -/
def e53_564 : Entry := ⟨((-505,-590,170),(-530,530,265),(310,-55,730)),3,0,15⟩
/-- Rotation entry 565 in the panel certificates modulo 53. -/
def e53_565 : Entry := ⟨((315,120,720),(528,504,-315),(504,-603,-120)),0,1,18⟩
/-- Rotation entry 566 in the panel certificates modulo 53. -/
def e53_566 : Entry := ⟨((180,-720,-285),(684,285,-288),(-363,180,-684)),0,2,26⟩
/-- Rotation entry 567 in the panel certificates modulo 53. -/
def e53_567 : Entry := ⟨((-540,-555,-180),(-579,540,72),(-72,-180,771)),0,3,41⟩
/-- Rotation entry 568 in the panel certificates modulo 53. -/
def e53_568 : Entry := ⟨((-180,-555,540),(-285,-468,-576),(-720,324,93)),0,6,36⟩
/-- Rotation entry 569 in the panel certificates modulo 53. -/
def e53_569 : Entry := ⟨((180,-660,405),(-120,387,684),(765,216,12)),0,6,47⟩
/-- Rotation entry 570 in the panel certificates modulo 53. -/
def e53_570 : Entry := ⟨((120,-180,-765),(720,-285,180),(-315,-720,120)),0,0,19⟩
/-- Rotation entry 571 in the panel certificates modulo 53. -/
def e53_571 : Entry := ⟨((-405,180,660),(660,-99,432),(-180,-768,99)),0,6,41⟩
/-- Rotation entry 572 in the panel certificates modulo 53. -/
def e53_572 : Entry := ⟨((-70,-505,-610),(430,490,-455),(665,-370,230)),1,0,48⟩
/-- Rotation entry 573 in the panel certificates modulo 53. -/
def e53_573 : Entry := ⟨((-477,0,636),(-540,420,-405),(-336,-675,-252)),0,3,50⟩
/-- Rotation entry 574 in the panel certificates modulo 53. -/
def e53_574 : Entry := ⟨((-120,-684,387),(765,-12,216),(180,-405,-660)),0,6,50⟩
/-- Rotation entry 575 in the panel certificates modulo 53. -/
def e53_575 : Entry := ⟨((-765,180,120),(72,-204,765),(-204,-747,-180)),0,1,21⟩
/-- Rotation entry 576 in the panel certificates modulo 53. -/
def e53_576 : Entry := ⟨((-720,-180,285),(-324,555,-468),(93,540,576)),0,3,16⟩
/-- Rotation entry 577 in the panel certificates modulo 53. -/
def e53_577 : Entry := ⟨((120,-765,-180),(180,204,-747),(765,72,204)),0,6,16⟩
/-- Rotation entry 578 in the panel certificates modulo 53. -/
def e53_578 : Entry := ⟨((93,-720,-324),(-540,180,-555),(-576,-285,468)),0,3,42⟩
/-- Rotation entry 579 in the panel certificates modulo 53. -/
def e53_579 : Entry := ⟨((0,795,0),(-636,0,-477),(-477,0,636)),0,3,0⟩
/-- Rotation entry 580 in the panel certificates modulo 53. -/
def e53_580 : Entry := ⟨((265,530,530),(-106,583,-530),(742,-106,-265)),4,4,0⟩
/-- Rotation entry 581 in the panel certificates modulo 53. -/
def e53_581 : Entry := ⟨((730,265,-170),(-310,530,-505),(-55,530,590)),1,0,2⟩
/-- Rotation entry 582 in the panel certificates modulo 53. -/
def e53_582 : Entry := ⟨((590,-55,530),(505,310,-530),(-170,730,265)),1,0,4⟩
/-- Rotation entry 583 in the panel certificates modulo 53. -/
def e53_583 : Entry := ⟨((50,455,650),(-455,550,-350),(650,350,-295)),1,0,20⟩
/-- Rotation entry 584 in the panel certificates modulo 53. -/
def e53_584 : Entry := ⟨((336,27,720),(-648,-336,315),(315,-720,-120)),0,4,13⟩
/-- Rotation entry 585 in the panel certificates modulo 53. -/
def e53_585 : Entry := ⟨((-180,-285,720),(363,-684,-180),(684,288,285)),0,4,22⟩
/-- Rotation entry 586 in the panel certificates modulo 53. -/
def e53_586 : Entry := ⟨((0,675,420),(-477,336,-540),(-636,-252,405)),0,4,29⟩
/-- Rotation entry 587 in the panel certificates modulo 53. -/
def e53_587 : Entry := ⟨((468,576,285),(324,93,-720),(555,-540,180)),0,4,43⟩
/-- Rotation entry 588 in the panel certificates modulo 53. -/
def e53_588 : Entry := ⟨((189,648,420),(-540,420,-405),(552,189,-540)),0,4,50⟩
/-- Rotation entry 589 in the panel certificates modulo 53. -/
def e53_589 : Entry := ⟨((-405,-252,636),(420,-675,0),(540,336,477)),0,6,1⟩
/-- Rotation entry 590 in the panel certificates modulo 53. -/
def e53_590 : Entry := ⟨((180,720,-285),(-540,-93,-576),(-555,324,468)),0,6,24⟩
/-- Rotation entry 591 in the panel certificates modulo 53. -/
def e53_591 : Entry := ⟨((-334,-313,650),(713,-34,350),(-110,730,295)),1,4,51⟩
/-- Rotation entry 592 in the panel certificates modulo 53. -/
def e53_592 : Entry := ⟨((-230,-215,730),(-695,370,-110),(-310,-670,-295)),1,0,7⟩
/-- Rotation entry 593 in the panel certificates modulo 53. -/
def e53_593 : Entry := ⟨((-265,530,530),(-730,-55,-310),(-170,-590,505)),1,0,9⟩
/-- Rotation entry 594 in the panel certificates modulo 53. -/
def e53_594 : Entry := ⟨((-295,650,350),(-350,-455,550),(650,50,455)),1,0,25⟩
/-- Rotation entry 595 in the panel certificates modulo 53. -/
def e53_595 : Entry := ⟨((336,-540,477),(675,420,0),(-252,405,636)),0,3,1⟩
/-- Rotation entry 596 in the panel certificates modulo 53. -/
def e53_596 : Entry := ⟨((12,-405,684),(-216,-660,-387),(-765,180,120)),0,3,21⟩
/-- Rotation entry 597 in the panel certificates modulo 53. -/
def e53_597 : Entry := ⟨((-204,-180,747),(-765,120,-180),(72,765,204)),0,3,24⟩
/-- Rotation entry 598 in the panel certificates modulo 53. -/
def e53_598 : Entry := ⟨((540,180,555),(576,-285,-468),(93,720,-324)),0,3,38⟩
/-- Rotation entry 599 in the panel certificates modulo 53. -/
def e53_599 : Entry := ⟨((-99,-660,432),(-768,180,99),(180,405,660)),0,3,43⟩
/-- Rotation entry 600 in the panel certificates modulo 53. -/
def e53_600 : Entry := ⟨((648,336,315),(-315,720,-120),(-336,-27,720)),0,4,14⟩
/-- Rotation entry 601 in the panel certificates modulo 53. -/
def e53_601 : Entry := ⟨((-72,771,180),(540,180,-555),(579,-72,540)),0,4,39⟩
/-- Rotation entry 602 in the panel certificates modulo 53. -/
def e53_602 : Entry := ⟨((2,-505,614),(89,-610,-502),(-790,-70,-55)),1,3,49⟩
/-- Rotation entry 603 in the panel certificates modulo 53. -/
def e53_603 : Entry := ⟨((434,38,665),(665,-70,-430),(38,791,-70)),1,4,19⟩
/-- Rotation entry 604 in the panel certificates modulo 53. -/
def e53_604 : Entry := ⟨((-216,-765,12),(-387,120,684),(660,-180,405)),0,2,52⟩
/-- Rotation entry 605 in the panel certificates modulo 53. -/
def e53_605 : Entry := ⟨((-99,-180,768),(-660,-405,-180),(432,-660,-99)),0,2,54⟩
/-- Rotation entry 606 in the panel certificates modulo 53. -/
def e53_606 : Entry := ⟨((432,-660,99),(-99,-180,-768),(-660,-405,180)),0,3,37⟩
/-- Rotation entry 607 in the panel certificates modulo 53. -/
def e53_607 : Entry := ⟨((-425,-670,50),(-254,215,722),(622,-370,329)),4,3,53⟩
/-- Rotation entry 608 in the panel certificates modulo 53. -/
def e53_608 : Entry := ⟨((0,795,0),(636,0,-477),(477,0,636)),0,2,0⟩
/-- Rotation entry 609 in the panel certificates modulo 53. -/
def e53_609 : Entry := ⟨((-265,530,530),(106,583,-530),(-742,-106,-265)),1,1,0⟩
/-- Rotation entry 610 in the panel certificates modulo 53. -/
def e53_610 : Entry := ⟨((-590,-55,530),(-505,310,-530),(170,730,265)),4,0,1⟩
/-- Rotation entry 611 in the panel certificates modulo 53. -/
def e53_611 : Entry := ⟨((-730,265,-170),(310,530,-505),(55,530,590)),4,0,3⟩
/-- Rotation entry 612 in the panel certificates modulo 53. -/
def e53_612 : Entry := ⟨((-50,455,650),(455,550,-350),(-650,350,-295)),4,0,13⟩
/-- Rotation entry 613 in the panel certificates modulo 53. -/
def e53_613 : Entry := ⟨((-336,27,720),(648,-336,315),(-315,-720,-120)),0,1,20⟩
/-- Rotation entry 614 in the panel certificates modulo 53. -/
def e53_614 : Entry := ⟨((180,-285,720),(-363,-684,-180),(-684,288,285)),0,1,27⟩
/-- Rotation entry 615 in the panel certificates modulo 53. -/
def e53_615 : Entry := ⟨((0,675,420),(477,336,-540),(636,-252,405)),0,1,29⟩
/-- Rotation entry 616 in the panel certificates modulo 53. -/
def e53_616 : Entry := ⟨((-189,648,420),(540,420,-405),(-552,189,-540)),0,1,43⟩
/-- Rotation entry 617 in the panel certificates modulo 53. -/
def e53_617 : Entry := ⟨((-468,576,285),(-324,93,-720),(555,540,-180)),0,1,50⟩
/-- Rotation entry 618 in the panel certificates modulo 53. -/
def e53_618 : Entry := ⟨((405,-252,636),(-420,-675,0),(-540,336,477)),0,6,4⟩
/-- Rotation entry 619 in the panel certificates modulo 53. -/
def e53_619 : Entry := ⟨((-180,720,-285),(540,-93,-576),(555,324,468)),0,6,25⟩
/-- Rotation entry 620 in the panel certificates modulo 53. -/
def e53_620 : Entry := ⟨((334,-313,650),(-713,-34,350),(110,730,295)),4,1,54⟩
/-- Rotation entry 621 in the panel certificates modulo 53. -/
def e53_621 : Entry := ⟨((265,530,530),(730,-55,-310),(170,-590,505)),4,0,8⟩
/-- Rotation entry 622 in the panel certificates modulo 53. -/
def e53_622 : Entry := ⟨((230,-215,730),(695,370,-110),(310,-670,-295)),4,0,10⟩
/-- Rotation entry 623 in the panel certificates modulo 53. -/
def e53_623 : Entry := ⟨((295,650,350),(350,-455,550),(-650,50,455)),4,0,24⟩
/-- Rotation entry 624 in the panel certificates modulo 53. -/
def e53_624 : Entry := ⟨((-648,336,315),(315,720,-120),(336,-27,720)),0,1,19⟩
/-- Rotation entry 625 in the panel certificates modulo 53. -/
def e53_625 : Entry := ⟨((216,-387,660),(12,-684,-405),(765,120,-180)),0,1,25⟩
/-- Rotation entry 626 in the panel certificates modulo 53. -/
def e53_626 : Entry := ⟨((-405,660,180),(-684,-387,-120),(-12,-216,765)),0,1,38⟩
/-- Rotation entry 627 in the panel certificates modulo 53. -/
def e53_627 : Entry := ⟨((72,771,180),(-540,180,-555),(-579,-72,540)),0,1,42⟩
/-- Rotation entry 628 in the panel certificates modulo 53. -/
def e53_628 : Entry := ⟨((-336,-540,477),(-675,420,0),(252,405,636)),0,2,4⟩
/-- Rotation entry 629 in the panel certificates modulo 53. -/
def e53_629 : Entry := ⟨((-12,-405,684),(216,-660,-387),(765,180,120)),0,2,28⟩
/-- Rotation entry 630 in the panel certificates modulo 53. -/
def e53_630 : Entry := ⟨((-540,180,555),(-576,-285,-468),(-93,720,-324)),0,2,31⟩
/-- Rotation entry 631 in the panel certificates modulo 53. -/
def e53_631 : Entry := ⟨((-434,38,665),(-665,-70,-430),(-38,791,-70)),4,1,14⟩
/-- Rotation entry 632 in the panel certificates modulo 53. -/
def e53_632 : Entry := ⟨((-2,-505,614),(-89,-610,-502),(790,-70,-55)),4,2,44⟩
/-- Rotation entry 633 in the panel certificates modulo 53. -/
def e53_633 : Entry := ⟨((-216,-660,387),(-765,180,-120),(12,-405,-684)),0,2,22⟩
/-- Rotation entry 634 in the panel certificates modulo 53. -/
def e53_634 : Entry := ⟨((-432,-660,99),(99,-180,-768),(660,-405,180)),0,2,32⟩
/-- Rotation entry 635 in the panel certificates modulo 53. -/
def e53_635 : Entry := ⟨((189,-540,552),(648,420,189),(420,-405,-540)),0,2,42⟩
/-- Rotation entry 636 in the panel certificates modulo 53. -/
def e53_636 : Entry := ⟨((252,-675,336),(636,0,-477),(405,420,540)),0,2,51⟩
/-- Rotation entry 637 in the panel certificates modulo 53. -/
def e53_637 : Entry := ⟨((216,-765,12),(387,120,684),(-660,-180,405)),0,3,53⟩
/-- Rotation entry 638 in the panel certificates modulo 53. -/
def e53_638 : Entry := ⟨((425,-670,50),(254,215,722),(-622,-370,329)),1,2,52⟩
/-- Rotation entry 639 in the panel certificates modulo 53. -/
def e53_639 : Entry := ⟨((0,795,0),(0,0,795),(795,0,0)),0,0,0⟩
/-- Rotation entry 640 in the panel certificates modulo 53. -/
def e53_640 : Entry := ⟨((0,0,795),(0,795,0),(795,0,0)),0,0,0⟩
/-- Rotation entry 641 in the panel certificates modulo 53. -/
def e53_641 : Entry := ⟨((265,-530,-530),(-530,265,-530),(-530,-530,265)),1,0,0⟩
/-- Rotation entry 642 in the panel certificates modulo 53. -/
def e53_642 : Entry := ⟨((530,530,265),(-530,265,530),(265,-530,530)),2,0,0⟩
/-- Rotation entry 643 in the panel certificates modulo 53. -/
def e53_643 : Entry := ⟨((530,265,530),(-530,530,265),(265,530,-530)),3,0,0⟩
/-- Rotation entry 644 in the panel certificates modulo 53. -/
def e53_644 : Entry := ⟨((530,265,-530),(-265,-530,-530),(-530,530,-265)),4,0,0⟩
/-- Rotation entry 645 in the panel certificates modulo 53. -/
def e53_645 : Entry := ⟨((0,0,-795),(477,636,0),(636,-477,0)),0,1,0⟩
/-- Rotation entry 646 in the panel certificates modulo 53. -/
def e53_646 : Entry := ⟨((0,-795,0),(477,0,636),(636,0,-477)),0,2,0⟩
/-- Rotation entry 647 in the panel certificates modulo 53. -/
def e53_647 : Entry := ⟨((795,0,0),(0,-636,477),(0,-477,-636)),0,5,0⟩
/-- Rotation entry 648 in the panel certificates modulo 53. -/
def e53_648 : Entry := ⟨((795,0,0),(0,477,-636),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 649 in the panel certificates modulo 53. -/
def e53_649 : Entry := ⟨((265,-530,530),(-742,-265,106),(106,-530,-583)),2,3,0⟩
/-- Rotation entry 650 in the panel certificates modulo 53. -/
def e53_650 : Entry := ⟨((265,530,-530),(-742,106,-265),(106,-583,-530)),3,4,0⟩
/-- Rotation entry 651 in the panel certificates modulo 53. -/
def e53_651 : Entry := ⟨((106,530,-583),(265,530,530),(742,-265,-106)),4,3,0⟩
/-- Rotation entry 652 in the panel certificates modulo 53. -/
def e53_652 : Entry := ⟨((106,-583,530),(265,530,530),(742,-106,-265)),4,4,0⟩
/-- Rotation entry 653 in the panel certificates modulo 53. -/
def e53_653 : Entry := ⟨((675,420,0),(-420,675,0),(0,0,795)),0,0,1⟩
/-- Rotation entry 654 in the panel certificates modulo 53. -/
def e53_654 : Entry := ⟨((675,0,420),(-420,0,675),(0,795,0)),0,0,2⟩
/-- Rotation entry 655 in the panel certificates modulo 53. -/
def e53_655 : Entry := ⟨((720,-315,-120),(285,720,-180),(180,120,765)),0,0,6⟩
/-- Rotation entry 656 in the panel certificates modulo 53. -/
def e53_656 : Entry := ⟨((720,-120,-315),(285,-180,720),(180,765,120)),0,0,9⟩
/-- Rotation entry 657 in the panel certificates modulo 53. -/
def e53_657 : Entry := ⟨((720,-120,315),(-285,180,720),(180,765,-120)),0,0,10⟩
/-- Rotation entry 658 in the panel certificates modulo 53. -/
def e53_658 : Entry := ⟨((720,315,-120),(-285,720,180),(180,-120,765)),0,0,12⟩
/-- Rotation entry 659 in the panel certificates modulo 53. -/
def e53_659 : Entry := ⟨((315,120,720),(120,765,-180),(720,-180,-285)),0,0,18⟩
/-- Rotation entry 660 in the panel certificates modulo 53. -/
def e53_660 : Entry := ⟨((315,720,120),(120,-180,765),(720,-285,-180)),0,0,20⟩
/-- Rotation entry 661 in the panel certificates modulo 53. -/
def e53_661 : Entry := ⟨((765,-120,180),(-120,315,720),(-180,-720,285)),0,0,24⟩
/-- Rotation entry 662 in the panel certificates modulo 53. -/
def e53_662 : Entry := ⟨((120,315,-720),(-180,720,285),(765,120,180)),0,0,26⟩
/-- Rotation entry 663 in the panel certificates modulo 53. -/
def e53_663 : Entry := ⟨((765,180,-120),(-120,720,315),(-180,285,-720)),0,0,27⟩
/-- Rotation entry 664 in the panel certificates modulo 53. -/
def e53_664 : Entry := ⟨((120,-720,315),(-180,285,720),(765,180,120)),0,0,28⟩
/-- Rotation entry 665 in the panel certificates modulo 53. -/
def e53_665 : Entry := ⟨((795,0,0),(0,675,420),(0,420,-675)),0,0,29⟩
/-- Rotation entry 666 in the panel certificates modulo 53. -/
def e53_666 : Entry := ⟨((795,0,0),(0,420,675),(0,-675,420)),0,0,30⟩
/-- Rotation entry 667 in the panel certificates modulo 53. -/
def e53_667 : Entry := ⟨((405,420,-540),(-660,405,-180),(180,540,555)),0,0,32⟩
/-- Rotation entry 668 in the panel certificates modulo 53. -/
def e53_668 : Entry := ⟨((660,-180,-405),(-405,-540,-420),(-180,555,-540)),0,0,33⟩
/-- Rotation entry 669 in the panel certificates modulo 53. -/
def e53_669 : Entry := ⟨((540,-555,180),(-405,-180,660),(-420,-540,-405)),0,0,34⟩
/-- Rotation entry 670 in the panel certificates modulo 53. -/
def e53_670 : Entry := ⟨((405,-540,-420),(-660,-180,-405),(-180,-555,540)),0,0,36⟩
/-- Rotation entry 671 in the panel certificates modulo 53. -/
def e53_671 : Entry := ⟨((660,405,-180),(-405,420,-540),(180,-540,-555)),0,0,37⟩
/-- Rotation entry 672 in the panel certificates modulo 53. -/
def e53_672 : Entry := ⟨((420,405,-540),(540,180,555),(405,-660,-180)),0,0,38⟩
/-- Rotation entry 673 in the panel certificates modulo 53. -/
def e53_673 : Entry := ⟨((540,180,-555),(-405,660,-180),(-420,-405,-540)),0,0,39⟩
/-- Rotation entry 674 in the panel certificates modulo 53. -/
def e53_674 : Entry := ⟨((420,-540,405),(540,555,180),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 675 in the panel certificates modulo 53. -/
def e53_675 : Entry := ⟨((555,-180,540),(-180,660,405),(540,405,-420)),0,0,44⟩
/-- Rotation entry 676 in the panel certificates modulo 53. -/
def e53_676 : Entry := ⟨((555,-540,-180),(-540,-420,-405),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 677 in the panel certificates modulo 53. -/
def e53_677 : Entry := ⟨((540,-405,-420),(-555,-180,-540),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 678 in the panel certificates modulo 53. -/
def e53_678 : Entry := ⟨((555,-180,-540),(-540,-405,-420),(-180,660,-405)),0,0,47⟩
/-- Rotation entry 679 in the panel certificates modulo 53. -/
def e53_679 : Entry := ⟨((540,-420,-405),(-555,-540,-180),(-180,405,-660)),0,0,48⟩
/-- Rotation entry 680 in the panel certificates modulo 53. -/
def e53_680 : Entry := ⟨((555,540,-180),(-180,405,660),(540,-420,405)),0,0,50⟩
/-- Rotation entry 681 in the panel certificates modulo 53. -/
def e53_681 : Entry := ⟨((660,-405,-180),(-405,-420,-540),(-180,-540,555)),0,0,51⟩
/-- Rotation entry 682 in the panel certificates modulo 53. -/
def e53_682 : Entry := ⟨((180,-555,-540),(-405,-540,420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 683 in the panel certificates modulo 53. -/
def e53_683 : Entry := ⟨((405,-540,420),(-180,-555,-540),(660,180,-405)),0,0,53⟩
/-- Rotation entry 684 in the panel certificates modulo 53. -/
def e53_684 : Entry := ⟨((405,-420,-540),(-660,-405,-180),(-180,540,-555)),0,0,54⟩
/-- Rotation entry 685 in the panel certificates modulo 53. -/
def e53_685 : Entry := ⟨((350,-295,-650),(-455,-650,50),(550,-350,455)),2,0,7⟩
/-- Rotation entry 686 in the panel certificates modulo 53. -/
def e53_686 : Entry := ⟨((530,-265,-530),(-505,170,-590),(-310,-730,55)),2,0,13⟩
/-- Rotation entry 687 in the panel certificates modulo 53. -/
def e53_687 : Entry := ⟨((-110,-695,-370),(-730,230,-215),(295,310,-670)),2,0,14⟩
/-- Rotation entry 688 in the panel certificates modulo 53. -/
def e53_688 : Entry := ⟨((-230,-455,-610),(-370,-490,505),(665,-430,70)),2,0,15⟩
/-- Rotation entry 689 in the panel certificates modulo 53. -/
def e53_689 : Entry := ⟨((455,350,550),(50,650,-455),(650,-295,-350)),2,0,17⟩
/-- Rotation entry 690 in the panel certificates modulo 53. -/
def e53_690 : Entry := ⟨((455,-550,-350),(-650,-350,-295),(50,455,-650)),2,0,19⟩
/-- Rotation entry 691 in the panel certificates modulo 53. -/
def e53_691 : Entry := ⟨((370,-695,110),(-215,-230,-730),(670,310,-295)),2,0,22⟩
/-- Rotation entry 692 in the panel certificates modulo 53. -/
def e53_692 : Entry := ⟨((430,-665,-70),(455,230,610),(-490,-370,505)),2,0,23⟩
/-- Rotation entry 693 in the panel certificates modulo 53. -/
def e53_693 : Entry := ⟨((775,-170,50),(170,650,-425),(50,425,670)),2,0,31⟩
/-- Rotation entry 694 in the panel certificates modulo 53. -/
def e53_694 : Entry := ⟨((370,-665,230),(-505,-70,610),(490,430,455)),2,0,35⟩
/-- Rotation entry 695 in the panel certificates modulo 53. -/
def e53_695 : Entry := ⟨((215,-670,370),(730,295,110),(230,-310,-695)),2,0,40⟩
/-- Rotation entry 696 in the panel certificates modulo 53. -/
def e53_696 : Entry := ⟨((55,70,-790),(-190,770,55),(770,185,70)),2,0,42⟩
/-- Rotation entry 697 in the panel certificates modulo 53. -/
def e53_697 : Entry := ⟨((670,-215,-370),(-310,230,-695),(295,730,110)),2,0,43⟩
/-- Rotation entry 698 in the panel certificates modulo 53. -/
def e53_698 : Entry := ⟨((430,-455,-490),(-665,-230,-370),(70,610,-505)),2,0,49⟩
/-- Rotation entry 699 in the panel certificates modulo 53. -/
def e53_699 : Entry := ⟨((350,-650,-295),(-455,50,-650),(550,455,-350)),3,0,5⟩
/-- Rotation entry 700 in the panel certificates modulo 53. -/
def e53_700 : Entry := ⟨((-230,-610,-455),(-370,505,-490),(665,70,-430)),3,0,13⟩
/-- Rotation entry 701 in the panel certificates modulo 53. -/
def e53_701 : Entry := ⟨((455,550,350),(50,-455,650),(650,-350,-295)),3,0,14⟩
/-- Rotation entry 702 in the panel certificates modulo 53. -/
def e53_702 : Entry := ⟨((530,-530,-265),(-505,-590,170),(-310,55,-730)),3,0,15⟩
/-- Rotation entry 703 in the panel certificates modulo 53. -/
def e53_703 : Entry := ⟨((455,-350,-550),(-650,-295,-350),(50,-650,455)),3,0,16⟩
/-- Rotation entry 704 in the panel certificates modulo 53. -/
def e53_704 : Entry := ⟨((-110,-370,-695),(-730,-215,230),(295,-670,310)),3,0,17⟩
/-- Rotation entry 705 in the panel certificates modulo 53. -/
def e53_705 : Entry := ⟨((490,-505,370),(-430,70,665),(-455,-610,-230)),3,0,21⟩
/-- Rotation entry 706 in the panel certificates modulo 53. -/
def e53_706 : Entry := ⟨((670,-295,310),(-370,-110,695),(-215,-730,-230)),3,0,25⟩
/-- Rotation entry 707 in the panel certificates modulo 53. -/
def e53_707 : Entry := ⟨((215,370,-670),(730,110,295),(230,-695,-310)),3,0,31⟩
/-- Rotation entry 708 in the panel certificates modulo 53. -/
def e53_708 : Entry := ⟨((55,-790,70),(190,-55,-770),(770,70,185)),3,0,35⟩
/-- Rotation entry 709 in the panel certificates modulo 53. -/
def e53_709 : Entry := ⟨((775,50,-170),(170,-425,650),(50,670,425)),3,0,40⟩
/-- Rotation entry 710 in the panel certificates modulo 53. -/
def e53_710 : Entry := ⟨((490,455,430),(-505,610,-70),(370,230,-665)),3,0,42⟩
/-- Rotation entry 711 in the panel certificates modulo 53. -/
def e53_711 : Entry := ⟨((430,-490,-455),(-665,-370,-230),(70,-505,610)),3,0,43⟩
/-- Rotation entry 712 in the panel certificates modulo 53. -/
def e53_712 : Entry := ⟨((670,-370,-215),(-310,-695,230),(295,110,730)),3,0,49⟩
/-- Rotation entry 713 in the panel certificates modulo 53. -/
def e53_713 : Entry := ⟨((792,0,69),(0,795,0),(-69,0,792)),0,3,3⟩
/-- Rotation entry 714 in the panel certificates modulo 53. -/
def e53_714 : Entry := ⟨((252,405,-636),(-336,-540,-477),(675,-420,0)),0,3,4⟩
/-- Rotation entry 715 in the panel certificates modulo 53. -/
def e53_715 : Entry := ⟨((468,555,-324),(-576,540,93),(285,180,720)),0,3,7⟩
/-- Rotation entry 716 in the panel certificates modulo 53. -/
def e53_716 : Entry := ⟨((336,-315,-648),(-27,-720,336),(-720,-120,-315)),0,3,8⟩
/-- Rotation entry 717 in the panel certificates modulo 53. -/
def e53_717 : Entry := ⟨((180,-120,-765),(-204,-765,72),(747,-180,204)),0,3,11⟩
/-- Rotation entry 718 in the panel certificates modulo 53. -/
def e53_718 : Entry := ⟨((-120,-720,-315),(-504,315,-528),(603,120,-504)),0,3,22⟩
/-- Rotation entry 719 in the panel certificates modulo 53. -/
def e53_719 : Entry := ⟨((363,180,-684),(180,720,285),(684,-285,288)),0,3,23⟩
/-- Rotation entry 720 in the panel certificates modulo 53. -/
def e53_720 : Entry := ⟨((252,-636,405),(-336,-477,-540),(675,0,-420)),0,4,3⟩
/-- Rotation entry 721 in the panel certificates modulo 53. -/
def e53_721 : Entry := ⟨((792,69,0),(0,0,795),(-69,792,0)),0,4,4⟩
/-- Rotation entry 722 in the panel certificates modulo 53. -/
def e53_722 : Entry := ⟨((468,-324,555),(-576,93,540),(285,720,180)),0,4,5⟩
/-- Rotation entry 723 in the panel certificates modulo 53. -/
def e53_723 : Entry := ⟨((180,-765,-120),(-204,72,-765),(747,204,-180)),0,4,8⟩
/-- Rotation entry 724 in the panel certificates modulo 53. -/
def e53_724 : Entry := ⟨((336,-648,-315),(-27,336,-720),(-720,-315,-120)),0,4,11⟩
/-- Rotation entry 725 in the panel certificates modulo 53. -/
def e53_725 : Entry := ⟨((363,-684,180),(180,285,720),(684,288,-285)),0,4,21⟩
/-- Rotation entry 726 in the panel certificates modulo 53. -/
def e53_726 : Entry := ⟨((-120,-315,-720),(-504,-528,315),(603,-504,120)),0,4,25⟩
/-- Rotation entry 727 in the panel certificates modulo 53. -/
def e53_727 : Entry := ⟨((530,-530,265),(-265,-530,-530),(-530,-265,530)),4,0,0⟩
/-- Rotation entry 728 in the panel certificates modulo 53. -/
def e53_728 : Entry := ⟨((0,-795,0),(-477,0,636),(-636,0,-477)),0,3,0⟩
/-- Rotation entry 729 in the panel certificates modulo 53. -/
def e53_729 : Entry := ⟨((0,0,-795),(-477,636,0),(-636,-477,0)),0,4,0⟩
/-- Rotation entry 730 in the panel certificates modulo 53. -/
def e53_730 : Entry := ⟨((530,-106,583),(-265,-742,106),(530,-265,-530)),2,6,0⟩
/-- Rotation entry 731 in the panel certificates modulo 53. -/
def e53_731 : Entry := ⟨((420,675,0),(-675,420,0),(0,0,-795)),0,0,4⟩
/-- Rotation entry 732 in the panel certificates modulo 53. -/
def e53_732 : Entry := ⟨((-285,-180,-720),(180,-765,120),(720,120,-315)),0,0,7⟩
/-- Rotation entry 733 in the panel certificates modulo 53. -/
def e53_733 : Entry := ⟨((180,765,120),(285,-180,720),(720,-120,-315)),0,0,9⟩
/-- Rotation entry 734 in the panel certificates modulo 53. -/
def e53_734 : Entry := ⟨((285,-180,-720),(-180,-765,120),(-720,120,-315)),0,0,10⟩
/-- Rotation entry 735 in the panel certificates modulo 53. -/
def e53_735 : Entry := ⟨((120,180,-765),(-720,-285,-180),(-315,720,120)),0,0,13⟩
/-- Rotation entry 736 in the panel certificates modulo 53. -/
def e53_736 : Entry := ⟨((-120,-180,-765),(315,-720,120),(720,285,-180)),0,0,14⟩
/-- Rotation entry 737 in the panel certificates modulo 53. -/
def e53_737 : Entry := ⟨((-315,120,-720),(120,-765,-180),(720,180,-285)),0,0,16⟩
/-- Rotation entry 738 in the panel certificates modulo 53. -/
def e53_738 : Entry := ⟨((315,120,-720),(-120,-765,-180),(-720,180,-285)),0,0,17⟩
/-- Rotation entry 739 in the panel certificates modulo 53. -/
def e53_739 : Entry := ⟨((720,-180,-285),(-120,-765,180),(-315,-120,-720)),0,0,18⟩
/-- Rotation entry 740 in the panel certificates modulo 53. -/
def e53_740 : Entry := ⟨((120,-180,-765),(-315,-720,120),(-720,285,-180)),0,0,19⟩
/-- Rotation entry 741 in the panel certificates modulo 53. -/
def e53_741 : Entry := ⟨((765,-120,-180),(120,-315,720),(-180,-720,-285)),0,0,23⟩
/-- Rotation entry 742 in the panel certificates modulo 53. -/
def e53_742 : Entry := ⟨((540,-555,-180),(405,180,660),(420,540,-405)),0,0,40⟩
/-- Rotation entry 743 in the panel certificates modulo 53. -/
def e53_743 : Entry := ⟨((405,660,-180),(-420,405,540),(-540,180,-555)),0,0,42⟩
/-- Rotation entry 744 in the panel certificates modulo 53. -/
def e53_744 : Entry := ⟨((540,420,-405),(-180,-405,-660),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 745 in the panel certificates modulo 53. -/
def e53_745 : Entry := ⟨((-180,-660,-405),(540,-405,420),(555,180,-540)),0,0,49⟩
/-- Rotation entry 746 in the panel certificates modulo 53. -/
def e53_746 : Entry := ⟨((695,110,370),(-230,730,215),(310,295,-670)),2,0,6⟩
/-- Rotation entry 747 in the panel certificates modulo 53. -/
def e53_747 : Entry := ⟨((505,530,310),(-590,530,55),(170,265,-730)),3,0,3⟩
/-- Rotation entry 748 in the panel certificates modulo 53. -/
def e53_748 : Entry := ⟨((610,455,-230),(505,-490,370),(70,-430,-665)),3,0,8⟩
/-- Rotation entry 749 in the panel certificates modulo 53. -/
def e53_749 : Entry := ⟨((430,-70,-665),(455,610,230),(-490,505,-370)),3,0,21⟩
/-- Rotation entry 750 in the panel certificates modulo 53. -/
def e53_750 : Entry := ⟨((295,350,-650),(-650,455,-50),(-350,-550,-455)),3,0,28⟩
/-- Rotation entry 751 in the panel certificates modulo 53. -/
def e53_751 : Entry := ⟨((747,180,204),(-180,-120,765),(-204,765,72)),0,3,5⟩
/-- Rotation entry 752 in the panel certificates modulo 53. -/
def e53_752 : Entry := ⟨((684,-180,363),(-285,-720,180),(288,-285,-684)),0,3,6⟩
/-- Rotation entry 753 in the panel certificates modulo 53. -/
def e53_753 : Entry := ⟨((120,-720,315),(-504,-315,-528),(603,-120,-504)),0,3,28⟩
/-- Rotation entry 754 in the panel certificates modulo 53. -/
def e53_754 : Entry := ⟨((420,-405,540),(-189,540,552),(648,420,-189)),0,3,31⟩
/-- Rotation entry 755 in the panel certificates modulo 53. -/
def e53_755 : Entry := ⟨((-405,180,-660),(-12,765,216),(684,120,-387)),0,3,35⟩
/-- Rotation entry 756 in the panel certificates modulo 53. -/
def e53_756 : Entry := ⟨((405,684,-12),(660,-387,216),(180,-120,-765)),0,6,11⟩
/-- Rotation entry 757 in the panel certificates modulo 53. -/
def e53_757 : Entry := ⟨((-315,336,-648),(-120,-720,-315),(720,27,-336)),0,6,22⟩
/-- Rotation entry 758 in the panel certificates modulo 53. -/
def e53_758 : Entry := ⟨((675,252,-336),(0,636,477),(-420,405,-540)),0,6,31⟩
/-- Rotation entry 759 in the panel certificates modulo 53. -/
def e53_759 : Entry := ⟨((420,-540,-405),(0,-477,636),(-675,-336,-252)),0,6,35⟩
/-- Rotation entry 760 in the panel certificates modulo 53. -/
def e53_760 : Entry := ⟨((103,-230,-754),(-446,610,-247),(-650,-455,50)),2,3,21⟩
/-- Rotation entry 761 in the panel certificates modulo 53. -/
def e53_761 : Entry := ⟨((-265,-530,-530),(530,-530,265),(530,265,-530)),4,0,0⟩
/-- Rotation entry 762 in the panel certificates modulo 53. -/
def e53_762 : Entry := ⟨((477,0,-636),(636,0,477),(0,795,0)),0,3,0⟩
/-- Rotation entry 763 in the panel certificates modulo 53. -/
def e53_763 : Entry := ⟨((636,477,0),(477,-636,0),(0,0,-795)),0,4,0⟩
/-- Rotation entry 764 in the panel certificates modulo 53. -/
def e53_764 : Entry := ⟨((0,477,-636),(-795,0,0),(0,636,477)),0,6,0⟩
/-- Rotation entry 765 in the panel certificates modulo 53. -/
def e53_765 : Entry := ⟨((0,-795,0),(-675,0,-420),(420,0,-675)),0,0,2⟩
/-- Rotation entry 766 in the panel certificates modulo 53. -/
def e53_766 : Entry := ⟨((675,0,-420),(0,-795,0),(420,0,675)),0,0,3⟩
/-- Rotation entry 767 in the panel certificates modulo 53. -/
def e53_767 : Entry := ⟨((180,120,-765),(-285,-720,-180),(-720,315,-120)),0,0,5⟩
/-- Rotation entry 768 in the panel certificates modulo 53. -/
def e53_768 : Entry := ⟨((180,285,-720),(120,720,315),(-765,180,-120)),0,0,22⟩
/-- Rotation entry 769 in the panel certificates modulo 53. -/
def e53_769 : Entry := ⟨((505,370,-490),(610,-230,455),(-70,665,430)),2,0,11⟩
/-- Rotation entry 770 in the panel certificates modulo 53. -/
def e53_770 : Entry := ⟨((-430,-70,-665),(-455,610,230),(490,505,-370)),2,0,28⟩
/-- Rotation entry 771 in the panel certificates modulo 53. -/
def e53_771 : Entry := ⟨((190,-55,-770),(55,-790,70),(-770,-70,-185)),3,0,35⟩
/-- Rotation entry 772 in the panel certificates modulo 53. -/
def e53_772 : Entry := ⟨((765,-180,-120),(-216,-660,-387),(-12,405,-684)),0,3,21⟩
/-- Rotation entry 773 in the panel certificates modulo 53. -/
def e53_773 : Entry := ⟨((99,660,-432),(180,405,660),(768,-180,-99)),0,3,43⟩
/-- Rotation entry 774 in the panel certificates modulo 53. -/
def e53_774 : Entry := ⟨((590,-505,-170),(274,70,743),(457,610,-226)),2,3,25⟩
/-- Rotation entry 775 in the panel certificates modulo 53. -/
def e53_775 : Entry := ⟨((-180,-405,-660),(540,420,-405),(555,-540,180)),0,0,43⟩
/-- Rotation entry 776 in the panel certificates modulo 53. -/
def e53_776 : Entry := ⟨((555,-180,-540),(540,405,420),(-180,660,-405)),0,0,47⟩
/-- Rotation entry 777 in the panel certificates modulo 53. -/
def e53_777 : Entry := ⟨((610,-230,455),(505,370,-490),(70,-665,-430)),2,0,11⟩
/-- Rotation entry 778 in the panel certificates modulo 53. -/
def e53_778 : Entry := ⟨((665,430,-70),(-230,455,610),(-370,490,-505)),3,0,18⟩
/-- Rotation entry 779 in the panel certificates modulo 53. -/
def e53_779 : Entry := ⟨((55,-790,70),(-190,55,770),(770,70,185)),3,0,35⟩
/-- Rotation entry 780 in the panel certificates modulo 53. -/
def e53_780 : Entry := ⟨((370,230,-665),(-505,610,-70),(490,455,430)),3,0,42⟩
/-- Rotation entry 781 in the panel certificates modulo 53. -/
def e53_781 : Entry := ⟨((720,180,-285),(324,-555,468),(93,540,576)),0,3,16⟩
/-- Rotation entry 782 in the panel certificates modulo 53. -/
def e53_782 : Entry := ⟨((180,-720,285),(684,285,288),(363,-180,-684)),0,3,25⟩
/-- Rotation entry 783 in the panel certificates modulo 53. -/
def e53_783 : Entry := ⟨((310,55,-730),(-86,790,23),(727,70,314)),2,3,18⟩
/-- Rotation entry 784 in the panel certificates modulo 53. -/
def e53_784 : Entry := ⟨((530,583,-106),(-265,106,-742),(530,-530,-265)),3,5,0⟩
/-- Rotation entry 785 in the panel certificates modulo 53. -/
def e53_785 : Entry := ⟨((420,0,675),(-675,0,420),(0,-795,0)),0,0,3⟩
/-- Rotation entry 786 in the panel certificates modulo 53. -/
def e53_786 : Entry := ⟨((-285,-720,-180),(180,120,-765),(720,-315,120)),0,0,5⟩
/-- Rotation entry 787 in the panel certificates modulo 53. -/
def e53_787 : Entry := ⟨((-180,-765,120),(285,-180,-720),(720,-120,315)),0,0,10⟩
/-- Rotation entry 788 in the panel certificates modulo 53. -/
def e53_788 : Entry := ⟨((285,-720,-180),(-180,120,-765),(-720,-315,120)),0,0,12⟩
/-- Rotation entry 789 in the panel certificates modulo 53. -/
def e53_789 : Entry := ⟨((315,-720,120),(-120,-180,-765),(-720,-285,180)),0,0,14⟩
/-- Rotation entry 790 in the panel certificates modulo 53. -/
def e53_790 : Entry := ⟨((120,-765,180),(-720,-180,-285),(-315,120,720)),0,0,15⟩
/-- Rotation entry 791 in the panel certificates modulo 53. -/
def e53_791 : Entry := ⟨((120,-765,-180),(-315,120,-720),(-720,-180,285)),0,0,16⟩
/-- Rotation entry 792 in the panel certificates modulo 53. -/
def e53_792 : Entry := ⟨((-120,-765,-180),(315,120,-720),(720,-180,285)),0,0,17⟩
/-- Rotation entry 793 in the panel certificates modulo 53. -/
def e53_793 : Entry := ⟨((-315,-720,120),(120,-180,-765),(720,-285,180)),0,0,19⟩
/-- Rotation entry 794 in the panel certificates modulo 53. -/
def e53_794 : Entry := ⟨((720,-285,-180),(-120,180,-765),(-315,-720,-120)),0,0,20⟩
/-- Rotation entry 795 in the panel certificates modulo 53. -/
def e53_795 : Entry := ⟨((765,-180,-120),(120,720,-315),(-180,-285,-720)),0,0,21⟩
/-- Rotation entry 796 in the panel certificates modulo 53. -/
def e53_796 : Entry := ⟨((540,-180,-555),(405,660,180),(420,-405,540)),0,0,31⟩
/-- Rotation entry 797 in the panel certificates modulo 53. -/
def e53_797 : Entry := ⟨((405,420,-540),(-180,-540,-555),(660,-405,180)),0,0,32⟩
/-- Rotation entry 798 in the panel certificates modulo 53. -/
def e53_798 : Entry := ⟨((405,-180,660),(-420,540,405),(-540,-555,180)),0,0,35⟩
/-- Rotation entry 799 in the panel certificates modulo 53. -/
def e53_799 : Entry := ⟨((540,-405,420),(-180,-660,-405),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 800 in the panel certificates modulo 53. -/
def e53_800 : Entry := ⟨((505,310,530),(-590,55,530),(170,-730,265)),2,0,4⟩
/-- Rotation entry 801 in the panel certificates modulo 53. -/
def e53_801 : Entry := ⟨((70,-665,-430),(505,370,-490),(610,-230,455)),2,0,11⟩
/-- Rotation entry 802 in the panel certificates modulo 53. -/
def e53_802 : Entry := ⟨((295,-650,350),(-650,-50,455),(-350,-455,-550)),2,0,26⟩
/-- Rotation entry 803 in the panel certificates modulo 53. -/
def e53_803 : Entry := ⟨((695,370,110),(-230,215,730),(310,-670,295)),3,0,9⟩
/-- Rotation entry 804 in the panel certificates modulo 53. -/
def e53_804 : Entry := ⟨((747,204,180),(-180,765,-120),(-204,72,765)),0,4,7⟩
/-- Rotation entry 805 in the panel certificates modulo 53. -/
def e53_805 : Entry := ⟨((684,363,-180),(-285,180,-720),(288,-684,-285)),0,4,9⟩
/-- Rotation entry 806 in the panel certificates modulo 53. -/
def e53_806 : Entry := ⟨((120,315,-720),(-504,-528,-315),(603,-504,-120)),0,4,26⟩
/-- Rotation entry 807 in the panel certificates modulo 53. -/
def e53_807 : Entry := ⟨((420,540,-405),(-189,552,540),(648,-189,420)),0,4,40⟩
/-- Rotation entry 808 in the panel certificates modulo 53. -/
def e53_808 : Entry := ⟨((-405,-660,180),(-12,216,765),(684,-387,120)),0,4,42⟩
/-- Rotation entry 809 in the panel certificates modulo 53. -/
def e53_809 : Entry := ⟨((405,-12,684),(660,216,-387),(180,-765,-120)),0,5,8⟩
/-- Rotation entry 810 in the panel certificates modulo 53. -/
def e53_810 : Entry := ⟨((-315,-648,336),(-120,-315,-720),(720,-336,27)),0,5,25⟩
/-- Rotation entry 811 in the panel certificates modulo 53. -/
def e53_811 : Entry := ⟨((675,-336,252),(0,477,636),(-420,-540,405)),0,5,40⟩
/-- Rotation entry 812 in the panel certificates modulo 53. -/
def e53_812 : Entry := ⟨((420,-405,-540),(0,636,-477),(-675,-252,-336)),0,5,42⟩
/-- Rotation entry 813 in the panel certificates modulo 53. -/
def e53_813 : Entry := ⟨((590,-170,-505),(274,743,70),(457,-226,610)),3,4,22⟩
/-- Rotation entry 814 in the panel certificates modulo 53. -/
def e53_814 : Entry := ⟨((-265,-530,-530),(530,265,-530),(530,-530,265)),4,0,0⟩
/-- Rotation entry 815 in the panel certificates modulo 53. -/
def e53_815 : Entry := ⟨((477,-636,0),(636,477,0),(0,0,795)),0,4,0⟩
/-- Rotation entry 816 in the panel certificates modulo 53. -/
def e53_816 : Entry := ⟨((665,-70,430),(-230,610,455),(-370,-505,490)),2,0,20⟩
/-- Rotation entry 817 in the panel certificates modulo 53. -/
def e53_817 : Entry := ⟨((720,-285,180),(324,468,-555),(93,576,540)),0,4,19⟩
/-- Rotation entry 818 in the panel certificates modulo 53. -/
def e53_818 : Entry := ⟨((180,285,-720),(684,288,285),(363,-684,-180)),0,4,22⟩
/-- Rotation entry 819 in the panel certificates modulo 53. -/
def e53_819 : Entry := ⟨((310,-730,55),(-86,23,790),(727,314,70)),3,4,20⟩
/-- Rotation entry 820 in the panel certificates modulo 53. -/
def e53_820 : Entry := ⟨((0,-636,477),(-795,0,0),(0,477,636)),0,5,0⟩
/-- Rotation entry 821 in the panel certificates modulo 53. -/
def e53_821 : Entry := ⟨((0,0,-795),(-675,-420,0),(420,-675,0)),0,0,1⟩
/-- Rotation entry 822 in the panel certificates modulo 53. -/
def e53_822 : Entry := ⟨((675,-420,0),(0,0,-795),(420,675,0)),0,0,4⟩
/-- Rotation entry 823 in the panel certificates modulo 53. -/
def e53_823 : Entry := ⟨((180,-765,120),(-285,-180,-720),(-720,-120,315)),0,0,7⟩
/-- Rotation entry 824 in the panel certificates modulo 53. -/
def e53_824 : Entry := ⟨((180,-720,285),(120,315,720),(-765,-120,180)),0,0,25⟩
/-- Rotation entry 825 in the panel certificates modulo 53. -/
def e53_825 : Entry := ⟨((190,-770,-55),(55,70,-790),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 826 in the panel certificates modulo 53. -/
def e53_826 : Entry := ⟨((505,-490,370),(610,455,-230),(-70,430,665)),3,0,8⟩
/-- Rotation entry 827 in the panel certificates modulo 53. -/
def e53_827 : Entry := ⟨((-430,-665,-70),(-455,230,610),(490,-370,505)),3,0,26⟩
/-- Rotation entry 828 in the panel certificates modulo 53. -/
def e53_828 : Entry := ⟨((765,-120,-180),(-216,-387,-660),(-12,-684,405)),0,4,23⟩
/-- Rotation entry 829 in the panel certificates modulo 53. -/
def e53_829 : Entry := ⟨((99,-432,660),(180,660,405),(768,-99,-180)),0,4,49⟩
/-- Rotation entry 830 in the panel certificates modulo 53. -/
def e53_830 : Entry := ⟨((0,795,0),(0,0,795),(-795,0,0)),0,0,0⟩
/-- Rotation entry 831 in the panel certificates modulo 53. -/
def e53_831 : Entry := ⟨((0,0,795),(0,795,0),(-795,0,0)),0,0,0⟩
/-- Rotation entry 832 in the panel certificates modulo 53. -/
def e53_832 : Entry := ⟨((-530,265,-530),(265,-530,-530),(530,530,-265)),1,0,0⟩
/-- Rotation entry 833 in the panel certificates modulo 53. -/
def e53_833 : Entry := ⟨((-530,265,530),(530,530,265),(265,-530,530)),2,0,0⟩
/-- Rotation entry 834 in the panel certificates modulo 53. -/
def e53_834 : Entry := ⟨((-530,530,265),(530,265,530),(265,530,-530)),3,0,0⟩
/-- Rotation entry 835 in the panel certificates modulo 53. -/
def e53_835 : Entry := ⟨((-795,0,0),(0,-636,477),(0,-477,-636)),0,5,0⟩
/-- Rotation entry 836 in the panel certificates modulo 53. -/
def e53_836 : Entry := ⟨((-795,0,0),(0,477,-636),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 837 in the panel certificates modulo 53. -/
def e53_837 : Entry := ⟨((-106,-583,530),(-265,530,530),(-742,-106,-265)),1,1,0⟩
/-- Rotation entry 838 in the panel certificates modulo 53. -/
def e53_838 : Entry := ⟨((-106,530,-583),(-265,530,530),(-742,-265,-106)),1,2,0⟩
/-- Rotation entry 839 in the panel certificates modulo 53. -/
def e53_839 : Entry := ⟨((-265,530,-530),(742,106,-265),(-106,-583,-530)),2,1,0⟩
/-- Rotation entry 840 in the panel certificates modulo 53. -/
def e53_840 : Entry := ⟨((-265,-530,530),(742,-265,106),(-106,-530,-583)),3,2,0⟩
/-- Rotation entry 841 in the panel certificates modulo 53. -/
def e53_841 : Entry := ⟨((-675,0,420),(420,0,675),(0,795,0)),0,0,3⟩
/-- Rotation entry 842 in the panel certificates modulo 53. -/
def e53_842 : Entry := ⟨((-675,420,0),(420,675,0),(0,0,795)),0,0,4⟩
/-- Rotation entry 843 in the panel certificates modulo 53. -/
def e53_843 : Entry := ⟨((-720,315,-120),(285,720,180),(-180,-120,765)),0,0,5⟩
/-- Rotation entry 844 in the panel certificates modulo 53. -/
def e53_844 : Entry := ⟨((-720,-120,315),(285,180,720),(-180,765,-120)),0,0,7⟩
/-- Rotation entry 845 in the panel certificates modulo 53. -/
def e53_845 : Entry := ⟨((-720,-120,-315),(-285,-180,720),(-180,765,120)),0,0,8⟩
/-- Rotation entry 846 in the panel certificates modulo 53. -/
def e53_846 : Entry := ⟨((-720,-315,-120),(-285,720,-180),(-180,120,765)),0,0,11⟩
/-- Rotation entry 847 in the panel certificates modulo 53. -/
def e53_847 : Entry := ⟨((-315,720,120),(-120,-180,765),(-720,-285,-180)),0,0,13⟩
/-- Rotation entry 848 in the panel certificates modulo 53. -/
def e53_848 : Entry := ⟨((-315,120,720),(-120,765,-180),(-720,-180,-285)),0,0,15⟩
/-- Rotation entry 849 in the panel certificates modulo 53. -/
def e53_849 : Entry := ⟨((-120,-720,315),(180,285,720),(-765,180,120)),0,0,21⟩
/-- Rotation entry 850 in the panel certificates modulo 53. -/
def e53_850 : Entry := ⟨((-765,180,-120),(120,720,315),(180,285,-720)),0,0,22⟩
/-- Rotation entry 851 in the panel certificates modulo 53. -/
def e53_851 : Entry := ⟨((-120,315,-720),(180,720,285),(-765,120,180)),0,0,23⟩
/-- Rotation entry 852 in the panel certificates modulo 53. -/
def e53_852 : Entry := ⟨((-765,-120,180),(120,315,720),(180,-720,285)),0,0,25⟩
/-- Rotation entry 853 in the panel certificates modulo 53. -/
def e53_853 : Entry := ⟨((-795,0,0),(0,675,420),(0,420,-675)),0,0,29⟩
/-- Rotation entry 854 in the panel certificates modulo 53. -/
def e53_854 : Entry := ⟨((-795,0,0),(0,420,675),(0,-675,420)),0,0,30⟩
/-- Rotation entry 855 in the panel certificates modulo 53. -/
def e53_855 : Entry := ⟨((-420,405,-540),(-540,180,555),(-405,-660,-180)),0,0,31⟩
/-- Rotation entry 856 in the panel certificates modulo 53. -/
def e53_856 : Entry := ⟨((-660,405,-180),(405,420,-540),(-180,-540,-555)),0,0,32⟩
/-- Rotation entry 857 in the panel certificates modulo 53. -/
def e53_857 : Entry := ⟨((-405,-540,-420),(660,-180,-405),(180,-555,540)),0,0,33⟩
/-- Rotation entry 858 in the panel certificates modulo 53. -/
def e53_858 : Entry := ⟨((-540,-555,180),(405,-180,660),(420,-540,-405)),0,0,35⟩
/-- Rotation entry 859 in the panel certificates modulo 53. -/
def e53_859 : Entry := ⟨((-660,-180,-405),(405,-540,-420),(180,555,-540)),0,0,36⟩
/-- Rotation entry 860 in the panel certificates modulo 53. -/
def e53_860 : Entry := ⟨((-405,420,-540),(660,405,-180),(-180,540,555)),0,0,37⟩
/-- Rotation entry 861 in the panel certificates modulo 53. -/
def e53_861 : Entry := ⟨((-420,-540,405),(-540,555,180),(-405,-180,-660)),0,0,40⟩
/-- Rotation entry 862 in the panel certificates modulo 53. -/
def e53_862 : Entry := ⟨((-540,180,-555),(405,660,-180),(420,-405,-540)),0,0,42⟩
/-- Rotation entry 863 in the panel certificates modulo 53. -/
def e53_863 : Entry := ⟨((-555,540,-180),(180,405,660),(-540,-420,405)),0,0,43⟩
/-- Rotation entry 864 in the panel certificates modulo 53. -/
def e53_864 : Entry := ⟨((-540,-420,-405),(555,-540,-180),(180,405,-660)),0,0,45⟩
/-- Rotation entry 865 in the panel certificates modulo 53. -/
def e53_865 : Entry := ⟨((-555,-180,-540),(540,-405,-420),(180,660,-405)),0,0,46⟩
/-- Rotation entry 866 in the panel certificates modulo 53. -/
def e53_866 : Entry := ⟨((-540,-405,-420),(555,-180,-540),(180,-660,405)),0,0,47⟩
/-- Rotation entry 867 in the panel certificates modulo 53. -/
def e53_867 : Entry := ⟨((-555,-540,-180),(540,-420,-405),(180,-405,660)),0,0,48⟩
/-- Rotation entry 868 in the panel certificates modulo 53. -/
def e53_868 : Entry := ⟨((-555,-180,540),(180,660,405),(-540,405,-420)),0,0,49⟩
/-- Rotation entry 869 in the panel certificates modulo 53. -/
def e53_869 : Entry := ⟨((-405,-420,-540),(660,-405,-180),(180,540,-555)),0,0,51⟩
/-- Rotation entry 870 in the panel certificates modulo 53. -/
def e53_870 : Entry := ⟨((-405,-540,420),(180,-555,-540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 871 in the panel certificates modulo 53. -/
def e53_871 : Entry := ⟨((-180,-555,-540),(405,-540,420),(-660,-180,405)),0,0,53⟩
/-- Rotation entry 872 in the panel certificates modulo 53. -/
def e53_872 : Entry := ⟨((-660,-405,-180),(405,-420,-540),(180,-540,555)),0,0,54⟩
/-- Rotation entry 873 in the panel certificates modulo 53. -/
def e53_873 : Entry := ⟨((-350,-650,-295),(455,50,-650),(-550,455,-350)),2,0,12⟩
/-- Rotation entry 874 in the panel certificates modulo 53. -/
def e53_874 : Entry := ⟨((110,-370,-695),(730,-215,230),(-295,-670,310)),2,0,16⟩
/-- Rotation entry 875 in the panel certificates modulo 53. -/
def e53_875 : Entry := ⟨((-455,-350,-550),(650,-295,-350),(-50,-650,455)),2,0,17⟩
/-- Rotation entry 876 in the panel certificates modulo 53. -/
def e53_876 : Entry := ⟨((-530,-530,-265),(505,-590,170),(310,55,-730)),2,0,18⟩
/-- Rotation entry 877 in the panel certificates modulo 53. -/
def e53_877 : Entry := ⟨((-455,550,350),(-50,-455,650),(-650,-350,-295)),2,0,19⟩
/-- Rotation entry 878 in the panel certificates modulo 53. -/
def e53_878 : Entry := ⟨((230,-610,-455),(370,505,-490),(-665,70,-430)),2,0,20⟩
/-- Rotation entry 879 in the panel certificates modulo 53. -/
def e53_879 : Entry := ⟨((-670,-295,310),(370,-110,695),(215,-730,-230)),2,0,24⟩
/-- Rotation entry 880 in the panel certificates modulo 53. -/
def e53_880 : Entry := ⟨((-490,-505,370),(430,70,665),(455,-610,-230)),2,0,28⟩
/-- Rotation entry 881 in the panel certificates modulo 53. -/
def e53_881 : Entry := ⟨((-55,-790,70),(-190,-55,-770),(-770,70,185)),2,0,34⟩
/-- Rotation entry 882 in the panel certificates modulo 53. -/
def e53_882 : Entry := ⟨((-215,370,-670),(-730,110,295),(-230,-695,-310)),2,0,38⟩
/-- Rotation entry 883 in the panel certificates modulo 53. -/
def e53_883 : Entry := ⟨((-490,455,430),(505,610,-70),(-370,230,-665)),2,0,39⟩
/-- Rotation entry 884 in the panel certificates modulo 53. -/
def e53_884 : Entry := ⟨((-775,50,-170),(-170,-425,650),(-50,670,425)),2,0,41⟩
/-- Rotation entry 885 in the panel certificates modulo 53. -/
def e53_885 : Entry := ⟨((-670,-370,-215),(310,-695,230),(-295,110,730)),2,0,44⟩
/-- Rotation entry 886 in the panel certificates modulo 53. -/
def e53_886 : Entry := ⟨((-430,-490,-455),(665,-370,-230),(-70,-505,610)),2,0,50⟩
/-- Rotation entry 887 in the panel certificates modulo 53. -/
def e53_887 : Entry := ⟨((-350,-295,-650),(455,-650,50),(-550,-350,455)),3,0,10⟩
/-- Rotation entry 888 in the panel certificates modulo 53. -/
def e53_888 : Entry := ⟨((-455,-550,-350),(650,-350,-295),(-50,455,-650)),3,0,14⟩
/-- Rotation entry 889 in the panel certificates modulo 53. -/
def e53_889 : Entry := ⟨((-455,350,550),(-50,650,-455),(-650,-295,-350)),3,0,16⟩
/-- Rotation entry 890 in the panel certificates modulo 53. -/
def e53_890 : Entry := ⟨((230,-455,-610),(370,-490,505),(-665,-430,70)),3,0,18⟩
/-- Rotation entry 891 in the panel certificates modulo 53. -/
def e53_891 : Entry := ⟨((110,-695,-370),(730,230,-215),(-295,310,-670)),3,0,19⟩
/-- Rotation entry 892 in the panel certificates modulo 53. -/
def e53_892 : Entry := ⟨((-530,-265,-530),(505,170,-590),(310,-730,55)),3,0,20⟩
/-- Rotation entry 893 in the panel certificates modulo 53. -/
def e53_893 : Entry := ⟨((-370,-695,110),(215,-230,-730),(-670,310,-295)),3,0,27⟩
/-- Rotation entry 894 in the panel certificates modulo 53. -/
def e53_894 : Entry := ⟨((-370,-665,230),(505,-70,610),(-490,430,455)),3,0,34⟩
/-- Rotation entry 895 in the panel certificates modulo 53. -/
def e53_895 : Entry := ⟨((-775,-170,50),(-170,650,-425),(-50,425,670)),3,0,38⟩
/-- Rotation entry 896 in the panel certificates modulo 53. -/
def e53_896 : Entry := ⟨((-55,70,-790),(190,770,55),(-770,185,70)),3,0,39⟩
/-- Rotation entry 897 in the panel certificates modulo 53. -/
def e53_897 : Entry := ⟨((-215,-670,370),(-730,295,110),(-230,-310,-695)),3,0,41⟩
/-- Rotation entry 898 in the panel certificates modulo 53. -/
def e53_898 : Entry := ⟨((-430,-455,-490),(665,-230,-370),(-70,610,-505)),3,0,44⟩
/-- Rotation entry 899 in the panel certificates modulo 53. -/
def e53_899 : Entry := ⟨((-670,-215,-370),(310,230,-695),(-295,730,110)),3,0,50⟩
/-- Rotation entry 900 in the panel certificates modulo 53. -/
def e53_900 : Entry := ⟨((-792,69,0),(0,0,795),(-69,-792,0)),0,1,1⟩
/-- Rotation entry 901 in the panel certificates modulo 53. -/
def e53_901 : Entry := ⟨((-252,-636,405),(336,-477,-540),(-675,0,-420)),0,1,2⟩
/-- Rotation entry 902 in the panel certificates modulo 53. -/
def e53_902 : Entry := ⟨((-336,-648,-315),(27,336,-720),(720,-315,-120)),0,1,6⟩
/-- Rotation entry 903 in the panel certificates modulo 53. -/
def e53_903 : Entry := ⟨((-180,-765,-120),(204,72,-765),(-747,204,-180)),0,1,9⟩
/-- Rotation entry 904 in the panel certificates modulo 53. -/
def e53_904 : Entry := ⟨((-468,-324,555),(576,93,540),(-285,720,180)),0,1,12⟩
/-- Rotation entry 905 in the panel certificates modulo 53. -/
def e53_905 : Entry := ⟨((120,-315,-720),(504,-528,315),(-603,-504,120)),0,1,24⟩
/-- Rotation entry 906 in the panel certificates modulo 53. -/
def e53_906 : Entry := ⟨((-363,-684,180),(-180,285,720),(-684,288,-285)),0,1,28⟩
/-- Rotation entry 907 in the panel certificates modulo 53. -/
def e53_907 : Entry := ⟨((-252,405,-636),(336,-540,-477),(-675,-420,0)),0,2,1⟩
/-- Rotation entry 908 in the panel certificates modulo 53. -/
def e53_908 : Entry := ⟨((-792,0,69),(0,795,0),(-69,0,-792)),0,2,2⟩
/-- Rotation entry 909 in the panel certificates modulo 53. -/
def e53_909 : Entry := ⟨((-180,-120,-765),(204,-765,72),(-747,-180,204)),0,2,6⟩
/-- Rotation entry 910 in the panel certificates modulo 53. -/
def e53_910 : Entry := ⟨((-336,-315,-648),(27,-720,336),(720,-120,-315)),0,2,9⟩
/-- Rotation entry 911 in the panel certificates modulo 53. -/
def e53_911 : Entry := ⟨((-468,555,-324),(576,540,93),(-285,180,720)),0,2,10⟩
/-- Rotation entry 912 in the panel certificates modulo 53. -/
def e53_912 : Entry := ⟨((-363,180,-684),(-180,720,285),(-684,-285,288)),0,2,26⟩
/-- Rotation entry 913 in the panel certificates modulo 53. -/
def e53_913 : Entry := ⟨((120,-720,-315),(504,315,-528),(-603,120,-504)),0,2,27⟩
/-- Rotation entry 914 in the panel certificates modulo 53. -/
def e53_914 : Entry := ⟨((-530,265,530),(530,530,265),(-265,530,-530)),2,0,0⟩
/-- Rotation entry 915 in the panel certificates modulo 53. -/
def e53_915 : Entry := ⟨((-530,-530,265),(265,-530,-530),(530,-265,530)),1,0,0⟩
/-- Rotation entry 916 in the panel certificates modulo 53. -/
def e53_916 : Entry := ⟨((-530,530,265),(530,265,530),(-265,-530,530)),3,0,0⟩
/-- Rotation entry 917 in the panel certificates modulo 53. -/
def e53_917 : Entry := ⟨((-530,-106,583),(265,-742,106),(-530,-265,-530)),3,6,0⟩
/-- Rotation entry 918 in the panel certificates modulo 53. -/
def e53_918 : Entry := ⟨((-420,675,0),(675,420,0),(0,0,-795)),0,0,1⟩
/-- Rotation entry 919 in the panel certificates modulo 53. -/
def e53_919 : Entry := ⟨((-180,765,120),(-285,-180,720),(-720,-120,-315)),0,0,8⟩
/-- Rotation entry 920 in the panel certificates modulo 53. -/
def e53_920 : Entry := ⟨((-720,-180,-285),(120,-765,180),(315,-120,-720)),0,0,15⟩
/-- Rotation entry 921 in the panel certificates modulo 53. -/
def e53_921 : Entry := ⟨((-120,180,-765),(720,-285,-180),(315,720,120)),0,0,20⟩
/-- Rotation entry 922 in the panel certificates modulo 53. -/
def e53_922 : Entry := ⟨((-765,-120,-180),(-120,-315,720),(180,-720,-285)),0,0,26⟩
/-- Rotation entry 923 in the panel certificates modulo 53. -/
def e53_923 : Entry := ⟨((-405,660,-180),(420,405,540),(540,180,-555)),0,0,39⟩
/-- Rotation entry 924 in the panel certificates modulo 53. -/
def e53_924 : Entry := ⟨((-540,-555,-180),(-405,180,660),(-420,540,-405)),0,0,41⟩
/-- Rotation entry 925 in the panel certificates modulo 53. -/
def e53_925 : Entry := ⟨((180,-660,-405),(-540,-405,420),(-555,180,-540)),0,0,44⟩
/-- Rotation entry 926 in the panel certificates modulo 53. -/
def e53_926 : Entry := ⟨((-540,420,-405),(180,-405,-660),(555,540,-180)),0,0,50⟩
/-- Rotation entry 927 in the panel certificates modulo 53. -/
def e53_927 : Entry := ⟨((-505,530,310),(590,530,55),(-170,265,-730)),2,0,2⟩
/-- Rotation entry 928 in the panel certificates modulo 53. -/
def e53_928 : Entry := ⟨((-610,455,-230),(-505,-490,370),(-70,-430,-665)),2,0,9⟩
/-- Rotation entry 929 in the panel certificates modulo 53. -/
def e53_929 : Entry := ⟨((-295,350,-650),(650,455,-50),(350,-550,-455)),2,0,21⟩
/-- Rotation entry 930 in the panel certificates modulo 53. -/
def e53_930 : Entry := ⟨((-695,110,370),(230,730,215),(-310,295,-670)),3,0,11⟩
/-- Rotation entry 931 in the panel certificates modulo 53. -/
def e53_931 : Entry := ⟨((-684,-180,363),(285,-720,180),(-288,-285,-684)),0,2,11⟩
/-- Rotation entry 932 in the panel certificates modulo 53. -/
def e53_932 : Entry := ⟨((-747,180,204),(180,-120,765),(204,765,72)),0,2,12⟩
/-- Rotation entry 933 in the panel certificates modulo 53. -/
def e53_933 : Entry := ⟨((-120,-720,315),(504,-315,-528),(-603,-120,-504)),0,2,21⟩
/-- Rotation entry 934 in the panel certificates modulo 53. -/
def e53_934 : Entry := ⟨((405,180,-660),(12,765,216),(-684,120,-387)),0,2,34⟩
/-- Rotation entry 935 in the panel certificates modulo 53. -/
def e53_935 : Entry := ⟨((-420,-405,540),(189,540,552),(-648,420,-189)),0,2,38⟩
/-- Rotation entry 936 in the panel certificates modulo 53. -/
def e53_936 : Entry := ⟨((-405,684,-12),(-660,-387,216),(-180,-120,-765)),0,6,6⟩
/-- Rotation entry 937 in the panel certificates modulo 53. -/
def e53_937 : Entry := ⟨((315,336,-648),(120,-720,-315),(-720,27,-336)),0,6,27⟩
/-- Rotation entry 938 in the panel certificates modulo 53. -/
def e53_938 : Entry := ⟨((-420,-540,-405),(0,-477,636),(675,-336,-252)),0,6,34⟩
/-- Rotation entry 939 in the panel certificates modulo 53. -/
def e53_939 : Entry := ⟨((-675,252,-336),(0,636,477),(420,405,-540)),0,6,38⟩
/-- Rotation entry 940 in the panel certificates modulo 53. -/
def e53_940 : Entry := ⟨((-590,-505,-170),(-274,70,743),(-457,610,-226)),3,2,24⟩
/-- Rotation entry 941 in the panel certificates modulo 53. -/
def e53_941 : Entry := ⟨((265,-530,-530),(-530,-530,265),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 942 in the panel certificates modulo 53. -/
def e53_942 : Entry := ⟨((-636,477,0),(-477,-636,0),(0,0,-795)),0,1,0⟩
/-- Rotation entry 943 in the panel certificates modulo 53. -/
def e53_943 : Entry := ⟨((-477,0,-636),(-636,0,477),(0,795,0)),0,2,0⟩
/-- Rotation entry 944 in the panel certificates modulo 53. -/
def e53_944 : Entry := ⟨((0,477,-636),(795,0,0),(0,636,477)),0,6,0⟩
/-- Rotation entry 945 in the panel certificates modulo 53. -/
def e53_945 : Entry := ⟨((-675,0,-420),(0,-795,0),(-420,0,675)),0,0,2⟩
/-- Rotation entry 946 in the panel certificates modulo 53. -/
def e53_946 : Entry := ⟨((0,-795,0),(675,0,-420),(-420,0,-675)),0,0,3⟩
/-- Rotation entry 947 in the panel certificates modulo 53. -/
def e53_947 : Entry := ⟨((-180,120,-765),(285,-720,-180),(720,315,-120)),0,0,12⟩
/-- Rotation entry 948 in the panel certificates modulo 53. -/
def e53_948 : Entry := ⟨((-180,285,-720),(-120,720,315),(765,180,-120)),0,0,27⟩
/-- Rotation entry 949 in the panel certificates modulo 53. -/
def e53_949 : Entry := ⟨((-190,-55,-770),(-55,-790,70),(770,-70,-185)),2,0,34⟩
/-- Rotation entry 950 in the panel certificates modulo 53. -/
def e53_950 : Entry := ⟨((-505,370,-490),(-610,-230,455),(70,665,430)),3,0,6⟩
/-- Rotation entry 951 in the panel certificates modulo 53. -/
def e53_951 : Entry := ⟨((-765,-180,-120),(216,-660,-387),(12,405,-684)),0,2,28⟩
/-- Rotation entry 952 in the panel certificates modulo 53. -/
def e53_952 : Entry := ⟨((-99,660,-432),(-180,405,660),(-768,-180,-99)),0,2,50⟩
/-- Rotation entry 953 in the panel certificates modulo 53. -/
def e53_953 : Entry := ⟨((-555,-180,-540),(-540,405,420),(180,660,-405)),0,0,46⟩
/-- Rotation entry 954 in the panel certificates modulo 53. -/
def e53_954 : Entry := ⟨((180,-405,-660),(-540,420,-405),(-555,-540,180)),0,0,50⟩
/-- Rotation entry 955 in the panel certificates modulo 53. -/
def e53_955 : Entry := ⟨((-665,430,-70),(230,455,610),(370,490,-505)),2,0,15⟩
/-- Rotation entry 956 in the panel certificates modulo 53. -/
def e53_956 : Entry := ⟨((-55,-790,70),(190,55,770),(-770,70,185)),2,0,34⟩
/-- Rotation entry 957 in the panel certificates modulo 53. -/
def e53_957 : Entry := ⟨((-370,230,-665),(505,610,-70),(-490,455,430)),2,0,39⟩
/-- Rotation entry 958 in the panel certificates modulo 53. -/
def e53_958 : Entry := ⟨((-610,-230,455),(-505,370,-490),(-70,-665,-430)),3,0,6⟩
/-- Rotation entry 959 in the panel certificates modulo 53. -/
def e53_959 : Entry := ⟨((-720,180,-285),(-324,-555,468),(-93,540,576)),0,2,17⟩
/-- Rotation entry 960 in the panel certificates modulo 53. -/
def e53_960 : Entry := ⟨((-180,-720,285),(-684,285,288),(-363,-180,-684)),0,2,24⟩
/-- Rotation entry 961 in the panel certificates modulo 53. -/
def e53_961 : Entry := ⟨((-310,55,-730),(86,790,23),(-727,70,314)),3,2,15⟩
/-- Rotation entry 962 in the panel certificates modulo 53. -/
def e53_962 : Entry := ⟨((-530,583,-106),(265,106,-742),(-530,-530,-265)),2,5,0⟩
/-- Rotation entry 963 in the panel certificates modulo 53. -/
def e53_963 : Entry := ⟨((-420,0,675),(675,0,420),(0,-795,0)),0,0,2⟩
/-- Rotation entry 964 in the panel certificates modulo 53. -/
def e53_964 : Entry := ⟨((-720,-285,-180),(120,180,-765),(315,-720,-120)),0,0,13⟩
/-- Rotation entry 965 in the panel certificates modulo 53. -/
def e53_965 : Entry := ⟨((-120,-765,180),(720,-180,-285),(315,120,720)),0,0,18⟩
/-- Rotation entry 966 in the panel certificates modulo 53. -/
def e53_966 : Entry := ⟨((-765,-180,-120),(-120,720,-315),(180,-285,-720)),0,0,28⟩
/-- Rotation entry 967 in the panel certificates modulo 53. -/
def e53_967 : Entry := ⟨((-405,-180,660),(420,540,405),(540,-555,180)),0,0,34⟩
/-- Rotation entry 968 in the panel certificates modulo 53. -/
def e53_968 : Entry := ⟨((-405,420,-540),(180,-540,-555),(-660,-405,180)),0,0,37⟩
/-- Rotation entry 969 in the panel certificates modulo 53. -/
def e53_969 : Entry := ⟨((-540,-180,-555),(-405,660,180),(-420,-405,540)),0,0,38⟩
/-- Rotation entry 970 in the panel certificates modulo 53. -/
def e53_970 : Entry := ⟨((-540,-405,420),(180,-660,-405),(555,-180,540)),0,0,44⟩
/-- Rotation entry 971 in the panel certificates modulo 53. -/
def e53_971 : Entry := ⟨((-695,370,110),(230,215,730),(-310,-670,295)),2,0,8⟩
/-- Rotation entry 972 in the panel certificates modulo 53. -/
def e53_972 : Entry := ⟨((-505,310,530),(590,55,530),(-170,-730,265)),3,0,1⟩
/-- Rotation entry 973 in the panel certificates modulo 53. -/
def e53_973 : Entry := ⟨((-70,-665,-430),(-505,370,-490),(-610,-230,455)),3,0,6⟩
/-- Rotation entry 974 in the panel certificates modulo 53. -/
def e53_974 : Entry := ⟨((-295,-650,350),(650,-50,455),(350,-455,-550)),3,0,23⟩
/-- Rotation entry 975 in the panel certificates modulo 53. -/
def e53_975 : Entry := ⟨((-684,363,-180),(285,180,-720),(-288,-684,-285)),0,1,8⟩
/-- Rotation entry 976 in the panel certificates modulo 53. -/
def e53_976 : Entry := ⟨((-747,204,180),(180,765,-120),(204,72,765)),0,1,10⟩
/-- Rotation entry 977 in the panel certificates modulo 53. -/
def e53_977 : Entry := ⟨((-120,315,-720),(504,-528,-315),(-603,-504,-120)),0,1,23⟩
/-- Rotation entry 978 in the panel certificates modulo 53. -/
def e53_978 : Entry := ⟨((405,-660,180),(12,216,765),(-684,-387,120)),0,1,39⟩
/-- Rotation entry 979 in the panel certificates modulo 53. -/
def e53_979 : Entry := ⟨((-420,540,-405),(189,552,540),(-648,-189,420)),0,1,41⟩
/-- Rotation entry 980 in the panel certificates modulo 53. -/
def e53_980 : Entry := ⟨((-405,-12,684),(-660,216,-387),(-180,-765,-120)),0,5,9⟩
/-- Rotation entry 981 in the panel certificates modulo 53. -/
def e53_981 : Entry := ⟨((315,-648,336),(120,-315,-720),(-720,-336,27)),0,5,24⟩
/-- Rotation entry 982 in the panel certificates modulo 53. -/
def e53_982 : Entry := ⟨((-420,-405,-540),(0,636,-477),(675,-252,-336)),0,5,39⟩
/-- Rotation entry 983 in the panel certificates modulo 53. -/
def e53_983 : Entry := ⟨((-675,-336,252),(0,477,636),(420,-540,405)),0,5,41⟩
/-- Rotation entry 984 in the panel certificates modulo 53. -/
def e53_984 : Entry := ⟨((-103,-754,-230),(446,-247,610),(650,50,-455)),2,1,26⟩
/-- Rotation entry 985 in the panel certificates modulo 53. -/
def e53_985 : Entry := ⟨((-477,-636,0),(-636,477,0),(0,0,795)),0,1,0⟩
/-- Rotation entry 986 in the panel certificates modulo 53. -/
def e53_986 : Entry := ⟨((-665,-70,430),(230,610,455),(370,-505,490)),3,0,13⟩
/-- Rotation entry 987 in the panel certificates modulo 53. -/
def e53_987 : Entry := ⟨((-720,-285,180),(-324,468,-555),(-93,576,540)),0,1,14⟩
/-- Rotation entry 988 in the panel certificates modulo 53. -/
def e53_988 : Entry := ⟨((-180,285,-720),(-684,288,285),(-363,-684,-180)),0,1,27⟩
/-- Rotation entry 989 in the panel certificates modulo 53. -/
def e53_989 : Entry := ⟨((-310,-730,55),(86,23,790),(-727,314,70)),2,1,13⟩
/-- Rotation entry 990 in the panel certificates modulo 53. -/
def e53_990 : Entry := ⟨((0,-636,477),(795,0,0),(0,477,636)),0,5,0⟩
/-- Rotation entry 991 in the panel certificates modulo 53. -/
def e53_991 : Entry := ⟨((-675,-420,0),(0,0,-795),(-420,675,0)),0,0,1⟩
/-- Rotation entry 992 in the panel certificates modulo 53. -/
def e53_992 : Entry := ⟨((0,0,-795),(675,-420,0),(-420,-675,0)),0,0,4⟩
/-- Rotation entry 993 in the panel certificates modulo 53. -/
def e53_993 : Entry := ⟨((-180,-720,285),(-120,315,720),(765,-120,180)),0,0,24⟩
/-- Rotation entry 994 in the panel certificates modulo 53. -/
def e53_994 : Entry := ⟨((-505,-490,370),(-610,455,-230),(70,430,665)),2,0,9⟩
/-- Rotation entry 995 in the panel certificates modulo 53. -/
def e53_995 : Entry := ⟨((-190,-770,-55),(-55,70,-790),(770,-185,-70)),3,0,39⟩
/-- Rotation entry 996 in the panel certificates modulo 53. -/
def e53_996 : Entry := ⟨((-765,-120,-180),(216,-387,-660),(12,-684,405)),0,1,26⟩
/-- Rotation entry 997 in the panel certificates modulo 53. -/
def e53_997 : Entry := ⟨((-99,-432,660),(-180,660,405),(-768,-99,-180)),0,1,44⟩
/-- Rotation entry 998 in the panel certificates modulo 53. -/
def e53_998 : Entry := ⟨((-590,-170,-505),(-274,743,70),(-457,-226,610)),2,1,27⟩
/-- Rotation entry 999 in the panel certificates modulo 53. -/
def e53_999 : Entry := ⟨((477,636,0),(0,0,-795),(-636,477,0)),0,1,0⟩
/-- Rotation entry 1000 in the panel certificates modulo 53. -/
def e53_1000 : Entry := ⟨((477,0,636),(0,-795,0),(-636,0,477)),0,2,0⟩
/-- Rotation entry 1001 in the panel certificates modulo 53. -/
def e53_1001 : Entry := ⟨((-477,636,0),(0,0,-795),(636,477,0)),0,4,0⟩
/-- Rotation entry 1002 in the panel certificates modulo 53. -/
def e53_1002 : Entry := ⟨((530,530,-265),(583,-530,106),(106,265,742)),1,3,0⟩
/-- Rotation entry 1003 in the panel certificates modulo 53. -/
def e53_1003 : Entry := ⟨((583,530,106),(530,-530,-265),(106,-265,742)),3,3,0⟩
/-- Rotation entry 1004 in the panel certificates modulo 53. -/
def e53_1004 : Entry := ⟨((265,-106,742),(530,-530,-265),(530,583,-106)),3,5,0⟩
/-- Rotation entry 1005 in the panel certificates modulo 53. -/
def e53_1005 : Entry := ⟨((530,106,583),(265,-742,-106),(530,265,-530)),4,5,0⟩
/-- Rotation entry 1006 in the panel certificates modulo 53. -/
def e53_1006 : Entry := ⟨((285,720,180),(-720,315,-120),(180,120,-765)),0,0,5⟩
/-- Rotation entry 1007 in the panel certificates modulo 53. -/
def e53_1007 : Entry := ⟨((285,720,-180),(720,-315,-120),(-180,-120,-765)),0,0,6⟩
/-- Rotation entry 1008 in the panel certificates modulo 53. -/
def e53_1008 : Entry := ⟨((285,180,720),(-720,-120,315),(180,-765,120)),0,0,7⟩
/-- Rotation entry 1009 in the panel certificates modulo 53. -/
def e53_1009 : Entry := ⟨((-285,720,-180),(-180,120,765),(720,315,120)),0,0,11⟩
/-- Rotation entry 1010 in the panel certificates modulo 53. -/
def e53_1010 : Entry := ⟨((-120,765,-180),(-315,120,720),(720,180,285)),0,0,15⟩
/-- Rotation entry 1011 in the panel certificates modulo 53. -/
def e53_1011 : Entry := ⟨((180,285,720),(-120,-720,315),(765,-180,-120)),0,0,21⟩
/-- Rotation entry 1012 in the panel certificates modulo 53. -/
def e53_1012 : Entry := ⟨((120,720,315),(-765,180,-120),(-180,-285,720)),0,0,22⟩
/-- Rotation entry 1013 in the panel certificates modulo 53. -/
def e53_1013 : Entry := ⟨((120,-315,720),(765,-120,-180),(180,720,285)),0,0,23⟩
/-- Rotation entry 1014 in the panel certificates modulo 53. -/
def e53_1014 : Entry := ⟨((-120,315,720),(765,-120,180),(180,720,-285)),0,0,24⟩
/-- Rotation entry 1015 in the panel certificates modulo 53. -/
def e53_1015 : Entry := ⟨((120,315,720),(-765,-120,180),(-180,720,-285)),0,0,25⟩
/-- Rotation entry 1016 in the panel certificates modulo 53. -/
def e53_1016 : Entry := ⟨((-180,720,285),(120,315,-720),(-765,-120,-180)),0,0,26⟩
/-- Rotation entry 1017 in the panel certificates modulo 53. -/
def e53_1017 : Entry := ⟨((-120,720,315),(-180,285,-720),(-765,-180,120)),0,0,27⟩
/-- Rotation entry 1018 in the panel certificates modulo 53. -/
def e53_1018 : Entry := ⟨((-180,285,720),(120,-720,315),(-765,-180,-120)),0,0,28⟩
/-- Rotation entry 1019 in the panel certificates modulo 53. -/
def e53_1019 : Entry := ⟨((0,675,420),(-795,0,0),(0,-420,675)),0,0,29⟩
/-- Rotation entry 1020 in the panel certificates modulo 53. -/
def e53_1020 : Entry := ⟨((0,420,675),(-795,0,0),(0,675,-420)),0,0,30⟩
/-- Rotation entry 1021 in the panel certificates modulo 53. -/
def e53_1021 : Entry := ⟨((405,660,180),(540,-180,-555),(-420,405,-540)),0,0,31⟩
/-- Rotation entry 1022 in the panel certificates modulo 53. -/
def e53_1022 : Entry := ⟨((-660,180,405),(-180,555,-540),(405,540,420)),0,0,33⟩
/-- Rotation entry 1023 in the panel certificates modulo 53. -/
def e53_1023 : Entry := ⟨((-405,-180,660),(540,-555,180),(420,540,405)),0,0,34⟩
/-- Rotation entry 1024 in the panel certificates modulo 53. -/
def e53_1024 : Entry := ⟨((405,-180,660),(-540,-555,180),(-420,540,405)),0,0,35⟩
/-- Rotation entry 1025 in the panel certificates modulo 53. -/
def e53_1025 : Entry := ⟨((660,180,405),(180,555,-540),(-405,540,420)),0,0,36⟩
/-- Rotation entry 1026 in the panel certificates modulo 53. -/
def e53_1026 : Entry := ⟨((-405,660,180),(-540,-180,-555),(420,405,-540)),0,0,38⟩
/-- Rotation entry 1027 in the panel certificates modulo 53. -/
def e53_1027 : Entry := ⟨((-405,660,-180),(540,180,-555),(420,405,540)),0,0,39⟩
/-- Rotation entry 1028 in the panel certificates modulo 53. -/
def e53_1028 : Entry := ⟨((405,180,660),(540,-555,-180),(-420,-540,405)),0,0,40⟩
/-- Rotation entry 1029 in the panel certificates modulo 53. -/
def e53_1029 : Entry := ⟨((540,555,180),(420,-540,405),(-405,180,660)),0,0,41⟩
/-- Rotation entry 1030 in the panel certificates modulo 53. -/
def e53_1030 : Entry := ⟨((405,660,-180),(-540,180,-555),(-420,405,540)),0,0,42⟩
/-- Rotation entry 1031 in the panel certificates modulo 53. -/
def e53_1031 : Entry := ⟨((180,405,660),(-555,540,-180),(540,420,-405)),0,0,43⟩
/-- Rotation entry 1032 in the panel certificates modulo 53. -/
def e53_1032 : Entry := ⟨((540,420,405),(555,-540,-180),(180,405,-660)),0,0,45⟩
/-- Rotation entry 1033 in the panel certificates modulo 53. -/
def e53_1033 : Entry := ⟨((540,405,420),(555,-180,-540),(180,-660,405)),0,0,47⟩
/-- Rotation entry 1034 in the panel certificates modulo 53. -/
def e53_1034 : Entry := ⟨((180,660,405),(-555,-180,540),(540,-405,420)),0,0,49⟩
/-- Rotation entry 1035 in the panel certificates modulo 53. -/
def e53_1035 : Entry := ⟨((-660,405,180),(-180,-540,555),(405,420,540)),0,0,51⟩
/-- Rotation entry 1036 in the panel certificates modulo 53. -/
def e53_1036 : Entry := ⟨((660,-180,405),(-405,-540,420),(180,-555,-540)),0,0,52⟩
/-- Rotation entry 1037 in the panel certificates modulo 53. -/
def e53_1037 : Entry := ⟨((405,-540,420),(-660,-180,405),(180,555,540)),0,0,53⟩
/-- Rotation entry 1038 in the panel certificates modulo 53. -/
def e53_1038 : Entry := ⟨((660,405,180),(180,-540,555),(-405,420,540)),0,0,54⟩
/-- Rotation entry 1039 in the panel certificates modulo 53. -/
def e53_1039 : Entry := ⟨((295,310,670),(-110,-695,370),(730,-230,-215)),1,0,13⟩
/-- Rotation entry 1040 in the panel certificates modulo 53. -/
def e53_1040 : Entry := ⟨((-665,430,70),(-230,-455,610),(370,490,505)),1,0,16⟩
/-- Rotation entry 1041 in the panel certificates modulo 53. -/
def e53_1041 : Entry := ⟨((650,-295,350),(-50,-650,-455),(455,350,-550)),1,0,18⟩
/-- Rotation entry 1042 in the panel certificates modulo 53. -/
def e53_1042 : Entry := ⟨((650,350,-295),(-50,-455,-650),(455,-550,350)),1,0,20⟩
/-- Rotation entry 1043 in the panel certificates modulo 53. -/
def e53_1043 : Entry := ⟨((425,650,170),(50,170,-775),(-670,425,50)),1,0,44⟩
/-- Rotation entry 1044 in the panel certificates modulo 53. -/
def e53_1044 : Entry := ⟨((70,610,505),(430,-455,490),(-665,-230,370)),1,0,46⟩
/-- Rotation entry 1045 in the panel certificates modulo 53. -/
def e53_1045 : Entry := ⟨((425,170,650),(50,-775,170),(-670,50,425)),1,0,50⟩
/-- Rotation entry 1046 in the panel certificates modulo 53. -/
def e53_1046 : Entry := ⟨((310,505,530),(730,-170,-265),(55,-590,530)),2,0,1⟩
/-- Rotation entry 1047 in the panel certificates modulo 53. -/
def e53_1047 : Entry := ⟨((230,215,730),(-695,370,110),(310,670,-295)),2,0,8⟩
/-- Rotation entry 1048 in the panel certificates modulo 53. -/
def e53_1048 : Entry := ⟨((110,695,370),(-295,-310,670),(-730,230,-215)),2,0,14⟩
/-- Rotation entry 1049 in the panel certificates modulo 53. -/
def e53_1049 : Entry := ⟨((730,-215,230),(110,-370,-695),(295,670,-310)),2,0,16⟩
/-- Rotation entry 1050 in the panel certificates modulo 53. -/
def e53_1050 : Entry := ⟨((-505,590,-170),(-310,-55,730),(530,530,265)),2,0,18⟩
/-- Rotation entry 1051 in the panel certificates modulo 53. -/
def e53_1051 : Entry := ⟨((370,505,-490),(230,-610,-455),(665,-70,430)),2,0,20⟩
/-- Rotation entry 1052 in the panel certificates modulo 53. -/
def e53_1052 : Entry := ⟨((70,-185,770),(790,70,-55),(-55,770,190)),2,0,46⟩
/-- Rotation entry 1053 in the panel certificates modulo 53. -/
def e53_1053 : Entry := ⟨((-50,775,170),(-425,-170,650),(670,-50,425)),2,0,48⟩
/-- Rotation entry 1054 in the panel certificates modulo 53. -/
def e53_1054 : Entry := ⟨((265,530,530),(-730,55,310),(-170,590,-505)),4,0,8⟩
/-- Rotation entry 1055 in the panel certificates modulo 53. -/
def e53_1055 : Entry := ⟨((550,350,455),(455,-650,-50),(-350,-295,650)),4,0,9⟩
/-- Rotation entry 1056 in the panel certificates modulo 53. -/
def e53_1056 : Entry := ⟨((-370,505,490),(230,610,-455),(665,70,430)),4,0,14⟩
/-- Rotation entry 1057 in the panel certificates modulo 53. -/
def e53_1057 : Entry := ⟨((530,-530,265),(310,-55,-730),(505,590,170)),4,0,16⟩
/-- Rotation entry 1058 in the panel certificates modulo 53. -/
def e53_1058 : Entry := ⟨((665,430,70),(230,-455,610),(-370,490,505)),4,0,17⟩
/-- Rotation entry 1059 in the panel certificates modulo 53. -/
def e53_1059 : Entry := ⟨((530,265,-530),(310,-730,-55),(505,170,590)),4,0,19⟩
/-- Rotation entry 1060 in the panel certificates modulo 53. -/
def e53_1060 : Entry := ⟨((670,-370,215),(295,110,-730),(310,695,230)),4,0,46⟩
/-- Rotation entry 1061 in the panel certificates modulo 53. -/
def e53_1061 : Entry := ⟨((670,215,-370),(295,-730,110),(310,230,695)),4,0,48⟩
/-- Rotation entry 1062 in the panel certificates modulo 53. -/
def e53_1062 : Entry := ⟨((675,420,0),(252,-405,-636),(336,-540,477)),0,3,1⟩
/-- Rotation entry 1063 in the panel certificates modulo 53. -/
def e53_1063 : Entry := ⟨((576,540,-93),(-285,180,-720),(-468,555,324)),0,3,9⟩
/-- Rotation entry 1064 in the panel certificates modulo 53. -/
def e53_1064 : Entry := ⟨((-285,720,180),(288,285,-684),(684,180,363)),0,3,12⟩
/-- Rotation entry 1065 in the panel certificates modulo 53. -/
def e53_1065 : Entry := ⟨((-315,720,120),(-528,-315,504),(504,120,603)),0,3,13⟩
/-- Rotation entry 1066 in the panel certificates modulo 53. -/
def e53_1066 : Entry := ⟨((-315,-120,720),(336,-720,27),(648,315,336)),0,3,17⟩
/-- Rotation entry 1067 in the panel certificates modulo 53. -/
def e53_1067 : Entry := ⟨((93,-540,576),(-720,180,285),(324,555,468)),0,3,18⟩
/-- Rotation entry 1068 in the panel certificates modulo 53. -/
def e53_1068 : Entry := ⟨((684,405,-12),(-120,180,-765),(-387,660,216)),0,3,20⟩
/-- Rotation entry 1069 in the panel certificates modulo 53. -/
def e53_1069 : Entry := ⟨((540,405,-420),(-189,-420,-648),(-552,540,-189)),0,3,44⟩
/-- Rotation entry 1070 in the panel certificates modulo 53. -/
def e53_1070 : Entry := ⟨((405,252,636),(-540,-336,477),(420,-675,0)),0,5,1⟩
/-- Rotation entry 1071 in the panel certificates modulo 53. -/
def e53_1071 : Entry := ⟨((660,216,-387),(405,-12,684),(-180,765,120)),0,5,8⟩
/-- Rotation entry 1072 in the panel certificates modulo 53. -/
def e53_1072 : Entry := ⟨((180,765,120),(-405,-12,684),(-660,216,-387)),0,5,9⟩
/-- Rotation entry 1073 in the panel certificates modulo 53. -/
def e53_1073 : Entry := ⟨((-180,684,-363),(-285,288,684),(720,285,180)),0,5,13⟩
/-- Rotation entry 1074 in the panel certificates modulo 53. -/
def e53_1074 : Entry := ⟨((120,180,765),(-180,-747,204),(-765,204,72)),0,5,14⟩
/-- Rotation entry 1075 in the panel certificates modulo 53. -/
def e53_1075 : Entry := ⟨((720,-180,285),(285,684,-288),(-180,363,684)),0,5,17⟩
/-- Rotation entry 1076 in the panel certificates modulo 53. -/
def e53_1076 : Entry := ⟨((-120,180,765),(180,-747,204),(765,204,72)),0,5,19⟩
/-- Rotation entry 1077 in the panel certificates modulo 53. -/
def e53_1077 : Entry := ⟨((120,684,387),(180,-405,660),(-765,12,216)),0,5,48⟩
/-- Rotation entry 1078 in the panel certificates modulo 53. -/
def e53_1078 : Entry := ⟨((555,540,-180),(540,-579,-72),(180,72,771)),0,5,50⟩
/-- Rotation entry 1079 in the panel certificates modulo 53. -/
def e53_1079 : Entry := ⟨((743,170,226),(-70,-505,610),(274,-590,-457)),2,3,50⟩
/-- Rotation entry 1080 in the panel certificates modulo 53. -/
def e53_1080 : Entry := ⟨((610,247,446),(-455,-50,650),(230,-754,103)),2,5,12⟩
/-- Rotation entry 1081 in the panel certificates modulo 53. -/
def e53_1081 : Entry := ⟨((-477,0,636),(0,-795,0),(636,0,477)),0,3,0⟩
/-- Rotation entry 1082 in the panel certificates modulo 53. -/
def e53_1082 : Entry := ⟨((265,742,-106),(530,-265,-530),(530,-106,583)),2,6,0⟩
/-- Rotation entry 1083 in the panel certificates modulo 53. -/
def e53_1083 : Entry := ⟨((-265,742,-106),(-530,-265,-530),(-530,-106,583)),3,6,0⟩
/-- Rotation entry 1084 in the panel certificates modulo 53. -/
def e53_1084 : Entry := ⟨((530,583,106),(265,-106,-742),(530,-530,265)),4,6,0⟩
/-- Rotation entry 1085 in the panel certificates modulo 53. -/
def e53_1085 : Entry := ⟨((-120,-180,765),(-315,720,120),(720,285,180)),0,0,13⟩
/-- Rotation entry 1086 in the panel certificates modulo 53. -/
def e53_1086 : Entry := ⟨((-120,-315,720),(-765,-120,-180),(-180,720,285)),0,0,26⟩
/-- Rotation entry 1087 in the panel certificates modulo 53. -/
def e53_1087 : Entry := ⟨((-405,180,660),(-540,-555,-180),(420,-540,405)),0,0,41⟩
/-- Rotation entry 1088 in the panel certificates modulo 53. -/
def e53_1088 : Entry := ⟨((-550,350,455),(-455,-650,-50),(350,-295,650)),1,0,8⟩
/-- Rotation entry 1089 in the panel certificates modulo 53. -/
def e53_1089 : Entry := ⟨((-665,70,430),(-230,610,-455),(370,505,490)),1,0,19⟩
/-- Rotation entry 1090 in the panel certificates modulo 53. -/
def e53_1090 : Entry := ⟨((-170,775,-50),(425,50,-670),(650,170,425)),1,0,37⟩
/-- Rotation entry 1091 in the panel certificates modulo 53. -/
def e53_1091 : Entry := ⟨((-170,-50,775),(425,-670,50),(650,425,170)),1,0,52⟩
/-- Rotation entry 1092 in the panel certificates modulo 53. -/
def e53_1092 : Entry := ⟨((695,110,370),(310,295,-670),(-230,730,215)),2,0,6⟩
/-- Rotation entry 1093 in the panel certificates modulo 53. -/
def e53_1093 : Entry := ⟨((185,770,70),(70,55,-790),(770,-190,55)),2,0,37⟩
/-- Rotation entry 1094 in the panel certificates modulo 53. -/
def e53_1094 : Entry := ⟨((-425,-170,650),(-670,50,-425),(-50,775,170)),2,0,48⟩
/-- Rotation entry 1095 in the panel certificates modulo 53. -/
def e53_1095 : Entry := ⟨((370,670,215),(-695,310,230),(-110,295,-730)),2,0,52⟩
/-- Rotation entry 1096 in the panel certificates modulo 53. -/
def e53_1096 : Entry := ⟨((120,504,-603),(-720,315,120),(315,528,504)),0,5,6⟩
/-- Rotation entry 1097 in the panel certificates modulo 53. -/
def e53_1097 : Entry := ⟨((180,120,765),(-405,684,-12),(-660,-387,216)),0,6,6⟩
/-- Rotation entry 1098 in the panel certificates modulo 53. -/
def e53_1098 : Entry := ⟨((-120,603,-504),(-720,120,315),(315,504,528)),0,6,9⟩
/-- Rotation entry 1099 in the panel certificates modulo 53. -/
def e53_1099 : Entry := ⟨((720,285,-180),(285,-288,684),(-180,684,363)),0,6,14⟩
/-- Rotation entry 1100 in the panel certificates modulo 53. -/
def e53_1100 : Entry := ⟨((120,765,180),(-180,204,-747),(-765,72,204)),0,6,17⟩
/-- Rotation entry 1101 in the panel certificates modulo 53. -/
def e53_1101 : Entry := ⟨((-285,720,-180),(-720,-315,-120),(180,-120,-765)),0,0,11⟩
/-- Rotation entry 1102 in the panel certificates modulo 53. -/
def e53_1102 : Entry := ⟨((720,180,-285),(120,-765,-180),(-315,120,-720)),0,0,16⟩
/-- Rotation entry 1103 in the panel certificates modulo 53. -/
def e53_1103 : Entry := ⟨((0,420,675),(795,0,0),(0,675,-420)),0,0,30⟩
/-- Rotation entry 1104 in the panel certificates modulo 53. -/
def e53_1104 : Entry := ⟨((-180,660,405),(555,-180,540),(-540,-405,420)),0,0,44⟩
/-- Rotation entry 1105 in the panel certificates modulo 53. -/
def e53_1105 : Entry := ⟨((-540,420,405),(-555,-540,-180),(-180,405,-660)),0,0,48⟩
/-- Rotation entry 1106 in the panel certificates modulo 53. -/
def e53_1106 : Entry := ⟨((-430,455,-490),(-665,-230,370),(70,610,505)),1,0,46⟩
/-- Rotation entry 1107 in the panel certificates modulo 53. -/
def e53_1107 : Entry := ⟨((230,665,-370),(-610,-70,-505),(455,-430,-490)),1,0,53⟩
/-- Rotation entry 1108 in the panel certificates modulo 53. -/
def e53_1108 : Entry := ⟨((-310,530,505),(55,-530,590),(730,265,170)),2,0,3⟩
/-- Rotation entry 1109 in the panel certificates modulo 53. -/
def e53_1109 : Entry := ⟨((-110,295,-730),(-695,310,230),(370,670,215)),2,0,52⟩
/-- Rotation entry 1110 in the panel certificates modulo 53. -/
def e53_1110 : Entry := ⟨((70,790,-55),(-770,55,-190),(-185,70,770)),2,0,53⟩
/-- Rotation entry 1111 in the panel certificates modulo 53. -/
def e53_1111 : Entry := ⟨((477,0,-636),(-540,420,-405),(336,675,252)),0,3,50⟩
/-- Rotation entry 1112 in the panel certificates modulo 53. -/
def e53_1112 : Entry := ⟨((405,636,-252),(-420,0,-675),(540,-477,-336)),0,5,3⟩
/-- Rotation entry 1113 in the panel certificates modulo 53. -/
def e53_1113 : Entry := ⟨((285,684,-288),(720,-180,285),(180,-363,-684)),0,5,17⟩
/-- Rotation entry 1114 in the panel certificates modulo 53. -/
def e53_1114 : Entry := ⟨((-185,406,658),(-770,-158,-119),(70,-665,430)),1,5,12⟩
/-- Rotation entry 1115 in the panel certificates modulo 53. -/
def e53_1115 : Entry := ⟨((530,265,-530),(530,106,583),(-265,742,106)),4,5,0⟩
/-- Rotation entry 1116 in the panel certificates modulo 53. -/
def e53_1116 : Entry := ⟨((-540,405,420),(-555,-180,-540),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 1117 in the panel certificates modulo 53. -/
def e53_1117 : Entry := ⟨((-185,70,770),(-70,-790,55),(-770,55,-190)),2,0,53⟩
/-- Rotation entry 1118 in the panel certificates modulo 53. -/
def e53_1118 : Entry := ⟨((55,530,590),(-310,-530,505),(730,-265,170)),4,0,3⟩
/-- Rotation entry 1119 in the panel certificates modulo 53. -/
def e53_1119 : Entry := ⟨((665,70,430),(230,610,-455),(-370,505,490)),4,0,14⟩
/-- Rotation entry 1120 in the panel certificates modulo 53. -/
def e53_1120 : Entry := ⟨((-295,670,310),(110,370,-695),(-730,-215,-230)),4,0,18⟩
/-- Rotation entry 1121 in the panel certificates modulo 53. -/
def e53_1121 : Entry := ⟨((170,-50,775),(-425,-670,50),(-650,425,170)),4,0,53⟩
/-- Rotation entry 1122 in the panel certificates modulo 53. -/
def e53_1122 : Entry := ⟨((93,540,576),(324,-555,468),(720,180,-285)),0,3,16⟩
/-- Rotation entry 1123 in the panel certificates modulo 53. -/
def e53_1123 : Entry := ⟨((-432,660,-99),(-660,-405,180),(-99,-180,-768)),0,3,37⟩
/-- Rotation entry 1124 in the panel certificates modulo 53. -/
def e53_1124 : Entry := ⟨((-583,530,106),(-530,-530,-265),(-106,-265,742)),2,2,0⟩
/-- Rotation entry 1125 in the panel certificates modulo 53. -/
def e53_1125 : Entry := ⟨((-530,530,-265),(-583,-530,106),(-106,265,742)),4,2,0⟩
/-- Rotation entry 1126 in the panel certificates modulo 53. -/
def e53_1126 : Entry := ⟨((0,675,420),(795,0,0),(0,-420,675)),0,0,29⟩
/-- Rotation entry 1127 in the panel certificates modulo 53. -/
def e53_1127 : Entry := ⟨((420,540,405),(-405,-180,660),(-540,555,-180)),0,0,34⟩
/-- Rotation entry 1128 in the panel certificates modulo 53. -/
def e53_1128 : Entry := ⟨((505,490,370),(-70,-430,665),(-610,455,230)),1,0,10⟩
/-- Rotation entry 1129 in the panel certificates modulo 53. -/
def e53_1129 : Entry := ⟨((295,670,310),(-110,370,-695),(730,-215,-230)),1,0,15⟩
/-- Rotation entry 1130 in the panel certificates modulo 53. -/
def e53_1130 : Entry := ⟨((-170,505,590),(265,-530,530),(730,310,-55)),2,0,5⟩
/-- Rotation entry 1131 in the panel certificates modulo 53. -/
def e53_1131 : Entry := ⟨((170,590,505),(265,-530,530),(-730,-55,310)),2,0,10⟩
/-- Rotation entry 1132 in the panel certificates modulo 53. -/
def e53_1132 : Entry := ⟨((590,55,530),(-505,310,530),(170,730,-265)),3,0,1⟩
/-- Rotation entry 1133 in the panel certificates modulo 53. -/
def e53_1133 : Entry := ⟨((-310,505,530),(-730,-170,-265),(-55,-590,530)),3,0,4⟩
/-- Rotation entry 1134 in the panel certificates modulo 53. -/
def e53_1134 : Entry := ⟨((-170,590,505),(-265,-530,530),(730,-55,310)),3,0,7⟩
/-- Rotation entry 1135 in the panel certificates modulo 53. -/
def e53_1135 : Entry := ⟨((170,505,590),(-265,-530,530),(-730,310,-55)),3,0,12⟩
/-- Rotation entry 1136 in the panel certificates modulo 53. -/
def e53_1136 : Entry := ⟨((505,590,-170),(310,-55,730),(-530,530,265)),3,0,15⟩
/-- Rotation entry 1137 in the panel certificates modulo 53. -/
def e53_1137 : Entry := ⟨((-50,650,-455),(-455,350,550),(650,295,350)),3,0,16⟩
/-- Rotation entry 1138 in the panel certificates modulo 53. -/
def e53_1138 : Entry := ⟨((185,70,770),(70,-790,55),(770,55,-190)),3,0,52⟩
/-- Rotation entry 1139 in the panel certificates modulo 53. -/
def e53_1139 : Entry := ⟨((-505,490,370),(70,-430,665),(610,455,230)),4,0,7⟩
/-- Rotation entry 1140 in the panel certificates modulo 53. -/
def e53_1140 : Entry := ⟨((-310,670,295),(230,-215,730),(695,370,-110)),4,0,10⟩
/-- Rotation entry 1141 in the panel certificates modulo 53. -/
def e53_1141 : Entry := ⟨((336,540,-477),(675,-420,0),(252,405,636)),0,2,4⟩
/-- Rotation entry 1142 in the panel certificates modulo 53. -/
def e53_1142 : Entry := ⟨((336,-315,648),(720,120,-315),(27,720,336)),0,2,7⟩
/-- Rotation entry 1143 in the panel certificates modulo 53. -/
def e53_1143 : Entry := ⟨((576,540,93),(468,-555,324),(285,-180,-720)),0,2,10⟩
/-- Rotation entry 1144 in the panel certificates modulo 53. -/
def e53_1144 : Entry := ⟨((-93,540,576),(-324,-555,468),(-720,180,-285)),0,2,17⟩
/-- Rotation entry 1145 in the panel certificates modulo 53. -/
def e53_1145 : Entry := ⟨((-336,720,27),(-315,-120,-720),(648,315,-336)),0,2,18⟩
/-- Rotation entry 1146 in the panel certificates modulo 53. -/
def e53_1146 : Entry := ⟨((684,405,12),(387,-660,216),(120,-180,-765)),0,2,19⟩
/-- Rotation entry 1147 in the panel certificates modulo 53. -/
def e53_1147 : Entry := ⟨((-576,540,93),(-468,-555,324),(-285,-180,-720)),0,3,7⟩
/-- Rotation entry 1148 in the panel certificates modulo 53. -/
def e53_1148 : Entry := ⟨((336,720,27),(315,-120,-720),(-648,315,-336)),0,3,15⟩
/-- Rotation entry 1149 in the panel certificates modulo 53. -/
def e53_1149 : Entry := ⟨((-336,720,-27),(-315,-120,720),(-648,-315,-336)),0,3,17⟩
/-- Rotation entry 1150 in the panel certificates modulo 53. -/
def e53_1150 : Entry := ⟨((-420,675,0),(540,336,-477),(405,252,636)),0,5,1⟩
/-- Rotation entry 1151 in the panel certificates modulo 53. -/
def e53_1151 : Entry := ⟨((420,675,0),(-540,336,-477),(-405,252,636)),0,5,4⟩
/-- Rotation entry 1152 in the panel certificates modulo 53. -/
def e53_1152 : Entry := ⟨((660,387,216),(405,-684,-12),(180,120,-765)),0,5,5⟩
/-- Rotation entry 1153 in the panel certificates modulo 53. -/
def e53_1153 : Entry := ⟨((-660,387,216),(-405,-684,-12),(-180,120,-765)),0,5,12⟩
/-- Rotation entry 1154 in the panel certificates modulo 53. -/
def e53_1154 : Entry := ⟨((-285,684,-288),(-720,-180,285),(-180,-363,-684)),0,5,16⟩
/-- Rotation entry 1155 in the panel certificates modulo 53. -/
def e53_1155 : Entry := ⟨((-180,555,540),(-720,-324,93),(-285,468,-576)),0,5,52⟩
/-- Rotation entry 1156 in the panel certificates modulo 53. -/
def e53_1156 : Entry := ⟨((-281,-50,742),(730,-170,265),(142,775,106)),1,2,1⟩
/-- Rotation entry 1157 in the panel certificates modulo 53. -/
def e53_1157 : Entry := ⟨((-169,170,758),(230,-730,215),(742,265,106)),1,2,5⟩
/-- Rotation entry 1158 in the panel certificates modulo 53. -/
def e53_1158 : Entry := ⟨((-370,698,89),(-665,-314,-302),(230,215,-730)),1,5,7⟩
/-- Rotation entry 1159 in the panel certificates modulo 53. -/
def e53_1159 : Entry := ⟨((758,215,106),(-169,230,742),(-170,730,-265)),2,3,4⟩
/-- Rotation entry 1160 in the panel certificates modulo 53. -/
def e53_1160 : Entry := ⟨((670,-71,422),(370,490,-505),(-215,622,446)),2,5,15⟩
/-- Rotation entry 1161 in the panel certificates modulo 53. -/
def e53_1161 : Entry := ⟨((550,455,-350),(553,-550,154),(154,350,697)),3,2,5⟩
/-- Rotation entry 1162 in the panel certificates modulo 53. -/
def e53_1162 : Entry := ⟨((281,-50,742),(-730,-170,265),(-142,775,106)),4,3,4⟩
/-- Rotation entry 1163 in the panel certificates modulo 53. -/
def e53_1163 : Entry := ⟨((722,295,154),(-121,-110,778),(-310,730,55)),4,3,19⟩
/-- Rotation entry 1164 in the panel certificates modulo 53. -/
def e53_1164 : Entry := ⟨((-265,-106,742),(-530,-530,-265),(-530,583,-106)),2,5,0⟩
/-- Rotation entry 1165 in the panel certificates modulo 53. -/
def e53_1165 : Entry := ⟨((-285,-180,720),(-180,765,120),(720,120,315)),0,0,8⟩
/-- Rotation entry 1166 in the panel certificates modulo 53. -/
def e53_1166 : Entry := ⟨((790,55,70),(70,-770,-185),(-55,-190,770)),1,0,43⟩
/-- Rotation entry 1167 in the panel certificates modulo 53. -/
def e53_1167 : Entry := ⟨((765,-72,204),(180,-204,-747),(-120,-765,180)),0,5,18⟩
/-- Rotation entry 1168 in the panel certificates modulo 53. -/
def e53_1168 : Entry := ⟨((-530,106,583),(-265,-742,-106),(-530,265,-530)),1,5,0⟩
/-- Rotation entry 1169 in the panel certificates modulo 53. -/
def e53_1169 : Entry := ⟨((720,-180,285),(-285,-684,288),(-180,363,684)),0,5,17⟩
/-- Rotation entry 1170 in the panel certificates modulo 53. -/
def e53_1170 : Entry := ⟨((455,350,-550),(490,-626,7),(430,343,574)),1,5,18⟩
/-- Rotation entry 1171 in the panel certificates modulo 53. -/
def e53_1171 : Entry := ⟨((-455,-50,650),(-610,-247,-446),(-230,754,-103)),2,5,12⟩
/-- Rotation entry 1172 in the panel certificates modulo 53. -/
def e53_1172 : Entry := ⟨((350,713,34),(295,-110,-730),(650,-334,313)),2,5,44⟩
/-- Rotation entry 1173 in the panel certificates modulo 53. -/
def e53_1173 : Entry := ⟨((-285,180,720),(720,-120,315),(-180,-765,120)),0,0,10⟩
/-- Rotation entry 1174 in the panel certificates modulo 53. -/
def e53_1174 : Entry := ⟨((-285,720,180),(720,315,-120),(-180,120,-765)),0,0,12⟩
/-- Rotation entry 1175 in the panel certificates modulo 53. -/
def e53_1175 : Entry := ⟨((120,765,-180),(315,120,720),(-720,180,285)),0,0,18⟩
/-- Rotation entry 1176 in the panel certificates modulo 53. -/
def e53_1176 : Entry := ⟨((120,720,315),(180,285,-720),(765,-180,120)),0,0,22⟩
/-- Rotation entry 1177 in the panel certificates modulo 53. -/
def e53_1177 : Entry := ⟨((-120,720,315),(765,180,-120),(180,-285,720)),0,0,27⟩
/-- Rotation entry 1178 in the panel certificates modulo 53. -/
def e53_1178 : Entry := ⟨((310,530,505),(-55,-530,590),(-730,265,170)),3,0,2⟩
/-- Rotation entry 1179 in the panel certificates modulo 53. -/
def e53_1179 : Entry := ⟨((-370,505,-490),(-230,-610,-455),(-665,-70,430)),3,0,13⟩
/-- Rotation entry 1180 in the panel certificates modulo 53. -/
def e53_1180 : Entry := ⟨((-730,-215,230),(-110,-370,-695),(-295,670,-310)),3,0,17⟩
/-- Rotation entry 1181 in the panel certificates modulo 53. -/
def e53_1181 : Entry := ⟨((-110,695,370),(295,-310,670),(730,230,-215)),3,0,19⟩
/-- Rotation entry 1182 in the panel certificates modulo 53. -/
def e53_1182 : Entry := ⟨((-185,770,70),(-70,55,-790),(-770,-190,55)),3,0,32⟩
/-- Rotation entry 1183 in the panel certificates modulo 53. -/
def e53_1183 : Entry := ⟨((-370,670,215),(695,310,230),(110,295,-730)),3,0,53⟩
/-- Rotation entry 1184 in the panel certificates modulo 53. -/
def e53_1184 : Entry := ⟨((-650,350,-295),(50,-455,-650),(-455,-550,350)),4,0,13⟩
/-- Rotation entry 1185 in the panel certificates modulo 53. -/
def e53_1185 : Entry := ⟨((-295,310,670),(110,-695,370),(-730,-230,-215)),4,0,20⟩
/-- Rotation entry 1186 in the panel certificates modulo 53. -/
def e53_1186 : Entry := ⟨((170,775,-50),(-425,50,-670),(-650,170,425)),4,0,32⟩
/-- Rotation entry 1187 in the panel certificates modulo 53. -/
def e53_1187 : Entry := ⟨((-425,170,650),(-50,-775,170),(670,50,425)),4,0,43⟩
/-- Rotation entry 1188 in the panel certificates modulo 53. -/
def e53_1188 : Entry := ⟨((-425,650,170),(-50,170,-775),(670,425,50)),4,0,49⟩
/-- Rotation entry 1189 in the panel certificates modulo 53. -/
def e53_1189 : Entry := ⟨((-230,665,-370),(610,-70,-505),(-455,-430,-490)),4,0,52⟩
/-- Rotation entry 1190 in the panel certificates modulo 53. -/
def e53_1190 : Entry := ⟨((-405,636,-252),(420,0,-675),(-540,-477,-336)),0,5,2⟩
/-- Rotation entry 1191 in the panel certificates modulo 53. -/
def e53_1191 : Entry := ⟨((-405,252,636),(540,-336,477),(-420,-675,0)),0,5,4⟩
/-- Rotation entry 1192 in the panel certificates modulo 53. -/
def e53_1192 : Entry := ⟨((-720,-180,285),(285,-684,288),(180,363,684)),0,5,16⟩
/-- Rotation entry 1193 in the panel certificates modulo 53. -/
def e53_1193 : Entry := ⟨((180,684,-363),(285,288,684),(-720,285,180)),0,5,20⟩
/-- Rotation entry 1194 in the panel certificates modulo 53. -/
def e53_1194 : Entry := ⟨((-555,540,-180),(-540,-579,-72),(-180,72,771)),0,5,43⟩
/-- Rotation entry 1195 in the panel certificates modulo 53. -/
def e53_1195 : Entry := ⟨((455,-50,650),(610,-247,-446),(230,754,-103)),3,5,5⟩
/-- Rotation entry 1196 in the panel certificates modulo 53. -/
def e53_1196 : Entry := ⟨((-350,713,34),(-295,-110,-730),(-650,-334,313)),3,5,49⟩
/-- Rotation entry 1197 in the panel certificates modulo 53. -/
def e53_1197 : Entry := ⟨((185,406,658),(770,-158,-119),(-70,-665,430)),4,5,5⟩
/-- Rotation entry 1198 in the panel certificates modulo 53. -/
def e53_1198 : Entry := ⟨((-455,350,-550),(-490,-626,7),(-430,343,574)),4,5,15⟩
/-- Rotation entry 1199 in the panel certificates modulo 53. -/
def e53_1199 : Entry := ⟨((120,-180,765),(315,720,120),(-720,285,180)),0,0,20⟩
/-- Rotation entry 1200 in the panel certificates modulo 53. -/
def e53_1200 : Entry := ⟨((-405,-540,420),(660,-180,405),(-180,555,540)),0,0,52⟩
/-- Rotation entry 1201 in the panel certificates modulo 53. -/
def e53_1201 : Entry := ⟨((-765,-72,204),(-180,-204,-747),(120,-765,180)),0,5,15⟩
/-- Rotation entry 1202 in the panel certificates modulo 53. -/
def e53_1202 : Entry := ⟨((285,-180,720),(180,765,120),(-720,120,315)),0,0,9⟩
/-- Rotation entry 1203 in the panel certificates modulo 53. -/
def e53_1203 : Entry := ⟨((-790,55,70),(-70,-770,-185),(55,-190,770)),4,0,50⟩
/-- Rotation entry 1204 in the panel certificates modulo 53. -/
def e53_1204 : Entry := ⟨((-120,504,-603),(720,315,120),(-315,528,504)),0,5,11⟩
/-- Rotation entry 1205 in the panel certificates modulo 53. -/
def e53_1205 : Entry := ⟨((-530,265,-530),(-530,106,583),(265,742,106)),1,5,0⟩
/-- Rotation entry 1206 in the panel certificates modulo 53. -/
def e53_1206 : Entry := ⟨((180,720,285),(-120,315,-720),(765,-120,-180)),0,0,23⟩
/-- Rotation entry 1207 in the panel certificates modulo 53. -/
def e53_1207 : Entry := ⟨((-420,540,405),(405,-180,660),(540,555,-180)),0,0,35⟩
/-- Rotation entry 1208 in the panel certificates modulo 53. -/
def e53_1208 : Entry := ⟨((-540,555,180),(-420,-540,405),(405,180,660)),0,0,40⟩
/-- Rotation entry 1209 in the panel certificates modulo 53. -/
def e53_1209 : Entry := ⟨((310,670,295),(-230,-215,730),(-695,370,-110)),1,0,7⟩
/-- Rotation entry 1210 in the panel certificates modulo 53. -/
def e53_1210 : Entry := ⟨((-590,55,530),(505,310,530),(-170,730,-265)),2,0,4⟩
/-- Rotation entry 1211 in the panel certificates modulo 53. -/
def e53_1211 : Entry := ⟨((50,650,-455),(455,350,550),(-650,295,350)),2,0,17⟩
/-- Rotation entry 1212 in the panel certificates modulo 53. -/
def e53_1212 : Entry := ⟨((-70,790,-55),(770,55,-190),(185,70,770)),3,0,52⟩
/-- Rotation entry 1213 in the panel certificates modulo 53. -/
def e53_1213 : Entry := ⟨((-675,420,0),(-252,-405,-636),(-336,-540,477)),0,2,4⟩
/-- Rotation entry 1214 in the panel certificates modulo 53. -/
def e53_1214 : Entry := ⟨((285,720,180),(-288,285,-684),(-684,180,363)),0,2,5⟩
/-- Rotation entry 1215 in the panel certificates modulo 53. -/
def e53_1215 : Entry := ⟨((336,720,-27),(315,-120,720),(648,-315,-336)),0,2,16⟩
/-- Rotation entry 1216 in the panel certificates modulo 53. -/
def e53_1216 : Entry := ⟨((-336,540,-477),(-675,-420,0),(-252,405,636)),0,3,1⟩
/-- Rotation entry 1217 in the panel certificates modulo 53. -/
def e53_1217 : Entry := ⟨((-336,-315,648),(-720,120,-315),(-27,720,336)),0,3,10⟩
/-- Rotation entry 1218 in the panel certificates modulo 53. -/
def e53_1218 : Entry := ⟨((-684,405,12),(-387,-660,216),(-120,-180,-765)),0,3,14⟩
/-- Rotation entry 1219 in the panel certificates modulo 53. -/
def e53_1219 : Entry := ⟨((180,555,540),(720,-324,93),(285,468,-576)),0,5,53⟩
/-- Rotation entry 1220 in the panel certificates modulo 53. -/
def e53_1220 : Entry := ⟨((-722,295,154),(121,-110,778),(310,730,55)),1,2,14⟩
/-- Rotation entry 1221 in the panel certificates modulo 53. -/
def e53_1221 : Entry := ⟨((-550,455,-350),(553,550,-154),(-154,350,697)),2,3,12⟩
/-- Rotation entry 1222 in the panel certificates modulo 53. -/
def e53_1222 : Entry := ⟨((-758,215,106),(169,230,742),(170,730,-265)),3,2,1⟩
/-- Rotation entry 1223 in the panel certificates modulo 53. -/
def e53_1223 : Entry := ⟨((-670,-71,422),(-370,490,-505),(215,622,446)),3,5,18⟩
/-- Rotation entry 1224 in the panel certificates modulo 53. -/
def e53_1224 : Entry := ⟨((169,170,758),(-230,-730,215),(-742,265,106)),4,3,12⟩
/-- Rotation entry 1225 in the panel certificates modulo 53. -/
def e53_1225 : Entry := ⟨((370,698,89),(665,-314,-302),(-230,215,-730)),4,5,10⟩
/-- Rotation entry 1226 in the panel certificates modulo 53. -/
def e53_1226 : Entry := ⟨((-180,405,660),(555,540,-180),(-540,420,-405)),0,0,50⟩
/-- Rotation entry 1227 in the panel certificates modulo 53. -/
def e53_1227 : Entry := ⟨((-55,530,590),(310,-530,505),(-730,-265,170)),1,0,2⟩
/-- Rotation entry 1228 in the panel certificates modulo 53. -/
def e53_1228 : Entry := ⟨((-530,265,-530),(-310,-730,-55),(-505,170,590)),1,0,14⟩
/-- Rotation entry 1229 in the panel certificates modulo 53. -/
def e53_1229 : Entry := ⟨((110,295,-730),(695,310,230),(-370,670,215)),3,0,53⟩
/-- Rotation entry 1230 in the panel certificates modulo 53. -/
def e53_1230 : Entry := ⟨((432,660,-99),(660,-405,180),(99,-180,-768)),0,2,32⟩
/-- Rotation entry 1231 in the panel certificates modulo 53. -/
def e53_1231 : Entry := ⟨((-720,180,-285),(-120,-765,-180),(315,120,-720)),0,0,17⟩
/-- Rotation entry 1232 in the panel certificates modulo 53. -/
def e53_1232 : Entry := ⟨((-70,-185,770),(-790,70,-55),(55,770,190)),3,0,47⟩
/-- Rotation entry 1233 in the panel certificates modulo 53. -/
def e53_1233 : Entry := ⟨((430,455,-490),(665,-230,370),(-70,610,505)),4,0,47⟩
/-- Rotation entry 1234 in the panel certificates modulo 53. -/
def e53_1234 : Entry := ⟨((315,-120,720),(-336,-720,27),(-648,315,336)),0,2,16⟩
/-- Rotation entry 1235 in the panel certificates modulo 53. -/
def e53_1235 : Entry := ⟨((315,720,120),(528,-315,504),(-504,120,603)),0,2,20⟩
/-- Rotation entry 1236 in the panel certificates modulo 53. -/
def e53_1236 : Entry := ⟨((-477,0,-636),(540,420,-405),(-336,675,252)),0,2,43⟩
/-- Rotation entry 1237 in the panel certificates modulo 53. -/
def e53_1237 : Entry := ⟨((-530,583,106),(-265,-106,-742),(-530,-530,265)),1,6,0⟩
/-- Rotation entry 1238 in the panel certificates modulo 53. -/
def e53_1238 : Entry := ⟨((285,720,-180),(180,120,765),(-720,315,120)),0,0,6⟩
/-- Rotation entry 1239 in the panel certificates modulo 53. -/
def e53_1239 : Entry := ⟨((-230,215,730),(695,370,110),(-310,670,-295)),3,0,9⟩
/-- Rotation entry 1240 in the panel certificates modulo 53. -/
def e53_1240 : Entry := ⟨((-695,110,370),(-310,295,-670),(230,730,215)),3,0,11⟩
/-- Rotation entry 1241 in the panel certificates modulo 53. -/
def e53_1241 : Entry := ⟨((425,-170,650),(670,50,-425),(50,775,170)),3,0,45⟩
/-- Rotation entry 1242 in the panel certificates modulo 53. -/
def e53_1242 : Entry := ⟨((-650,-295,350),(50,-650,-455),(-455,350,-550)),4,0,15⟩
/-- Rotation entry 1243 in the panel certificates modulo 53. -/
def e53_1243 : Entry := ⟨((-70,610,505),(-430,-455,490),(665,-230,370)),4,0,47⟩
/-- Rotation entry 1244 in the panel certificates modulo 53. -/
def e53_1244 : Entry := ⟨((-180,765,120),(405,-12,684),(660,216,-387)),0,5,8⟩
/-- Rotation entry 1245 in the panel certificates modulo 53. -/
def e53_1245 : Entry := ⟨((120,603,-504),(720,120,315),(-315,504,528)),0,6,8⟩
/-- Rotation entry 1246 in the panel certificates modulo 53. -/
def e53_1246 : Entry := ⟨((-180,120,765),(405,684,-12),(660,-387,216)),0,6,11⟩
/-- Rotation entry 1247 in the panel certificates modulo 53. -/
def e53_1247 : Entry := ⟨((-120,765,180),(180,204,-747),(765,72,204)),0,6,16⟩
/-- Rotation entry 1248 in the panel certificates modulo 53. -/
def e53_1248 : Entry := ⟨((-720,285,-180),(285,288,-684),(180,684,363)),0,6,19⟩
/-- Rotation entry 1249 in the panel certificates modulo 53. -/
def e53_1249 : Entry := ⟨((-660,-180,405),(405,-540,420),(-180,-555,-540)),0,0,53⟩
/-- Rotation entry 1250 in the panel certificates modulo 53. -/
def e53_1250 : Entry := ⟨((-265,530,530),(730,55,310),(170,590,-505)),1,0,9⟩
/-- Rotation entry 1251 in the panel certificates modulo 53. -/
def e53_1251 : Entry := ⟨((-530,-530,265),(-310,-55,-730),(-505,590,170)),1,0,17⟩
/-- Rotation entry 1252 in the panel certificates modulo 53. -/
def e53_1252 : Entry := ⟨((370,505,490),(-230,610,-455),(-665,70,430)),1,0,19⟩
/-- Rotation entry 1253 in the panel certificates modulo 53. -/
def e53_1253 : Entry := ⟨((-670,215,-370),(-295,-730,110),(-310,230,695)),1,0,45⟩
/-- Rotation entry 1254 in the panel certificates modulo 53. -/
def e53_1254 : Entry := ⟨((-670,-370,215),(-295,110,-730),(-310,695,230)),1,0,47⟩
/-- Rotation entry 1255 in the panel certificates modulo 53. -/
def e53_1255 : Entry := ⟨((50,775,170),(425,-170,650),(-670,-50,425)),3,0,45⟩
/-- Rotation entry 1256 in the panel certificates modulo 53. -/
def e53_1256 : Entry := ⟨((-576,540,-93),(285,180,-720),(468,555,324)),0,2,8⟩
/-- Rotation entry 1257 in the panel certificates modulo 53. -/
def e53_1257 : Entry := ⟨((-684,405,-12),(120,180,-765),(387,660,216)),0,2,13⟩
/-- Rotation entry 1258 in the panel certificates modulo 53. -/
def e53_1258 : Entry := ⟨((-93,-540,576),(720,180,285),(-324,555,468)),0,2,15⟩
/-- Rotation entry 1259 in the panel certificates modulo 53. -/
def e53_1259 : Entry := ⟨((-540,405,-420),(189,-420,-648),(552,540,-189)),0,2,49⟩
/-- Rotation entry 1260 in the panel certificates modulo 53. -/
def e53_1260 : Entry := ⟨((-660,216,-387),(-405,-12,684),(180,765,120)),0,5,9⟩
/-- Rotation entry 1261 in the panel certificates modulo 53. -/
def e53_1261 : Entry := ⟨((-120,684,387),(-180,-405,660),(765,12,216)),0,5,45⟩
/-- Rotation entry 1262 in the panel certificates modulo 53. -/
def e53_1262 : Entry := ⟨((-743,170,226),(70,-505,610),(-274,-590,-457)),3,2,43⟩
/-- Rotation entry 1263 in the panel certificates modulo 53. -/
def e53_1263 : Entry := ⟨((-610,247,446),(455,-50,650),(-230,-754,103)),3,5,5⟩
/-- Rotation entry 1264 in the panel certificates modulo 53. -/
def e53_1264 : Entry := ⟨((742,106,-265),(-265,530,-530),(106,583,530)),2,1,0⟩
/-- Rotation entry 1265 in the panel certificates modulo 53. -/
def e53_1265 : Entry := ⟨((583,-106,-530),(-106,742,-265),(530,265,530)),3,1,0⟩
/-- Rotation entry 1266 in the panel certificates modulo 53. -/
def e53_1266 : Entry := ⟨((742,-265,106),(265,530,-530),(106,530,583)),3,2,0⟩
/-- Rotation entry 1267 in the panel certificates modulo 53. -/
def e53_1267 : Entry := ⟨((180,-540,-555),(-405,420,-540),(660,405,-180)),0,0,37⟩
/-- Rotation entry 1268 in the panel certificates modulo 53. -/
def e53_1268 : Entry := ⟨((-310,-670,295),(-695,370,110),(-230,-215,-730)),2,0,8⟩
/-- Rotation entry 1269 in the panel certificates modulo 53. -/
def e53_1269 : Entry := ⟨((505,-170,590),(310,730,-55),(-530,265,530)),2,0,13⟩
/-- Rotation entry 1270 in the panel certificates modulo 53. -/
def e53_1270 : Entry := ⟨((425,-670,-50),(-170,-50,-775),(650,425,-170)),2,0,33⟩
/-- Rotation entry 1271 in the panel certificates modulo 53. -/
def e53_1271 : Entry := ⟨((730,-110,-295),(230,695,310),(215,-370,670)),2,0,38⟩
/-- Rotation entry 1272 in the panel certificates modulo 53. -/
def e53_1272 : Entry := ⟨((670,-425,50),(425,650,-170),(-50,-170,-775)),2,0,47⟩
/-- Rotation entry 1273 in the panel certificates modulo 53. -/
def e53_1273 : Entry := ⟨((660,-405,180),(432,660,-99),(-99,180,768)),0,2,32⟩
/-- Rotation entry 1274 in the panel certificates modulo 53. -/
def e53_1274 : Entry := ⟨((576,-285,468),(93,720,324),(540,180,-555)),0,2,39⟩
/-- Rotation entry 1275 in the panel certificates modulo 53. -/
def e53_1275 : Entry := ⟨((540,-555,-180),(-579,-540,-72),(-72,180,-771)),0,2,40⟩
/-- Rotation entry 1276 in the panel certificates modulo 53. -/
def e53_1276 : Entry := ⟨((-285,-180,720),(-720,-120,-315),(180,-765,-120)),0,0,8⟩
/-- Rotation entry 1277 in the panel certificates modulo 53. -/
def e53_1277 : Entry := ⟨((-555,-540,-180),(-540,420,405),(180,-405,660)),0,0,48⟩
/-- Rotation entry 1278 in the panel certificates modulo 53. -/
def e53_1278 : Entry := ⟨((180,-540,555),(660,405,180),(405,-420,-540)),0,0,54⟩
/-- Rotation entry 1279 in the panel certificates modulo 53. -/
def e53_1279 : Entry := ⟨((590,170,505),(55,730,-310),(530,-265,-530)),2,0,27⟩
/-- Rotation entry 1280 in the panel certificates modulo 53. -/
def e53_1280 : Entry := ⟨((110,-730,295),(695,230,310),(-370,215,670)),2,0,32⟩
/-- Rotation entry 1281 in the panel certificates modulo 53. -/
def e53_1281 : Entry := ⟨((336,-540,-477),(-252,405,-636),(675,420,0)),0,2,1⟩
/-- Rotation entry 1282 in the panel certificates modulo 53. -/
def e53_1282 : Entry := ⟨((-648,-315,336),(-315,-120,-720),(336,-720,-27)),0,2,18⟩
/-- Rotation entry 1283 in the panel certificates modulo 53. -/
def e53_1283 : Entry := ⟨((285,-180,720),(720,-120,-315),(-180,-765,-120)),0,0,9⟩
/-- Rotation entry 1284 in the panel certificates modulo 53. -/
def e53_1284 : Entry := ⟨((-720,-285,180),(-120,-180,-765),(315,-720,120)),0,0,14⟩
/-- Rotation entry 1285 in the panel certificates modulo 53. -/
def e53_1285 : Entry := ⟨((265,-530,530),(170,590,505),(730,55,-310)),2,0,10⟩
/-- Rotation entry 1286 in the panel certificates modulo 53. -/
def e53_1286 : Entry := ⟨((265,-170,-730),(-530,-590,-55),(530,-505,310)),2,0,29⟩
/-- Rotation entry 1287 in the panel certificates modulo 53. -/
def e53_1287 : Entry := ⟨((-636,0,477),(-477,0,-636),(0,-795,0)),0,2,0⟩
/-- Rotation entry 1288 in the panel certificates modulo 53. -/
def e53_1288 : Entry := ⟨((265,-742,106),(-530,-106,583),(530,265,530)),3,6,0⟩
/-- Rotation entry 1289 in the panel certificates modulo 53. -/
def e53_1289 : Entry := ⟨((-180,-540,-555),(405,420,-540),(-660,405,-180)),0,0,32⟩
/-- Rotation entry 1290 in the panel certificates modulo 53. -/
def e53_1290 : Entry := ⟨((420,-675,0),(540,336,477),(-405,-252,636)),0,6,1⟩
/-- Rotation entry 1291 in the panel certificates modulo 53. -/
def e53_1291 : Entry := ⟨((-420,-675,0),(-540,336,477),(405,-252,636)),0,6,4⟩
/-- Rotation entry 1292 in the panel certificates modulo 53. -/
def e53_1292 : Entry := ⟨((180,-363,684),(285,684,288),(-720,180,285)),0,6,18⟩
/-- Rotation entry 1293 in the panel certificates modulo 53. -/
def e53_1293 : Entry := ⟨((120,-720,-315),(315,336,-648),(720,-27,336)),0,6,27⟩
/-- Rotation entry 1294 in the panel certificates modulo 53. -/
def e53_1294 : Entry := ⟨((795,0,0),(0,288,741),(0,-741,288)),0,6,29⟩
/-- Rotation entry 1295 in the panel certificates modulo 53. -/
def e53_1295 : Entry := ⟨((405,-660,180),(180,-99,-768),(-660,-432,-99)),0,6,39⟩
/-- Rotation entry 1296 in the panel certificates modulo 53. -/
def e53_1296 : Entry := ⟨((-180,-771,-72),(-540,72,579),(555,-180,540)),0,6,44⟩
/-- Rotation entry 1297 in the panel certificates modulo 53. -/
def e53_1297 : Entry := ⟨((610,-446,-247),(455,650,-50),(-230,103,-754)),2,6,7⟩
/-- Rotation entry 1298 in the panel certificates modulo 53. -/
def e53_1298 : Entry := ⟨((-530,-530,-265),(-265,-106,742),(530,-583,106)),2,5,0⟩
/-- Rotation entry 1299 in the panel certificates modulo 53. -/
def e53_1299 : Entry := ⟨((555,-540,-180),(540,420,405),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 1300 in the panel certificates modulo 53. -/
def e53_1300 : Entry := ⟨((590,-530,-55),(170,265,-730),(505,530,310)),3,0,3⟩
/-- Rotation entry 1301 in the panel certificates modulo 53. -/
def e53_1301 : Entry := ⟨((310,-670,295),(695,370,110),(230,-215,-730)),3,0,9⟩
/-- Rotation entry 1302 in the panel certificates modulo 53. -/
def e53_1302 : Entry := ⟨((550,350,-455),(-350,-295,-650),(455,-650,50)),3,0,10⟩
/-- Rotation entry 1303 in the panel certificates modulo 53. -/
def e53_1303 : Entry := ⟨((215,-230,-730),(-370,-695,110),(670,-310,295)),3,0,27⟩
/-- Rotation entry 1304 in the panel certificates modulo 53. -/
def e53_1304 : Entry := ⟨((-55,-770,-190),(70,185,-770),(790,-70,55)),3,0,47⟩
/-- Rotation entry 1305 in the panel certificates modulo 53. -/
def e53_1305 : Entry := ⟨((790,-55,70),(70,770,-185),(55,-190,-770)),3,0,48⟩
/-- Rotation entry 1306 in the panel certificates modulo 53. -/
def e53_1306 : Entry := ⟨((425,-50,-670),(170,775,50),(650,-170,425)),3,0,51⟩
/-- Rotation entry 1307 in the panel certificates modulo 53. -/
def e53_1307 : Entry := ⟨((720,315,120),(-120,504,-603),(315,-528,-504)),0,5,11⟩
/-- Rotation entry 1308 in the panel certificates modulo 53. -/
def e53_1308 : Entry := ⟨((-180,-747,204),(120,180,765),(765,-204,-72)),0,5,14⟩
/-- Rotation entry 1309 in the panel certificates modulo 53. -/
def e53_1309 : Entry := ⟨((420,-648,-189),(-540,-189,-552),(405,420,-540)),0,5,32⟩
/-- Rotation entry 1310 in the panel certificates modulo 53. -/
def e53_1310 : Entry := ⟨((420,189,-648),(405,540,420),(540,-552,189)),0,5,33⟩
/-- Rotation entry 1311 in the panel certificates modulo 53. -/
def e53_1311 : Entry := ⟨((-215,-622,-446),(-370,490,-505),(670,71,-422)),3,5,18⟩
/-- Rotation entry 1312 in the panel certificates modulo 53. -/
def e53_1312 : Entry := ⟨((55,-730,310),(-790,-23,86),(-70,-314,-727)),3,5,22⟩
/-- Rotation entry 1313 in the panel certificates modulo 53. -/
def e53_1313 : Entry := ⟨((170,-650,425),(-650,119,442),(425,442,506)),3,5,38⟩
/-- Rotation entry 1314 in the panel certificates modulo 53. -/
def e53_1314 : Entry := ⟨((650,334,-313),(-295,-110,-730),(350,-713,-34)),3,5,49⟩
/-- Rotation entry 1315 in the panel certificates modulo 53. -/
def e53_1315 : Entry := ⟨((-265,-742,-106),(-530,106,583),(530,-265,530)),1,5,0⟩
/-- Rotation entry 1316 in the panel certificates modulo 53. -/
def e53_1316 : Entry := ⟨((530,-530,-265),(265,-106,742),(-530,-583,106)),3,5,0⟩
/-- Rotation entry 1317 in the panel certificates modulo 53. -/
def e53_1317 : Entry := ⟨((265,-742,-106),(530,106,583),(-530,-265,530)),4,5,0⟩
/-- Rotation entry 1318 in the panel certificates modulo 53. -/
def e53_1318 : Entry := ⟨((-530,-530,-265),(-583,530,106),(106,265,-742)),2,2,0⟩
/-- Rotation entry 1319 in the panel certificates modulo 53. -/
def e53_1319 : Entry := ⟨((530,-530,-265),(583,530,106),(-106,265,-742)),3,3,0⟩
/-- Rotation entry 1320 in the panel certificates modulo 53. -/
def e53_1320 : Entry := ⟨((-590,-530,-55),(-170,265,-730),(-505,530,310)),2,0,2⟩
/-- Rotation entry 1321 in the panel certificates modulo 53. -/
def e53_1321 : Entry := ⟨((-550,350,-455),(350,-295,-650),(-455,-650,50)),2,0,7⟩
/-- Rotation entry 1322 in the panel certificates modulo 53. -/
def e53_1322 : Entry := ⟨((-215,-230,-730),(370,-695,110),(-670,-310,295)),2,0,22⟩
/-- Rotation entry 1323 in the panel certificates modulo 53. -/
def e53_1323 : Entry := ⟨((-790,-55,70),(-70,770,-185),(-55,-190,-770)),2,0,45⟩
/-- Rotation entry 1324 in the panel certificates modulo 53. -/
def e53_1324 : Entry := ⟨((55,-770,-190),(-70,185,-770),(-790,-70,55)),2,0,46⟩
/-- Rotation entry 1325 in the panel certificates modulo 53. -/
def e53_1325 : Entry := ⟨((-425,-50,-670),(-170,775,50),(-650,-170,425)),2,0,54⟩
/-- Rotation entry 1326 in the panel certificates modulo 53. -/
def e53_1326 : Entry := ⟨((-720,315,120),(120,504,-603),(-315,-528,-504)),0,5,6⟩
/-- Rotation entry 1327 in the panel certificates modulo 53. -/
def e53_1327 : Entry := ⟨((180,-747,204),(-120,180,765),(-765,-204,-72)),0,5,19⟩
/-- Rotation entry 1328 in the panel certificates modulo 53. -/
def e53_1328 : Entry := ⟨((-420,189,-648),(-405,540,420),(-540,-552,189)),0,5,36⟩
/-- Rotation entry 1329 in the panel certificates modulo 53. -/
def e53_1329 : Entry := ⟨((-420,-648,-189),(540,-189,-552),(-405,420,-540)),0,5,37⟩
/-- Rotation entry 1330 in the panel certificates modulo 53. -/
def e53_1330 : Entry := ⟨((215,-622,-446),(370,490,-505),(-670,71,-422)),2,5,15⟩
/-- Rotation entry 1331 in the panel certificates modulo 53. -/
def e53_1331 : Entry := ⟨((-55,-730,310),(790,-23,86),(70,-314,-727)),2,5,27⟩
/-- Rotation entry 1332 in the panel certificates modulo 53. -/
def e53_1332 : Entry := ⟨((-170,-650,425),(650,119,442),(-425,442,506)),2,5,31⟩
/-- Rotation entry 1333 in the panel certificates modulo 53. -/
def e53_1333 : Entry := ⟨((-650,334,-313),(295,-110,-730),(-350,-713,-34)),2,5,44⟩
/-- Rotation entry 1334 in the panel certificates modulo 53. -/
def e53_1334 : Entry := ⟨((636,0,477),(477,0,-636),(0,-795,0)),0,3,0⟩
/-- Rotation entry 1335 in the panel certificates modulo 53. -/
def e53_1335 : Entry := ⟨((-265,-742,106),(530,-106,583),(-530,265,530)),2,6,0⟩
/-- Rotation entry 1336 in the panel certificates modulo 53. -/
def e53_1336 : Entry := ⟨((720,-285,180),(120,-180,-765),(-315,-720,120)),0,0,19⟩
/-- Rotation entry 1337 in the panel certificates modulo 53. -/
def e53_1337 : Entry := ⟨((-265,-530,530),(-170,590,505),(-730,55,-310)),3,0,7⟩
/-- Rotation entry 1338 in the panel certificates modulo 53. -/
def e53_1338 : Entry := ⟨((-730,-110,-295),(-230,695,310),(-215,-370,670)),3,0,31⟩
/-- Rotation entry 1339 in the panel certificates modulo 53. -/
def e53_1339 : Entry := ⟨((-180,-363,684),(-285,684,288),(720,180,285)),0,6,15⟩
/-- Rotation entry 1340 in the panel certificates modulo 53. -/
def e53_1340 : Entry := ⟨((-120,-720,-315),(-315,336,-648),(-720,-27,336)),0,6,22⟩
/-- Rotation entry 1341 in the panel certificates modulo 53. -/
def e53_1341 : Entry := ⟨((-795,0,0),(0,288,741),(0,-741,288)),0,6,29⟩
/-- Rotation entry 1342 in the panel certificates modulo 53. -/
def e53_1342 : Entry := ⟨((-405,-660,180),(-180,-99,-768),(660,-432,-99)),0,6,42⟩
/-- Rotation entry 1343 in the panel certificates modulo 53. -/
def e53_1343 : Entry := ⟨((180,-771,-72),(540,72,579),(-555,-180,540)),0,6,49⟩
/-- Rotation entry 1344 in the panel certificates modulo 53. -/
def e53_1344 : Entry := ⟨((-610,-446,-247),(-455,650,-50),(230,103,-754)),3,6,10⟩
/-- Rotation entry 1345 in the panel certificates modulo 53. -/
def e53_1345 : Entry := ⟨((-742,-265,106),(-265,530,-530),(-106,530,583)),2,3,0⟩
/-- Rotation entry 1346 in the panel certificates modulo 53. -/
def e53_1346 : Entry := ⟨((-180,-540,555),(-660,405,180),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 1347 in the panel certificates modulo 53. -/
def e53_1347 : Entry := ⟨((-265,-170,-730),(530,-590,-55),(-530,-505,310)),3,0,29⟩
/-- Rotation entry 1348 in the panel certificates modulo 53. -/
def e53_1348 : Entry := ⟨((-110,-730,295),(-695,230,310),(370,215,670)),3,0,37⟩
/-- Rotation entry 1349 in the panel certificates modulo 53. -/
def e53_1349 : Entry := ⟨((-336,-540,-477),(252,405,-636),(-675,420,0)),0,3,4⟩
/-- Rotation entry 1350 in the panel certificates modulo 53. -/
def e53_1350 : Entry := ⟨((648,-315,336),(315,-120,-720),(-336,-720,-27)),0,3,15⟩
/-- Rotation entry 1351 in the panel certificates modulo 53. -/
def e53_1351 : Entry := ⟨((-576,-285,468),(-93,720,324),(-540,180,-555)),0,3,42⟩
/-- Rotation entry 1352 in the panel certificates modulo 53. -/
def e53_1352 : Entry := ⟨((-505,-170,590),(-310,730,-55),(530,265,530)),3,0,20⟩
/-- Rotation entry 1353 in the panel certificates modulo 53. -/
def e53_1353 : Entry := ⟨((-590,170,505),(-55,730,-310),(-530,-265,-530)),3,0,22⟩
/-- Rotation entry 1354 in the panel certificates modulo 53. -/
def e53_1354 : Entry := ⟨((-670,-425,50),(-425,650,-170),(50,-170,-775)),3,0,46⟩
/-- Rotation entry 1355 in the panel certificates modulo 53. -/
def e53_1355 : Entry := ⟨((-583,-106,-530),(106,742,-265),(-530,265,530)),2,4,0⟩
/-- Rotation entry 1356 in the panel certificates modulo 53. -/
def e53_1356 : Entry := ⟨((-742,106,-265),(265,530,-530),(-106,583,530)),3,4,0⟩
/-- Rotation entry 1357 in the panel certificates modulo 53. -/
def e53_1357 : Entry := ⟨((-425,-670,-50),(170,-50,-775),(-650,425,-170)),3,0,36⟩
/-- Rotation entry 1358 in the panel certificates modulo 53. -/
def e53_1358 : Entry := ⟨((-660,-405,180),(-432,660,-99),(99,180,768)),0,3,37⟩
/-- Rotation entry 1359 in the panel certificates modulo 53. -/
def e53_1359 : Entry := ⟨((-540,-555,-180),(579,-540,-72),(72,180,-771)),0,3,41⟩
/-- Rotation entry 1360 in the panel certificates modulo 53. -/
def e53_1360 : Entry := ⟨((-120,315,720),(-180,-720,285),(-765,120,-180)),0,0,24⟩
/-- Rotation entry 1361 in the panel certificates modulo 53. -/
def e53_1361 : Entry := ⟨((-550,455,350),(-455,-50,-650),(350,650,-295)),1,0,11⟩
/-- Rotation entry 1362 in the panel certificates modulo 53. -/
def e53_1362 : Entry := ⟨((70,505,610),(430,490,-455),(-665,370,-230)),1,0,48⟩
/-- Rotation entry 1363 in the panel certificates modulo 53. -/
def e53_1363 : Entry := ⟨((695,370,110),(310,-670,295),(-230,215,730)),3,0,9⟩
/-- Rotation entry 1364 in the panel certificates modulo 53. -/
def e53_1364 : Entry := ⟨((230,730,215),(-695,110,370),(310,-295,670)),3,0,11⟩
/-- Rotation entry 1365 in the panel certificates modulo 53. -/
def e53_1365 : Entry := ⟨((110,370,695),(-295,670,-310),(-730,-215,230)),3,0,17⟩
/-- Rotation entry 1366 in the panel certificates modulo 53. -/
def e53_1366 : Entry := ⟨((370,-490,505),(230,-455,-610),(665,430,-70)),3,0,18⟩
/-- Rotation entry 1367 in the panel certificates modulo 53. -/
def e53_1367 : Entry := ⟨((730,230,-215),(110,-695,-370),(295,-310,670)),3,0,19⟩
/-- Rotation entry 1368 in the panel certificates modulo 53. -/
def e53_1368 : Entry := ⟨((370,215,670),(-695,230,310),(-110,-730,295)),3,0,37⟩
/-- Rotation entry 1369 in the panel certificates modulo 53. -/
def e53_1369 : Entry := ⟨((-425,650,-170),(-670,-425,50),(-50,170,775)),3,0,46⟩
/-- Rotation entry 1370 in the panel certificates modulo 53. -/
def e53_1370 : Entry := ⟨((70,770,-185),(790,-55,70),(-55,190,770)),3,0,48⟩
/-- Rotation entry 1371 in the panel certificates modulo 53. -/
def e53_1371 : Entry := ⟨((555,-180,540),(540,-72,-579),(180,771,72)),0,6,44⟩
/-- Rotation entry 1372 in the panel certificates modulo 53. -/
def e53_1372 : Entry := ⟨((530,-265,530),(583,106,-530),(106,742,265)),1,4,0⟩
/-- Rotation entry 1373 in the panel certificates modulo 53. -/
def e53_1373 : Entry := ⟨((583,106,530),(530,-265,-530),(106,742,-265)),2,4,0⟩
/-- Rotation entry 1374 in the panel certificates modulo 53. -/
def e53_1374 : Entry := ⟨((540,180,555),(420,405,-540),(-405,660,180)),0,0,38⟩
/-- Rotation entry 1375 in the panel certificates modulo 53. -/
def e53_1375 : Entry := ⟨((295,670,310),(-730,215,230),(110,-370,695)),1,0,15⟩
/-- Rotation entry 1376 in the panel certificates modulo 53. -/
def e53_1376 : Entry := ⟨((310,530,505),(730,-265,-170),(55,530,-590)),3,0,2⟩
/-- Rotation entry 1377 in the panel certificates modulo 53. -/
def e53_1377 : Entry := ⟨((-50,170,775),(-425,650,-170),(670,425,-50)),3,0,46⟩
/-- Rotation entry 1378 in the panel certificates modulo 53. -/
def e53_1378 : Entry := ⟨((550,455,350),(455,-50,-650),(-350,650,-295)),4,0,6⟩
/-- Rotation entry 1379 in the panel certificates modulo 53. -/
def e53_1379 : Entry := ⟨((265,530,530),(-730,310,55),(-170,-505,590)),4,0,11⟩
/-- Rotation entry 1380 in the panel certificates modulo 53. -/
def e53_1380 : Entry := ⟨((-370,490,505),(230,-455,610),(665,430,70)),4,0,17⟩
/-- Rotation entry 1381 in the panel certificates modulo 53. -/
def e53_1381 : Entry := ⟨((675,0,420),(252,-636,-405),(336,477,-540)),0,4,2⟩
/-- Rotation entry 1382 in the panel certificates modulo 53. -/
def e53_1382 : Entry := ⟨((576,-93,540),(-285,-720,180),(-468,324,555)),0,4,6⟩
/-- Rotation entry 1383 in the panel certificates modulo 53. -/
def e53_1383 : Entry := ⟨((-285,180,720),(288,-684,285),(684,363,180)),0,4,10⟩
/-- Rotation entry 1384 in the panel certificates modulo 53. -/
def e53_1384 : Entry := ⟨((-315,720,-120),(336,27,-720),(648,336,315)),0,4,14⟩
/-- Rotation entry 1385 in the panel certificates modulo 53. -/
def e53_1385 : Entry := ⟨((-315,120,720),(-528,504,-315),(504,603,120)),0,4,15⟩
/-- Rotation entry 1386 in the panel certificates modulo 53. -/
def e53_1386 : Entry := ⟨((684,-12,405),(-120,-765,180),(-387,216,660)),0,4,18⟩
/-- Rotation entry 1387 in the panel certificates modulo 53. -/
def e53_1387 : Entry := ⟨((93,576,-540),(-720,285,180),(324,468,555)),0,4,20⟩
/-- Rotation entry 1388 in the panel certificates modulo 53. -/
def e53_1388 : Entry := ⟨((540,-420,405),(-189,-648,-420),(-552,-189,540)),0,4,50⟩
/-- Rotation entry 1389 in the panel certificates modulo 53. -/
def e53_1389 : Entry := ⟨((405,636,252),(-540,477,-336),(420,0,-675)),0,6,2⟩
/-- Rotation entry 1390 in the panel certificates modulo 53. -/
def e53_1390 : Entry := ⟨((660,-387,216),(405,684,-12),(-180,120,765)),0,6,11⟩
/-- Rotation entry 1391 in the panel certificates modulo 53. -/
def e53_1391 : Entry := ⟨((120,387,684),(180,660,-405),(-765,216,12)),0,6,46⟩
/-- Rotation entry 1392 in the panel certificates modulo 53. -/
def e53_1392 : Entry := ⟨((743,226,170),(-70,610,-505),(274,-457,-590)),3,4,44⟩
/-- Rotation entry 1393 in the panel certificates modulo 53. -/
def e53_1393 : Entry := ⟨((610,446,247),(-455,650,-50),(230,103,-754)),3,6,10⟩
/-- Rotation entry 1394 in the panel certificates modulo 53. -/
def e53_1394 : Entry := ⟨((790,70,55),(70,-185,-770),(-55,770,-190)),1,0,49⟩
/-- Rotation entry 1395 in the panel certificates modulo 53. -/
def e53_1395 : Entry := ⟨((765,204,-72),(180,-747,-204),(-120,180,-765)),0,6,20⟩
/-- Rotation entry 1396 in the panel certificates modulo 53. -/
def e53_1396 : Entry := ⟨((-180,120,765),(-285,720,-180),(-720,-315,-120)),0,0,11⟩
/-- Rotation entry 1397 in the panel certificates modulo 53. -/
def e53_1397 : Entry := ⟨((230,-370,665),(-610,-505,-70),(455,-490,-430)),1,0,32⟩
/-- Rotation entry 1398 in the panel certificates modulo 53. -/
def e53_1398 : Entry := ⟨((-310,505,530),(55,590,-530),(730,170,265)),3,0,4⟩
/-- Rotation entry 1399 in the panel certificates modulo 53. -/
def e53_1399 : Entry := ⟨((405,-252,636),(-420,-675,0),(540,-336,-477)),0,6,4⟩
/-- Rotation entry 1400 in the panel certificates modulo 53. -/
def e53_1400 : Entry := ⟨((720,285,-180),(-285,288,-684),(-180,684,363)),0,6,14⟩
/-- Rotation entry 1401 in the panel certificates modulo 53. -/
def e53_1401 : Entry := ⟨((-185,658,406),(-770,-119,-158),(70,430,-665)),1,6,10⟩
/-- Rotation entry 1402 in the panel certificates modulo 53. -/
def e53_1402 : Entry := ⟨((455,-550,350),(490,7,-626),(430,574,343)),1,6,20⟩
/-- Rotation entry 1403 in the panel certificates modulo 53. -/
def e53_1403 : Entry := ⟨((-455,650,-50),(-610,-446,-247),(-230,-103,754)),3,6,10⟩
/-- Rotation entry 1404 in the panel certificates modulo 53. -/
def e53_1404 : Entry := ⟨((350,34,713),(295,-730,-110),(650,313,-334)),3,6,50⟩
/-- Rotation entry 1405 in the panel certificates modulo 53. -/
def e53_1405 : Entry := ⟨((-230,455,610),(665,430,-70),(370,-490,505)),3,0,18⟩
/-- Rotation entry 1406 in the panel certificates modulo 53. -/
def e53_1406 : Entry := ⟨((70,-55,790),(-770,-190,55),(-185,770,70)),3,0,32⟩
/-- Rotation entry 1407 in the panel certificates modulo 53. -/
def e53_1407 : Entry := ⟨((477,-636,0),(-540,-405,420),(336,252,675)),0,4,44⟩
/-- Rotation entry 1408 in the panel certificates modulo 53. -/
def e53_1408 : Entry := ⟨((285,-288,684),(720,285,-180),(180,-684,-363)),0,6,14⟩
/-- Rotation entry 1409 in the panel certificates modulo 53. -/
def e53_1409 : Entry := ⟨((55,590,530),(-310,505,-530),(730,170,-265)),4,0,4⟩
/-- Rotation entry 1410 in the panel certificates modulo 53. -/
def e53_1410 : Entry := ⟨((93,576,540),(324,468,-555),(720,-285,180)),0,4,19⟩
/-- Rotation entry 1411 in the panel certificates modulo 53. -/
def e53_1411 : Entry := ⟨((-432,-99,660),(-660,180,-405),(-99,-768,-180)),0,4,52⟩
/-- Rotation entry 1412 in the panel certificates modulo 53. -/
def e53_1412 : Entry := ⟨((-583,106,530),(-530,-265,-530),(-106,742,-265)),3,1,0⟩
/-- Rotation entry 1413 in the panel certificates modulo 53. -/
def e53_1413 : Entry := ⟨((-530,-265,530),(-583,106,-530),(-106,742,265)),4,1,0⟩
/-- Rotation entry 1414 in the panel certificates modulo 53. -/
def e53_1414 : Entry := ⟨((180,120,765),(285,720,-180),(720,-315,-120)),0,0,6⟩
/-- Rotation entry 1415 in the panel certificates modulo 53. -/
def e53_1415 : Entry := ⟨((420,405,540),(-405,660,-180),(-540,-180,555)),0,0,39⟩
/-- Rotation entry 1416 in the panel certificates modulo 53. -/
def e53_1416 : Entry := ⟨((505,370,490),(-70,665,-430),(-610,230,455)),1,0,12⟩
/-- Rotation entry 1417 in the panel certificates modulo 53. -/
def e53_1417 : Entry := ⟨((590,530,55),(-505,530,310),(170,-265,730)),2,0,2⟩
/-- Rotation entry 1418 in the panel certificates modulo 53. -/
def e53_1418 : Entry := ⟨((-310,530,505),(-730,-265,-170),(-55,530,-590)),2,0,3⟩
/-- Rotation entry 1419 in the panel certificates modulo 53. -/
def e53_1419 : Entry := ⟨((-170,505,590),(-265,530,-530),(730,310,-55)),2,0,5⟩
/-- Rotation entry 1420 in the panel certificates modulo 53. -/
def e53_1420 : Entry := ⟨((170,590,505),(-265,530,-530),(-730,-55,310)),2,0,10⟩
/-- Rotation entry 1421 in the panel certificates modulo 53. -/
def e53_1421 : Entry := ⟨((-50,-455,650),(-455,550,350),(650,350,295)),2,0,19⟩
/-- Rotation entry 1422 in the panel certificates modulo 53. -/
def e53_1422 : Entry := ⟨((-170,590,505),(265,530,-530),(730,-55,310)),3,0,7⟩
/-- Rotation entry 1423 in the panel certificates modulo 53. -/
def e53_1423 : Entry := ⟨((170,505,590),(265,530,-530),(-730,310,-55)),3,0,12⟩
/-- Rotation entry 1424 in the panel certificates modulo 53. -/
def e53_1424 : Entry := ⟨((-505,370,490),(70,665,-430),(610,230,455)),4,0,5⟩
/-- Rotation entry 1425 in the panel certificates modulo 53. -/
def e53_1425 : Entry := ⟨((-310,295,670),(230,730,-215),(695,-110,370)),4,0,12⟩
/-- Rotation entry 1426 in the panel certificates modulo 53. -/
def e53_1426 : Entry := ⟨((336,-477,540),(675,0,-420),(252,636,405)),0,1,3⟩
/-- Rotation entry 1427 in the panel certificates modulo 53. -/
def e53_1427 : Entry := ⟨((720,-315,120),(336,648,-315),(27,336,720)),0,1,5⟩
/-- Rotation entry 1428 in the panel certificates modulo 53. -/
def e53_1428 : Entry := ⟨((576,93,540),(468,324,-555),(285,-720,-180)),0,1,12⟩
/-- Rotation entry 1429 in the panel certificates modulo 53. -/
def e53_1429 : Entry := ⟨((-93,576,540),(-324,468,-555),(-720,-285,180)),0,1,14⟩
/-- Rotation entry 1430 in the panel certificates modulo 53. -/
def e53_1430 : Entry := ⟨((-120,765,180),(387,216,-660),(-684,-12,-405)),0,1,16⟩
/-- Rotation entry 1431 in the panel certificates modulo 53. -/
def e53_1431 : Entry := ⟨((-336,27,720),(-315,-720,-120),(648,-336,315)),0,1,20⟩
/-- Rotation entry 1432 in the panel certificates modulo 53. -/
def e53_1432 : Entry := ⟨((-576,93,540),(-468,324,-555),(-285,-720,-180)),0,4,5⟩
/-- Rotation entry 1433 in the panel certificates modulo 53. -/
def e53_1433 : Entry := ⟨((336,27,720),(315,-720,-120),(-648,-336,315)),0,4,13⟩
/-- Rotation entry 1434 in the panel certificates modulo 53. -/
def e53_1434 : Entry := ⟨((-336,-27,720),(-315,720,-120),(-648,-336,-315)),0,4,14⟩
/-- Rotation entry 1435 in the panel certificates modulo 53. -/
def e53_1435 : Entry := ⟨((-420,0,675),(540,-477,336),(405,636,252)),0,6,2⟩
/-- Rotation entry 1436 in the panel certificates modulo 53. -/
def e53_1436 : Entry := ⟨((420,0,675),(-540,-477,336),(-405,636,252)),0,6,3⟩
/-- Rotation entry 1437 in the panel certificates modulo 53. -/
def e53_1437 : Entry := ⟨((660,216,387),(405,-12,-684),(180,-765,120)),0,6,7⟩
/-- Rotation entry 1438 in the panel certificates modulo 53. -/
def e53_1438 : Entry := ⟨((-660,216,387),(-405,-12,-684),(-180,-765,120)),0,6,10⟩
/-- Rotation entry 1439 in the panel certificates modulo 53. -/
def e53_1439 : Entry := ⟨((-285,-288,684),(-720,285,-180),(-180,-684,-363)),0,6,19⟩
/-- Rotation entry 1440 in the panel certificates modulo 53. -/
def e53_1440 : Entry := ⟨((-180,540,555),(-720,93,-324),(-285,-576,468)),0,6,37⟩
/-- Rotation entry 1441 in the panel certificates modulo 53. -/
def e53_1441 : Entry := ⟨((-281,742,-50),(730,265,-170),(142,106,775)),1,1,2⟩
/-- Rotation entry 1442 in the panel certificates modulo 53. -/
def e53_1442 : Entry := ⟨((-169,758,170),(230,215,-730),(742,106,265)),1,1,7⟩
/-- Rotation entry 1443 in the panel certificates modulo 53. -/
def e53_1443 : Entry := ⟨((-370,89,698),(-665,-302,-314),(230,-730,215)),1,6,5⟩
/-- Rotation entry 1444 in the panel certificates modulo 53. -/
def e53_1444 : Entry := ⟨((550,-350,455),(553,154,-550),(154,697,350)),2,1,7⟩
/-- Rotation entry 1445 in the panel certificates modulo 53. -/
def e53_1445 : Entry := ⟨((758,106,215),(-169,742,230),(-170,-265,730)),3,4,3⟩
/-- Rotation entry 1446 in the panel certificates modulo 53. -/
def e53_1446 : Entry := ⟨((370,-505,490),(215,-446,-622),(670,422,-71)),3,6,13⟩
/-- Rotation entry 1447 in the panel certificates modulo 53. -/
def e53_1447 : Entry := ⟨((281,742,-50),(-730,265,-170),(-142,106,775)),4,4,3⟩
/-- Rotation entry 1448 in the panel certificates modulo 53. -/
def e53_1448 : Entry := ⟨((-310,55,730),(-722,-154,-295),(-121,778,-110)),4,4,16⟩
/-- Rotation entry 1449 in the panel certificates modulo 53. -/
def e53_1449 : Entry := ⟨((120,315,720),(180,-720,285),(765,120,-180)),0,0,25⟩
/-- Rotation entry 1450 in the panel certificates modulo 53. -/
def e53_1450 : Entry := ⟨((-790,70,55),(-70,-185,-770),(55,770,-190)),4,0,44⟩
/-- Rotation entry 1451 in the panel certificates modulo 53. -/
def e53_1451 : Entry := ⟨((-765,204,-72),(-180,-747,-204),(120,180,-765)),0,6,13⟩
/-- Rotation entry 1452 in the panel certificates modulo 53. -/
def e53_1452 : Entry := ⟨((310,505,530),(-55,590,-530),(-730,170,265)),2,0,1⟩
/-- Rotation entry 1453 in the panel certificates modulo 53. -/
def e53_1453 : Entry := ⟨((-730,230,-215),(-110,-695,-370),(-295,-310,670)),2,0,14⟩
/-- Rotation entry 1454 in the panel certificates modulo 53. -/
def e53_1454 : Entry := ⟨((-370,-490,505),(-230,-455,-610),(-665,430,-70)),2,0,15⟩
/-- Rotation entry 1455 in the panel certificates modulo 53. -/
def e53_1455 : Entry := ⟨((-110,370,695),(295,670,-310),(730,-215,230)),2,0,16⟩
/-- Rotation entry 1456 in the panel certificates modulo 53. -/
def e53_1456 : Entry := ⟨((-370,215,670),(695,230,310),(110,-730,295)),2,0,32⟩
/-- Rotation entry 1457 in the panel certificates modulo 53. -/
def e53_1457 : Entry := ⟨((-295,670,310),(730,215,230),(-110,-370,695)),4,0,18⟩
/-- Rotation entry 1458 in the panel certificates modulo 53. -/
def e53_1458 : Entry := ⟨((-230,-370,665),(610,-505,-70),(-455,-490,-430)),4,0,37⟩
/-- Rotation entry 1459 in the panel certificates modulo 53. -/
def e53_1459 : Entry := ⟨((-405,-252,636),(420,-675,0),(-540,-336,-477)),0,6,1⟩
/-- Rotation entry 1460 in the panel certificates modulo 53. -/
def e53_1460 : Entry := ⟨((-405,636,252),(540,477,-336),(-420,0,-675)),0,6,3⟩
/-- Rotation entry 1461 in the panel certificates modulo 53. -/
def e53_1461 : Entry := ⟨((-555,-180,540),(-540,-72,-579),(-180,771,72)),0,6,49⟩
/-- Rotation entry 1462 in the panel certificates modulo 53. -/
def e53_1462 : Entry := ⟨((455,650,-50),(610,-446,-247),(230,-103,754)),2,6,7⟩
/-- Rotation entry 1463 in the panel certificates modulo 53. -/
def e53_1463 : Entry := ⟨((-350,34,713),(-295,-730,-110),(-650,313,-334)),2,6,43⟩
/-- Rotation entry 1464 in the panel certificates modulo 53. -/
def e53_1464 : Entry := ⟨((185,658,406),(770,-119,-158),(-70,430,-665)),4,6,7⟩
/-- Rotation entry 1465 in the panel certificates modulo 53. -/
def e53_1465 : Entry := ⟨((-455,-550,350),(-490,7,-626),(-430,574,343)),4,6,13⟩
/-- Rotation entry 1466 in the panel certificates modulo 53. -/
def e53_1466 : Entry := ⟨((-540,180,555),(-420,405,-540),(405,660,180)),0,0,31⟩
/-- Rotation entry 1467 in the panel certificates modulo 53. -/
def e53_1467 : Entry := ⟨((-420,405,540),(405,660,-180),(540,-180,555)),0,0,42⟩
/-- Rotation entry 1468 in the panel certificates modulo 53. -/
def e53_1468 : Entry := ⟨((310,295,670),(-230,730,-215),(-695,-110,370)),1,0,5⟩
/-- Rotation entry 1469 in the panel certificates modulo 53. -/
def e53_1469 : Entry := ⟨((-70,-55,790),(770,-190,55),(185,770,70)),2,0,37⟩
/-- Rotation entry 1470 in the panel certificates modulo 53. -/
def e53_1470 : Entry := ⟨((-590,530,55),(505,530,310),(-170,-265,730)),3,0,3⟩
/-- Rotation entry 1471 in the panel certificates modulo 53. -/
def e53_1471 : Entry := ⟨((50,-455,650),(455,550,350),(-650,350,295)),3,0,14⟩
/-- Rotation entry 1472 in the panel certificates modulo 53. -/
def e53_1472 : Entry := ⟨((-675,0,420),(-252,-636,-405),(-336,477,-540)),0,1,3⟩
/-- Rotation entry 1473 in the panel certificates modulo 53. -/
def e53_1473 : Entry := ⟨((285,180,720),(-288,-684,285),(-684,363,180)),0,1,7⟩
/-- Rotation entry 1474 in the panel certificates modulo 53. -/
def e53_1474 : Entry := ⟨((336,-27,720),(315,720,-120),(648,-336,-315)),0,1,19⟩
/-- Rotation entry 1475 in the panel certificates modulo 53. -/
def e53_1475 : Entry := ⟨((-336,-477,540),(-675,0,-420),(-252,636,405)),0,4,2⟩
/-- Rotation entry 1476 in the panel certificates modulo 53. -/
def e53_1476 : Entry := ⟨((-720,-315,120),(-336,648,-315),(-27,336,720)),0,4,12⟩
/-- Rotation entry 1477 in the panel certificates modulo 53. -/
def e53_1477 : Entry := ⟨((120,765,180),(-387,216,-660),(684,-12,-405)),0,4,17⟩
/-- Rotation entry 1478 in the panel certificates modulo 53. -/
def e53_1478 : Entry := ⟨((180,540,555),(720,93,-324),(285,-576,468)),0,6,32⟩
/-- Rotation entry 1479 in the panel certificates modulo 53. -/
def e53_1479 : Entry := ⟨((310,55,730),(722,-154,-295),(121,778,-110)),1,1,17⟩
/-- Rotation entry 1480 in the panel certificates modulo 53. -/
def e53_1480 : Entry := ⟨((-758,106,215),(169,742,230),(170,-265,730)),2,1,2⟩
/-- Rotation entry 1481 in the panel certificates modulo 53. -/
def e53_1481 : Entry := ⟨((-370,-505,490),(-215,-446,-622),(-670,422,-71)),2,6,20⟩
/-- Rotation entry 1482 in the panel certificates modulo 53. -/
def e53_1482 : Entry := ⟨((-550,-350,455),(553,-154,550),(-154,697,350)),3,4,10⟩
/-- Rotation entry 1483 in the panel certificates modulo 53. -/
def e53_1483 : Entry := ⟨((169,758,170),(-230,215,-730),(-742,106,265)),4,4,10⟩
/-- Rotation entry 1484 in the panel certificates modulo 53. -/
def e53_1484 : Entry := ⟨((370,89,698),(665,-302,-314),(-230,-730,215)),4,6,12⟩
/-- Rotation entry 1485 in the panel certificates modulo 53. -/
def e53_1485 : Entry := ⟨((-55,590,530),(310,505,-530),(-730,170,-265)),1,0,1⟩
/-- Rotation entry 1486 in the panel certificates modulo 53. -/
def e53_1486 : Entry := ⟨((432,-99,660),(660,180,-405),(99,-768,-180)),0,1,53⟩
/-- Rotation entry 1487 in the panel certificates modulo 53. -/
def e53_1487 : Entry := ⟨((230,455,610),(-665,430,-70),(-370,-490,505)),2,0,15⟩
/-- Rotation entry 1488 in the panel certificates modulo 53. -/
def e53_1488 : Entry := ⟨((-70,770,-185),(-790,-55,70),(55,190,770)),2,0,45⟩
/-- Rotation entry 1489 in the panel certificates modulo 53. -/
def e53_1489 : Entry := ⟨((-70,505,610),(-430,490,-455),(665,370,-230)),4,0,45⟩
/-- Rotation entry 1490 in the panel certificates modulo 53. -/
def e53_1490 : Entry := ⟨((315,120,720),(528,504,-315),(-504,603,120)),0,1,18⟩
/-- Rotation entry 1491 in the panel certificates modulo 53. -/
def e53_1491 : Entry := ⟨((315,720,-120),(-336,27,-720),(-648,336,315)),0,1,19⟩
/-- Rotation entry 1492 in the panel certificates modulo 53. -/
def e53_1492 : Entry := ⟨((-477,-636,0),(540,-405,420),(-336,252,675)),0,1,49⟩
/-- Rotation entry 1493 in the panel certificates modulo 53. -/
def e53_1493 : Entry := ⟨((-230,730,215),(695,110,370),(-310,-295,670)),2,0,6⟩
/-- Rotation entry 1494 in the panel certificates modulo 53. -/
def e53_1494 : Entry := ⟨((-695,370,110),(-310,-670,295),(230,215,730)),2,0,8⟩
/-- Rotation entry 1495 in the panel certificates modulo 53. -/
def e53_1495 : Entry := ⟨((425,650,-170),(670,-425,50),(50,170,775)),2,0,47⟩
/-- Rotation entry 1496 in the panel certificates modulo 53. -/
def e53_1496 : Entry := ⟨((-265,530,530),(730,310,55),(170,-505,590)),1,0,6⟩
/-- Rotation entry 1497 in the panel certificates modulo 53. -/
def e53_1497 : Entry := ⟨((370,490,505),(-230,-455,610),(-665,430,70)),1,0,16⟩
/-- Rotation entry 1498 in the panel certificates modulo 53. -/
def e53_1498 : Entry := ⟨((50,170,775),(425,650,-170),(-670,425,-50)),2,0,47⟩
/-- Rotation entry 1499 in the panel certificates modulo 53. -/
def e53_1499 : Entry := ⟨((-576,-93,540),(285,-720,180),(468,324,555)),0,1,11⟩
/-- Rotation entry 1500 in the panel certificates modulo 53. -/
def e53_1500 : Entry := ⟨((-93,576,-540),(720,285,180),(-324,468,555)),0,1,13⟩
/-- Rotation entry 1501 in the panel certificates modulo 53. -/
def e53_1501 : Entry := ⟨((-684,-12,405),(120,-765,180),(387,216,660)),0,1,15⟩
/-- Rotation entry 1502 in the panel certificates modulo 53. -/
def e53_1502 : Entry := ⟨((-540,-420,405),(189,-648,-420),(552,-189,540)),0,1,43⟩
/-- Rotation entry 1503 in the panel certificates modulo 53. -/
def e53_1503 : Entry := ⟨((-660,-387,216),(-405,684,-12),(180,120,765)),0,6,6⟩
/-- Rotation entry 1504 in the panel certificates modulo 53. -/
def e53_1504 : Entry := ⟨((-120,387,684),(-180,660,-405),(765,216,12)),0,6,47⟩
/-- Rotation entry 1505 in the panel certificates modulo 53. -/
def e53_1505 : Entry := ⟨((-743,226,170),(70,610,-505),(-274,-457,-590)),2,1,49⟩
/-- Rotation entry 1506 in the panel certificates modulo 53. -/
def e53_1506 : Entry := ⟨((-610,446,247),(455,650,-50),(-230,103,-754)),2,6,7⟩
/-- Rotation entry 1507 in the panel certificates modulo 53. -/
def e53_1507 : Entry := ⟨((742,106,-265),(265,-530,530),(106,583,530)),2,1,0⟩
/-- Rotation entry 1508 in the panel certificates modulo 53. -/
def e53_1508 : Entry := ⟨((583,-530,-106),(-106,-265,742),(530,530,265)),2,2,0⟩
/-- Rotation entry 1509 in the panel certificates modulo 53. -/
def e53_1509 : Entry := ⟨((742,-265,106),(-265,-530,530),(106,530,583)),3,2,0⟩
/-- Rotation entry 1510 in the panel certificates modulo 53. -/
def e53_1510 : Entry := ⟨((-180,555,-540),(-660,180,405),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 1511 in the panel certificates modulo 53. -/
def e53_1511 : Entry := ⟨((-310,295,-670),(-695,110,370),(-230,-730,-215)),3,0,11⟩
/-- Rotation entry 1512 in the panel certificates modulo 53. -/
def e53_1512 : Entry := ⟨((370,110,-695),(-215,-730,-230),(670,-295,310)),3,0,25⟩
/-- Rotation entry 1513 in the panel certificates modulo 53. -/
def e53_1513 : Entry := ⟨((730,-295,-110),(230,310,695),(215,670,-370)),3,0,41⟩
/-- Rotation entry 1514 in the panel certificates modulo 53. -/
def e53_1514 : Entry := ⟨((670,50,-425),(425,-170,650),(-50,-775,-170)),3,0,45⟩
/-- Rotation entry 1515 in the panel certificates modulo 53. -/
def e53_1515 : Entry := ⟨((425,-50,-670),(-170,-775,-50),(650,-170,425)),3,0,51⟩
/-- Rotation entry 1516 in the panel certificates modulo 53. -/
def e53_1516 : Entry := ⟨((540,-180,-555),(-579,-72,-540),(-72,-771,180)),0,1,31⟩
/-- Rotation entry 1517 in the panel certificates modulo 53. -/
def e53_1517 : Entry := ⟨((576,468,-285),(93,324,720),(540,-555,180)),0,1,34⟩
/-- Rotation entry 1518 in the panel certificates modulo 53. -/
def e53_1518 : Entry := ⟨((660,180,-405),(432,-99,660),(-99,768,180)),0,1,53⟩
/-- Rotation entry 1519 in the panel certificates modulo 53. -/
def e53_1519 : Entry := ⟨((180,555,-540),(660,180,405),(405,-540,-420)),0,0,36⟩
/-- Rotation entry 1520 in the panel certificates modulo 53. -/
def e53_1520 : Entry := ⟨((590,505,170),(55,-310,730),(530,-530,-265)),3,0,24⟩
/-- Rotation entry 1521 in the panel certificates modulo 53. -/
def e53_1521 : Entry := ⟨((336,-477,-540),(-252,-636,405),(675,0,420)),0,1,2⟩
/-- Rotation entry 1522 in the panel certificates modulo 53. -/
def e53_1522 : Entry := ⟨((-648,336,-315),(-315,-720,-120),(336,-27,-720)),0,1,20⟩
/-- Rotation entry 1523 in the panel certificates modulo 53. -/
def e53_1523 : Entry := ⟨((265,530,-530),(170,505,590),(730,-310,55)),3,0,12⟩
/-- Rotation entry 1524 in the panel certificates modulo 53. -/
def e53_1524 : Entry := ⟨((265,-730,-170),(-530,-55,-590),(530,310,-505)),3,0,30⟩
/-- Rotation entry 1525 in the panel certificates modulo 53. -/
def e53_1525 : Entry := ⟨((265,106,-742),(-530,583,-106),(530,530,265)),2,5,0⟩
/-- Rotation entry 1526 in the panel certificates modulo 53. -/
def e53_1526 : Entry := ⟨((420,0,-675),(540,477,336),(-405,636,-252)),0,5,2⟩
/-- Rotation entry 1527 in the panel certificates modulo 53. -/
def e53_1527 : Entry := ⟨((-420,0,-675),(-540,477,336),(405,636,-252)),0,5,3⟩
/-- Rotation entry 1528 in the panel certificates modulo 53. -/
def e53_1528 : Entry := ⟨((720,-285,-180),(-180,-684,363),(-285,-288,-684)),0,5,20⟩
/-- Rotation entry 1529 in the panel certificates modulo 53. -/
def e53_1529 : Entry := ⟨((120,-315,-720),(315,-648,336),(720,336,-27)),0,5,24⟩
/-- Rotation entry 1530 in the panel certificates modulo 53. -/
def e53_1530 : Entry := ⟨((795,0,0),(0,741,288),(0,288,-741)),0,5,30⟩
/-- Rotation entry 1531 in the panel certificates modulo 53. -/
def e53_1531 : Entry := ⟨((405,180,-660),(180,-768,-99),(-660,-99,-432)),0,5,34⟩
/-- Rotation entry 1532 in the panel certificates modulo 53. -/
def e53_1532 : Entry := ⟨((-180,-72,-771),(-540,579,72),(555,540,-180)),0,5,50⟩
/-- Rotation entry 1533 in the panel certificates modulo 53. -/
def e53_1533 : Entry := ⟨((610,-247,-446),(455,-50,650),(-230,-754,103)),3,5,5⟩
/-- Rotation entry 1534 in the panel certificates modulo 53. -/
def e53_1534 : Entry := ⟨((-530,-265,-530),(-265,742,-106),(530,106,-583)),3,6,0⟩
/-- Rotation entry 1535 in the panel certificates modulo 53. -/
def e53_1535 : Entry := ⟨((590,-55,-530),(170,-730,265),(505,310,530)),2,0,4⟩
/-- Rotation entry 1536 in the panel certificates modulo 53. -/
def e53_1536 : Entry := ⟨((310,295,-670),(695,110,370),(230,-730,-215)),2,0,6⟩
/-- Rotation entry 1537 in the panel certificates modulo 53. -/
def e53_1537 : Entry := ⟨((550,-455,350),(-350,-650,-295),(455,50,-650)),2,0,12⟩
/-- Rotation entry 1538 in the panel certificates modulo 53. -/
def e53_1538 : Entry := ⟨((215,-730,-230),(-370,110,-695),(670,295,-310)),2,0,24⟩
/-- Rotation entry 1539 in the panel certificates modulo 53. -/
def e53_1539 : Entry := ⟨((425,-670,-50),(170,50,775),(650,425,-170)),2,0,33⟩
/-- Rotation entry 1540 in the panel certificates modulo 53. -/
def e53_1540 : Entry := ⟨((-55,-190,-770),(70,-770,185),(790,55,-70)),2,0,45⟩
/-- Rotation entry 1541 in the panel certificates modulo 53. -/
def e53_1541 : Entry := ⟨((790,70,-55),(70,-185,770),(55,-770,-190)),2,0,46⟩
/-- Rotation entry 1542 in the panel certificates modulo 53. -/
def e53_1542 : Entry := ⟨((720,120,315),(-120,-603,504),(315,-504,-528)),0,6,8⟩
/-- Rotation entry 1543 in the panel certificates modulo 53. -/
def e53_1543 : Entry := ⟨((-180,204,-747),(120,765,180),(765,-72,-204)),0,6,17⟩
/-- Rotation entry 1544 in the panel certificates modulo 53. -/
def e53_1544 : Entry := ⟨((420,-648,189),(405,420,540),(540,189,-552)),0,6,51⟩
/-- Rotation entry 1545 in the panel certificates modulo 53. -/
def e53_1545 : Entry := ⟨((420,-189,-648),(-540,-552,-189),(405,-540,420)),0,6,53⟩
/-- Rotation entry 1546 in the panel certificates modulo 53. -/
def e53_1546 : Entry := ⟨((-215,-446,-622),(-370,-505,490),(670,-422,71)),2,6,20⟩
/-- Rotation entry 1547 in the panel certificates modulo 53. -/
def e53_1547 : Entry := ⟨((55,310,-730),(-790,86,-23),(-70,-727,-314)),2,6,25⟩
/-- Rotation entry 1548 in the panel certificates modulo 53. -/
def e53_1548 : Entry := ⟨((170,425,-650),(-650,442,119),(425,506,442)),2,6,41⟩
/-- Rotation entry 1549 in the panel certificates modulo 53. -/
def e53_1549 : Entry := ⟨((650,-313,334),(-295,-730,-110),(350,-34,-713)),2,6,43⟩
/-- Rotation entry 1550 in the panel certificates modulo 53. -/
def e53_1550 : Entry := ⟨((530,-265,-530),(265,742,-106),(-530,106,-583)),2,6,0⟩
/-- Rotation entry 1551 in the panel certificates modulo 53. -/
def e53_1551 : Entry := ⟨((-530,-265,-530),(-583,106,530),(106,-742,265)),3,1,0⟩
/-- Rotation entry 1552 in the panel certificates modulo 53. -/
def e53_1552 : Entry := ⟨((-265,-106,-742),(-530,583,106),(530,530,-265)),1,6,0⟩
/-- Rotation entry 1553 in the panel certificates modulo 53. -/
def e53_1553 : Entry := ⟨((265,-106,-742),(530,583,106),(-530,530,-265)),4,6,0⟩
/-- Rotation entry 1554 in the panel certificates modulo 53. -/
def e53_1554 : Entry := ⟨((-265,106,-742),(530,583,-106),(-530,530,265)),3,5,0⟩
/-- Rotation entry 1555 in the panel certificates modulo 53. -/
def e53_1555 : Entry := ⟨((-265,530,-530),(-170,505,590),(-730,-310,55)),2,0,5⟩
/-- Rotation entry 1556 in the panel certificates modulo 53. -/
def e53_1556 : Entry := ⟨((-370,110,-695),(215,-730,-230),(-670,-295,310)),2,0,24⟩
/-- Rotation entry 1557 in the panel certificates modulo 53. -/
def e53_1557 : Entry := ⟨((-730,-295,-110),(-230,310,695),(-215,670,-370)),2,0,40⟩
/-- Rotation entry 1558 in the panel certificates modulo 53. -/
def e53_1558 : Entry := ⟨((-720,-285,-180),(180,-684,363),(285,-288,-684)),0,5,13⟩
/-- Rotation entry 1559 in the panel certificates modulo 53. -/
def e53_1559 : Entry := ⟨((-120,-315,-720),(-315,-648,336),(-720,336,-27)),0,5,25⟩
/-- Rotation entry 1560 in the panel certificates modulo 53. -/
def e53_1560 : Entry := ⟨((-795,0,0),(0,741,288),(0,288,-741)),0,5,30⟩
/-- Rotation entry 1561 in the panel certificates modulo 53. -/
def e53_1561 : Entry := ⟨((-405,180,-660),(-180,-768,-99),(660,-99,-432)),0,5,35⟩
/-- Rotation entry 1562 in the panel certificates modulo 53. -/
def e53_1562 : Entry := ⟨((180,-72,-771),(540,579,72),(-555,540,-180)),0,5,43⟩
/-- Rotation entry 1563 in the panel certificates modulo 53. -/
def e53_1563 : Entry := ⟨((-610,-247,-446),(-455,-50,650),(230,-754,103)),2,5,12⟩
/-- Rotation entry 1564 in the panel certificates modulo 53. -/
def e53_1564 : Entry := ⟨((-742,106,-265),(-265,-530,530),(-106,583,530)),3,4,0⟩
/-- Rotation entry 1565 in the panel certificates modulo 53. -/
def e53_1565 : Entry := ⟨((-265,-730,-170),(530,-55,-590),(-530,310,-505)),2,0,30⟩
/-- Rotation entry 1566 in the panel certificates modulo 53. -/
def e53_1566 : Entry := ⟨((-336,-477,-540),(252,-636,405),(-675,0,420)),0,4,3⟩
/-- Rotation entry 1567 in the panel certificates modulo 53. -/
def e53_1567 : Entry := ⟨((648,336,-315),(315,-720,-120),(-336,-27,-720)),0,4,13⟩
/-- Rotation entry 1568 in the panel certificates modulo 53. -/
def e53_1568 : Entry := ⟨((-576,468,-285),(-93,324,720),(-540,-555,180)),0,4,35⟩
/-- Rotation entry 1569 in the panel certificates modulo 53. -/
def e53_1569 : Entry := ⟨((-590,505,170),(-55,-310,730),(-530,-530,-265)),2,0,25⟩
/-- Rotation entry 1570 in the panel certificates modulo 53. -/
def e53_1570 : Entry := ⟨((-670,50,-425),(-425,-170,650),(50,-775,-170)),2,0,48⟩
/-- Rotation entry 1571 in the panel certificates modulo 53. -/
def e53_1571 : Entry := ⟨((-742,-265,106),(265,-530,530),(-106,530,583)),2,3,0⟩
/-- Rotation entry 1572 in the panel certificates modulo 53. -/
def e53_1572 : Entry := ⟨((-583,-530,-106),(106,-265,742),(-530,530,265)),3,3,0⟩
/-- Rotation entry 1573 in the panel certificates modulo 53. -/
def e53_1573 : Entry := ⟨((-425,-50,-670),(170,-775,-50),(-650,-170,425)),2,0,54⟩
/-- Rotation entry 1574 in the panel certificates modulo 53. -/
def e53_1574 : Entry := ⟨((-540,-180,-555),(579,-72,-540),(72,-771,180)),0,4,38⟩
/-- Rotation entry 1575 in the panel certificates modulo 53. -/
def e53_1575 : Entry := ⟨((-660,180,-405),(-432,-99,660),(99,768,180)),0,4,52⟩
/-- Rotation entry 1576 in the panel certificates modulo 53. -/
def e53_1576 : Entry := ⟨((530,-265,-530),(583,106,530),(-106,-742,265)),2,4,0⟩
/-- Rotation entry 1577 in the panel certificates modulo 53. -/
def e53_1577 : Entry := ⟨((-590,-55,-530),(-170,-730,265),(-505,310,530)),3,0,1⟩
/-- Rotation entry 1578 in the panel certificates modulo 53. -/
def e53_1578 : Entry := ⟨((-550,-455,350),(350,-650,-295),(-455,50,-650)),3,0,5⟩
/-- Rotation entry 1579 in the panel certificates modulo 53. -/
def e53_1579 : Entry := ⟨((-215,-730,-230),(370,110,-695),(-670,295,-310)),3,0,25⟩
/-- Rotation entry 1580 in the panel certificates modulo 53. -/
def e53_1580 : Entry := ⟨((-425,-670,-50),(-170,50,775),(-650,425,-170)),3,0,36⟩
/-- Rotation entry 1581 in the panel certificates modulo 53. -/
def e53_1581 : Entry := ⟨((-790,70,-55),(-70,-185,770),(-55,-770,-190)),3,0,47⟩
/-- Rotation entry 1582 in the panel certificates modulo 53. -/
def e53_1582 : Entry := ⟨((55,-190,-770),(-70,-770,185),(-790,55,-70)),3,0,48⟩
/-- Rotation entry 1583 in the panel certificates modulo 53. -/
def e53_1583 : Entry := ⟨((-720,120,315),(120,-603,504),(-315,-504,-528)),0,6,9⟩
/-- Rotation entry 1584 in the panel certificates modulo 53. -/
def e53_1584 : Entry := ⟨((180,204,-747),(-120,765,180),(-765,-72,-204)),0,6,16⟩
/-- Rotation entry 1585 in the panel certificates modulo 53. -/
def e53_1585 : Entry := ⟨((-420,-189,-648),(540,-552,-189),(-405,-540,420)),0,6,52⟩
/-- Rotation entry 1586 in the panel certificates modulo 53. -/
def e53_1586 : Entry := ⟨((-420,-648,189),(-405,420,540),(-540,189,-552)),0,6,54⟩
/-- Rotation entry 1587 in the panel certificates modulo 53. -/
def e53_1587 : Entry := ⟨((215,-446,-622),(370,-505,490),(-670,-422,71)),3,6,13⟩
/-- Rotation entry 1588 in the panel certificates modulo 53. -/
def e53_1588 : Entry := ⟨((-55,310,-730),(790,86,-23),(70,-727,-314)),3,6,24⟩
/-- Rotation entry 1589 in the panel certificates modulo 53. -/
def e53_1589 : Entry := ⟨((-170,425,-650),(650,442,119),(-425,506,442)),3,6,40⟩
/-- Rotation entry 1590 in the panel certificates modulo 53. -/
def e53_1590 : Entry := ⟨((-650,-313,334),(295,-730,-110),(-350,-34,-713)),3,6,50⟩
/-- Rotation entry 1591 in the panel certificates modulo 53. -/
def e53_1591 : Entry := ⟨((505,170,-590),(-530,-265,-530),(-310,730,-55)),3,0,20⟩
/-- Rotation entry 1592 in the panel certificates modulo 53. -/
def e53_1592 : Entry := ⟨((285,288,-684),(-720,285,-180),(-180,-684,-363)),0,6,19⟩
/-- Rotation entry 1593 in the panel certificates modulo 53. -/
def e53_1593 : Entry := ⟨((720,324,93),(180,-555,540),(285,-468,-576)),0,6,33⟩
/-- Rotation entry 1594 in the panel certificates modulo 53. -/
def e53_1594 : Entry := ⟨((505,-590,170),(-530,-530,-265),(-310,-55,730)),2,0,18⟩
/-- Rotation entry 1595 in the panel certificates modulo 53. -/
def e53_1595 : Entry := ⟨((285,-684,288),(-720,-180,285),(-180,-363,-684)),0,5,16⟩
/-- Rotation entry 1596 in the panel certificates modulo 53. -/
def e53_1596 : Entry := ⟨((-505,170,-590),(530,-265,-530),(310,730,-55)),2,0,13⟩
/-- Rotation entry 1597 in the panel certificates modulo 53. -/
def e53_1597 : Entry := ⟨((-285,288,-684),(720,285,-180),(180,-684,-363)),0,6,14⟩
/-- Rotation entry 1598 in the panel certificates modulo 53. -/
def e53_1598 : Entry := ⟨((-720,324,93),(-180,-555,540),(-285,-468,-576)),0,6,36⟩
/-- Rotation entry 1599 in the panel certificates modulo 53. -/
def e53_1599 : Entry := ⟨((-505,-590,170),(530,-530,-265),(310,-55,730)),3,0,15⟩
/-- Rotation entry 1600 in the panel certificates modulo 53. -/
def e53_1600 : Entry := ⟨((-285,-684,288),(720,-180,285),(180,-363,-684)),0,5,17⟩
/-- Rotation entry 1601 in the panel certificates modulo 53. -/
def e53_1601 : Entry := ⟨((-120,720,-315),(-765,-180,-120),(-180,285,720)),0,0,28⟩
/-- Rotation entry 1602 in the panel certificates modulo 53. -/
def e53_1602 : Entry := ⟨((530,530,-265),(-55,-310,-730),(590,-505,170)),1,0,26⟩
/-- Rotation entry 1603 in the panel certificates modulo 53. -/
def e53_1603 : Entry := ⟨((-370,665,230),(-505,-70,-610),(490,430,-455)),1,0,41⟩
/-- Rotation entry 1604 in the panel certificates modulo 53. -/
def e53_1604 : Entry := ⟨((190,55,770),(-55,-790,70),(770,-70,-185)),2,0,34⟩
/-- Rotation entry 1605 in the panel certificates modulo 53. -/
def e53_1605 : Entry := ⟨((-230,370,665),(-455,490,-430),(610,505,-70)),2,0,51⟩
/-- Rotation entry 1606 in the panel certificates modulo 53. -/
def e53_1606 : Entry := ⟨((180,555,-540),(771,-180,72),(72,540,579)),0,3,36⟩
/-- Rotation entry 1607 in the panel certificates modulo 53. -/
def e53_1607 : Entry := ⟨((552,540,189),(-189,420,-648),(540,-405,-420)),0,3,46⟩
/-- Rotation entry 1608 in the panel certificates modulo 53. -/
def e53_1608 : Entry := ⟨((540,-93,576),(180,-720,-285),(-555,-324,468)),0,5,26⟩
/-- Rotation entry 1609 in the panel certificates modulo 53. -/
def e53_1609 : Entry := ⟨((405,540,420),(420,189,-648),(-540,552,-189)),0,5,33⟩
/-- Rotation entry 1610 in the panel certificates modulo 53. -/
def e53_1610 : Entry := ⟨((-180,768,99),(-660,-99,-432),(405,180,-660)),0,5,34⟩
/-- Rotation entry 1611 in the panel certificates modulo 53. -/
def e53_1611 : Entry := ⟨((-405,540,420),(-420,189,-648),(540,552,-189)),0,5,36⟩
/-- Rotation entry 1612 in the panel certificates modulo 53. -/
def e53_1612 : Entry := ⟨((0,477,636),(-675,-336,252),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 1613 in the panel certificates modulo 53. -/
def e53_1613 : Entry := ⟨((720,315,-120),(315,-528,504),(-120,504,603)),0,6,12⟩
/-- Rotation entry 1614 in the panel certificates modulo 53. -/
def e53_1614 : Entry := ⟨((405,540,420),(420,189,-648),(540,-552,189)),0,5,33⟩
/-- Rotation entry 1615 in the panel certificates modulo 53. -/
def e53_1615 : Entry := ⟨((741,0,288),(-288,0,741),(0,795,0)),0,2,3⟩
/-- Rotation entry 1616 in the panel certificates modulo 53. -/
def e53_1616 : Entry := ⟨((-741,0,288),(288,0,741),(0,795,0)),0,3,2⟩
/-- Rotation entry 1617 in the panel certificates modulo 53. -/
def e53_1617 : Entry := ⟨((-190,55,770),(55,-790,70),(-770,-70,-185)),3,0,35⟩
/-- Rotation entry 1618 in the panel certificates modulo 53. -/
def e53_1618 : Entry := ⟨((-552,540,189),(189,420,-648),(-540,-405,-420)),0,2,47⟩
/-- Rotation entry 1619 in the panel certificates modulo 53. -/
def e53_1619 : Entry := ⟨((-405,540,420),(-420,189,-648),(-540,-552,189)),0,5,36⟩
/-- Rotation entry 1620 in the panel certificates modulo 53. -/
def e53_1620 : Entry := ⟨((120,720,-315),(765,-180,-120),(180,285,720)),0,0,21⟩
/-- Rotation entry 1621 in the panel certificates modulo 53. -/
def e53_1621 : Entry := ⟨((230,370,665),(455,490,-430),(-610,505,-70)),3,0,54⟩
/-- Rotation entry 1622 in the panel certificates modulo 53. -/
def e53_1622 : Entry := ⟨((-530,530,-265),(55,-310,-730),(-590,-505,170)),4,0,23⟩
/-- Rotation entry 1623 in the panel certificates modulo 53. -/
def e53_1623 : Entry := ⟨((370,665,230),(505,-70,-610),(-490,430,-455)),4,0,40⟩
/-- Rotation entry 1624 in the panel certificates modulo 53. -/
def e53_1624 : Entry := ⟨((-180,555,-540),(-771,-180,72),(-72,540,579)),0,2,33⟩
/-- Rotation entry 1625 in the panel certificates modulo 53. -/
def e53_1625 : Entry := ⟨((-540,-93,576),(-180,-720,-285),(555,-324,468)),0,5,23⟩
/-- Rotation entry 1626 in the panel certificates modulo 53. -/
def e53_1626 : Entry := ⟨((180,768,99),(660,-99,-432),(-405,180,-660)),0,5,35⟩
/-- Rotation entry 1627 in the panel certificates modulo 53. -/
def e53_1627 : Entry := ⟨((0,477,636),(675,-336,252),(420,540,-405)),0,5,40⟩
/-- Rotation entry 1628 in the panel certificates modulo 53. -/
def e53_1628 : Entry := ⟨((-720,315,-120),(-315,-528,504),(120,504,603)),0,6,5⟩
/-- Rotation entry 1629 in the panel certificates modulo 53. -/
def e53_1629 : Entry := ⟨((-265,-530,530),(-742,106,-265),(106,-583,-530)),3,4,0⟩
/-- Rotation entry 1630 in the panel certificates modulo 53. -/
def e53_1630 : Entry := ⟨((-170,-425,650),(-775,50,-170),(50,-670,-425)),2,0,41⟩
/-- Rotation entry 1631 in the panel certificates modulo 53. -/
def e53_1631 : Entry := ⟨((120,-315,720),(603,504,120),(504,-528,-315)),0,1,23⟩
/-- Rotation entry 1632 in the panel certificates modulo 53. -/
def e53_1632 : Entry := ⟨((0,-675,-420),(-636,252,-405),(477,336,-540)),0,1,29⟩
/-- Rotation entry 1633 in the panel certificates modulo 53. -/
def e53_1633 : Entry := ⟨((324,-93,-720),(555,540,180),(468,-576,285)),0,1,48⟩
/-- Rotation entry 1634 in the panel certificates modulo 53. -/
def e53_1634 : Entry := ⟨((189,-420,-648),(-540,405,-420),(-552,-540,189)),0,2,49⟩
/-- Rotation entry 1635 in the panel certificates modulo 53. -/
def e53_1635 : Entry := ⟨((180,-405,-660),(768,180,99),(99,-660,432)),0,2,50⟩
/-- Rotation entry 1636 in the panel certificates modulo 53. -/
def e53_1636 : Entry := ⟨((775,-170,50),(-50,-425,-670),(-170,-650,425)),2,0,31⟩
/-- Rotation entry 1637 in the panel certificates modulo 53. -/
def e53_1637 : Entry := ⟨((770,-190,55),(-70,-55,790),(-185,-770,-70)),2,0,37⟩
/-- Rotation entry 1638 in the panel certificates modulo 53. -/
def e53_1638 : Entry := ⟨((675,-420,0),(336,540,-477),(-252,-405,-636)),0,2,4⟩
/-- Rotation entry 1639 in the panel certificates modulo 53. -/
def e53_1639 : Entry := ⟨((336,-315,648),(720,120,-315),(-27,-720,-336)),0,2,7⟩
/-- Rotation entry 1640 in the panel certificates modulo 53. -/
def e53_1640 : Entry := ⟨((315,-648,-336),(720,336,27),(-120,315,-720)),0,6,23⟩
/-- Rotation entry 1641 in the panel certificates modulo 53. -/
def e53_1641 : Entry := ⟨((540,-552,-189),(405,540,-420),(-420,-189,-648)),0,6,52⟩
/-- Rotation entry 1642 in the panel certificates modulo 53. -/
def e53_1642 : Entry := ⟨((697,-350,-154),(350,455,550),(-154,-550,553)),2,2,26⟩
/-- Rotation entry 1643 in the panel certificates modulo 53. -/
def e53_1643 : Entry := ⟨((-770,-190,55),(70,-55,790),(185,-770,-70)),3,0,32⟩
/-- Rotation entry 1644 in the panel certificates modulo 53. -/
def e53_1644 : Entry := ⟨((-775,-170,50),(50,-425,-670),(170,-650,425)),3,0,38⟩
/-- Rotation entry 1645 in the panel certificates modulo 53. -/
def e53_1645 : Entry := ⟨((-675,-420,0),(-336,540,-477),(252,-405,-636)),0,3,1⟩
/-- Rotation entry 1646 in the panel certificates modulo 53. -/
def e53_1646 : Entry := ⟨((-336,-315,648),(-720,120,-315),(27,-720,-336)),0,3,10⟩
/-- Rotation entry 1647 in the panel certificates modulo 53. -/
def e53_1647 : Entry := ⟨((-189,-420,-648),(540,405,-420),(552,-540,189)),0,3,44⟩
/-- Rotation entry 1648 in the panel certificates modulo 53. -/
def e53_1648 : Entry := ⟨((-315,-648,-336),(-720,336,27),(120,315,-720)),0,6,26⟩
/-- Rotation entry 1649 in the panel certificates modulo 53. -/
def e53_1649 : Entry := ⟨((-540,-552,-189),(-405,540,-420),(420,-189,-648)),0,6,53⟩
/-- Rotation entry 1650 in the panel certificates modulo 53. -/
def e53_1650 : Entry := ⟨((-697,-350,-154),(-350,455,550),(154,-550,553)),3,3,23⟩
/-- Rotation entry 1651 in the panel certificates modulo 53. -/
def e53_1651 : Entry := ⟨((265,-530,530),(742,106,-265),(-106,-583,-530)),2,1,0⟩
/-- Rotation entry 1652 in the panel certificates modulo 53. -/
def e53_1652 : Entry := ⟨((170,-425,650),(775,50,-170),(-50,-670,-425)),3,0,40⟩
/-- Rotation entry 1653 in the panel certificates modulo 53. -/
def e53_1653 : Entry := ⟨((0,-420,675),(477,-540,-336),(-636,-405,-252)),0,3,29⟩
/-- Rotation entry 1654 in the panel certificates modulo 53. -/
def e53_1654 : Entry := ⟨((-180,-405,-660),(-768,180,99),(-99,-660,432)),0,3,43⟩
/-- Rotation entry 1655 in the panel certificates modulo 53. -/
def e53_1655 : Entry := ⟨((-120,-315,720),(-603,504,120),(-504,-528,-315)),0,4,26⟩
/-- Rotation entry 1656 in the panel certificates modulo 53. -/
def e53_1656 : Entry := ⟨((-324,-93,-720),(-555,540,180),(-468,-576,285)),0,4,45⟩
/-- Rotation entry 1657 in the panel certificates modulo 53. -/
def e53_1657 : Entry := ⟨((530,-265,530),(-55,-730,-310),(590,170,-505)),1,0,28⟩
/-- Rotation entry 1658 in the panel certificates modulo 53. -/
def e53_1658 : Entry := ⟨((-370,230,665),(-505,-610,-70),(490,-455,430)),1,0,38⟩
/-- Rotation entry 1659 in the panel certificates modulo 53. -/
def e53_1659 : Entry := ⟨((-230,665,370),(-455,-430,490),(610,-70,505)),3,0,33⟩
/-- Rotation entry 1660 in the panel certificates modulo 53. -/
def e53_1660 : Entry := ⟨((190,770,55),(-55,70,-790),(770,-185,-70)),3,0,39⟩
/-- Rotation entry 1661 in the panel certificates modulo 53. -/
def e53_1661 : Entry := ⟨((552,189,540),(-189,-648,420),(-540,420,405)),0,4,48⟩
/-- Rotation entry 1662 in the panel certificates modulo 53. -/
def e53_1662 : Entry := ⟨((72,579,540),(-771,-72,180),(-180,540,-555)),0,4,54⟩
/-- Rotation entry 1663 in the panel certificates modulo 53. -/
def e53_1663 : Entry := ⟨((540,477,336),(420,0,-675),(405,-636,252)),0,5,2⟩
/-- Rotation entry 1664 in the panel certificates modulo 53. -/
def e53_1664 : Entry := ⟨((-120,-504,603),(-720,315,120),(315,528,504)),0,5,6⟩
/-- Rotation entry 1665 in the panel certificates modulo 53. -/
def e53_1665 : Entry := ⟨((720,-120,315),(315,504,-528),(-120,603,504)),0,5,10⟩
/-- Rotation entry 1666 in the panel certificates modulo 53. -/
def e53_1666 : Entry := ⟨((555,180,540),(-540,-72,579),(180,-771,72)),0,5,46⟩
/-- Rotation entry 1667 in the panel certificates modulo 53. -/
def e53_1667 : Entry := ⟨((285,576,468),(-180,540,-555),(720,-93,-324)),0,5,54⟩
/-- Rotation entry 1668 in the panel certificates modulo 53. -/
def e53_1668 : Entry := ⟨((120,-603,504),(-720,120,315),(315,504,528)),0,6,9⟩
/-- Rotation entry 1669 in the panel certificates modulo 53. -/
def e53_1669 : Entry := ⟨((540,576,-93),(180,-285,-720),(-555,468,-324)),0,6,28⟩
/-- Rotation entry 1670 in the panel certificates modulo 53. -/
def e53_1670 : Entry := ⟨((0,636,477),(-675,252,-336),(-420,-405,540)),0,6,38⟩
/-- Rotation entry 1671 in the panel certificates modulo 53. -/
def e53_1671 : Entry := ⟨((-180,99,768),(-660,-432,-99),(405,-660,180)),0,6,39⟩
/-- Rotation entry 1672 in the panel certificates modulo 53. -/
def e53_1672 : Entry := ⟨((405,420,540),(420,-648,189),(-540,-189,552)),0,6,51⟩
/-- Rotation entry 1673 in the panel certificates modulo 53. -/
def e53_1673 : Entry := ⟨((552,189,540),(-189,-648,420),(540,-420,-405)),0,4,48⟩
/-- Rotation entry 1674 in the panel certificates modulo 53. -/
def e53_1674 : Entry := ⟨((741,288,0),(-288,741,0),(0,0,795)),0,1,4⟩
/-- Rotation entry 1675 in the panel certificates modulo 53. -/
def e53_1675 : Entry := ⟨((-741,288,0),(288,741,0),(0,0,795)),0,4,1⟩
/-- Rotation entry 1676 in the panel certificates modulo 53. -/
def e53_1676 : Entry := ⟨((-190,770,55),(55,70,-790),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 1677 in the panel certificates modulo 53. -/
def e53_1677 : Entry := ⟨((-552,189,540),(189,-648,420),(-540,-420,-405)),0,1,45⟩
/-- Rotation entry 1678 in the panel certificates modulo 53. -/
def e53_1678 : Entry := ⟨((230,665,370),(455,-430,490),(-610,-70,505)),2,0,36⟩
/-- Rotation entry 1679 in the panel certificates modulo 53. -/
def e53_1679 : Entry := ⟨((-530,-265,530),(55,-730,-310),(-590,170,-505)),4,0,21⟩
/-- Rotation entry 1680 in the panel certificates modulo 53. -/
def e53_1680 : Entry := ⟨((370,230,665),(505,-610,-70),(-490,-455,430)),4,0,31⟩
/-- Rotation entry 1681 in the panel certificates modulo 53. -/
def e53_1681 : Entry := ⟨((-552,189,540),(189,-648,420),(540,420,405)),0,1,45⟩
/-- Rotation entry 1682 in the panel certificates modulo 53. -/
def e53_1682 : Entry := ⟨((-72,579,540),(771,-72,180),(180,540,-555)),0,1,51⟩
/-- Rotation entry 1683 in the panel certificates modulo 53. -/
def e53_1683 : Entry := ⟨((-540,477,336),(-420,0,-675),(-405,-636,252)),0,5,3⟩
/-- Rotation entry 1684 in the panel certificates modulo 53. -/
def e53_1684 : Entry := ⟨((-720,-120,315),(-315,504,-528),(120,603,504)),0,5,7⟩
/-- Rotation entry 1685 in the panel certificates modulo 53. -/
def e53_1685 : Entry := ⟨((120,-504,603),(720,315,120),(-315,528,504)),0,5,11⟩
/-- Rotation entry 1686 in the panel certificates modulo 53. -/
def e53_1686 : Entry := ⟨((-555,180,540),(540,-72,579),(-180,-771,72)),0,5,47⟩
/-- Rotation entry 1687 in the panel certificates modulo 53. -/
def e53_1687 : Entry := ⟨((-285,576,468),(180,540,-555),(-720,-93,-324)),0,5,51⟩
/-- Rotation entry 1688 in the panel certificates modulo 53. -/
def e53_1688 : Entry := ⟨((-120,-603,504),(720,120,315),(-315,504,528)),0,6,8⟩
/-- Rotation entry 1689 in the panel certificates modulo 53. -/
def e53_1689 : Entry := ⟨((-540,576,-93),(-180,-285,-720),(555,468,-324)),0,6,21⟩
/-- Rotation entry 1690 in the panel certificates modulo 53. -/
def e53_1690 : Entry := ⟨((0,636,477),(675,252,-336),(420,-405,540)),0,6,31⟩
/-- Rotation entry 1691 in the panel certificates modulo 53. -/
def e53_1691 : Entry := ⟨((180,99,768),(660,-432,-99),(-405,-660,180)),0,6,42⟩
/-- Rotation entry 1692 in the panel certificates modulo 53. -/
def e53_1692 : Entry := ⟨((-405,420,540),(-420,-648,189),(540,-189,552)),0,6,54⟩
/-- Rotation entry 1693 in the panel certificates modulo 53. -/
def e53_1693 : Entry := ⟨((-265,530,-530),(-742,-265,106),(106,-530,-583)),2,3,0⟩
/-- Rotation entry 1694 in the panel certificates modulo 53. -/
def e53_1694 : Entry := ⟨((50,-425,-670),(-775,-170,50),(-170,650,-425)),3,0,38⟩
/-- Rotation entry 1695 in the panel certificates modulo 53. -/
def e53_1695 : Entry := ⟨((0,675,-420),(-477,-336,-540),(636,-252,-405)),0,1,30⟩
/-- Rotation entry 1696 in the panel certificates modulo 53. -/
def e53_1696 : Entry := ⟨((189,-648,-420),(-540,-420,405),(-552,189,-540)),0,1,43⟩
/-- Rotation entry 1697 in the panel certificates modulo 53. -/
def e53_1697 : Entry := ⟨((180,-660,-405),(768,99,180),(99,432,-660)),0,1,44⟩
/-- Rotation entry 1698 in the panel certificates modulo 53. -/
def e53_1698 : Entry := ⟨((504,-315,-528),(-120,-720,315),(603,120,504)),0,2,21⟩
/-- Rotation entry 1699 in the panel certificates modulo 53. -/
def e53_1699 : Entry := ⟨((324,-720,-93),(555,180,540),(468,285,-576)),0,2,46⟩
/-- Rotation entry 1700 in the panel certificates modulo 53. -/
def e53_1700 : Entry := ⟨((775,50,-170),(-50,-670,-425),(-170,425,-650)),3,0,40⟩
/-- Rotation entry 1701 in the panel certificates modulo 53. -/
def e53_1701 : Entry := ⟨((770,55,-190),(-70,790,-55),(-185,-70,-770)),3,0,52⟩
/-- Rotation entry 1702 in the panel certificates modulo 53. -/
def e53_1702 : Entry := ⟨((675,0,-420),(336,-477,540),(-252,-636,-405)),0,1,3⟩
/-- Rotation entry 1703 in the panel certificates modulo 53. -/
def e53_1703 : Entry := ⟨((336,648,-315),(720,-315,120),(-27,-336,-720)),0,1,5⟩
/-- Rotation entry 1704 in the panel certificates modulo 53. -/
def e53_1704 : Entry := ⟨((315,-336,-648),(720,27,336),(-120,-720,315)),0,5,21⟩
/-- Rotation entry 1705 in the panel certificates modulo 53. -/
def e53_1705 : Entry := ⟨((540,-189,-552),(405,-420,540),(-420,-648,-189)),0,5,37⟩
/-- Rotation entry 1706 in the panel certificates modulo 53. -/
def e53_1706 : Entry := ⟨((697,-154,-350),(350,550,455),(-154,553,-550)),3,1,28⟩
/-- Rotation entry 1707 in the panel certificates modulo 53. -/
def e53_1707 : Entry := ⟨((-775,50,-170),(50,-670,-425),(170,425,-650)),2,0,41⟩
/-- Rotation entry 1708 in the panel certificates modulo 53. -/
def e53_1708 : Entry := ⟨((-770,55,-190),(70,790,-55),(185,-70,-770)),2,0,53⟩
/-- Rotation entry 1709 in the panel certificates modulo 53. -/
def e53_1709 : Entry := ⟨((-675,0,-420),(-336,-477,540),(252,-636,-405)),0,4,2⟩
/-- Rotation entry 1710 in the panel certificates modulo 53. -/
def e53_1710 : Entry := ⟨((-336,648,-315),(-720,-315,120),(27,-336,-720)),0,4,12⟩
/-- Rotation entry 1711 in the panel certificates modulo 53. -/
def e53_1711 : Entry := ⟨((-189,-648,-420),(540,-420,405),(552,189,-540)),0,4,50⟩
/-- Rotation entry 1712 in the panel certificates modulo 53. -/
def e53_1712 : Entry := ⟨((-315,-336,-648),(-720,27,336),(120,-720,315)),0,5,28⟩
/-- Rotation entry 1713 in the panel certificates modulo 53. -/
def e53_1713 : Entry := ⟨((-540,-189,-552),(-405,-420,540),(420,-648,-189)),0,5,32⟩
/-- Rotation entry 1714 in the panel certificates modulo 53. -/
def e53_1714 : Entry := ⟨((-697,-154,-350),(-350,550,455),(154,553,-550)),2,4,21⟩
/-- Rotation entry 1715 in the panel certificates modulo 53. -/
def e53_1715 : Entry := ⟨((265,530,-530),(742,-265,106),(-106,-530,-583)),3,2,0⟩
/-- Rotation entry 1716 in the panel certificates modulo 53. -/
def e53_1716 : Entry := ⟨((-50,-425,-670),(775,-170,50),(170,650,-425)),2,0,31⟩
/-- Rotation entry 1717 in the panel certificates modulo 53. -/
def e53_1717 : Entry := ⟨((-504,-315,-528),(120,-720,315),(-603,120,504)),0,3,28⟩
/-- Rotation entry 1718 in the panel certificates modulo 53. -/
def e53_1718 : Entry := ⟨((0,-420,-675),(636,-405,252),(-477,-540,336)),0,3,30⟩
/-- Rotation entry 1719 in the panel certificates modulo 53. -/
def e53_1719 : Entry := ⟨((-324,-720,-93),(-555,180,540),(-468,285,-576)),0,3,47⟩
/-- Rotation entry 1720 in the panel certificates modulo 53. -/
def e53_1720 : Entry := ⟨((-180,-660,-405),(-768,99,180),(-99,432,-660)),0,4,49⟩
/-- Rotation entry 1721 in the panel certificates modulo 53. -/
def e53_1721 : Entry := ⟨((795,0,0),(0,0,-795),(0,-795,0)),0,0,0⟩
/-- Rotation entry 1722 in the panel certificates modulo 53. -/
def e53_1722 : Entry := ⟨((530,530,-265),(265,-530,-530),(530,-265,530)),1,0,0⟩
/-- Rotation entry 1723 in the panel certificates modulo 53. -/
def e53_1723 : Entry := ⟨((265,-530,530),(-530,265,530),(530,530,265)),2,0,0⟩
/-- Rotation entry 1724 in the panel certificates modulo 53. -/
def e53_1724 : Entry := ⟨((636,-477,0),(0,0,795),(-477,-636,0)),0,1,0⟩
/-- Rotation entry 1725 in the panel certificates modulo 53. -/
def e53_1725 : Entry := ⟨((477,0,636),(0,795,0),(636,0,-477)),0,2,0⟩
/-- Rotation entry 1726 in the panel certificates modulo 53. -/
def e53_1726 : Entry := ⟨((636,0,477),(-477,0,636),(0,-795,0)),0,3,0⟩
/-- Rotation entry 1727 in the panel certificates modulo 53. -/
def e53_1727 : Entry := ⟨((477,-636,0),(-636,-477,0),(0,0,795)),0,4,0⟩
/-- Rotation entry 1728 in the panel certificates modulo 53. -/
def e53_1728 : Entry := ⟨((0,-477,-636),(0,636,-477),(795,0,0)),0,5,0⟩
/-- Rotation entry 1729 in the panel certificates modulo 53. -/
def e53_1729 : Entry := ⟨((530,-530,265),(-265,106,742),(530,583,106)),4,6,0⟩
/-- Rotation entry 1730 in the panel certificates modulo 53. -/
def e53_1730 : Entry := ⟨((420,0,-675),(0,-795,0),(675,0,420)),0,0,2⟩
/-- Rotation entry 1731 in the panel certificates modulo 53. -/
def e53_1731 : Entry := ⟨((675,0,-420),(0,795,0),(-420,0,-675)),0,0,3⟩
/-- Rotation entry 1732 in the panel certificates modulo 53. -/
def e53_1732 : Entry := ⟨((720,-315,-120),(-285,-720,180),(-180,-120,-765)),0,0,6⟩
/-- Rotation entry 1733 in the panel certificates modulo 53. -/
def e53_1733 : Entry := ⟨((285,180,-720),(-180,765,120),(720,120,315)),0,0,8⟩
/-- Rotation entry 1734 in the panel certificates modulo 53. -/
def e53_1734 : Entry := ⟨((720,-120,-315),(180,765,120),(-285,180,-720)),0,0,9⟩
/-- Rotation entry 1735 in the panel certificates modulo 53. -/
def e53_1735 : Entry := ⟨((285,-180,-720),(180,765,-120),(720,-120,315)),0,0,10⟩
/-- Rotation entry 1736 in the panel certificates modulo 53. -/
def e53_1736 : Entry := ⟨((180,-120,765),(-285,720,180),(720,315,-120)),0,0,12⟩
/-- Rotation entry 1737 in the panel certificates modulo 53. -/
def e53_1737 : Entry := ⟨((720,285,180),(120,180,-765),(315,-720,-120)),0,0,13⟩
/-- Rotation entry 1738 in the panel certificates modulo 53. -/
def e53_1738 : Entry := ⟨((315,-120,-720),(-720,-180,-285),(120,-765,180)),0,0,15⟩
/-- Rotation entry 1739 in the panel certificates modulo 53. -/
def e53_1739 : Entry := ⟨((720,180,-285),(-120,765,180),(315,-120,720)),0,0,16⟩
/-- Rotation entry 1740 in the panel certificates modulo 53. -/
def e53_1740 : Entry := ⟨((315,120,-720),(-120,-765,-180),(720,-180,285)),0,0,17⟩
/-- Rotation entry 1741 in the panel certificates modulo 53. -/
def e53_1741 : Entry := ⟨((720,-285,180),(-315,-720,120),(-120,180,765)),0,0,19⟩
/-- Rotation entry 1742 in the panel certificates modulo 53. -/
def e53_1742 : Entry := ⟨((120,-180,765),(-315,-720,-120),(720,-285,-180)),0,0,20⟩
/-- Rotation entry 1743 in the panel certificates modulo 53. -/
def e53_1743 : Entry := ⟨((765,-180,-120),(-180,-285,-720),(-120,-720,315)),0,0,21⟩
/-- Rotation entry 1744 in the panel certificates modulo 53. -/
def e53_1744 : Entry := ⟨((180,-720,-285),(120,315,-720),(765,120,180)),0,0,26⟩
/-- Rotation entry 1745 in the panel certificates modulo 53. -/
def e53_1745 : Entry := ⟨((765,180,-120),(-120,720,315),(180,-285,720)),0,0,27⟩
/-- Rotation entry 1746 in the panel certificates modulo 53. -/
def e53_1746 : Entry := ⟨((765,180,120),(-180,285,720),(120,-720,315)),0,0,28⟩
/-- Rotation entry 1747 in the panel certificates modulo 53. -/
def e53_1747 : Entry := ⟨((795,0,0),(0,420,-675),(0,675,420)),0,0,29⟩
/-- Rotation entry 1748 in the panel certificates modulo 53. -/
def e53_1748 : Entry := ⟨((0,-675,420),(0,-420,-675),(795,0,0)),0,0,30⟩
/-- Rotation entry 1749 in the panel certificates modulo 53. -/
def e53_1749 : Entry := ⟨((420,-405,540),(405,660,180),(540,-180,-555)),0,0,31⟩
/-- Rotation entry 1750 in the panel certificates modulo 53. -/
def e53_1750 : Entry := ⟨((405,420,-540),(180,540,555),(660,-405,180)),0,0,32⟩
/-- Rotation entry 1751 in the panel certificates modulo 53. -/
def e53_1751 : Entry := ⟨((660,-180,-405),(-180,555,-540),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 1752 in the panel certificates modulo 53. -/
def e53_1752 : Entry := ⟨((405,180,-660),(420,540,405),(540,-555,180)),0,0,34⟩
/-- Rotation entry 1753 in the panel certificates modulo 53. -/
def e53_1753 : Entry := ⟨((420,-540,-405),(-540,-555,180),(405,-180,660)),0,0,35⟩
/-- Rotation entry 1754 in the panel certificates modulo 53. -/
def e53_1754 : Entry := ⟨((180,-540,-555),(405,-420,540),(660,405,-180)),0,0,37⟩
/-- Rotation entry 1755 in the panel certificates modulo 53. -/
def e53_1755 : Entry := ⟨((540,180,555),(-420,-405,540),(405,-660,-180)),0,0,38⟩
/-- Rotation entry 1756 in the panel certificates modulo 53. -/
def e53_1756 : Entry := ⟨((540,180,-555),(420,405,540),(405,-660,180)),0,0,39⟩
/-- Rotation entry 1757 in the panel certificates modulo 53. -/
def e53_1757 : Entry := ⟨((540,-555,-180),(-405,-180,-660),(420,540,-405)),0,0,40⟩
/-- Rotation entry 1758 in the panel certificates modulo 53. -/
def e53_1758 : Entry := ⟨((540,555,180),(-420,540,-405),(-405,180,660)),0,0,41⟩
/-- Rotation entry 1759 in the panel certificates modulo 53. -/
def e53_1759 : Entry := ⟨((405,660,-180),(-420,405,540),(540,-180,555)),0,0,42⟩
/-- Rotation entry 1760 in the panel certificates modulo 53. -/
def e53_1760 : Entry := ⟨((540,420,-405),(-180,-405,-660),(555,-540,180)),0,0,43⟩
/-- Rotation entry 1761 in the panel certificates modulo 53. -/
def e53_1761 : Entry := ⟨((555,-180,540),(180,-660,-405),(540,405,-420)),0,0,44⟩
/-- Rotation entry 1762 in the panel certificates modulo 53. -/
def e53_1762 : Entry := ⟨((540,-405,-420),(-555,-180,-540),(180,660,-405)),0,0,46⟩
/-- Rotation entry 1763 in the panel certificates modulo 53. -/
def e53_1763 : Entry := ⟨((180,-660,405),(-540,-405,-420),(555,-180,-540)),0,0,47⟩
/-- Rotation entry 1764 in the panel certificates modulo 53. -/
def e53_1764 : Entry := ⟨((540,-420,-405),(180,-405,660),(-555,-540,-180)),0,0,48⟩
/-- Rotation entry 1765 in the panel certificates modulo 53. -/
def e53_1765 : Entry := ⟨((555,180,-540),(-180,-660,-405),(-540,405,-420)),0,0,49⟩
/-- Rotation entry 1766 in the panel certificates modulo 53. -/
def e53_1766 : Entry := ⟨((555,540,-180),(-540,420,-405),(180,-405,-660)),0,0,50⟩
/-- Rotation entry 1767 in the panel certificates modulo 53. -/
def e53_1767 : Entry := ⟨((660,-405,-180),(-180,-540,555),(405,420,540)),0,0,51⟩
/-- Rotation entry 1768 in the panel certificates modulo 53. -/
def e53_1768 : Entry := ⟨((730,170,265),(55,590,-530),(-310,505,530)),3,0,4⟩
/-- Rotation entry 1769 in the panel certificates modulo 53. -/
def e53_1769 : Entry := ⟨((455,-50,650),(-550,-455,350),(350,-650,-295)),3,0,5⟩
/-- Rotation entry 1770 in the panel certificates modulo 53. -/
def e53_1770 : Entry := ⟨((265,530,-530),(-170,590,505),(730,-55,310)),3,0,7⟩
/-- Rotation entry 1771 in the panel certificates modulo 53. -/
def e53_1771 : Entry := ⟨((230,-455,-610),(-665,-430,70),(370,-490,505)),3,0,18⟩
/-- Rotation entry 1772 in the panel certificates modulo 53. -/
def e53_1772 : Entry := ⟨((590,505,170),(-55,310,-730),(530,-530,-265)),3,0,24⟩
/-- Rotation entry 1773 in the panel certificates modulo 53. -/
def e53_1773 : Entry := ⟨((170,-50,-775),(425,670,50),(650,-425,170)),3,0,36⟩
/-- Rotation entry 1774 in the panel certificates modulo 53. -/
def e53_1774 : Entry := ⟨((670,50,-425),(-50,-775,-170),(-425,170,-650)),3,0,45⟩
/-- Rotation entry 1775 in the panel certificates modulo 53. -/
def e53_1775 : Entry := ⟨((770,55,-190),(-70,790,-55),(185,70,770)),3,0,52⟩
/-- Rotation entry 1776 in the panel certificates modulo 53. -/
def e53_1776 : Entry := ⟨((540,336,477),(-420,675,0),(405,252,-636)),0,6,1⟩
/-- Rotation entry 1777 in the panel certificates modulo 53. -/
def e53_1777 : Entry := ⟨((180,-120,-765),(405,684,-12),(660,-387,216)),0,6,11⟩
/-- Rotation entry 1778 in the panel certificates modulo 53. -/
def e53_1778 : Entry := ⟨((180,-684,-363),(-720,-285,180),(285,-288,684)),0,6,14⟩
/-- Rotation entry 1779 in the panel certificates modulo 53. -/
def e53_1779 : Entry := ⟨((120,720,315),(-315,336,-648),(720,27,-336)),0,6,22⟩
/-- Rotation entry 1780 in the panel certificates modulo 53. -/
def e53_1780 : Entry := ⟨((315,-648,-336),(-120,315,-720),(720,336,27)),0,6,23⟩
/-- Rotation entry 1781 in the panel certificates modulo 53. -/
def e53_1781 : Entry := ⟨((540,-93,-576),(-555,-324,-468),(180,-720,285)),0,6,25⟩
/-- Rotation entry 1782 in the panel certificates modulo 53. -/
def e53_1782 : Entry := ⟨((405,-540,420),(-420,189,648),(540,552,189)),0,6,53⟩
/-- Rotation entry 1783 in the panel certificates modulo 53. -/
def e53_1783 : Entry := ⟨((0,-795,0),(-795,0,0),(0,0,-795)),0,0,0⟩
/-- Rotation entry 1784 in the panel certificates modulo 53. -/
def e53_1784 : Entry := ⟨((530,530,-265),(-265,530,530),(530,-265,530)),1,0,0⟩
/-- Rotation entry 1785 in the panel certificates modulo 53. -/
def e53_1785 : Entry := ⟨((180,120,-765),(-720,315,-120),(285,720,180)),0,0,5⟩
/-- Rotation entry 1786 in the panel certificates modulo 53. -/
def e53_1786 : Entry := ⟨((720,120,-315),(285,180,720),(-180,765,-120)),0,0,7⟩
/-- Rotation entry 1787 in the panel certificates modulo 53. -/
def e53_1787 : Entry := ⟨((720,180,-285),(315,-120,720),(-120,765,180)),0,0,16⟩
/-- Rotation entry 1788 in the panel certificates modulo 53. -/
def e53_1788 : Entry := ⟨((-315,-120,-720),(-120,-765,180),(720,-180,-285)),0,0,18⟩
/-- Rotation entry 1789 in the panel certificates modulo 53. -/
def e53_1789 : Entry := ⟨((765,-120,-180),(180,720,285),(120,-315,720)),0,0,23⟩
/-- Rotation entry 1790 in the panel certificates modulo 53. -/
def e53_1790 : Entry := ⟨((0,675,-420),(0,-420,-675),(795,0,0)),0,0,30⟩
/-- Rotation entry 1791 in the panel certificates modulo 53. -/
def e53_1791 : Entry := ⟨((420,-540,405),(-405,180,660),(540,555,180)),0,0,41⟩
/-- Rotation entry 1792 in the panel certificates modulo 53. -/
def e53_1792 : Entry := ⟨((405,540,-420),(-180,555,540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 1793 in the panel certificates modulo 53. -/
def e53_1793 : Entry := ⟨((310,505,530),(55,-590,530),(730,-170,-265)),2,0,1⟩
/-- Rotation entry 1794 in the panel certificates modulo 53. -/
def e53_1794 : Entry := ⟨((70,-665,-430),(610,-230,455),(505,370,-490)),2,0,11⟩
/-- Rotation entry 1795 in the panel certificates modulo 53. -/
def e53_1795 : Entry := ⟨((730,-230,215),(-295,-310,670),(-110,-695,-370)),2,0,14⟩
/-- Rotation entry 1796 in the panel certificates modulo 53. -/
def e53_1796 : Entry := ⟨((370,505,-490),(-665,70,-430),(-230,610,455)),2,0,20⟩
/-- Rotation entry 1797 in the panel certificates modulo 53. -/
def e53_1797 : Entry := ⟨((670,310,-295),(-215,-230,-730),(370,-695,110)),2,0,22⟩
/-- Rotation entry 1798 in the panel certificates modulo 53. -/
def e53_1798 : Entry := ⟨((670,295,-310),(370,-110,695),(-215,730,230)),2,0,24⟩
/-- Rotation entry 1799 in the panel certificates modulo 53. -/
def e53_1799 : Entry := ⟨((610,70,-505),(-455,430,-490),(-230,-665,-370)),2,0,36⟩
/-- Rotation entry 1800 in the panel certificates modulo 53. -/
def e53_1800 : Entry := ⟨((70,-770,185),(55,190,770),(790,55,-70)),2,0,45⟩
/-- Rotation entry 1801 in the panel certificates modulo 53. -/
def e53_1801 : Entry := ⟨((170,730,-265),(590,55,530),(505,-310,-530)),3,0,1⟩
/-- Rotation entry 1802 in the panel certificates modulo 53. -/
def e53_1802 : Entry := ⟨((730,-310,55),(-170,-505,-590),(-265,-530,530)),3,0,12⟩
/-- Rotation entry 1803 in the panel certificates modulo 53. -/
def e53_1803 : Entry := ⟨((505,170,-590),(-530,-265,-530),(310,-730,55)),3,0,20⟩
/-- Rotation entry 1804 in the panel certificates modulo 53. -/
def e53_1804 : Entry := ⟨((420,675,0),(405,-252,636),(540,-336,-477)),0,6,4⟩
/-- Rotation entry 1805 in the panel certificates modulo 53. -/
def e53_1805 : Entry := ⟨((720,315,-120),(-315,528,-504),(120,-504,-603)),0,6,12⟩
/-- Rotation entry 1806 in the panel certificates modulo 53. -/
def e53_1806 : Entry := ⟨((765,-204,72),(-120,-180,765),(180,747,204)),0,6,13⟩
/-- Rotation entry 1807 in the panel certificates modulo 53. -/
def e53_1807 : Entry := ⟨((420,648,-189),(-405,420,540),(540,-189,552)),0,6,54⟩
/-- Rotation entry 1808 in the panel certificates modulo 53. -/
def e53_1808 : Entry := ⟨((505,-574,-218),(-530,-265,-530),(310,482,-551)),3,6,22⟩
/-- Rotation entry 1809 in the panel certificates modulo 53. -/
def e53_1809 : Entry := ⟨((0,477,-636),(-795,0,0),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 1810 in the panel certificates modulo 53. -/
def e53_1810 : Entry := ⟨((106,-530,-583),(-742,-265,106),(265,-530,530)),2,3,0⟩
/-- Rotation entry 1811 in the panel certificates modulo 53. -/
def e53_1811 : Entry := ⟨((420,-675,0),(675,420,0),(0,0,-795)),0,0,1⟩
/-- Rotation entry 1812 in the panel certificates modulo 53. -/
def e53_1812 : Entry := ⟨((720,-120,-315),(180,765,120),(285,-180,720)),0,0,9⟩
/-- Rotation entry 1813 in the panel certificates modulo 53. -/
def e53_1813 : Entry := ⟨((-180,120,-765),(-720,-315,120),(-285,720,180)),0,0,12⟩
/-- Rotation entry 1814 in the panel certificates modulo 53. -/
def e53_1814 : Entry := ⟨((720,285,-180),(315,-720,120),(120,180,765)),0,0,14⟩
/-- Rotation entry 1815 in the panel certificates modulo 53. -/
def e53_1815 : Entry := ⟨((765,-180,-120),(180,285,720),(-120,-720,315)),0,0,21⟩
/-- Rotation entry 1816 in the panel certificates modulo 53. -/
def e53_1816 : Entry := ⟨((-120,-720,-315),(-765,180,-120),(180,285,-720)),0,0,22⟩
/-- Rotation entry 1817 in the panel certificates modulo 53. -/
def e53_1817 : Entry := ⟨((120,-315,-720),(-180,-720,285),(-765,120,-180)),0,0,24⟩
/-- Rotation entry 1818 in the panel certificates modulo 53. -/
def e53_1818 : Entry := ⟨((540,420,-405),(180,405,660),(555,-540,180)),0,0,43⟩
/-- Rotation entry 1819 in the panel certificates modulo 53. -/
def e53_1819 : Entry := ⟨((180,-660,-405),(555,-180,540),(540,405,-420)),0,0,44⟩
/-- Rotation entry 1820 in the panel certificates modulo 53. -/
def e53_1820 : Entry := ⟨((180,405,-660),(-555,540,180),(-540,-420,-405)),0,0,45⟩
/-- Rotation entry 1821 in the panel certificates modulo 53. -/
def e53_1821 : Entry := ⟨((-180,405,-660),(-555,-540,-180),(540,-420,-405)),0,0,48⟩
/-- Rotation entry 1822 in the panel certificates modulo 53. -/
def e53_1822 : Entry := ⟨((555,540,-180),(540,-420,405),(180,-405,-660)),0,0,50⟩
/-- Rotation entry 1823 in the panel certificates modulo 53. -/
def e53_1823 : Entry := ⟨((730,-265,-170),(-310,-530,-505),(-55,-530,590)),3,0,2⟩
/-- Rotation entry 1824 in the panel certificates modulo 53. -/
def e53_1824 : Entry := ⟨((55,590,-530),(730,170,265),(310,-505,-530)),3,0,4⟩
/-- Rotation entry 1825 in the panel certificates modulo 53. -/
def e53_1825 : Entry := ⟨((-170,-265,-730),(590,-530,55),(505,530,-310)),4,0,2⟩
/-- Rotation entry 1826 in the panel certificates modulo 53. -/
def e53_1826 : Entry := ⟨((730,-310,-55),(265,530,530),(-170,-505,590)),4,0,11⟩
/-- Rotation entry 1827 in the panel certificates modulo 53. -/
def e53_1827 : Entry := ⟨((650,-350,295),(50,-455,-650),(455,550,-350)),4,0,13⟩
/-- Rotation entry 1828 in the panel certificates modulo 53. -/
def e53_1828 : Entry := ⟨((430,665,-70),(-455,230,-610),(490,-370,-505)),4,0,25⟩
/-- Rotation entry 1829 in the panel certificates modulo 53. -/
def e53_1829 : Entry := ⟨((70,-790,-55),(-185,-70,770),(770,55,190)),4,0,33⟩
/-- Rotation entry 1830 in the panel certificates modulo 53. -/
def e53_1830 : Entry := ⟨((55,-70,-790),(-770,185,-70),(190,770,-55)),4,0,38⟩
/-- Rotation entry 1831 in the panel certificates modulo 53. -/
def e53_1831 : Entry := ⟨((-50,170,-775),(-670,-425,-50),(425,-650,-170)),4,0,49⟩
/-- Rotation entry 1832 in the panel certificates modulo 53. -/
def e53_1832 : Entry := ⟨((650,-425,-170),(170,-50,775),(425,670,-50)),4,0,53⟩
/-- Rotation entry 1833 in the panel certificates modulo 53. -/
def e53_1833 : Entry := ⟨((675,-420,0),(336,540,477),(252,405,-636)),0,3,4⟩
/-- Rotation entry 1834 in the panel certificates modulo 53. -/
def e53_1834 : Entry := ⟨((315,-720,-120),(-504,-120,-603),(528,315,-504)),0,3,13⟩
/-- Rotation entry 1835 in the panel certificates modulo 53. -/
def e53_1835 : Entry := ⟨((387,-660,-216),(-684,-405,12),(120,-180,765)),0,3,20⟩
/-- Rotation entry 1836 in the panel certificates modulo 53. -/
def e53_1836 : Entry := ⟨((684,285,288),(-363,180,684),(180,-720,285)),0,3,25⟩
/-- Rotation entry 1837 in the panel certificates modulo 53. -/
def e53_1837 : Entry := ⟨((636,405,252),(0,-420,675),(477,-540,-336)),0,3,29⟩
/-- Rotation entry 1838 in the panel certificates modulo 53. -/
def e53_1838 : Entry := ⟨((216,765,12),(387,-120,684),(660,-180,-405)),0,3,33⟩
/-- Rotation entry 1839 in the panel certificates modulo 53. -/
def e53_1839 : Entry := ⟨((180,555,-540),(72,540,579),(771,-180,72)),0,3,36⟩
/-- Rotation entry 1840 in the panel certificates modulo 53. -/
def e53_1840 : Entry := ⟨((540,180,555),(93,720,-324),(576,-285,-468)),0,3,38⟩
/-- Rotation entry 1841 in the panel certificates modulo 53. -/
def e53_1841 : Entry := ⟨((540,555,180),(-579,540,72),(72,180,-771)),0,3,41⟩
/-- Rotation entry 1842 in the panel certificates modulo 53. -/
def e53_1842 : Entry := ⟨((-387,-120,-684),(216,-765,12),(660,180,-405)),0,3,53⟩
/-- Rotation entry 1843 in the panel certificates modulo 53. -/
def e53_1843 : Entry := ⟨((636,0,477),(-405,420,540),(252,675,-336)),0,3,54⟩
/-- Rotation entry 1844 in the panel certificates modulo 53. -/
def e53_1844 : Entry := ⟨((694,350,-167),(310,-295,670),(-233,650,394)),3,3,11⟩
/-- Rotation entry 1845 in the panel certificates modulo 53. -/
def e53_1845 : Entry := ⟨((265,530,-530),(530,-530,-265),(530,265,530)),3,0,0⟩
/-- Rotation entry 1846 in the panel certificates modulo 53. -/
def e53_1846 : Entry := ⟨((636,-477,0),(0,0,795),(477,636,0)),0,1,0⟩
/-- Rotation entry 1847 in the panel certificates modulo 53. -/
def e53_1847 : Entry := ⟨((0,795,0),(-636,0,477),(477,0,636)),0,2,0⟩
/-- Rotation entry 1848 in the panel certificates modulo 53. -/
def e53_1848 : Entry := ⟨((0,0,-795),(-477,636,0),(636,477,0)),0,4,0⟩
/-- Rotation entry 1849 in the panel certificates modulo 53. -/
def e53_1849 : Entry := ⟨((795,0,0),(0,-636,-477),(0,477,-636)),0,6,0⟩
/-- Rotation entry 1850 in the panel certificates modulo 53. -/
def e53_1850 : Entry := ⟨((530,-106,-583),(-530,265,-530),(265,742,106)),1,5,0⟩
/-- Rotation entry 1851 in the panel certificates modulo 53. -/
def e53_1851 : Entry := ⟨((530,530,265),(-530,583,-106),(265,106,-742)),2,5,0⟩
/-- Rotation entry 1852 in the panel certificates modulo 53. -/
def e53_1852 : Entry := ⟨((530,265,-530),(-530,-106,-583),(-265,742,106)),4,5,0⟩
/-- Rotation entry 1853 in the panel certificates modulo 53. -/
def e53_1853 : Entry := ⟨((583,530,106),(106,-265,742),(-530,530,265)),3,3,0⟩
/-- Rotation entry 1854 in the panel certificates modulo 53. -/
def e53_1854 : Entry := ⟨((530,583,-106),(-530,530,265),(-265,106,-742)),3,5,0⟩
/-- Rotation entry 1855 in the panel certificates modulo 53. -/
def e53_1855 : Entry := ⟨((265,530,530),(-106,-530,583),(742,-265,-106)),4,3,0⟩
/-- Rotation entry 1856 in the panel certificates modulo 53. -/
def e53_1856 : Entry := ⟨((675,420,0),(420,-675,0),(0,0,795)),0,0,1⟩
/-- Rotation entry 1857 in the panel certificates modulo 53. -/
def e53_1857 : Entry := ⟨((0,795,0),(420,0,675),(675,0,-420)),0,0,3⟩
/-- Rotation entry 1858 in the panel certificates modulo 53. -/
def e53_1858 : Entry := ⟨((285,-180,-720),(-720,120,-315),(-180,-765,120)),0,0,10⟩
/-- Rotation entry 1859 in the panel certificates modulo 53. -/
def e53_1859 : Entry := ⟨((-180,555,-540),(-660,180,405),(405,540,420)),0,0,33⟩
/-- Rotation entry 1860 in the panel certificates modulo 53. -/
def e53_1860 : Entry := ⟨((-405,180,-660),(-420,540,405),(540,555,-180)),0,0,35⟩
/-- Rotation entry 1861 in the panel certificates modulo 53. -/
def e53_1861 : Entry := ⟨((350,650,295),(-455,-50,650),(-550,455,-350)),2,0,12⟩
/-- Rotation entry 1862 in the panel certificates modulo 53. -/
def e53_1862 : Entry := ⟨((650,50,-455),(-350,-455,-550),(-295,650,-350)),2,0,26⟩
/-- Rotation entry 1863 in the panel certificates modulo 53. -/
def e53_1863 : Entry := ⟨((775,-170,50),(50,425,670),(170,650,-425)),2,0,31⟩
/-- Rotation entry 1864 in the panel certificates modulo 53. -/
def e53_1864 : Entry := ⟨((55,790,-70),(-770,70,185),(-190,-55,-770)),2,0,34⟩
/-- Rotation entry 1865 in the panel certificates modulo 53. -/
def e53_1865 : Entry := ⟨((170,425,-650),(-775,50,-170),(50,-670,-425)),2,0,41⟩
/-- Rotation entry 1866 in the panel certificates modulo 53. -/
def e53_1866 : Entry := ⟨((425,650,-170),(-670,425,-50),(50,170,775)),2,0,47⟩
/-- Rotation entry 1867 in the panel certificates modulo 53. -/
def e53_1867 : Entry := ⟨((648,-420,-189),(-189,-540,552),(-420,-405,-540)),0,3,39⟩
/-- Rotation entry 1868 in the panel certificates modulo 53. -/
def e53_1868 : Entry := ⟨((252,675,-336),(-636,0,-477),(-405,420,540)),0,3,54⟩
/-- Rotation entry 1869 in the panel certificates modulo 53. -/
def e53_1869 : Entry := ⟨((38,665,-434),(-791,70,38),(-70,-430,-665)),2,3,9⟩
/-- Rotation entry 1870 in the panel certificates modulo 53. -/
def e53_1870 : Entry := ⟨((0,0,-795),(-675,-420,0),(-420,675,0)),0,0,1⟩
/-- Rotation entry 1871 in the panel certificates modulo 53. -/
def e53_1871 : Entry := ⟨((-110,695,-370),(730,230,215),(295,-310,-670)),4,0,20⟩
/-- Rotation entry 1872 in the panel certificates modulo 53. -/
def e53_1872 : Entry := ⟨((670,-295,-310),(-370,-110,-695),(215,730,-230)),4,0,26⟩
/-- Rotation entry 1873 in the panel certificates modulo 53. -/
def e53_1873 : Entry := ⟨((490,455,-430),(370,230,665),(505,-610,-70)),4,0,31⟩
/-- Rotation entry 1874 in the panel certificates modulo 53. -/
def e53_1874 : Entry := ⟨((50,670,-425),(775,50,170),(170,-425,-650)),4,0,34⟩
/-- Rotation entry 1875 in the panel certificates modulo 53. -/
def e53_1875 : Entry := ⟨((-120,-720,-315),(504,-315,528),(603,120,-504)),0,3,22⟩
/-- Rotation entry 1876 in the panel certificates modulo 53. -/
def e53_1876 : Entry := ⟨((555,-180,-540),(-324,-720,-93),(468,-285,576)),0,3,47⟩
/-- Rotation entry 1877 in the panel certificates modulo 53. -/
def e53_1877 : Entry := ⟨((106,530,-583),(265,530,530),(-742,265,106)),4,3,0⟩
/-- Rotation entry 1878 in the panel certificates modulo 53. -/
def e53_1878 : Entry := ⟨((120,315,-720),(180,-720,-285),(-765,-120,-180)),0,0,26⟩
/-- Rotation entry 1879 in the panel certificates modulo 53. -/
def e53_1879 : Entry := ⟨((-70,-430,-665),(-505,-490,370),(610,-455,230)),2,0,9⟩
/-- Rotation entry 1880 in the panel certificates modulo 53. -/
def e53_1880 : Entry := ⟨((93,720,-324),(-576,285,468),(540,180,555)),0,3,38⟩
/-- Rotation entry 1881 in the panel certificates modulo 53. -/
def e53_1881 : Entry := ⟨((583,-530,-106),(-530,-530,-265),(106,265,-742)),2,2,0⟩
/-- Rotation entry 1882 in the panel certificates modulo 53. -/
def e53_1882 : Entry := ⟨((583,530,-106),(-106,265,742),(-530,530,-265)),4,2,0⟩
/-- Rotation entry 1883 in the panel certificates modulo 53. -/
def e53_1883 : Entry := ⟨((-420,540,-405),(540,555,180),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 1884 in the panel certificates modulo 53. -/
def e53_1884 : Entry := ⟨((405,-420,-540),(660,405,180),(-180,540,-555)),0,0,54⟩
/-- Rotation entry 1885 in the panel certificates modulo 53. -/
def e53_1885 : Entry := ⟨((-505,170,-590),(-530,265,530),(310,730,-55)),2,0,13⟩
/-- Rotation entry 1886 in the panel certificates modulo 53. -/
def e53_1886 : Entry := ⟨((-215,-230,-730),(-670,-310,295),(-370,695,-110)),2,0,22⟩
/-- Rotation entry 1887 in the panel certificates modulo 53. -/
def e53_1887 : Entry := ⟨((55,590,-530),(310,-505,-530),(730,170,265)),3,0,4⟩
/-- Rotation entry 1888 in the panel certificates modulo 53. -/
def e53_1888 : Entry := ⟨((-310,295,-670),(-695,110,370),(230,730,215)),3,0,11⟩
/-- Rotation entry 1889 in the panel certificates modulo 53. -/
def e53_1889 : Entry := ⟨((590,-170,-505),(530,265,530),(-55,730,-310)),3,0,22⟩
/-- Rotation entry 1890 in the panel certificates modulo 53. -/
def e53_1890 : Entry := ⟨((530,505,-310),(530,-590,-55),(265,170,730)),3,0,29⟩
/-- Rotation entry 1891 in the panel certificates modulo 53. -/
def e53_1891 : Entry := ⟨((170,-50,-775),(650,-425,170),(425,670,50)),3,0,36⟩
/-- Rotation entry 1892 in the panel certificates modulo 53. -/
def e53_1892 : Entry := ⟨((790,-70,55),(55,770,190),(70,185,-770)),3,0,47⟩
/-- Rotation entry 1893 in the panel certificates modulo 53. -/
def e53_1893 : Entry := ⟨((-27,720,-336),(-720,120,315),(336,315,648)),0,2,9⟩
/-- Rotation entry 1894 in the panel certificates modulo 53. -/
def e53_1894 : Entry := ⟨((765,120,-180),(72,-765,-204),(-204,180,-747)),0,2,25⟩
/-- Rotation entry 1895 in the panel certificates modulo 53. -/
def e53_1895 : Entry := ⟨((540,-180,-555),(-576,-285,-468),(-93,720,-324)),0,2,31⟩
/-- Rotation entry 1896 in the panel certificates modulo 53. -/
def e53_1896 : Entry := ⟨((420,405,-540),(-648,420,-189),(-189,-540,-552)),0,2,38⟩
/-- Rotation entry 1897 in the panel certificates modulo 53. -/
def e53_1897 : Entry := ⟨((-180,-555,-540),(-771,180,72),(72,540,-579)),0,2,53⟩
/-- Rotation entry 1898 in the panel certificates modulo 53. -/
def e53_1898 : Entry := ⟨((599,490,182),(182,-455,626),(-490,430,455)),3,2,34⟩
/-- Rotation entry 1899 in the panel certificates modulo 53. -/
def e53_1899 : Entry := ⟨((310,-295,-670),(-695,110,-370),(-230,-730,215)),4,0,12⟩
/-- Rotation entry 1900 in the panel certificates modulo 53. -/
def e53_1900 : Entry := ⟨((170,-650,-425),(-775,-170,-50),(-50,425,-670)),4,0,39⟩
/-- Rotation entry 1901 in the panel certificates modulo 53. -/
def e53_1901 : Entry := ⟨((579,540,-72),(-72,180,771),(-540,555,-180)),0,3,34⟩
/-- Rotation entry 1902 in the panel certificates modulo 53. -/
def e53_1902 : Entry := ⟨((555,-180,-540),(-468,285,-576),(324,720,93)),0,3,47⟩
/-- Rotation entry 1903 in the panel certificates modulo 53. -/
def e53_1903 : Entry := ⟨((0,0,-795),(795,0,0),(0,795,0)),0,0,0⟩
/-- Rotation entry 1904 in the panel certificates modulo 53. -/
def e53_1904 : Entry := ⟨((0,636,-477),(0,477,636),(-795,0,0)),0,5,0⟩
/-- Rotation entry 1905 in the panel certificates modulo 53. -/
def e53_1905 : Entry := ⟨((720,-285,180),(-315,-720,120),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 1906 in the panel certificates modulo 53. -/
def e53_1906 : Entry := ⟨((660,405,180),(405,-420,-540),(-180,540,-555)),0,0,54⟩
/-- Rotation entry 1907 in the panel certificates modulo 53. -/
def e53_1907 : Entry := ⟨((490,370,-505),(-455,-230,-610),(430,-665,-70)),2,0,23⟩
/-- Rotation entry 1908 in the panel certificates modulo 53. -/
def e53_1908 : Entry := ⟨((185,-70,-770),(770,-55,190),(70,790,-55)),2,0,53⟩
/-- Rotation entry 1909 in the panel certificates modulo 53. -/
def e53_1909 : Entry := ⟨((0,675,420),(-795,0,0),(0,420,-675)),0,0,29⟩
/-- Rotation entry 1910 in the panel certificates modulo 53. -/
def e53_1910 : Entry := ⟨((405,660,180),(420,-405,540),(-540,180,555)),0,0,31⟩
/-- Rotation entry 1911 in the panel certificates modulo 53. -/
def e53_1911 : Entry := ⟨((660,-405,180),(180,540,555),(405,420,-540)),0,0,32⟩
/-- Rotation entry 1912 in the panel certificates modulo 53. -/
def e53_1912 : Entry := ⟨((405,180,-660),(540,-555,180),(420,540,405)),0,0,34⟩
/-- Rotation entry 1913 in the panel certificates modulo 53. -/
def e53_1913 : Entry := ⟨((610,-230,455),(70,-665,-430),(505,370,-490)),2,0,11⟩
/-- Rotation entry 1914 in the panel certificates modulo 53. -/
def e53_1914 : Entry := ⟨((310,55,-730),(505,-590,170),(-530,-530,-265)),2,0,18⟩
/-- Rotation entry 1915 in the panel certificates modulo 53. -/
def e53_1915 : Entry := ⟨((-215,730,230),(370,-110,695),(670,295,-310)),2,0,24⟩
/-- Rotation entry 1916 in the panel certificates modulo 53. -/
def e53_1916 : Entry := ⟨((265,742,-106),(-530,265,530),(530,-106,583)),2,6,0⟩
/-- Rotation entry 1917 in the panel certificates modulo 53. -/
def e53_1917 : Entry := ⟨((530,106,-583),(265,-742,106),(-530,-265,-530)),3,6,0⟩
/-- Rotation entry 1918 in the panel certificates modulo 53. -/
def e53_1918 : Entry := ⟨((-795,0,0),(0,-795,0),(0,0,795)),0,0,0⟩
/-- Rotation entry 1919 in the panel certificates modulo 53. -/
def e53_1919 : Entry := ⟨((265,-530,-530),(530,530,-265),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 1920 in the panel certificates modulo 53. -/
def e53_1920 : Entry := ⟨((-530,265,530),(265,-530,530),(-530,-530,-265)),2,0,0⟩
/-- Rotation entry 1921 in the panel certificates modulo 53. -/
def e53_1921 : Entry := ⟨((-530,530,-265),(-530,-265,530),(-265,-530,-530)),4,0,0⟩
/-- Rotation entry 1922 in the panel certificates modulo 53. -/
def e53_1922 : Entry := ⟨((-636,0,477),(0,795,0),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 1923 in the panel certificates modulo 53. -/
def e53_1923 : Entry := ⟨((-477,636,0),(0,0,-795),(-636,-477,0)),0,4,0⟩
/-- Rotation entry 1924 in the panel certificates modulo 53. -/
def e53_1924 : Entry := ⟨((-795,0,0),(0,477,-636),(0,636,477)),0,6,0⟩
/-- Rotation entry 1925 in the panel certificates modulo 53. -/
def e53_1925 : Entry := ⟨((-106,265,-742),(530,-530,-265),(-583,-530,-106)),3,3,0⟩
/-- Rotation entry 1926 in the panel certificates modulo 53. -/
def e53_1926 : Entry := ⟨((-675,0,-420),(-420,0,675),(0,795,0)),0,0,2⟩
/-- Rotation entry 1927 in the panel certificates modulo 53. -/
def e53_1927 : Entry := ⟨((-420,-675,0),(0,0,795),(-675,420,0)),0,0,4⟩
/-- Rotation entry 1928 in the panel certificates modulo 53. -/
def e53_1928 : Entry := ⟨((-720,315,-120),(-180,-120,765),(-285,-720,-180)),0,0,5⟩
/-- Rotation entry 1929 in the panel certificates modulo 53. -/
def e53_1929 : Entry := ⟨((-285,-720,180),(720,-315,-120),(180,120,765)),0,0,6⟩
/-- Rotation entry 1930 in the panel certificates modulo 53. -/
def e53_1930 : Entry := ⟨((-720,120,-315),(285,-180,-720),(180,765,-120)),0,0,10⟩
/-- Rotation entry 1931 in the panel certificates modulo 53. -/
def e53_1931 : Entry := ⟨((-285,720,-180),(-180,120,765),(-720,-315,-120)),0,0,11⟩
/-- Rotation entry 1932 in the panel certificates modulo 53. -/
def e53_1932 : Entry := ⟨((-720,-285,-180),(-315,720,120),(120,180,-765)),0,0,13⟩
/-- Rotation entry 1933 in the panel certificates modulo 53. -/
def e53_1933 : Entry := ⟨((-720,-180,-285),(315,-120,-720),(-120,765,-180)),0,0,15⟩
/-- Rotation entry 1934 in the panel certificates modulo 53. -/
def e53_1934 : Entry := ⟨((-120,-765,-180),(315,120,-720),(-720,180,-285)),0,0,17⟩
/-- Rotation entry 1935 in the panel certificates modulo 53. -/
def e53_1935 : Entry := ⟨((-720,180,285),(315,120,720),(120,765,-180)),0,0,18⟩
/-- Rotation entry 1936 in the panel certificates modulo 53. -/
def e53_1936 : Entry := ⟨((-315,-720,120),(720,-285,180),(-120,180,765)),0,0,19⟩
/-- Rotation entry 1937 in the panel certificates modulo 53. -/
def e53_1937 : Entry := ⟨((-315,-720,-120),(120,-180,765),(-720,285,180)),0,0,20⟩
/-- Rotation entry 1938 in the panel certificates modulo 53. -/
def e53_1938 : Entry := ⟨((-180,-285,-720),(765,-180,-120),(120,720,-315)),0,0,21⟩
/-- Rotation entry 1939 in the panel certificates modulo 53. -/
def e53_1939 : Entry := ⟨((-765,180,-120),(-180,-285,720),(-120,-720,-315)),0,0,22⟩
/-- Rotation entry 1940 in the panel certificates modulo 53. -/
def e53_1940 : Entry := ⟨((-765,120,180),(120,-315,720),(-180,-720,-285)),0,0,23⟩
/-- Rotation entry 1941 in the panel certificates modulo 53. -/
def e53_1941 : Entry := ⟨((-765,-120,180),(180,-720,285),(120,315,720)),0,0,25⟩
/-- Rotation entry 1942 in the panel certificates modulo 53. -/
def e53_1942 : Entry := ⟨((-180,285,-720),(-120,720,315),(-765,-180,120)),0,0,27⟩
/-- Rotation entry 1943 in the panel certificates modulo 53. -/
def e53_1943 : Entry := ⟨((180,-285,-720),(-120,720,-315),(-765,-180,-120)),0,0,28⟩
/-- Rotation entry 1944 in the panel certificates modulo 53. -/
def e53_1944 : Entry := ⟨((-795,0,0),(0,675,420),(0,-420,675)),0,0,29⟩
/-- Rotation entry 1945 in the panel certificates modulo 53. -/
def e53_1945 : Entry := ⟨((0,-420,-675),(0,-675,420),(-795,0,0)),0,0,30⟩
/-- Rotation entry 1946 in the panel certificates modulo 53. -/
def e53_1946 : Entry := ⟨((-405,-660,-180),(-540,180,555),(-420,405,-540)),0,0,31⟩
/-- Rotation entry 1947 in the panel certificates modulo 53. -/
def e53_1947 : Entry := ⟨((-660,180,405),(-180,555,-540),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 1948 in the panel certificates modulo 53. -/
def e53_1948 : Entry := ⟨((-540,-555,180),(420,-540,-405),(-405,180,-660)),0,0,35⟩
/-- Rotation entry 1949 in the panel certificates modulo 53. -/
def e53_1949 : Entry := ⟨((-405,540,420),(-180,-555,540),(-660,-180,-405)),0,0,36⟩
/-- Rotation entry 1950 in the panel certificates modulo 53. -/
def e53_1950 : Entry := ⟨((-660,-405,180),(180,-540,-555),(405,-420,540)),0,0,37⟩
/-- Rotation entry 1951 in the panel certificates modulo 53. -/
def e53_1951 : Entry := ⟨((-420,-405,540),(540,180,555),(-405,660,180)),0,0,38⟩
/-- Rotation entry 1952 in the panel certificates modulo 53. -/
def e53_1952 : Entry := ⟨((-540,-180,555),(420,405,540),(405,-660,180)),0,0,39⟩
/-- Rotation entry 1953 in the panel certificates modulo 53. -/
def e53_1953 : Entry := ⟨((-405,-180,-660),(540,-555,-180),(-420,-540,405)),0,0,40⟩
/-- Rotation entry 1954 in the panel certificates modulo 53. -/
def e53_1954 : Entry := ⟨((-405,180,660),(420,-540,405),(-540,-555,-180)),0,0,41⟩
/-- Rotation entry 1955 in the panel certificates modulo 53. -/
def e53_1955 : Entry := ⟨((-540,180,-555),(405,660,-180),(-420,405,540)),0,0,42⟩
/-- Rotation entry 1956 in the panel certificates modulo 53. -/
def e53_1956 : Entry := ⟨((-180,-405,-660),(540,420,-405),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 1957 in the panel certificates modulo 53. -/
def e53_1957 : Entry := ⟨((180,-660,-405),(555,-180,540),(-540,-405,420)),0,0,44⟩
/-- Rotation entry 1958 in the panel certificates modulo 53. -/
def e53_1958 : Entry := ⟨((-180,-405,660),(-555,540,180),(-540,-420,-405)),0,0,45⟩
/-- Rotation entry 1959 in the panel certificates modulo 53. -/
def e53_1959 : Entry := ⟨((-555,-180,-540),(540,-405,-420),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 1960 in the panel certificates modulo 53. -/
def e53_1960 : Entry := ⟨((-180,-660,-405),(555,180,-540),(540,-405,420)),0,0,49⟩
/-- Rotation entry 1961 in the panel certificates modulo 53. -/
def e53_1961 : Entry := ⟨((-540,420,-405),(555,540,-180),(-180,405,660)),0,0,50⟩
/-- Rotation entry 1962 in the panel certificates modulo 53. -/
def e53_1962 : Entry := ⟨((-405,-420,-540),(180,540,-555),(660,-405,-180)),0,0,51⟩
/-- Rotation entry 1963 in the panel certificates modulo 53. -/
def e53_1963 : Entry := ⟨((-405,540,-420),(-660,-180,405),(-180,-555,-540)),0,0,53⟩
/-- Rotation entry 1964 in the panel certificates modulo 53. -/
def e53_1964 : Entry := ⟨((-505,-530,-310),(170,265,-730),(590,-530,-55)),3,0,3⟩
/-- Rotation entry 1965 in the panel certificates modulo 53. -/
def e53_1965 : Entry := ⟨((-505,490,-370),(610,455,-230),(70,-430,-665)),3,0,8⟩
/-- Rotation entry 1966 in the panel certificates modulo 53. -/
def e53_1966 : Entry := ⟨((-695,-370,-110),(-230,215,730),(310,-670,295)),3,0,9⟩
/-- Rotation entry 1967 in the panel certificates modulo 53. -/
def e53_1967 : Entry := ⟨((-170,-505,-590),(730,-310,55),(265,530,-530)),3,0,12⟩
/-- Rotation entry 1968 in the panel certificates modulo 53. -/
def e53_1968 : Entry := ⟨((-455,-550,-350),(-50,455,-650),(650,-350,-295)),3,0,14⟩
/-- Rotation entry 1969 in the panel certificates modulo 53. -/
def e53_1969 : Entry := ⟨((-650,-295,-350),(-50,650,-455),(-455,350,550)),3,0,16⟩
/-- Rotation entry 1970 in the panel certificates modulo 53. -/
def e53_1970 : Entry := ⟨((-370,-665,230),(-490,430,455),(-505,70,-610)),3,0,34⟩
/-- Rotation entry 1971 in the panel certificates modulo 53. -/
def e53_1971 : Entry := ⟨((0,0,-795),(69,792,0),(-792,69,0)),0,1,1⟩
/-- Rotation entry 1972 in the panel certificates modulo 53. -/
def e53_1972 : Entry := ⟨((-684,363,180),(288,684,-285),(285,180,720)),0,1,7⟩
/-- Rotation entry 1973 in the panel certificates modulo 53. -/
def e53_1973 : Entry := ⟨((-180,-540,-555),(771,-72,-180),(-72,579,-540)),0,1,32⟩
/-- Rotation entry 1974 in the panel certificates modulo 53. -/
def e53_1974 : Entry := ⟨((-768,-99,180),(99,432,660),(-180,660,-405)),0,1,47⟩
/-- Rotation entry 1975 in the panel certificates modulo 53. -/
def e53_1975 : Entry := ⟨((-405,-540,420),(252,336,675),(636,-477,0)),0,1,52⟩
/-- Rotation entry 1976 in the panel certificates modulo 53. -/
def e53_1976 : Entry := ⟨((-540,-336,477),(405,252,636),(420,-675,0)),0,5,1⟩
/-- Rotation entry 1977 in the panel certificates modulo 53. -/
def e53_1977 : Entry := ⟨((-315,504,-528),(-120,-603,-504),(-720,-120,315)),0,5,7⟩
/-- Rotation entry 1978 in the panel certificates modulo 53. -/
def e53_1978 : Entry := ⟨((-540,-189,-552),(-420,648,189),(405,420,-540)),0,5,32⟩
/-- Rotation entry 1979 in the panel certificates modulo 53. -/
def e53_1979 : Entry := ⟨((-180,-771,72),(540,-72,579),(555,-180,-540)),0,5,47⟩
/-- Rotation entry 1980 in the panel certificates modulo 53. -/
def e53_1980 : Entry := ⟨((-765,12,216),(120,684,387),(180,-405,660)),0,5,48⟩
/-- Rotation entry 1981 in the panel certificates modulo 53. -/
def e53_1981 : Entry := ⟨((-285,-576,-468),(180,-540,555),(720,-93,-324)),0,5,54⟩
/-- Rotation entry 1982 in the panel certificates modulo 53. -/
def e53_1982 : Entry := ⟨((-790,55,-70),(-89,-502,610),(-2,614,505)),3,1,48⟩
/-- Rotation entry 1983 in the panel certificates modulo 53. -/
def e53_1983 : Entry := ⟨((-477,0,636),(636,0,477),(0,795,0)),0,3,0⟩
/-- Rotation entry 1984 in the panel certificates modulo 53. -/
def e53_1984 : Entry := ⟨((-265,-742,-106),(530,-265,530),(530,-106,-583)),1,5,0⟩
/-- Rotation entry 1985 in the panel certificates modulo 53. -/
def e53_1985 : Entry := ⟨((-675,-420,0),(0,0,-795),(420,-675,0)),0,0,1⟩
/-- Rotation entry 1986 in the panel certificates modulo 53. -/
def e53_1986 : Entry := ⟨((0,-795,0),(420,0,-675),(-675,0,-420)),0,0,2⟩
/-- Rotation entry 1987 in the panel certificates modulo 53. -/
def e53_1987 : Entry := ⟨((-720,-120,315),(180,-765,120),(285,180,720)),0,0,7⟩
/-- Rotation entry 1988 in the panel certificates modulo 53. -/
def e53_1988 : Entry := ⟨((-285,720,180),(180,-120,765),(-720,-315,120)),0,0,12⟩
/-- Rotation entry 1989 in the panel certificates modulo 53. -/
def e53_1989 : Entry := ⟨((-120,-765,180),(-315,-120,-720),(-720,180,285)),0,0,18⟩
/-- Rotation entry 1990 in the panel certificates modulo 53. -/
def e53_1990 : Entry := ⟨((-420,405,540),(405,660,-180),(-540,180,-555)),0,0,42⟩
/-- Rotation entry 1991 in the panel certificates modulo 53. -/
def e53_1991 : Entry := ⟨((-540,-405,-420),(180,-660,405),(-555,180,540)),0,0,47⟩
/-- Rotation entry 1992 in the panel certificates modulo 53. -/
def e53_1992 : Entry := ⟨((-660,-180,405),(-405,540,-420),(180,555,540)),0,0,53⟩
/-- Rotation entry 1993 in the panel certificates modulo 53. -/
def e53_1993 : Entry := ⟨((-590,-530,55),(-170,265,730),(505,-530,310)),1,0,3⟩
/-- Rotation entry 1994 in the panel certificates modulo 53. -/
def e53_1994 : Entry := ⟨((-455,-650,-50),(550,-350,-455),(-350,295,-650)),1,0,8⟩
/-- Rotation entry 1995 in the panel certificates modulo 53. -/
def e53_1995 : Entry := ⟨((-530,265,-530),(310,730,55),(505,-170,-590)),1,0,14⟩
/-- Rotation entry 1996 in the panel certificates modulo 53. -/
def e53_1996 : Entry := ⟨((-670,-310,-295),(-370,695,110),(215,230,-730)),1,0,21⟩
/-- Rotation entry 1997 in the panel certificates modulo 53. -/
def e53_1997 : Entry := ⟨((-650,-455,-50),(-295,350,650),(350,-550,455)),1,0,22⟩
/-- Rotation entry 1998 in the panel certificates modulo 53. -/
def e53_1998 : Entry := ⟨((-490,-370,-505),(430,-665,70),(-455,-230,610)),1,0,24⟩
/-- Rotation entry 1999 in the panel certificates modulo 53. -/
def e53_1999 : Entry := ⟨((-610,-505,-70),(455,-490,-430),(230,-370,665)),1,0,32⟩
/-- Rotation entry 2000 in the panel certificates modulo 53. -/
def e53_2000 : Entry := ⟨((-730,-295,110),(215,-670,-370),(230,-310,695)),1,0,34⟩
/-- Rotation entry 2001 in the panel certificates modulo 53. -/
def e53_2001 : Entry := ⟨((-665,370,-230),(70,505,610),(430,490,-455)),1,0,48⟩
/-- Rotation entry 2002 in the panel certificates modulo 53. -/
def e53_2002 : Entry := ⟨((-770,190,55),(70,55,790),(-185,-770,70)),1,0,54⟩
/-- Rotation entry 2003 in the panel certificates modulo 53. -/
def e53_2003 : Entry := ⟨((-490,505,-370),(-430,70,665),(-455,-610,-230)),3,0,21⟩
/-- Rotation entry 2004 in the panel certificates modulo 53. -/
def e53_2004 : Entry := ⟨((-590,-505,-170),(530,-530,-265),(55,-310,730)),3,0,24⟩
/-- Rotation entry 2005 in the panel certificates modulo 53. -/
def e53_2005 : Entry := ⟨((-730,-110,-295),(230,-695,-310),(215,370,-670)),3,0,31⟩
/-- Rotation entry 2006 in the panel certificates modulo 53. -/
def e53_2006 : Entry := ⟨((-790,55,-70),(55,-190,-770),(70,770,-185)),3,0,48⟩
/-- Rotation entry 2007 in the panel certificates modulo 53. -/
def e53_2007 : Entry := ⟨((70,-790,55),(-185,-70,-770),(-770,-55,190)),3,0,52⟩
/-- Rotation entry 2008 in the panel certificates modulo 53. -/
def e53_2008 : Entry := ⟨((-747,204,-180),(204,72,-765),(180,765,120)),0,1,9⟩
/-- Rotation entry 2009 in the panel certificates modulo 53. -/
def e53_2009 : Entry := ⟨((-387,-216,660),(684,12,405),(-120,765,180)),0,1,16⟩
/-- Rotation entry 2010 in the panel certificates modulo 53. -/
def e53_2010 : Entry := ⟨((-765,-120,-180),(-12,684,-405),(-216,387,660)),0,1,26⟩
/-- Rotation entry 2011 in the panel certificates modulo 53. -/
def e53_2011 : Entry := ⟨((-579,-72,-540),(72,771,-180),(540,-180,-555)),0,1,31⟩
/-- Rotation entry 2012 in the panel certificates modulo 53. -/
def e53_2012 : Entry := ⟨((-660,-405,-180),(216,-12,-765),(-387,684,-120)),0,1,54⟩
/-- Rotation entry 2013 in the panel certificates modulo 53. -/
def e53_2013 : Entry := ⟨((-555,-468,-324),(540,-576,-93),(180,285,-720)),0,5,22⟩
/-- Rotation entry 2014 in the panel certificates modulo 53. -/
def e53_2014 : Entry := ⟨((-430,-665,-70),(70,38,-791),(-665,434,-38)),3,5,26⟩
/-- Rotation entry 2015 in the panel certificates modulo 53. -/
def e53_2015 : Entry := ⟨((-106,-583,530),(742,106,265),(-265,530,530)),1,1,0⟩
/-- Rotation entry 2016 in the panel certificates modulo 53. -/
def e53_2016 : Entry := ⟨((-583,530,-106),(-106,-265,-742),(-530,-530,265)),1,3,0⟩
/-- Rotation entry 2017 in the panel certificates modulo 53. -/
def e53_2017 : Entry := ⟨((106,-742,265),(530,265,530),(-583,106,530)),3,1,0⟩
/-- Rotation entry 2018 in the panel certificates modulo 53. -/
def e53_2018 : Entry := ⟨((-583,106,-530),(530,265,-530),(-106,742,265)),4,1,0⟩
/-- Rotation entry 2019 in the panel certificates modulo 53. -/
def e53_2019 : Entry := ⟨((-106,-530,583),(265,530,530),(-742,265,106)),4,3,0⟩
/-- Rotation entry 2020 in the panel certificates modulo 53. -/
def e53_2020 : Entry := ⟨((-530,-106,-583),(530,265,-530),(265,-742,-106)),4,5,0⟩
/-- Rotation entry 2021 in the panel certificates modulo 53. -/
def e53_2021 : Entry := ⟨((-720,-315,-120),(-285,720,-180),(180,-120,-765)),0,0,11⟩
/-- Rotation entry 2022 in the panel certificates modulo 53. -/
def e53_2022 : Entry := ⟨((315,-720,120),(120,180,765),(-720,-285,180)),0,0,14⟩
/-- Rotation entry 2023 in the panel certificates modulo 53. -/
def e53_2023 : Entry := ⟨((-180,-555,540),(-405,540,420),(-660,-180,-405)),0,0,36⟩
/-- Rotation entry 2024 in the panel certificates modulo 53. -/
def e53_2024 : Entry := ⟨((-110,-730,295),(695,-230,-310),(-370,-215,-670)),3,0,37⟩
/-- Rotation entry 2025 in the panel certificates modulo 53. -/
def e53_2025 : Entry := ⟨((-405,12,-684),(660,216,-387),(-180,765,120)),0,5,8⟩
/-- Rotation entry 2026 in the panel certificates modulo 53. -/
def e53_2026 : Entry := ⟨((180,-720,-285),(-540,93,-576),(-555,-324,468)),0,5,26⟩
/-- Rotation entry 2027 in the panel certificates modulo 53. -/
def e53_2027 : Entry := ⟨((-555,-540,180),(-540,579,72),(180,72,771)),0,5,50⟩
/-- Rotation entry 2028 in the panel certificates modulo 53. -/
def e53_2028 : Entry := ⟨((530,-530,-265),(265,530,-530),(-530,-265,-530)),3,0,0⟩
/-- Rotation entry 2029 in the panel certificates modulo 53. -/
def e53_2029 : Entry := ⟨((-265,-530,-530),(106,-583,530),(742,-106,-265)),4,4,0⟩
/-- Rotation entry 2030 in the panel certificates modulo 53. -/
def e53_2030 : Entry := ⟨((-660,-180,405),(180,555,540),(-405,540,-420)),0,0,53⟩
/-- Rotation entry 2031 in the panel certificates modulo 53. -/
def e53_2031 : Entry := ⟨((-730,-110,-295),(-215,-370,670),(-230,695,310)),3,0,31⟩
/-- Rotation entry 2032 in the panel certificates modulo 53. -/
def e53_2032 : Entry := ⟨((-70,-770,185),(790,-55,70),(-55,190,770)),3,0,48⟩
/-- Rotation entry 2033 in the panel certificates modulo 53. -/
def e53_2033 : Entry := ⟨((-69,-792,0),(792,-69,0),(0,0,795)),0,1,1⟩
/-- Rotation entry 2034 in the panel certificates modulo 53. -/
def e53_2034 : Entry := ⟨((387,-684,120),(-216,12,765),(-660,-405,-180)),0,1,54⟩
/-- Rotation entry 2035 in the panel certificates modulo 53. -/
def e53_2035 : Entry := ⟨((-120,-603,-504),(315,-504,528),(720,120,-315)),0,5,7⟩
/-- Rotation entry 2036 in the panel certificates modulo 53. -/
def e53_2036 : Entry := ⟨((-285,-576,-468),(-180,540,-555),(720,-93,-324)),0,5,54⟩
/-- Rotation entry 2037 in the panel certificates modulo 53. -/
def e53_2037 : Entry := ⟨((106,-742,265),(530,265,530),(583,-106,-530)),3,1,0⟩
/-- Rotation entry 2038 in the panel certificates modulo 53. -/
def e53_2038 : Entry := ⟨((265,-742,-106),(-530,-106,-583),(-530,-265,530)),4,5,0⟩
/-- Rotation entry 2039 in the panel certificates modulo 53. -/
def e53_2039 : Entry := ⟨((315,-720,120),(720,285,-180),(-120,-180,-765)),0,0,14⟩
/-- Rotation entry 2040 in the panel certificates modulo 53. -/
def e53_2040 : Entry := ⟨((-420,-405,540),(-405,660,180),(540,180,555)),0,0,38⟩
/-- Rotation entry 2041 in the panel certificates modulo 53. -/
def e53_2041 : Entry := ⟨((-555,-540,-180),(-180,405,-660),(-540,420,405)),0,0,48⟩
/-- Rotation entry 2042 in the panel certificates modulo 53. -/
def e53_2042 : Entry := ⟨((-550,-350,455),(455,-650,50),(350,295,650)),3,0,10⟩
/-- Rotation entry 2043 in the panel certificates modulo 53. -/
def e53_2043 : Entry := ⟨((-670,310,-295),(370,695,-110),(-215,230,730)),3,0,27⟩
/-- Rotation entry 2044 in the panel certificates modulo 53. -/
def e53_2044 : Entry := ⟨((-770,-70,-185),(-55,790,-70),(190,-55,-770)),3,0,35⟩
/-- Rotation entry 2045 in the panel certificates modulo 53. -/
def e53_2045 : Entry := ⟨((-405,-660,-180),(660,-432,99),(180,99,-768)),0,5,31⟩
/-- Rotation entry 2046 in the panel certificates modulo 53. -/
def e53_2046 : Entry := ⟨((-730,55,-310),(295,-154,-722),(-110,-778,121)),3,5,7⟩
/-- Rotation entry 2047 in the panel certificates modulo 53. -/
def e53_2047 : Entry := ⟨((-530,-265,530),(-530,530,-265),(265,530,530)),4,0,0⟩
/-- Rotation entry 2048 in the panel certificates modulo 53. -/
def e53_2048 : Entry := ⟨((0,0,795),(636,-477,0),(-477,-636,0)),0,1,0⟩
/-- Rotation entry 2049 in the panel certificates modulo 53. -/
def e53_2049 : Entry := ⟨((265,-106,742),(-530,530,265),(-530,-583,106)),3,5,0⟩
/-- Rotation entry 2050 in the panel certificates modulo 53. -/
def e53_2050 : Entry := ⟨((-530,530,265),(530,583,-106),(265,-106,742)),3,5,0⟩
/-- Rotation entry 2051 in the panel certificates modulo 53. -/
def e53_2051 : Entry := ⟨((-720,-315,120),(-180,120,-765),(285,-720,-180)),0,0,12⟩
/-- Rotation entry 2052 in the panel certificates modulo 53. -/
def e53_2052 : Entry := ⟨((-180,-720,285),(120,-315,-720),(765,-120,180)),0,0,24⟩
/-- Rotation entry 2053 in the panel certificates modulo 53. -/
def e53_2053 : Entry := ⟨((405,-420,540),(180,-540,-555),(-660,-405,180)),0,0,37⟩
/-- Rotation entry 2054 in the panel certificates modulo 53. -/
def e53_2054 : Entry := ⟨((-405,-12,684),(660,-216,387),(180,765,120)),0,5,9⟩
/-- Rotation entry 2055 in the panel certificates modulo 53. -/
def e53_2055 : Entry := ⟨((70,-430,-665),(185,658,-406),(-770,119,-158)),3,5,8⟩
/-- Rotation entry 2056 in the panel certificates modulo 53. -/
def e53_2056 : Entry := ⟨((-265,530,530),(530,530,-265),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 2057 in the panel certificates modulo 53. -/
def e53_2057 : Entry := ⟨((-530,-265,-530),(-265,-530,530),(-530,530,265)),3,0,0⟩
/-- Rotation entry 2058 in the panel certificates modulo 53. -/
def e53_2058 : Entry := ⟨((-530,-265,530),(-265,-530,-530),(530,-530,265)),4,0,0⟩
/-- Rotation entry 2059 in the panel certificates modulo 53. -/
def e53_2059 : Entry := ⟨((-530,265,-530),(530,-106,-583),(-265,-742,-106)),1,5,0⟩
/-- Rotation entry 2060 in the panel certificates modulo 53. -/
def e53_2060 : Entry := ⟨((-636,-477,0),(477,-636,0),(0,0,-795)),0,4,0⟩
/-- Rotation entry 2061 in the panel certificates modulo 53. -/
def e53_2061 : Entry := ⟨((-720,315,-120),(180,120,-765),(-285,-720,-180)),0,0,5⟩
/-- Rotation entry 2062 in the panel certificates modulo 53. -/
def e53_2062 : Entry := ⟨((-765,180,-120),(-120,-720,-315),(-180,-285,720)),0,0,22⟩
/-- Rotation entry 2063 in the panel certificates modulo 53. -/
def e53_2063 : Entry := ⟨((555,-180,540),(180,-660,-405),(-540,-405,420)),0,0,44⟩
/-- Rotation entry 2064 in the panel certificates modulo 53. -/
def e53_2064 : Entry := ⟨((-180,-660,-405),(-540,405,-420),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 2065 in the panel certificates modulo 53. -/
def e53_2065 : Entry := ⟨((-180,-540,555),(660,-405,-180),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 2066 in the panel certificates modulo 53. -/
def e53_2066 : Entry := ⟨((-170,265,730),(590,530,-55),(-505,530,-310)),1,0,3⟩
/-- Rotation entry 2067 in the panel certificates modulo 53. -/
def e53_2067 : Entry := ⟨((-670,-295,-310),(215,-730,230),(-370,110,695)),1,0,23⟩
/-- Rotation entry 2068 in the panel certificates modulo 53. -/
def e53_2068 : Entry := ⟨((55,310,730),(-590,505,-170),(-530,-530,265)),1,0,26⟩
/-- Rotation entry 2069 in the panel certificates modulo 53. -/
def e53_2069 : Entry := ⟨((-490,-505,-370),(455,-610,230),(-430,-70,665)),1,0,27⟩
/-- Rotation entry 2070 in the panel certificates modulo 53. -/
def e53_2070 : Entry := ⟨((530,-265,530),(55,730,310),(-590,-170,505)),1,0,28⟩
/-- Rotation entry 2071 in the panel certificates modulo 53. -/
def e53_2071 : Entry := ⟨((-530,-590,55),(265,-170,730),(530,-505,-310)),1,0,30⟩
/-- Rotation entry 2072 in the panel certificates modulo 53. -/
def e53_2072 : Entry := ⟨((55,70,790),(770,185,-70),(190,-770,55)),1,0,31⟩
/-- Rotation entry 2073 in the panel certificates modulo 53. -/
def e53_2073 : Entry := ⟨((-405,252,636),(420,675,0),(540,-336,477)),0,5,4⟩
/-- Rotation entry 2074 in the panel certificates modulo 53. -/
def e53_2074 : Entry := ⟨((315,-504,528),(-120,-603,-504),(-720,-120,315)),0,5,7⟩
/-- Rotation entry 2075 in the panel certificates modulo 53. -/
def e53_2075 : Entry := ⟨((285,-684,288),(-180,-363,-684),(-720,-180,285)),0,5,16⟩
/-- Rotation entry 2076 in the panel certificates modulo 53. -/
def e53_2076 : Entry := ⟨((-555,540,-180),(180,-72,-771),(-540,-579,-72)),0,5,43⟩
/-- Rotation entry 2077 in the panel certificates modulo 53. -/
def e53_2077 : Entry := ⟨((180,72,771),(-540,579,72),(-555,-540,180)),0,5,50⟩
/-- Rotation entry 2078 in the panel certificates modulo 53. -/
def e53_2078 : Entry := ⟨((285,-468,576),(-180,555,540),(-720,-324,93)),0,5,52⟩
/-- Rotation entry 2079 in the panel certificates modulo 53. -/
def e53_2079 : Entry := ⟨((110,-334,713),(730,313,34),(-295,650,350)),1,5,25⟩
/-- Rotation entry 2080 in the panel certificates modulo 53. -/
def e53_2080 : Entry := ⟨((530,530,265),(530,-265,-530),(-265,530,-530)),2,0,0⟩
/-- Rotation entry 2081 in the panel certificates modulo 53. -/
def e53_2081 : Entry := ⟨((0,0,795),(636,-477,0),(477,636,0)),0,1,0⟩
/-- Rotation entry 2082 in the panel certificates modulo 53. -/
def e53_2082 : Entry := ⟨((0,477,636),(0,636,-477),(795,0,0)),0,5,0⟩
/-- Rotation entry 2083 in the panel certificates modulo 53. -/
def e53_2083 : Entry := ⟨((0,795,0),(675,0,-420),(420,0,675)),0,0,3⟩
/-- Rotation entry 2084 in the panel certificates modulo 53. -/
def e53_2084 : Entry := ⟨((0,0,795),(-420,-675,0),(-675,420,0)),0,0,4⟩
/-- Rotation entry 2085 in the panel certificates modulo 53. -/
def e53_2085 : Entry := ⟨((-180,-120,765),(-720,315,-120),(285,720,180)),0,0,5⟩
/-- Rotation entry 2086 in the panel certificates modulo 53. -/
def e53_2086 : Entry := ⟨((285,180,720),(720,120,-315),(180,-765,120)),0,0,7⟩
/-- Rotation entry 2087 in the panel certificates modulo 53. -/
def e53_2087 : Entry := ⟨((-180,765,120),(285,180,-720),(-720,-120,-315)),0,0,8⟩
/-- Rotation entry 2088 in the panel certificates modulo 53. -/
def e53_2088 : Entry := ⟨((180,765,120),(720,-120,-315),(-285,180,-720)),0,0,9⟩
/-- Rotation entry 2089 in the panel certificates modulo 53. -/
def e53_2089 : Entry := ⟨((180,765,-120),(285,-180,-720),(-720,120,-315)),0,0,10⟩
/-- Rotation entry 2090 in the panel certificates modulo 53. -/
def e53_2090 : Entry := ⟨((-285,720,-180),(-720,-315,-120),(-180,120,765)),0,0,11⟩
/-- Rotation entry 2091 in the panel certificates modulo 53. -/
def e53_2091 : Entry := ⟨((-315,720,120),(-720,-285,-180),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 2092 in the panel certificates modulo 53. -/
def e53_2092 : Entry := ⟨((315,120,720),(-720,180,285),(-120,-765,180)),0,0,18⟩
/-- Rotation entry 2093 in the panel certificates modulo 53. -/
def e53_2093 : Entry := ⟨((180,285,720),(765,-180,-120),(120,720,-315)),0,0,21⟩
/-- Rotation entry 2094 in the panel certificates modulo 53. -/
def e53_2094 : Entry := ⟨((-180,-285,720),(-765,180,-120),(120,720,315)),0,0,22⟩
/-- Rotation entry 2095 in the panel certificates modulo 53. -/
def e53_2095 : Entry := ⟨((120,-315,720),(-765,120,180),(180,720,285)),0,0,23⟩
/-- Rotation entry 2096 in the panel certificates modulo 53. -/
def e53_2096 : Entry := ⟨((-120,720,315),(-180,285,-720),(765,180,-120)),0,0,27⟩
/-- Rotation entry 2097 in the panel certificates modulo 53. -/
def e53_2097 : Entry := ⟨((-120,720,-315),(180,-285,-720),(765,180,120)),0,0,28⟩
/-- Rotation entry 2098 in the panel certificates modulo 53. -/
def e53_2098 : Entry := ⟨((180,540,555),(660,-405,180),(-405,-420,540)),0,0,32⟩
/-- Rotation entry 2099 in the panel certificates modulo 53. -/
def e53_2099 : Entry := ⟨((-420,540,405),(-405,180,-660),(-540,-555,180)),0,0,35⟩
/-- Rotation entry 2100 in the panel certificates modulo 53. -/
def e53_2100 : Entry := ⟨((-405,540,420),(-180,-555,540),(660,180,405)),0,0,36⟩
/-- Rotation entry 2101 in the panel certificates modulo 53. -/
def e53_2101 : Entry := ⟨((-405,660,180),(-420,-405,540),(-540,-180,-555)),0,0,38⟩
/-- Rotation entry 2102 in the panel certificates modulo 53. -/
def e53_2102 : Entry := ⟨((420,405,540),(-540,-180,555),(-405,660,-180)),0,0,39⟩
/-- Rotation entry 2103 in the panel certificates modulo 53. -/
def e53_2103 : Entry := ⟨((405,660,-180),(-540,180,-555),(420,-405,-540)),0,0,42⟩
/-- Rotation entry 2104 in the panel certificates modulo 53. -/
def e53_2104 : Entry := ⟨((-555,540,180),(180,405,-660),(540,420,405)),0,0,45⟩
/-- Rotation entry 2105 in the panel certificates modulo 53. -/
def e53_2105 : Entry := ⟨((180,-405,660),(540,-420,-405),(555,540,180)),0,0,48⟩
/-- Rotation entry 2106 in the panel certificates modulo 53. -/
def e53_2106 : Entry := ⟨((180,540,-555),(-405,-420,-540),(-660,405,180)),0,0,51⟩
/-- Rotation entry 2107 in the panel certificates modulo 53. -/
def e53_2107 : Entry := ⟨((180,555,540),(-660,-180,405),(405,-540,420)),0,0,53⟩
/-- Rotation entry 2108 in the panel certificates modulo 53. -/
def e53_2108 : Entry := ⟨((660,405,180),(405,-420,-540),(180,-540,555)),0,0,54⟩
/-- Rotation entry 2109 in the panel certificates modulo 53. -/
def e53_2109 : Entry := ⟨((-590,530,-55),(-505,-530,310),(170,265,730)),4,0,2⟩
/-- Rotation entry 2110 in the panel certificates modulo 53. -/
def e53_2110 : Entry := ⟨((-455,50,650),(-350,650,-295),(550,455,350)),4,0,6⟩
/-- Rotation entry 2111 in the panel certificates modulo 53. -/
def e53_2111 : Entry := ⟨((455,-350,550),(650,295,-350),(-50,650,455)),4,0,15⟩
/-- Rotation entry 2112 in the panel certificates modulo 53. -/
def e53_2112 : Entry := ⟨((295,650,350),(-350,455,-550),(-650,50,455)),4,0,24⟩
/-- Rotation entry 2113 in the panel certificates modulo 53. -/
def e53_2113 : Entry := ⟨((215,730,-230),(670,-295,-310),(370,110,695)),4,0,26⟩
/-- Rotation entry 2114 in the panel certificates modulo 53. -/
def e53_2114 : Entry := ⟨((-505,610,70),(-370,-230,-665),(490,455,-430)),4,0,31⟩
/-- Rotation entry 2115 in the panel certificates modulo 53. -/
def e53_2115 : Entry := ⟨((-610,505,70),(230,370,-665),(455,490,430)),4,0,37⟩
/-- Rotation entry 2116 in the panel certificates modulo 53. -/
def e53_2116 : Entry := ⟨((505,-70,-610),(490,-430,455),(370,665,230)),4,0,40⟩
/-- Rotation entry 2117 in the panel certificates modulo 53. -/
def e53_2117 : Entry := ⟨((190,-55,770),(55,-790,-70),(770,70,-185)),4,0,41⟩
/-- Rotation entry 2118 in the panel certificates modulo 53. -/
def e53_2118 : Entry := ⟨((295,110,-730),(670,-370,215),(310,695,230)),4,0,46⟩
/-- Rotation entry 2119 in the panel certificates modulo 53. -/
def e53_2119 : Entry := ⟨((120,765,180),(684,-12,-405),(387,-216,660)),0,4,17⟩
/-- Rotation entry 2120 in the panel certificates modulo 53. -/
def e53_2120 : Entry := ⟨((-477,636,0),(336,252,-675),(540,405,420)),0,4,47⟩
/-- Rotation entry 2121 in the panel certificates modulo 53. -/
def e53_2121 : Entry := ⟨((-99,432,-660),(-768,99,180),(180,660,405)),0,4,49⟩
/-- Rotation entry 2122 in the panel certificates modulo 53. -/
def e53_2122 : Entry := ⟨((106,742,-265),(-583,-106,-530),(-530,265,530)),2,4,0⟩
/-- Rotation entry 2123 in the panel certificates modulo 53. -/
def e53_2123 : Entry := ⟨((120,-180,765),(-720,285,180),(315,720,120)),0,0,20⟩
/-- Rotation entry 2124 in the panel certificates modulo 53. -/
def e53_2124 : Entry := ⟨((-555,540,180),(-180,-405,660),(540,420,405)),0,0,45⟩
/-- Rotation entry 2125 in the panel certificates modulo 53. -/
def e53_2125 : Entry := ⟨((-350,650,-295),(-455,50,650),(550,455,350)),4,0,6⟩
/-- Rotation entry 2126 in the panel certificates modulo 53. -/
def e53_2126 : Entry := ⟨((650,295,-350),(455,-350,550),(50,-650,-455)),4,0,15⟩
/-- Rotation entry 2127 in the panel certificates modulo 53. -/
def e53_2127 : Entry := ⟨((-295,670,310),(-110,-370,695),(730,215,230)),4,0,18⟩
/-- Rotation entry 2128 in the panel certificates modulo 53. -/
def e53_2128 : Entry := ⟨((215,670,370),(-730,295,-110),(230,310,-695)),4,0,35⟩
/-- Rotation entry 2129 in the panel certificates modulo 53. -/
def e53_2129 : Entry := ⟨((-295,730,-110),(-310,-230,-695),(-670,-215,370)),4,0,48⟩
/-- Rotation entry 2130 in the panel certificates modulo 53. -/
def e53_2130 : Entry := ⟨((336,477,540),(252,-636,405),(-675,0,420)),0,4,3⟩
/-- Rotation entry 2131 in the panel certificates modulo 53. -/
def e53_2131 : Entry := ⟨((-69,792,0),(-792,-69,0),(0,0,795)),0,4,4⟩
/-- Rotation entry 2132 in the panel certificates modulo 53. -/
def e53_2132 : Entry := ⟨((-336,648,-315),(-27,336,720),(720,315,-120)),0,4,12⟩
/-- Rotation entry 2133 in the panel certificates modulo 53. -/
def e53_2133 : Entry := ⟨((180,285,-720),(-363,684,180),(684,288,285)),0,4,22⟩
/-- Rotation entry 2134 in the panel certificates modulo 53. -/
def e53_2134 : Entry := ⟨((12,684,-405),(-216,-387,-660),(-765,120,180)),0,4,23⟩
/-- Rotation entry 2135 in the panel certificates modulo 53. -/
def e53_2135 : Entry := ⟨((771,72,180),(-72,-579,540),(180,-540,-555)),0,4,37⟩
/-- Rotation entry 2136 in the panel certificates modulo 53. -/
def e53_2136 : Entry := ⟨((553,-154,-550),(-550,-350,-455),(-154,697,-350)),4,4,9⟩
/-- Rotation entry 2137 in the panel certificates modulo 53. -/
def e53_2137 : Entry := ⟨((761,202,-110),(2,-386,-695),(230,-665,370)),4,4,52⟩
/-- Rotation entry 2138 in the panel certificates modulo 53. -/
def e53_2138 : Entry := ⟨((-55,310,730),(-590,-505,170),(-530,530,-265)),4,0,23⟩
/-- Rotation entry 2139 in the panel certificates modulo 53. -/
def e53_2139 : Entry := ⟨((747,204,-180),(180,-765,-120),(204,-72,765)),0,4,8⟩
/-- Rotation entry 2140 in the panel certificates modulo 53. -/
def e53_2140 : Entry := ⟨((-106,530,583),(265,-530,530),(742,265,-106)),2,3,0⟩
/-- Rotation entry 2141 in the panel certificates modulo 53. -/
def e53_2141 : Entry := ⟨((120,315,-720),(765,120,180),(-180,720,285)),0,0,26⟩
/-- Rotation entry 2142 in the panel certificates modulo 53. -/
def e53_2142 : Entry := ⟨((530,265,-530),(-310,730,55),(505,170,590)),4,0,19⟩
/-- Rotation entry 2143 in the panel certificates modulo 53. -/
def e53_2143 : Entry := ⟨((675,0,-420),(252,-636,405),(-336,-477,-540)),0,4,3⟩
/-- Rotation entry 2144 in the panel certificates modulo 53. -/
def e53_2144 : Entry := ⟨((432,99,-660),(-99,-768,-180),(-660,180,-405)),0,4,52⟩
/-- Rotation entry 2145 in the panel certificates modulo 53. -/
def e53_2145 : Entry := ⟨((0,636,-477),(0,-477,-636),(-795,0,0)),0,5,0⟩
/-- Rotation entry 2146 in the panel certificates modulo 53. -/
def e53_2146 : Entry := ⟨((-180,285,720),(765,180,120),(-120,720,-315)),0,0,28⟩
/-- Rotation entry 2147 in the panel certificates modulo 53. -/
def e53_2147 : Entry := ⟨((504,603,120),(-528,504,-315),(-315,120,720)),0,4,15⟩
/-- Rotation entry 2148 in the panel certificates modulo 53. -/
def e53_2148 : Entry := ⟨((-158,119,770),(-665,-430,-70),(-406,658,-185)),4,4,17⟩
/-- Rotation entry 2149 in the panel certificates modulo 53. -/
def e53_2149 : Entry := ⟨((-490,505,370),(-455,-610,230),(-430,70,-665)),4,0,22⟩
/-- Rotation entry 2150 in the panel certificates modulo 53. -/
def e53_2150 : Entry := ⟨((504,603,120),(-528,504,-315),(315,-120,-720)),0,4,15⟩
/-- Rotation entry 2151 in the panel certificates modulo 53. -/
def e53_2151 : Entry := ⟨((455,610,-230),(-638,359,-310),(-134,362,695)),4,4,22⟩
/-- Rotation entry 2152 in the panel certificates modulo 53. -/
def e53_2152 : Entry := ⟨((-540,555,180),(-420,-540,405),(-405,-180,-660)),0,0,40⟩
/-- Rotation entry 2153 in the panel certificates modulo 53. -/
def e53_2153 : Entry := ⟨((-555,180,540),(-540,-405,-420),(-180,660,-405)),0,0,47⟩
/-- Rotation entry 2154 in the panel certificates modulo 53. -/
def e53_2154 : Entry := ⟨((-432,-99,660),(-660,180,-405),(99,768,180)),0,4,52⟩
/-- Rotation entry 2155 in the panel certificates modulo 53. -/
def e53_2155 : Entry := ⟨((0,795,0),(477,0,636),(-636,0,477)),0,2,0⟩
/-- Rotation entry 2156 in the panel certificates modulo 53. -/
def e53_2156 : Entry := ⟨((550,350,455),(350,295,-650),(-455,650,50)),4,0,9⟩
/-- Rotation entry 2157 in the panel certificates modulo 53. -/
def e53_2157 : Entry := ⟨((-455,350,-550),(50,-650,-455),(650,295,-350)),4,0,15⟩
/-- Rotation entry 2158 in the panel certificates modulo 53. -/
def e53_2158 : Entry := ⟨((-310,730,55),(-505,-170,-590),(530,265,-530)),4,0,19⟩
/-- Rotation entry 2159 in the panel certificates modulo 53. -/
def e53_2159 : Entry := ⟨((765,-120,180),(-216,-387,660),(12,684,405)),0,4,24⟩
/-- Rotation entry 2160 in the panel certificates modulo 53. -/
def e53_2160 : Entry := ⟨((-93,324,-720),(-540,-555,-180),(-576,468,285)),0,4,41⟩
/-- Rotation entry 2161 in the panel certificates modulo 53. -/
def e53_2161 : Entry := ⟨((540,405,-420),(-336,-252,-675),(-477,636,0)),0,4,44⟩
/-- Rotation entry 2162 in the panel certificates modulo 53. -/
def e53_2162 : Entry := ⟨((-540,405,420),(-180,-660,405),(-555,-180,-540)),0,0,46⟩
/-- Rotation entry 2163 in the panel certificates modulo 53. -/
def e53_2163 : Entry := ⟨((-540,405,-420),(-180,-660,-405),(555,180,-540)),0,0,49⟩
/-- Rotation entry 2164 in the panel certificates modulo 53. -/
def e53_2164 : Entry := ⟨((540,477,-336),(405,-636,-252),(-420,0,-675)),0,6,3⟩
/-- Rotation entry 2165 in the panel certificates modulo 53. -/
def e53_2165 : Entry := ⟨((765,-72,-204),(180,-204,747),(120,765,180)),0,6,17⟩
/-- Rotation entry 2166 in the panel certificates modulo 53. -/
def e53_2166 : Entry := ⟨((-180,747,204),(-765,-204,72),(120,-180,765)),0,6,20⟩
/-- Rotation entry 2167 in the panel certificates modulo 53. -/
def e53_2167 : Entry := ⟨((180,720,-285),(-540,-93,-576),(555,-324,-468)),0,6,24⟩
/-- Rotation entry 2168 in the panel certificates modulo 53. -/
def e53_2168 : Entry := ⟨((0,477,-636),(420,-540,-405),(-675,-336,-252)),0,6,35⟩
/-- Rotation entry 2169 in the panel certificates modulo 53. -/
def e53_2169 : Entry := ⟨((660,-99,432),(405,-180,-660),(180,768,-99)),0,6,41⟩
/-- Rotation entry 2170 in the panel certificates modulo 53. -/
def e53_2170 : Entry := ⟨((180,771,72),(540,-72,-579),(555,-180,540)),0,6,44⟩
/-- Rotation entry 2171 in the panel certificates modulo 53. -/
def e53_2171 : Entry := ⟨((-540,552,189),(420,189,648),(405,540,-420)),0,6,52⟩
/-- Rotation entry 2172 in the panel certificates modulo 53. -/
def e53_2172 : Entry := ⟨((-530,530,-265),(-106,265,742),(583,530,-106)),4,2,0⟩
/-- Rotation entry 2173 in the panel certificates modulo 53. -/
def e53_2173 : Entry := ⟨((180,720,285),(765,-120,-180),(-120,315,-720)),0,0,23⟩
/-- Rotation entry 2174 in the panel certificates modulo 53. -/
def e53_2174 : Entry := ⟨((420,540,405),(405,180,-660),(-540,555,-180)),0,0,34⟩
/-- Rotation entry 2175 in the panel certificates modulo 53. -/
def e53_2175 : Entry := ⟨((-650,455,50),(350,550,-455),(295,350,650)),4,0,27⟩
/-- Rotation entry 2176 in the panel certificates modulo 53. -/
def e53_2176 : Entry := ⟨((455,490,430),(230,370,-665),(-610,505,70)),4,0,37⟩
/-- Rotation entry 2177 in the panel certificates modulo 53. -/
def e53_2177 : Entry := ⟨((670,50,425),(-425,170,650),(50,775,-170)),4,0,43⟩
/-- Rotation entry 2178 in the panel certificates modulo 53. -/
def e53_2178 : Entry := ⟨((-180,765,-120),(-405,12,684),(-660,-216,-387)),0,6,7⟩
/-- Rotation entry 2179 in the panel certificates modulo 53. -/
def e53_2179 : Entry := ⟨((-180,771,72),(-555,-180,540),(-540,-72,-579)),0,6,49⟩
/-- Rotation entry 2180 in the panel certificates modulo 53. -/
def e53_2180 : Entry := ⟨((420,189,648),(540,-552,-189),(-405,-540,420)),0,6,52⟩
/-- Rotation entry 2181 in the panel certificates modulo 53. -/
def e53_2181 : Entry := ⟨((670,71,422),(370,-490,-505),(215,622,-446)),4,6,17⟩
/-- Rotation entry 2182 in the panel certificates modulo 53. -/
def e53_2182 : Entry := ⟨((-120,765,180),(720,180,-285),(-315,120,-720)),0,0,16⟩
/-- Rotation entry 2183 in the panel certificates modulo 53. -/
def e53_2183 : Entry := ⟨((-315,120,720),(-720,-180,-285),(120,-765,180)),0,0,15⟩
/-- Rotation entry 2184 in the panel certificates modulo 53. -/
def e53_2184 : Entry := ⟨((70,770,185),(-55,190,-770),(790,-55,-70)),4,0,50⟩
/-- Rotation entry 2185 in the panel certificates modulo 53. -/
def e53_2185 : Entry := ⟨((-315,528,-504),(720,315,-120),(-120,504,603)),0,6,12⟩
/-- Rotation entry 2186 in the panel certificates modulo 53. -/
def e53_2186 : Entry := ⟨((-660,387,216),(-180,120,-765),(405,684,12)),0,5,12⟩
/-- Rotation entry 2187 in the panel certificates modulo 53. -/
def e53_2187 : Entry := ⟨((285,684,-288),(180,-363,-684),(-720,180,-285)),0,5,17⟩
/-- Rotation entry 2188 in the panel certificates modulo 53. -/
def e53_2188 : Entry := ⟨((-120,315,720),(315,-648,336),(720,336,-27)),0,5,24⟩
/-- Rotation entry 2189 in the panel certificates modulo 53. -/
def e53_2189 : Entry := ⟨((765,216,-12),(-120,387,-684),(-180,660,405)),0,5,44⟩
/-- Rotation entry 2190 in the panel certificates modulo 53. -/
def e53_2190 : Entry := ⟨((120,387,-684),(765,-216,12),(180,660,405)),0,5,49⟩
/-- Rotation entry 2191 in the panel certificates modulo 53. -/
def e53_2191 : Entry := ⟨((-555,324,468),(-540,-93,-576),(-180,-720,285)),0,6,24⟩
/-- Rotation entry 2192 in the panel certificates modulo 53. -/
def e53_2192 : Entry := ⟨((120,180,765),(315,-720,120),(720,285,-180)),0,0,14⟩
/-- Rotation entry 2193 in the panel certificates modulo 53. -/
def e53_2193 : Entry := ⟨((-120,720,315),(765,180,-120),(-180,285,-720)),0,0,27⟩
/-- Rotation entry 2194 in the panel certificates modulo 53. -/
def e53_2194 : Entry := ⟨((180,540,555),(405,420,-540),(-660,405,-180)),0,0,32⟩
/-- Rotation entry 2195 in the panel certificates modulo 53. -/
def e53_2195 : Entry := ⟨((180,405,660),(540,420,-405),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 2196 in the panel certificates modulo 53. -/
def e53_2196 : Entry := ⟨((-660,180,-405),(-405,-540,420),(-180,555,540)),0,0,52⟩
/-- Rotation entry 2197 in the panel certificates modulo 53. -/
def e53_2197 : Entry := ⟨((-55,530,590),(-730,-265,170),(-310,530,-505)),1,0,2⟩
/-- Rotation entry 2198 in the panel certificates modulo 53. -/
def e53_2198 : Entry := ⟨((-265,530,530),(170,-505,590),(-730,-310,-55)),1,0,6⟩
/-- Rotation entry 2199 in the panel certificates modulo 53. -/
def e53_2199 : Entry := ⟨((310,670,295),(695,-370,110),(-230,-215,730)),1,0,7⟩
/-- Rotation entry 2200 in the panel certificates modulo 53. -/
def e53_2200 : Entry := ⟨((505,370,490),(70,-665,430),(610,-230,-455)),1,0,12⟩
/-- Rotation entry 2201 in the panel certificates modulo 53. -/
def e53_2201 : Entry := ⟨((-230,610,-455),(-665,70,430),(370,505,490)),1,0,19⟩
/-- Rotation entry 2202 in the panel certificates modulo 53. -/
def e53_2202 : Entry := ⟨((-455,-230,610),(-490,-370,-505),(-430,665,-70)),1,0,24⟩
/-- Rotation entry 2203 in the panel certificates modulo 53. -/
def e53_2203 : Entry := ⟨((-295,650,350),(350,455,-550),(-650,-50,-455)),1,0,25⟩
/-- Rotation entry 2204 in the panel certificates modulo 53. -/
def e53_2204 : Entry := ⟨((265,730,-170),(530,-310,-505),(-530,55,-590)),1,0,29⟩
/-- Rotation entry 2205 in the panel certificates modulo 53. -/
def e53_2205 : Entry := ⟨((-670,425,50),(50,170,-775),(425,650,170)),1,0,44⟩
/-- Rotation entry 2206 in the panel certificates modulo 53. -/
def e53_2206 : Entry := ⟨((110,370,695),(-730,-215,230),(-295,670,-310)),3,0,17⟩
/-- Rotation entry 2207 in the panel certificates modulo 53. -/
def e53_2207 : Entry := ⟨((-370,-110,695),(-215,-730,-230),(-670,295,-310)),3,0,25⟩
/-- Rotation entry 2208 in the panel certificates modulo 53. -/
def e53_2208 : Entry := ⟨((-455,230,610),(490,-370,505),(430,665,70)),3,0,26⟩
/-- Rotation entry 2209 in the panel certificates modulo 53. -/
def e53_2209 : Entry := ⟨((-505,610,-70),(370,230,-665),(490,455,430)),3,0,42⟩
/-- Rotation entry 2210 in the panel certificates modulo 53. -/
def e53_2210 : Entry := ⟨((310,695,-230),(295,110,730),(-670,370,215)),3,0,49⟩
/-- Rotation entry 2211 in the panel certificates modulo 53. -/
def e53_2211 : Entry := ⟨((-650,50,455),(-295,-650,-350),(-350,455,-550)),4,0,24⟩
/-- Rotation entry 2212 in the panel certificates modulo 53. -/
def e53_2212 : Entry := ⟨((430,665,-70),(490,-370,-505),(-455,230,-610)),4,0,25⟩
/-- Rotation entry 2213 in the panel certificates modulo 53. -/
def e53_2213 : Entry := ⟨((336,-315,648),(-720,-120,315),(27,720,336)),0,2,7⟩
/-- Rotation entry 2214 in the panel certificates modulo 53. -/
def e53_2214 : Entry := ⟨((-747,180,204),(-204,-765,-72),(-180,120,-765)),0,2,12⟩
/-- Rotation entry 2215 in the panel certificates modulo 53. -/
def e53_2215 : Entry := ⟨((-120,180,765),(684,405,12),(-387,660,-216)),0,2,19⟩
/-- Rotation entry 2216 in the panel certificates modulo 53. -/
def e53_2216 : Entry := ⟨((180,720,-285),(-363,-180,-684),(-684,285,288)),0,2,24⟩
/-- Rotation entry 2217 in the panel certificates modulo 53. -/
def e53_2217 : Entry := ⟨((-180,720,285),(-363,180,-684),(-684,-285,288)),0,2,26⟩
/-- Rotation entry 2218 in the panel certificates modulo 53. -/
def e53_2218 : Entry := ⟨((252,675,336),(636,0,-477),(405,-420,540)),0,2,37⟩
/-- Rotation entry 2219 in the panel certificates modulo 53. -/
def e53_2219 : Entry := ⟨((648,420,189),(420,-405,-540),(-189,540,-552)),0,2,42⟩
/-- Rotation entry 2220 in the panel certificates modulo 53. -/
def e53_2220 : Entry := ⟨((-468,285,576),(-324,-720,93),(555,-180,540)),0,2,44⟩
/-- Rotation entry 2221 in the panel certificates modulo 53. -/
def e53_2221 : Entry := ⟨((-540,420,405),(477,0,636),(336,675,-252)),0,2,48⟩
/-- Rotation entry 2222 in the panel certificates modulo 53. -/
def e53_2222 : Entry := ⟨((-189,420,648),(-552,-540,189),(-540,405,-420)),0,2,49⟩
/-- Rotation entry 2223 in the panel certificates modulo 53. -/
def e53_2223 : Entry := ⟨((310,530,505),(551,-530,218),(-482,-265,574)),3,2,2⟩
/-- Rotation entry 2224 in the panel certificates modulo 53. -/
def e53_2224 : Entry := ⟨((-434,665,38),(-665,-430,-70),(-38,-70,791)),4,2,17⟩
/-- Rotation entry 2225 in the panel certificates modulo 53. -/
def e53_2225 : Entry := ⟨((650,295,-350),(394,-670,167),(233,310,694)),4,2,15⟩
/-- Rotation entry 2226 in the panel certificates modulo 53. -/
def e53_2226 : Entry := ⟨((530,-265,-530),(530,530,265),(265,-530,530)),2,0,0⟩
/-- Rotation entry 2227 in the panel certificates modulo 53. -/
def e53_2227 : Entry := ⟨((-265,-530,530),(-530,-265,-530),(530,-530,-265)),3,0,0⟩
/-- Rotation entry 2228 in the panel certificates modulo 53. -/
def e53_2228 : Entry := ⟨((-265,-530,-530),(-530,-265,530),(-530,530,-265)),4,0,0⟩
/-- Rotation entry 2229 in the panel certificates modulo 53. -/
def e53_2229 : Entry := ⟨((0,-636,-477),(795,0,0),(0,-477,636)),0,6,0⟩
/-- Rotation entry 2230 in the panel certificates modulo 53. -/
def e53_2230 : Entry := ⟨((180,-765,120),(-720,-120,315),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 2231 in the panel certificates modulo 53. -/
def e53_2231 : Entry := ⟨((-180,-720,285),(-765,120,-180),(-120,315,720)),0,0,24⟩
/-- Rotation entry 2232 in the panel certificates modulo 53. -/
def e53_2232 : Entry := ⟨((-765,-120,180),(180,-720,285),(-120,-315,-720)),0,0,25⟩
/-- Rotation entry 2233 in the panel certificates modulo 53. -/
def e53_2233 : Entry := ⟨((0,-420,-675),(0,675,-420),(-795,0,0)),0,0,30⟩
/-- Rotation entry 2234 in the panel certificates modulo 53. -/
def e53_2234 : Entry := ⟨((540,-555,180),(405,180,-660),(-420,-540,-405)),0,0,34⟩
/-- Rotation entry 2235 in the panel certificates modulo 53. -/
def e53_2235 : Entry := ⟨((-180,-555,540),(-405,540,420),(660,180,405)),0,0,36⟩
/-- Rotation entry 2236 in the panel certificates modulo 53. -/
def e53_2236 : Entry := ⟨((-540,-405,-420),(-555,180,540),(180,-660,405)),0,0,47⟩
/-- Rotation entry 2237 in the panel certificates modulo 53. -/
def e53_2237 : Entry := ⟨((-405,-540,420),(-660,180,-405),(180,-555,-540)),0,0,52⟩
/-- Rotation entry 2238 in the panel certificates modulo 53. -/
def e53_2238 : Entry := ⟨((405,-420,-540),(660,405,180),(180,-540,555)),0,0,54⟩
/-- Rotation entry 2239 in the panel certificates modulo 53. -/
def e53_2239 : Entry := ⟨((-265,-530,-530),(-730,55,310),(170,-590,505)),4,0,8⟩
/-- Rotation entry 2240 in the panel certificates modulo 53. -/
def e53_2240 : Entry := ⟨((530,-530,265),(505,590,170),(310,-55,-730)),4,0,16⟩
/-- Rotation entry 2241 in the panel certificates modulo 53. -/
def e53_2241 : Entry := ⟨((-110,-370,695),(-295,670,310),(-730,-215,-230)),4,0,18⟩
/-- Rotation entry 2242 in the panel certificates modulo 53. -/
def e53_2242 : Entry := ⟨((55,-730,-310),(530,265,-530),(-590,170,-505)),4,0,21⟩
/-- Rotation entry 2243 in the panel certificates modulo 53. -/
def e53_2243 : Entry := ⟨((-425,50,-670),(-650,170,425),(-170,-775,50)),4,0,32⟩
/-- Rotation entry 2244 in the panel certificates modulo 53. -/
def e53_2244 : Entry := ⟨((730,-295,110),(-230,-310,695),(-215,-670,-370)),4,0,35⟩
/-- Rotation entry 2245 in the panel certificates modulo 53. -/
def e53_2245 : Entry := ⟨((55,-790,-70),(190,-55,770),(-770,-70,185)),4,0,41⟩
/-- Rotation entry 2246 in the panel certificates modulo 53. -/
def e53_2246 : Entry := ⟨((-730,-110,295),(230,-695,310),(-215,-370,-670)),4,0,42⟩
/-- Rotation entry 2247 in the panel certificates modulo 53. -/
def e53_2247 : Entry := ⟨((-790,55,70),(-55,190,-770),(-70,-770,-185)),4,0,50⟩
/-- Rotation entry 2248 in the panel certificates modulo 53. -/
def e53_2248 : Entry := ⟨((27,-720,336),(336,315,648),(720,-120,-315)),0,2,9⟩
/-- Rotation entry 2249 in the panel certificates modulo 53. -/
def e53_2249 : Entry := ⟨((252,-636,405),(336,477,540),(675,0,-420)),0,4,3⟩
/-- Rotation entry 2250 in the panel certificates modulo 53. -/
def e53_2250 : Entry := ⟨((288,-684,-285),(285,-180,720),(684,363,-180)),0,4,9⟩
/-- Rotation entry 2251 in the panel certificates modulo 53. -/
def e53_2251 : Entry := ⟨((-765,-180,120),(-204,747,-180),(-72,-204,-765)),0,4,27⟩
/-- Rotation entry 2252 in the panel certificates modulo 53. -/
def e53_2252 : Entry := ⟨((-686,-265,302),(55,530,590),(398,-530,439)),4,2,3⟩
/-- Rotation entry 2253 in the panel certificates modulo 53. -/
def e53_2253 : Entry := ⟨((170,-590,505),(-730,55,310),(-265,-530,-530)),4,0,8⟩
/-- Rotation entry 2254 in the panel certificates modulo 53. -/
def e53_2254 : Entry := ⟨((-505,-590,-170),(530,-530,265),(-310,55,730)),4,0,16⟩
/-- Rotation entry 2255 in the panel certificates modulo 53. -/
def e53_2255 : Entry := ⟨((-295,-650,-350),(-650,50,455),(350,-455,550)),4,0,24⟩
/-- Rotation entry 2256 in the panel certificates modulo 53. -/
def e53_2256 : Entry := ⟨((-770,185,-70),(55,-70,-790),(-190,-770,55)),4,0,38⟩
/-- Rotation entry 2257 in the panel certificates modulo 53. -/
def e53_2257 : Entry := ⟨((0,-795,0),(288,0,-741),(-741,0,-288)),0,2,3⟩
/-- Rotation entry 2258 in the panel certificates modulo 53. -/
def e53_2258 : Entry := ⟨((93,-540,-576),(720,-180,285),(-324,-555,468)),0,2,17⟩
/-- Rotation entry 2259 in the panel certificates modulo 53. -/
def e53_2259 : Entry := ⟨((-665,-430,-70),(-158,119,770),(406,-658,185)),4,4,17⟩
/-- Rotation entry 2260 in the panel certificates modulo 53. -/
def e53_2260 : Entry := ⟨((265,-530,530),(-106,530,583),(-742,-265,106)),2,3,0⟩
/-- Rotation entry 2261 in the panel certificates modulo 53. -/
def e53_2261 : Entry := ⟨((-583,-106,-530),(106,742,-265),(530,-265,-530)),2,4,0⟩
/-- Rotation entry 2262 in the panel certificates modulo 53. -/
def e53_2262 : Entry := ⟨((-720,-180,-285),(-315,120,720),(-120,765,-180)),0,0,15⟩
/-- Rotation entry 2263 in the panel certificates modulo 53. -/
def e53_2263 : Entry := ⟨((-310,-670,295),(695,-370,-110),(230,215,730)),2,0,8⟩
/-- Rotation entry 2264 in the panel certificates modulo 53. -/
def e53_2264 : Entry := ⟨((-505,-490,370),(-610,455,-230),(-70,-430,-665)),2,0,9⟩
/-- Rotation entry 2265 in the panel certificates modulo 53. -/
def e53_2265 : Entry := ⟨((-295,-670,310),(-730,215,-230),(110,-370,-695)),2,0,16⟩
/-- Rotation entry 2266 in the panel certificates modulo 53. -/
def e53_2266 : Entry := ⟨((-55,-730,310),(590,170,505),(530,-265,-530)),2,0,27⟩
/-- Rotation entry 2267 in the panel certificates modulo 53. -/
def e53_2267 : Entry := ⟨((55,70,-790),(-190,770,55),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 2268 in the panel certificates modulo 53. -/
def e53_2268 : Entry := ⟨((-70,-505,610),(665,-370,-230),(-430,-490,-455)),2,0,50⟩
/-- Rotation entry 2269 in the panel certificates modulo 53. -/
def e53_2269 : Entry := ⟨((579,-540,72),(540,555,-180),(-72,-180,-771)),0,2,35⟩
/-- Rotation entry 2270 in the panel certificates modulo 53. -/
def e53_2270 : Entry := ⟨((-684,-120,-387),(-405,180,660),(-12,765,-216)),0,2,41⟩
/-- Rotation entry 2271 in the panel certificates modulo 53. -/
def e53_2271 : Entry := ⟨((-370,-490,505),(-665,430,-70),(-230,-455,-610)),2,0,15⟩
/-- Rotation entry 2272 in the panel certificates modulo 53. -/
def e53_2272 : Entry := ⟨((370,-215,-670),(-695,-230,-310),(110,-730,295)),2,0,32⟩
/-- Rotation entry 2273 in the panel certificates modulo 53. -/
def e53_2273 : Entry := ⟨((425,-670,-50),(650,425,-170),(170,50,775)),2,0,33⟩
/-- Rotation entry 2274 in the panel certificates modulo 53. -/
def e53_2274 : Entry := ⟨((370,-665,230),(505,70,-610),(490,430,455)),2,0,35⟩
/-- Rotation entry 2275 in the panel certificates modulo 53. -/
def e53_2275 : Entry := ⟨((665,-370,-230),(430,490,455),(-70,-505,610)),2,0,50⟩
/-- Rotation entry 2276 in the panel certificates modulo 53. -/
def e53_2276 : Entry := ⟨((-27,-720,-336),(720,120,-315),(336,-315,648)),0,2,7⟩
/-- Rotation entry 2277 in the panel certificates modulo 53. -/
def e53_2277 : Entry := ⟨((-648,-315,336),(-336,720,27),(315,120,720)),0,2,18⟩
/-- Rotation entry 2278 in the panel certificates modulo 53. -/
def e53_2278 : Entry := ⟨((-120,-720,315),(-504,315,528),(-603,-120,-504)),0,2,21⟩
/-- Rotation entry 2279 in the panel certificates modulo 53. -/
def e53_2279 : Entry := ⟨((72,-765,-204),(765,120,-180),(204,-180,747)),0,2,25⟩
/-- Rotation entry 2280 in the panel certificates modulo 53. -/
def e53_2280 : Entry := ⟨((420,-405,-540),(648,420,189),(189,-540,552)),0,2,42⟩
/-- Rotation entry 2281 in the panel certificates modulo 53. -/
def e53_2281 : Entry := ⟨((120,-720,-315),(-603,120,-504),(-504,-315,528)),0,2,27⟩
/-- Rotation entry 2282 in the panel certificates modulo 53. -/
def e53_2282 : Entry := ⟨((-72,-579,540),(771,72,180),(-180,540,555)),0,4,37⟩
/-- Rotation entry 2283 in the panel certificates modulo 53. -/
def e53_2283 : Entry := ⟨((-315,120,-720),(528,-504,-315),(-504,-603,120)),0,4,16⟩
/-- Rotation entry 2284 in the panel certificates modulo 53. -/
def e53_2284 : Entry := ⟨((-765,120,-180),(-180,-720,285),(120,-315,-720)),0,0,24⟩
/-- Rotation entry 2285 in the panel certificates modulo 53. -/
def e53_2285 : Entry := ⟨((-215,370,-670),(730,-110,-295),(-230,-695,-310)),2,0,38⟩
/-- Rotation entry 2286 in the panel certificates modulo 53. -/
def e53_2286 : Entry := ⟨((-505,-610,70),(-490,455,430),(-370,230,-665)),2,0,39⟩
/-- Rotation entry 2287 in the panel certificates modulo 53. -/
def e53_2287 : Entry := ⟨((185,-70,-770),(770,-55,190),(-70,-790,55)),2,0,53⟩
/-- Rotation entry 2288 in the panel certificates modulo 53. -/
def e53_2288 : Entry := ⟨((-55,190,-770),(70,770,185),(-790,55,70)),4,0,50⟩
/-- Rotation entry 2289 in the panel certificates modulo 53. -/
def e53_2289 : Entry := ⟨((-660,405,-180),(-99,180,768),(-432,-660,99)),0,2,32⟩
/-- Rotation entry 2290 in the panel certificates modulo 53. -/
def e53_2290 : Entry := ⟨((69,0,-792),(-792,0,-69),(0,-795,0)),0,3,3⟩
/-- Rotation entry 2291 in the panel certificates modulo 53. -/
def e53_2291 : Entry := ⟨((-27,-720,336),(-336,315,648),(720,120,315)),0,3,8⟩
/-- Rotation entry 2292 in the panel certificates modulo 53. -/
def e53_2292 : Entry := ⟨((-285,180,-720),(-468,555,324),(-576,-540,93)),0,3,9⟩
/-- Rotation entry 2293 in the panel certificates modulo 53. -/
def e53_2293 : Entry := ⟨((-405,-420,540),(-252,675,336),(-636,0,-477)),0,3,32⟩
/-- Rotation entry 2294 in the panel certificates modulo 53. -/
def e53_2294 : Entry := ⟨((295,-670,-310),(-526,-425,418),(-518,50,-601)),4,3,18⟩
/-- Rotation entry 2295 in the panel certificates modulo 53. -/
def e53_2295 : Entry := ⟨((-610,-455,-230),(-70,430,-665),(-505,490,370)),4,0,7⟩
/-- Rotation entry 2296 in the panel certificates modulo 53. -/
def e53_2296 : Entry := ⟨((-216,-387,660),(765,-120,180),(-12,-684,-405)),0,4,24⟩
/-- Rotation entry 2297 in the panel certificates modulo 53. -/
def e53_2297 : Entry := ⟨((180,-540,555),(72,579,540),(-771,-72,180)),0,4,54⟩
/-- Rotation entry 2298 in the panel certificates modulo 53. -/
def e53_2298 : Entry := ⟨((-550,-350,-455),(553,-154,-550),(154,-697,350)),4,4,9⟩
/-- Rotation entry 2299 in the panel certificates modulo 53. -/
def e53_2299 : Entry := ⟨((-617,-394,-310),(-106,583,-530),(490,-370,-505)),4,4,25⟩
/-- Rotation entry 2300 in the panel certificates modulo 53. -/
def e53_2300 : Entry := ⟨((-230,-310,695),(713,166,310),(266,-713,-230)),4,4,35⟩
/-- Rotation entry 2301 in the panel certificates modulo 53. -/
def e53_2301 : Entry := ⟨((-720,285,180),(120,-180,765),(-315,-720,-120)),0,0,20⟩
/-- Rotation entry 2302 in the panel certificates modulo 53. -/
def e53_2302 : Entry := ⟨((-170,-730,-265),(-505,310,-530),(590,55,-530)),4,0,1⟩
/-- Rotation entry 2303 in the panel certificates modulo 53. -/
def e53_2303 : Entry := ⟨((-370,-230,-665),(-505,610,70),(-490,-455,430)),4,0,31⟩
/-- Rotation entry 2304 in the panel certificates modulo 53. -/
def e53_2304 : Entry := ⟨((-730,295,-110),(215,670,370),(-230,-310,695)),4,0,35⟩
/-- Rotation entry 2305 in the panel certificates modulo 53. -/
def e53_2305 : Entry := ⟨((-285,180,-720),(288,-684,-285),(-684,-363,180)),0,4,9⟩
/-- Rotation entry 2306 in the panel certificates modulo 53. -/
def e53_2306 : Entry := ⟨((-603,504,-120),(120,315,720),(-504,-528,315)),0,4,25⟩
/-- Rotation entry 2307 in the panel certificates modulo 53. -/
def e53_2307 : Entry := ⟨((477,-636,0),(540,405,420),(-336,-252,675)),0,4,47⟩
/-- Rotation entry 2308 in the panel certificates modulo 53. -/
def e53_2308 : Entry := ⟨((-99,-768,-180),(432,99,-660),(660,-180,405)),0,4,52⟩
/-- Rotation entry 2309 in the panel certificates modulo 53. -/
def e53_2309 : Entry := ⟨((-742,106,265),(169,758,170),(-230,215,-730)),4,4,10⟩
/-- Rotation entry 2310 in the panel certificates modulo 53. -/
def e53_2310 : Entry := ⟨((0,-795,0),(-636,0,-477),(-477,0,636)),0,3,0⟩
/-- Rotation entry 2311 in the panel certificates modulo 53. -/
def e53_2311 : Entry := ⟨((420,0,675),(0,795,0),(-675,0,420)),0,0,3⟩
/-- Rotation entry 2312 in the panel certificates modulo 53. -/
def e53_2312 : Entry := ⟨((-180,120,765),(-285,720,-180),(720,315,120)),0,0,11⟩
/-- Rotation entry 2313 in the panel certificates modulo 53. -/
def e53_2313 : Entry := ⟨((315,-120,720),(720,180,-285),(120,-765,-180)),0,0,16⟩
/-- Rotation entry 2314 in the panel certificates modulo 53. -/
def e53_2314 : Entry := ⟨((-420,-540,405),(-540,555,180),(405,180,660)),0,0,40⟩
/-- Rotation entry 2315 in the panel certificates modulo 53. -/
def e53_2315 : Entry := ⟨((540,-420,405),(555,540,-180),(-180,405,660)),0,0,50⟩
/-- Rotation entry 2316 in the panel certificates modulo 53. -/
def e53_2316 : Entry := ⟨((-70,-430,665),(-610,455,230),(-505,-490,-370)),1,0,10⟩
/-- Rotation entry 2317 in the panel certificates modulo 53. -/
def e53_2317 : Entry := ⟨((-650,-350,295),(50,455,650),(455,-550,350)),1,0,20⟩
/-- Rotation entry 2318 in the panel certificates modulo 53. -/
def e53_2318 : Entry := ⟨((370,-695,-110),(215,230,-730),(-670,-310,-295)),1,0,21⟩
/-- Rotation entry 2319 in the panel certificates modulo 53. -/
def e53_2319 : Entry := ⟨((455,-610,230),(-490,-505,-370),(-430,-70,665)),1,0,27⟩
/-- Rotation entry 2320 in the panel certificates modulo 53. -/
def e53_2320 : Entry := ⟨((-50,-425,670),(775,-170,-50),(-170,-650,-425)),1,0,42⟩
/-- Rotation entry 2321 in the panel certificates modulo 53. -/
def e53_2321 : Entry := ⟨((-55,-190,770),(-790,-55,-70),(-70,770,185)),1,0,43⟩
/-- Rotation entry 2322 in the panel certificates modulo 53. -/
def e53_2322 : Entry := ⟨((-185,-770,70),(-770,190,55),(-70,-55,-790)),1,0,54⟩
/-- Rotation entry 2323 in the panel certificates modulo 53. -/
def e53_2323 : Entry := ⟨((-170,-590,-505),(-265,530,-530),(-730,-55,310)),2,0,10⟩
/-- Rotation entry 2324 in the panel certificates modulo 53. -/
def e53_2324 : Entry := ⟨((-530,265,530),(-505,170,-590),(-310,-730,55)),2,0,13⟩
/-- Rotation entry 2325 in the panel certificates modulo 53. -/
def e53_2325 : Entry := ⟨((-370,-505,490),(-230,610,455),(665,-70,430)),2,0,20⟩
/-- Rotation entry 2326 in the panel certificates modulo 53. -/
def e53_2326 : Entry := ⟨((295,-350,650),(650,455,-50),(-350,550,455)),2,0,21⟩
/-- Rotation entry 2327 in the panel certificates modulo 53. -/
def e53_2327 : Entry := ⟨((-350,-455,-550),(650,50,-455),(295,-650,350)),2,0,26⟩
/-- Rotation entry 2328 in the panel certificates modulo 53. -/
def e53_2328 : Entry := ⟨((-770,-185,-70),(190,-770,-55),(-55,-70,790)),2,0,42⟩
/-- Rotation entry 2329 in the panel certificates modulo 53. -/
def e53_2329 : Entry := ⟨((-650,-170,425),(-425,-50,-670),(-170,775,50)),2,0,54⟩
/-- Rotation entry 2330 in the panel certificates modulo 53. -/
def e53_2330 : Entry := ⟨((180,-765,-120),(660,216,-387),(405,-12,684)),0,5,8⟩
/-- Rotation entry 2331 in the panel certificates modulo 53. -/
def e53_2331 : Entry := ⟨((-180,-765,-120),(405,12,-684),(-660,216,-387)),0,5,9⟩
/-- Rotation entry 2332 in the panel certificates modulo 53. -/
def e53_2332 : Entry := ⟨((720,-336,27),(120,315,720),(-315,-648,336)),0,5,25⟩
/-- Rotation entry 2333 in the panel certificates modulo 53. -/
def e53_2333 : Entry := ⟨((120,-720,315),(-315,-336,-648),(-720,27,336)),0,5,28⟩
/-- Rotation entry 2334 in the panel certificates modulo 53. -/
def e53_2334 : Entry := ⟨((-675,-336,252),(0,477,636),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 2335 in the panel certificates modulo 53. -/
def e53_2335 : Entry := ⟨((555,-540,180),(-540,-579,-72),(-180,72,771)),0,5,43⟩
/-- Rotation entry 2336 in the panel certificates modulo 53. -/
def e53_2336 : Entry := ⟨((265,-530,530),(730,310,-55),(-170,505,590)),2,0,5⟩
/-- Rotation entry 2337 in the panel certificates modulo 53. -/
def e53_2337 : Entry := ⟨((-310,-55,730),(530,530,265),(505,-590,170)),2,0,18⟩
/-- Rotation entry 2338 in the panel certificates modulo 53. -/
def e53_2338 : Entry := ⟨((-765,-180,-120),(-216,660,387),(12,405,-684)),0,2,28⟩
/-- Rotation entry 2339 in the panel certificates modulo 53. -/
def e53_2339 : Entry := ⟨((252,-636,405),(675,0,-420),(336,477,540)),0,4,3⟩
/-- Rotation entry 2340 in the panel certificates modulo 53. -/
def e53_2340 : Entry := ⟨((180,-765,120),(204,-72,-765),(-747,-204,-180)),0,4,7⟩
/-- Rotation entry 2341 in the panel certificates modulo 53. -/
def e53_2341 : Entry := ⟨((204,-747,-180),(765,180,120),(72,204,-765)),0,4,28⟩
/-- Rotation entry 2342 in the panel certificates modulo 53. -/
def e53_2342 : Entry := ⟨((660,-405,180),(-216,-12,765),(-387,-684,-120)),0,4,32⟩
/-- Rotation entry 2343 in the panel certificates modulo 53. -/
def e53_2343 : Entry := ⟨((-540,-555,-180),(-93,324,-720),(576,-468,-285)),0,4,41⟩
/-- Rotation entry 2344 in the panel certificates modulo 53. -/
def e53_2344 : Entry := ⟨((-405,-660,180),(-684,387,-120),(-12,216,765)),0,4,42⟩
/-- Rotation entry 2345 in the panel certificates modulo 53. -/
def e53_2345 : Entry := ⟨((-650,-455,50),(26,50,793),(-457,650,-26)),2,2,21⟩
/-- Rotation entry 2346 in the panel certificates modulo 53. -/
def e53_2346 : Entry := ⟨((-695,-230,-310),(134,455,-638),(362,-610,-359)),2,2,32⟩
/-- Rotation entry 2347 in the panel certificates modulo 53. -/
def e53_2347 : Entry := ⟨((-778,-121,-110),(55,310,-730),(154,-722,-295)),2,4,25⟩
/-- Rotation entry 2348 in the panel certificates modulo 53. -/
def e53_2348 : Entry := ⟨((530,-265,530),(-583,-106,530),(-106,-742,-265)),1,4,0⟩
/-- Rotation entry 2349 in the panel certificates modulo 53. -/
def e53_2349 : Entry := ⟨((530,-583,106),(-265,-106,742),(-530,-530,-265)),2,5,0⟩
/-- Rotation entry 2350 in the panel certificates modulo 53. -/
def e53_2350 : Entry := ⟨((-430,-70,-665),(455,-610,-230),(-490,-505,370)),2,0,28⟩
/-- Rotation entry 2351 in the panel certificates modulo 53. -/
def e53_2351 : Entry := ⟨((-295,-730,-110),(-670,215,370),(-310,230,-695)),2,0,43⟩
/-- Rotation entry 2352 in the panel certificates modulo 53. -/
def e53_2352 : Entry := ⟨((69,-792,0),(0,0,-795),(-792,-69,0)),0,4,4⟩
/-- Rotation entry 2353 in the panel certificates modulo 53. -/
def e53_2353 : Entry := ⟨((-315,-720,120),(720,-285,180),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 2354 in the panel certificates modulo 53. -/
def e53_2354 : Entry := ⟨((-550,-455,350),(455,-50,650),(-350,650,295)),3,0,5⟩
/-- Rotation entry 2355 in the panel certificates modulo 53. -/
def e53_2355 : Entry := ⟨((-265,-530,530),(-730,55,-310),(-170,590,505)),3,0,7⟩
/-- Rotation entry 2356 in the panel certificates modulo 53. -/
def e53_2356 : Entry := ⟨((490,-505,370),(455,610,230),(-430,70,665)),3,0,21⟩
/-- Rotation entry 2357 in the panel certificates modulo 53. -/
def e53_2357 : Entry := ⟨((-370,-695,110),(-670,310,-295),(215,-230,-730)),3,0,27⟩
/-- Rotation entry 2358 in the panel certificates modulo 53. -/
def e53_2358 : Entry := ⟨((-295,-350,650),(350,550,455),(650,-455,50)),3,0,28⟩
/-- Rotation entry 2359 in the panel certificates modulo 53. -/
def e53_2359 : Entry := ⟨((70,-55,790),(770,190,-55),(185,-770,-70)),3,0,32⟩
/-- Rotation entry 2360 in the panel certificates modulo 53. -/
def e53_2360 : Entry := ⟨((-665,-370,-230),(430,-490,-455),(70,-505,610)),3,0,43⟩
/-- Rotation entry 2361 in the panel certificates modulo 53. -/
def e53_2361 : Entry := ⟨((610,-505,70),(455,490,-430),(-230,-370,-665)),3,0,54⟩
/-- Rotation entry 2362 in the panel certificates modulo 53. -/
def e53_2362 : Entry := ⟨((180,-765,-120),(747,204,-180),(-204,72,-765)),0,4,8⟩
/-- Rotation entry 2363 in the panel certificates modulo 53. -/
def e53_2363 : Entry := ⟨((-285,180,720),(-288,684,-285),(-684,-363,-180)),0,4,10⟩
/-- Rotation entry 2364 in the panel certificates modulo 53. -/
def e53_2364 : Entry := ⟨((-505,-490,-370),(70,430,-665),(-610,455,230)),1,0,10⟩
/-- Rotation entry 2365 in the panel certificates modulo 53. -/
def e53_2365 : Entry := ⟨((-455,-350,550),(50,650,455),(-650,295,-350)),1,0,18⟩
/-- Rotation entry 2366 in the panel certificates modulo 53. -/
def e53_2366 : Entry := ⟨((-790,-55,-70),(-55,-190,770),(70,-770,-185)),1,0,43⟩
/-- Rotation entry 2367 in the panel certificates modulo 53. -/
def e53_2367 : Entry := ⟨((425,-670,50),(650,425,170),(-170,-50,775)),1,0,52⟩
/-- Rotation entry 2368 in the panel certificates modulo 53. -/
def e53_2368 : Entry := ⟨((-665,-430,70),(230,-455,-610),(-370,490,-505)),3,0,18⟩
/-- Rotation entry 2369 in the panel certificates modulo 53. -/
def e53_2369 : Entry := ⟨((230,-695,-310),(-730,-110,-295),(-215,-370,670)),3,0,31⟩
/-- Rotation entry 2370 in the panel certificates modulo 53. -/
def e53_2370 : Entry := ⟨((285,-180,720),(288,-684,-285),(-684,-363,180)),0,4,9⟩
/-- Rotation entry 2371 in the panel certificates modulo 53. -/
def e53_2371 : Entry := ⟨((-684,-288,-285),(180,285,-720),(-363,684,180)),0,4,22⟩
/-- Rotation entry 2372 in the panel certificates modulo 53. -/
def e53_2372 : Entry := ⟨((540,-420,405),(552,189,-540),(-189,-648,-420)),0,4,50⟩
/-- Rotation entry 2373 in the panel certificates modulo 53. -/
def e53_2373 : Entry := ⟨((-742,106,-265),(265,530,-530),(106,-583,-530)),3,4,0⟩
/-- Rotation entry 2374 in the panel certificates modulo 53. -/
def e53_2374 : Entry := ⟨((-295,-670,-310),(-110,370,-695),(-730,215,230)),1,0,15⟩
/-- Rotation entry 2375 in the panel certificates modulo 53. -/
def e53_2375 : Entry := ⟨((-775,50,170),(-50,670,-425),(-170,-425,-650)),1,0,35⟩
/-- Rotation entry 2376 in the panel certificates modulo 53. -/
def e53_2376 : Entry := ⟨((-505,-590,170),(-530,530,265),(-310,55,-730)),3,0,15⟩
/-- Rotation entry 2377 in the panel certificates modulo 53. -/
def e53_2377 : Entry := ⟨((-310,-230,695),(-670,-215,-370),(295,-730,-110)),3,0,50⟩
/-- Rotation entry 2378 in the panel certificates modulo 53. -/
def e53_2378 : Entry := ⟨((285,-180,720),(-468,555,324),(-576,-540,93)),0,3,9⟩
/-- Rotation entry 2379 in the panel certificates modulo 53. -/
def e53_2379 : Entry := ⟨((-93,-540,-576),(-324,555,-468),(720,180,-285)),0,3,16⟩
/-- Rotation entry 2380 in the panel certificates modulo 53. -/
def e53_2380 : Entry := ⟨((-684,-285,-288),(-180,720,-285),(-363,180,684)),0,3,25⟩
/-- Rotation entry 2381 in the panel certificates modulo 53. -/
def e53_2381 : Entry := ⟨((-504,-315,-528),(-603,120,504),(120,-720,315)),0,3,28⟩
/-- Rotation entry 2382 in the panel certificates modulo 53. -/
def e53_2382 : Entry := ⟨((189,-540,-552),(420,-405,540),(-648,-420,189)),0,3,31⟩
/-- Rotation entry 2383 in the panel certificates modulo 53. -/
def e53_2383 : Entry := ⟨((-576,-285,468),(540,-180,555),(-93,720,324)),0,3,42⟩
/-- Rotation entry 2384 in the panel certificates modulo 53. -/
def e53_2384 : Entry := ⟨((-336,-675,-252),(477,0,-636),(-540,420,-405)),0,3,50⟩
/-- Rotation entry 2385 in the panel certificates modulo 53. -/
def e53_2385 : Entry := ⟨((-658,185,-406),(-430,-70,665),(-119,-770,-158)),1,3,27⟩
/-- Rotation entry 2386 in the panel certificates modulo 53. -/
def e53_2386 : Entry := ⟨((-170,-590,505),(743,-274,-70),(-226,-457,-610)),1,4,9⟩
/-- Rotation entry 2387 in the panel certificates modulo 53. -/
def e53_2387 : Entry := ⟨((-583,-106,530),(-190,770,-55),(506,167,590)),1,4,31⟩
/-- Rotation entry 2388 in the panel certificates modulo 53. -/
def e53_2388 : Entry := ⟨((-314,-70,727),(730,-55,310),(-23,-790,-86)),3,3,7⟩
/-- Rotation entry 2389 in the panel certificates modulo 53. -/
def e53_2389 : Entry := ⟨((-430,70,665),(-119,770,-158),(-658,-185,-406)),3,3,21⟩
/-- Rotation entry 2390 in the panel certificates modulo 53. -/
def e53_2390 : Entry := ⟨((-226,-170,743),(457,590,274),(610,-505,70)),3,3,54⟩
/-- Rotation entry 2391 in the panel certificates modulo 53. -/
def e53_2391 : Entry := ⟨((-420,-675,0),(0,0,795),(675,-420,0)),0,0,4⟩
/-- Rotation entry 2392 in the panel certificates modulo 53. -/
def e53_2392 : Entry := ⟨((-490,-505,-370),(455,-610,230),(430,70,-665)),1,0,27⟩
/-- Rotation entry 2393 in the panel certificates modulo 53. -/
def e53_2393 : Entry := ⟨((-720,-180,285),(324,-555,468),(-93,-540,-576)),0,3,16⟩
/-- Rotation entry 2394 in the panel certificates modulo 53. -/
def e53_2394 : Entry := ⟨((-765,180,120),(216,660,387),(-12,405,-684)),0,3,21⟩
/-- Rotation entry 2395 in the panel certificates modulo 53. -/
def e53_2395 : Entry := ⟨((-636,0,-477),(252,675,-336),(405,-420,-540)),0,3,54⟩
/-- Rotation entry 2396 in the panel certificates modulo 53. -/
def e53_2396 : Entry := ⟨((-182,-599,490),(626,182,455),(-455,490,430)),1,4,32⟩
/-- Rotation entry 2397 in the panel certificates modulo 53. -/
def e53_2397 : Entry := ⟨((-420,0,675),(-675,0,-420),(0,-795,0)),0,0,2⟩
/-- Rotation entry 2398 in the panel certificates modulo 53. -/
def e53_2398 : Entry := ⟨((180,765,120),(720,-120,-315),(285,-180,720)),0,0,9⟩
/-- Rotation entry 2399 in the panel certificates modulo 53. -/
def e53_2399 : Entry := ⟨((180,-720,285),(-765,-120,180),(120,315,720)),0,0,25⟩
/-- Rotation entry 2400 in the panel certificates modulo 53. -/
def e53_2400 : Entry := ⟨((765,120,180),(120,315,-720),(180,-720,-285)),0,0,26⟩
/-- Rotation entry 2401 in the panel certificates modulo 53. -/
def e53_2401 : Entry := ⟨((-540,180,555),(-405,-660,-180),(420,-405,540)),0,0,31⟩
/-- Rotation entry 2402 in the panel certificates modulo 53. -/
def e53_2402 : Entry := ⟨((420,405,540),(540,180,-555),(-405,660,-180)),0,0,39⟩
/-- Rotation entry 2403 in the panel certificates modulo 53. -/
def e53_2403 : Entry := ⟨((-180,555,540),(405,540,-420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 2404 in the panel certificates modulo 53. -/
def e53_2404 : Entry := ⟨((505,-370,490),(-70,-665,-430),(610,230,-455)),3,0,6⟩
/-- Rotation entry 2405 in the panel certificates modulo 53. -/
def e53_2405 : Entry := ⟨((455,610,230),(490,-505,370),(430,-70,-665)),3,0,21⟩
/-- Rotation entry 2406 in the panel certificates modulo 53. -/
def e53_2406 : Entry := ⟨((-230,665,370),(-610,70,-505),(-455,-430,490)),3,0,33⟩
/-- Rotation entry 2407 in the panel certificates modulo 53. -/
def e53_2407 : Entry := ⟨((50,670,425),(-775,-50,170),(170,-425,650)),3,0,40⟩
/-- Rotation entry 2408 in the panel certificates modulo 53. -/
def e53_2408 : Entry := ⟨((-50,170,775),(-670,-425,50),(-425,650,-170)),3,0,46⟩
/-- Rotation entry 2409 in the panel certificates modulo 53. -/
def e53_2409 : Entry := ⟨((650,-170,425),(-170,-775,-50),(-425,50,670)),3,0,51⟩
/-- Rotation entry 2410 in the panel certificates modulo 53. -/
def e53_2410 : Entry := ⟨((-285,720,180),(-288,-285,684),(684,180,363)),0,3,12⟩
/-- Rotation entry 2411 in the panel certificates modulo 53. -/
def e53_2411 : Entry := ⟨((-603,120,504),(-504,-315,-528),(-120,720,-315)),0,3,28⟩
/-- Rotation entry 2412 in the panel certificates modulo 53. -/
def e53_2412 : Entry := ⟨((636,-405,252),(477,540,-336),(0,420,675)),0,3,30⟩
/-- Rotation entry 2413 in the panel certificates modulo 53. -/
def e53_2413 : Entry := ⟨((-27,336,720),(-336,648,-315),(-720,-315,120)),0,4,12⟩
/-- Rotation entry 2414 in the panel certificates modulo 53. -/
def e53_2414 : Entry := ⟨((765,180,120),(204,-747,-180),(-72,-204,765)),0,4,28⟩
/-- Rotation entry 2415 in the panel certificates modulo 53. -/
def e53_2415 : Entry := ⟨((-477,336,540),(-636,-252,-405),(0,675,-420)),0,4,30⟩
/-- Rotation entry 2416 in the panel certificates modulo 53. -/
def e53_2416 : Entry := ⟨((720,315,-120),(-315,528,-504),(-120,504,603)),0,6,12⟩
/-- Rotation entry 2417 in the panel certificates modulo 53. -/
def e53_2417 : Entry := ⟨((540,576,-93),(555,-468,324),(-180,285,720)),0,6,28⟩
/-- Rotation entry 2418 in the panel certificates modulo 53. -/
def e53_2418 : Entry := ⟨((795,0,0),(0,-792,-69),(0,-69,792)),0,6,30⟩
/-- Rotation entry 2419 in the panel certificates modulo 53. -/
def e53_2419 : Entry := ⟨((-265,742,-106),(-530,-265,-530),(530,106,-583)),3,6,0⟩
/-- Rotation entry 2420 in the panel certificates modulo 53. -/
def e53_2420 : Entry := ⟨((350,295,650),(455,-650,50),(-550,-350,455)),3,0,10⟩
/-- Rotation entry 2421 in the panel certificates modulo 53. -/
def e53_2421 : Entry := ⟨((-230,665,370),(-455,-430,490),(-610,70,-505)),3,0,33⟩
/-- Rotation entry 2422 in the panel certificates modulo 53. -/
def e53_2422 : Entry := ⟨((295,110,730),(310,695,-230),(670,-370,-215)),3,0,49⟩
/-- Rotation entry 2423 in the panel certificates modulo 53. -/
def e53_2423 : Entry := ⟨((-720,180,285),(-93,540,-576),(324,555,468)),0,3,18⟩
/-- Rotation entry 2424 in the panel certificates modulo 53. -/
def e53_2424 : Entry := ⟨((99,180,768),(660,405,-180),(432,-660,99)),0,3,37⟩
/-- Rotation entry 2425 in the panel certificates modulo 53. -/
def e53_2425 : Entry := ⟨((285,720,-180),(576,-93,540),(-468,324,555)),0,4,6⟩
/-- Rotation entry 2426 in the panel certificates modulo 53. -/
def e53_2426 : Entry := ⟨((684,-12,405),(387,-216,-660),(-120,-765,180)),0,4,18⟩
/-- Rotation entry 2427 in the panel certificates modulo 53. -/
def e53_2427 : Entry := ⟨((180,120,765),(405,-684,12),(-660,-387,216)),0,6,6⟩
/-- Rotation entry 2428 in the panel certificates modulo 53. -/
def e53_2428 : Entry := ⟨((180,-363,684),(720,-180,-285),(285,684,288)),0,6,18⟩
/-- Rotation entry 2429 in the panel certificates modulo 53. -/
def e53_2429 : Entry := ⟨((610,455,-230),(-505,490,-370),(-70,430,665)),3,0,8⟩
/-- Rotation entry 2430 in the panel certificates modulo 53. -/
def e53_2430 : Entry := ⟨((490,455,430),(-505,610,-70),(-370,-230,665)),3,0,42⟩
/-- Rotation entry 2431 in the panel certificates modulo 53. -/
def e53_2431 : Entry := ⟨((468,285,576),(324,-720,93),(555,180,-540)),0,3,49⟩
/-- Rotation entry 2432 in the panel certificates modulo 53. -/
def e53_2432 : Entry := ⟨((-530,583,106),(-530,-530,265),(265,106,742)),1,6,0⟩
/-- Rotation entry 2433 in the panel certificates modulo 53. -/
def e53_2433 : Entry := ⟨((-180,-660,405),(-540,405,420),(555,180,540)),0,0,46⟩
/-- Rotation entry 2434 in the panel certificates modulo 53. -/
def e53_2434 : Entry := ⟨((455,650,50),(-350,295,-650),(-550,350,455)),1,0,8⟩
/-- Rotation entry 2435 in the panel certificates modulo 53. -/
def e53_2435 : Entry := ⟨((50,-670,425),(-170,-425,-650),(-775,50,170)),1,0,35⟩
/-- Rotation entry 2436 in the panel certificates modulo 53. -/
def e53_2436 : Entry := ⟨((-70,185,770),(-55,770,-190),(-790,-70,-55)),1,0,49⟩
/-- Rotation entry 2437 in the panel certificates modulo 53. -/
def e53_2437 : Entry := ⟨((370,-215,670),(110,-730,-295),(-695,-230,310)),1,0,51⟩
/-- Rotation entry 2438 in the panel certificates modulo 53. -/
def e53_2438 : Entry := ⟨((-336,-315,648),(27,-720,-336),(-720,120,-315)),0,3,10⟩
/-- Rotation entry 2439 in the panel certificates modulo 53. -/
def e53_2439 : Entry := ⟨((684,180,363),(288,285,-684),(285,-720,-180)),0,3,12⟩
/-- Rotation entry 2440 in the panel certificates modulo 53. -/
def e53_2440 : Entry := ⟨((540,-180,555),(576,285,-468),(93,-720,-324)),0,3,42⟩
/-- Rotation entry 2441 in the panel certificates modulo 53. -/
def e53_2441 : Entry := ⟨((-477,0,636),(-540,-420,-405),(-336,675,-252)),0,3,45⟩
/-- Rotation entry 2442 in the panel certificates modulo 53. -/
def e53_2442 : Entry := ⟨((551,-310,482),(530,530,-265),(218,-505,-574)),1,3,17⟩
/-- Rotation entry 2443 in the panel certificates modulo 53. -/
def e53_2443 : Entry := ⟨((55,730,310),(778,-110,121),(-154,-295,722)),1,3,28⟩
/-- Rotation entry 2444 in the panel certificates modulo 53. -/
def e53_2444 : Entry := ⟨((-180,765,120),(720,120,315),(-285,-180,720)),0,0,8⟩
/-- Rotation entry 2445 in the panel certificates modulo 53. -/
def e53_2445 : Entry := ⟨((430,665,70),(455,-230,-610),(490,-370,505)),3,0,26⟩
/-- Rotation entry 2446 in the panel certificates modulo 53. -/
def e53_2446 : Entry := ⟨((93,-540,576),(-324,-555,-468),(720,-180,-285)),0,3,18⟩
/-- Rotation entry 2447 in the panel certificates modulo 53. -/
def e53_2447 : Entry := ⟨((530,-265,530),(505,-170,-590),(-310,-730,-55)),1,0,14⟩
/-- Rotation entry 2448 in the panel certificates modulo 53. -/
def e53_2448 : Entry := ⟨((50,650,455),(455,350,-550),(650,-295,350)),1,0,18⟩
/-- Rotation entry 2449 in the panel certificates modulo 53. -/
def e53_2449 : Entry := ⟨((670,295,310),(370,-110,-695),(215,-730,230)),1,0,23⟩
/-- Rotation entry 2450 in the panel certificates modulo 53. -/
def e53_2450 : Entry := ⟨((-370,-670,215),(695,-310,230),(-110,295,730)),1,0,33⟩
/-- Rotation entry 2451 in the panel certificates modulo 53. -/
def e53_2451 : Entry := ⟨((-742,-106,265),(-265,530,-530),(106,583,530)),2,1,0⟩
/-- Rotation entry 2452 in the panel certificates modulo 53. -/
def e53_2452 : Entry := ⟨((530,-106,583),(530,-265,-530),(-265,-742,106)),2,6,0⟩
/-- Rotation entry 2453 in the panel certificates modulo 53. -/
def e53_2453 : Entry := ⟨((-530,-530,265),(-310,-55,-730),(505,-590,-170)),1,0,17⟩
/-- Rotation entry 2454 in the panel certificates modulo 53. -/
def e53_2454 : Entry := ⟨((0,675,420),(-636,252,-405),(-477,-336,540)),0,1,29⟩
/-- Rotation entry 2455 in the panel certificates modulo 53. -/
def e53_2455 : Entry := ⟨((-315,504,528),(-720,-120,-315),(120,603,-504)),0,6,8⟩
/-- Rotation entry 2456 in the panel certificates modulo 53. -/
def e53_2456 : Entry := ⟨((-405,-252,636),(-420,675,0),(-540,-336,-477)),0,6,1⟩
/-- Rotation entry 2457 in the panel certificates modulo 53. -/
def e53_2457 : Entry := ⟨((0,-741,288),(0,-288,-741),(795,0,0)),0,6,29⟩
/-- Rotation entry 2458 in the panel certificates modulo 53. -/
def e53_2458 : Entry := ⟨((730,55,310),(170,590,-505),(-265,530,530)),1,0,9⟩
/-- Rotation entry 2459 in the panel certificates modulo 53. -/
def e53_2459 : Entry := ⟨((295,310,670),(730,-230,-215),(110,695,-370)),1,0,13⟩
/-- Rotation entry 2460 in the panel certificates modulo 53. -/
def e53_2460 : Entry := ⟨((505,-590,-170),(-310,-55,-730),(-530,-530,265)),1,0,17⟩
/-- Rotation entry 2461 in the panel certificates modulo 53. -/
def e53_2461 : Entry := ⟨((230,215,730),(310,670,-295),(695,-370,-110)),2,0,8⟩
/-- Rotation entry 2462 in the panel certificates modulo 53. -/
def e53_2462 : Entry := ⟨((-265,170,730),(-530,505,-310),(530,590,55)),2,0,29⟩
/-- Rotation entry 2463 in the panel certificates modulo 53. -/
def e53_2463 : Entry := ⟨((-70,-610,505),(-430,455,490),(-665,-230,-370)),2,0,49⟩
/-- Rotation entry 2464 in the panel certificates modulo 53. -/
def e53_2464 : Entry := ⟨((204,72,765),(747,-204,-180),(180,765,-120)),0,1,10⟩
/-- Rotation entry 2465 in the panel certificates modulo 53. -/
def e53_2465 : Entry := ⟨((-315,-120,720),(-528,-504,-315),(-504,603,-120)),0,1,17⟩
/-- Rotation entry 2466 in the panel certificates modulo 53. -/
def e53_2466 : Entry := ⟨((-180,285,720),(363,684,-180),(684,-288,285)),0,1,28⟩
/-- Rotation entry 2467 in the panel certificates modulo 53. -/
def e53_2467 : Entry := ⟨((-648,-189,420),(-420,540,-405),(189,552,540)),0,1,41⟩
/-- Rotation entry 2468 in the panel certificates modulo 53. -/
def e53_2468 : Entry := ⟨((660,-99,432),(405,-180,-660),(-180,-768,99)),0,6,41⟩
/-- Rotation entry 2469 in the panel certificates modulo 53. -/
def e53_2469 : Entry := ⟨((518,-601,-50),(295,310,-670),(526,418,425)),2,1,14⟩
/-- Rotation entry 2470 in the panel certificates modulo 53. -/
def e53_2470 : Entry := ⟨((-530,265,530),(265,742,-106),(-530,106,-583)),2,6,0⟩
/-- Rotation entry 2471 in the panel certificates modulo 53. -/
def e53_2471 : Entry := ⟨((455,-610,230),(-490,-505,-370),(430,70,-665)),1,0,27⟩
/-- Rotation entry 2472 in the panel certificates modulo 53. -/
def e53_2472 : Entry := ⟨((405,-252,636),(420,675,0),(-540,336,477)),0,6,4⟩
/-- Rotation entry 2473 in the panel certificates modulo 53. -/
def e53_2473 : Entry := ⟨((-106,-583,530),(742,106,265),(265,-530,-530)),1,1,0⟩
/-- Rotation entry 2474 in the panel certificates modulo 53. -/
def e53_2474 : Entry := ⟨((-170,-650,-425),(775,-170,-50),(-50,-425,670)),1,0,42⟩
/-- Rotation entry 2475 in the panel certificates modulo 53. -/
def e53_2475 : Entry := ⟨((370,-215,670),(-110,730,295),(-695,-230,310)),1,0,51⟩
/-- Rotation entry 2476 in the panel certificates modulo 53. -/
def e53_2476 : Entry := ⟨((590,170,505),(55,730,-310),(-530,265,530)),2,0,27⟩
/-- Rotation entry 2477 in the panel certificates modulo 53. -/
def e53_2477 : Entry := ⟨((288,-741,0),(741,288,0),(0,0,-795)),0,1,4⟩
/-- Rotation entry 2478 in the panel certificates modulo 53. -/
def e53_2478 : Entry := ⟨((-180,-765,-120),(747,-204,180),(-204,-72,765)),0,1,9⟩
/-- Rotation entry 2479 in the panel certificates modulo 53. -/
def e53_2479 : Entry := ⟨((720,285,180),(-324,468,555),(93,-576,540)),0,1,13⟩
/-- Rotation entry 2480 in the panel certificates modulo 53. -/
def e53_2480 : Entry := ⟨((771,-72,-180),(-180,-540,-555),(72,-579,540)),0,1,32⟩
/-- Rotation entry 2481 in the panel certificates modulo 53. -/
def e53_2481 : Entry := ⟨((-252,-336,675),(405,540,420),(-636,477,0)),0,1,33⟩
/-- Rotation entry 2482 in the panel certificates modulo 53. -/
def e53_2482 : Entry := ⟨((-540,-420,405),(-189,648,420),(-552,189,-540)),0,1,43⟩
/-- Rotation entry 2483 in the panel certificates modulo 53. -/
def e53_2483 : Entry := ⟨((720,-120,315),(-120,603,504),(-315,-504,528)),0,5,10⟩
/-- Rotation entry 2484 in the panel certificates modulo 53. -/
def e53_2484 : Entry := ⟨((-285,288,684),(-180,684,-363),(720,285,180)),0,5,13⟩
/-- Rotation entry 2485 in the panel certificates modulo 53. -/
def e53_2485 : Entry := ⟨((0,477,636),(-675,-336,252),(420,-540,405)),0,5,41⟩
/-- Rotation entry 2486 in the panel certificates modulo 53. -/
def e53_2486 : Entry := ⟨((-420,405,540),(675,252,336),(0,-636,477)),0,5,42⟩
/-- Rotation entry 2487 in the panel certificates modulo 53. -/
def e53_2487 : Entry := ⟨((285,-576,-468),(720,93,324),(-180,-540,555)),0,5,51⟩
/-- Rotation entry 2488 in the panel certificates modulo 53. -/
def e53_2488 : Entry := ⟨((265,-530,530),(686,398,55),(-302,439,590)),2,1,10⟩
/-- Rotation entry 2489 in the panel certificates modulo 53. -/
def e53_2489 : Entry := ⟨((-610,-505,70),(-502,614,55),(89,2,790)),2,1,51⟩
/-- Rotation entry 2490 in the panel certificates modulo 53. -/
def e53_2490 : Entry := ⟨((530,-265,530),(-265,-742,-106),(-530,106,583)),1,5,0⟩
/-- Rotation entry 2491 in the panel certificates modulo 53. -/
def e53_2491 : Entry := ⟨((455,230,610),(490,370,-505),(-430,665,70)),2,0,23⟩
/-- Rotation entry 2492 in the panel certificates modulo 53. -/
def e53_2492 : Entry := ⟨((-670,215,370),(-295,-730,-110),(310,-230,695)),2,0,43⟩
/-- Rotation entry 2493 in the panel certificates modulo 53. -/
def e53_2493 : Entry := ⟨((70,-185,770),(-790,-70,55),(-55,770,190)),2,0,46⟩
/-- Rotation entry 2494 in the panel certificates modulo 53. -/
def e53_2494 : Entry := ⟨((-70,-610,505),(665,230,370),(430,-455,-490)),2,0,49⟩
/-- Rotation entry 2495 in the panel certificates modulo 53. -/
def e53_2495 : Entry := ⟨((-555,-324,468),(-540,93,-576),(180,-720,-285)),0,5,26⟩
/-- Rotation entry 2496 in the panel certificates modulo 53. -/
def e53_2496 : Entry := ⟨((-675,-336,252),(0,-477,-636),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 2497 in the panel certificates modulo 53. -/
def e53_2497 : Entry := ⟨((650,50,455),(350,455,-550),(295,-650,-350)),1,0,25⟩
/-- Rotation entry 2498 in the panel certificates modulo 53. -/
def e53_2498 : Entry := ⟨((55,-770,-190),(-70,185,-770),(790,70,-55)),2,0,46⟩
/-- Rotation entry 2499 in the panel certificates modulo 53. -/
def e53_2499 : Entry := ⟨((-170,-743,226),(-505,-70,-610),(-590,274,457)),1,5,41⟩
/-- Rotation entry 2500 in the panel certificates modulo 53. -/
def e53_2500 : Entry := ⟨((-790,89,2),(-70,-610,-505),(-55,-502,614)),1,5,46⟩
/-- Rotation entry 2501 in the panel certificates modulo 53. -/
def e53_2501 : Entry := ⟨((505,-446,422),(370,-215,-670),(490,622,71)),2,5,32⟩
/-- Rotation entry 2502 in the panel certificates modulo 53. -/
def e53_2502 : Entry := ⟨((720,-336,27),(-120,-315,-720),(-315,-648,336)),0,5,25⟩
/-- Rotation entry 2503 in the panel certificates modulo 53. -/
def e53_2503 : Entry := ⟨((720,120,315),(-180,765,120),(285,180,-720)),0,0,8⟩
/-- Rotation entry 2504 in the panel certificates modulo 53. -/
def e53_2504 : Entry := ⟨((610,70,-505),(-230,-665,-370),(-455,430,-490)),2,0,36⟩
/-- Rotation entry 2505 in the panel certificates modulo 53. -/
def e53_2505 : Entry := ⟨((-636,0,-477),(0,-795,0),(477,0,-636)),0,3,0⟩
/-- Rotation entry 2506 in the panel certificates modulo 53. -/
def e53_2506 : Entry := ⟨((-583,106,-530),(-106,742,265),(530,265,-530)),4,1,0⟩
/-- Rotation entry 2507 in the panel certificates modulo 53. -/
def e53_2507 : Entry := ⟨((-370,505,-490),(-665,-70,430),(230,610,455)),3,0,13⟩
/-- Rotation entry 2508 in the panel certificates modulo 53. -/
def e53_2508 : Entry := ⟨((-265,730,170),(530,55,590),(530,310,-505)),3,0,30⟩
/-- Rotation entry 2509 in the panel certificates modulo 53. -/
def e53_2509 : Entry := ⟨((55,770,190),(790,-70,55),(70,185,-770)),3,0,47⟩
/-- Rotation entry 2510 in the panel certificates modulo 53. -/
def e53_2510 : Entry := ⟨((0,0,-795),(-741,-288,0),(-288,741,0)),0,1,4⟩
/-- Rotation entry 2511 in the panel certificates modulo 53. -/
def e53_2511 : Entry := ⟨((765,120,-180),(216,-387,660),(-12,684,405)),0,1,25⟩
/-- Rotation entry 2512 in the panel certificates modulo 53. -/
def e53_2512 : Entry := ⟨((50,-425,-670),(-329,-622,370),(-722,254,-215)),3,1,38⟩
/-- Rotation entry 2513 in the panel certificates modulo 53. -/
def e53_2513 : Entry := ⟨((295,650,-350),(650,-50,455),(350,-455,-550)),3,0,23⟩
/-- Rotation entry 2514 in the panel certificates modulo 53. -/
def e53_2514 : Entry := ⟨((-684,120,-387),(-12,-765,-216),(405,180,-660)),0,2,34⟩
/-- Rotation entry 2515 in the panel certificates modulo 53. -/
def e53_2515 : Entry := ⟨((-120,-765,-180),(-720,180,-285),(315,120,-720)),0,0,17⟩
/-- Rotation entry 2516 in the panel certificates modulo 53. -/
def e53_2516 : Entry := ⟨((120,180,-765),(387,660,216),(684,-405,12)),0,2,13⟩
/-- Rotation entry 2517 in the panel certificates modulo 53. -/
def e53_2517 : Entry := ⟨((-363,180,-684),(-180,720,285),(684,285,-288)),0,2,26⟩
/-- Rotation entry 2518 in the panel certificates modulo 53. -/
def e53_2518 : Entry := ⟨((0,420,-675),(-477,-540,-336),(636,-405,-252)),0,2,29⟩
/-- Rotation entry 2519 in the panel certificates modulo 53. -/
def e53_2519 : Entry := ⟨((660,180,405),(216,-765,-12),(387,120,-684)),0,2,36⟩
/-- Rotation entry 2520 in the panel certificates modulo 53. -/
def e53_2520 : Entry := ⟨((-50,455,-650),(-455,-550,-350),(-650,350,295)),3,0,14⟩
/-- Rotation entry 2521 in the panel certificates modulo 53. -/
def e53_2521 : Entry := ⟨((-350,-550,-455),(-650,455,-50),(295,350,-650)),3,0,28⟩
/-- Rotation entry 2522 in the panel certificates modulo 53. -/
def e53_2522 : Entry := ⟨((315,720,120),(528,-315,504),(504,-120,-603)),0,2,20⟩
/-- Rotation entry 2523 in the panel certificates modulo 53. -/
def e53_2523 : Entry := ⟨((-660,-180,-405),(216,-765,-12),(387,120,-684)),0,2,36⟩
/-- Rotation entry 2524 in the panel certificates modulo 53. -/
def e53_2524 : Entry := ⟨((665,70,-430),(-158,770,-119),(406,185,658)),3,2,13⟩
/-- Rotation entry 2525 in the panel certificates modulo 53. -/
def e53_2525 : Entry := ⟨((-265,530,-530),(-742,-106,265),(-106,-583,-530)),2,1,0⟩
/-- Rotation entry 2526 in the panel certificates modulo 53. -/
def e53_2526 : Entry := ⟨((336,648,-315),(27,336,720),(720,-315,120)),0,1,5⟩
/-- Rotation entry 2527 in the panel certificates modulo 53. -/
def e53_2527 : Entry := ⟨((315,720,-120),(648,-336,-315),(-336,27,-720)),0,1,19⟩
/-- Rotation entry 2528 in the panel certificates modulo 53. -/
def e53_2528 : Entry := ⟨((336,-27,-720),(648,-336,315),(-315,-720,-120)),0,1,20⟩
/-- Rotation entry 2529 in the panel certificates modulo 53. -/
def e53_2529 : Entry := ⟨((405,-660,-180),(-684,-387,-120),(12,216,-765)),0,1,38⟩
/-- Rotation entry 2530 in the panel certificates modulo 53. -/
def e53_2530 : Entry := ⟨((72,-579,-540),(-180,-540,555),(-771,72,-180)),0,1,51⟩
/-- Rotation entry 2531 in the panel certificates modulo 53. -/
def e53_2531 : Entry := ⟨((-288,285,-684),(285,720,180),(-684,180,363)),0,2,5⟩
/-- Rotation entry 2532 in the panel certificates modulo 53. -/
def e53_2532 : Entry := ⟨((684,405,12),(-120,180,765),(387,-660,216)),0,2,19⟩
/-- Rotation entry 2533 in the panel certificates modulo 53. -/
def e53_2533 : Entry := ⟨((-252,675,-336),(405,420,540),(636,0,-477)),0,2,51⟩
/-- Rotation entry 2534 in the panel certificates modulo 53. -/
def e53_2534 : Entry := ⟨((-62,50,-791),(-166,775,62),(-775,-170,50)),3,2,38⟩
/-- Rotation entry 2535 in the panel certificates modulo 53. -/
def e53_2535 : Entry := ⟨((120,180,-765),(720,285,180),(-315,720,120)),0,0,13⟩
/-- Rotation entry 2536 in the panel certificates modulo 53. -/
def e53_2536 : Entry := ⟨((-636,252,-405),(0,675,420),(477,336,-540)),0,1,29⟩
/-- Rotation entry 2537 in the panel certificates modulo 53. -/
def e53_2537 : Entry := ⟨((-660,-180,-405),(-99,768,-180),(432,-99,-660)),0,1,36⟩
/-- Rotation entry 2538 in the panel certificates modulo 53. -/
def e53_2538 : Entry := ⟨((106,742,-265),(583,106,530),(-530,265,530)),2,4,0⟩
/-- Rotation entry 2539 in the panel certificates modulo 53. -/
def e53_2539 : Entry := ⟨((-70,-665,-430),(505,-370,490),(-610,-230,455)),3,0,6⟩
/-- Rotation entry 2540 in the panel certificates modulo 53. -/
def e53_2540 : Entry := ⟨((-665,-70,430),(370,-505,490),(-230,-610,-455)),3,0,13⟩
/-- Rotation entry 2541 in the panel certificates modulo 53. -/
def e53_2541 : Entry := ⟨((-370,-215,-670),(-110,-730,295),(-695,230,310)),3,0,37⟩
/-- Rotation entry 2542 in the panel certificates modulo 53. -/
def e53_2542 : Entry := ⟨((-190,-770,-55),(-55,70,-790),(-770,185,70)),3,0,39⟩
/-- Rotation entry 2543 in the panel certificates modulo 53. -/
def e53_2543 : Entry := ⟨((-425,170,-650),(50,775,170),(-670,-50,425)),3,0,45⟩
/-- Rotation entry 2544 in the panel certificates modulo 53. -/
def e53_2544 : Entry := ⟨((-295,-110,-730),(670,-370,-215),(-310,-695,230)),3,0,49⟩
/-- Rotation entry 2545 in the panel certificates modulo 53. -/
def e53_2545 : Entry := ⟨((-650,170,-425),(425,-50,-670),(-170,-775,-50)),3,0,51⟩
/-- Rotation entry 2546 in the panel certificates modulo 53. -/
def e53_2546 : Entry := ⟨((-636,477,0),(405,540,-420),(-252,-336,-675)),0,1,52⟩
/-- Rotation entry 2547 in the panel certificates modulo 53. -/
def e53_2547 : Entry := ⟨((-405,-684,-12),(180,-120,765),(-660,387,216)),0,5,12⟩
/-- Rotation entry 2548 in the panel certificates modulo 53. -/
def e53_2548 : Entry := ⟨((-120,-180,-765),(-180,-747,204),(-765,204,72)),0,5,14⟩
/-- Rotation entry 2549 in the panel certificates modulo 53. -/
def e53_2549 : Entry := ⟨((-754,103,230),(247,446,610),(50,-650,455)),3,1,16⟩
/-- Rotation entry 2550 in the panel certificates modulo 53. -/
def e53_2550 : Entry := ⟨((-697,154,350),(350,550,455),(-154,553,-550)),3,1,28⟩
/-- Rotation entry 2551 in the panel certificates modulo 53. -/
def e53_2551 : Entry := ⟨((-455,-490,430),(626,-182,455),(-182,599,490)),3,1,54⟩
/-- Rotation entry 2552 in the panel certificates modulo 53. -/
def e53_2552 : Entry := ⟨((70,665,-430),(-610,-230,-455),(-505,370,490)),4,0,5⟩
/-- Rotation entry 2553 in the panel certificates modulo 53. -/
def e53_2553 : Entry := ⟨((-204,747,-180),(-765,-180,120),(72,204,765)),0,4,27⟩
/-- Rotation entry 2554 in the panel certificates modulo 53. -/
def e53_2554 : Entry := ⟨((552,189,-540),(-540,420,-405),(189,648,420)),0,4,50⟩
/-- Rotation entry 2555 in the panel certificates modulo 53. -/
def e53_2555 : Entry := ⟨((-180,765,-120),(-405,12,684),(660,216,387)),0,6,7⟩
/-- Rotation entry 2556 in the panel certificates modulo 53. -/
def e53_2556 : Entry := ⟨((0,741,-288),(0,-288,-741),(795,0,0)),0,6,29⟩
/-- Rotation entry 2557 in the panel certificates modulo 53. -/
def e53_2557 : Entry := ⟨((420,540,405),(0,-477,636),(-675,336,252)),0,6,34⟩
/-- Rotation entry 2558 in the panel certificates modulo 53. -/
def e53_2558 : Entry := ⟨((-420,540,405),(-675,-336,-252),(0,477,-636)),0,6,35⟩
/-- Rotation entry 2559 in the panel certificates modulo 53. -/
def e53_2559 : Entry := ⟨((180,660,-405),(-765,216,12),(120,387,684)),0,6,46⟩
/-- Rotation entry 2560 in the panel certificates modulo 53. -/
def e53_2560 : Entry := ⟨((730,302,89),(230,-665,370),(-215,314,698)),4,6,52⟩
/-- Rotation entry 2561 in the panel certificates modulo 53. -/
def e53_2561 : Entry := ⟨((-180,555,-540),(660,-180,-405),(405,540,420)),0,0,33⟩
/-- Rotation entry 2562 in the panel certificates modulo 53. -/
def e53_2562 : Entry := ⟨((-55,70,790),(-770,185,-70),(190,770,-55)),4,0,38⟩
/-- Rotation entry 2563 in the panel certificates modulo 53. -/
def e53_2563 : Entry := ⟨((-185,770,-70),(-770,-190,-55),(70,-55,-790)),4,0,51⟩
/-- Rotation entry 2564 in the panel certificates modulo 53. -/
def e53_2564 : Entry := ⟨((180,660,405),(-99,432,-660),(768,-99,-180)),0,4,49⟩
/-- Rotation entry 2565 in the panel certificates modulo 53. -/
def e53_2565 : Entry := ⟨((795,0,0),(0,288,-741),(0,741,288)),0,5,30⟩
/-- Rotation entry 2566 in the panel certificates modulo 53. -/
def e53_2566 : Entry := ⟨((420,540,-405),(-675,336,-252),(0,477,636)),0,5,40⟩
/-- Rotation entry 2567 in the panel certificates modulo 53. -/
def e53_2567 : Entry := ⟨((555,180,540),(540,72,-579),(-180,771,-72)),0,5,46⟩
/-- Rotation entry 2568 in the panel certificates modulo 53. -/
def e53_2568 : Entry := ⟨((180,660,405),(120,387,-684),(-765,216,-12)),0,5,49⟩
/-- Rotation entry 2569 in the panel certificates modulo 53. -/
def e53_2569 : Entry := ⟨((-660,432,99),(-405,-660,180),(180,99,768)),0,6,42⟩
/-- Rotation entry 2570 in the panel certificates modulo 53. -/
def e53_2570 : Entry := ⟨((313,-334,650),(730,110,-295),(34,713,350)),4,4,42⟩
/-- Rotation entry 2571 in the panel certificates modulo 53. -/
def e53_2571 : Entry := ⟨((530,265,-530),(-583,106,-530),(106,-742,-265)),4,1,0⟩
/-- Rotation entry 2572 in the panel certificates modulo 53. -/
def e53_2572 : Entry := ⟨((-106,742,265),(-583,106,-530),(-530,-265,530)),4,1,0⟩
/-- Rotation entry 2573 in the panel certificates modulo 53. -/
def e53_2573 : Entry := ⟨((720,-315,-120),(-180,-120,-765),(-285,-720,180)),0,0,6⟩
/-- Rotation entry 2574 in the panel certificates modulo 53. -/
def e53_2574 : Entry := ⟨((-505,-530,310),(-590,530,-55),(-170,-265,-730)),4,0,2⟩
/-- Rotation entry 2575 in the panel certificates modulo 53. -/
def e53_2575 : Entry := ⟨((-610,-230,-455),(70,665,-430),(505,-370,-490)),4,0,5⟩
/-- Rotation entry 2576 in the panel certificates modulo 53. -/
def e53_2576 : Entry := ⟨((-505,-170,-590),(-310,730,55),(-530,-265,530)),4,0,19⟩
/-- Rotation entry 2577 in the panel certificates modulo 53. -/
def e53_2577 : Entry := ⟨((-590,-505,170),(-55,310,730),(530,-530,265)),4,0,23⟩
/-- Rotation entry 2578 in the panel certificates modulo 53. -/
def e53_2578 : Entry := ⟨((-477,-540,-336),(0,420,-675),(-636,405,252)),0,2,29⟩
/-- Rotation entry 2579 in the panel certificates modulo 53. -/
def e53_2579 : Entry := ⟨((50,-650,-455),(-455,350,-550),(-650,-295,350)),4,0,15⟩
/-- Rotation entry 2580 in the panel certificates modulo 53. -/
def e53_2580 : Entry := ⟨((-530,-310,-505),(-530,-55,590),(-265,730,-170)),4,0,29⟩
/-- Rotation entry 2581 in the panel certificates modulo 53. -/
def e53_2581 : Entry := ⟨((-770,185,-70),(-55,70,790),(-190,-770,55)),4,0,38⟩
/-- Rotation entry 2582 in the panel certificates modulo 53. -/
def e53_2582 : Entry := ⟨((-363,-180,-684),(180,720,-285),(684,-285,-288)),0,2,24⟩
/-- Rotation entry 2583 in the panel certificates modulo 53. -/
def e53_2583 : Entry := ⟨((-72,-579,540),(-180,540,555),(771,72,180)),0,4,37⟩
/-- Rotation entry 2584 in the panel certificates modulo 53. -/
def e53_2584 : Entry := ⟨((-770,-55,-190),(-70,790,55),(185,70,-770)),4,0,33⟩
/-- Rotation entry 2585 in the panel certificates modulo 53. -/
def e53_2585 : Entry := ⟨((-106,-583,-530),(-265,530,-530),(742,106,-265)),2,1,0⟩
/-- Rotation entry 2586 in the panel certificates modulo 53. -/
def e53_2586 : Entry := ⟨((230,-730,-215),(310,295,-670),(-695,-110,-370)),2,0,6⟩
/-- Rotation entry 2587 in the panel certificates modulo 53. -/
def e53_2587 : Entry := ⟨((-455,-350,-550),(650,-295,-350),(50,650,-455)),2,0,17⟩
/-- Rotation entry 2588 in the panel certificates modulo 53. -/
def e53_2588 : Entry := ⟨((-170,-50,-775),(650,425,-170),(-425,670,50)),2,0,33⟩
/-- Rotation entry 2589 in the panel certificates modulo 53. -/
def e53_2589 : Entry := ⟨((-185,-770,-70),(770,-190,55),(70,55,-790)),2,0,37⟩
/-- Rotation entry 2590 in the panel certificates modulo 53. -/
def e53_2590 : Entry := ⟨((-730,-295,-110),(-230,310,695),(215,-670,370)),2,0,40⟩
/-- Rotation entry 2591 in the panel certificates modulo 53. -/
def e53_2591 : Entry := ⟨((-790,-70,55),(70,-185,770),(55,-770,-190)),2,0,46⟩
/-- Rotation entry 2592 in the panel certificates modulo 53. -/
def e53_2592 : Entry := ⟨((-370,-110,-695),(670,-295,-310),(-215,-730,230)),4,0,26⟩
/-- Rotation entry 2593 in the panel certificates modulo 53. -/
def e53_2593 : Entry := ⟨((-665,-370,230),(-70,505,610),(-430,490,-455)),4,0,45⟩
/-- Rotation entry 2594 in the panel certificates modulo 53. -/
def e53_2594 : Entry := ⟨((-747,-180,204),(204,-765,72),(-180,-120,-765)),0,2,6⟩
/-- Rotation entry 2595 in the panel certificates modulo 53. -/
def e53_2595 : Entry := ⟨((-720,120,315),(-27,720,-336),(-336,-315,-648)),0,2,9⟩
/-- Rotation entry 2596 in the panel certificates modulo 53. -/
def e53_2596 : Entry := ⟨((-204,-765,-72),(-747,180,204),(180,-120,765)),0,2,12⟩
/-- Rotation entry 2597 in the panel certificates modulo 53. -/
def e53_2597 : Entry := ⟨((-363,-180,-684),(684,-285,-288),(180,720,-285)),0,2,24⟩
/-- Rotation entry 2598 in the panel certificates modulo 53. -/
def e53_2598 : Entry := ⟨((-579,-540,-72),(72,-180,771),(-540,555,180)),0,2,40⟩
/-- Rotation entry 2599 in the panel certificates modulo 53. -/
def e53_2599 : Entry := ⟨((-180,-555,-540),(-72,-540,579),(771,-180,-72)),0,2,53⟩
/-- Rotation entry 2600 in the panel certificates modulo 53. -/
def e53_2600 : Entry := ⟨((12,-765,-216),(-684,-120,387),(-405,180,-660)),0,3,35⟩
/-- Rotation entry 2601 in the panel certificates modulo 53. -/
def e53_2601 : Entry := ⟨((-99,-180,-768),(660,405,-180),(432,-660,99)),0,3,37⟩
/-- Rotation entry 2602 in the panel certificates modulo 53. -/
def e53_2602 : Entry := ⟨((-552,-540,-189),(-540,405,420),(-189,420,-648)),0,3,46⟩
/-- Rotation entry 2603 in the panel certificates modulo 53. -/
def e53_2603 : Entry := ⟨((106,-265,-742),(775,170,50),(142,-730,281)),4,2,39⟩
/-- Rotation entry 2604 in the panel certificates modulo 53. -/
def e53_2604 : Entry := ⟨((106,742,265),(-530,265,-530),(583,106,-530)),1,4,0⟩
/-- Rotation entry 2605 in the panel certificates modulo 53. -/
def e53_2605 : Entry := ⟨((650,295,350),(-50,650,-455),(-455,350,550)),3,0,16⟩
/-- Rotation entry 2606 in the panel certificates modulo 53. -/
def e53_2606 : Entry := ⟨((295,-310,670),(110,-695,-370),(730,230,-215)),3,0,19⟩
/-- Rotation entry 2607 in the panel certificates modulo 53. -/
def e53_2607 : Entry := ⟨((-430,70,665),(-490,505,-370),(455,610,230)),3,0,21⟩
/-- Rotation entry 2608 in the panel certificates modulo 53. -/
def e53_2608 : Entry := ⟨((-50,425,670),(-775,-170,50),(-170,650,-425)),3,0,38⟩
/-- Rotation entry 2609 in the panel certificates modulo 53. -/
def e53_2609 : Entry := ⟨((405,180,660),(684,-120,-387),(12,765,-216)),0,3,40⟩
/-- Rotation entry 2610 in the panel certificates modulo 53. -/
def e53_2610 : Entry := ⟨((-180,540,555),(-72,-579,540),(-771,-72,-180)),0,4,37⟩
/-- Rotation entry 2611 in the panel certificates modulo 53. -/
def e53_2611 : Entry := ⟨((-324,-93,720),(555,-540,180),(468,576,285)),0,4,43⟩
/-- Rotation entry 2612 in the panel certificates modulo 53. -/
def e53_2612 : Entry := ⟨((180,405,660),(765,12,-216),(120,-684,387)),0,6,43⟩
/-- Rotation entry 2613 in the panel certificates modulo 53. -/
def e53_2613 : Entry := ⟨((120,765,180),(-765,72,204),(180,-204,747)),0,6,17⟩
/-- Rotation entry 2614 in the panel certificates modulo 53. -/
def e53_2614 : Entry := ⟨((180,285,720),(540,-576,93),(-555,-468,324)),0,6,21⟩
/-- Rotation entry 2615 in the panel certificates modulo 53. -/
def e53_2615 : Entry := ⟨((180,99,768),(-660,432,99),(405,660,-180)),0,6,42⟩
/-- Rotation entry 2616 in the panel certificates modulo 53. -/
def e53_2616 : Entry := ⟨((795,0,0),(0,-795,0),(0,0,-795)),0,0,0⟩
/-- Rotation entry 2617 in the panel certificates modulo 53. -/
def e53_2617 : Entry := ⟨((530,-265,530),(265,-530,-530),(530,530,-265)),1,0,0⟩
/-- Rotation entry 2618 in the panel certificates modulo 53. -/
def e53_2618 : Entry := ⟨((265,530,-530),(-530,530,265),(530,265,530)),3,0,0⟩
/-- Rotation entry 2619 in the panel certificates modulo 53. -/
def e53_2619 : Entry := ⟨((477,636,0),(0,0,795),(636,-477,0)),0,1,0⟩
/-- Rotation entry 2620 in the panel certificates modulo 53. -/
def e53_2620 : Entry := ⟨((477,0,-636),(-636,0,-477),(0,795,0)),0,3,0⟩
/-- Rotation entry 2621 in the panel certificates modulo 53. -/
def e53_2621 : Entry := ⟨((530,265,-530),(-265,742,106),(530,106,583)),4,5,0⟩
/-- Rotation entry 2622 in the panel certificates modulo 53. -/
def e53_2622 : Entry := ⟨((530,-106,583),(-530,265,530),(-265,-742,106)),2,6,0⟩
/-- Rotation entry 2623 in the panel certificates modulo 53. -/
def e53_2623 : Entry := ⟨((530,265,530),(-530,-106,583),(265,-742,106)),3,6,0⟩
/-- Rotation entry 2624 in the panel certificates modulo 53. -/
def e53_2624 : Entry := ⟨((265,-106,-742),(-530,-583,-106),(-530,530,-265)),4,6,0⟩
/-- Rotation entry 2625 in the panel certificates modulo 53. -/
def e53_2625 : Entry := ⟨((420,-675,0),(0,0,-795),(675,420,0)),0,0,1⟩
/-- Rotation entry 2626 in the panel certificates modulo 53. -/
def e53_2626 : Entry := ⟨((675,-420,0),(0,0,795),(-420,-675,0)),0,0,4⟩
/-- Rotation entry 2627 in the panel certificates modulo 53. -/
def e53_2627 : Entry := ⟨((720,-315,120),(285,720,180),(-180,-120,765)),0,0,5⟩
/-- Rotation entry 2628 in the panel certificates modulo 53. -/
def e53_2628 : Entry := ⟨((720,-315,-120),(180,120,765),(-285,-720,180)),0,0,6⟩
/-- Rotation entry 2629 in the panel certificates modulo 53. -/
def e53_2629 : Entry := ⟨((720,315,120),(-180,120,765),(285,-720,180)),0,0,11⟩
/-- Rotation entry 2630 in the panel certificates modulo 53. -/
def e53_2630 : Entry := ⟨((285,-720,-180),(-720,-315,120),(-180,120,-765)),0,0,12⟩
/-- Rotation entry 2631 in the panel certificates modulo 53. -/
def e53_2631 : Entry := ⟨((315,-720,-120),(-720,-285,-180),(120,180,-765)),0,0,13⟩
/-- Rotation entry 2632 in the panel certificates modulo 53. -/
def e53_2632 : Entry := ⟨((315,-720,120),(-120,-180,-765),(720,285,-180)),0,0,14⟩
/-- Rotation entry 2633 in the panel certificates modulo 53. -/
def e53_2633 : Entry := ⟨((720,-285,180),(315,720,-120),(-120,180,765)),0,0,19⟩
/-- Rotation entry 2634 in the panel certificates modulo 53. -/
def e53_2634 : Entry := ⟨((-315,-720,-120),(-120,180,-765),(720,-285,-180)),0,0,20⟩
/-- Rotation entry 2635 in the panel certificates modulo 53. -/
def e53_2635 : Entry := ⟨((765,180,120),(120,-720,315),(180,-285,-720)),0,0,28⟩
/-- Rotation entry 2636 in the panel certificates modulo 53. -/
def e53_2636 : Entry := ⟨((405,-180,660),(-540,-555,180),(420,-540,-405)),0,0,35⟩
/-- Rotation entry 2637 in the panel certificates modulo 53. -/
def e53_2637 : Entry := ⟨((420,405,-540),(-405,660,180),(540,180,555)),0,0,38⟩
/-- Rotation entry 2638 in the panel certificates modulo 53. -/
def e53_2638 : Entry := ⟨((420,540,-405),(405,180,660),(540,-555,-180)),0,0,40⟩
/-- Rotation entry 2639 in the panel certificates modulo 53. -/
def e53_2639 : Entry := ⟨((555,-180,540),(-540,-405,420),(180,-660,-405)),0,0,44⟩
/-- Rotation entry 2640 in the panel certificates modulo 53. -/
def e53_2640 : Entry := ⟨((540,-405,420),(-180,-660,-405),(555,180,-540)),0,0,49⟩
/-- Rotation entry 2641 in the panel certificates modulo 53. -/
def e53_2641 : Entry := ⟨((180,-555,-540),(405,540,-420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 2642 in the panel certificates modulo 53. -/
def e53_2642 : Entry := ⟨((660,180,-405),(180,555,540),(405,-540,420)),0,0,53⟩
/-- Rotation entry 2643 in the panel certificates modulo 53. -/
def e53_2643 : Entry := ⟨((650,455,50),(350,-550,455),(295,-350,-650)),1,0,22⟩
/-- Rotation entry 2644 in the panel certificates modulo 53. -/
def e53_2644 : Entry := ⟨((455,230,-610),(-490,-370,-505),(-430,665,-70)),1,0,24⟩
/-- Rotation entry 2645 in the panel certificates modulo 53. -/
def e53_2645 : Entry := ⟨((530,-310,-505),(-265,-730,170),(530,-55,590)),1,0,29⟩
/-- Rotation entry 2646 in the panel certificates modulo 53. -/
def e53_2646 : Entry := ⟨((530,-505,-310),(-265,170,-730),(530,590,-55)),1,0,30⟩
/-- Rotation entry 2647 in the panel certificates modulo 53. -/
def e53_2647 : Entry := ⟨((665,230,-370),(-430,455,-490),(-70,-610,-505)),1,0,46⟩
/-- Rotation entry 2648 in the panel certificates modulo 53. -/
def e53_2648 : Entry := ⟨((665,-370,230),(-430,-490,455),(-70,-505,-610)),1,0,48⟩
/-- Rotation entry 2649 in the panel certificates modulo 53. -/
def e53_2649 : Entry := ⟨((540,93,-576),(180,720,285),(555,-324,468)),0,5,23⟩
/-- Rotation entry 2650 in the panel certificates modulo 53. -/
def e53_2650 : Entry := ⟨((180,-768,-99),(-405,-180,660),(660,99,432)),0,5,34⟩
/-- Rotation entry 2651 in the panel certificates modulo 53. -/
def e53_2651 : Entry := ⟨((420,-189,648),(540,552,-189),(405,-540,-420)),0,5,36⟩
/-- Rotation entry 2652 in the panel certificates modulo 53. -/
def e53_2652 : Entry := ⟨((0,636,-477),(420,405,540),(675,-252,-336)),0,5,39⟩
/-- Rotation entry 2653 in the panel certificates modulo 53. -/
def e53_2653 : Entry := ⟨((555,-180,-540),(-180,-771,72),(-540,72,-579)),0,5,47⟩
/-- Rotation entry 2654 in the panel certificates modulo 53. -/
def e53_2654 : Entry := ⟨((540,-576,93),(180,285,720),(555,468,-324)),0,6,21⟩
/-- Rotation entry 2655 in the panel certificates modulo 53. -/
def e53_2655 : Entry := ⟨((0,-477,636),(420,540,405),(675,-336,-252)),0,6,34⟩
/-- Rotation entry 2656 in the panel certificates modulo 53. -/
def e53_2656 : Entry := ⟨((-285,-468,-576),(180,555,-540),(720,-324,-93)),0,6,36⟩
/-- Rotation entry 2657 in the panel certificates modulo 53. -/
def e53_2657 : Entry := ⟨((180,-99,-768),(-405,660,-180),(660,432,99)),0,6,39⟩
/-- Rotation entry 2658 in the panel certificates modulo 53. -/
def e53_2658 : Entry := ⟨((555,-540,-180),(-180,72,-771),(-540,-579,72)),0,6,45⟩
/-- Rotation entry 2659 in the panel certificates modulo 53. -/
def e53_2659 : Entry := ⟨((420,648,-189),(540,-189,552),(405,-420,-540)),0,6,54⟩
/-- Rotation entry 2660 in the panel certificates modulo 53. -/
def e53_2660 : Entry := ⟨((665,386,-202),(-370,695,110),(230,2,761)),1,5,21⟩
/-- Rotation entry 2661 in the panel certificates modulo 53. -/
def e53_2661 : Entry := ⟨((665,-202,386),(-370,110,695),(230,761,2)),1,6,23⟩
/-- Rotation entry 2662 in the panel certificates modulo 53. -/
def e53_2662 : Entry := ⟨((530,-265,-530),(265,-530,530),(-530,-530,-265)),2,0,0⟩
/-- Rotation entry 2663 in the panel certificates modulo 53. -/
def e53_2663 : Entry := ⟨((0,-636,477),(-795,0,0),(0,-477,-636)),0,5,0⟩
/-- Rotation entry 2664 in the panel certificates modulo 53. -/
def e53_2664 : Entry := ⟨((-530,530,265),(265,530,-530),(-530,-265,-530)),3,0,0⟩
/-- Rotation entry 2665 in the panel certificates modulo 53. -/
def e53_2665 : Entry := ⟨((0,0,795),(477,636,0),(-636,477,0)),0,1,0⟩
/-- Rotation entry 2666 in the panel certificates modulo 53. -/
def e53_2666 : Entry := ⟨((-795,0,0),(0,-636,477),(0,477,636)),0,5,0⟩
/-- Rotation entry 2667 in the panel certificates modulo 53. -/
def e53_2667 : Entry := ⟨((-530,-530,265),(106,265,742),(-583,530,-106)),1,3,0⟩
/-- Rotation entry 2668 in the panel certificates modulo 53. -/
def e53_2668 : Entry := ⟨((-530,265,-530),(106,742,265),(-583,-106,530)),1,4,0⟩
/-- Rotation entry 2669 in the panel certificates modulo 53. -/
def e53_2669 : Entry := ⟨((0,0,795),(675,-420,0),(420,675,0)),0,0,4⟩
/-- Rotation entry 2670 in the panel certificates modulo 53. -/
def e53_2670 : Entry := ⟨((285,720,180),(720,-315,120),(180,120,-765)),0,0,5⟩
/-- Rotation entry 2671 in the panel certificates modulo 53. -/
def e53_2671 : Entry := ⟨((180,120,765),(720,-315,-120),(285,720,-180)),0,0,6⟩
/-- Rotation entry 2672 in the panel certificates modulo 53. -/
def e53_2672 : Entry := ⟨((-180,120,765),(720,315,120),(-285,720,-180)),0,0,11⟩
/-- Rotation entry 2673 in the panel certificates modulo 53. -/
def e53_2673 : Entry := ⟨((-720,-315,120),(285,-720,-180),(180,-120,765)),0,0,12⟩
/-- Rotation entry 2674 in the panel certificates modulo 53. -/
def e53_2674 : Entry := ⟨((-720,-285,-180),(315,-720,-120),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 2675 in the panel certificates modulo 53. -/
def e53_2675 : Entry := ⟨((-765,180,120),(120,720,-315),(-180,-285,-720)),0,0,21⟩
/-- Rotation entry 2676 in the panel certificates modulo 53. -/
def e53_2676 : Entry := ⟨((-765,180,-120),(180,285,-720),(-120,-720,-315)),0,0,22⟩
/-- Rotation entry 2677 in the panel certificates modulo 53. -/
def e53_2677 : Entry := ⟨((-120,315,720),(-180,-720,285),(765,-120,180)),0,0,24⟩
/-- Rotation entry 2678 in the panel certificates modulo 53. -/
def e53_2678 : Entry := ⟨((-660,405,-180),(-405,-420,540),(180,540,555)),0,0,32⟩
/-- Rotation entry 2679 in the panel certificates modulo 53. -/
def e53_2679 : Entry := ⟨((-540,-555,180),(405,-180,660),(-420,540,405)),0,0,35⟩
/-- Rotation entry 2680 in the panel certificates modulo 53. -/
def e53_2680 : Entry := ⟨((-180,540,555),(405,-420,540),(660,405,-180)),0,0,37⟩
/-- Rotation entry 2681 in the panel certificates modulo 53. -/
def e53_2681 : Entry := ⟨((-405,660,180),(420,405,-540),(-540,-180,-555)),0,0,38⟩
/-- Rotation entry 2682 in the panel certificates modulo 53. -/
def e53_2682 : Entry := ⟨((405,180,660),(420,540,-405),(-540,555,180)),0,0,40⟩
/-- Rotation entry 2683 in the panel certificates modulo 53. -/
def e53_2683 : Entry := ⟨((-540,-420,405),(-180,-405,-660),(555,-540,180)),0,0,43⟩
/-- Rotation entry 2684 in the panel certificates modulo 53. -/
def e53_2684 : Entry := ⟨((-540,-405,420),(555,-180,540),(-180,660,405)),0,0,44⟩
/-- Rotation entry 2685 in the panel certificates modulo 53. -/
def e53_2685 : Entry := ⟨((-555,-180,-540),(-180,-660,405),(-540,405,420)),0,0,46⟩
/-- Rotation entry 2686 in the panel certificates modulo 53. -/
def e53_2686 : Entry := ⟨((180,555,540),(660,180,-405),(-405,540,-420)),0,0,53⟩
/-- Rotation entry 2687 in the panel certificates modulo 53. -/
def e53_2687 : Entry := ⟨((-370,505,490),(665,70,430),(230,610,-455)),4,0,14⟩
/-- Rotation entry 2688 in the panel certificates modulo 53. -/
def e53_2688 : Entry := ⟨((505,590,170),(530,-530,265),(-310,55,730)),4,0,16⟩
/-- Rotation entry 2689 in the panel certificates modulo 53. -/
def e53_2689 : Entry := ⟨((-370,490,505),(665,430,70),(230,-455,610)),4,0,17⟩
/-- Rotation entry 2690 in the panel certificates modulo 53. -/
def e53_2690 : Entry := ⟨((505,170,590),(530,265,-530),(-310,730,55)),4,0,19⟩
/-- Rotation entry 2691 in the panel certificates modulo 53. -/
def e53_2691 : Entry := ⟨((215,730,-230),(-370,-110,-695),(-670,295,310)),4,0,26⟩
/-- Rotation entry 2692 in the panel certificates modulo 53. -/
def e53_2692 : Entry := ⟨((215,-230,730),(-370,-695,-110),(-670,310,295)),4,0,28⟩
/-- Rotation entry 2693 in the panel certificates modulo 53. -/
def e53_2693 : Entry := ⟨((-185,-70,770),(70,-790,-55),(-770,-55,-190)),4,0,33⟩
/-- Rotation entry 2694 in the panel certificates modulo 53. -/
def e53_2694 : Entry := ⟨((-170,425,650),(50,670,-425),(-775,-50,-170)),4,0,34⟩
/-- Rotation entry 2695 in the panel certificates modulo 53. -/
def e53_2695 : Entry := ⟨((110,295,730),(-695,-310,230),(-370,670,-215)),4,0,36⟩
/-- Rotation entry 2696 in the panel certificates modulo 53. -/
def e53_2696 : Entry := ⟨((-170,650,425),(50,-425,670),(-775,-170,-50)),4,0,39⟩
/-- Rotation entry 2697 in the panel certificates modulo 53. -/
def e53_2697 : Entry := ⟨((-185,770,-70),(70,-55,-790),(-770,-190,-55)),4,0,51⟩
/-- Rotation entry 2698 in the panel certificates modulo 53. -/
def e53_2698 : Entry := ⟨((110,730,295),(-695,230,-310),(-370,-215,670)),4,0,54⟩
/-- Rotation entry 2699 in the panel certificates modulo 53. -/
def e53_2699 : Entry := ⟨((0,795,0),(741,0,-288),(288,0,741)),0,3,2⟩
/-- Rotation entry 2700 in the panel certificates modulo 53. -/
def e53_2700 : Entry := ⟨((-477,540,336),(-636,-405,-252),(0,-420,675)),0,3,29⟩
/-- Rotation entry 2701 in the panel certificates modulo 53. -/
def e53_2701 : Entry := ⟨((-636,405,-252),(0,-420,-675),(-477,-540,336)),0,3,30⟩
/-- Rotation entry 2702 in the panel certificates modulo 53. -/
def e53_2702 : Entry := ⟨((0,0,795),(741,-288,0),(288,741,0)),0,4,1⟩
/-- Rotation entry 2703 in the panel certificates modulo 53. -/
def e53_2703 : Entry := ⟨((-720,285,180),(-93,-576,540),(324,468,555)),0,4,20⟩
/-- Rotation entry 2704 in the panel certificates modulo 53. -/
def e53_2704 : Entry := ⟨((0,675,420),(477,-336,540),(636,252,-405)),0,4,29⟩
/-- Rotation entry 2705 in the panel certificates modulo 53. -/
def e53_2705 : Entry := ⟨((170,730,265),(169,230,-742),(-758,215,-106)),4,3,1⟩
/-- Rotation entry 2706 in the panel certificates modulo 53. -/
def e53_2706 : Entry := ⟨((170,265,730),(169,-742,230),(-758,-106,215)),4,4,2⟩
/-- Rotation entry 2707 in the panel certificates modulo 53. -/
def e53_2707 : Entry := ⟨((-285,180,720),(180,765,-120),(-720,120,-315)),0,0,10⟩
/-- Rotation entry 2708 in the panel certificates modulo 53. -/
def e53_2708 : Entry := ⟨((-765,-180,120),(-180,285,-720),(120,-720,-315)),0,0,27⟩
/-- Rotation entry 2709 in the panel certificates modulo 53. -/
def e53_2709 : Entry := ⟨((-555,180,540),(180,-660,405),(540,405,420)),0,0,47⟩
/-- Rotation entry 2710 in the panel certificates modulo 53. -/
def e53_2710 : Entry := ⟨((-610,-230,-455),(-70,-665,430),(-505,370,490)),4,0,5⟩
/-- Rotation entry 2711 in the panel certificates modulo 53. -/
def e53_2711 : Entry := ⟨((-310,55,730),(-505,-590,-170),(530,-530,265)),4,0,16⟩
/-- Rotation entry 2712 in the panel certificates modulo 53. -/
def e53_2712 : Entry := ⟨((-730,-215,-230),(295,-670,-310),(110,370,-695)),4,0,18⟩
/-- Rotation entry 2713 in the panel certificates modulo 53. -/
def e53_2713 : Entry := ⟨((-730,-230,-215),(295,-310,-670),(110,-695,370)),4,0,20⟩
/-- Rotation entry 2714 in the panel certificates modulo 53. -/
def e53_2714 : Entry := ⟨((-425,170,650),(670,50,425),(-50,-775,170)),4,0,43⟩
/-- Rotation entry 2715 in the panel certificates modulo 53. -/
def e53_2715 : Entry := ⟨((-425,650,170),(670,425,50),(-50,170,-775)),4,0,49⟩
/-- Rotation entry 2716 in the panel certificates modulo 53. -/
def e53_2716 : Entry := ⟨((-540,555,-180),(420,540,405),(405,180,-660)),0,0,34⟩
/-- Rotation entry 2717 in the panel certificates modulo 53. -/
def e53_2717 : Entry := ⟨((-336,540,-477),(252,-405,-636),(675,420,0)),0,3,1⟩
/-- Rotation entry 2718 in the panel certificates modulo 53. -/
def e53_2718 : Entry := ⟨((-405,420,540),(636,0,477),(-252,-675,336)),0,3,54⟩
/-- Rotation entry 2719 in the panel certificates modulo 53. -/
def e53_2719 : Entry := ⟨((-771,-72,180),(-72,-579,-540),(180,-540,555)),0,4,54⟩
/-- Rotation entry 2720 in the panel certificates modulo 53. -/
def e53_2720 : Entry := ⟨((-674,407,110),(-110,-370,695),(-407,-574,-370)),4,4,18⟩
/-- Rotation entry 2721 in the panel certificates modulo 53. -/
def e53_2721 : Entry := ⟨((-720,180,285),(120,765,-180),(-315,-120,-720)),0,0,18⟩
/-- Rotation entry 2722 in the panel certificates modulo 53. -/
def e53_2722 : Entry := ⟨((-120,-315,720),(180,-720,-285),(765,120,180)),0,0,26⟩
/-- Rotation entry 2723 in the panel certificates modulo 53. -/
def e53_2723 : Entry := ⟨((-405,420,540),(-180,540,-555),(-660,-405,-180)),0,0,54⟩
/-- Rotation entry 2724 in the panel certificates modulo 53. -/
def e53_2724 : Entry := ⟨((-771,180,-72),(-72,-540,-579),(180,555,-540)),0,3,36⟩
/-- Rotation entry 2725 in the panel certificates modulo 53. -/
def e53_2725 : Entry := ⟨((-336,-477,540),(252,-636,-405),(675,0,420)),0,4,2⟩
/-- Rotation entry 2726 in the panel certificates modulo 53. -/
def e53_2726 : Entry := ⟨((-405,540,420),(636,477,0),(-252,336,-675)),0,4,36⟩
/-- Rotation entry 2727 in the panel certificates modulo 53. -/
def e53_2727 : Entry := ⟨((-674,110,407),(-110,695,-370),(-407,-370,-574)),4,3,20⟩
/-- Rotation entry 2728 in the panel certificates modulo 53. -/
def e53_2728 : Entry := ⟨((-636,0,-477),(477,0,-636),(0,-795,0)),0,3,0⟩
/-- Rotation entry 2729 in the panel certificates modulo 53. -/
def e53_2729 : Entry := ⟨((-530,583,106),(-265,-106,-742),(530,530,-265)),1,6,0⟩
/-- Rotation entry 2730 in the panel certificates modulo 53. -/
def e53_2730 : Entry := ⟨((-265,106,742),(530,-530,265),(-530,-583,-106)),4,6,0⟩
/-- Rotation entry 2731 in the panel certificates modulo 53. -/
def e53_2731 : Entry := ⟨((-530,106,583),(-265,-742,-106),(530,-265,530)),1,5,0⟩
/-- Rotation entry 2732 in the panel certificates modulo 53. -/
def e53_2732 : Entry := ⟨((-265,742,106),(530,265,-530),(-530,-106,-583)),4,5,0⟩
/-- Rotation entry 2733 in the panel certificates modulo 53. -/
def e53_2733 : Entry := ⟨((-180,555,-540),(660,-180,-405),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 2734 in the panel certificates modulo 53. -/
def e53_2734 : Entry := ⟨((-265,730,-170),(530,310,505),(530,55,-590)),4,0,29⟩
/-- Rotation entry 2735 in the panel certificates modulo 53. -/
def e53_2735 : Entry := ⟨((-315,120,-720),(504,603,-120),(-528,504,315)),0,4,16⟩
/-- Rotation entry 2736 in the panel certificates modulo 53. -/
def e53_2736 : Entry := ⟨((-684,-288,285),(363,-684,180),(-180,-285,-720)),0,4,21⟩
/-- Rotation entry 2737 in the panel certificates modulo 53. -/
def e53_2737 : Entry := ⟨((-742,106,-265),(106,-583,-530),(-265,-530,530)),3,4,0⟩
/-- Rotation entry 2738 in the panel certificates modulo 53. -/
def e53_2738 : Entry := ⟨((-650,455,50),(-295,-350,-650),(-350,-550,455)),4,0,27⟩
/-- Rotation entry 2739 in the panel certificates modulo 53. -/
def e53_2739 : Entry := ⟨((170,775,-50),(650,-170,-425),(-425,50,-670)),4,0,32⟩
/-- Rotation entry 2740 in the panel certificates modulo 53. -/
def e53_2740 : Entry := ⟨((-230,665,-370),(455,430,490),(-610,70,505)),4,0,52⟩
/-- Rotation entry 2741 in the panel certificates modulo 53. -/
def e53_2741 : Entry := ⟨((0,0,795),(-288,-741,0),(-741,288,0)),0,4,1⟩
/-- Rotation entry 2742 in the panel certificates modulo 53. -/
def e53_2742 : Entry := ⟨((-285,180,-720),(-684,-363,180),(-288,684,285)),0,4,9⟩
/-- Rotation entry 2743 in the panel certificates modulo 53. -/
def e53_2743 : Entry := ⟨((-720,285,-180),(324,468,-555),(-93,-576,-540)),0,4,19⟩
/-- Rotation entry 2744 in the panel certificates modulo 53. -/
def e53_2744 : Entry := ⟨((-648,189,-420),(189,-552,-540),(420,540,-405)),0,4,40⟩
/-- Rotation entry 2745 in the panel certificates modulo 53. -/
def e53_2745 : Entry := ⟨((-530,265,-530),(-106,-742,-265),(-583,-106,530)),1,4,0⟩
/-- Rotation entry 2746 in the panel certificates modulo 53. -/
def e53_2746 : Entry := ⟨((-180,765,120),(-285,-180,720),(720,120,315)),0,0,8⟩
/-- Rotation entry 2747 in the panel certificates modulo 53. -/
def e53_2747 : Entry := ⟨((-180,285,-720),(-765,-180,120),(-120,720,315)),0,0,27⟩
/-- Rotation entry 2748 in the panel certificates modulo 53. -/
def e53_2748 : Entry := ⟨((189,648,-420),(540,-420,-405),(-552,-189,-540)),0,4,48⟩
/-- Rotation entry 2749 in the panel certificates modulo 53. -/
def e53_2749 : Entry := ⟨((-285,-180,720),(-180,765,120),(-720,-120,-315)),0,0,8⟩
/-- Rotation entry 2750 in the panel certificates modulo 53. -/
def e53_2750 : Entry := ⟨((0,795,0),(-420,0,-675),(-675,0,420)),0,0,3⟩
/-- Rotation entry 2751 in the panel certificates modulo 53. -/
def e53_2751 : Entry := ⟨((-765,-120,180),(-180,720,-285),(-120,-315,-720)),0,0,25⟩
/-- Rotation entry 2752 in the panel certificates modulo 53. -/
def e53_2752 : Entry := ⟨((-180,-540,555),(660,-405,-180),(405,420,540)),0,0,51⟩
/-- Rotation entry 2753 in the panel certificates modulo 53. -/
def e53_2753 : Entry := ⟨((-265,-170,730),(530,505,310),(530,-590,55)),4,0,30⟩
/-- Rotation entry 2754 in the panel certificates modulo 53. -/
def e53_2754 : Entry := ⟨((285,-180,720),(576,540,-93),(-468,555,324)),0,3,9⟩
/-- Rotation entry 2755 in the panel certificates modulo 53. -/
def e53_2755 : Entry := ⟨((-315,-720,120),(504,-120,603),(-528,315,504)),0,3,19⟩
/-- Rotation entry 2756 in the panel certificates modulo 53. -/
def e53_2756 : Entry := ⟨((-684,285,-288),(363,180,-684),(-180,-720,-285)),0,3,23⟩
/-- Rotation entry 2757 in the panel certificates modulo 53. -/
def e53_2757 : Entry := ⟨((-742,-265,106),(106,-530,-583),(-265,530,-530)),2,3,0⟩
/-- Rotation entry 2758 in the panel certificates modulo 53. -/
def e53_2758 : Entry := ⟨((-505,70,610),(-370,-665,-230),(490,-430,455)),4,0,40⟩
/-- Rotation entry 2759 in the panel certificates modulo 53. -/
def e53_2759 : Entry := ⟨((170,-50,775),(650,-425,-170),(-425,-670,50)),4,0,53⟩
/-- Rotation entry 2760 in the panel certificates modulo 53. -/
def e53_2760 : Entry := ⟨((0,795,0),(-288,0,-741),(-741,0,288)),0,3,2⟩
/-- Rotation entry 2761 in the panel certificates modulo 53. -/
def e53_2761 : Entry := ⟨((-285,-720,180),(-684,180,-363),(-288,285,684)),0,3,6⟩
/-- Rotation entry 2762 in the panel certificates modulo 53. -/
def e53_2762 : Entry := ⟨((-648,-420,189),(189,-540,-552),(420,-405,540)),0,3,31⟩
/-- Rotation entry 2763 in the panel certificates modulo 53. -/
def e53_2763 : Entry := ⟨((-530,-530,265),(-106,-265,-742),(-583,530,-106)),1,3,0⟩
/-- Rotation entry 2764 in the panel certificates modulo 53. -/
def e53_2764 : Entry := ⟨((-720,-120,315),(-180,765,-120),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 2765 in the panel certificates modulo 53. -/
def e53_2765 : Entry := ⟨((0,-420,675),(0,-675,-420),(795,0,0)),0,0,29⟩
/-- Rotation entry 2766 in the panel certificates modulo 53. -/
def e53_2766 : Entry := ⟨((-540,180,555),(-420,405,-540),(-405,-660,-180)),0,0,31⟩
/-- Rotation entry 2767 in the panel certificates modulo 53. -/
def e53_2767 : Entry := ⟨((189,-420,648),(540,-405,-420),(-552,-540,-189)),0,3,46⟩
/-- Rotation entry 2768 in the panel certificates modulo 53. -/
def e53_2768 : Entry := ⟨((-583,-530,106),(530,-530,265),(-106,265,742)),4,2,0⟩
/-- Rotation entry 2769 in the panel certificates modulo 53. -/
def e53_2769 : Entry := ⟨((0,0,-795),(420,-675,0),(-675,-420,0)),0,0,1⟩
/-- Rotation entry 2770 in the panel certificates modulo 53. -/
def e53_2770 : Entry := ⟨((-120,-180,-765),(315,-720,120),(-720,-285,180)),0,0,14⟩
/-- Rotation entry 2771 in the panel certificates modulo 53. -/
def e53_2771 : Entry := ⟨((-315,120,-720),(720,180,-285),(120,-765,-180)),0,0,16⟩
/-- Rotation entry 2772 in the panel certificates modulo 53. -/
def e53_2772 : Entry := ⟨((-180,-720,285),(-120,315,720),(-765,120,-180)),0,0,24⟩
/-- Rotation entry 2773 in the panel certificates modulo 53. -/
def e53_2773 : Entry := ⟨((-795,0,0),(0,420,675),(0,675,-420)),0,0,30⟩
/-- Rotation entry 2774 in the panel certificates modulo 53. -/
def e53_2774 : Entry := ⟨((-405,180,660),(-420,540,-405),(-540,-555,-180)),0,0,41⟩
/-- Rotation entry 2775 in the panel certificates modulo 53. -/
def e53_2775 : Entry := ⟨((-180,-405,-660),(-540,-420,405),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 2776 in the panel certificates modulo 53. -/
def e53_2776 : Entry := ⟨((-180,-660,-405),(540,-405,420),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 2777 in the panel certificates modulo 53. -/
def e53_2777 : Entry := ⟨((-590,55,-530),(-170,730,265),(505,310,-530)),1,0,4⟩
/-- Rotation entry 2778 in the panel certificates modulo 53. -/
def e53_2778 : Entry := ⟨((-265,530,530),(170,590,-505),(-730,-55,-310)),1,0,9⟩
/-- Rotation entry 2779 in the panel certificates modulo 53. -/
def e53_2779 : Entry := ⟨((-530,-530,265),(590,-505,170),(55,310,730)),1,0,26⟩
/-- Rotation entry 2780 in the panel certificates modulo 53. -/
def e53_2780 : Entry := ⟨((-530,265,-530),(590,170,-505),(55,730,310)),1,0,28⟩
/-- Rotation entry 2781 in the panel certificates modulo 53. -/
def e53_2781 : Entry := ⟨((-425,-50,670),(650,170,425),(-170,775,-50)),1,0,37⟩
/-- Rotation entry 2782 in the panel certificates modulo 53. -/
def e53_2782 : Entry := ⟨((-670,215,-370),(295,730,-110),(-310,230,695)),1,0,45⟩
/-- Rotation entry 2783 in the panel certificates modulo 53. -/
def e53_2783 : Entry := ⟨((-670,-370,215),(295,-110,730),(-310,695,230)),1,0,47⟩
/-- Rotation entry 2784 in the panel certificates modulo 53. -/
def e53_2784 : Entry := ⟨((-425,670,-50),(650,425,170),(-170,-50,775)),1,0,52⟩
/-- Rotation entry 2785 in the panel certificates modulo 53. -/
def e53_2785 : Entry := ⟨((265,-530,-530),(530,-265,530),(-530,-530,265)),1,0,0⟩
/-- Rotation entry 2786 in the panel certificates modulo 53. -/
def e53_2786 : Entry := ⟨((-530,-265,530),(-530,530,-265),(-265,-530,-530)),4,0,0⟩
/-- Rotation entry 2787 in the panel certificates modulo 53. -/
def e53_2787 : Entry := ⟨((-420,0,-675),(0,795,0),(675,0,-420)),0,0,3⟩
/-- Rotation entry 2788 in the panel certificates modulo 53. -/
def e53_2788 : Entry := ⟨((-180,-120,-765),(720,-315,-120),(285,720,-180)),0,0,6⟩
/-- Rotation entry 2789 in the panel certificates modulo 53. -/
def e53_2789 : Entry := ⟨((180,-720,-285),(-120,-315,720),(-765,-120,-180)),0,0,26⟩
/-- Rotation entry 2790 in the panel certificates modulo 53. -/
def e53_2790 : Entry := ⟨((-540,420,405),(-180,405,-660),(-555,-540,-180)),0,0,48⟩
/-- Rotation entry 2791 in the panel certificates modulo 53. -/
def e53_2791 : Entry := ⟨((-170,775,-50),(-425,-50,670),(-650,-170,-425)),1,0,37⟩
/-- Rotation entry 2792 in the panel certificates modulo 53. -/
def e53_2792 : Entry := ⟨((215,-370,-670),(230,695,-310),(-730,110,-295)),1,0,39⟩
/-- Rotation entry 2793 in the panel certificates modulo 53. -/
def e53_2793 : Entry := ⟨((-540,180,555),(-72,-771,180),(-579,-72,-540)),0,1,31⟩
/-- Rotation entry 2794 in the panel certificates modulo 53. -/
def e53_2794 : Entry := ⟨((-432,99,-660),(660,180,-405),(-99,768,180)),0,1,53⟩
/-- Rotation entry 2795 in the panel certificates modulo 53. -/
def e53_2795 : Entry := ⟨((-93,720,-324),(540,-180,-555),(-576,-285,-468)),0,2,31⟩
/-- Rotation entry 2796 in the panel certificates modulo 53. -/
def e53_2796 : Entry := ⟨((-636,0,477),(405,420,540),(252,-675,336)),0,2,51⟩
/-- Rotation entry 2797 in the panel certificates modulo 53. -/
def e53_2797 : Entry := ⟨((-180,-765,-120),(720,-120,-315),(285,-180,720)),0,0,9⟩
/-- Rotation entry 2798 in the panel certificates modulo 53. -/
def e53_2798 : Entry := ⟨((215,-670,-370),(230,-310,695),(-730,-295,110)),1,0,34⟩
/-- Rotation entry 2799 in the panel certificates modulo 53. -/
def e53_2799 : Entry := ⟨((-170,-50,775),(-425,670,-50),(-650,-425,-170)),1,0,52⟩
/-- Rotation entry 2800 in the panel certificates modulo 53. -/
def e53_2800 : Entry := ⟨((-636,477,0),(405,540,420),(252,336,-675)),0,1,33⟩
/-- Rotation entry 2801 in the panel certificates modulo 53. -/
def e53_2801 : Entry := ⟨((-540,555,180),(-72,180,-771),(-579,-540,-72)),0,2,40⟩
/-- Rotation entry 2802 in the panel certificates modulo 53. -/
def e53_2802 : Entry := ⟨((0,-795,0),(795,0,0),(0,0,795)),0,0,0⟩
/-- Rotation entry 2803 in the panel certificates modulo 53. -/
def e53_2803 : Entry := ⟨((0,0,-795),(-636,-477,0),(-477,636,0)),0,4,0⟩
/-- Rotation entry 2804 in the panel certificates modulo 53. -/
def e53_2804 : Entry := ⟨((-530,-106,583),(530,265,530),(-265,742,-106)),3,6,0⟩
/-- Rotation entry 2805 in the panel certificates modulo 53. -/
def e53_2805 : Entry := ⟨((-555,540,180),(-540,-420,-405),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 2806 in the panel certificates modulo 53. -/
def e53_2806 : Entry := ⟨((405,540,-420),(180,-555,-540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 2807 in the panel certificates modulo 53. -/
def e53_2807 : Entry := ⟨((-230,610,-455),(370,505,490),(-665,70,430)),1,0,19⟩
/-- Rotation entry 2808 in the panel certificates modulo 53. -/
def e53_2808 : Entry := ⟨((265,730,-170),(-530,55,-590),(-530,310,505)),1,0,29⟩
/-- Rotation entry 2809 in the panel certificates modulo 53. -/
def e53_2809 : Entry := ⟨((-50,670,-425),(775,-50,-170),(-170,-425,-650)),1,0,35⟩
/-- Rotation entry 2810 in the panel certificates modulo 53. -/
def e53_2810 : Entry := ⟨((-665,370,-230),(-70,-505,-610),(430,490,-455)),1,0,48⟩
/-- Rotation entry 2811 in the panel certificates modulo 53. -/
def e53_2811 : Entry := ⟨((-730,295,-110),(230,310,-695),(-215,-670,-370)),4,0,35⟩
/-- Rotation entry 2812 in the panel certificates modulo 53. -/
def e53_2812 : Entry := ⟨((-420,675,0),(540,336,477),(-405,-252,636)),0,6,1⟩
/-- Rotation entry 2813 in the panel certificates modulo 53. -/
def e53_2813 : Entry := ⟨((-540,477,-336),(405,636,252),(420,0,-675)),0,6,2⟩
/-- Rotation entry 2814 in the panel certificates modulo 53. -/
def e53_2814 : Entry := ⟨((-720,-285,180),(285,-288,684),(-180,684,363)),0,6,14⟩
/-- Rotation entry 2815 in the panel certificates modulo 53. -/
def e53_2815 : Entry := ⟨((285,684,288),(720,-180,-285),(-180,363,-684)),0,6,18⟩
/-- Rotation entry 2816 in the panel certificates modulo 53. -/
def e53_2816 : Entry := ⟨((285,288,-684),(-180,-684,-363),(-720,285,-180)),0,6,19⟩
/-- Rotation entry 2817 in the panel certificates modulo 53. -/
def e53_2817 : Entry := ⟨((-555,-468,324),(180,285,720),(-540,576,-93)),0,6,21⟩
/-- Rotation entry 2818 in the panel certificates modulo 53. -/
def e53_2818 : Entry := ⟨((-675,-252,336),(420,-405,540),(0,636,477)),0,6,31⟩
/-- Rotation entry 2819 in the panel certificates modulo 53. -/
def e53_2819 : Entry := ⟨((-405,660,-180),(180,-99,-768),(-660,-432,-99)),0,6,39⟩
/-- Rotation entry 2820 in the panel certificates modulo 53. -/
def e53_2820 : Entry := ⟨((180,72,-771),(555,540,180),(-540,579,-72)),0,6,48⟩
/-- Rotation entry 2821 in the panel certificates modulo 53. -/
def e53_2821 : Entry := ⟨((-405,-420,-540),(540,189,-552),(-420,648,-189)),0,6,51⟩
/-- Rotation entry 2822 in the panel certificates modulo 53. -/
def e53_2822 : Entry := ⟨((-695,370,-110),(110,407,674),(-370,-574,407)),1,6,7⟩
/-- Rotation entry 2823 in the panel certificates modulo 53. -/
def e53_2823 : Entry := ⟨((-590,439,-302),(-530,-530,265),(55,-398,-686)),1,6,17⟩
/-- Rotation entry 2824 in the panel certificates modulo 53. -/
def e53_2824 : Entry := ⟨((-610,247,-446),(455,-50,-650),(230,754,103)),4,6,6⟩
/-- Rotation entry 2825 in the panel certificates modulo 53. -/
def e53_2825 : Entry := ⟨((-505,-446,-422),(-370,-215,670),(-490,622,-71)),4,6,54⟩
/-- Rotation entry 2826 in the panel certificates modulo 53. -/
def e53_2826 : Entry := ⟨((-265,530,530),(742,106,265),(106,583,-530)),1,1,0⟩
/-- Rotation entry 2827 in the panel certificates modulo 53. -/
def e53_2827 : Entry := ⟨((-730,-265,170),(-55,530,590),(-310,530,-505)),1,0,2⟩
/-- Rotation entry 2828 in the panel certificates modulo 53. -/
def e53_2828 : Entry := ⟨((-310,-295,-670),(695,110,-370),(-230,730,-215)),1,0,5⟩
/-- Rotation entry 2829 in the panel certificates modulo 53. -/
def e53_2829 : Entry := ⟨((-310,-55,-730),(505,-590,-170),(530,530,-265)),1,0,17⟩
/-- Rotation entry 2830 in the panel certificates modulo 53. -/
def e53_2830 : Entry := ⟨((-650,295,-350),(50,650,455),(455,350,-550)),1,0,18⟩
/-- Rotation entry 2831 in the panel certificates modulo 53. -/
def e53_2831 : Entry := ⟨((-265,170,-730),(530,-505,-310),(-530,-590,55)),1,0,30⟩
/-- Rotation entry 2832 in the panel certificates modulo 53. -/
def e53_2832 : Entry := ⟨((-310,505,-530),(-55,-590,-530),(-730,-170,265)),4,0,4⟩
/-- Rotation entry 2833 in the panel certificates modulo 53. -/
def e53_2833 : Entry := ⟨((-455,650,50),(-350,-295,650),(550,350,455)),4,0,9⟩
/-- Rotation entry 2834 in the panel certificates modulo 53. -/
def e53_2834 : Entry := ⟨((-530,590,-55),(-265,-170,730),(530,505,310)),4,0,30⟩
/-- Rotation entry 2835 in the panel certificates modulo 53. -/
def e53_2835 : Entry := ⟨((-650,425,170),(-425,-670,50),(170,-50,775)),4,0,53⟩
/-- Rotation entry 2836 in the panel certificates modulo 53. -/
def e53_2836 : Entry := ⟨((-180,-120,-765),(405,-684,12),(-660,-387,216)),0,6,6⟩
/-- Rotation entry 2837 in the panel certificates modulo 53. -/
def e53_2837 : Entry := ⟨((-720,285,-180),(-180,-684,-363),(285,288,-684)),0,6,19⟩
/-- Rotation entry 2838 in the panel certificates modulo 53. -/
def e53_2838 : Entry := ⟨((120,315,-720),(-315,-648,-336),(-720,336,27)),0,6,26⟩
/-- Rotation entry 2839 in the panel certificates modulo 53. -/
def e53_2839 : Entry := ⟨((-285,576,-468),(720,93,-324),(180,540,555)),0,6,32⟩
/-- Rotation entry 2840 in the panel certificates modulo 53. -/
def e53_2840 : Entry := ⟨((-420,189,648),(405,-540,420),(-540,-552,-189)),0,6,53⟩
/-- Rotation entry 2841 in the panel certificates modulo 53. -/
def e53_2841 : Entry := ⟨((-530,55,-590),(530,398,-439),(-265,686,302)),1,6,29⟩
/-- Rotation entry 2842 in the panel certificates modulo 53. -/
def e53_2842 : Entry := ⟨((-730,170,-265),(-55,590,530),(310,505,-530)),1,0,1⟩
/-- Rotation entry 2843 in the panel certificates modulo 53. -/
def e53_2843 : Entry := ⟨((-675,0,420),(252,636,405),(336,-477,540)),0,1,3⟩
/-- Rotation entry 2844 in the panel certificates modulo 53. -/
def e53_2844 : Entry := ⟨((-72,579,-540),(-180,-540,-555),(-771,72,180)),0,1,32⟩
/-- Rotation entry 2845 in the panel certificates modulo 53. -/
def e53_2845 : Entry := ⟨((-771,72,-180),(72,-579,-540),(-180,-540,555)),0,1,51⟩
/-- Rotation entry 2846 in the panel certificates modulo 53. -/
def e53_2846 : Entry := ⟨((-720,-120,315),(336,-315,648),(-27,-720,-336)),0,2,7⟩
/-- Rotation entry 2847 in the panel certificates modulo 53. -/
def e53_2847 : Entry := ⟨((-603,-120,-504),(504,-315,-528),(-120,-720,315)),0,2,21⟩
/-- Rotation entry 2848 in the panel certificates modulo 53. -/
def e53_2848 : Entry := ⟨((-405,636,252),(420,0,675),(540,477,-336)),0,6,3⟩
/-- Rotation entry 2849 in the panel certificates modulo 53. -/
def e53_2849 : Entry := ⟨((-439,530,398),(590,530,-55),(302,-265,686)),1,2,3⟩
/-- Rotation entry 2850 in the panel certificates modulo 53. -/
def e53_2850 : Entry := ⟨((-530,583,-106),(530,530,265),(-265,-106,742)),2,5,0⟩
/-- Rotation entry 2851 in the panel certificates modulo 53. -/
def e53_2851 : Entry := ⟨((120,-765,180),(720,180,285),(-315,120,720)),0,0,15⟩
/-- Rotation entry 2852 in the panel certificates modulo 53. -/
def e53_2852 : Entry := ⟨((120,-720,315),(765,180,120),(-180,285,720)),0,0,28⟩
/-- Rotation entry 2853 in the panel certificates modulo 53. -/
def e53_2853 : Entry := ⟨((-55,590,530),(-730,170,-265),(-310,-505,530)),1,0,1⟩
/-- Rotation entry 2854 in the panel certificates modulo 53. -/
def e53_2854 : Entry := ⟨((-230,-455,610),(370,490,505),(-665,430,70)),1,0,16⟩
/-- Rotation entry 2855 in the panel certificates modulo 53. -/
def e53_2855 : Entry := ⟨((265,-170,730),(-530,-590,55),(-530,505,310)),1,0,30⟩
/-- Rotation entry 2856 in the panel certificates modulo 53. -/
def e53_2856 : Entry := ⟨((-770,55,190),(70,790,55),(-185,70,-770)),1,0,36⟩
/-- Rotation entry 2857 in the panel certificates modulo 53. -/
def e53_2857 : Entry := ⟨((-665,-230,370),(-70,-610,-505),(430,-455,490)),1,0,46⟩
/-- Rotation entry 2858 in the panel certificates modulo 53. -/
def e53_2858 : Entry := ⟨((-420,675,0),(-405,-252,-636),(-540,-336,477)),0,5,1⟩
/-- Rotation entry 2859 in the panel certificates modulo 53. -/
def e53_2859 : Entry := ⟨((-540,-477,-336),(-405,636,-252),(-420,0,675)),0,5,2⟩
/-- Rotation entry 2860 in the panel certificates modulo 53. -/
def e53_2860 : Entry := ⟨((-720,180,-285),(285,684,-288),(-180,363,684)),0,5,17⟩
/-- Rotation entry 2861 in the panel certificates modulo 53. -/
def e53_2861 : Entry := ⟨((285,288,684),(720,-285,-180),(-180,-684,363)),0,5,20⟩
/-- Rotation entry 2862 in the panel certificates modulo 53. -/
def e53_2862 : Entry := ⟨((-555,324,-468),(180,720,285),(-540,-93,576)),0,5,23⟩
/-- Rotation entry 2863 in the panel certificates modulo 53. -/
def e53_2863 : Entry := ⟨((-405,-540,-420),(540,-552,189),(-420,-189,648)),0,5,33⟩
/-- Rotation entry 2864 in the panel certificates modulo 53. -/
def e53_2864 : Entry := ⟨((-405,-180,660),(180,-768,-99),(-660,-99,-432)),0,5,34⟩
/-- Rotation entry 2865 in the panel certificates modulo 53. -/
def e53_2865 : Entry := ⟨((-675,336,-252),(420,540,-405),(0,477,636)),0,5,40⟩
/-- Rotation entry 2866 in the panel certificates modulo 53. -/
def e53_2866 : Entry := ⟨((180,-771,72),(555,180,540),(-540,-72,579)),0,5,46⟩
/-- Rotation entry 2867 in the panel certificates modulo 53. -/
def e53_2867 : Entry := ⟨((-695,-110,370),(110,674,407),(-370,407,-574)),1,5,5⟩
/-- Rotation entry 2868 in the panel certificates modulo 53. -/
def e53_2868 : Entry := ⟨((-590,-302,439),(-530,265,-530),(55,-686,-398)),1,5,14⟩
/-- Rotation entry 2869 in the panel certificates modulo 53. -/
def e53_2869 : Entry := ⟨((-610,-446,247),(455,-650,-50),(230,103,754)),4,5,9⟩
/-- Rotation entry 2870 in the panel certificates modulo 53. -/
def e53_2870 : Entry := ⟨((-505,-422,-446),(-370,670,-215),(-490,-71,622)),4,5,36⟩
/-- Rotation entry 2871 in the panel certificates modulo 53. -/
def e53_2871 : Entry := ⟨((-265,530,530),(742,265,106),(106,-530,583)),1,2,0⟩
/-- Rotation entry 2872 in the panel certificates modulo 53. -/
def e53_2872 : Entry := ⟨((-730,170,-265),(-55,590,530),(-310,-505,530)),1,0,1⟩
/-- Rotation entry 2873 in the panel certificates modulo 53. -/
def e53_2873 : Entry := ⟨((-310,-670,-295),(695,-370,110),(-230,-215,730)),1,0,7⟩
/-- Rotation entry 2874 in the panel certificates modulo 53. -/
def e53_2874 : Entry := ⟨((-310,-730,-55),(505,-170,-590),(530,-265,530)),1,0,14⟩
/-- Rotation entry 2875 in the panel certificates modulo 53. -/
def e53_2875 : Entry := ⟨((-265,-730,170),(530,-310,-505),(-530,55,-590)),1,0,29⟩
/-- Rotation entry 2876 in the panel certificates modulo 53. -/
def e53_2876 : Entry := ⟨((-425,-50,670),(-170,775,-50),(650,170,425)),1,0,37⟩
/-- Rotation entry 2877 in the panel certificates modulo 53. -/
def e53_2877 : Entry := ⟨((-730,265,-170),(310,530,-505),(-55,-530,-590)),4,0,3⟩
/-- Rotation entry 2878 in the panel certificates modulo 53. -/
def e53_2878 : Entry := ⟨((-530,-55,590),(-265,730,-170),(530,310,505)),4,0,29⟩
/-- Rotation entry 2879 in the panel certificates modulo 53. -/
def e53_2879 : Entry := ⟨((-650,170,425),(-425,50,-670),(170,775,-50)),4,0,32⟩
/-- Rotation entry 2880 in the panel certificates modulo 53. -/
def e53_2880 : Entry := ⟨((-660,-387,-216),(405,-684,-12),(180,120,-765)),0,5,5⟩
/-- Rotation entry 2881 in the panel certificates modulo 53. -/
def e53_2881 : Entry := ⟨((-720,-180,285),(-180,-363,-684),(285,-684,288)),0,5,16⟩
/-- Rotation entry 2882 in the panel certificates modulo 53. -/
def e53_2882 : Entry := ⟨((-420,648,189),(405,420,-540),(540,189,552)),0,5,32⟩
/-- Rotation entry 2883 in the panel certificates modulo 53. -/
def e53_2883 : Entry := ⟨((-285,-468,576),(720,-324,93),(180,555,540)),0,5,53⟩
/-- Rotation entry 2884 in the panel certificates modulo 53. -/
def e53_2884 : Entry := ⟨((-530,439,-398),(-265,302,686),(-530,-590,55)),1,5,30⟩
/-- Rotation entry 2885 in the panel certificates modulo 53. -/
def e53_2885 : Entry := ⟨((-730,-265,170),(-55,530,590),(310,-530,505)),1,0,2⟩
/-- Rotation entry 2886 in the panel certificates modulo 53. -/
def e53_2886 : Entry := ⟨((-720,315,-120),(336,648,-315),(-27,-336,-720)),0,1,5⟩
/-- Rotation entry 2887 in the panel certificates modulo 53. -/
def e53_2887 : Entry := ⟨((-603,-504,-120),(504,-528,-315),(-120,315,-720)),0,1,23⟩
/-- Rotation entry 2888 in the panel certificates modulo 53. -/
def e53_2888 : Entry := ⟨((-93,-324,720),(540,-555,-180),(-576,-468,-285)),0,1,40⟩
/-- Rotation entry 2889 in the panel certificates modulo 53. -/
def e53_2889 : Entry := ⟨((-675,420,0),(252,405,636),(336,540,-477)),0,2,4⟩
/-- Rotation entry 2890 in the panel certificates modulo 53. -/
def e53_2890 : Entry := ⟨((-771,-180,72),(72,-540,-579),(-180,555,-540)),0,2,33⟩
/-- Rotation entry 2891 in the panel certificates modulo 53. -/
def e53_2891 : Entry := ⟨((-72,-540,579),(-180,-555,-540),(-771,180,72)),0,2,53⟩
/-- Rotation entry 2892 in the panel certificates modulo 53. -/
def e53_2892 : Entry := ⟨((-420,648,189),(405,420,-540),(-540,-189,-552)),0,5,32⟩
/-- Rotation entry 2893 in the panel certificates modulo 53. -/
def e53_2893 : Entry := ⟨((-439,398,530),(590,-55,530),(302,686,-265)),1,1,4⟩
/-- Rotation entry 2894 in the panel certificates modulo 53. -/
def e53_2894 : Entry := ⟨((-530,530,-265),(-530,-265,530),(265,530,530)),4,0,0⟩
/-- Rotation entry 2895 in the panel certificates modulo 53. -/
def e53_2895 : Entry := ⟨((0,795,0),(636,0,-477),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 2896 in the panel certificates modulo 53. -/
def e53_2896 : Entry := ⟨((0,636,477),(0,-477,636),(795,0,0)),0,6,0⟩
/-- Rotation entry 2897 in the panel certificates modulo 53. -/
def e53_2897 : Entry := ⟨((675,0,420),(420,0,-675),(0,795,0)),0,0,2⟩
/-- Rotation entry 2898 in the panel certificates modulo 53. -/
def e53_2898 : Entry := ⟨((-180,765,-120),(-720,-120,315),(285,180,720)),0,0,7⟩
/-- Rotation entry 2899 in the panel certificates modulo 53. -/
def e53_2899 : Entry := ⟨((720,180,285),(120,-765,180),(315,-120,-720)),0,0,15⟩
/-- Rotation entry 2900 in the panel certificates modulo 53. -/
def e53_2900 : Entry := ⟨((720,-180,285),(315,120,-720),(120,765,180)),0,0,17⟩
/-- Rotation entry 2901 in the panel certificates modulo 53. -/
def e53_2901 : Entry := ⟨((120,765,-180),(-720,180,285),(315,120,720)),0,0,18⟩
/-- Rotation entry 2902 in the panel certificates modulo 53. -/
def e53_2902 : Entry := ⟨((315,720,-120),(720,-285,180),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 2903 in the panel certificates modulo 53. -/
def e53_2903 : Entry := ⟨((120,720,-315),(-765,180,120),(180,285,720)),0,0,21⟩
/-- Rotation entry 2904 in the panel certificates modulo 53. -/
def e53_2904 : Entry := ⟨((-180,720,-285),(-765,-120,180),(120,315,720)),0,0,25⟩
/-- Rotation entry 2905 in the panel certificates modulo 53. -/
def e53_2905 : Entry := ⟨((-420,540,-405),(-405,180,660),(540,555,180)),0,0,41⟩
/-- Rotation entry 2906 in the panel certificates modulo 53. -/
def e53_2906 : Entry := ⟨((-180,405,-660),(-540,420,405),(555,540,180)),0,0,48⟩
/-- Rotation entry 2907 in the panel certificates modulo 53. -/
def e53_2907 : Entry := ⟨((555,540,-180),(180,-405,-660),(-540,420,-405)),0,0,50⟩
/-- Rotation entry 2908 in the panel certificates modulo 53. -/
def e53_2908 : Entry := ⟨((-265,530,-530),(-170,-590,-505),(730,55,-310)),2,0,10⟩
/-- Rotation entry 2909 in the panel certificates modulo 53. -/
def e53_2909 : Entry := ⟨((310,730,-55),(530,-265,-530),(505,-170,590)),2,0,13⟩
/-- Rotation entry 2910 in the panel certificates modulo 53. -/
def e53_2910 : Entry := ⟨((-295,110,730),(-310,695,-230),(670,370,215)),2,0,44⟩
/-- Rotation entry 2911 in the panel certificates modulo 53. -/
def e53_2911 : Entry := ⟨((665,230,370),(-70,-610,505),(-430,455,490)),2,0,49⟩
/-- Rotation entry 2912 in the panel certificates modulo 53. -/
def e53_2912 : Entry := ⟨((-455,490,-430),(-230,370,665),(610,505,-70)),2,0,51⟩
/-- Rotation entry 2913 in the panel certificates modulo 53. -/
def e53_2913 : Entry := ⟨((70,790,-55),(770,-55,190),(185,-70,-770)),2,0,53⟩
/-- Rotation entry 2914 in the panel certificates modulo 53. -/
def e53_2914 : Entry := ⟨((-505,-70,610),(370,-665,230),(490,430,455)),2,0,35⟩
/-- Rotation entry 2915 in the panel certificates modulo 53. -/
def e53_2915 : Entry := ⟨((-50,775,170),(-670,50,-425),(-425,-170,650)),2,0,48⟩
/-- Rotation entry 2916 in the panel certificates modulo 53. -/
def e53_2916 : Entry := ⟨((610,505,-70),(-455,490,-430),(230,-370,-665)),2,0,51⟩
/-- Rotation entry 2917 in the panel certificates modulo 53. -/
def e53_2917 : Entry := ⟨((180,765,-120),(747,-204,-180),(204,72,765)),0,1,10⟩
/-- Rotation entry 2918 in the panel certificates modulo 53. -/
def e53_2918 : Entry := ⟨((336,315,-648),(-720,120,-315),(-27,720,336)),0,3,10⟩
/-- Rotation entry 2919 in the panel certificates modulo 53. -/
def e53_2919 : Entry := ⟨((684,363,180),(288,-684,285),(285,-180,-720)),0,4,10⟩
/-- Rotation entry 2920 in the panel certificates modulo 53. -/
def e53_2920 : Entry := ⟨((540,-93,576),(555,324,-468),(-180,720,285)),0,5,26⟩
/-- Rotation entry 2921 in the panel certificates modulo 53. -/
def e53_2921 : Entry := ⟨((180,285,-720),(-765,180,-120),(120,720,315)),0,0,22⟩
/-- Rotation entry 2922 in the panel certificates modulo 53. -/
def e53_2922 : Entry := ⟨((-430,665,70),(-490,-370,505),(455,230,610)),2,0,23⟩
/-- Rotation entry 2923 in the panel certificates modulo 53. -/
def e53_2923 : Entry := ⟨((-295,110,730),(310,-695,230),(670,370,215)),2,0,44⟩
/-- Rotation entry 2924 in the panel certificates modulo 53. -/
def e53_2924 : Entry := ⟨((540,555,-180),(576,-468,285),(93,-324,-720)),0,4,35⟩
/-- Rotation entry 2925 in the panel certificates modulo 53. -/
def e53_2925 : Entry := ⟨((180,660,-405),(-768,99,-180),(-99,432,660)),0,4,46⟩
/-- Rotation entry 2926 in the panel certificates modulo 53. -/
def e53_2926 : Entry := ⟨((405,-180,660),(-660,99,432),(180,768,99)),0,5,35⟩
/-- Rotation entry 2927 in the panel certificates modulo 53. -/
def e53_2927 : Entry := ⟨((555,180,540),(180,-771,72),(540,72,-579)),0,5,46⟩
/-- Rotation entry 2928 in the panel certificates modulo 53. -/
def e53_2928 : Entry := ⟨((-70,665,430),(610,-230,455),(505,370,-490)),2,0,11⟩
/-- Rotation entry 2929 in the panel certificates modulo 53. -/
def e53_2929 : Entry := ⟨((230,455,610),(665,-430,70),(-370,-490,505)),2,0,15⟩
/-- Rotation entry 2930 in the panel certificates modulo 53. -/
def e53_2930 : Entry := ⟨((530,530,265),(-310,-55,730),(-505,590,-170)),2,0,18⟩
/-- Rotation entry 2931 in the panel certificates modulo 53. -/
def e53_2931 : Entry := ⟨((-230,610,455),(-370,-505,490),(-665,70,-430)),2,0,20⟩
/-- Rotation entry 2932 in the panel certificates modulo 53. -/
def e53_2932 : Entry := ⟨((285,684,-288),(-720,180,-285),(180,-363,-684)),0,5,17⟩
/-- Rotation entry 2933 in the panel certificates modulo 53. -/
def e53_2933 : Entry := ⟨((-695,370,110),(230,215,730),(310,670,-295)),2,0,8⟩
/-- Rotation entry 2934 in the panel certificates modulo 53. -/
def e53_2934 : Entry := ⟨((295,730,110),(310,-230,695),(670,-215,-370)),2,0,43⟩
/-- Rotation entry 2935 in the panel certificates modulo 53. -/
def e53_2935 : Entry := ⟨((180,540,-555),(771,-72,180),(-72,579,540)),0,1,51⟩
/-- Rotation entry 2936 in the panel certificates modulo 53. -/
def e53_2936 : Entry := ⟨((-660,405,180),(99,-180,768),(432,660,99)),0,3,51⟩
/-- Rotation entry 2937 in the panel certificates modulo 53. -/
def e53_2937 : Entry := ⟨((-93,324,720),(576,-468,285),(-540,-555,180)),0,4,35⟩
/-- Rotation entry 2938 in the panel certificates modulo 53. -/
def e53_2938 : Entry := ⟨((295,154,722),(110,-778,121),(730,55,-310)),2,5,10⟩
/-- Rotation entry 2939 in the panel certificates modulo 53. -/
def e53_2939 : Entry := ⟨((265,-530,530),(530,-265,-530),(530,530,265)),2,0,0⟩
/-- Rotation entry 2940 in the panel certificates modulo 53. -/
def e53_2940 : Entry := ⟨((-420,405,-540),(-540,180,555),(405,660,180)),0,0,31⟩
/-- Rotation entry 2941 in the panel certificates modulo 53. -/
def e53_2941 : Entry := ⟨((-216,387,660),(-765,-120,-180),(12,-684,405)),0,1,26⟩
/-- Rotation entry 2942 in the panel certificates modulo 53. -/
def e53_2942 : Entry := ⟨((765,120,180),(204,-180,-747),(-72,765,-204)),0,3,26⟩
/-- Rotation entry 2943 in the panel certificates modulo 53. -/
def e53_2943 : Entry := ⟨((-603,504,120),(-504,-528,-315),(-120,-315,720)),0,4,26⟩
/-- Rotation entry 2944 in the panel certificates modulo 53. -/
def e53_2944 : Entry := ⟨((720,-120,315),(120,-603,-504),(-315,-504,528)),0,5,10⟩
/-- Rotation entry 2945 in the panel certificates modulo 53. -/
def e53_2945 : Entry := ⟨((350,650,295),(455,50,-650),(-550,455,-350)),2,0,12⟩
/-- Rotation entry 2946 in the panel certificates modulo 53. -/
def e53_2946 : Entry := ⟨((-230,370,665),(-455,490,-430),(-610,-505,70)),2,0,51⟩
/-- Rotation entry 2947 in the panel certificates modulo 53. -/
def e53_2947 : Entry := ⟨((-555,540,-180),(-180,72,771),(540,579,72)),0,5,43⟩
/-- Rotation entry 2948 in the panel certificates modulo 53. -/
def e53_2948 : Entry := ⟨((-684,363,-180),(285,180,-720),(288,684,285)),0,1,8⟩
/-- Rotation entry 2949 in the panel certificates modulo 53. -/
def e53_2949 : Entry := ⟨((-336,315,648),(-27,-720,336),(-720,-120,-315)),0,3,8⟩
/-- Rotation entry 2950 in the panel certificates modulo 53. -/
def e53_2950 : Entry := ⟨((99,768,180),(660,-180,405),(432,99,-660)),0,4,52⟩
/-- Rotation entry 2951 in the panel certificates modulo 53. -/
def e53_2951 : Entry := ⟨((-285,468,-576),(-720,-324,93),(-180,555,540)),0,5,52⟩
/-- Rotation entry 2952 in the panel certificates modulo 53. -/
def e53_2952 : Entry := ⟨((583,106,530),(106,742,-265),(-530,265,530)),2,4,0⟩
/-- Rotation entry 2953 in the panel certificates modulo 53. -/
def e53_2953 : Entry := ⟨((-265,-106,742),(-530,-530,-265),(530,-583,106)),2,5,0⟩
/-- Rotation entry 2954 in the panel certificates modulo 53. -/
def e53_2954 : Entry := ⟨((0,420,675),(-795,0,0),(0,-675,420)),0,0,30⟩
/-- Rotation entry 2955 in the panel certificates modulo 53. -/
def e53_2955 : Entry := ⟨((295,670,-310),(110,-370,-695),(-730,215,-230)),2,0,16⟩
/-- Rotation entry 2956 in the panel certificates modulo 53. -/
def e53_2956 : Entry := ⟨((-490,455,430),(-370,230,-665),(-505,-610,70)),2,0,39⟩
/-- Rotation entry 2957 in the panel certificates modulo 53. -/
def e53_2957 : Entry := ⟨((-50,670,425),(-775,50,-170),(-170,-425,650)),2,0,41⟩
/-- Rotation entry 2958 in the panel certificates modulo 53. -/
def e53_2958 : Entry := ⟨((-55,-70,790),(770,185,70),(-190,770,55)),2,0,42⟩
/-- Rotation entry 2959 in the panel certificates modulo 53. -/
def e53_2959 : Entry := ⟨((110,-295,730),(-370,-670,-215),(-695,310,230)),2,0,52⟩
/-- Rotation entry 2960 in the panel certificates modulo 53. -/
def e53_2960 : Entry := ⟨((315,720,-120),(504,-120,603),(-528,315,504)),0,3,19⟩
/-- Rotation entry 2961 in the panel certificates modulo 53. -/
def e53_2961 : Entry := ⟨((-72,180,771),(-579,-540,72),(540,-555,180)),0,3,34⟩
/-- Rotation entry 2962 in the panel certificates modulo 53. -/
def e53_2962 : Entry := ⟨((-432,660,-99),(-660,-405,180),(99,180,768)),0,3,37⟩
/-- Rotation entry 2963 in the panel certificates modulo 53. -/
def e53_2963 : Entry := ⟨((180,405,660),(-99,-660,432),(768,-180,-99)),0,3,43⟩
/-- Rotation entry 2964 in the panel certificates modulo 53. -/
def e53_2964 : Entry := ⟨((574,505,218),(265,-530,530),(482,-310,-551)),2,3,10⟩
/-- Rotation entry 2965 in the panel certificates modulo 53. -/
def e53_2965 : Entry := ⟨((106,265,742),(-530,-530,265),(583,-530,106)),1,3,0⟩
/-- Rotation entry 2966 in the panel certificates modulo 53. -/
def e53_2966 : Entry := ⟨((370,490,505),(665,-430,-70),(-230,-455,610)),1,0,16⟩
/-- Rotation entry 2967 in the panel certificates modulo 53. -/
def e53_2967 : Entry := ⟨((-295,350,650),(-650,-455,-50),(-350,550,-455)),1,0,22⟩
/-- Rotation entry 2968 in the panel certificates modulo 53. -/
def e53_2968 : Entry := ⟨((-295,650,350),(-650,-50,-455),(-350,-455,550)),1,0,25⟩
/-- Rotation entry 2969 in the panel certificates modulo 53. -/
def e53_2969 : Entry := ⟨((120,180,765),(-387,-660,216),(-684,405,12)),0,3,14⟩
/-- Rotation entry 2970 in the panel certificates modulo 53. -/
def e53_2970 : Entry := ⟨((-315,-120,720),(648,315,336),(-336,720,-27)),0,3,17⟩
/-- Rotation entry 2971 in the panel certificates modulo 53. -/
def e53_2971 : Entry := ⟨((216,660,387),(12,-405,684),(765,-180,-120)),0,3,21⟩
/-- Rotation entry 2972 in the panel certificates modulo 53. -/
def e53_2972 : Entry := ⟨((70,55,790),(-770,190,55),(185,770,-70)),1,0,54⟩
/-- Rotation entry 2973 in the panel certificates modulo 53. -/
def e53_2973 : Entry := ⟨((216,660,387),(-12,405,-684),(765,-180,-120)),0,3,21⟩
/-- Rotation entry 2974 in the panel certificates modulo 53. -/
def e53_2974 : Entry := ⟨((110,695,-370),(730,-230,-215),(295,310,670)),1,0,13⟩
/-- Rotation entry 2975 in the panel certificates modulo 53. -/
def e53_2975 : Entry := ⟨((675,420,0),(-336,540,-477),(-252,405,636)),0,3,1⟩
/-- Rotation entry 2976 in the panel certificates modulo 53. -/
def e53_2976 : Entry := ⟨((-315,120,720),(-648,315,-336),(336,720,27)),0,3,15⟩
/-- Rotation entry 2977 in the panel certificates modulo 53. -/
def e53_2977 : Entry := ⟨((-610,230,455),(505,370,490),(70,-665,430)),1,0,12⟩
/-- Rotation entry 2978 in the panel certificates modulo 53. -/
def e53_2978 : Entry := ⟨((350,455,-550),(650,50,455),(-295,650,350)),1,0,25⟩
/-- Rotation entry 2979 in the panel certificates modulo 53. -/
def e53_2979 : Entry := ⟨((-790,-55,-70),(70,-770,-185),(-55,-190,770)),1,0,43⟩
/-- Rotation entry 2980 in the panel certificates modulo 53. -/
def e53_2980 : Entry := ⟨((-505,310,530),(590,55,530),(170,730,-265)),3,0,1⟩
/-- Rotation entry 2981 in the panel certificates modulo 53. -/
def e53_2981 : Entry := ⟨((-730,265,170),(-310,-530,-505),(-55,-530,590)),3,0,2⟩
/-- Rotation entry 2982 in the panel certificates modulo 53. -/
def e53_2982 : Entry := ⟨((-505,370,-490),(-70,-665,-430),(-610,-230,455)),3,0,6⟩
/-- Rotation entry 2983 in the panel certificates modulo 53. -/
def e53_2983 : Entry := ⟨((-650,350,295),(-455,-550,-350),(-50,455,-650)),3,0,14⟩
/-- Rotation entry 2984 in the panel certificates modulo 53. -/
def e53_2984 : Entry := ⟨((-50,650,-455),(455,-350,-550),(-650,-295,-350)),3,0,16⟩
/-- Rotation entry 2985 in the panel certificates modulo 53. -/
def e53_2985 : Entry := ⟨((-730,-215,230),(110,370,695),(-295,670,-310)),3,0,17⟩
/-- Rotation entry 2986 in the panel certificates modulo 53. -/
def e53_2986 : Entry := ⟨((-55,730,-310),(-530,-265,-530),(-590,170,505)),3,0,22⟩
/-- Rotation entry 2987 in the panel certificates modulo 53. -/
def e53_2987 : Entry := ⟨((-490,430,455),(-370,-665,230),(-505,70,-610)),3,0,34⟩
/-- Rotation entry 2988 in the panel certificates modulo 53. -/
def e53_2988 : Entry := ⟨((-55,790,-70),(770,70,185),(-190,55,770)),3,0,35⟩
/-- Rotation entry 2989 in the panel certificates modulo 53. -/
def e53_2989 : Entry := ⟨((-70,505,-610),(430,-490,-455),(665,370,230)),3,0,43⟩
/-- Rotation entry 2990 in the panel certificates modulo 53. -/
def e53_2990 : Entry := ⟨((-70,610,-505),(665,-230,-370),(-430,-455,-490)),3,0,44⟩
/-- Rotation entry 2991 in the panel certificates modulo 53. -/
def e53_2991 : Entry := ⟨((315,120,720),(-528,-504,315),(-504,603,120)),0,1,18⟩
/-- Rotation entry 2992 in the panel certificates modulo 53. -/
def e53_2992 : Entry := ⟨((-765,180,120),(-72,204,-765),(204,747,180)),0,1,21⟩
/-- Rotation entry 2993 in the panel certificates modulo 53. -/
def e53_2993 : Entry := ⟨((-12,405,-684),(216,660,387),(-765,180,120)),0,3,21⟩
/-- Rotation entry 2994 in the panel certificates modulo 53. -/
def e53_2994 : Entry := ⟨((-742,169,230),(-265,-170,-730),(-106,-758,215)),3,1,29⟩
/-- Rotation entry 2995 in the panel certificates modulo 53. -/
def e53_2995 : Entry := ⟨((106,530,-583),(-265,-530,-530),(-742,265,106)),4,3,0⟩
/-- Rotation entry 2996 in the panel certificates modulo 53. -/
def e53_2996 : Entry := ⟨((-695,110,-370),(310,-295,-670),(230,730,-215)),4,0,12⟩
/-- Rotation entry 2997 in the panel certificates modulo 53. -/
def e53_2997 : Entry := ⟨((-650,350,-295),(-455,-550,350),(50,-455,-650)),4,0,13⟩
/-- Rotation entry 2998 in the panel certificates modulo 53. -/
def e53_2998 : Entry := ⟨((-457,226,610),(-274,-743,70),(590,-170,505)),4,4,21⟩
/-- Rotation entry 2999 in the panel certificates modulo 53. -/
def e53_2999 : Entry := ⟨((-55,530,590),(-730,-265,170),(310,-530,505)),1,0,2⟩
/-- Rotation entry 3000 in the panel certificates modulo 53. -/
def e53_3000 : Entry := ⟨((-590,505,-170),(-530,-530,265),(-55,-310,-730)),1,0,26⟩
/-- Rotation entry 3001 in the panel certificates modulo 53. -/
def e53_3001 : Entry := ⟨((-288,-285,684),(684,180,363),(-285,720,180)),0,3,12⟩
/-- Rotation entry 3002 in the panel certificates modulo 53. -/
def e53_3002 : Entry := ⟨((-215,670,370),(722,50,329),(-254,-425,622)),1,3,34⟩
/-- Rotation entry 3003 in the panel certificates modulo 53. -/
def e53_3003 : Entry := ⟨((134,455,638),(695,230,-310),(362,-610,359)),1,3,51⟩
/-- Rotation entry 3004 in the panel certificates modulo 53. -/
def e53_3004 : Entry := ⟨((636,0,-477),(0,795,0),(477,0,636)),0,2,0⟩
/-- Rotation entry 3005 in the panel certificates modulo 53. -/
def e53_3005 : Entry := ⟨((180,765,-120),(-285,180,720),(720,-120,315)),0,0,10⟩
/-- Rotation entry 3006 in the panel certificates modulo 53. -/
def e53_3006 : Entry := ⟨((420,540,405),(-540,555,-180),(-405,-180,660)),0,0,34⟩
/-- Rotation entry 3007 in the panel certificates modulo 53. -/
def e53_3007 : Entry := ⟨((405,-660,180),(540,180,-555),(420,405,540)),0,0,39⟩
/-- Rotation entry 3008 in the panel certificates modulo 53. -/
def e53_3008 : Entry := ⟨((610,-70,505),(-455,-430,490),(230,-665,-370)),3,0,33⟩
/-- Rotation entry 3009 in the panel certificates modulo 53. -/
def e53_3009 : Entry := ⟨((665,370,230),(-70,505,-610),(-430,490,455)),3,0,43⟩
/-- Rotation entry 3010 in the panel certificates modulo 53. -/
def e53_3010 : Entry := ⟨((670,425,-50),(-425,650,-170),(-50,170,775)),3,0,46⟩
/-- Rotation entry 3011 in the panel certificates modulo 53. -/
def e53_3011 : Entry := ⟨((180,-120,765),(747,-180,-204),(204,765,72)),0,2,12⟩
/-- Rotation entry 3012 in the panel certificates modulo 53. -/
def e53_3012 : Entry := ⟨((-12,-405,684),(-765,-180,-120),(216,-660,-387)),0,2,28⟩
/-- Rotation entry 3013 in the panel certificates modulo 53. -/
def e53_3013 : Entry := ⟨((336,-648,315),(-720,-315,120),(-27,336,720)),0,4,12⟩
/-- Rotation entry 3014 in the panel certificates modulo 53. -/
def e53_3014 : Entry := ⟨((720,315,-120),(120,-504,-603),(-315,528,-504)),0,6,12⟩
/-- Rotation entry 3015 in the panel certificates modulo 53. -/
def e53_3015 : Entry := ⟨((660,180,405),(405,-540,-420),(180,555,-540)),0,0,36⟩
/-- Rotation entry 3016 in the panel certificates modulo 53. -/
def e53_3016 : Entry := ⟨((55,-70,790),(-770,185,70),(-190,-770,-55)),3,0,39⟩
/-- Rotation entry 3017 in the panel certificates modulo 53. -/
def e53_3017 : Entry := ⟨((-555,-180,540),(-180,771,72),(540,72,579)),0,6,49⟩
/-- Rotation entry 3018 in the panel certificates modulo 53. -/
def e53_3018 : Entry := ⟨((-295,730,110),(-310,-230,695),(670,215,370)),3,0,50⟩
/-- Rotation entry 3019 in the panel certificates modulo 53. -/
def e53_3019 : Entry := ⟨((310,-55,730),(530,-530,-265),(505,590,-170)),3,0,15⟩
/-- Rotation entry 3020 in the panel certificates modulo 53. -/
def e53_3020 : Entry := ⟨((295,-310,670),(110,-695,-370),(-730,-230,215)),3,0,19⟩
/-- Rotation entry 3021 in the panel certificates modulo 53. -/
def e53_3021 : Entry := ⟨((110,730,-295),(-370,-215,-670),(-695,230,310)),3,0,37⟩
/-- Rotation entry 3022 in the panel certificates modulo 53. -/
def e53_3022 : Entry := ⟨((-336,648,315),(-27,336,-720),(-720,-315,-120)),0,4,11⟩
/-- Rotation entry 3023 in the panel certificates modulo 53. -/
def e53_3023 : Entry := ⟨((315,-120,720),(504,603,-120),(-528,504,315)),0,4,16⟩
/-- Rotation entry 3024 in the panel certificates modulo 53. -/
def e53_3024 : Entry := ⟨((-72,771,180),(-579,72,-540),(540,180,-555)),0,4,39⟩
/-- Rotation entry 3025 in the panel certificates modulo 53. -/
def e53_3025 : Entry := ⟨((574,218,505),(265,530,-530),(482,-551,-310)),3,4,12⟩
/-- Rotation entry 3026 in the panel certificates modulo 53. -/
def e53_3026 : Entry := ⟨((288,285,684),(285,-720,180),(-684,-180,363)),0,2,11⟩
/-- Rotation entry 3027 in the panel certificates modulo 53. -/
def e53_3027 : Entry := ⟨((-216,660,387),(-765,-180,-120),(12,405,-684)),0,2,28⟩
/-- Rotation entry 3028 in the panel certificates modulo 53. -/
def e53_3028 : Entry := ⟨((-285,-576,468),(-720,93,-324),(-180,540,555)),0,6,37⟩
/-- Rotation entry 3029 in the panel certificates modulo 53. -/
def e53_3029 : Entry := ⟨((295,722,154),(110,121,-778),(730,-310,55)),3,6,12⟩
/-- Rotation entry 3030 in the panel certificates modulo 53. -/
def e53_3030 : Entry := ⟨((-265,-530,530),(-170,-505,-590),(730,-310,55)),3,0,12⟩
/-- Rotation entry 3031 in the panel certificates modulo 53. -/
def e53_3031 : Entry := ⟨((-455,-430,490),(-230,665,370),(610,-70,505)),3,0,33⟩
/-- Rotation entry 3032 in the panel certificates modulo 53. -/
def e53_3032 : Entry := ⟨((-70,430,665),(610,455,-230),(505,-490,370)),3,0,8⟩
/-- Rotation entry 3033 in the panel certificates modulo 53. -/
def e53_3033 : Entry := ⟨((490,-505,370),(-455,-610,-230),(430,-70,-665)),3,0,21⟩
/-- Rotation entry 3034 in the panel certificates modulo 53. -/
def e53_3034 : Entry := ⟨((70,770,-185),(-790,55,-70),(-55,190,770)),3,0,48⟩
/-- Rotation entry 3035 in the panel certificates modulo 53. -/
def e53_3035 : Entry := ⟨((-295,730,110),(310,230,-695),(670,215,370)),3,0,50⟩
/-- Rotation entry 3036 in the panel certificates modulo 53. -/
def e53_3036 : Entry := ⟨((405,660,-180),(-660,432,99),(180,99,768)),0,6,42⟩
/-- Rotation entry 3037 in the panel certificates modulo 53. -/
def e53_3037 : Entry := ⟨((-405,-420,540),(-660,405,-180),(-180,-540,-555)),0,0,32⟩
/-- Rotation entry 3038 in the panel certificates modulo 53. -/
def e53_3038 : Entry := ⟨((-477,0,636),(336,-675,252),(540,420,405)),0,3,45⟩
/-- Rotation entry 3039 in the panel certificates modulo 53. -/
def e53_3039 : Entry := ⟨((555,540,180),(180,72,-771),(540,-579,72)),0,6,48⟩
/-- Rotation entry 3040 in the panel certificates modulo 53. -/
def e53_3040 : Entry := ⟨((-695,110,370),(230,730,215),(310,-295,670)),3,0,11⟩
/-- Rotation entry 3041 in the panel certificates modulo 53. -/
def e53_3041 : Entry := ⟨((370,-505,490),(-665,-70,430),(230,610,455)),3,0,13⟩
/-- Rotation entry 3042 in the panel certificates modulo 53. -/
def e53_3042 : Entry := ⟨((530,265,530),(-310,730,-55),(-505,-170,590)),3,0,20⟩
/-- Rotation entry 3043 in the panel certificates modulo 53. -/
def e53_3043 : Entry := ⟨((180,-555,540),(771,180,-72),(-72,540,579)),0,2,33⟩
/-- Rotation entry 3044 in the panel certificates modulo 53. -/
def e53_3044 : Entry := ⟨((-660,180,405),(-387,120,-684),(-216,-765,-12)),0,3,33⟩
/-- Rotation entry 3045 in the panel certificates modulo 53. -/
def e53_3045 : Entry := ⟨((-660,180,405),(99,768,-180),(432,99,660)),0,4,33⟩
/-- Rotation entry 3046 in the panel certificates modulo 53. -/
def e53_3046 : Entry := ⟨((-230,455,610),(-370,490,-505),(-665,-430,70)),3,0,18⟩
/-- Rotation entry 3047 in the panel certificates modulo 53. -/
def e53_3047 : Entry := ⟨((120,180,765),(684,-405,-12),(387,660,-216)),0,3,14⟩
/-- Rotation entry 3048 in the panel certificates modulo 53. -/
def e53_3048 : Entry := ⟨((285,-288,684),(-720,-285,180),(180,-684,-363)),0,6,14⟩
/-- Rotation entry 3049 in the panel certificates modulo 53. -/
def e53_3049 : Entry := ⟨((310,295,670),(695,110,-370),(-230,730,-215)),1,0,5⟩
/-- Rotation entry 3050 in the panel certificates modulo 53. -/
def e53_3050 : Entry := ⟨((110,-370,695),(730,-215,-230),(295,670,310)),1,0,15⟩
/-- Rotation entry 3051 in the panel certificates modulo 53. -/
def e53_3051 : Entry := ⟨((370,505,490),(665,-70,-430),(-230,610,-455)),1,0,19⟩
/-- Rotation entry 3052 in the panel certificates modulo 53. -/
def e53_3052 : Entry := ⟨((50,455,650),(455,-550,350),(650,350,-295)),1,0,20⟩
/-- Rotation entry 3053 in the panel certificates modulo 53. -/
def e53_3053 : Entry := ⟨((70,790,55),(-770,55,190),(185,-70,770)),1,0,36⟩
/-- Rotation entry 3054 in the panel certificates modulo 53. -/
def e53_3054 : Entry := ⟨((-55,770,-190),(-790,-70,-55),(-70,185,770)),1,0,49⟩
/-- Rotation entry 3055 in the panel certificates modulo 53. -/
def e53_3055 : Entry := ⟨((675,0,420),(-336,-477,540),(-252,636,405)),0,4,2⟩
/-- Rotation entry 3056 in the panel certificates modulo 53. -/
def e53_3056 : Entry := ⟨((-315,720,120),(-648,-336,315),(336,27,720)),0,4,13⟩
/-- Rotation entry 3057 in the panel certificates modulo 53. -/
def e53_3057 : Entry := ⟨((-315,720,-120),(648,336,315),(-336,-27,720)),0,4,14⟩
/-- Rotation entry 3058 in the panel certificates modulo 53. -/
def e53_3058 : Entry := ⟨((120,765,180),(-387,216,-660),(-684,12,405)),0,4,17⟩
/-- Rotation entry 3059 in the panel certificates modulo 53. -/
def e53_3059 : Entry := ⟨((579,-72,540),(-72,771,180),(-540,-180,555)),0,4,39⟩
/-- Rotation entry 3060 in the panel certificates modulo 53. -/
def e53_3060 : Entry := ⟨((216,387,660),(12,684,-405),(765,-120,-180)),0,4,23⟩
/-- Rotation entry 3061 in the panel certificates modulo 53. -/
def e53_3061 : Entry := ⟨((-670,50,425),(50,-775,170),(-425,-170,-650)),1,0,50⟩
/-- Rotation entry 3062 in the panel certificates modulo 53. -/
def e53_3062 : Entry := ⟨((-55,590,530),(-730,170,-265),(310,505,-530)),1,0,1⟩
/-- Rotation entry 3063 in the panel certificates modulo 53. -/
def e53_3063 : Entry := ⟨((-590,-170,505),(-530,265,-530),(-55,-730,-310)),1,0,28⟩
/-- Rotation entry 3064 in the panel certificates modulo 53. -/
def e53_3064 : Entry := ⟨((-288,684,-285),(684,363,180),(-285,180,720)),0,4,10⟩
/-- Rotation entry 3065 in the panel certificates modulo 53. -/
def e53_3065 : Entry := ⟨((134,638,455),(695,-310,230),(362,359,-610)),1,4,33⟩
/-- Rotation entry 3066 in the panel certificates modulo 53. -/
def e53_3066 : Entry := ⟨((-215,370,670),(722,329,50),(-254,622,-425)),1,4,39⟩
/-- Rotation entry 3067 in the panel certificates modulo 53. -/
def e53_3067 : Entry := ⟨((-610,455,230),(505,490,370),(70,430,-665)),1,0,10⟩
/-- Rotation entry 3068 in the panel certificates modulo 53. -/
def e53_3068 : Entry := ⟨((350,-550,455),(650,455,50),(-295,350,650)),1,0,22⟩
/-- Rotation entry 3069 in the panel certificates modulo 53. -/
def e53_3069 : Entry := ⟨((-790,-70,-55),(70,-185,-770),(-55,770,-190)),1,0,49⟩
/-- Rotation entry 3070 in the panel certificates modulo 53. -/
def e53_3070 : Entry := ⟨((-730,170,265),(-310,-505,-530),(-55,590,-530)),2,0,1⟩
/-- Rotation entry 3071 in the panel certificates modulo 53. -/
def e53_3071 : Entry := ⟨((-505,530,310),(590,530,55),(170,-265,730)),2,0,2⟩
/-- Rotation entry 3072 in the panel certificates modulo 53. -/
def e53_3072 : Entry := ⟨((-505,-490,370),(-70,-430,-665),(-610,455,-230)),2,0,9⟩
/-- Rotation entry 3073 in the panel certificates modulo 53. -/
def e53_3073 : Entry := ⟨((110,695,370),(-730,230,-215),(-295,-310,670)),2,0,14⟩
/-- Rotation entry 3074 in the panel certificates modulo 53. -/
def e53_3074 : Entry := ⟨((-650,295,350),(-455,-350,-550),(-50,-650,455)),2,0,17⟩
/-- Rotation entry 3075 in the panel certificates modulo 53. -/
def e53_3075 : Entry := ⟨((-50,-455,650),(455,-550,-350),(-650,-350,-295)),2,0,19⟩
/-- Rotation entry 3076 in the panel certificates modulo 53. -/
def e53_3076 : Entry := ⟨((-370,695,-110),(-215,-230,-730),(-670,-310,295)),2,0,22⟩
/-- Rotation entry 3077 in the panel certificates modulo 53. -/
def e53_3077 : Entry := ⟨((-55,-310,730),(-530,-530,-265),(-590,505,170)),2,0,25⟩
/-- Rotation entry 3078 in the panel certificates modulo 53. -/
def e53_3078 : Entry := ⟨((-790,-70,55),(55,-770,-190),(70,-185,770)),2,0,46⟩
/-- Rotation entry 3079 in the panel certificates modulo 53. -/
def e53_3079 : Entry := ⟨((-70,-610,505),(430,-455,-490),(665,230,370)),2,0,49⟩
/-- Rotation entry 3080 in the panel certificates modulo 53. -/
def e53_3080 : Entry := ⟨((315,720,120),(-528,315,-504),(-504,120,603)),0,2,20⟩
/-- Rotation entry 3081 in the panel certificates modulo 53. -/
def e53_3081 : Entry := ⟨((-765,120,180),(-72,-765,204),(204,180,747)),0,2,23⟩
/-- Rotation entry 3082 in the panel certificates modulo 53. -/
def e53_3082 : Entry := ⟨((-660,-180,-405),(216,-765,-12),(-387,-120,684)),0,2,36⟩
/-- Rotation entry 3083 in the panel certificates modulo 53. -/
def e53_3083 : Entry := ⟨((-742,230,169),(-265,-730,-170),(-106,215,-758)),2,2,30⟩
/-- Rotation entry 3084 in the panel certificates modulo 53. -/
def e53_3084 : Entry := ⟨((106,-583,530),(-265,-530,-530),(-742,106,265)),4,4,0⟩
/-- Rotation entry 3085 in the panel certificates modulo 53. -/
def e53_3085 : Entry := ⟨((-695,-370,110),(310,-670,-295),(230,-215,730)),4,0,10⟩
/-- Rotation entry 3086 in the panel certificates modulo 53. -/
def e53_3086 : Entry := ⟨((-650,-295,350),(-455,350,-550),(50,-650,-455)),4,0,15⟩
/-- Rotation entry 3087 in the panel certificates modulo 53. -/
def e53_3087 : Entry := ⟨((110,-695,370),(-407,-370,-574),(-674,110,407)),4,3,20⟩
/-- Rotation entry 3088 in the panel certificates modulo 53. -/
def e53_3088 : Entry := ⟨((-457,610,226),(-274,70,-743),(590,505,-170)),4,3,23⟩
/-- Rotation entry 3089 in the panel certificates modulo 53. -/
def e53_3089 : Entry := ⟨((-636,-477,0),(0,0,-795),(477,-636,0)),0,4,0⟩
/-- Rotation entry 3090 in the panel certificates modulo 53. -/
def e53_3090 : Entry := ⟨((-265,-530,-530),(106,530,-583),(742,-265,-106)),4,3,0⟩
/-- Rotation entry 3091 in the panel certificates modulo 53. -/
def e53_3091 : Entry := ⟨((180,-285,720),(-540,-576,-93),(555,-468,-324)),0,5,27⟩
/-- Rotation entry 3092 in the panel certificates modulo 53. -/
def e53_3092 : Entry := ⟨((420,-405,-540),(-540,180,-555),(405,660,-180)),0,0,42⟩
/-- Rotation entry 3093 in the panel certificates modulo 53. -/
def e53_3093 : Entry := ⟨((110,-370,-695),(295,670,-310),(730,-215,230)),2,0,16⟩
/-- Rotation entry 3094 in the panel certificates modulo 53. -/
def e53_3094 : Entry := ⟨((455,-550,-350),(-50,-455,650),(650,350,295)),2,0,19⟩
/-- Rotation entry 3095 in the panel certificates modulo 53. -/
def e53_3095 : Entry := ⟨((-215,-230,-730),(-370,695,-110),(670,310,-295)),2,0,22⟩
/-- Rotation entry 3096 in the panel certificates modulo 53. -/
def e53_3096 : Entry := ⟨((590,-505,-170),(530,530,265),(-55,-310,730)),2,0,25⟩
/-- Rotation entry 3097 in the panel certificates modulo 53. -/
def e53_3097 : Entry := ⟨((530,-505,310),(-530,-590,-55),(265,-170,-730)),2,0,29⟩
/-- Rotation entry 3098 in the panel certificates modulo 53. -/
def e53_3098 : Entry := ⟨((530,-55,-590),(-530,310,-505),(-265,-730,-170)),2,0,30⟩
/-- Rotation entry 3099 in the panel certificates modulo 53. -/
def e53_3099 : Entry := ⟨((-55,-790,70),(-190,-55,-770),(770,-70,-185)),2,0,34⟩
/-- Rotation entry 3100 in the panel certificates modulo 53. -/
def e53_3100 : Entry := ⟨((790,55,-70),(55,190,770),(70,-770,185)),2,0,45⟩
/-- Rotation entry 3101 in the panel certificates modulo 53. -/
def e53_3101 : Entry := ⟨((55,-770,-190),(-790,-70,55),(-70,185,-770)),2,0,46⟩
/-- Rotation entry 3102 in the panel certificates modulo 53. -/
def e53_3102 : Entry := ⟨((-370,-670,-215),(110,-295,730),(695,-310,-230)),2,0,52⟩
/-- Rotation entry 3103 in the panel certificates modulo 53. -/
def e53_3103 : Entry := ⟨((455,-350,-550),(-50,650,-455),(650,295,350)),3,0,16⟩
/-- Rotation entry 3104 in the panel certificates modulo 53. -/
def e53_3104 : Entry := ⟨((110,-695,-370),(295,-310,670),(730,230,-215)),3,0,19⟩
/-- Rotation entry 3105 in the panel certificates modulo 53. -/
def e53_3105 : Entry := ⟨((-530,-265,-530),(-55,730,-310),(590,-170,-505)),3,0,22⟩
/-- Rotation entry 3106 in the panel certificates modulo 53. -/
def e53_3106 : Entry := ⟨((-55,310,-730),(590,505,170),(530,-530,-265)),3,0,24⟩
/-- Rotation entry 3107 in the panel certificates modulo 53. -/
def e53_3107 : Entry := ⟨((-215,-730,-230),(-370,-110,695),(670,-295,310)),3,0,25⟩
/-- Rotation entry 3108 in the panel certificates modulo 53. -/
def e53_3108 : Entry := ⟨((530,-590,-55),(-530,-505,310),(-265,-170,-730)),3,0,29⟩
/-- Rotation entry 3109 in the panel certificates modulo 53. -/
def e53_3109 : Entry := ⟨((530,310,-505),(-530,-55,-590),(265,-730,-170)),3,0,30⟩
/-- Rotation entry 3110 in the panel certificates modulo 53. -/
def e53_3110 : Entry := ⟨((-370,-215,-670),(110,730,-295),(695,-230,-310)),3,0,37⟩
/-- Rotation entry 3111 in the panel certificates modulo 53. -/
def e53_3111 : Entry := ⟨((-55,70,-790),(-190,-770,-55),(770,-185,-70)),3,0,39⟩
/-- Rotation entry 3112 in the panel certificates modulo 53. -/
def e53_3112 : Entry := ⟨((70,185,-770),(55,770,190),(790,-70,55)),3,0,47⟩
/-- Rotation entry 3113 in the panel certificates modulo 53. -/
def e53_3113 : Entry := ⟨((55,-190,-770),(-790,55,-70),(-70,-770,185)),3,0,48⟩
/-- Rotation entry 3114 in the panel certificates modulo 53. -/
def e53_3114 : Entry := ⟨((610,-505,70),(-455,-490,430),(-230,-370,-665)),3,0,54⟩
/-- Rotation entry 3115 in the panel certificates modulo 53. -/
def e53_3115 : Entry := ⟨((-405,-252,-636),(-420,675,0),(540,336,-477)),0,5,1⟩
/-- Rotation entry 3116 in the panel certificates modulo 53. -/
def e53_3116 : Entry := ⟨((765,-204,-72),(180,747,-204),(120,180,765)),0,5,14⟩
/-- Rotation entry 3117 in the panel certificates modulo 53. -/
def e53_3117 : Entry := ⟨((180,-363,-684),(-720,180,-285),(285,684,-288)),0,5,17⟩
/-- Rotation entry 3118 in the panel certificates modulo 53. -/
def e53_3118 : Entry := ⟨((-120,-720,315),(-720,-27,-336),(315,-336,-648)),0,5,21⟩
/-- Rotation entry 3119 in the panel certificates modulo 53. -/
def e53_3119 : Entry := ⟨((540,-189,-552),(-405,420,-540),(-420,-648,-189)),0,5,37⟩
/-- Rotation entry 3120 in the panel certificates modulo 53. -/
def e53_3120 : Entry := ⟨((675,-252,-336),(0,-636,477),(420,405,540)),0,5,39⟩
/-- Rotation entry 3121 in the panel certificates modulo 53. -/
def e53_3121 : Entry := ⟨((120,-684,-387),(-180,-405,660),(-765,-12,-216)),0,5,45⟩
/-- Rotation entry 3122 in the panel certificates modulo 53. -/
def e53_3122 : Entry := ⟨((-405,-636,-252),(-420,0,675),(540,-477,336)),0,6,2⟩
/-- Rotation entry 3123 in the panel certificates modulo 53. -/
def e53_3123 : Entry := ⟨((540,-552,-189),(-405,-540,420),(-420,-189,-648)),0,6,52⟩
/-- Rotation entry 3124 in the panel certificates modulo 53. -/
def e53_3124 : Entry := ⟨((670,295,-310),(425,-526,418),(-50,-518,-601)),2,6,24⟩
/-- Rotation entry 3125 in the panel certificates modulo 53. -/
def e53_3125 : Entry := ⟨((670,-310,295),(425,418,-526),(-50,-601,-518)),3,5,27⟩
/-- Rotation entry 3126 in the panel certificates modulo 53. -/
def e53_3126 : Entry := ⟨((-295,670,310),(-518,50,-601),(526,425,-418)),4,3,18⟩
/-- Rotation entry 3127 in the panel certificates modulo 53. -/
def e53_3127 : Entry := ⟨((-650,-50,-455),(-295,650,350),(350,455,-550)),1,0,25⟩
/-- Rotation entry 3128 in the panel certificates modulo 53. -/
def e53_3128 : Entry := ⟨((-747,-180,204),(204,-765,72),(180,120,765)),0,2,6⟩
/-- Rotation entry 3129 in the panel certificates modulo 53. -/
def e53_3129 : Entry := ⟨((-230,310,-695),(266,713,230),(-713,166,310)),1,1,34⟩
/-- Rotation entry 3130 in the panel certificates modulo 53. -/
def e53_3130 : Entry := ⟨((-391,362,590),(238,-566,505),(-650,-425,-170)),1,1,52⟩
/-- Rotation entry 3131 in the panel certificates modulo 53. -/
def e53_3131 : Entry := ⟨((-391,590,362),(238,505,-566),(-650,-170,-425)),1,2,37⟩
/-- Rotation entry 3132 in the panel certificates modulo 53. -/
def e53_3132 : Entry := ⟨((-190,55,-770),(770,70,-185),(-55,790,70)),4,0,41⟩
/-- Rotation entry 3133 in the panel certificates modulo 53. -/
def e53_3133 : Entry := ⟨((-747,-204,-180),(180,-765,120),(-204,72,765)),0,4,7⟩
/-- Rotation entry 3134 in the panel certificates modulo 53. -/
def e53_3134 : Entry := ⟨((-180,540,-555),(72,579,540),(-771,-72,180)),0,4,54⟩
/-- Rotation entry 3135 in the panel certificates modulo 53. -/
def e53_3135 : Entry := ⟨((-720,27,-336),(-315,-336,648),(120,-720,-315)),0,6,27⟩
/-- Rotation entry 3136 in the panel certificates modulo 53. -/
def e53_3136 : Entry := ⟨((-420,540,405),(675,336,252),(0,477,-636)),0,6,35⟩
/-- Rotation entry 3137 in the panel certificates modulo 53. -/
def e53_3137 : Entry := ⟨((-670,310,295),(394,233,650),(167,694,-350)),4,4,28⟩
/-- Rotation entry 3138 in the panel certificates modulo 53. -/
def e53_3138 : Entry := ⟨((-790,70,55),(-86,-727,-310),(-23,314,-730)),4,4,44⟩
/-- Rotation entry 3139 in the panel certificates modulo 53. -/
def e53_3139 : Entry := ⟨((-70,505,610),(-55,-614,502),(-790,-2,-89)),4,6,45⟩
/-- Rotation entry 3140 in the panel certificates modulo 53. -/
def e53_3140 : Entry := ⟨((-477,-636,0),(540,-405,420),(336,-252,-675)),0,1,49⟩
/-- Rotation entry 3141 in the panel certificates modulo 53. -/
def e53_3141 : Entry := ⟨((-552,-540,189),(-189,420,648),(-540,405,-420)),0,2,49⟩
/-- Rotation entry 3142 in the panel certificates modulo 53. -/
def e53_3142 : Entry := ⟨((-190,-770,55),(770,-185,70),(-55,70,790)),4,0,38⟩
/-- Rotation entry 3143 in the panel certificates modulo 53. -/
def e53_3143 : Entry := ⟨((-55,-770,190),(70,185,770),(-790,70,55)),4,0,44⟩
/-- Rotation entry 3144 in the panel certificates modulo 53. -/
def e53_3144 : Entry := ⟨((-747,-180,-204),(180,120,-765),(-204,765,72)),0,3,5⟩
/-- Rotation entry 3145 in the panel certificates modulo 53. -/
def e53_3145 : Entry := ⟨((-180,-555,540),(72,540,579),(-771,180,-72)),0,3,36⟩
/-- Rotation entry 3146 in the panel certificates modulo 53. -/
def e53_3146 : Entry := ⟨((-180,555,540),(-72,540,-579),(-771,-180,-72)),0,3,52⟩
/-- Rotation entry 3147 in the panel certificates modulo 53. -/
def e53_3147 : Entry := ⟨((-720,-336,27),(-315,648,-336),(120,-315,-720)),0,5,24⟩
/-- Rotation entry 3148 in the panel certificates modulo 53. -/
def e53_3148 : Entry := ⟨((-670,295,310),(394,650,233),(167,-350,694)),4,3,26⟩
/-- Rotation entry 3149 in the panel certificates modulo 53. -/
def e53_3149 : Entry := ⟨((-790,55,70),(-86,-310,-727),(-23,-730,314)),4,3,50⟩
/-- Rotation entry 3150 in the panel certificates modulo 53. -/
def e53_3150 : Entry := ⟨((-70,610,505),(-55,502,-614),(-790,-89,-2)),4,5,47⟩
/-- Rotation entry 3151 in the panel certificates modulo 53. -/
def e53_3151 : Entry := ⟨((-552,189,-540),(-189,648,420),(-540,-420,405)),0,1,43⟩
/-- Rotation entry 3152 in the panel certificates modulo 53. -/
def e53_3152 : Entry := ⟨((-477,0,-636),(540,420,-405),(336,-675,-252)),0,2,43⟩
/-- Rotation entry 3153 in the panel certificates modulo 53. -/
def e53_3153 : Entry := ⟨((189,552,-540),(-648,-189,-420),(420,-540,-405)),0,1,35⟩
/-- Rotation entry 3154 in the panel certificates modulo 53. -/
def e53_3154 : Entry := ⟨((-99,768,180),(-660,-180,405),(432,-99,660)),0,1,53⟩
/-- Rotation entry 3155 in the panel certificates modulo 53. -/
def e53_3155 : Entry := ⟨((-468,555,324),(-285,180,-720),(576,540,-93)),0,3,9⟩
/-- Rotation entry 3156 in the panel certificates modulo 53. -/
def e53_3156 : Entry := ⟨((-216,765,-12),(-387,-120,-684),(-660,-180,405)),0,3,53⟩
/-- Rotation entry 3157 in the panel certificates modulo 53. -/
def e53_3157 : Entry := ⟨((180,765,120),(405,12,-684),(-660,216,-387)),0,5,9⟩
/-- Rotation entry 3158 in the panel certificates modulo 53. -/
def e53_3158 : Entry := ⟨((-477,636,0),(-540,-405,-420),(-336,-252,675)),0,4,47⟩
/-- Rotation entry 3159 in the panel certificates modulo 53. -/
def e53_3159 : Entry := ⟨((50,425,670),(775,-170,50),(-170,-650,425)),2,0,31⟩
/-- Rotation entry 3160 in the panel certificates modulo 53. -/
def e53_3160 : Entry := ⟨((-230,310,695),(-730,-295,-110),(-215,670,-370)),2,0,40⟩
/-- Rotation entry 3161 in the panel certificates modulo 53. -/
def e53_3161 : Entry := ⟨((-189,648,420),(-552,189,-540),(540,420,-405)),0,1,43⟩
/-- Rotation entry 3162 in the panel certificates modulo 53. -/
def e53_3162 : Entry := ⟨((626,182,-455),(455,-490,430),(182,599,490)),2,4,51⟩
/-- Rotation entry 3163 in the panel certificates modulo 53. -/
def e53_3163 : Entry := ⟨((720,180,-285),(-315,120,-720),(-120,765,180)),0,0,16⟩
/-- Rotation entry 3164 in the panel certificates modulo 53. -/
def e53_3164 : Entry := ⟨((530,583,-106),(530,-530,-265),(-265,106,-742)),3,5,0⟩
/-- Rotation entry 3165 in the panel certificates modulo 53. -/
def e53_3165 : Entry := ⟨((230,610,455),(665,70,-430),(-370,505,-490)),3,0,13⟩
/-- Rotation entry 3166 in the panel certificates modulo 53. -/
def e53_3166 : Entry := ⟨((-530,530,265),(310,-55,730),(-505,-590,170)),3,0,15⟩
/-- Rotation entry 3167 in the panel certificates modulo 53. -/
def e53_3167 : Entry := ⟨((-350,455,550),(-295,-650,350),(-650,50,-455)),3,0,23⟩
/-- Rotation entry 3168 in the panel certificates modulo 53. -/
def e53_3168 : Entry := ⟨((230,310,695),(-215,-670,370),(-730,295,110)),3,0,41⟩
/-- Rotation entry 3169 in the panel certificates modulo 53. -/
def e53_3169 : Entry := ⟨((455,490,-430),(610,-505,70),(230,370,665)),3,0,54⟩
/-- Rotation entry 3170 in the panel certificates modulo 53. -/
def e53_3170 : Entry := ⟨((-648,336,-315),(-336,27,720),(315,720,120)),0,1,20⟩
/-- Rotation entry 3171 in the panel certificates modulo 53. -/
def e53_3171 : Entry := ⟨((-12,684,405),(216,-387,660),(765,120,-180)),0,1,25⟩
/-- Rotation entry 3172 in the panel certificates modulo 53. -/
def e53_3172 : Entry := ⟨((252,336,675),(-405,-540,420),(-636,477,0)),0,1,52⟩
/-- Rotation entry 3173 in the panel certificates modulo 53. -/
def e53_3173 : Entry := ⟨((336,540,477),(675,-420,0),(-252,-405,636)),0,3,4⟩
/-- Rotation entry 3174 in the panel certificates modulo 53. -/
def e53_3174 : Entry := ⟨((-336,720,-27),(-648,-315,-336),(315,120,-720)),0,3,17⟩
/-- Rotation entry 3175 in the panel certificates modulo 53. -/
def e53_3175 : Entry := ⟨((324,555,468),(93,-540,576),(720,-180,-285)),0,3,18⟩
/-- Rotation entry 3176 in the panel certificates modulo 53. -/
def e53_3176 : Entry := ⟨((-405,180,-660),(-684,-120,387),(-12,765,216)),0,3,35⟩
/-- Rotation entry 3177 in the panel certificates modulo 53. -/
def e53_3177 : Entry := ⟨((-72,540,-579),(180,-555,-540),(771,180,72)),0,3,52⟩
/-- Rotation entry 3178 in the panel certificates modulo 53. -/
def e53_3178 : Entry := ⟨((252,675,-336),(405,-420,-540),(-636,0,-477)),0,3,54⟩
/-- Rotation entry 3179 in the panel certificates modulo 53. -/
def e53_3179 : Entry := ⟨((-189,552,-540),(-420,-540,-405),(-648,189,420)),0,4,34⟩
/-- Rotation entry 3180 in the panel certificates modulo 53. -/
def e53_3180 : Entry := ⟨((-684,387,-120),(-405,-660,180),(12,-216,-765)),0,4,42⟩
/-- Rotation entry 3181 in the panel certificates modulo 53. -/
def e53_3181 : Entry := ⟨((-660,405,180),(-387,-684,120),(-216,-12,-765)),0,4,51⟩
/-- Rotation entry 3182 in the panel certificates modulo 53. -/
def e53_3182 : Entry := ⟨((405,252,636),(-540,-336,477),(-420,675,0)),0,5,1⟩
/-- Rotation entry 3183 in the panel certificates modulo 53. -/
def e53_3183 : Entry := ⟨((420,675,0),(405,-252,-636),(-540,336,-477)),0,5,4⟩
/-- Rotation entry 3184 in the panel certificates modulo 53. -/
def e53_3184 : Entry := ⟨((180,747,-204),(765,-204,-72),(-120,-180,-765)),0,5,14⟩
/-- Rotation entry 3185 in the panel certificates modulo 53. -/
def e53_3185 : Entry := ⟨((-120,765,-180),(765,72,-204),(-180,-204,-747)),0,5,15⟩
/-- Rotation entry 3186 in the panel certificates modulo 53. -/
def e53_3186 : Entry := ⟨((120,765,-180),(180,-204,-747),(765,-72,204)),0,5,18⟩
/-- Rotation entry 3187 in the panel certificates modulo 53. -/
def e53_3187 : Entry := ⟨((-720,93,324),(180,-540,555),(285,576,468)),0,5,54⟩
/-- Rotation entry 3188 in the panel certificates modulo 53. -/
def e53_3188 : Entry := ⟨((-215,730,-230),(-106,-265,-742),(-758,-170,169)),1,3,23⟩
/-- Rotation entry 3189 in the panel certificates modulo 53. -/
def e53_3189 : Entry := ⟨((-775,170,50),(-142,-730,281),(106,265,742)),1,3,42⟩
/-- Rotation entry 3190 in the panel certificates modulo 53. -/
def e53_3190 : Entry := ⟨((-89,610,502),(2,-505,614),(790,70,55)),1,3,49⟩
/-- Rotation entry 3191 in the panel certificates modulo 53. -/
def e53_3191 : Entry := ⟨((-550,350,455),(-574,-343,-430),(-7,626,-490)),1,4,8⟩
/-- Rotation entry 3192 in the panel certificates modulo 53. -/
def e53_3192 : Entry := ⟨((106,742,265),(-215,-230,730),(758,-169,170)),1,4,21⟩
/-- Rotation entry 3193 in the panel certificates modulo 53. -/
def e53_3193 : Entry := ⟨((-370,110,695),(574,-407,370),(407,674,110)),1,4,23⟩
/-- Rotation entry 3194 in the panel certificates modulo 53. -/
def e53_3194 : Entry := ⟨((7,574,550),(626,-343,350),(490,430,-455)),1,4,41⟩
/-- Rotation entry 3195 in the panel certificates modulo 53. -/
def e53_3195 : Entry := ⟨((-665,230,370),(-202,-761,110),(-386,2,-695)),3,1,44⟩
/-- Rotation entry 3196 in the panel certificates modulo 53. -/
def e53_3196 : Entry := ⟨((-528,504,-315),(504,603,120),(-315,120,720)),0,4,15⟩
/-- Rotation entry 3197 in the panel certificates modulo 53. -/
def e53_3197 : Entry := ⟨((-370,695,110),(574,370,-407),(407,110,674)),1,3,21⟩
/-- Rotation entry 3198 in the panel certificates modulo 53. -/
def e53_3198 : Entry := ⟨((530,-530,265),(-583,-530,106),(106,-265,-742)),4,2,0⟩
/-- Rotation entry 3199 in the panel certificates modulo 53. -/
def e53_3199 : Entry := ⟨((420,0,-675),(675,0,420),(0,-795,0)),0,0,2⟩
/-- Rotation entry 3200 in the panel certificates modulo 53. -/
def e53_3200 : Entry := ⟨((315,120,-720),(720,-180,285),(-120,-765,-180)),0,0,17⟩
/-- Rotation entry 3201 in the panel certificates modulo 53. -/
def e53_3201 : Entry := ⟨((0,-675,-420),(0,-420,675),(-795,0,0)),0,0,29⟩
/-- Rotation entry 3202 in the panel certificates modulo 53. -/
def e53_3202 : Entry := ⟨((405,-540,-420),(660,180,405),(-180,-555,540)),0,0,36⟩
/-- Rotation entry 3203 in the panel certificates modulo 53. -/
def e53_3203 : Entry := ⟨((-540,-420,-405),(-555,540,180),(180,405,-660)),0,0,45⟩
/-- Rotation entry 3204 in the panel certificates modulo 53. -/
def e53_3204 : Entry := ⟨((-180,-660,405),(-555,-180,-540),(540,-405,-420)),0,0,46⟩
/-- Rotation entry 3205 in the panel certificates modulo 53. -/
def e53_3205 : Entry := ⟨((180,-405,-660),(555,540,-180),(540,-420,405)),0,0,50⟩
/-- Rotation entry 3206 in the panel certificates modulo 53. -/
def e53_3206 : Entry := ⟨((660,-405,-180),(-180,-540,555),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 3207 in the panel certificates modulo 53. -/
def e53_3207 : Entry := ⟨((505,-370,-490),(610,230,455),(70,665,-430)),4,0,5⟩
/-- Rotation entry 3208 in the panel certificates modulo 53. -/
def e53_3208 : Entry := ⟨((505,-490,-370),(610,455,230),(70,-430,665)),4,0,7⟩
/-- Rotation entry 3209 in the panel certificates modulo 53. -/
def e53_3209 : Entry := ⟨((-265,-530,-530),(-730,310,55),(170,505,-590)),4,0,11⟩
/-- Rotation entry 3210 in the panel certificates modulo 53. -/
def e53_3210 : Entry := ⟨((295,-670,-310),(730,215,230),(-110,-370,695)),4,0,18⟩
/-- Rotation entry 3211 in the panel certificates modulo 53. -/
def e53_3211 : Entry := ⟨((295,-310,-670),(730,230,215),(-110,695,-370)),4,0,20⟩
/-- Rotation entry 3212 in the panel certificates modulo 53. -/
def e53_3212 : Entry := ⟨((-295,-350,-650),(-650,455,50),(350,550,-455)),4,0,27⟩
/-- Rotation entry 3213 in the panel certificates modulo 53. -/
def e53_3213 : Entry := ⟨((-370,-665,-230),(-505,70,610),(-490,430,-455)),4,0,40⟩
/-- Rotation entry 3214 in the panel certificates modulo 53. -/
def e53_3214 : Entry := ⟨((-425,-670,50),(-650,425,170),(-170,50,-775)),4,0,53⟩
/-- Rotation entry 3215 in the panel certificates modulo 53. -/
def e53_3215 : Entry := ⟨((-180,-285,-720),(684,288,-285),(363,-684,180)),0,4,21⟩
/-- Rotation entry 3216 in the panel certificates modulo 53. -/
def e53_3216 : Entry := ⟨((-120,-315,-720),(504,528,-315),(603,-504,120)),0,4,25⟩
/-- Rotation entry 3217 in the panel certificates modulo 53. -/
def e53_3217 : Entry := ⟨((540,-420,-405),(189,648,-420),(552,189,540)),0,4,48⟩
/-- Rotation entry 3218 in the panel certificates modulo 53. -/
def e53_3218 : Entry := ⟨((765,-204,72),(-120,-180,765),(-180,-747,-204)),0,6,13⟩
/-- Rotation entry 3219 in the panel certificates modulo 53. -/
def e53_3219 : Entry := ⟨((-120,315,-720),(-720,-336,-27),(315,-648,-336)),0,6,23⟩
/-- Rotation entry 3220 in the panel certificates modulo 53. -/
def e53_3220 : Entry := ⟨((-285,-576,468),(-720,93,-324),(180,-540,-555)),0,6,37⟩
/-- Rotation entry 3221 in the panel certificates modulo 53. -/
def e53_3221 : Entry := ⟨((0,-636,-477),(-675,252,-336),(420,405,-540)),0,6,38⟩
/-- Rotation entry 3222 in the panel certificates modulo 53. -/
def e53_3222 : Entry := ⟨((134,-362,-695),(-638,359,-310),(-455,-610,230)),4,4,22⟩
/-- Rotation entry 3223 in the panel certificates modulo 53. -/
def e53_3223 : Entry := ⟨((730,-295,110),(310,722,-121),(55,-154,-778)),4,6,35⟩
/-- Rotation entry 3224 in the panel certificates modulo 53. -/
def e53_3224 : Entry := ⟨((-230,695,310),(-730,-110,-295),(-215,-370,670)),3,0,31⟩
/-- Rotation entry 3225 in the panel certificates modulo 53. -/
def e53_3225 : Entry := ⟨((50,670,425),(775,50,-170),(-170,425,-650)),3,0,40⟩
/-- Rotation entry 3226 in the panel certificates modulo 53. -/
def e53_3226 : Entry := ⟨((-99,180,768),(-660,405,-180),(432,660,-99)),0,2,32⟩
/-- Rotation entry 3227 in the panel certificates modulo 53. -/
def e53_3227 : Entry := ⟨((-216,-12,765),(-387,-684,-120),(-660,405,-180)),0,4,32⟩
/-- Rotation entry 3228 in the panel certificates modulo 53. -/
def e53_3228 : Entry := ⟨((626,-455,182),(455,430,-490),(182,490,599)),3,3,33⟩
/-- Rotation entry 3229 in the panel certificates modulo 53. -/
def e53_3229 : Entry := ⟨((189,-540,552),(-648,-420,-189),(420,-405,-540)),0,2,42⟩
/-- Rotation entry 3230 in the panel certificates modulo 53. -/
def e53_3230 : Entry := ⟨((-468,324,555),(-285,-720,180),(576,-93,540)),0,4,6⟩
/-- Rotation entry 3231 in the panel certificates modulo 53. -/
def e53_3231 : Entry := ⟨((180,-405,660),(-768,-180,99),(-99,660,432)),0,3,48⟩
/-- Rotation entry 3232 in the panel certificates modulo 53. -/
def e53_3232 : Entry := ⟨((-670,50,425),(50,-775,170),(425,170,650)),1,0,50⟩
/-- Rotation entry 3233 in the panel certificates modulo 53. -/
def e53_3233 : Entry := ⟨((55,-530,590),(310,-530,-505),(730,265,170)),2,0,3⟩
/-- Rotation entry 3234 in the panel certificates modulo 53. -/
def e53_3234 : Entry := ⟨((-530,265,530),(310,730,-55),(-505,170,-590)),2,0,13⟩
/-- Rotation entry 3235 in the panel certificates modulo 53. -/
def e53_3235 : Entry := ⟨((-350,550,455),(-295,350,-650),(-650,-455,50)),2,0,21⟩
/-- Rotation entry 3236 in the panel certificates modulo 53. -/
def e53_3236 : Entry := ⟨((455,-430,490),(610,70,-505),(230,665,370)),2,0,36⟩
/-- Rotation entry 3237 in the panel certificates modulo 53. -/
def e53_3237 : Entry := ⟨((230,695,310),(-215,370,-670),(-730,110,295)),2,0,38⟩
/-- Rotation entry 3238 in the panel certificates modulo 53. -/
def e53_3238 : Entry := ⟨((310,-230,695),(295,730,110),(-670,215,370)),2,0,43⟩
/-- Rotation entry 3239 in the panel certificates modulo 53. -/
def e53_3239 : Entry := ⟨((-12,405,684),(216,660,-387),(765,-180,120)),0,2,22⟩
/-- Rotation entry 3240 in the panel certificates modulo 53. -/
def e53_3240 : Entry := ⟨((252,675,336),(-405,420,-540),(-636,0,477)),0,2,37⟩
/-- Rotation entry 3241 in the panel certificates modulo 53. -/
def e53_3241 : Entry := ⟨((0,420,675),(477,540,-336),(636,-405,252)),0,3,30⟩
/-- Rotation entry 3242 in the panel certificates modulo 53. -/
def e53_3242 : Entry := ⟨((-684,-120,387),(-405,180,-660),(12,-765,-216)),0,3,35⟩
/-- Rotation entry 3243 in the panel certificates modulo 53. -/
def e53_3243 : Entry := ⟨((-189,-540,552),(-420,-405,-540),(-648,420,189)),0,3,39⟩
/-- Rotation entry 3244 in the panel certificates modulo 53. -/
def e53_3244 : Entry := ⟨((-93,720,324),(576,285,-468),(-540,180,-555)),0,3,42⟩
/-- Rotation entry 3245 in the panel certificates modulo 53. -/
def e53_3245 : Entry := ⟨((336,477,540),(675,0,-420),(-252,636,-405)),0,4,3⟩
/-- Rotation entry 3246 in the panel certificates modulo 53. -/
def e53_3246 : Entry := ⟨((-336,-27,720),(-648,-336,-315),(315,-720,120)),0,4,14⟩
/-- Rotation entry 3247 in the panel certificates modulo 53. -/
def e53_3247 : Entry := ⟨((324,468,555),(93,576,-540),(720,-285,-180)),0,4,20⟩
/-- Rotation entry 3248 in the panel certificates modulo 53. -/
def e53_3248 : Entry := ⟨((252,-336,675),(405,-540,-420),(-636,-477,0)),0,4,36⟩
/-- Rotation entry 3249 in the panel certificates modulo 53. -/
def e53_3249 : Entry := ⟨((-72,-579,540),(180,-540,-555),(771,72,180)),0,4,37⟩
/-- Rotation entry 3250 in the panel certificates modulo 53. -/
def e53_3250 : Entry := ⟨((405,636,252),(-540,477,-336),(-420,0,675)),0,6,2⟩
/-- Rotation entry 3251 in the panel certificates modulo 53. -/
def e53_3251 : Entry := ⟨((420,0,675),(405,-636,-252),(-540,-477,336)),0,6,3⟩
/-- Rotation entry 3252 in the panel certificates modulo 53. -/
def e53_3252 : Entry := ⟨((-120,-180,765),(765,-204,72),(-180,-747,-204)),0,6,13⟩
/-- Rotation entry 3253 in the panel certificates modulo 53. -/
def e53_3253 : Entry := ⟨((180,-204,747),(765,-72,-204),(-120,-765,-180)),0,6,17⟩
/-- Rotation entry 3254 in the panel certificates modulo 53. -/
def e53_3254 : Entry := ⟨((120,-180,765),(180,-747,-204),(765,204,-72)),0,6,20⟩
/-- Rotation entry 3255 in the panel certificates modulo 53. -/
def e53_3255 : Entry := ⟨((-720,324,93),(180,555,-540),(285,468,576)),0,6,36⟩
/-- Rotation entry 3256 in the panel certificates modulo 53. -/
def e53_3256 : Entry := ⟨((-550,455,350),(-574,-430,-343),(-7,-490,626)),1,3,11⟩
/-- Rotation entry 3257 in the panel certificates modulo 53. -/
def e53_3257 : Entry := ⟨((106,265,742),(-215,730,-230),(758,170,-169)),1,3,23⟩
/-- Rotation entry 3258 in the panel certificates modulo 53. -/
def e53_3258 : Entry := ⟨((7,550,574),(626,350,-343),(490,-455,430)),1,3,38⟩
/-- Rotation entry 3259 in the panel certificates modulo 53. -/
def e53_3259 : Entry := ⟨((-215,-230,730),(-106,-742,-265),(-758,169,-170)),1,4,21⟩
/-- Rotation entry 3260 in the panel certificates modulo 53. -/
def e53_3260 : Entry := ⟨((-775,50,170),(-142,281,-730),(106,742,265)),1,4,35⟩
/-- Rotation entry 3261 in the panel certificates modulo 53. -/
def e53_3261 : Entry := ⟨((-665,370,230),(-202,110,-761),(-386,-695,2)),2,2,50⟩
/-- Rotation entry 3262 in the panel certificates modulo 53. -/
def e53_3262 : Entry := ⟨((-528,-315,504),(504,120,603),(-315,720,120)),0,3,13⟩
/-- Rotation entry 3263 in the panel certificates modulo 53. -/
def e53_3263 : Entry := ⟨((216,765,12),(387,-120,684),(-660,180,405)),0,3,33⟩
/-- Rotation entry 3264 in the panel certificates modulo 53. -/
def e53_3264 : Entry := ⟨((-457,650,26),(26,50,-793),(650,455,50)),1,3,22⟩
/-- Rotation entry 3265 in the panel certificates modulo 53. -/
def e53_3265 : Entry := ⟨((540,180,-555),(405,-660,180),(-420,-405,-540)),0,0,39⟩
/-- Rotation entry 3266 in the panel certificates modulo 53. -/
def e53_3266 : Entry := ⟨((310,-670,-295),(-695,-370,110),(-230,215,-730)),4,0,10⟩
/-- Rotation entry 3267 in the panel certificates modulo 53. -/
def e53_3267 : Entry := ⟨((-180,-720,-285),(684,-285,288),(363,180,-684)),0,3,23⟩
/-- Rotation entry 3268 in the panel certificates modulo 53. -/
def e53_3268 : Entry := ⟨((540,-405,-420),(189,-420,648),(552,540,189)),0,3,46⟩
/-- Rotation entry 3269 in the panel certificates modulo 53. -/
def e53_3269 : Entry := ⟨((765,72,-204),(-120,765,-180),(-180,-204,-747)),0,5,15⟩
/-- Rotation entry 3270 in the panel certificates modulo 53. -/
def e53_3270 : Entry := ⟨((-720,-27,-336),(-120,-720,315),(315,-336,-648)),0,5,21⟩
/-- Rotation entry 3271 in the panel certificates modulo 53. -/
def e53_3271 : Entry := ⟨((0,-477,-636),(-675,-336,252),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 3272 in the panel certificates modulo 53. -/
def e53_3272 : Entry := ⟨((-285,468,-576),(-720,-324,93),(180,-555,-540)),0,5,52⟩
/-- Rotation entry 3273 in the panel certificates modulo 53. -/
def e53_3273 : Entry := ⟨((134,-695,-362),(-638,-310,359),(-455,230,-610)),4,3,25⟩
/-- Rotation entry 3274 in the panel certificates modulo 53. -/
def e53_3274 : Entry := ⟨((730,110,-295),(310,-121,722),(55,-778,-154)),4,5,42⟩
/-- Rotation entry 3275 in the panel certificates modulo 53. -/
def e53_3275 : Entry := ⟨((795,0,0),(0,0,795),(0,795,0)),0,0,0⟩
/-- Rotation entry 3276 in the panel certificates modulo 53. -/
def e53_3276 : Entry := ⟨((530,265,530),(-530,530,265),(-265,-530,530)),3,0,0⟩
/-- Rotation entry 3277 in the panel certificates modulo 53. -/
def e53_3277 : Entry := ⟨((477,636,0),(-636,477,0),(0,0,-795)),0,1,0⟩
/-- Rotation entry 3278 in the panel certificates modulo 53. -/
def e53_3278 : Entry := ⟨((636,477,0),(0,0,-795),(477,-636,0)),0,4,0⟩
/-- Rotation entry 3279 in the panel certificates modulo 53. -/
def e53_3279 : Entry := ⟨((0,-477,636),(-795,0,0),(0,636,477)),0,6,0⟩
/-- Rotation entry 3280 in the panel certificates modulo 53. -/
def e53_3280 : Entry := ⟨((-106,265,742),(-530,530,-265),(583,530,-106)),4,2,0⟩
/-- Rotation entry 3281 in the panel certificates modulo 53. -/
def e53_3281 : Entry := ⟨((675,0,420),(0,-795,0),(-420,0,675)),0,0,2⟩
/-- Rotation entry 3282 in the panel certificates modulo 53. -/
def e53_3282 : Entry := ⟨((285,180,720),(-720,-120,315),(-180,765,-120)),0,0,7⟩
/-- Rotation entry 3283 in the panel certificates modulo 53. -/
def e53_3283 : Entry := ⟨((720,120,315),(180,-765,-120),(-285,-180,720)),0,0,8⟩
/-- Rotation entry 3284 in the panel certificates modulo 53. -/
def e53_3284 : Entry := ⟨((720,-120,-315),(-180,-765,-120),(285,-180,720)),0,0,9⟩
/-- Rotation entry 3285 in the panel certificates modulo 53. -/
def e53_3285 : Entry := ⟨((720,-120,315),(285,-180,-720),(-180,-765,120)),0,0,10⟩
/-- Rotation entry 3286 in the panel certificates modulo 53. -/
def e53_3286 : Entry := ⟨((720,285,-180),(-315,720,-120),(-120,-180,-765)),0,0,14⟩
/-- Rotation entry 3287 in the panel certificates modulo 53. -/
def e53_3287 : Entry := ⟨((-315,120,720),(-120,765,-180),(720,180,285)),0,0,15⟩
/-- Rotation entry 3288 in the panel certificates modulo 53. -/
def e53_3288 : Entry := ⟨((315,-120,720),(-120,765,180),(720,180,-285)),0,0,16⟩
/-- Rotation entry 3289 in the panel certificates modulo 53. -/
def e53_3289 : Entry := ⟨((720,-180,285),(315,120,-720),(-120,-765,-180)),0,0,17⟩
/-- Rotation entry 3290 in the panel certificates modulo 53. -/
def e53_3290 : Entry := ⟨((315,120,720),(-720,180,285),(120,765,-180)),0,0,18⟩
/-- Rotation entry 3291 in the panel certificates modulo 53. -/
def e53_3291 : Entry := ⟨((0,-675,420),(0,420,675),(795,0,0)),0,0,30⟩
/-- Rotation entry 3292 in the panel certificates modulo 53. -/
def e53_3292 : Entry := ⟨((180,540,555),(405,420,-540),(660,-405,180)),0,0,32⟩
/-- Rotation entry 3293 in the panel certificates modulo 53. -/
def e53_3293 : Entry := ⟨((420,540,405),(-540,555,-180),(405,180,-660)),0,0,34⟩
/-- Rotation entry 3294 in the panel certificates modulo 53. -/
def e53_3294 : Entry := ⟨((660,405,-180),(180,-540,-555),(405,-420,540)),0,0,37⟩
/-- Rotation entry 3295 in the panel certificates modulo 53. -/
def e53_3295 : Entry := ⟨((420,405,-540),(405,-660,-180),(540,180,555)),0,0,38⟩
/-- Rotation entry 3296 in the panel certificates modulo 53. -/
def e53_3296 : Entry := ⟨((405,-660,180),(-540,-180,555),(420,405,540)),0,0,39⟩
/-- Rotation entry 3297 in the panel certificates modulo 53. -/
def e53_3297 : Entry := ⟨((555,-540,180),(-540,-420,405),(180,405,660)),0,0,43⟩
/-- Rotation entry 3298 in the panel certificates modulo 53. -/
def e53_3298 : Entry := ⟨((-180,-405,660),(-555,540,180),(540,420,405)),0,0,45⟩
/-- Rotation entry 3299 in the panel certificates modulo 53. -/
def e53_3299 : Entry := ⟨((180,-405,660),(-555,-540,-180),(-540,420,405)),0,0,48⟩
/-- Rotation entry 3300 in the panel certificates modulo 53. -/
def e53_3300 : Entry := ⟨((180,660,405),(555,180,-540),(540,-405,420)),0,0,49⟩
/-- Rotation entry 3301 in the panel certificates modulo 53. -/
def e53_3301 : Entry := ⟨((660,405,180),(-180,540,-555),(405,-420,-540)),0,0,54⟩
/-- Rotation entry 3302 in the panel certificates modulo 53. -/
def e53_3302 : Entry := ⟨((310,295,670),(-695,-110,370),(-230,730,-215)),1,0,5⟩
/-- Rotation entry 3303 in the panel certificates modulo 53. -/
def e53_3303 : Entry := ⟨((430,-665,70),(-455,-230,610),(490,370,505)),1,0,24⟩
/-- Rotation entry 3304 in the panel certificates modulo 53. -/
def e53_3304 : Entry := ⟨((530,530,-265),(-590,505,-170),(55,310,730)),1,0,26⟩
/-- Rotation entry 3305 in the panel certificates modulo 53. -/
def e53_3305 : Entry := ⟨((370,670,-215),(-110,295,730),(695,-310,230)),1,0,33⟩
/-- Rotation entry 3306 in the panel certificates modulo 53. -/
def e53_3306 : Entry := ⟨((204,180,747),(-765,120,180),(-72,-765,204)),0,2,23⟩
/-- Rotation entry 3307 in the panel certificates modulo 53. -/
def e53_3307 : Entry := ⟨((-120,720,315),(504,315,-528),(603,-120,504)),0,2,27⟩
/-- Rotation entry 3308 in the panel certificates modulo 53. -/
def e53_3308 : Entry := ⟨((540,-180,-555),(93,-720,324),(576,285,468)),0,2,31⟩
/-- Rotation entry 3309 in the panel certificates modulo 53. -/
def e53_3309 : Entry := ⟨((540,-555,-180),(-579,-540,-72),(72,-180,771)),0,2,40⟩
/-- Rotation entry 3310 in the panel certificates modulo 53. -/
def e53_3310 : Entry := ⟨((405,-180,-660),(12,-765,216),(684,120,387)),0,2,41⟩
/-- Rotation entry 3311 in the panel certificates modulo 53. -/
def e53_3311 : Entry := ⟨((555,180,540),(-324,720,93),(468,285,-576)),0,2,46⟩
/-- Rotation entry 3312 in the panel certificates modulo 53. -/
def e53_3312 : Entry := ⟨((540,405,420),(189,420,-648),(552,-540,-189)),0,2,47⟩
/-- Rotation entry 3313 in the panel certificates modulo 53. -/
def e53_3313 : Entry := ⟨((636,0,-477),(-405,-420,-540),(252,-675,336)),0,2,51⟩
/-- Rotation entry 3314 in the panel certificates modulo 53. -/
def e53_3314 : Entry := ⟨((315,720,-120),(720,-285,180),(-120,180,765)),0,0,19⟩
/-- Rotation entry 3315 in the panel certificates modulo 53. -/
def e53_3315 : Entry := ⟨((720,-285,-180),(120,-180,765),(315,720,120)),0,0,20⟩
/-- Rotation entry 3316 in the panel certificates modulo 53. -/
def e53_3316 : Entry := ⟨((-180,-285,720),(-120,-720,-315),(-765,180,-120)),0,0,22⟩
/-- Rotation entry 3317 in the panel certificates modulo 53. -/
def e53_3317 : Entry := ⟨((765,-120,-180),(120,-315,720),(180,720,285)),0,0,23⟩
/-- Rotation entry 3318 in the panel certificates modulo 53. -/
def e53_3318 : Entry := ⟨((-430,-70,665),(455,-610,230),(490,505,370)),1,0,27⟩
/-- Rotation entry 3319 in the panel certificates modulo 53. -/
def e53_3319 : Entry := ⟨((-190,-55,770),(-770,70,-185),(-55,-790,-70)),1,0,40⟩
/-- Rotation entry 3320 in the panel certificates modulo 53. -/
def e53_3320 : Entry := ⟨((720,-285,180),(315,720,-120),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 3321 in the panel certificates modulo 53. -/
def e53_3321 : Entry := ⟨((793,-50,-26),(-26,-650,457),(-50,-455,-650)),1,2,20⟩
/-- Rotation entry 3322 in the panel certificates modulo 53. -/
def e53_3322 : Entry := ⟨((-50,-425,670),(-170,-650,-425),(775,-170,-50)),1,0,42⟩
/-- Rotation entry 3323 in the panel certificates modulo 53. -/
def e53_3323 : Entry := ⟨((350,-455,550),(650,-50,-455),(-295,-650,-350)),4,0,24⟩
/-- Rotation entry 3324 in the panel certificates modulo 53. -/
def e53_3324 : Entry := ⟨((70,-790,-55),(185,70,-770),(770,55,190)),4,0,33⟩
/-- Rotation entry 3325 in the panel certificates modulo 53. -/
def e53_3325 : Entry := ⟨((70,185,770),(55,770,-190),(-790,70,55)),4,0,44⟩
/-- Rotation entry 3326 in the panel certificates modulo 53. -/
def e53_3326 : Entry := ⟨((665,-230,370),(-430,-455,490),(-70,610,505)),4,0,47⟩
/-- Rotation entry 3327 in the panel certificates modulo 53. -/
def e53_3327 : Entry := ⟨((-70,55,790),(-770,-190,-55),(185,-770,70)),4,0,51⟩
/-- Rotation entry 3328 in the panel certificates modulo 53. -/
def e53_3328 : Entry := ⟨((603,-120,504),(504,315,-528),(-120,720,315)),0,2,27⟩
/-- Rotation entry 3329 in the panel certificates modulo 53. -/
def e53_3329 : Entry := ⟨((-180,-120,765),(-660,-387,-216),(-405,684,12)),0,5,5⟩
/-- Rotation entry 3330 in the panel certificates modulo 53. -/
def e53_3330 : Entry := ⟨((720,285,180),(285,-288,-684),(180,-684,363)),0,5,13⟩
/-- Rotation entry 3331 in the panel certificates modulo 53. -/
def e53_3331 : Entry := ⟨((180,-720,-285),(-555,-324,468),(540,-93,576)),0,5,26⟩
/-- Rotation entry 3332 in the panel certificates modulo 53. -/
def e53_3332 : Entry := ⟨((180,-285,720),(-555,468,324),(-540,-576,-93)),0,5,27⟩
/-- Rotation entry 3333 in the panel certificates modulo 53. -/
def e53_3333 : Entry := ⟨((720,-27,-336),(-315,-336,-648),(-120,720,-315)),0,5,28⟩
/-- Rotation entry 3334 in the panel certificates modulo 53. -/
def e53_3334 : Entry := ⟨((0,477,636),(-675,336,-252),(420,540,-405)),0,5,40⟩
/-- Rotation entry 3335 in the panel certificates modulo 53. -/
def e53_3335 : Entry := ⟨((555,-180,-540),(-180,-771,72),(540,-72,579)),0,5,47⟩
/-- Rotation entry 3336 in the panel certificates modulo 53. -/
def e53_3336 : Entry := ⟨((-285,576,468),(180,540,-555),(720,93,324)),0,5,51⟩
/-- Rotation entry 3337 in the panel certificates modulo 53. -/
def e53_3337 : Entry := ⟨((-265,530,530),(106,583,-530),(742,106,265)),1,1,0⟩
/-- Rotation entry 3338 in the panel certificates modulo 53. -/
def e53_3338 : Entry := ⟨((-530,-265,530),(106,-742,-265),(583,-106,530)),4,1,0⟩
/-- Rotation entry 3339 in the panel certificates modulo 53. -/
def e53_3339 : Entry := ⟨((675,-420,0),(420,675,0),(0,0,-795)),0,0,4⟩
/-- Rotation entry 3340 in the panel certificates modulo 53. -/
def e53_3340 : Entry := ⟨((720,315,120),(-180,120,765),(-285,720,-180)),0,0,11⟩
/-- Rotation entry 3341 in the panel certificates modulo 53. -/
def e53_3341 : Entry := ⟨((765,180,120),(-180,285,720),(-120,720,-315)),0,0,28⟩
/-- Rotation entry 3342 in the panel certificates modulo 53. -/
def e53_3342 : Entry := ⟨((-540,-405,420),(-180,660,405),(555,-180,540)),0,0,44⟩
/-- Rotation entry 3343 in the panel certificates modulo 53. -/
def e53_3343 : Entry := ⟨((-55,530,590),(-310,530,-505),(730,265,-170)),1,0,2⟩
/-- Rotation entry 3344 in the panel certificates modulo 53. -/
def e53_3344 : Entry := ⟨((350,-550,455),(-650,-455,-50),(-295,350,650)),1,0,22⟩
/-- Rotation entry 3345 in the panel certificates modulo 53. -/
def e53_3345 : Entry := ⟨((455,-610,230),(-430,-70,665),(-490,-505,-370)),1,0,27⟩
/-- Rotation entry 3346 in the panel certificates modulo 53. -/
def e53_3346 : Entry := ⟨((310,-695,-230),(-295,110,-730),(670,370,-215)),1,0,47⟩
/-- Rotation entry 3347 in the panel certificates modulo 53. -/
def e53_3347 : Entry := ⟨((110,-730,-295),(695,230,-310),(370,-215,670)),1,0,51⟩
/-- Rotation entry 3348 in the panel certificates modulo 53. -/
def e53_3348 : Entry := ⟨((505,-370,-490),(-610,-230,-455),(-70,-665,430)),4,0,5⟩
/-- Rotation entry 3349 in the panel certificates modulo 53. -/
def e53_3349 : Entry := ⟨((730,230,215),(-295,310,670),(110,-695,370)),4,0,20⟩
/-- Rotation entry 3350 in the panel certificates modulo 53. -/
def e53_3350 : Entry := ⟨((350,-455,550),(295,650,350),(-650,50,455)),4,0,24⟩
/-- Rotation entry 3351 in the panel certificates modulo 53. -/
def e53_3351 : Entry := ⟨((-215,-730,230),(670,-295,-310),(370,110,695)),4,0,26⟩
/-- Rotation entry 3352 in the panel certificates modulo 53. -/
def e53_3352 : Entry := ⟨((530,310,505),(-265,730,-170),(530,55,-590)),4,0,29⟩
/-- Rotation entry 3353 in the panel certificates modulo 53. -/
def e53_3353 : Entry := ⟨((505,-70,-610),(370,665,230),(490,-430,455)),4,0,40⟩
/-- Rotation entry 3354 in the panel certificates modulo 53. -/
def e53_3354 : Entry := ⟨((215,370,670),(230,-695,310),(730,110,-295)),4,0,42⟩
/-- Rotation entry 3355 in the panel certificates modulo 53. -/
def e53_3355 : Entry := ⟨((636,-405,-252),(0,420,-675),(-477,-540,-336)),0,2,29⟩
/-- Rotation entry 3356 in the panel certificates modulo 53. -/
def e53_3356 : Entry := ⟨((-180,-285,720),(-555,-468,-324),(540,-576,-93)),0,5,22⟩
/-- Rotation entry 3357 in the panel certificates modulo 53. -/
def e53_3357 : Entry := ⟨((-540,-93,576),(180,720,285),(555,-324,468)),0,5,23⟩
/-- Rotation entry 3358 in the panel certificates modulo 53. -/
def e53_3358 : Entry := ⟨((795,0,0),(0,-792,69),(0,69,792)),0,5,29⟩
/-- Rotation entry 3359 in the panel certificates modulo 53. -/
def e53_3359 : Entry := ⟨((477,0,-636),(0,-795,0),(636,0,477)),0,3,0⟩
/-- Rotation entry 3360 in the panel certificates modulo 53. -/
def e53_3360 : Entry := ⟨((265,-530,-530),(106,-530,583),(742,265,106)),1,2,0⟩
/-- Rotation entry 3361 in the panel certificates modulo 53. -/
def e53_3361 : Entry := ⟨((106,-742,-265),(-530,-265,530),(583,-106,530)),4,1,0⟩
/-- Rotation entry 3362 in the panel certificates modulo 53. -/
def e53_3362 : Entry := ⟨((-120,-720,-315),(-180,-285,720),(765,-180,120)),0,0,22⟩
/-- Rotation entry 3363 in the panel certificates modulo 53. -/
def e53_3363 : Entry := ⟨((0,-675,-420),(-795,0,0),(0,-420,675)),0,0,29⟩
/-- Rotation entry 3364 in the panel certificates modulo 53. -/
def e53_3364 : Entry := ⟨((405,-180,660),(540,555,-180),(420,-540,-405)),0,0,35⟩
/-- Rotation entry 3365 in the panel certificates modulo 53. -/
def e53_3365 : Entry := ⟨((405,-660,-180),(420,405,-540),(-540,-180,-555)),0,0,38⟩
/-- Rotation entry 3366 in the panel certificates modulo 53. -/
def e53_3366 : Entry := ⟨((420,-405,-540),(-540,180,-555),(-405,-660,180)),0,0,42⟩
/-- Rotation entry 3367 in the panel certificates modulo 53. -/
def e53_3367 : Entry := ⟨((505,70,610),(490,430,-455),(370,-665,-230)),1,0,41⟩
/-- Rotation entry 3368 in the panel certificates modulo 53. -/
def e53_3368 : Entry := ⟨((770,70,-185),(-190,55,-770),(-55,790,70)),4,0,41⟩
/-- Rotation entry 3369 in the panel certificates modulo 53. -/
def e53_3369 : Entry := ⟨((285,-720,180),(-576,-93,540),(-468,-324,-555)),0,1,11⟩
/-- Rotation entry 3370 in the panel certificates modulo 53. -/
def e53_3370 : Entry := ⟨((603,504,120),(-504,528,315),(-120,315,-720)),0,1,23⟩
/-- Rotation entry 3371 in the panel certificates modulo 53. -/
def e53_3371 : Entry := ⟨((540,-405,-420),(-336,252,-675),(477,636,0)),0,1,46⟩
/-- Rotation entry 3372 in the panel certificates modulo 53. -/
def e53_3372 : Entry := ⟨((-120,-180,765),(-387,-660,-216),(684,-405,12)),0,2,13⟩
/-- Rotation entry 3373 in the panel certificates modulo 53. -/
def e53_3373 : Entry := ⟨((-72,-765,204),(-204,-180,-747),(-765,120,180)),0,2,23⟩
/-- Rotation entry 3374 in the panel certificates modulo 53. -/
def e53_3374 : Entry := ⟨((315,-528,-504),(120,-504,603),(720,315,120)),0,5,11⟩
/-- Rotation entry 3375 in the panel certificates modulo 53. -/
def e53_3375 : Entry := ⟨((-50,-170,775),(-670,425,50),(425,650,170)),1,0,44⟩
/-- Rotation entry 3376 in the panel certificates modulo 53. -/
def e53_3376 : Entry := ⟨((295,-110,730),(670,370,-215),(310,-695,-230)),1,0,47⟩
/-- Rotation entry 3377 in the panel certificates modulo 53. -/
def e53_3377 : Entry := ⟨((70,185,770),(-790,70,55),(55,770,-190)),4,0,44⟩
/-- Rotation entry 3378 in the panel certificates modulo 53. -/
def e53_3378 : Entry := ⟨((0,69,792),(0,-792,69),(795,0,0)),0,5,29⟩
/-- Rotation entry 3379 in the panel certificates modulo 53. -/
def e53_3379 : Entry := ⟨((730,-55,-310),(-170,590,-505),(265,530,530)),4,0,8⟩
/-- Rotation entry 3380 in the panel certificates modulo 53. -/
def e53_3380 : Entry := ⟨((336,-477,-540),(252,636,-405),(675,0,420)),0,1,2⟩
/-- Rotation entry 3381 in the panel certificates modulo 53. -/
def e53_3381 : Entry := ⟨((288,684,285),(285,180,-720),(684,-363,180)),0,1,8⟩
/-- Rotation entry 3382 in the panel certificates modulo 53. -/
def e53_3382 : Entry := ⟨((69,0,792),(-792,0,69),(0,795,0)),0,2,2⟩
/-- Rotation entry 3383 in the panel certificates modulo 53. -/
def e53_3383 : Entry := ⟨((468,555,324),(-576,540,-93),(-285,-180,720)),0,2,8⟩
/-- Rotation entry 3384 in the panel certificates modulo 53. -/
def e53_3384 : Entry := ⟨((405,-12,684),(-180,765,120),(-660,-216,387)),0,5,8⟩
/-- Rotation entry 3385 in the panel certificates modulo 53. -/
def e53_3385 : Entry := ⟨((-190,-583,506),(-770,106,-167),(-55,530,590)),1,5,2⟩
/-- Rotation entry 3386 in the panel certificates modulo 53. -/
def e53_3386 : Entry := ⟨((505,530,-310),(370,-583,-394),(490,-106,617)),4,5,2⟩
/-- Rotation entry 3387 in the panel certificates modulo 53. -/
def e53_3387 : Entry := ⟨((350,-295,650),(550,-350,-455),(-455,-650,-50)),1,0,8⟩
/-- Rotation entry 3388 in the panel certificates modulo 53. -/
def e53_3388 : Entry := ⟨((315,-648,336),(-720,-336,27),(120,-315,-720)),0,5,24⟩
/-- Rotation entry 3389 in the panel certificates modulo 53. -/
def e53_3389 : Entry := ⟨((-50,-518,601),(-670,-295,-310),(425,-526,-418)),1,5,23⟩
/-- Rotation entry 3390 in the panel certificates modulo 53. -/
def e53_3390 : Entry := ⟨((310,-713,166),(-695,-230,310),(-230,-266,-713)),1,5,51⟩
/-- Rotation entry 3391 in the panel certificates modulo 53. -/
def e53_3391 : Entry := ⟨((420,540,-405),(-405,-180,-660),(540,-555,-180)),0,0,40⟩
/-- Rotation entry 3392 in the panel certificates modulo 53. -/
def e53_3392 : Entry := ⟨((505,70,610),(490,430,-455),(-370,665,230)),1,0,41⟩
/-- Rotation entry 3393 in the panel certificates modulo 53. -/
def e53_3393 : Entry := ⟨((0,0,795),(795,0,0),(0,-795,0)),0,0,0⟩
/-- Rotation entry 3394 in the panel certificates modulo 53. -/
def e53_3394 : Entry := ⟨((180,120,-765),(-285,-720,-180),(720,-315,120)),0,0,5⟩
/-- Rotation entry 3395 in the panel certificates modulo 53. -/
def e53_3395 : Entry := ⟨((455,-350,550),(50,-650,-455),(-650,-295,350)),4,0,15⟩
/-- Rotation entry 3396 in the panel certificates modulo 53. -/
def e53_3396 : Entry := ⟨((670,-295,-310),(-215,-730,230),(-370,-110,-695)),4,0,26⟩
/-- Rotation entry 3397 in the panel certificates modulo 53. -/
def e53_3397 : Entry := ⟨((387,660,216),(-684,405,-12),(120,180,-765)),0,2,13⟩
/-- Rotation entry 3398 in the panel certificates modulo 53. -/
def e53_3398 : Entry := ⟨((790,-70,-55),(89,610,502),(2,505,-614)),4,2,44⟩
/-- Rotation entry 3399 in the panel certificates modulo 53. -/
def e53_3399 : Entry := ⟨((70,-727,314),(-790,-86,-23),(55,-310,-730)),4,5,23⟩
/-- Rotation entry 3400 in the panel certificates modulo 53. -/
def e53_3400 : Entry := ⟨((530,530,-265),(-265,-106,-742),(530,-583,-106)),1,6,0⟩
/-- Rotation entry 3401 in the panel certificates modulo 53. -/
def e53_3401 : Entry := ⟨((310,-730,-55),(-505,-170,-590),(530,265,-530)),4,0,19⟩
/-- Rotation entry 3402 in the panel certificates modulo 53. -/
def e53_3402 : Entry := ⟨((350,550,-455),(-650,455,50),(295,350,650)),4,0,27⟩
/-- Rotation entry 3403 in the panel certificates modulo 53. -/
def e53_3403 : Entry := ⟨((765,-204,72),(-180,-747,-204),(120,180,-765)),0,6,13⟩
/-- Rotation entry 3404 in the panel certificates modulo 53. -/
def e53_3404 : Entry := ⟨((720,27,-336),(-315,336,-648),(120,720,315)),0,6,22⟩
/-- Rotation entry 3405 in the panel certificates modulo 53. -/
def e53_3405 : Entry := ⟨((720,336,27),(-120,315,-720),(315,-648,-336)),0,6,23⟩
/-- Rotation entry 3406 in the panel certificates modulo 53. -/
def e53_3406 : Entry := ⟨((650,50,455),(-350,-455,550),(295,-650,-350)),1,0,25⟩
/-- Rotation entry 3407 in the panel certificates modulo 53. -/
def e53_3407 : Entry := ⟨((770,-70,185),(-190,-55,770),(55,790,70)),1,0,40⟩
/-- Rotation entry 3408 in the panel certificates modulo 53. -/
def e53_3408 : Entry := ⟨((230,-695,310),(215,370,670),(730,110,-295)),4,0,42⟩
/-- Rotation entry 3409 in the panel certificates modulo 53. -/
def e53_3409 : Entry := ⟨((120,-765,180),(-684,-12,405),(-387,-216,-660)),0,1,15⟩
/-- Rotation entry 3410 in the panel certificates modulo 53. -/
def e53_3410 : Entry := ⟨((336,-27,-720),(-315,-720,-120),(648,-336,315)),0,1,20⟩
/-- Rotation entry 3411 in the panel certificates modulo 53. -/
def e53_3411 : Entry := ⟨((216,-387,-660),(12,-684,405),(765,120,180)),0,1,26⟩
/-- Rotation entry 3412 in the panel certificates modulo 53. -/
def e53_3412 : Entry := ⟨((120,-765,180),(180,204,747),(765,72,-204)),0,5,15⟩
/-- Rotation entry 3413 in the panel certificates modulo 53. -/
def e53_3413 : Entry := ⟨((743,70,274),(170,505,-590),(-226,610,457)),4,2,11⟩
/-- Rotation entry 3414 in the panel certificates modulo 53. -/
def e53_3414 : Entry := ⟨((490,-370,-505),(-622,-215,-446),(-71,-670,422)),4,2,25⟩
/-- Rotation entry 3415 in the panel certificates modulo 53. -/
def e53_3415 : Entry := ⟨((-530,-265,-530),(265,530,-530),(-530,530,265)),3,0,0⟩
/-- Rotation entry 3416 in the panel certificates modulo 53. -/
def e53_3416 : Entry := ⟨((265,530,530),(530,-530,265),(-530,-265,530)),4,0,0⟩
/-- Rotation entry 3417 in the panel certificates modulo 53. -/
def e53_3417 : Entry := ⟨((-795,0,0),(0,-477,636),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 3418 in the panel certificates modulo 53. -/
def e53_3418 : Entry := ⟨((-583,-106,530),(530,-265,530),(-106,-742,-265)),1,4,0⟩
/-- Rotation entry 3419 in the panel certificates modulo 53. -/
def e53_3419 : Entry := ⟨((265,742,106),(-530,106,583),(-530,265,-530)),1,5,0⟩
/-- Rotation entry 3420 in the panel certificates modulo 53. -/
def e53_3420 : Entry := ⟨((-720,-285,-180),(120,180,-765),(-315,720,120)),0,0,13⟩
/-- Rotation entry 3421 in the panel certificates modulo 53. -/
def e53_3421 : Entry := ⟨((-315,720,-120),(720,285,-180),(120,180,765)),0,0,14⟩
/-- Rotation entry 3422 in the panel certificates modulo 53. -/
def e53_3422 : Entry := ⟨((-120,765,180),(315,-120,720),(-720,-180,285)),0,0,16⟩
/-- Rotation entry 3423 in the panel certificates modulo 53. -/
def e53_3423 : Entry := ⟨((-720,180,285),(315,120,720),(-120,-765,180)),0,0,18⟩
/-- Rotation entry 3424 in the panel certificates modulo 53. -/
def e53_3424 : Entry := ⟨((180,285,720),(-120,-720,315),(-765,180,120)),0,0,21⟩
/-- Rotation entry 3425 in the panel certificates modulo 53. -/
def e53_3425 : Entry := ⟨((-765,120,-180),(180,720,-285),(-120,315,720)),0,0,24⟩
/-- Rotation entry 3426 in the panel certificates modulo 53. -/
def e53_3426 : Entry := ⟨((-765,-120,-180),(120,315,-720),(-180,720,285)),0,0,26⟩
/-- Rotation entry 3427 in the panel certificates modulo 53. -/
def e53_3427 : Entry := ⟨((-765,-180,120),(-180,285,-720),(-120,720,315)),0,0,27⟩
/-- Rotation entry 3428 in the panel certificates modulo 53. -/
def e53_3428 : Entry := ⟨((-180,285,720),(765,180,120),(120,-720,315)),0,0,28⟩
/-- Rotation entry 3429 in the panel certificates modulo 53. -/
def e53_3429 : Entry := ⟨((-795,0,0),(0,-675,-420),(0,420,-675)),0,0,29⟩
/-- Rotation entry 3430 in the panel certificates modulo 53. -/
def e53_3430 : Entry := ⟨((540,555,-180),(405,-180,660),(-420,540,405)),0,0,35⟩
/-- Rotation entry 3431 in the panel certificates modulo 53. -/
def e53_3431 : Entry := ⟨((-405,-180,-660),(420,540,-405),(-540,555,180)),0,0,40⟩
/-- Rotation entry 3432 in the panel certificates modulo 53. -/
def e53_3432 : Entry := ⟨((-180,660,405),(-540,-405,420),(-555,180,-540)),0,0,44⟩
/-- Rotation entry 3433 in the panel certificates modulo 53. -/
def e53_3433 : Entry := ⟨((-555,540,180),(-180,-405,660),(-540,-420,-405)),0,0,45⟩
/-- Rotation entry 3434 in the panel certificates modulo 53. -/
def e53_3434 : Entry := ⟨((-180,540,-555),(660,405,180),(-405,420,540)),0,0,54⟩
/-- Rotation entry 3435 in the panel certificates modulo 53. -/
def e53_3435 : Entry := ⟨((-230,730,-215),(310,295,670),(695,110,-370)),1,0,5⟩
/-- Rotation entry 3436 in the panel certificates modulo 53. -/
def e53_3436 : Entry := ⟨((-730,-310,-55),(265,-530,-530),(-170,505,-590)),1,0,6⟩
/-- Rotation entry 3437 in the panel certificates modulo 53. -/
def e53_3437 : Entry := ⟨((-610,455,230),(-70,-430,665),(-505,-490,-370)),1,0,10⟩
/-- Rotation entry 3438 in the panel certificates modulo 53. -/
def e53_3438 : Entry := ⟨((-455,550,-350),(-650,-350,295),(-50,-455,-650)),1,0,20⟩
/-- Rotation entry 3439 in the panel certificates modulo 53. -/
def e53_3439 : Entry := ⟨((-350,-455,550),(650,50,455),(-295,650,350)),1,0,25⟩
/-- Rotation entry 3440 in the panel certificates modulo 53. -/
def e53_3440 : Entry := ⟨((-695,310,-230),(110,-295,-730),(370,670,-215)),1,0,33⟩
/-- Rotation entry 3441 in the panel certificates modulo 53. -/
def e53_3441 : Entry := ⟨((70,790,55),(770,-55,-190),(-185,70,-770)),1,0,36⟩
/-- Rotation entry 3442 in the panel certificates modulo 53. -/
def e53_3442 : Entry := ⟨((-55,-190,770),(70,-770,-185),(-790,-55,-70)),1,0,43⟩
/-- Rotation entry 3443 in the panel certificates modulo 53. -/
def e53_3443 : Entry := ⟨((-765,120,180),(204,180,747),(72,765,-204)),0,2,23⟩
/-- Rotation entry 3444 in the panel certificates modulo 53. -/
def e53_3444 : Entry := ⟨((189,420,-648),(540,405,420),(-552,540,189)),0,2,47⟩
/-- Rotation entry 3445 in the panel certificates modulo 53. -/
def e53_3445 : Entry := ⟨((180,555,540),(-72,-540,579),(-771,180,72)),0,2,53⟩
/-- Rotation entry 3446 in the panel certificates modulo 53. -/
def e53_3446 : Entry := ⟨((-526,425,-418),(518,50,-601),(-295,-670,-310)),1,2,15⟩
/-- Rotation entry 3447 in the panel certificates modulo 53. -/
def e53_3447 : Entry := ⟨((0,0,-795),(636,477,0),(-477,636,0)),0,4,0⟩
/-- Rotation entry 3448 in the panel certificates modulo 53. -/
def e53_3448 : Entry := ⟨((-530,265,-530),(-530,-530,265),(265,-530,-530)),1,0,0⟩
/-- Rotation entry 3449 in the panel certificates modulo 53. -/
def e53_3449 : Entry := ⟨((-265,742,106),(530,265,-530),(530,106,583)),4,5,0⟩
/-- Rotation entry 3450 in the panel certificates modulo 53. -/
def e53_3450 : Entry := ⟨((-285,-720,-180),(180,120,-765),(-720,315,-120)),0,0,5⟩
/-- Rotation entry 3451 in the panel certificates modulo 53. -/
def e53_3451 : Entry := ⟨((-285,-720,180),(-180,-120,-765),(-720,315,120)),0,0,6⟩
/-- Rotation entry 3452 in the panel certificates modulo 53. -/
def e53_3452 : Entry := ⟨((-420,405,-540),(-405,-660,-180),(540,-180,-555)),0,0,31⟩
/-- Rotation entry 3453 in the panel certificates modulo 53. -/
def e53_3453 : Entry := ⟨((-405,-540,-420),(-180,555,-540),(-660,180,405)),0,0,33⟩
/-- Rotation entry 3454 in the panel certificates modulo 53. -/
def e53_3454 : Entry := ⟨((-540,-420,405),(555,-540,180),(-180,-405,-660)),0,0,43⟩
/-- Rotation entry 3455 in the panel certificates modulo 53. -/
def e53_3455 : Entry := ⟨((-540,-405,-420),(-180,660,-405),(-555,180,540)),0,0,47⟩
/-- Rotation entry 3456 in the panel certificates modulo 53. -/
def e53_3456 : Entry := ⟨((-730,-170,265),(-55,-590,-530),(-310,505,-530)),4,0,4⟩
/-- Rotation entry 3457 in the panel certificates modulo 53. -/
def e53_3457 : Entry := ⟨((-455,650,50),(550,350,455),(-350,-295,650)),4,0,9⟩
/-- Rotation entry 3458 in the panel certificates modulo 53. -/
def e53_3458 : Entry := ⟨((-505,-170,-590),(310,-730,-55),(-530,-265,530)),4,0,19⟩
/-- Rotation entry 3459 in the panel certificates modulo 53. -/
def e53_3459 : Entry := ⟨((-295,310,670),(730,230,215),(-110,695,-370)),4,0,20⟩
/-- Rotation entry 3460 in the panel certificates modulo 53. -/
def e53_3460 : Entry := ⟨((-455,230,-610),(430,665,-70),(490,-370,-505)),4,0,25⟩
/-- Rotation entry 3461 in the panel certificates modulo 53. -/
def e53_3461 : Entry := ⟨((-670,-215,370),(295,-730,110),(-310,-230,-695)),4,0,48⟩
/-- Rotation entry 3462 in the panel certificates modulo 53. -/
def e53_3462 : Entry := ⟨((-660,-180,-405),(387,120,-684),(216,-765,-12)),0,2,36⟩
/-- Rotation entry 3463 in the panel certificates modulo 53. -/
def e53_3463 : Entry := ⟨((-468,-285,576),(324,-720,-93),(555,180,540)),0,2,46⟩
/-- Rotation entry 3464 in the panel certificates modulo 53. -/
def e53_3464 : Entry := ⟨((-420,540,-405),(-540,-555,-180),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 3465 in the panel certificates modulo 53. -/
def e53_3465 : Entry := ⟨((-540,180,-555),(420,-405,-540),(405,660,-180)),0,0,42⟩
/-- Rotation entry 3466 in the panel certificates modulo 53. -/
def e53_3466 : Entry := ⟨((-660,180,-405),(-405,-540,420),(180,-555,-540)),0,0,52⟩
/-- Rotation entry 3467 in the panel certificates modulo 53. -/
def e53_3467 : Entry := ⟨((-695,-110,370),(310,295,670),(230,-730,215)),1,0,5⟩
/-- Rotation entry 3468 in the panel certificates modulo 53. -/
def e53_3468 : Entry := ⟨((-185,70,-770),(70,790,55),(-770,55,190)),1,0,36⟩
/-- Rotation entry 3469 in the panel certificates modulo 53. -/
def e53_3469 : Entry := ⟨((-370,230,665),(-505,-610,-70),(-490,455,-430)),1,0,38⟩
/-- Rotation entry 3470 in the panel certificates modulo 53. -/
def e53_3470 : Entry := ⟨((-540,336,-477),(405,-252,-636),(420,675,0)),0,5,4⟩
/-- Rotation entry 3471 in the panel certificates modulo 53. -/
def e53_3471 : Entry := ⟨((285,684,-288),(-180,363,684),(-720,180,-285)),0,5,17⟩
/-- Rotation entry 3472 in the panel certificates modulo 53. -/
def e53_3472 : Entry := ⟨((-120,180,765),(180,-747,204),(-765,-204,-72)),0,5,19⟩
/-- Rotation entry 3473 in the panel certificates modulo 53. -/
def e53_3473 : Entry := ⟨((-555,540,-180),(-540,-579,-72),(180,-72,-771)),0,5,43⟩
/-- Rotation entry 3474 in the panel certificates modulo 53. -/
def e53_3474 : Entry := ⟨((-180,771,-72),(540,72,-579),(555,180,540)),0,5,46⟩
/-- Rotation entry 3475 in the panel certificates modulo 53. -/
def e53_3475 : Entry := ⟨((-720,324,-93),(-285,-468,576),(-180,-555,-540)),0,5,53⟩
/-- Rotation entry 3476 in the panel certificates modulo 53. -/
def e53_3476 : Entry := ⟨((-106,583,-530),(742,-106,-265),(265,530,530)),4,4,0⟩
/-- Rotation entry 3477 in the panel certificates modulo 53. -/
def e53_3477 : Entry := ⟨((-636,477,0),(477,636,0),(0,0,795)),0,1,0⟩
/-- Rotation entry 3478 in the panel certificates modulo 53. -/
def e53_3478 : Entry := ⟨((0,0,-795),(-420,675,0),(-675,-420,0)),0,0,1⟩
/-- Rotation entry 3479 in the panel certificates modulo 53. -/
def e53_3479 : Entry := ⟨((0,-795,0),(675,0,420),(420,0,-675)),0,0,2⟩
/-- Rotation entry 3480 in the panel certificates modulo 53. -/
def e53_3480 : Entry := ⟨((-180,-765,-120),(720,-120,-315),(-285,180,-720)),0,0,9⟩
/-- Rotation entry 3481 in the panel certificates modulo 53. -/
def e53_3481 : Entry := ⟨((-765,-120,180),(-180,720,-285),(120,315,720)),0,0,25⟩
/-- Rotation entry 3482 in the panel certificates modulo 53. -/
def e53_3482 : Entry := ⟨((-540,555,-180),(420,540,405),(-405,-180,660)),0,0,34⟩
/-- Rotation entry 3483 in the panel certificates modulo 53. -/
def e53_3483 : Entry := ⟨((-540,-180,555),(405,-660,180),(-420,-405,-540)),0,0,39⟩
/-- Rotation entry 3484 in the panel certificates modulo 53. -/
def e53_3484 : Entry := ⟨((-555,-540,-180),(180,-405,660),(540,-420,-405)),0,0,48⟩
/-- Rotation entry 3485 in the panel certificates modulo 53. -/
def e53_3485 : Entry := ⟨((-180,-555,-540),(405,-540,420),(660,180,-405)),0,0,53⟩
/-- Rotation entry 3486 in the panel certificates modulo 53. -/
def e53_3486 : Entry := ⟨((-350,-650,-295),(550,-455,350),(-455,-50,650)),2,0,12⟩
/-- Rotation entry 3487 in the panel certificates modulo 53. -/
def e53_3487 : Entry := ⟨((-665,70,-430),(370,505,-490),(-230,610,455)),2,0,20⟩
/-- Rotation entry 3488 in the panel certificates modulo 53. -/
def e53_3488 : Entry := ⟨((-530,55,590),(530,-310,505),(-265,-730,-170)),2,0,30⟩
/-- Rotation entry 3489 in the panel certificates modulo 53. -/
def e53_3489 : Entry := ⟨((-505,-70,610),(490,430,455),(-370,665,-230)),2,0,35⟩
/-- Rotation entry 3490 in the panel certificates modulo 53. -/
def e53_3490 : Entry := ⟨((315,-720,120),(504,120,-603),(-528,-315,-504)),0,2,14⟩
/-- Rotation entry 3491 in the panel certificates modulo 53. -/
def e53_3491 : Entry := ⟨((93,-720,324),(540,-180,-555),(-576,-285,-468)),0,2,31⟩
/-- Rotation entry 3492 in the panel certificates modulo 53. -/
def e53_3492 : Entry := ⟨((216,-765,-12),(387,120,-684),(-660,-180,-405)),0,2,36⟩
/-- Rotation entry 3493 in the panel certificates modulo 53. -/
def e53_3493 : Entry := ⟨((-636,0,477),(0,795,0),(477,0,636)),0,2,0⟩
/-- Rotation entry 3494 in the panel certificates modulo 53. -/
def e53_3494 : Entry := ⟨((0,-636,477),(0,-477,-636),(-795,0,0)),0,5,0⟩
/-- Rotation entry 3495 in the panel certificates modulo 53. -/
def e53_3495 : Entry := ⟨((-310,530,-505),(-55,530,590),(-730,-265,170)),1,0,2⟩
/-- Rotation entry 3496 in the panel certificates modulo 53. -/
def e53_3496 : Entry := ⟨((-505,170,590),(-310,-730,-55),(-530,265,-530)),1,0,14⟩
/-- Rotation entry 3497 in the panel certificates modulo 53. -/
def e53_3497 : Entry := ⟨((-370,-490,-505),(665,-430,-70),(230,455,-610)),1,0,16⟩
/-- Rotation entry 3498 in the panel certificates modulo 53. -/
def e53_3498 : Entry := ⟨((-310,-55,-730),(505,-590,-170),(-530,-530,265)),1,0,17⟩
/-- Rotation entry 3499 in the panel certificates modulo 53. -/
def e53_3499 : Entry := ⟨((-265,170,-730),(530,-505,-310),(530,590,-55)),1,0,30⟩
/-- Rotation entry 3500 in the panel certificates modulo 53. -/
def e53_3500 : Entry := ⟨((-770,-185,70),(190,-770,55),(55,70,790)),1,0,31⟩
/-- Rotation entry 3501 in the panel certificates modulo 53. -/
def e53_3501 : Entry := ⟨((-505,-610,-70),(-370,230,665),(490,-455,430)),1,0,38⟩
/-- Rotation entry 3502 in the panel certificates modulo 53. -/
def e53_3502 : Entry := ⟨((-425,-170,-650),(670,-50,-425),(-50,775,-170)),1,0,50⟩
/-- Rotation entry 3503 in the panel certificates modulo 53. -/
def e53_3503 : Entry := ⟨((-747,180,204),(180,-120,765),(-204,-765,-72)),0,2,12⟩
/-- Rotation entry 3504 in the panel certificates modulo 53. -/
def e53_3504 : Entry := ⟨((-528,315,-504),(-504,120,603),(315,720,120)),0,2,20⟩
/-- Rotation entry 3505 in the panel certificates modulo 53. -/
def e53_3505 : Entry := ⟨((-72,-180,-771),(579,-540,72),(540,555,-180)),0,2,35⟩
/-- Rotation entry 3506 in the panel certificates modulo 53. -/
def e53_3506 : Entry := ⟨((-106,530,-583),(490,505,370),(-617,310,394)),1,2,27⟩
/-- Rotation entry 3507 in the panel certificates modulo 53. -/
def e53_3507 : Entry := ⟨((-230,-455,610),(-665,430,70),(-370,-490,-505)),1,0,16⟩
/-- Rotation entry 3508 in the panel certificates modulo 53. -/
def e53_3508 : Entry := ⟨((-170,-425,-650),(-50,670,-425),(775,-50,-170)),1,0,35⟩
/-- Rotation entry 3509 in the panel certificates modulo 53. -/
def e53_3509 : Entry := ⟨((-55,-730,-310),(530,-265,530),(-590,-170,505)),1,0,28⟩
/-- Rotation entry 3510 in the panel certificates modulo 53. -/
def e53_3510 : Entry := ⟨((-285,720,-180),(-684,-180,363),(-288,-285,-684)),0,2,11⟩
/-- Rotation entry 3511 in the panel certificates modulo 53. -/
def e53_3511 : Entry := ⟨((-730,-265,170),(55,-530,-590),(310,-530,505)),1,0,2⟩
/-- Rotation entry 3512 in the panel certificates modulo 53. -/
def e53_3512 : Entry := ⟨((-455,-50,-650),(-350,-650,295),(550,-455,-350)),1,0,11⟩
/-- Rotation entry 3513 in the panel certificates modulo 53. -/
def e53_3513 : Entry := ⟨((-50,-455,-650),(-650,-350,295),(-455,550,-350)),1,0,20⟩
/-- Rotation entry 3514 in the panel certificates modulo 53. -/
def e53_3514 : Entry := ⟨((-50,670,-425),(-170,-425,-650),(-775,50,170)),1,0,35⟩
/-- Rotation entry 3515 in the panel certificates modulo 53. -/
def e53_3515 : Entry := ⟨((-505,-610,-70),(-370,230,665),(-490,455,-430)),1,0,38⟩
/-- Rotation entry 3516 in the panel certificates modulo 53. -/
def e53_3516 : Entry := ⟨((-670,425,50),(-50,-170,775),(-425,-650,-170)),1,0,44⟩
/-- Rotation entry 3517 in the panel certificates modulo 53. -/
def e53_3517 : Entry := ⟨((-324,720,93),(555,180,540),(-468,-285,576)),0,2,46⟩
/-- Rotation entry 3518 in the panel certificates modulo 53. -/
def e53_3518 : Entry := ⟨((-180,-720,-285),(-540,-93,576),(-555,324,-468)),0,5,23⟩
/-- Rotation entry 3519 in the panel certificates modulo 53. -/
def e53_3519 : Entry := ⟨((-555,468,324),(180,-285,720),(540,576,93)),0,5,27⟩
/-- Rotation entry 3520 in the panel certificates modulo 53. -/
def e53_3520 : Entry := ⟨((-405,-420,-540),(-252,675,-336),(636,0,-477)),0,2,51⟩
/-- Rotation entry 3521 in the panel certificates modulo 53. -/
def e53_3521 : Entry := ⟨((170,50,-775),(650,425,170),(-425,670,-50)),1,0,52⟩
/-- Rotation entry 3522 in the panel certificates modulo 53. -/
def e53_3522 : Entry := ⟨((-405,-420,-540),(636,0,-477),(-252,675,-336)),0,2,51⟩
/-- Rotation entry 3523 in the panel certificates modulo 53. -/
def e53_3523 : Entry := ⟨((-574,-550,-7),(430,-455,490),(-343,350,626)),1,2,46⟩
/-- Rotation entry 3524 in the panel certificates modulo 53. -/
def e53_3524 : Entry := ⟨((0,-477,-636),(0,-636,477),(795,0,0)),0,5,0⟩
/-- Rotation entry 3525 in the panel certificates modulo 53. -/
def e53_3525 : Entry := ⟨((-180,-120,-765),(-285,-720,180),(720,-315,-120)),0,0,6⟩
/-- Rotation entry 3526 in the panel certificates modulo 53. -/
def e53_3526 : Entry := ⟨((-120,765,-180),(-315,120,720),(-720,-180,-285)),0,0,15⟩
/-- Rotation entry 3527 in the panel certificates modulo 53. -/
def e53_3527 : Entry := ⟨((295,310,-670),(110,695,370),(-730,230,-215)),2,0,14⟩
/-- Rotation entry 3528 in the panel certificates modulo 53. -/
def e53_3528 : Entry := ⟨((-730,110,295),(230,695,310),(215,-370,670)),2,0,38⟩
/-- Rotation entry 3529 in the panel certificates modulo 53. -/
def e53_3529 : Entry := ⟨((-610,-505,70),(-230,370,665),(-455,490,-430)),2,0,51⟩
/-- Rotation entry 3530 in the panel certificates modulo 53. -/
def e53_3530 : Entry := ⟨((-695,310,230),(-110,295,-730),(-370,-670,-215)),2,0,52⟩
/-- Rotation entry 3531 in the panel certificates modulo 53. -/
def e53_3531 : Entry := ⟨((-387,-660,-216),(-120,-180,765),(-684,405,-12)),0,2,13⟩
/-- Rotation entry 3532 in the panel certificates modulo 53. -/
def e53_3532 : Entry := ⟨((-765,-120,180),(-72,765,204),(-204,180,-747)),0,2,25⟩
/-- Rotation entry 3533 in the panel certificates modulo 53. -/
def e53_3533 : Entry := ⟨((-636,-405,252),(477,-540,336),(0,420,675)),0,2,30⟩
/-- Rotation entry 3534 in the panel certificates modulo 53. -/
def e53_3534 : Entry := ⟨((-576,-285,-468),(-93,720,-324),(540,-180,-555)),0,2,31⟩
/-- Rotation entry 3535 in the panel certificates modulo 53. -/
def e53_3535 : Entry := ⟨((-742,265,-106),(106,530,583),(-265,-530,530)),3,2,0⟩
/-- Rotation entry 3536 in the panel certificates modulo 53. -/
def e53_3536 : Entry := ⟨((-180,720,-285),(-765,-120,180),(-120,-315,-720)),0,0,25⟩
/-- Rotation entry 3537 in the panel certificates modulo 53. -/
def e53_3537 : Entry := ⟨((-555,-180,-540),(-540,405,420),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 3538 in the panel certificates modulo 53. -/
def e53_3538 : Entry := ⟨((-741,0,-288),(0,-795,0),(-288,0,741)),0,2,3⟩
/-- Rotation entry 3539 in the panel certificates modulo 53. -/
def e53_3539 : Entry := ⟨((154,550,-553),(350,455,550),(-697,350,154)),2,2,26⟩
/-- Rotation entry 3540 in the panel certificates modulo 53. -/
def e53_3540 : Entry := ⟨((-530,265,530),(505,-170,590),(-310,-730,55)),2,0,13⟩
/-- Rotation entry 3541 in the panel certificates modulo 53. -/
def e53_3541 : Entry := ⟨((-610,230,-455),(-359,310,638),(-362,-695,134)),2,2,11⟩
/-- Rotation entry 3542 in the panel certificates modulo 53. -/
def e53_3542 : Entry := ⟨((-747,-180,204),(-204,765,-72),(180,120,765)),0,2,6⟩
/-- Rotation entry 3543 in the panel certificates modulo 53. -/
def e53_3543 : Entry := ⟨((-120,-720,315),(180,285,720),(765,-180,-120)),0,0,21⟩
/-- Rotation entry 3544 in the panel certificates modulo 53. -/
def e53_3544 : Entry := ⟨((-180,-555,540),(660,180,405),(405,-540,-420)),0,0,36⟩
/-- Rotation entry 3545 in the panel certificates modulo 53. -/
def e53_3545 : Entry := ⟨((-230,-215,-730),(-695,370,110),(-310,-670,295)),2,0,8⟩
/-- Rotation entry 3546 in the panel certificates modulo 53. -/
def e53_3546 : Entry := ⟨((-730,-55,310),(-265,530,-530),(170,590,505)),2,0,10⟩
/-- Rotation entry 3547 in the panel certificates modulo 53. -/
def e53_3547 : Entry := ⟨((-170,-425,650),(775,-50,170),(50,-670,-425)),2,0,41⟩
/-- Rotation entry 3548 in the panel certificates modulo 53. -/
def e53_3548 : Entry := ⟨((-540,180,555),(72,771,-180),(-579,-72,-540)),0,1,31⟩
/-- Rotation entry 3549 in the panel certificates modulo 53. -/
def e53_3549 : Entry := ⟨((-765,120,180),(-12,-684,405),(-216,-387,-660)),0,4,23⟩
/-- Rotation entry 3550 in the panel certificates modulo 53. -/
def e53_3550 : Entry := ⟨((180,-765,-120),(720,120,315),(285,180,-720)),0,0,8⟩
/-- Rotation entry 3551 in the panel certificates modulo 53. -/
def e53_3551 : Entry := ⟨((120,-765,-180),(720,180,-285),(315,-120,720)),0,0,16⟩
/-- Rotation entry 3552 in the panel certificates modulo 53. -/
def e53_3552 : Entry := ⟨((-665,430,-70),(230,455,610),(-370,-490,505)),2,0,15⟩
/-- Rotation entry 3553 in the panel certificates modulo 53. -/
def e53_3553 : Entry := ⟨((-490,-430,-455),(-370,665,-230),(-505,-70,610)),2,0,35⟩
/-- Rotation entry 3554 in the panel certificates modulo 53. -/
def e53_3554 : Entry := ⟨((-27,-336,720),(720,-315,-120),(-336,-648,-315)),0,1,6⟩
/-- Rotation entry 3555 in the panel certificates modulo 53. -/
def e53_3555 : Entry := ⟨((-204,-72,-765),(180,765,-120),(747,-204,-180)),0,1,10⟩
/-- Rotation entry 3556 in the panel certificates modulo 53. -/
def e53_3556 : Entry := ⟨((288,-684,285),(-285,180,720),(-684,-363,-180)),0,4,10⟩
/-- Rotation entry 3557 in the panel certificates modulo 53. -/
def e53_3557 : Entry := ⟨((-405,-660,-180),(684,-387,-120),(12,-216,765)),0,4,31⟩
/-- Rotation entry 3558 in the panel certificates modulo 53. -/
def e53_3558 : Entry := ⟨((-650,-350,-295),(455,-550,-350),(-50,-455,650)),2,0,19⟩
/-- Rotation entry 3559 in the panel certificates modulo 53. -/
def e53_3559 : Entry := ⟨((-265,530,-530),(106,583,530),(-742,-106,265)),2,1,0⟩
/-- Rotation entry 3560 in the panel certificates modulo 53. -/
def e53_3560 : Entry := ⟨((-720,-315,120),(-180,120,-765),(-285,720,180)),0,0,12⟩
/-- Rotation entry 3561 in the panel certificates modulo 53. -/
def e53_3561 : Entry := ⟨((-540,-555,-180),(-420,540,-405),(-405,180,660)),0,0,41⟩
/-- Rotation entry 3562 in the panel certificates modulo 53. -/
def e53_3562 : Entry := ⟨((-50,-425,-670),(-775,170,-50),(-170,-650,425)),2,0,31⟩
/-- Rotation entry 3563 in the panel certificates modulo 53. -/
def e53_3563 : Entry := ⟨((-790,-55,70),(55,190,770),(70,-770,185)),2,0,45⟩
/-- Rotation entry 3564 in the panel certificates modulo 53. -/
def e53_3564 : Entry := ⟨((265,530,530),(106,530,-583),(-742,265,106)),4,3,0⟩
/-- Rotation entry 3565 in the panel certificates modulo 53. -/
def e53_3565 : Entry := ⟨((0,795,0),(-636,0,477),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 3566 in the panel certificates modulo 53. -/
def e53_3566 : Entry := ⟨((405,420,-540),(180,540,555),(-660,405,-180)),0,0,32⟩
/-- Rotation entry 3567 in the panel certificates modulo 53. -/
def e53_3567 : Entry := ⟨((-530,590,-55),(265,170,-730),(530,505,310)),4,0,30⟩
/-- Rotation entry 3568 in the panel certificates modulo 53. -/
def e53_3568 : Entry := ⟨((185,70,-770),(70,-790,-55),(-770,-55,-190)),4,0,33⟩
/-- Rotation entry 3569 in the panel certificates modulo 53. -/
def e53_3569 : Entry := ⟨((-110,-295,-730),(-695,-310,230),(-370,670,-215)),4,0,36⟩
/-- Rotation entry 3570 in the panel certificates modulo 53. -/
def e53_3570 : Entry := ⟨((190,770,-55),(770,-185,70),(55,-70,-790)),4,0,38⟩
/-- Rotation entry 3571 in the panel certificates modulo 53. -/
def e53_3571 : Entry := ⟨((-765,180,120),(-216,-660,-387),(-12,405,-684)),0,3,21⟩
/-- Rotation entry 3572 in the panel certificates modulo 53. -/
def e53_3572 : Entry := ⟨((-504,315,-528),(-120,-720,-315),(-603,-120,504)),0,3,22⟩
/-- Rotation entry 3573 in the panel certificates modulo 53. -/
def e53_3573 : Entry := ⟨((180,720,285),(363,180,-684),(-684,285,-288)),0,3,23⟩
/-- Rotation entry 3574 in the panel certificates modulo 53. -/
def e53_3574 : Entry := ⟨((72,765,204),(204,180,-747),(-765,120,-180)),0,3,24⟩
/-- Rotation entry 3575 in the panel certificates modulo 53. -/
def e53_3575 : Entry := ⟨((-768,180,99),(180,405,660),(-99,-660,432)),0,3,43⟩
/-- Rotation entry 3576 in the panel certificates modulo 53. -/
def e53_3576 : Entry := ⟨((-189,420,-648),(552,540,189),(540,-405,-420)),0,3,46⟩
/-- Rotation entry 3577 in the panel certificates modulo 53. -/
def e53_3577 : Entry := ⟨((-660,-180,405),(387,120,684),(-216,765,-12)),0,3,53⟩
/-- Rotation entry 3578 in the panel certificates modulo 53. -/
def e53_3578 : Entry := ⟨((0,420,675),(0,-675,420),(-795,0,0)),0,0,30⟩
/-- Rotation entry 3579 in the panel certificates modulo 53. -/
def e53_3579 : Entry := ⟨((-530,-265,530),(590,-170,505),(-55,730,310)),4,0,21⟩
/-- Rotation entry 3580 in the panel certificates modulo 53. -/
def e53_3580 : Entry := ⟨((-490,505,370),(455,610,-230),(430,-70,665)),4,0,22⟩
/-- Rotation entry 3581 in the panel certificates modulo 53. -/
def e53_3581 : Entry := ⟨((370,695,110),(215,-230,730),(-670,310,295)),4,0,28⟩
/-- Rotation entry 3582 in the panel certificates modulo 53. -/
def e53_3582 : Entry := ⟨((-770,-55,-190),(185,70,-770),(-70,790,55)),4,0,33⟩
/-- Rotation entry 3583 in the panel certificates modulo 53. -/
def e53_3583 : Entry := ⟨((-771,180,-72),(72,540,579),(-180,-555,540)),0,3,36⟩
/-- Rotation entry 3584 in the panel certificates modulo 53. -/
def e53_3584 : Entry := ⟨((-552,-540,-189),(540,-405,-420),(-189,420,-648)),0,3,46⟩
/-- Rotation entry 3585 in the panel certificates modulo 53. -/
def e53_3585 : Entry := ⟨((-502,610,-89),(-55,70,790),(614,505,-2)),4,3,38⟩
/-- Rotation entry 3586 in the panel certificates modulo 53. -/
def e53_3586 : Entry := ⟨((-265,-530,-530),(742,-265,-106),(106,530,-583)),4,3,0⟩
/-- Rotation entry 3587 in the panel certificates modulo 53. -/
def e53_3587 : Entry := ⟨((55,-70,-790),(770,-185,70),(190,770,-55)),4,0,38⟩
/-- Rotation entry 3588 in the panel certificates modulo 53. -/
def e53_3588 : Entry := ⟨((-285,-288,-684),(-180,-684,363),(720,-285,-180)),0,5,20⟩
/-- Rotation entry 3589 in the panel certificates modulo 53. -/
def e53_3589 : Entry := ⟨((120,720,-315),(-315,336,648),(-720,-27,-336)),0,5,21⟩
/-- Rotation entry 3590 in the panel certificates modulo 53. -/
def e53_3590 : Entry := ⟨((180,720,285),(-540,-93,576),(-555,324,-468)),0,5,23⟩
/-- Rotation entry 3591 in the panel certificates modulo 53. -/
def e53_3591 : Entry := ⟨((-720,-336,27),(315,-648,336),(-120,315,720)),0,5,24⟩
/-- Rotation entry 3592 in the panel certificates modulo 53. -/
def e53_3592 : Entry := ⟨((-315,-336,-648),(720,-27,-336),(120,-720,315)),0,5,28⟩
/-- Rotation entry 3593 in the panel certificates modulo 53. -/
def e53_3593 : Entry := ⟨((-540,-72,579),(555,180,540),(-180,771,-72)),0,5,46⟩
/-- Rotation entry 3594 in the panel certificates modulo 53. -/
def e53_3594 : Entry := ⟨((295,110,-730),(670,-370,215),(-310,-695,-230)),4,0,46⟩
/-- Rotation entry 3595 in the panel certificates modulo 53. -/
def e53_3595 : Entry := ⟨((285,-288,-684),(720,285,180),(-180,684,-363)),0,5,13⟩
/-- Rotation entry 3596 in the panel certificates modulo 53. -/
def e53_3596 : Entry := ⟨((180,99,-768),(660,-432,99),(405,660,180)),0,5,31⟩
/-- Rotation entry 3597 in the panel certificates modulo 53. -/
def e53_3597 : Entry := ⟨((-405,180,-660),(180,768,99),(-660,99,432)),0,5,35⟩
/-- Rotation entry 3598 in the panel certificates modulo 53. -/
def e53_3598 : Entry := ⟨((555,180,-540),(180,660,405),(-540,405,-420)),0,0,49⟩
/-- Rotation entry 3599 in the panel certificates modulo 53. -/
def e53_3599 : Entry := ⟨((295,518,-526),(670,50,425),(-310,601,418)),4,5,43⟩
/-- Rotation entry 3600 in the panel certificates modulo 53. -/
def e53_3600 : Entry := ⟨((-650,26,-457),(50,793,-26),(455,-50,-650)),4,5,6⟩
/-- Rotation entry 3601 in the panel certificates modulo 53. -/
def e53_3601 : Entry := ⟨((180,-540,-555),(660,405,-180),(-405,420,-540)),0,0,37⟩
/-- Rotation entry 3602 in the panel certificates modulo 53. -/
def e53_3602 : Entry := ⟨((310,-55,-730),(530,-530,265),(-505,-590,-170)),4,0,16⟩
/-- Rotation entry 3603 in the panel certificates modulo 53. -/
def e53_3603 : Entry := ⟨((-555,-324,468),(180,-720,-285),(-540,93,-576)),0,5,26⟩
/-- Rotation entry 3604 in the panel certificates modulo 53. -/
def e53_3604 : Entry := ⟨((-795,0,0),(0,-741,-288),(0,288,-741)),0,5,30⟩
/-- Rotation entry 3605 in the panel certificates modulo 53. -/
def e53_3605 : Entry := ⟨((-106,-265,-742),(583,-530,106),(530,530,-265)),1,3,0⟩
/-- Rotation entry 3606 in the panel certificates modulo 53. -/
def e53_3606 : Entry := ⟨((-265,-530,-530),(170,505,-590),(-730,310,55)),4,0,11⟩
/-- Rotation entry 3607 in the panel certificates modulo 53. -/
def e53_3607 : Entry := ⟨((-650,350,-295),(50,-455,-650),(455,550,-350)),4,0,13⟩
/-- Rotation entry 3608 in the panel certificates modulo 53. -/
def e53_3608 : Entry := ⟨((-505,-490,-370),(610,-455,-230),(-70,-430,665)),1,0,10⟩
/-- Rotation entry 3609 in the panel certificates modulo 53. -/
def e53_3609 : Entry := ⟨((-670,-310,-295),(215,230,-730),(370,-695,-110)),1,0,21⟩
/-- Rotation entry 3610 in the panel certificates modulo 53. -/
def e53_3610 : Entry := ⟨((-675,420,0),(336,540,477),(-252,-405,636)),0,3,4⟩
/-- Rotation entry 3611 in the panel certificates modulo 53. -/
def e53_3611 : Entry := ⟨((-747,180,-204),(204,765,-72),(-180,120,765)),0,3,11⟩
/-- Rotation entry 3612 in the panel certificates modulo 53. -/
def e53_3612 : Entry := ⟨((-387,660,216),(684,405,-12),(120,-180,765)),0,3,20⟩
/-- Rotation entry 3613 in the panel certificates modulo 53. -/
def e53_3613 : Entry := ⟨((-180,-720,-285),(363,180,-684),(-684,285,-288)),0,3,23⟩
/-- Rotation entry 3614 in the panel certificates modulo 53. -/
def e53_3614 : Entry := ⟨((-315,-648,336),(-120,-315,-720),(-720,336,-27)),0,5,25⟩
/-- Rotation entry 3615 in the panel certificates modulo 53. -/
def e53_3615 : Entry := ⟨((-50,793,-26),(-650,-26,457),(-455,-50,-650)),1,5,11⟩
/-- Rotation entry 3616 in the panel certificates modulo 53. -/
def e53_3616 : Entry := ⟨((-455,550,-350),(-350,154,697),(550,553,154)),1,5,20⟩
/-- Rotation entry 3617 in the panel certificates modulo 53. -/
def e53_3617 : Entry := ⟨((-670,-295,-310),(-50,-518,601),(-425,526,418)),1,5,23⟩
/-- Rotation entry 3618 in the panel certificates modulo 53. -/
def e53_3618 : Entry := ⟨((-530,530,-265),(-106,265,742),(-583,-530,106)),4,2,0⟩
/-- Rotation entry 3619 in the panel certificates modulo 53. -/
def e53_3619 : Entry := ⟨((-490,-455,430),(-505,610,70),(-370,-230,-665)),4,0,31⟩
/-- Rotation entry 3620 in the panel certificates modulo 53. -/
def e53_3620 : Entry := ⟨((-336,-315,-648),(-27,720,-336),(-720,120,315)),0,2,9⟩
/-- Rotation entry 3621 in the panel certificates modulo 53. -/
def e53_3621 : Entry := ⟨((-285,180,-720),(576,540,-93),(468,-555,-324)),0,3,9⟩
/-- Rotation entry 3622 in the panel certificates modulo 53. -/
def e53_3622 : Entry := ⟨((-405,660,180),(-180,99,-768),(-660,-432,99)),0,5,38⟩
/-- Rotation entry 3623 in the panel certificates modulo 53. -/
def e53_3623 : Entry := ⟨((215,230,-730),(-370,695,110),(-670,-310,-295)),1,0,21⟩
/-- Rotation entry 3624 in the panel certificates modulo 53. -/
def e53_3624 : Entry := ⟨((-650,455,50),(350,550,-455),(-295,-350,-650)),4,0,27⟩
/-- Rotation entry 3625 in the panel certificates modulo 53. -/
def e53_3625 : Entry := ⟨((-265,742,106),(170,169,-758),(-730,-230,-215)),4,5,20⟩
/-- Rotation entry 3626 in the panel certificates modulo 53. -/
def e53_3626 : Entry := ⟨((0,-795,0),(477,0,-636),(-636,0,-477)),0,3,0⟩
/-- Rotation entry 3627 in the panel certificates modulo 53. -/
def e53_3627 : Entry := ⟨((-455,-650,-50),(-550,350,455),(-350,295,-650)),1,0,8⟩
/-- Rotation entry 3628 in the panel certificates modulo 53. -/
def e53_3628 : Entry := ⟨((-387,120,684),(216,765,-12),(-660,180,-405)),0,2,52⟩
/-- Rotation entry 3629 in the panel certificates modulo 53. -/
def e53_3629 : Entry := ⟨((-720,315,120),(120,504,-603),(315,528,504)),0,5,6⟩
/-- Rotation entry 3630 in the panel certificates modulo 53. -/
def e53_3630 : Entry := ⟨((-405,-660,-180),(-420,405,-540),(-540,180,555)),0,0,31⟩
/-- Rotation entry 3631 in the panel certificates modulo 53. -/
def e53_3631 : Entry := ⟨((-391,650,-238),(590,170,-505),(362,425,566)),1,2,28⟩
/-- Rotation entry 3632 in the panel certificates modulo 53. -/
def e53_3632 : Entry := ⟨((530,530,265),(265,-530,530),(-530,265,530)),2,0,0⟩
/-- Rotation entry 3633 in the panel certificates modulo 53. -/
def e53_3633 : Entry := ⟨((-420,675,0),(0,0,-795),(675,420,0)),0,0,1⟩
/-- Rotation entry 3634 in the panel certificates modulo 53. -/
def e53_3634 : Entry := ⟨((420,675,0),(675,-420,0),(0,0,795)),0,0,4⟩
/-- Rotation entry 3635 in the panel certificates modulo 53. -/
def e53_3635 : Entry := ⟨((-540,405,420),(-555,-180,-540),(180,660,-405)),0,0,46⟩
/-- Rotation entry 3636 in the panel certificates modulo 53. -/
def e53_3636 : Entry := ⟨((-180,405,660),(540,-420,405),(-555,-540,180)),0,0,50⟩
/-- Rotation entry 3637 in the panel certificates modulo 53. -/
def e53_3637 : Entry := ⟨((405,420,540),(660,-405,-180),(-180,-540,555)),0,0,51⟩
/-- Rotation entry 3638 in the panel certificates modulo 53. -/
def e53_3638 : Entry := ⟨((-265,530,530),(-730,-55,-310),(170,590,-505)),1,0,9⟩
/-- Rotation entry 3639 in the panel certificates modulo 53. -/
def e53_3639 : Entry := ⟨((505,370,490),(610,-230,-455),(70,-665,430)),1,0,12⟩
/-- Rotation entry 3640 in the panel certificates modulo 53. -/
def e53_3640 : Entry := ⟨((530,530,-265),(505,-590,-170),(310,55,730)),1,0,17⟩
/-- Rotation entry 3641 in the panel certificates modulo 53. -/
def e53_3641 : Entry := ⟨((670,370,-215),(295,-110,730),(-310,695,230)),1,0,47⟩
/-- Rotation entry 3642 in the panel certificates modulo 53. -/
def e53_3642 : Entry := ⟨((650,425,170),(170,50,-775),(425,-670,50)),1,0,52⟩
/-- Rotation entry 3643 in the panel certificates modulo 53. -/
def e53_3643 : Entry := ⟨((180,204,747),(120,-765,180),(-765,-72,204)),0,5,15⟩
/-- Rotation entry 3644 in the panel certificates modulo 53. -/
def e53_3644 : Entry := ⟨((0,636,-477),(-420,-405,-540),(-675,252,336)),0,5,39⟩
/-- Rotation entry 3645 in the panel certificates modulo 53. -/
def e53_3645 : Entry := ⟨((-180,405,-660),(-765,12,216),(120,684,387)),0,5,48⟩
/-- Rotation entry 3646 in the panel certificates modulo 53. -/
def e53_3646 : Entry := ⟨((-180,540,-555),(-720,93,324),(285,576,468)),0,5,54⟩
/-- Rotation entry 3647 in the panel certificates modulo 53. -/
def e53_3647 : Entry := ⟨((-70,-430,665),(-610,455,230),(505,490,370)),1,0,10⟩
/-- Rotation entry 3648 in the panel certificates modulo 53. -/
def e53_3648 : Entry := ⟨((-285,-468,576),(-720,324,-93),(180,555,540)),0,5,53⟩
/-- Rotation entry 3649 in the panel certificates modulo 53. -/
def e53_3649 : Entry := ⟨((-425,-50,670),(-650,-170,-425),(-170,775,-50)),1,0,37⟩
/-- Rotation entry 3650 in the panel certificates modulo 53. -/
def e53_3650 : Entry := ⟨((530,265,530),(310,-730,55),(-505,-170,590)),3,0,20⟩
/-- Rotation entry 3651 in the panel certificates modulo 53. -/
def e53_3651 : Entry := ⟨((55,-70,790),(-190,-770,-55),(-770,185,70)),3,0,39⟩
/-- Rotation entry 3652 in the panel certificates modulo 53. -/
def e53_3652 : Entry := ⟨((-790,70,-55),(70,185,-770),(55,770,190)),3,0,47⟩
/-- Rotation entry 3653 in the panel certificates modulo 53. -/
def e53_3653 : Entry := ⟨((185,70,770),(770,55,-190),(70,-790,55)),3,0,52⟩
/-- Rotation entry 3654 in the panel certificates modulo 53. -/
def e53_3654 : Entry := ⟨((-370,670,215),(110,295,-730),(695,310,230)),3,0,53⟩
/-- Rotation entry 3655 in the panel certificates modulo 53. -/
def e53_3655 : Entry := ⟨((-27,720,-336),(-336,-315,-648),(720,-120,-315)),0,2,9⟩
/-- Rotation entry 3656 in the panel certificates modulo 53. -/
def e53_3656 : Entry := ⟨((-285,180,720),(468,-555,324),(-576,-540,-93)),0,2,10⟩
/-- Rotation entry 3657 in the panel certificates modulo 53. -/
def e53_3657 : Entry := ⟨((-93,-540,576),(-720,-180,-285),(-324,555,468)),0,2,15⟩
/-- Rotation entry 3658 in the panel certificates modulo 53. -/
def e53_3658 : Entry := ⟨((252,675,336),(-405,420,-540),(636,0,-477)),0,2,37⟩
/-- Rotation entry 3659 in the panel certificates modulo 53. -/
def e53_3659 : Entry := ⟨((576,-285,468),(540,180,-555),(93,720,324)),0,2,39⟩
/-- Rotation entry 3660 in the panel certificates modulo 53. -/
def e53_3660 : Entry := ⟨((-120,603,504),(315,504,-528),(720,-120,315)),0,5,10⟩
/-- Rotation entry 3661 in the panel certificates modulo 53. -/
def e53_3661 : Entry := ⟨((-180,660,-405),(-540,-405,-420),(555,-180,-540)),0,0,47⟩
/-- Rotation entry 3662 in the panel certificates modulo 53. -/
def e53_3662 : Entry := ⟨((-295,350,650),(-350,550,-455),(-650,-455,-50)),1,0,22⟩
/-- Rotation entry 3663 in the panel certificates modulo 53. -/
def e53_3663 : Entry := ⟨((-55,730,-310),(590,-170,-505),(530,265,530)),3,0,22⟩
/-- Rotation entry 3664 in the panel certificates modulo 53. -/
def e53_3664 : Entry := ⟨((-695,230,310),(370,215,670),(110,730,-295)),3,0,37⟩
/-- Rotation entry 3665 in the panel certificates modulo 53. -/
def e53_3665 : Entry := ⟨((477,0,636),(336,-675,-252),(540,420,-405)),0,2,43⟩
/-- Rotation entry 3666 in the panel certificates modulo 53. -/
def e53_3666 : Entry := ⟨((70,505,610),(430,490,-455),(665,-370,230)),1,0,48⟩
/-- Rotation entry 3667 in the panel certificates modulo 53. -/
def e53_3667 : Entry := ⟨((70,770,-185),(55,-190,-770),(790,-55,70)),3,0,48⟩
/-- Rotation entry 3668 in the panel certificates modulo 53. -/
def e53_3668 : Entry := ⟨((-648,315,336),(-336,-720,27),(-315,120,-720)),0,2,16⟩
/-- Rotation entry 3669 in the panel certificates modulo 53. -/
def e53_3669 : Entry := ⟨((-70,505,-610),(665,370,230),(-430,490,455)),3,0,43⟩
/-- Rotation entry 3670 in the panel certificates modulo 53. -/
def e53_3670 : Entry := ⟨((-285,-180,720),(-468,-555,-324),(-576,540,-93)),0,2,8⟩
/-- Rotation entry 3671 in the panel certificates modulo 53. -/
def e53_3671 : Entry := ⟨((-12,405,684),(765,-180,120),(-216,-660,387)),0,2,22⟩
/-- Rotation entry 3672 in the panel certificates modulo 53. -/
def e53_3672 : Entry := ⟨((555,468,324),(540,-576,-93),(-180,-285,720)),0,5,22⟩
/-- Rotation entry 3673 in the panel certificates modulo 53. -/
def e53_3673 : Entry := ⟨((-518,-50,601),(-295,-670,-310),(-526,425,-418)),1,2,15⟩
/-- Rotation entry 3674 in the panel certificates modulo 53. -/
def e53_3674 : Entry := ⟨((-713,310,166),(-230,-695,310),(-266,-230,-713)),1,2,39⟩
/-- Rotation entry 3675 in the panel certificates modulo 53. -/
def e53_3675 : Entry := ⟨((-265,-530,530),(-742,106,-265),(-106,583,530)),3,4,0⟩
/-- Rotation entry 3676 in the panel certificates modulo 53. -/
def e53_3676 : Entry := ⟨((-405,-540,420),(-660,180,-405),(-180,555,540)),0,0,52⟩
/-- Rotation entry 3677 in the panel certificates modulo 53. -/
def e53_3677 : Entry := ⟨((230,730,215),(310,-295,670),(-695,110,370)),3,0,11⟩
/-- Rotation entry 3678 in the panel certificates modulo 53. -/
def e53_3678 : Entry := ⟨((315,-120,720),(336,720,-27),(-648,315,336)),0,2,16⟩
/-- Rotation entry 3679 in the panel certificates modulo 53. -/
def e53_3679 : Entry := ⟨((530,-55,590),(530,-310,-505),(265,730,-170)),1,0,29⟩
/-- Rotation entry 3680 in the panel certificates modulo 53. -/
def e53_3680 : Entry := ⟨((-730,110,-295),(230,695,-310),(-215,370,670)),1,0,39⟩
/-- Rotation entry 3681 in the panel certificates modulo 53. -/
def e53_3681 : Entry := ⟨((-455,350,550),(650,295,350),(50,-650,455)),3,0,16⟩
/-- Rotation entry 3682 in the panel certificates modulo 53. -/
def e53_3682 : Entry := ⟨((-730,-215,230),(-295,670,-310),(110,370,695)),3,0,17⟩
/-- Rotation entry 3683 in the panel certificates modulo 53. -/
def e53_3683 : Entry := ⟨((-27,336,-720),(-720,-315,-120),(-336,648,315)),0,4,11⟩
/-- Rotation entry 3684 in the panel certificates modulo 53. -/
def e53_3684 : Entry := ⟨((504,603,120),(528,-504,315),(315,-120,-720)),0,4,15⟩
/-- Rotation entry 3685 in the panel certificates modulo 53. -/
def e53_3685 : Entry := ⟨((684,288,285),(180,285,-720),(-363,684,180)),0,4,22⟩
/-- Rotation entry 3686 in the panel certificates modulo 53. -/
def e53_3686 : Entry := ⟨((-477,336,-540),(636,252,-405),(0,675,420)),0,4,29⟩
/-- Rotation entry 3687 in the panel certificates modulo 53. -/
def e53_3687 : Entry := ⟨((-405,540,-420),(252,-336,-675),(636,477,0)),0,4,53⟩
/-- Rotation entry 3688 in the panel certificates modulo 53. -/
def e53_3688 : Entry := ⟨((-727,70,314),(-86,-790,-23),(-310,55,-730)),3,2,15⟩
/-- Rotation entry 3689 in the panel certificates modulo 53. -/
def e53_3689 : Entry := ⟨((-180,555,-540),(-405,-540,-420),(660,-180,-405)),0,0,33⟩
/-- Rotation entry 3690 in the panel certificates modulo 53. -/
def e53_3690 : Entry := ⟨((-720,285,180),(93,576,-540),(-324,-468,-555)),0,4,20⟩
/-- Rotation entry 3691 in the panel certificates modulo 53. -/
def e53_3691 : Entry := ⟨((530,530,-265),(-106,-265,-742),(-583,530,-106)),1,3,0⟩
/-- Rotation entry 3692 in the panel certificates modulo 53. -/
def e53_3692 : Entry := ⟨((550,350,-455),(455,-650,50),(350,295,650)),3,0,10⟩
/-- Rotation entry 3693 in the panel certificates modulo 53. -/
def e53_3693 : Entry := ⟨((-730,310,-55),(-170,-505,-590),(265,530,-530)),3,0,12⟩
/-- Rotation entry 3694 in the panel certificates modulo 53. -/
def e53_3694 : Entry := ⟨((-295,670,-310),(-730,-215,230),(-110,-370,-695)),3,0,17⟩
/-- Rotation entry 3695 in the panel certificates modulo 53. -/
def e53_3695 : Entry := ⟨((-350,455,550),(-650,50,-455),(-295,-650,350)),3,0,23⟩
/-- Rotation entry 3696 in the panel certificates modulo 53. -/
def e53_3696 : Entry := ⟨((-204,765,72),(-747,-180,-204),(180,120,-765)),0,3,5⟩
/-- Rotation entry 3697 in the panel certificates modulo 53. -/
def e53_3697 : Entry := ⟨((27,720,-336),(336,-315,-648),(720,120,315)),0,3,8⟩
/-- Rotation entry 3698 in the panel certificates modulo 53. -/
def e53_3698 : Entry := ⟨((670,295,310),(215,-730,230),(-370,110,695)),1,0,23⟩
/-- Rotation entry 3699 in the panel certificates modulo 53. -/
def e53_3699 : Entry := ⟨((-70,790,-55),(610,89,502),(505,2,-614)),3,5,52⟩
/-- Rotation entry 3700 in the panel certificates modulo 53. -/
def e53_3700 : Entry := ⟨((50,650,455),(-455,-350,550),(-650,295,-350)),1,0,18⟩
/-- Rotation entry 3701 in the panel certificates modulo 53. -/
def e53_3701 : Entry := ⟨((-70,770,185),(-55,-190,770),(790,55,70)),1,0,43⟩
/-- Rotation entry 3702 in the panel certificates modulo 53. -/
def e53_3702 : Entry := ⟨((-648,-315,336),(-315,-120,-720),(-336,720,27)),0,2,18⟩
/-- Rotation entry 3703 in the panel certificates modulo 53. -/
def e53_3703 : Entry := ⟨((-387,216,-660),(-684,12,405),(120,765,180)),0,4,17⟩
/-- Rotation entry 3704 in the panel certificates modulo 53. -/
def e53_3704 : Entry := ⟨((-720,285,180),(-93,-576,540),(-324,-468,-555)),0,4,20⟩
/-- Rotation entry 3705 in the panel certificates modulo 53. -/
def e53_3705 : Entry := ⟨((530,505,-310),(-583,370,-394),(-106,490,617)),3,2,29⟩
/-- Rotation entry 3706 in the panel certificates modulo 53. -/
def e53_3706 : Entry := ⟨((-370,490,-505),(-215,-622,-446),(-670,-71,422)),3,5,18⟩
/-- Rotation entry 3707 in the panel certificates modulo 53. -/
def e53_3707 : Entry := ⟨((70,743,274),(505,170,-590),(610,-226,457)),3,5,20⟩
/-- Rotation entry 3708 in the panel certificates modulo 53. -/
def e53_3708 : Entry := ⟨((265,-530,530),(530,530,265),(530,-265,-530)),2,0,0⟩
/-- Rotation entry 3709 in the panel certificates modulo 53. -/
def e53_3709 : Entry := ⟨((742,265,106),(106,-530,583),(265,-530,-530)),1,2,0⟩
/-- Rotation entry 3710 in the panel certificates modulo 53. -/
def e53_3710 : Entry := ⟨((660,-405,-180),(405,420,540),(180,540,-555)),0,0,51⟩
/-- Rotation entry 3711 in the panel certificates modulo 53. -/
def e53_3711 : Entry := ⟨((405,-540,420),(-180,-555,-540),(-660,-180,405)),0,0,53⟩
/-- Rotation entry 3712 in the panel certificates modulo 53. -/
def e53_3712 : Entry := ⟨((550,-455,-350),(-350,-650,295),(-455,-50,-650)),1,0,11⟩
/-- Rotation entry 3713 in the panel certificates modulo 53. -/
def e53_3713 : Entry := ⟨((730,-230,-215),(295,310,670),(110,695,-370)),1,0,13⟩
/-- Rotation entry 3714 in the panel certificates modulo 53. -/
def e53_3714 : Entry := ⟨((-310,-730,-55),(-505,170,590),(530,-265,530)),1,0,14⟩
/-- Rotation entry 3715 in the panel certificates modulo 53. -/
def e53_3715 : Entry := ⟨((-455,-350,550),(50,650,455),(650,-295,350)),1,0,18⟩
/-- Rotation entry 3716 in the panel certificates modulo 53. -/
def e53_3716 : Entry := ⟨((530,-265,530),(55,730,310),(590,170,-505)),1,0,28⟩
/-- Rotation entry 3717 in the panel certificates modulo 53. -/
def e53_3717 : Entry := ⟨((230,-370,665),(-610,-505,-70),(-455,490,430)),1,0,32⟩
/-- Rotation entry 3718 in the panel certificates modulo 53. -/
def e53_3718 : Entry := ⟨((790,70,55),(-55,770,-190),(70,-185,-770)),1,0,49⟩
/-- Rotation entry 3719 in the panel certificates modulo 53. -/
def e53_3719 : Entry := ⟨((425,-526,-418),(50,518,-601),(-670,-295,-310)),1,5,23⟩
/-- Rotation entry 3720 in the panel certificates modulo 53. -/
def e53_3720 : Entry := ⟨((540,-420,405),(-180,405,660),(555,540,-180)),0,0,50⟩
/-- Rotation entry 3721 in the panel certificates modulo 53. -/
def e53_3721 : Entry := ⟨((-110,-695,370),(295,310,670),(-730,230,215)),1,0,13⟩
/-- Rotation entry 3722 in the panel certificates modulo 53. -/
def e53_3722 : Entry := ⟨((70,-185,-770),(790,70,55),(55,-770,190)),1,0,49⟩
/-- Rotation entry 3723 in the panel certificates modulo 53. -/
def e53_3723 : Entry := ⟨((336,-540,-477),(675,420,0),(-252,405,-636)),0,2,1⟩
/-- Rotation entry 3724 in the panel certificates modulo 53. -/
def e53_3724 : Entry := ⟨((180,-120,765),(-747,180,204),(-204,-765,-72)),0,2,12⟩
/-- Rotation entry 3725 in the panel certificates modulo 53. -/
def e53_3725 : Entry := ⟨((684,285,-288),(363,-180,684),(180,-720,-285)),0,2,26⟩
/-- Rotation entry 3726 in the panel certificates modulo 53. -/
def e53_3726 : Entry := ⟨((324,-720,-93),(-468,-285,576),(-555,-180,-540)),0,2,46⟩
/-- Rotation entry 3727 in the panel certificates modulo 53. -/
def e53_3727 : Entry := ⟨((771,-180,-72),(72,540,-579),(180,555,540)),0,2,53⟩
/-- Rotation entry 3728 in the panel certificates modulo 53. -/
def e53_3728 : Entry := ⟨((-170,-730,265),(-590,-55,-530),(505,-310,-530)),3,0,1⟩
/-- Rotation entry 3729 in the panel certificates modulo 53. -/
def e53_3729 : Entry := ⟨((310,-295,670),(230,730,215),(695,-110,-370)),3,0,11⟩
/-- Rotation entry 3730 in the panel certificates modulo 53. -/
def e53_3730 : Entry := ⟨((-170,-505,-590),(-730,310,-55),(-265,-530,530)),3,0,12⟩
/-- Rotation entry 3731 in the panel certificates modulo 53. -/
def e53_3731 : Entry := ⟨((530,-530,-265),(-310,55,-730),(-505,-590,170)),3,0,15⟩
/-- Rotation entry 3732 in the panel certificates modulo 53. -/
def e53_3732 : Entry := ⟨((230,-455,-610),(665,430,-70),(-370,490,-505)),3,0,18⟩
/-- Rotation entry 3733 in the panel certificates modulo 53. -/
def e53_3733 : Entry := ⟨((490,-370,505),(-455,230,610),(430,665,70)),3,0,26⟩
/-- Rotation entry 3734 in the panel certificates modulo 53. -/
def e53_3734 : Entry := ⟨((670,-310,295),(-215,230,730),(370,695,-110)),3,0,27⟩
/-- Rotation entry 3735 in the panel certificates modulo 53. -/
def e53_3735 : Entry := ⟨((650,-455,50),(350,550,455),(-295,-350,650)),3,0,28⟩
/-- Rotation entry 3736 in the panel certificates modulo 53. -/
def e53_3736 : Entry := ⟨((-405,-420,540),(540,189,552),(420,-648,-189)),0,5,32⟩
/-- Rotation entry 3737 in the panel certificates modulo 53. -/
def e53_3737 : Entry := ⟨((-180,-660,-405),(120,387,-684),(-765,216,-12)),0,5,49⟩
/-- Rotation entry 3738 in the panel certificates modulo 53. -/
def e53_3738 : Entry := ⟨((530,265,530),(530,106,-583),(265,-742,106)),3,6,0⟩
/-- Rotation entry 3739 in the panel certificates modulo 53. -/
def e53_3739 : Entry := ⟨((-180,120,-765),(-720,-315,120),(285,-720,-180)),0,0,12⟩
/-- Rotation entry 3740 in the panel certificates modulo 53. -/
def e53_3740 : Entry := ⟨((120,180,-765),(-720,-285,-180),(315,-720,-120)),0,0,13⟩
/-- Rotation entry 3741 in the panel certificates modulo 53. -/
def e53_3741 : Entry := ⟨((120,315,-720),(-765,-120,-180),(180,-720,-285)),0,0,26⟩
/-- Rotation entry 3742 in the panel certificates modulo 53. -/
def e53_3742 : Entry := ⟨((770,190,-55),(-185,770,70),(-70,55,-790)),3,0,32⟩
/-- Rotation entry 3743 in the panel certificates modulo 53. -/
def e53_3743 : Entry := ⟨((-295,-110,-730),(-310,-695,230),(670,-370,-215)),3,0,49⟩
/-- Rotation entry 3744 in the panel certificates modulo 53. -/
def e53_3744 : Entry := ⟨((180,-765,120),(-660,-216,-387),(405,-12,-684)),0,6,7⟩
/-- Rotation entry 3745 in the panel certificates modulo 53. -/
def e53_3745 : Entry := ⟨((315,-504,-528),(-720,-120,-315),(-120,-603,504)),0,6,8⟩
/-- Rotation entry 3746 in the panel certificates modulo 53. -/
def e53_3746 : Entry := ⟨((-315,-504,-528),(-720,120,315),(120,-603,504)),0,6,9⟩
/-- Rotation entry 3747 in the panel certificates modulo 53. -/
def e53_3747 : Entry := ⟨((720,180,285),(180,363,-684),(285,-684,-288)),0,6,15⟩
/-- Rotation entry 3748 in the panel certificates modulo 53. -/
def e53_3748 : Entry := ⟨((765,72,204),(180,204,-747),(120,-765,-180)),0,6,16⟩
/-- Rotation entry 3749 in the panel certificates modulo 53. -/
def e53_3749 : Entry := ⟨((180,-768,99),(405,180,660),(-660,-99,432)),0,6,40⟩
/-- Rotation entry 3750 in the panel certificates modulo 53. -/
def e53_3750 : Entry := ⟨((-180,-660,405),(120,387,684),(765,-216,-12)),0,6,46⟩
/-- Rotation entry 3751 in the panel certificates modulo 53. -/
def e53_3751 : Entry := ⟨((420,-189,-648),(540,552,189),(-405,540,-420)),0,6,53⟩
/-- Rotation entry 3752 in the panel certificates modulo 53. -/
def e53_3752 : Entry := ⟨((-265,-530,530),(-170,590,505),(730,-55,310)),3,0,7⟩
/-- Rotation entry 3753 in the panel certificates modulo 53. -/
def e53_3753 : Entry := ⟨((610,-502,-89),(70,-55,790),(505,614,-2)),3,6,32⟩
/-- Rotation entry 3754 in the panel certificates modulo 53. -/
def e53_3754 : Entry := ⟨((-180,285,-720),(-765,-180,120),(120,-720,-315)),0,0,27⟩
/-- Rotation entry 3755 in the panel certificates modulo 53. -/
def e53_3755 : Entry := ⟨((-70,55,-790),(-185,770,70),(770,190,-55)),3,0,32⟩
/-- Rotation entry 3756 in the panel certificates modulo 53. -/
def e53_3756 : Entry := ⟨((70,185,-770),(-790,70,-55),(-55,-770,-190)),3,0,47⟩
/-- Rotation entry 3757 in the panel certificates modulo 53. -/
def e53_3757 : Entry := ⟨((720,120,-315),(336,-315,648),(-27,-720,-336)),0,2,7⟩
/-- Rotation entry 3758 in the panel certificates modulo 53. -/
def e53_3758 : Entry := ⟨((468,-555,324),(-285,180,720),(576,540,93)),0,2,10⟩
/-- Rotation entry 3759 in the panel certificates modulo 53. -/
def e53_3759 : Entry := ⟨((-288,-285,-684),(-684,-180,363),(-285,720,-180)),0,2,11⟩
/-- Rotation entry 3760 in the panel certificates modulo 53. -/
def e53_3760 : Entry := ⟨((720,180,285),(-93,-540,576),(324,-555,-468)),0,2,15⟩
/-- Rotation entry 3761 in the panel certificates modulo 53. -/
def e53_3761 : Entry := ⟨((-336,-720,27),(-648,315,336),(315,-120,720)),0,2,16⟩
/-- Rotation entry 3762 in the panel certificates modulo 53. -/
def e53_3762 : Entry := ⟨((-72,-540,579),(180,555,540),(771,-180,-72)),0,2,53⟩
/-- Rotation entry 3763 in the panel certificates modulo 53. -/
def e53_3763 : Entry := ⟨((285,-180,-720),(720,-120,315),(180,765,-120)),0,0,10⟩
/-- Rotation entry 3764 in the panel certificates modulo 53. -/
def e53_3764 : Entry := ⟨((-720,-180,-285),(-93,-540,576),(324,-555,-468)),0,2,15⟩
/-- Rotation entry 3765 in the panel certificates modulo 53. -/
def e53_3765 : Entry := ⟨((518,295,-526),(50,670,425),(601,-310,418)),3,2,40⟩
/-- Rotation entry 3766 in the panel certificates modulo 53. -/
def e53_3766 : Entry := ⟨((-120,-180,-765),(-720,-285,180),(-315,720,-120)),0,0,14⟩
/-- Rotation entry 3767 in the panel certificates modulo 53. -/
def e53_3767 : Entry := ⟨((55,-790,70),(-770,-70,-185),(-190,55,770)),3,0,35⟩
/-- Rotation entry 3768 in the panel certificates modulo 53. -/
def e53_3768 : Entry := ⟨((110,295,-730),(-370,670,215),(-695,-310,-230)),3,0,53⟩
/-- Rotation entry 3769 in the panel certificates modulo 53. -/
def e53_3769 : Entry := ⟨((-288,285,-684),(285,720,180),(684,-180,-363)),0,2,5⟩
/-- Rotation entry 3770 in the panel certificates modulo 53. -/
def e53_3770 : Entry := ⟨((99,180,-768),(-432,660,99),(660,405,180)),0,2,54⟩
/-- Rotation entry 3771 in the panel certificates modulo 53. -/
def e53_3771 : Entry := ⟨((26,-650,-457),(793,50,-26),(-50,455,-650)),3,2,14⟩
/-- Rotation entry 3772 in the panel certificates modulo 53. -/
def e53_3772 : Entry := ⟨((530,-530,265),(265,530,530),(530,265,-530)),4,0,0⟩
/-- Rotation entry 3773 in the panel certificates modulo 53. -/
def e53_3773 : Entry := ⟨((-55,310,-730),(-530,530,265),(-590,-505,-170)),3,0,24⟩
/-- Rotation entry 3774 in the panel certificates modulo 53. -/
def e53_3774 : Entry := ⟨((0,-795,0),(-741,0,-288),(288,0,-741)),0,2,3⟩
/-- Rotation entry 3775 in the panel certificates modulo 53. -/
def e53_3775 : Entry := ⟨((-324,-555,468),(-720,180,-285),(93,-540,-576)),0,2,17⟩
/-- Rotation entry 3776 in the panel certificates modulo 53. -/
def e53_3776 : Entry := ⟨((768,180,99),(-99,660,-432),(180,-405,-660)),0,2,50⟩
/-- Rotation entry 3777 in the panel certificates modulo 53. -/
def e53_3777 : Entry := ⟨((-310,-670,-295),(230,215,-730),(-695,370,-110)),1,0,7⟩
/-- Rotation entry 3778 in the panel certificates modulo 53. -/
def e53_3778 : Entry := ⟨((-55,-310,-730),(-590,505,-170),(-530,-530,265)),1,0,26⟩
/-- Rotation entry 3779 in the panel certificates modulo 53. -/
def e53_3779 : Entry := ⟨((-610,-505,-70),(230,-370,665),(455,-490,-430)),1,0,32⟩
/-- Rotation entry 3780 in the panel certificates modulo 53. -/
def e53_3780 : Entry := ⟨((-315,-120,-720),(-648,-315,336),(336,-720,-27)),0,2,18⟩
/-- Rotation entry 3781 in the panel certificates modulo 53. -/
def e53_3781 : Entry := ⟨((-720,-180,-285),(180,363,-684),(285,-684,-288)),0,6,15⟩
/-- Rotation entry 3782 in the panel certificates modulo 53. -/
def e53_3782 : Entry := ⟨((765,204,-72),(-120,180,-765),(180,-747,-204)),0,6,20⟩
/-- Rotation entry 3783 in the panel certificates modulo 53. -/
def e53_3783 : Entry := ⟨((-574,-505,218),(482,-310,551),(265,-530,-530)),1,2,9⟩
/-- Rotation entry 3784 in the panel certificates modulo 53. -/
def e53_3784 : Entry := ⟨((550,-455,-350),(154,-350,697),(553,550,154)),1,2,11⟩
/-- Rotation entry 3785 in the panel certificates modulo 53. -/
def e53_3785 : Entry := ⟨((-295,-670,-310),(-518,-50,601),(526,-425,418)),1,2,15⟩
/-- Rotation entry 3786 in the panel certificates modulo 53. -/
def e53_3786 : Entry := ⟨((455,-650,50),(550,350,-455),(-350,-295,-650)),3,0,10⟩
/-- Rotation entry 3787 in the panel certificates modulo 53. -/
def e53_3787 : Entry := ⟨((315,-720,120),(504,120,-603),(528,315,504)),0,2,14⟩
/-- Rotation entry 3788 in the panel certificates modulo 53. -/
def e53_3788 : Entry := ⟨((170,-265,-730),(-505,530,-310),(590,530,-55)),1,0,3⟩
/-- Rotation entry 3789 in the panel certificates modulo 53. -/
def e53_3789 : Entry := ⟨((-185,-770,70),(-770,190,55),(70,55,790)),1,0,54⟩
/-- Rotation entry 3790 in the panel certificates modulo 53. -/
def e53_3790 : Entry := ⟨((-455,-490,430),(610,-505,70),(-230,-370,-665)),3,0,54⟩
/-- Rotation entry 3791 in the panel certificates modulo 53. -/
def e53_3791 : Entry := ⟨((660,-405,180),(99,-180,-768),(-432,-660,99)),0,2,32⟩
/-- Rotation entry 3792 in the panel certificates modulo 53. -/
def e53_3792 : Entry := ⟨((-120,-765,180),(765,-72,204),(180,-204,-747)),0,5,18⟩
/-- Rotation entry 3793 in the panel certificates modulo 53. -/
def e53_3793 : Entry := ⟨((720,-324,93),(180,555,540),(-285,-468,576)),0,5,53⟩
/-- Rotation entry 3794 in the panel certificates modulo 53. -/
def e53_3794 : Entry := ⟨((180,-285,-720),(540,576,-93),(-555,468,-324)),0,6,28⟩
/-- Rotation entry 3795 in the panel certificates modulo 53. -/
def e53_3795 : Entry := ⟨((230,215,-730),(695,-370,110),(-310,-670,-295)),1,0,7⟩
/-- Rotation entry 3796 in the panel certificates modulo 53. -/
def e53_3796 : Entry := ⟨((742,-265,106),(169,170,-758),(-230,-730,-215)),3,2,11⟩
/-- Rotation entry 3797 in the panel certificates modulo 53. -/
def e53_3797 : Entry := ⟨((50,170,-775),(425,650,170),(670,-425,-50)),1,0,44⟩
/-- Rotation entry 3798 in the panel certificates modulo 53. -/
def e53_3798 : Entry := ⟨((670,-50,-425),(-425,-170,-650),(50,-775,170)),1,0,50⟩
/-- Rotation entry 3799 in the panel certificates modulo 53. -/
def e53_3799 : Entry := ⟨((650,-391,-238),(170,590,-505),(425,362,566)),1,5,9⟩
/-- Rotation entry 3800 in the panel certificates modulo 53. -/
def e53_3800 : Entry := ⟨((-650,-455,-50),(350,-550,455),(295,-350,-650)),1,0,22⟩
/-- Rotation entry 3801 in the panel certificates modulo 53. -/
def e53_3801 : Entry := ⟨((27,-720,336),(720,-120,-315),(336,315,648)),0,2,9⟩
/-- Rotation entry 3802 in the panel certificates modulo 53. -/
def e53_3802 : Entry := ⟨((120,-387,684),(765,216,-12),(180,-660,-405)),0,5,44⟩
/-- Rotation entry 3803 in the panel certificates modulo 53. -/
def e53_3803 : Entry := ⟨((-720,-120,315),(285,180,720),(180,-765,120)),0,0,7⟩
/-- Rotation entry 3804 in the panel certificates modulo 53. -/
def e53_3804 : Entry := ⟨((-530,-530,265),(-530,265,-530),(-265,530,530)),1,0,0⟩
/-- Rotation entry 3805 in the panel certificates modulo 53. -/
def e53_3805 : Entry := ⟨((170,-505,590),(-730,-310,-55),(265,-530,-530)),1,0,6⟩
/-- Rotation entry 3806 in the panel certificates modulo 53. -/
def e53_3806 : Entry := ⟨((-730,-55,-310),(-265,530,530),(-170,-590,505)),1,0,9⟩
/-- Rotation entry 3807 in the panel certificates modulo 53. -/
def e53_3807 : Entry := ⟨((-265,-730,170),(-530,55,-590),(-530,310,505)),1,0,29⟩
/-- Rotation entry 3808 in the panel certificates modulo 53. -/
def e53_3808 : Entry := ⟨((425,-670,50),(-170,-50,775),(-650,-425,-170)),1,0,52⟩
/-- Rotation entry 3809 in the panel certificates modulo 53. -/
def e53_3809 : Entry := ⟨((-490,-370,-505),(-430,665,-70),(455,230,-610)),1,0,24⟩
/-- Rotation entry 3810 in the panel certificates modulo 53. -/
def e53_3810 : Entry := ⟨((-610,-505,-70),(230,-370,665),(-455,490,430)),1,0,32⟩
/-- Rotation entry 3811 in the panel certificates modulo 53. -/
def e53_3811 : Entry := ⟨((-420,-405,-540),(675,-252,-336),(0,636,-477)),0,5,39⟩
/-- Rotation entry 3812 in the panel certificates modulo 53. -/
def e53_3812 : Entry := ⟨((530,-106,-583),(505,490,370),(310,-617,394)),1,5,10⟩
/-- Rotation entry 3813 in the panel certificates modulo 53. -/
def e53_3813 : Entry := ⟨((-550,-574,-7),(-455,430,490),(350,-343,626)),1,5,53⟩
/-- Rotation entry 3814 in the panel certificates modulo 53. -/
def e53_3814 : Entry := ⟨((530,-310,-505),(530,-55,590),(-265,-730,170)),1,0,29⟩
/-- Rotation entry 3815 in the panel certificates modulo 53. -/
def e53_3815 : Entry := ⟨((-455,-230,610),(430,-665,70),(-490,-370,-505)),1,0,24⟩
/-- Rotation entry 3816 in the panel certificates modulo 53. -/
def e53_3816 : Entry := ⟨((583,-530,-106),(106,265,-742),(-530,-530,-265)),2,2,0⟩
/-- Rotation entry 3817 in the panel certificates modulo 53. -/
def e53_3817 : Entry := ⟨((55,-530,590),(-310,530,505),(-730,-265,-170)),2,0,3⟩
/-- Rotation entry 3818 in the panel certificates modulo 53. -/
def e53_3818 : Entry := ⟨((-650,-350,-295),(-455,550,350),(-50,-455,650)),2,0,19⟩
/-- Rotation entry 3819 in the panel certificates modulo 53. -/
def e53_3819 : Entry := ⟨((-370,110,-695),(-215,730,230),(-670,-295,310)),2,0,24⟩
/-- Rotation entry 3820 in the panel certificates modulo 53. -/
def e53_3820 : Entry := ⟨((-70,-505,610),(430,490,455),(665,-370,-230)),2,0,50⟩
/-- Rotation entry 3821 in the panel certificates modulo 53. -/
def e53_3821 : Entry := ⟨((-765,216,-12),(120,387,-684),(-180,-660,-405)),0,5,49⟩
/-- Rotation entry 3822 in the panel certificates modulo 53. -/
def e53_3822 : Entry := ⟨((-285,-576,-468),(720,-93,-324),(-180,540,-555)),0,5,54⟩
/-- Rotation entry 3823 in the panel certificates modulo 53. -/
def e53_3823 : Entry := ⟨((350,-295,-650),(455,650,-50),(-550,350,-455)),2,0,7⟩
/-- Rotation entry 3824 in the panel certificates modulo 53. -/
def e53_3824 : Entry := ⟨((-70,-430,-665),(610,-455,230),(505,490,-370)),2,0,9⟩
/-- Rotation entry 3825 in the panel certificates modulo 53. -/
def e53_3825 : Entry := ⟨((-505,-610,70),(370,-230,665),(490,-455,-430)),2,0,39⟩
/-- Rotation entry 3826 in the panel certificates modulo 53. -/
def e53_3826 : Entry := ⟨((310,-695,230),(295,-110,-730),(-670,-370,-215)),2,0,44⟩
/-- Rotation entry 3827 in the panel certificates modulo 53. -/
def e53_3827 : Entry := ⟨((-405,-636,252),(-540,477,336),(420,0,675)),0,5,3⟩
/-- Rotation entry 3828 in the panel certificates modulo 53. -/
def e53_3828 : Entry := ⟨((405,-684,-12),(660,387,216),(-180,-120,765)),0,5,5⟩
/-- Rotation entry 3829 in the panel certificates modulo 53. -/
def e53_3829 : Entry := ⟨((0,-741,-288),(-795,0,0),(0,-288,741)),0,5,30⟩
/-- Rotation entry 3830 in the panel certificates modulo 53. -/
def e53_3830 : Entry := ⟨((550,154,-553),(455,350,550),(350,-697,154)),2,5,17⟩
/-- Rotation entry 3831 in the panel certificates modulo 53. -/
def e53_3831 : Entry := ⟨((265,-530,530),(-170,505,590),(-730,-310,55)),2,0,5⟩
/-- Rotation entry 3832 in the panel certificates modulo 53. -/
def e53_3832 : Entry := ⟨((530,-505,310),(530,590,55),(265,-170,-730)),2,0,29⟩
/-- Rotation entry 3833 in the panel certificates modulo 53. -/
def e53_3833 : Entry := ⟨((-370,89,-698),(-230,730,215),(665,302,-314)),2,5,6⟩
/-- Rotation entry 3834 in the panel certificates modulo 53. -/
def e53_3834 : Entry := ⟨((-765,72,-204),(180,-204,-747),(-120,-765,180)),0,5,18⟩
/-- Rotation entry 3835 in the panel certificates modulo 53. -/
def e53_3835 : Entry := ⟨((-180,-747,204),(765,-204,-72),(120,180,765)),0,5,14⟩
/-- Rotation entry 3836 in the panel certificates modulo 53. -/
def e53_3836 : Entry := ⟨((120,-180,765),(720,-285,-180),(-315,-720,-120)),0,0,20⟩
/-- Rotation entry 3837 in the panel certificates modulo 53. -/
def e53_3837 : Entry := ⟨((120,-315,720),(765,-120,-180),(-180,-720,-285)),0,0,23⟩
/-- Rotation entry 3838 in the panel certificates modulo 53. -/
def e53_3838 : Entry := ⟨((-55,-730,310),(530,-265,-530),(590,170,505)),2,0,27⟩
/-- Rotation entry 3839 in the panel certificates modulo 53. -/
def e53_3839 : Entry := ⟨((-425,-170,650),(-50,775,170),(-670,50,-425)),2,0,48⟩
/-- Rotation entry 3840 in the panel certificates modulo 53. -/
def e53_3840 : Entry := ⟨((315,-120,-720),(-528,504,-315),(-504,-603,-120)),0,4,15⟩
/-- Rotation entry 3841 in the panel certificates modulo 53. -/
def e53_3841 : Entry := ⟨((180,-540,555),(771,72,-180),(-72,-579,-540)),0,4,54⟩
/-- Rotation entry 3842 in the panel certificates modulo 53. -/
def e53_3842 : Entry := ⟨((-350,-650,-295),(-550,455,-350),(-455,-50,650)),2,0,12⟩
/-- Rotation entry 3843 in the panel certificates modulo 53. -/
def e53_3843 : Entry := ⟨((-660,-405,-180),(-387,684,-120),(-216,12,765)),0,1,54⟩
/-- Rotation entry 3844 in the panel certificates modulo 53. -/
def e53_3844 : Entry := ⟨((-684,288,285),(180,-285,720),(-363,-684,-180)),0,1,27⟩
/-- Rotation entry 3845 in the panel certificates modulo 53. -/
def e53_3845 : Entry := ⟨((-72,-204,-765),(765,180,-120),(-204,747,-180)),0,4,27⟩
/-- Rotation entry 3846 in the panel certificates modulo 53. -/
def e53_3846 : Entry := ⟨((505,-170,590),(-530,265,530),(310,730,-55)),2,0,13⟩
/-- Rotation entry 3847 in the panel certificates modulo 53. -/
def e53_3847 : Entry := ⟨((-215,730,230),(-370,110,-695),(670,295,-310)),2,0,24⟩
/-- Rotation entry 3848 in the panel certificates modulo 53. -/
def e53_3848 : Entry := ⟨((315,720,120),(-504,120,603),(-528,315,-504)),0,2,20⟩
/-- Rotation entry 3849 in the panel certificates modulo 53. -/
def e53_3849 : Entry := ⟨((-72,540,579),(-771,-180,72),(-180,555,-540)),0,2,33⟩
/-- Rotation entry 3850 in the panel certificates modulo 53. -/
def e53_3850 : Entry := ⟨((720,315,120),(120,-504,603),(315,-528,-504)),0,5,11⟩
/-- Rotation entry 3851 in the panel certificates modulo 53. -/
def e53_3851 : Entry := ⟨((180,768,99),(-405,180,-660),(660,-99,-432)),0,5,35⟩
/-- Rotation entry 3852 in the panel certificates modulo 53. -/
def e53_3852 : Entry := ⟨((540,-72,579),(-180,-771,72),(555,-180,-540)),0,5,47⟩
/-- Rotation entry 3853 in the panel certificates modulo 53. -/
def e53_3853 : Entry := ⟨((601,310,418),(518,-295,-526),(-50,670,-425)),1,2,35⟩
/-- Rotation entry 3854 in the panel certificates modulo 53. -/
def e53_3854 : Entry := ⟨((295,-518,526),(670,-50,-425),(310,601,418)),1,5,50⟩
/-- Rotation entry 3855 in the panel certificates modulo 53. -/
def e53_3855 : Entry := ⟨((-359,310,638),(-610,230,-455),(362,695,-134)),2,2,11⟩
/-- Rotation entry 3856 in the panel certificates modulo 53. -/
def e53_3856 : Entry := ⟨((310,-359,638),(230,-610,-455),(695,362,-134)),2,5,20⟩
/-- Rotation entry 3857 in the panel certificates modulo 53. -/
def e53_3857 : Entry := ⟨((265,530,-530),(-530,-265,-530),(530,-530,-265)),3,0,0⟩
/-- Rotation entry 3858 in the panel certificates modulo 53. -/
def e53_3858 : Entry := ⟨((315,120,-720),(720,-180,285),(120,765,180)),0,0,17⟩
/-- Rotation entry 3859 in the panel certificates modulo 53. -/
def e53_3859 : Entry := ⟨((180,720,-285),(-765,120,-180),(120,-315,-720)),0,0,24⟩
/-- Rotation entry 3860 in the panel certificates modulo 53. -/
def e53_3860 : Entry := ⟨((-70,-430,-665),(-505,-490,370),(-610,455,-230)),2,0,9⟩
/-- Rotation entry 3861 in the panel certificates modulo 53. -/
def e53_3861 : Entry := ⟨((590,-505,-170),(-55,-310,730),(530,530,265)),2,0,25⟩
/-- Rotation entry 3862 in the panel certificates modulo 53. -/
def e53_3862 : Entry := ⟨((-295,-730,-110),(310,-230,695),(670,-215,-370)),2,0,43⟩
/-- Rotation entry 3863 in the panel certificates modulo 53. -/
def e53_3863 : Entry := ⟨((-50,-170,-775),(-670,425,-50),(-425,-650,170)),2,0,47⟩
/-- Rotation entry 3864 in the panel certificates modulo 53. -/
def e53_3864 : Entry := ⟨((170,-775,-50),(-425,-50,-670),(650,170,-425)),2,0,54⟩
/-- Rotation entry 3865 in the panel certificates modulo 53. -/
def e53_3865 : Entry := ⟨((-420,0,-675),(-405,636,252),(-540,-477,336)),0,6,3⟩
/-- Rotation entry 3866 in the panel certificates modulo 53. -/
def e53_3866 : Entry := ⟨((180,-120,-765),(405,684,-12),(-660,387,-216)),0,6,11⟩
/-- Rotation entry 3867 in the panel certificates modulo 53. -/
def e53_3867 : Entry := ⟨((180,363,-684),(720,180,285),(-285,684,288)),0,6,15⟩
/-- Rotation entry 3868 in the panel certificates modulo 53. -/
def e53_3868 : Entry := ⟨((795,0,0),(0,792,69),(0,69,-792)),0,6,30⟩
/-- Rotation entry 3869 in the panel certificates modulo 53. -/
def e53_3869 : Entry := ⟨((765,-12,216),(-120,-684,387),(180,-405,-660)),0,6,50⟩
/-- Rotation entry 3870 in the panel certificates modulo 53. -/
def e53_3870 : Entry := ⟨((295,-722,-154),(110,-121,778),(730,310,-55)),2,6,5⟩
/-- Rotation entry 3871 in the panel certificates modulo 53. -/
def e53_3871 : Entry := ⟨((-695,-110,-370),(230,-730,-215),(310,295,-670)),2,0,6⟩
/-- Rotation entry 3872 in the panel certificates modulo 53. -/
def e53_3872 : Entry := ⟨((370,505,-490),(-665,70,-430),(230,-610,-455)),2,0,20⟩
/-- Rotation entry 3873 in the panel certificates modulo 53. -/
def e53_3873 : Entry := ⟨((-55,-790,70),(770,-70,-185),(-190,-55,-770)),2,0,34⟩
/-- Rotation entry 3874 in the panel certificates modulo 53. -/
def e53_3874 : Entry := ⟨((70,55,-790),(770,-190,55),(185,770,70)),2,0,37⟩
/-- Rotation entry 3875 in the panel certificates modulo 53. -/
def e53_3875 : Entry := ⟨((650,170,-425),(-170,775,50),(-425,-50,-670)),2,0,54⟩
/-- Rotation entry 3876 in the panel certificates modulo 53. -/
def e53_3876 : Entry := ⟨((-55,-530,-590),(-730,265,-170),(-310,-530,505)),4,0,3⟩
/-- Rotation entry 3877 in the panel certificates modulo 53. -/
def e53_3877 : Entry := ⟨((455,-50,-650),(550,455,350),(350,-650,295)),4,0,6⟩
/-- Rotation entry 3878 in the panel certificates modulo 53. -/
def e53_3878 : Entry := ⟨((50,-650,-455),(455,-350,550),(650,295,-350)),4,0,15⟩
/-- Rotation entry 3879 in the panel certificates modulo 53. -/
def e53_3879 : Entry := ⟨((265,170,-730),(-530,590,-55),(-530,-505,-310)),4,0,30⟩
/-- Rotation entry 3880 in the panel certificates modulo 53. -/
def e53_3880 : Entry := ⟨((610,-505,-70),(230,370,-665),(-455,-490,-430)),4,0,37⟩
/-- Rotation entry 3881 in the panel certificates modulo 53. -/
def e53_3881 : Entry := ⟨((170,-650,-425),(50,-425,670),(-775,-170,-50)),4,0,39⟩
/-- Rotation entry 3882 in the panel certificates modulo 53. -/
def e53_3882 : Entry := ⟨((-55,190,-770),(-790,55,70),(-70,-770,-185)),4,0,50⟩
/-- Rotation entry 3883 in the panel certificates modulo 53. -/
def e53_3883 : Entry := ⟨((370,215,-670),(110,730,295),(-695,230,-310)),4,0,54⟩
/-- Rotation entry 3884 in the panel certificates modulo 53. -/
def e53_3884 : Entry := ⟨((-120,180,-765),(765,204,-72),(-180,747,204)),0,6,20⟩
/-- Rotation entry 3885 in the panel certificates modulo 53. -/
def e53_3885 : Entry := ⟨((-180,-285,-720),(-555,-468,324),(-540,576,-93)),0,6,21⟩
/-- Rotation entry 3886 in the panel certificates modulo 53. -/
def e53_3886 : Entry := ⟨((-720,-324,-93),(180,-555,540),(285,-468,-576)),0,6,33⟩
/-- Rotation entry 3887 in the panel certificates modulo 53. -/
def e53_3887 : Entry := ⟨((-420,-540,-405),(-675,336,252),(0,477,-636)),0,6,34⟩
/-- Rotation entry 3888 in the panel certificates modulo 53. -/
def e53_3888 : Entry := ⟨((-765,-216,-12),(180,-660,405),(120,-387,-684)),0,6,47⟩
/-- Rotation entry 3889 in the panel certificates modulo 53. -/
def e53_3889 : Entry := ⟨((180,-405,-660),(765,-12,216),(120,684,-387)),0,6,50⟩
/-- Rotation entry 3890 in the panel certificates modulo 53. -/
def e53_3890 : Entry := ⟨((-530,-583,-106),(-505,370,490),(-310,394,-617)),4,6,5⟩
/-- Rotation entry 3891 in the panel certificates modulo 53. -/
def e53_3891 : Entry := ⟨((110,-370,-695),(-730,215,-230),(-295,-670,310)),2,0,16⟩
/-- Rotation entry 3892 in the panel certificates modulo 53. -/
def e53_3892 : Entry := ⟨((230,-310,-695),(-215,670,-370),(-730,-295,-110)),2,0,40⟩
/-- Rotation entry 3893 in the panel certificates modulo 53. -/
def e53_3893 : Entry := ⟨((-660,99,-432),(180,768,-99),(405,-180,-660)),0,6,41⟩
/-- Rotation entry 3894 in the panel certificates modulo 53. -/
def e53_3894 : Entry := ⟨((-530,-583,-106),(-265,106,742),(530,-530,265)),4,6,0⟩
/-- Rotation entry 3895 in the panel certificates modulo 53. -/
def e53_3895 : Entry := ⟨((-285,576,-468),(-720,-93,324),(-180,-540,-555)),0,6,32⟩
/-- Rotation entry 3896 in the panel certificates modulo 53. -/
def e53_3896 : Entry := ⟨((-265,-742,106),(-530,265,530),(530,-106,583)),2,6,0⟩
/-- Rotation entry 3897 in the panel certificates modulo 53. -/
def e53_3897 : Entry := ⟨((-430,-70,-665),(-490,-505,370),(455,-610,-230)),2,0,28⟩
/-- Rotation entry 3898 in the panel certificates modulo 53. -/
def e53_3898 : Entry := ⟨((-775,170,-50),(-50,-425,-670),(170,650,-425)),2,0,31⟩
/-- Rotation entry 3899 in the panel certificates modulo 53. -/
def e53_3899 : Entry := ⟨((-170,-50,-775),(425,-670,-50),(-650,-425,170)),2,0,33⟩
/-- Rotation entry 3900 in the panel certificates modulo 53. -/
def e53_3900 : Entry := ⟨((-190,770,55),(-55,-70,790),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 3901 in the panel certificates modulo 53. -/
def e53_3901 : Entry := ⟨((69,0,-792),(792,0,69),(0,795,0)),0,3,3⟩
/-- Rotation entry 3902 in the panel certificates modulo 53. -/
def e53_3902 : Entry := ⟨((-120,180,-765),(684,405,-12),(387,-660,-216)),0,3,20⟩
/-- Rotation entry 3903 in the panel certificates modulo 53. -/
def e53_3903 : Entry := ⟨((-12,765,216),(-684,-120,387),(-405,180,-660)),0,3,35⟩
/-- Rotation entry 3904 in the panel certificates modulo 53. -/
def e53_3904 : Entry := ⟨((-540,420,-405),(-477,0,636),(-336,-675,-252)),0,3,50⟩
/-- Rotation entry 3905 in the panel certificates modulo 53. -/
def e53_3905 : Entry := ⟨((-722,295,-154),(-121,110,778),(310,730,-55)),2,3,13⟩
/-- Rotation entry 3906 in the panel certificates modulo 53. -/
def e53_3906 : Entry := ⟨((505,370,-490),(70,-665,-430),(-610,230,-455)),2,0,11⟩
/-- Rotation entry 3907 in the panel certificates modulo 53. -/
def e53_3907 : Entry := ⟨((170,650,-425),(775,-170,50),(-50,-425,-670)),2,0,31⟩
/-- Rotation entry 3908 in the panel certificates modulo 53. -/
def e53_3908 : Entry := ⟨((-505,-530,-310),(590,-530,-55),(170,265,-730)),3,0,3⟩
/-- Rotation entry 3909 in the panel certificates modulo 53. -/
def e53_3909 : Entry := ⟨((-50,455,-650),(455,550,350),(-650,350,295)),3,0,14⟩
/-- Rotation entry 3910 in the panel certificates modulo 53. -/
def e53_3910 : Entry := ⟨((-650,50,-455),(-350,455,550),(295,650,-350)),3,0,23⟩
/-- Rotation entry 3911 in the panel certificates modulo 53. -/
def e53_3911 : Entry := ⟨((-530,-55,-590),(265,-730,-170),(-530,-310,505)),3,0,30⟩
/-- Rotation entry 3912 in the panel certificates modulo 53. -/
def e53_3912 : Entry := ⟨((-505,610,-70),(370,230,-665),(-490,-455,-430)),3,0,42⟩
/-- Rotation entry 3913 in the panel certificates modulo 53. -/
def e53_3913 : Entry := ⟨((-650,170,-425),(-425,50,670),(-170,-775,-50)),3,0,51⟩
/-- Rotation entry 3914 in the panel certificates modulo 53. -/
def e53_3914 : Entry := ⟨((-285,-180,-720),(-468,-555,324),(576,-540,-93)),0,3,7⟩
/-- Rotation entry 3915 in the panel certificates modulo 53. -/
def e53_3915 : Entry := ⟨((180,-120,-765),(204,765,-72),(747,-180,204)),0,3,11⟩
/-- Rotation entry 3916 in the panel certificates modulo 53. -/
def e53_3916 : Entry := ⟨((-216,-765,-12),(-660,180,405),(-387,120,-684)),0,3,33⟩
/-- Rotation entry 3917 in the panel certificates modulo 53. -/
def e53_3917 : Entry := ⟨((-540,-420,-405),(336,-675,252),(477,0,-636)),0,3,45⟩
/-- Rotation entry 3918 in the panel certificates modulo 53. -/
def e53_3918 : Entry := ⟨((-583,-530,-106),(370,-505,490),(394,-310,-617)),3,3,13⟩
/-- Rotation entry 3919 in the panel certificates modulo 53. -/
def e53_3919 : Entry := ⟨((-310,230,-695),(670,-215,-370),(-295,-730,-110)),2,0,43⟩
/-- Rotation entry 3920 in the panel certificates modulo 53. -/
def e53_3920 : Entry := ⟨((99,-660,-432),(768,180,-99),(-180,405,-660)),0,3,48⟩
/-- Rotation entry 3921 in the panel certificates modulo 53. -/
def e53_3921 : Entry := ⟨((576,-285,-468),(-93,-720,324),(-540,-180,-555)),0,3,38⟩
/-- Rotation entry 3922 in the panel certificates modulo 53. -/
def e53_3922 : Entry := ⟨((477,-540,336),(-636,-405,252),(0,-420,-675)),0,2,30⟩
/-- Rotation entry 3923 in the panel certificates modulo 53. -/
def e53_3923 : Entry := ⟨((765,-180,120),(-12,405,684),(216,660,-387)),0,2,22⟩
/-- Rotation entry 3924 in the panel certificates modulo 53. -/
def e53_3924 : Entry := ⟨((583,-530,106),(-106,-265,-742),(-530,-530,265)),1,3,0⟩
/-- Rotation entry 3925 in the panel certificates modulo 53. -/
def e53_3925 : Entry := ⟨((555,-180,540),(324,720,-93),(468,-285,-576)),0,2,44⟩
/-- Rotation entry 3926 in the panel certificates modulo 53. -/
def e53_3926 : Entry := ⟨((363,-180,684),(684,285,-288),(-180,720,285)),0,2,26⟩
/-- Rotation entry 3927 in the panel certificates modulo 53. -/
def e53_3927 : Entry := ⟨((555,-324,-468),(180,720,-285),(540,93,576)),0,6,24⟩
/-- Rotation entry 3928 in the panel certificates modulo 53. -/
def e53_3928 : Entry := ⟨((120,-720,-315),(-315,-336,648),(720,-27,336)),0,6,27⟩
/-- Rotation entry 3929 in the panel certificates modulo 53. -/
def e53_3929 : Entry := ⟨((505,614,2),(-610,502,-89),(70,-55,-790)),4,5,51⟩
/-- Rotation entry 3930 in the panel certificates modulo 53. -/
def e53_3930 : Entry := ⟨((770,-185,70),(55,-70,-790),(-190,-770,55)),4,0,38⟩
/-- Rotation entry 3931 in the panel certificates modulo 53. -/
def e53_3931 : Entry := ⟨((610,-70,-505),(-230,665,-370),(455,430,490)),4,0,52⟩
/-- Rotation entry 3932 in the panel certificates modulo 53. -/
def e53_3932 : Entry := ⟨((-770,-185,70),(-55,-70,-790),(-190,770,-55)),1,0,31⟩
/-- Rotation entry 3933 in the panel certificates modulo 53. -/
def e53_3933 : Entry := ⟨((-387,660,-216),(120,-180,-765),(684,405,12)),0,2,19⟩
/-- Rotation entry 3934 in the panel certificates modulo 53. -/
def e53_3934 : Entry := ⟨((-455,-50,-650),(-650,-26,457),(-50,793,-26)),1,5,11⟩
/-- Rotation entry 3935 in the panel certificates modulo 53. -/
def e53_3935 : Entry := ⟨((70,-791,-38),(430,70,-665),(-665,-38,-434)),1,5,27⟩
/-- Rotation entry 3936 in the panel certificates modulo 53. -/
def e53_3936 : Entry := ⟨((-505,530,-310),(170,-265,-730),(-590,-530,55)),1,0,3⟩
/-- Rotation entry 3937 in the panel certificates modulo 53. -/
def e53_3937 : Entry := ⟨((-730,-310,-55),(170,-505,590),(-265,530,530)),1,0,6⟩
/-- Rotation entry 3938 in the panel certificates modulo 53. -/
def e53_3938 : Entry := ⟨((-650,-50,-455),(-295,650,350),(-350,-455,550)),1,0,25⟩
/-- Rotation entry 3939 in the panel certificates modulo 53. -/
def e53_3939 : Entry := ⟨((-590,505,-170),(530,530,-265),(-55,-310,-730)),1,0,26⟩
/-- Rotation entry 3940 in the panel certificates modulo 53. -/
def e53_3940 : Entry := ⟨((-265,-742,-106),(730,-281,142),(170,50,-775)),1,5,52⟩
/-- Rotation entry 3941 in the panel certificates modulo 53. -/
def e53_3941 : Entry := ⟨((-310,-230,-695),(295,-730,110),(-670,-215,370)),4,0,48⟩
/-- Rotation entry 3942 in the panel certificates modulo 53. -/
def e53_3942 : Entry := ⟨((-720,120,-315),(-336,-315,648),(-27,720,336)),0,3,10⟩
/-- Rotation entry 3943 in the panel certificates modulo 53. -/
def e53_3943 : Entry := ⟨((-350,455,-550),(626,490,7),(343,-430,-574)),4,3,24⟩
/-- Rotation entry 3944 in the panel certificates modulo 53. -/
def e53_3944 : Entry := ⟨((55,730,310),(530,-265,530),(-590,-170,505)),1,0,28⟩
/-- Rotation entry 3945 in the panel certificates modulo 53. -/
def e53_3945 : Entry := ⟨((-765,-180,120),(-12,-405,-684),(216,-660,387)),0,3,27⟩
/-- Rotation entry 3946 in the panel certificates modulo 53. -/
def e53_3946 : Entry := ⟨((-771,-180,-72),(180,-555,-540),(72,-540,579)),0,3,52⟩
/-- Rotation entry 3947 in the panel certificates modulo 53. -/
def e53_3947 : Entry := ⟨((-405,660,180),(660,432,-99),(180,-99,768)),0,5,38⟩
/-- Rotation entry 3948 in the panel certificates modulo 53. -/
def e53_3948 : Entry := ⟨((741,0,288),(0,-795,0),(-288,0,741)),0,2,3⟩
/-- Rotation entry 3949 in the panel certificates modulo 53. -/
def e53_3949 : Entry := ⟨((-432,660,99),(99,180,-768),(-660,-405,-180)),0,2,54⟩
/-- Rotation entry 3950 in the panel certificates modulo 53. -/
def e53_3950 : Entry := ⟨((-540,420,405),(-477,0,-636),(336,675,-252)),0,2,48⟩
/-- Rotation entry 3951 in the panel certificates modulo 53. -/
def e53_3951 : Entry := ⟨((614,505,2),(502,-610,-89),(-55,70,-790)),3,2,39⟩
/-- Rotation entry 3952 in the panel certificates modulo 53. -/
def e53_3952 : Entry := ⟨((660,180,405),(-180,-555,540),(-405,540,420)),0,0,36⟩
/-- Rotation entry 3953 in the panel certificates modulo 53. -/
def e53_3953 : Entry := ⟨((70,790,55),(-185,70,-770),(770,-55,-190)),1,0,36⟩
/-- Rotation entry 3954 in the panel certificates modulo 53. -/
def e53_3954 : Entry := ⟨((-70,610,-505),(665,-230,-370),(430,455,490)),3,0,44⟩
/-- Rotation entry 3955 in the panel certificates modulo 53. -/
def e53_3955 : Entry := ⟨((-185,-770,70),(-70,-55,-790),(770,-190,-55)),1,0,54⟩
/-- Rotation entry 3956 in the panel certificates modulo 53. -/
def e53_3956 : Entry := ⟨((-50,-455,-650),(-26,-650,457),(793,-50,-26)),1,2,20⟩
/-- Rotation entry 3957 in the panel certificates modulo 53. -/
def e53_3957 : Entry := ⟨((-230,-310,-695),(-730,295,110),(-215,-670,370)),3,0,41⟩
/-- Rotation entry 3958 in the panel certificates modulo 53. -/
def e53_3958 : Entry := ⟨((684,-180,-363),(288,-285,684),(285,720,180)),0,2,5⟩
/-- Rotation entry 3959 in the panel certificates modulo 53. -/
def e53_3959 : Entry := ⟨((-468,-555,-324),(-285,-180,720),(576,-540,93)),0,2,8⟩
/-- Rotation entry 3960 in the panel certificates modulo 53. -/
def e53_3960 : Entry := ⟨((504,315,-528),(603,-120,504),(120,-720,-315)),0,2,27⟩
/-- Rotation entry 3961 in the panel certificates modulo 53. -/
def e53_3961 : Entry := ⟨((455,-350,-550),(490,626,7),(-430,343,-574)),3,6,16⟩
/-- Rotation entry 3962 in the panel certificates modulo 53. -/
def e53_3962 : Entry := ⟨((730,55,310),(-265,530,530),(-170,-590,505)),1,0,9⟩
/-- Rotation entry 3963 in the panel certificates modulo 53. -/
def e53_3963 : Entry := ⟨((-180,-765,120),(-405,-12,-684),(-660,216,387)),0,6,10⟩
/-- Rotation entry 3964 in the panel certificates modulo 53. -/
def e53_3964 : Entry := ⟨((387,-660,216),(684,405,12),(-120,180,765)),0,2,19⟩
/-- Rotation entry 3965 in the panel certificates modulo 53. -/
def e53_3965 : Entry := ⟨((576,-285,468),(540,180,-555),(-93,-720,-324)),0,2,39⟩
/-- Rotation entry 3966 in the panel certificates modulo 53. -/
def e53_3966 : Entry := ⟨((-686,55,-398),(-265,530,530),(-302,-590,439)),1,2,6⟩
/-- Rotation entry 3967 in the panel certificates modulo 53. -/
def e53_3967 : Entry := ⟨((-791,70,-38),(70,430,-665),(-38,-665,-434)),1,2,10⟩
/-- Rotation entry 3968 in the panel certificates modulo 53. -/
def e53_3968 : Entry := ⟨((0,-795,0),(741,0,288),(288,0,-741)),0,2,3⟩
/-- Rotation entry 3969 in the panel certificates modulo 53. -/
def e53_3969 : Entry := ⟨((-583,-530,106),(-530,530,-265),(106,-265,-742)),4,2,0⟩
/-- Rotation entry 3970 in the panel certificates modulo 53. -/
def e53_3970 : Entry := ⟨((505,-590,-170),(530,530,-265),(-310,-55,-730)),1,0,17⟩
/-- Rotation entry 3971 in the panel certificates modulo 53. -/
def e53_3971 : Entry := ⟨((-50,-650,-455),(650,-295,350),(-455,-350,550)),1,0,18⟩
/-- Rotation entry 3972 in the panel certificates modulo 53. -/
def e53_3972 : Entry := ⟨((530,-505,-310),(-265,170,-730),(-530,-590,55)),1,0,30⟩
/-- Rotation entry 3973 in the panel certificates modulo 53. -/
def e53_3973 : Entry := ⟨((120,-180,-765),(-387,660,-216),(-684,-405,-12)),0,2,19⟩
/-- Rotation entry 3974 in the panel certificates modulo 53. -/
def e53_3974 : Entry := ⟨((540,180,-555),(576,-285,468),(-93,-720,-324)),0,2,39⟩
/-- Rotation entry 3975 in the panel certificates modulo 53. -/
def e53_3975 : Entry := ⟨((-742,-265,-106),(-281,730,142),(50,170,-775)),1,2,44⟩
/-- Rotation entry 3976 in the panel certificates modulo 53. -/
def e53_3976 : Entry := ⟨((665,-430,-70),(-370,-490,-505),(-230,-455,610)),1,0,16⟩
/-- Rotation entry 3977 in the panel certificates modulo 53. -/
def e53_3977 : Entry := ⟨((-430,665,-70),(-490,-370,-505),(-455,-230,610)),1,0,24⟩
/-- Rotation entry 3978 in the panel certificates modulo 53. -/
def e53_3978 : Entry := ⟨((106,583,530),(-265,530,-530),(742,106,-265)),2,1,0⟩
/-- Rotation entry 3979 in the panel certificates modulo 53. -/
def e53_3979 : Entry := ⟨((-55,590,-530),(310,505,530),(730,-170,-265)),2,0,1⟩
/-- Rotation entry 3980 in the panel certificates modulo 53. -/
def e53_3980 : Entry := ⟨((590,-55,-530),(505,310,530),(-170,730,-265)),2,0,4⟩
/-- Rotation entry 3981 in the panel certificates modulo 53. -/
def e53_3981 : Entry := ⟨((315,-120,-720),(336,720,27),(648,-315,336)),0,3,15⟩
/-- Rotation entry 3982 in the panel certificates modulo 53. -/
def e53_3982 : Entry := ⟨((-504,120,-603),(-528,315,504),(315,720,-120)),0,3,19⟩
/-- Rotation entry 3983 in the panel certificates modulo 53. -/
def e53_3983 : Entry := ⟨((0,420,-675),(636,405,252),(477,-540,-336)),0,3,29⟩
/-- Rotation entry 3984 in the panel certificates modulo 53. -/
def e53_3984 : Entry := ⟨((252,-675,-336),(636,0,477),(405,420,-540)),0,3,32⟩
/-- Rotation entry 3985 in the panel certificates modulo 53. -/
def e53_3985 : Entry := ⟨((189,540,-552),(648,-420,-189),(-420,-405,-540)),0,3,39⟩
/-- Rotation entry 3986 in the panel certificates modulo 53. -/
def e53_3986 : Entry := ⟨((420,0,-675),(405,636,252),(-540,477,-336)),0,6,2⟩
/-- Rotation entry 3987 in the panel certificates modulo 53. -/
def e53_3987 : Entry := ⟨((120,-504,-603),(315,-528,504),(720,315,-120)),0,6,12⟩
/-- Rotation entry 3988 in the panel certificates modulo 53. -/
def e53_3988 : Entry := ⟨((540,189,-552),(-420,648,-189),(-405,-420,-540)),0,6,51⟩
/-- Rotation entry 3989 in the panel certificates modulo 53. -/
def e53_3989 : Entry := ⟨((-265,530,-530),(-686,55,398),(-302,-590,-439)),2,3,5⟩
end Sun273568.Panels
