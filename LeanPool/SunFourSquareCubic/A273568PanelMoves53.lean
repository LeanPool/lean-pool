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
noncomputable def e53x0 : Entry := ⟨((795,0,0),(0,0,-795),(0,795,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 53. -/
noncomputable def e53x1 : Entry := ⟨((0,0,-795),(-795,0,0),(0,-795,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 53. -/
noncomputable def e53x2 : Entry := ⟨((530,-265,530),(-265,530,530),(530,530,-265)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 53. -/
noncomputable def e53x3 : Entry := ⟨((530,-530,-265),(265,530,-530),(530,265,530)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 53. -/
noncomputable def e53x4 : Entry := ⟨((265,530,530),(-530,-265,530),(530,-530,265)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 53. -/
noncomputable def e53x5 : Entry := ⟨((477,636,0),(-636,477,0),(0,0,795)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 53. -/
noncomputable def e53x6 : Entry := ⟨((477,0,636),(0,-795,0),(636,0,-477)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 53. -/
noncomputable def e53x7 : Entry := ⟨((636,477,0),(-477,636,0),(0,0,-795)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 53. -/
noncomputable def e53x8 : Entry := ⟨((795,0,0),(0,-477,-636),(0,-636,477)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 53. -/
noncomputable def e53x9 : Entry := ⟨((265,-530,530),(106,-530,-583),(742,265,-106)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 53. -/
noncomputable def e53x10 : Entry := ⟨((265,742,-106),(-530,265,530),(-530,106,-583)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 53. -/
noncomputable def e53x11 : Entry := ⟨((530,-530,-265),(530,265,530),(265,530,-530)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 53. -/
noncomputable def e53x12 : Entry := ⟨((0,-636,-477),(0,-477,636),(795,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 53. -/
noncomputable def e53x13 : Entry := ⟨((106,530,-583),(-742,265,106),(265,530,530)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 53. -/
noncomputable def e53x14 : Entry := ⟨((420,0,-675),(0,795,0),(675,0,420)),0,0,2⟩
/-- Rotation entry 15 in the panel certificates modulo 53. -/
noncomputable def e53x15 : Entry := ⟨((675,0,-420),(0,-795,0),(-420,0,-675)),0,0,3⟩
/-- Rotation entry 16 in the panel certificates modulo 53. -/
noncomputable def e53x16 : Entry := ⟨((180,120,-765),(-720,315,-120),(-285,-720,-180)),0,0,5⟩
/-- Rotation entry 17 in the panel certificates modulo 53. -/
noncomputable def e53x17 : Entry := ⟨((720,-315,-120),(180,120,765),(285,720,-180)),0,0,6⟩
/-- Rotation entry 18 in the panel certificates modulo 53. -/
noncomputable def e53x18 : Entry := ⟨((720,120,-315),(180,-765,120),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 19 in the panel certificates modulo 53. -/
noncomputable def e53x19 : Entry := ⟨((285,180,-720),(-720,-120,-315),(-180,765,120)),0,0,8⟩
/-- Rotation entry 20 in the panel certificates modulo 53. -/
noncomputable def e53x20 : Entry := ⟨((720,-120,-315),(-285,180,-720),(-180,-765,-120)),0,0,9⟩
/-- Rotation entry 21 in the panel certificates modulo 53. -/
noncomputable def e53x21 : Entry := ⟨((720,-120,315),(-180,-765,120),(285,-180,-720)),0,0,10⟩
/-- Rotation entry 22 in the panel certificates modulo 53. -/
noncomputable def e53x22 : Entry := ⟨((285,-720,180),(-180,120,765),(720,315,120)),0,0,11⟩
/-- Rotation entry 23 in the panel certificates modulo 53. -/
noncomputable def e53x23 : Entry := ⟨((285,-720,-180),(180,-120,765),(720,315,-120)),0,0,12⟩
/-- Rotation entry 24 in the panel certificates modulo 53. -/
noncomputable def e53x24 : Entry := ⟨((720,285,180),(-315,720,120),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 25 in the panel certificates modulo 53. -/
noncomputable def e53x25 : Entry := ⟨((315,-120,-720),(-120,765,-180),(720,180,285)),0,0,15⟩
/-- Rotation entry 26 in the panel certificates modulo 53. -/
noncomputable def e53x26 : Entry := ⟨((-315,120,-720),(-120,765,180),(720,180,-285)),0,0,16⟩
/-- Rotation entry 27 in the panel certificates modulo 53. -/
noncomputable def e53x27 : Entry := ⟨((315,120,-720),(-720,180,-285),(120,765,180)),0,0,17⟩
/-- Rotation entry 28 in the panel certificates modulo 53. -/
noncomputable def e53x28 : Entry := ⟨((120,765,-180),(-315,-120,-720),(720,-180,-285)),0,0,18⟩
/-- Rotation entry 29 in the panel certificates modulo 53. -/
noncomputable def e53x29 : Entry := ⟨((720,-285,180),(-120,180,765),(315,720,-120)),0,0,19⟩
/-- Rotation entry 30 in the panel certificates modulo 53. -/
noncomputable def e53x30 : Entry := ⟨((315,720,120),(-720,285,180),(-120,180,-765)),0,0,20⟩
/-- Rotation entry 31 in the panel certificates modulo 53. -/
noncomputable def e53x31 : Entry := ⟨((765,-180,-120),(180,285,720),(120,720,-315)),0,0,21⟩
/-- Rotation entry 32 in the panel certificates modulo 53. -/
noncomputable def e53x32 : Entry := ⟨((180,285,-720),(-765,180,-120),(-120,-720,-315)),0,0,22⟩
/-- Rotation entry 33 in the panel certificates modulo 53. -/
noncomputable def e53x33 : Entry := ⟨((765,-120,180),(-120,315,720),(180,720,-285)),0,0,24⟩
/-- Rotation entry 34 in the panel certificates modulo 53. -/
noncomputable def e53x34 : Entry := ⟨((765,120,180),(-180,720,285),(120,315,-720)),0,0,26⟩
/-- Rotation entry 35 in the panel certificates modulo 53. -/
noncomputable def e53x35 : Entry := ⟨((765,180,-120),(-180,285,-720),(-120,720,315)),0,0,27⟩
/-- Rotation entry 36 in the panel certificates modulo 53. -/
noncomputable def e53x36 : Entry := ⟨((180,-285,-720),(120,-720,315),(765,180,120)),0,0,28⟩
/-- Rotation entry 37 in the panel certificates modulo 53. -/
noncomputable def e53x37 : Entry := ⟨((0,-675,-420),(0,420,-675),(795,0,0)),0,0,29⟩
/-- Rotation entry 38 in the panel certificates modulo 53. -/
noncomputable def e53x38 : Entry := ⟨((795,0,0),(0,-675,420),(0,420,675)),0,0,30⟩
/-- Rotation entry 39 in the panel certificates modulo 53. -/
noncomputable def e53x39 : Entry := ⟨((540,-180,-555),(-405,-660,-180),(420,-405,540)),0,0,31⟩
/-- Rotation entry 40 in the panel certificates modulo 53. -/
noncomputable def e53x40 : Entry := ⟨((540,-555,180),(420,540,405),(405,180,-660)),0,0,34⟩
/-- Rotation entry 41 in the panel certificates modulo 53. -/
noncomputable def e53x41 : Entry := ⟨((405,-180,660),(-420,540,405),(540,555,-180)),0,0,35⟩
/-- Rotation entry 42 in the panel certificates modulo 53. -/
noncomputable def e53x42 : Entry := ⟨((405,-540,-420),(-180,-555,540),(-660,-180,-405)),0,0,36⟩
/-- Rotation entry 43 in the panel certificates modulo 53. -/
noncomputable def e53x43 : Entry := ⟨((660,405,-180),(-180,540,555),(405,-420,540)),0,0,37⟩
/-- Rotation entry 44 in the panel certificates modulo 53. -/
noncomputable def e53x44 : Entry := ⟨((405,-660,-180),(-540,-180,-555),(420,405,-540)),0,0,38⟩
/-- Rotation entry 45 in the panel certificates modulo 53. -/
noncomputable def e53x45 : Entry := ⟨((405,-660,180),(420,405,540),(540,180,-555)),0,0,39⟩
/-- Rotation entry 46 in the panel certificates modulo 53. -/
noncomputable def e53x46 : Entry := ⟨((420,540,-405),(-540,555,180),(405,180,660)),0,0,40⟩
/-- Rotation entry 47 in the panel certificates modulo 53. -/
noncomputable def e53x47 : Entry := ⟨((540,555,180),(-420,540,-405),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 48 in the panel certificates modulo 53. -/
noncomputable def e53x48 : Entry := ⟨((555,-540,-180),(-540,-420,-405),(180,405,-660)),0,0,45⟩
/-- Rotation entry 49 in the panel certificates modulo 53. -/
noncomputable def e53x49 : Entry := ⟨((180,660,-405),(555,180,540),(540,-405,-420)),0,0,46⟩
/-- Rotation entry 50 in the panel certificates modulo 53. -/
noncomputable def e53x50 : Entry := ⟨((540,-420,-405),(-555,-540,-180),(180,-405,660)),0,0,48⟩
/-- Rotation entry 51 in the panel certificates modulo 53. -/
noncomputable def e53x51 : Entry := ⟨((540,-405,420),(180,660,405),(555,180,-540)),0,0,49⟩
/-- Rotation entry 52 in the panel certificates modulo 53. -/
noncomputable def e53x52 : Entry := ⟨((180,540,-555),(405,420,540),(660,-405,-180)),0,0,51⟩
/-- Rotation entry 53 in the panel certificates modulo 53. -/
noncomputable def e53x53 : Entry := ⟨((405,-540,420),(180,555,540),(660,180,-405)),0,0,53⟩
/-- Rotation entry 54 in the panel certificates modulo 53. -/
noncomputable def e53x54 : Entry := ⟨((660,405,180),(180,-540,555),(405,-420,-540)),0,0,54⟩
/-- Rotation entry 55 in the panel certificates modulo 53. -/
noncomputable def e53x55 : Entry := ⟨((730,-170,-265),(55,-590,530),(310,505,530)),2,0,1⟩
/-- Rotation entry 56 in the panel certificates modulo 53. -/
noncomputable def e53x56 : Entry := ⟨((430,-665,-70),(-455,-230,-610),(490,370,-505)),2,0,23⟩
/-- Rotation entry 57 in the panel certificates modulo 53. -/
noncomputable def e53x57 : Entry := ⟨((425,-670,-50),(-650,-425,170),(170,50,775)),2,0,33⟩
/-- Rotation entry 58 in the panel certificates modulo 53. -/
noncomputable def e53x58 : Entry := ⟨((670,-215,-370),(-295,-730,-110),(310,-230,695)),2,0,43⟩
/-- Rotation entry 59 in the panel certificates modulo 53. -/
noncomputable def e53x59 : Entry := ⟨((-50,-170,-775),(-670,425,-50),(425,650,-170)),2,0,47⟩
/-- Rotation entry 60 in the panel certificates modulo 53. -/
noncomputable def e53x60 : Entry := ⟨((70,505,-610),(430,490,455),(665,-370,-230)),2,0,50⟩
/-- Rotation entry 61 in the panel certificates modulo 53. -/
noncomputable def e53x61 : Entry := ⟨((-110,295,-730),(-370,-670,-215),(695,-310,-230)),2,0,52⟩
/-- Rotation entry 62 in the panel certificates modulo 53. -/
noncomputable def e53x62 : Entry := ⟨((387,660,-216),(-684,405,12),(-120,-180,-765)),0,3,14⟩
/-- Rotation entry 63 in the panel certificates modulo 53. -/
noncomputable def e53x63 : Entry := ⟨((684,285,288),(-180,720,-285),(-363,180,684)),0,3,25⟩
/-- Rotation entry 64 in the panel certificates modulo 53. -/
noncomputable def e53x64 : Entry := ⟨((636,0,477),(-405,-420,540),(252,-675,-336)),0,3,32⟩
/-- Rotation entry 65 in the panel certificates modulo 53. -/
noncomputable def e53x65 : Entry := ⟨((540,-180,555),(93,-720,-324),(576,285,-468)),0,3,42⟩
/-- Rotation entry 66 in the panel certificates modulo 53. -/
noncomputable def e53x66 : Entry := ⟨((540,405,-420),(189,420,648),(552,-540,189)),0,3,44⟩
/-- Rotation entry 67 in the panel certificates modulo 53. -/
noncomputable def e53x67 : Entry := ⟨((-265,530,-530),(-530,-530,-265),(530,-265,-530)),2,0,0⟩
/-- Rotation entry 68 in the panel certificates modulo 53. -/
noncomputable def e53x68 : Entry := ⟨((530,-530,265),(-530,-583,-106),(265,-106,-742)),4,6,0⟩
/-- Rotation entry 69 in the panel certificates modulo 53. -/
noncomputable def e53x69 : Entry := ⟨((-795,0,0),(0,0,-795),(0,795,0)),0,0,0⟩
/-- Rotation entry 70 in the panel certificates modulo 53. -/
noncomputable def e53x70 : Entry := ⟨((0,0,-795),(795,0,0),(0,-795,0)),0,0,0⟩
/-- Rotation entry 71 in the panel certificates modulo 53. -/
noncomputable def e53x71 : Entry := ⟨((-265,530,530),(530,-265,530),(-530,-530,265)),1,0,0⟩
/-- Rotation entry 72 in the panel certificates modulo 53. -/
noncomputable def e53x72 : Entry := ⟨((-530,-530,-265),(-265,530,-530),(-530,265,530)),2,0,0⟩
/-- Rotation entry 73 in the panel certificates modulo 53. -/
noncomputable def e53x73 : Entry := ⟨((-530,-265,530),(265,530,530),(-530,530,-265)),4,0,0⟩
/-- Rotation entry 74 in the panel certificates modulo 53. -/
noncomputable def e53x74 : Entry := ⟨((-636,477,0),(477,636,0),(0,0,-795)),0,1,0⟩
/-- Rotation entry 75 in the panel certificates modulo 53. -/
noncomputable def e53x75 : Entry := ⟨((-477,0,636),(0,-795,0),(-636,0,-477)),0,3,0⟩
/-- Rotation entry 76 in the panel certificates modulo 53. -/
noncomputable def e53x76 : Entry := ⟨((-477,636,0),(636,477,0),(0,0,795)),0,4,0⟩
/-- Rotation entry 77 in the panel certificates modulo 53. -/
noncomputable def e53x77 : Entry := ⟨((-795,0,0),(0,-477,-636),(0,-636,477)),0,5,0⟩
/-- Rotation entry 78 in the panel certificates modulo 53. -/
noncomputable def e53x78 : Entry := ⟨((-265,-530,530),(-106,-530,-583),(-742,265,-106)),3,2,0⟩
/-- Rotation entry 79 in the panel certificates modulo 53. -/
noncomputable def e53x79 : Entry := ⟨((-265,742,-106),(530,265,530),(530,106,-583)),3,6,0⟩
/-- Rotation entry 80 in the panel certificates modulo 53. -/
noncomputable def e53x80 : Entry := ⟨((-530,-530,-265),(-530,265,530),(-265,530,-530)),2,0,0⟩
/-- Rotation entry 81 in the panel certificates modulo 53. -/
noncomputable def e53x81 : Entry := ⟨((0,-636,-477),(0,-477,636),(-795,0,0)),0,6,0⟩
/-- Rotation entry 82 in the panel certificates modulo 53. -/
noncomputable def e53x82 : Entry := ⟨((-106,530,-583),(742,265,106),(-265,530,530)),1,2,0⟩
/-- Rotation entry 83 in the panel certificates modulo 53. -/
noncomputable def e53x83 : Entry := ⟨((-675,0,-420),(0,-795,0),(420,0,-675)),0,0,2⟩
/-- Rotation entry 84 in the panel certificates modulo 53. -/
noncomputable def e53x84 : Entry := ⟨((-420,0,-675),(0,795,0),(-675,0,420)),0,0,3⟩
/-- Rotation entry 85 in the panel certificates modulo 53. -/
noncomputable def e53x85 : Entry := ⟨((-285,-720,-180),(-180,-120,765),(-720,315,-120)),0,0,5⟩
/-- Rotation entry 86 in the panel certificates modulo 53. -/
noncomputable def e53x86 : Entry := ⟨((-285,-720,180),(180,120,765),(-720,315,120)),0,0,6⟩
/-- Rotation entry 87 in the panel certificates modulo 53. -/
noncomputable def e53x87 : Entry := ⟨((-720,-120,315),(180,-765,120),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 88 in the panel certificates modulo 53. -/
noncomputable def e53x88 : Entry := ⟨((-720,-120,-315),(-285,-180,720),(180,-765,-120)),0,0,8⟩
/-- Rotation entry 89 in the panel certificates modulo 53. -/
noncomputable def e53x89 : Entry := ⟨((-285,180,-720),(720,-120,-315),(180,765,120)),0,0,9⟩
/-- Rotation entry 90 in the panel certificates modulo 53. -/
noncomputable def e53x90 : Entry := ⟨((-720,120,-315),(-180,-765,120),(285,-180,-720)),0,0,10⟩
/-- Rotation entry 91 in the panel certificates modulo 53. -/
noncomputable def e53x91 : Entry := ⟨((-720,-315,-120),(-180,120,765),(-285,720,-180)),0,0,11⟩
/-- Rotation entry 92 in the panel certificates modulo 53. -/
noncomputable def e53x92 : Entry := ⟨((-180,120,-765),(720,315,-120),(285,-720,-180)),0,0,12⟩
/-- Rotation entry 93 in the panel certificates modulo 53. -/
noncomputable def e53x93 : Entry := ⟨((-315,720,120),(720,285,180),(120,180,-765)),0,0,13⟩
/-- Rotation entry 94 in the panel certificates modulo 53. -/
noncomputable def e53x94 : Entry := ⟨((-720,-285,180),(120,180,765),(-315,720,-120)),0,0,14⟩
/-- Rotation entry 95 in the panel certificates modulo 53. -/
noncomputable def e53x95 : Entry := ⟨((-120,765,-180),(315,-120,-720),(-720,-180,-285)),0,0,15⟩
/-- Rotation entry 96 in the panel certificates modulo 53. -/
noncomputable def e53x96 : Entry := ⟨((-315,120,-720),(720,180,-285),(-120,765,180)),0,0,16⟩
/-- Rotation entry 97 in the panel certificates modulo 53. -/
noncomputable def e53x97 : Entry := ⟨((315,120,-720),(120,765,180),(-720,180,-285)),0,0,17⟩
/-- Rotation entry 98 in the panel certificates modulo 53. -/
noncomputable def e53x98 : Entry := ⟨((-315,-120,-720),(120,765,-180),(-720,180,285)),0,0,18⟩
/-- Rotation entry 99 in the panel certificates modulo 53. -/
noncomputable def e53x99 : Entry := ⟨((-720,285,180),(315,720,120),(120,-180,765)),0,0,20⟩
/-- Rotation entry 100 in the panel certificates modulo 53. -/
noncomputable def e53x100 : Entry := ⟨((-180,-285,-720),(-120,-720,315),(-765,180,120)),0,0,21⟩
/-- Rotation entry 101 in the panel certificates modulo 53. -/
noncomputable def e53x101 : Entry := ⟨((-765,180,-120),(180,285,-720),(120,720,315)),0,0,22⟩
/-- Rotation entry 102 in the panel certificates modulo 53. -/
noncomputable def e53x102 : Entry := ⟨((-765,120,180),(180,720,285),(-120,315,-720)),0,0,23⟩
/-- Rotation entry 103 in the panel certificates modulo 53. -/
noncomputable def e53x103 : Entry := ⟨((-765,-120,180),(120,315,720),(-180,720,-285)),0,0,25⟩
/-- Rotation entry 104 in the panel certificates modulo 53. -/
noncomputable def e53x104 : Entry := ⟨((-180,285,-720),(765,180,-120),(120,-720,-315)),0,0,27⟩
/-- Rotation entry 105 in the panel certificates modulo 53. -/
noncomputable def e53x105 : Entry := ⟨((-765,-180,-120),(-180,285,720),(-120,720,-315)),0,0,28⟩
/-- Rotation entry 106 in the panel certificates modulo 53. -/
noncomputable def e53x106 : Entry := ⟨((0,-675,-420),(0,420,-675),(-795,0,0)),0,0,29⟩
/-- Rotation entry 107 in the panel certificates modulo 53. -/
noncomputable def e53x107 : Entry := ⟨((-795,0,0),(0,-675,420),(0,420,675)),0,0,30⟩
/-- Rotation entry 108 in the panel certificates modulo 53. -/
noncomputable def e53x108 : Entry := ⟨((-405,-660,-180),(540,-180,-555),(-420,405,-540)),0,0,31⟩
/-- Rotation entry 109 in the panel certificates modulo 53. -/
noncomputable def e53x109 : Entry := ⟨((-660,405,-180),(180,540,555),(-405,-420,540)),0,0,32⟩
/-- Rotation entry 110 in the panel certificates modulo 53. -/
noncomputable def e53x110 : Entry := ⟨((-405,-540,-420),(180,-555,540),(660,-180,-405)),0,0,33⟩
/-- Rotation entry 111 in the panel certificates modulo 53. -/
noncomputable def e53x111 : Entry := ⟨((-405,-180,660),(420,540,405),(-540,555,-180)),0,0,34⟩
/-- Rotation entry 112 in the panel certificates modulo 53. -/
noncomputable def e53x112 : Entry := ⟨((-540,-555,180),(-420,540,405),(-405,180,-660)),0,0,35⟩
/-- Rotation entry 113 in the panel certificates modulo 53. -/
noncomputable def e53x113 : Entry := ⟨((-540,-180,-555),(405,-660,-180),(-420,-405,540)),0,0,38⟩
/-- Rotation entry 114 in the panel certificates modulo 53. -/
noncomputable def e53x114 : Entry := ⟨((-540,555,180),(420,540,-405),(-405,-180,-660)),0,0,40⟩
/-- Rotation entry 115 in the panel certificates modulo 53. -/
noncomputable def e53x115 : Entry := ⟨((-420,540,-405),(540,555,180),(-405,180,660)),0,0,41⟩
/-- Rotation entry 116 in the panel certificates modulo 53. -/
noncomputable def e53x116 : Entry := ⟨((-405,-660,180),(-420,405,540),(-540,180,-555)),0,0,42⟩
/-- Rotation entry 117 in the panel certificates modulo 53. -/
noncomputable def e53x117 : Entry := ⟨((-540,-405,420),(-180,660,405),(-555,180,-540)),0,0,44⟩
/-- Rotation entry 118 in the panel certificates modulo 53. -/
noncomputable def e53x118 : Entry := ⟨((-540,-420,-405),(555,-540,-180),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 119 in the panel certificates modulo 53. -/
noncomputable def e53x119 : Entry := ⟨((-180,660,-405),(-555,180,540),(-540,-405,-420)),0,0,47⟩
/-- Rotation entry 120 in the panel certificates modulo 53. -/
noncomputable def e53x120 : Entry := ⟨((-555,-540,-180),(540,-420,-405),(-180,405,-660)),0,0,48⟩
/-- Rotation entry 121 in the panel certificates modulo 53. -/
noncomputable def e53x121 : Entry := ⟨((-660,405,180),(-180,-540,555),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 122 in the panel certificates modulo 53. -/
noncomputable def e53x122 : Entry := ⟨((-405,-540,420),(-180,555,540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 123 in the panel certificates modulo 53. -/
noncomputable def e53x123 : Entry := ⟨((-180,540,-555),(-405,420,540),(-660,-405,-180)),0,0,54⟩
/-- Rotation entry 124 in the panel certificates modulo 53. -/
noncomputable def e53x124 : Entry := ⟨((-730,-170,-265),(-55,-590,530),(-310,505,530)),3,0,4⟩
/-- Rotation entry 125 in the panel certificates modulo 53. -/
noncomputable def e53x125 : Entry := ⟨((-430,-665,-70),(455,-230,-610),(-490,370,-505)),3,0,26⟩
/-- Rotation entry 126 in the panel certificates modulo 53. -/
noncomputable def e53x126 : Entry := ⟨((-425,-670,-50),(650,-425,170),(-170,50,775)),3,0,36⟩
/-- Rotation entry 127 in the panel certificates modulo 53. -/
noncomputable def e53x127 : Entry := ⟨((-70,505,-610),(-430,490,455),(-665,-370,-230)),3,0,43⟩
/-- Rotation entry 128 in the panel certificates modulo 53. -/
noncomputable def e53x128 : Entry := ⟨((50,-170,-775),(670,425,-50),(-425,650,-170)),3,0,46⟩
/-- Rotation entry 129 in the panel certificates modulo 53. -/
noncomputable def e53x129 : Entry := ⟨((-670,-215,-370),(295,-730,-110),(-310,-230,695)),3,0,50⟩
/-- Rotation entry 130 in the panel certificates modulo 53. -/
noncomputable def e53x130 : Entry := ⟨((110,295,-730),(370,-670,-215),(-695,-310,-230)),3,0,53⟩
/-- Rotation entry 131 in the panel certificates modulo 53. -/
noncomputable def e53x131 : Entry := ⟨((-387,660,-216),(684,405,12),(120,-180,-765)),0,2,19⟩
/-- Rotation entry 132 in the panel certificates modulo 53. -/
noncomputable def e53x132 : Entry := ⟨((-684,285,288),(180,720,-285),(363,180,684)),0,2,24⟩
/-- Rotation entry 133 in the panel certificates modulo 53. -/
noncomputable def e53x133 : Entry := ⟨((-636,0,477),(405,-420,540),(-252,-675,-336)),0,2,37⟩
/-- Rotation entry 134 in the panel certificates modulo 53. -/
noncomputable def e53x134 : Entry := ⟨((-540,-180,555),(-93,-720,-324),(-576,285,-468)),0,2,39⟩
/-- Rotation entry 135 in the panel certificates modulo 53. -/
noncomputable def e53x135 : Entry := ⟨((-540,405,-420),(-189,420,648),(-552,-540,189)),0,2,49⟩
/-- Rotation entry 136 in the panel certificates modulo 53. -/
noncomputable def e53x136 : Entry := ⟨((265,530,-530),(530,-530,-265),(-530,-265,-530)),3,0,0⟩
/-- Rotation entry 137 in the panel certificates modulo 53. -/
noncomputable def e53x137 : Entry := ⟨((-530,-530,265),(530,-583,-106),(-265,-106,-742)),1,6,0⟩
/-- Rotation entry 138 in the panel certificates modulo 53. -/
noncomputable def e53x138 : Entry := ⟨((530,530,-265),(265,-530,-530),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 139 in the panel certificates modulo 53. -/
noncomputable def e53x139 : Entry := ⟨((-530,530,-265),(-265,-530,-530),(530,265,-530)),4,0,0⟩
/-- Rotation entry 140 in the panel certificates modulo 53. -/
noncomputable def e53x140 : Entry := ⟨((265,-530,-530),(530,530,-265),(530,-265,530)),1,0,0⟩
/-- Rotation entry 141 in the panel certificates modulo 53. -/
noncomputable def e53x141 : Entry := ⟨((530,265,530),(530,-530,-265),(-265,-530,530)),3,0,0⟩
/-- Rotation entry 142 in the panel certificates modulo 53. -/
noncomputable def e53x142 : Entry := ⟨((0,0,795),(-636,477,0),(477,636,0)),0,1,0⟩
/-- Rotation entry 143 in the panel certificates modulo 53. -/
noncomputable def e53x143 : Entry := ⟨((0,-795,0),(-477,0,636),(636,0,477)),0,3,0⟩
/-- Rotation entry 144 in the panel certificates modulo 53. -/
noncomputable def e53x144 : Entry := ⟨((0,-477,636),(0,-636,-477),(795,0,0)),0,6,0⟩
/-- Rotation entry 145 in the panel certificates modulo 53. -/
noncomputable def e53x145 : Entry := ⟨((-106,-742,265),(530,-265,-530),(-583,-106,-530)),2,4,0⟩
/-- Rotation entry 146 in the panel certificates modulo 53. -/
noncomputable def e53x146 : Entry := ⟨((-583,-530,106),(-106,265,742),(530,-530,265)),4,2,0⟩
/-- Rotation entry 147 in the panel certificates modulo 53. -/
noncomputable def e53x147 : Entry := ⟨((0,0,795),(-420,675,0),(-675,-420,0)),0,0,1⟩
/-- Rotation entry 148 in the panel certificates modulo 53. -/
noncomputable def e53x148 : Entry := ⟨((0,-795,0),(-675,0,-420),(-420,0,675)),0,0,2⟩
/-- Rotation entry 149 in the panel certificates modulo 53. -/
noncomputable def e53x149 : Entry := ⟨((0,-795,0),(675,0,-420),(420,0,675)),0,0,3⟩
/-- Rotation entry 150 in the panel certificates modulo 53. -/
noncomputable def e53x150 : Entry := ⟨((675,-420,0),(420,675,0),(0,0,795)),0,0,4⟩
/-- Rotation entry 151 in the panel certificates modulo 53. -/
noncomputable def e53x151 : Entry := ⟨((-180,-120,765),(-285,-720,-180),(720,-315,120)),0,0,5⟩
/-- Rotation entry 152 in the panel certificates modulo 53. -/
noncomputable def e53x152 : Entry := ⟨((180,120,765),(-285,-720,180),(720,-315,-120)),0,0,6⟩
/-- Rotation entry 153 in the panel certificates modulo 53. -/
noncomputable def e53x153 : Entry := ⟨((180,-765,120),(-720,-120,315),(285,180,720)),0,0,7⟩
/-- Rotation entry 154 in the panel certificates modulo 53. -/
noncomputable def e53x154 : Entry := ⟨((-180,-765,120),(-720,120,-315),(-285,180,720)),0,0,10⟩
/-- Rotation entry 155 in the panel certificates modulo 53. -/
noncomputable def e53x155 : Entry := ⟨((-180,120,765),(-720,-315,-120),(285,-720,180)),0,0,11⟩
/-- Rotation entry 156 in the panel certificates modulo 53. -/
noncomputable def e53x156 : Entry := ⟨((120,180,765),(-720,-285,180),(315,-720,120)),0,0,14⟩
/-- Rotation entry 157 in the panel certificates modulo 53. -/
noncomputable def e53x157 : Entry := ⟨((720,-180,-285),(315,120,720),(-120,-765,180)),0,0,18⟩
/-- Rotation entry 158 in the panel certificates modulo 53. -/
noncomputable def e53x158 : Entry := ⟨((720,-285,-180),(315,720,120),(120,-180,765)),0,0,20⟩
/-- Rotation entry 159 in the panel certificates modulo 53. -/
noncomputable def e53x159 : Entry := ⟨((180,285,720),(765,-180,-120),(-120,-720,315)),0,0,21⟩
/-- Rotation entry 160 in the panel certificates modulo 53. -/
noncomputable def e53x160 : Entry := ⟨((-120,-720,-315),(180,285,-720),(765,-180,120)),0,0,22⟩
/-- Rotation entry 161 in the panel certificates modulo 53. -/
noncomputable def e53x161 : Entry := ⟨((120,315,720),(-765,-120,180),(180,-720,285)),0,0,25⟩
/-- Rotation entry 162 in the panel certificates modulo 53. -/
noncomputable def e53x162 : Entry := ⟨((120,-720,-315),(-180,285,-720),(-765,-180,120)),0,0,27⟩
/-- Rotation entry 163 in the panel certificates modulo 53. -/
noncomputable def e53x163 : Entry := ⟨((-180,285,720),(-765,-180,-120),(120,-720,315)),0,0,28⟩
/-- Rotation entry 164 in the panel certificates modulo 53. -/
noncomputable def e53x164 : Entry := ⟨((0,-675,420),(-795,0,0),(0,-420,-675)),0,0,30⟩
/-- Rotation entry 165 in the panel certificates modulo 53. -/
noncomputable def e53x165 : Entry := ⟨((420,-405,540),(-540,180,555),(-405,-660,-180)),0,0,31⟩
/-- Rotation entry 166 in the panel certificates modulo 53. -/
noncomputable def e53x166 : Entry := ⟨((660,-405,180),(405,420,-540),(180,540,555)),0,0,32⟩
/-- Rotation entry 167 in the panel certificates modulo 53. -/
noncomputable def e53x167 : Entry := ⟨((180,-555,540),(-405,-540,-420),(-660,180,405)),0,0,33⟩
/-- Rotation entry 168 in the panel certificates modulo 53. -/
noncomputable def e53x168 : Entry := ⟨((660,180,405),(405,-540,-420),(-180,-555,540)),0,0,36⟩
/-- Rotation entry 169 in the panel certificates modulo 53. -/
noncomputable def e53x169 : Entry := ⟨((405,-180,-660),(540,555,180),(420,-540,405)),0,0,41⟩
/-- Rotation entry 170 in the panel certificates modulo 53. -/
noncomputable def e53x170 : Entry := ⟨((-405,-660,180),(-420,405,540),(540,-180,555)),0,0,42⟩
/-- Rotation entry 171 in the panel certificates modulo 53. -/
noncomputable def e53x171 : Entry := ⟨((555,-540,180),(-180,-405,-660),(-540,-420,405)),0,0,43⟩
/-- Rotation entry 172 in the panel certificates modulo 53. -/
noncomputable def e53x172 : Entry := ⟨((555,-180,540),(540,405,-420),(180,-660,-405)),0,0,44⟩
/-- Rotation entry 173 in the panel certificates modulo 53. -/
noncomputable def e53x173 : Entry := ⟨((555,180,540),(180,660,-405),(-540,405,420)),0,0,46⟩
/-- Rotation entry 174 in the panel certificates modulo 53. -/
noncomputable def e53x174 : Entry := ⟨((-555,-540,180),(180,-405,-660),(540,-420,405)),0,0,50⟩
/-- Rotation entry 175 in the panel certificates modulo 53. -/
noncomputable def e53x175 : Entry := ⟨((-180,-540,555),(-660,405,180),(405,420,540)),0,0,51⟩
/-- Rotation entry 176 in the panel certificates modulo 53. -/
noncomputable def e53x176 : Entry := ⟨((180,-555,-540),(-660,180,-405),(-405,-540,420)),0,0,52⟩
/-- Rotation entry 177 in the panel certificates modulo 53. -/
noncomputable def e53x177 : Entry := ⟨((180,-540,555),(660,405,180),(-405,420,540)),0,0,54⟩
/-- Rotation entry 178 in the panel certificates modulo 53. -/
noncomputable def e53x178 : Entry := ⟨((230,215,730),(-310,-670,295),(695,-370,-110)),2,0,8⟩
/-- Rotation entry 179 in the panel certificates modulo 53. -/
noncomputable def e53x179 : Entry := ⟨((-455,-50,650),(-350,-650,-295),(550,-455,350)),2,0,12⟩
/-- Rotation entry 180 in the panel certificates modulo 53. -/
noncomputable def e53x180 : Entry := ⟨((-370,-490,505),(-665,430,-70),(230,455,610)),2,0,15⟩
/-- Rotation entry 181 in the panel certificates modulo 53. -/
noncomputable def e53x181 : Entry := ⟨((-50,-650,455),(-455,-350,-550),(-650,295,350)),2,0,17⟩
/-- Rotation entry 182 in the panel certificates modulo 53. -/
noncomputable def e53x182 : Entry := ⟨((455,230,610),(490,370,-505),(430,-665,-70)),2,0,23⟩
/-- Rotation entry 183 in the panel certificates modulo 53. -/
noncomputable def e53x183 : Entry := ⟨((215,-730,-230),(670,295,-310),(370,-110,695)),2,0,24⟩
/-- Rotation entry 184 in the panel certificates modulo 53. -/
noncomputable def e53x184 : Entry := ⟨((-185,-770,-70),(-770,190,-55),(70,55,-790)),2,0,37⟩
/-- Rotation entry 185 in the panel certificates modulo 53. -/
noncomputable def e53x185 : Entry := ⟨((215,-670,370),(-730,-295,-110),(230,-310,-695)),2,0,40⟩
/-- Rotation entry 186 in the panel certificates modulo 53. -/
noncomputable def e53x186 : Entry := ⟨((670,-425,50),(-50,-170,-775),(-425,-650,170)),2,0,47⟩
/-- Rotation entry 187 in the panel certificates modulo 53. -/
noncomputable def e53x187 : Entry := ⟨((530,-530,265),(-310,55,730),(505,590,170)),4,0,16⟩
/-- Rotation entry 188 in the panel certificates modulo 53. -/
noncomputable def e53x188 : Entry := ⟨((230,-455,610),(665,430,70),(-370,490,505)),4,0,17⟩
/-- Rotation entry 189 in the panel certificates modulo 53. -/
noncomputable def e53x189 : Entry := ⟨((350,-455,550),(295,650,350),(650,-50,-455)),4,0,24⟩
/-- Rotation entry 190 in the panel certificates modulo 53. -/
noncomputable def e53x190 : Entry := ⟨((610,-505,-70),(-455,-490,-430),(230,370,-665)),4,0,37⟩
/-- Rotation entry 191 in the panel certificates modulo 53. -/
noncomputable def e53x191 : Entry := ⟨((490,-430,455),(370,665,230),(505,-70,-610)),4,0,40⟩
/-- Rotation entry 192 in the panel certificates modulo 53. -/
noncomputable def e53x192 : Entry := ⟨((665,-230,370),(-70,610,505),(-430,-455,490)),4,0,47⟩
/-- Rotation entry 193 in the panel certificates modulo 53. -/
noncomputable def e53x193 : Entry := ⟨((180,-765,-120),(747,204,-180),(204,-72,765)),0,4,8⟩
/-- Rotation entry 194 in the panel certificates modulo 53. -/
noncomputable def e53x194 : Entry := ⟨((27,-336,-720),(-720,-315,120),(336,-648,315)),0,4,12⟩
/-- Rotation entry 195 in the panel certificates modulo 53. -/
noncomputable def e53x195 : Entry := ⟨((765,-120,-180),(216,387,660),(-12,-684,405)),0,4,23⟩
/-- Rotation entry 196 in the panel certificates modulo 53. -/
noncomputable def e53x196 : Entry := ⟨((636,0,-477),(0,795,0),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 197 in the panel certificates modulo 53. -/
noncomputable def e53x197 : Entry := ⟨((636,477,0),(0,0,795),(477,-636,0)),0,4,0⟩
/-- Rotation entry 198 in the panel certificates modulo 53. -/
noncomputable def e53x198 : Entry := ⟨((720,180,-285),(-315,120,-720),(120,-765,-180)),0,0,16⟩
/-- Rotation entry 199 in the panel certificates modulo 53. -/
noncomputable def e53x199 : Entry := ⟨((765,-120,-180),(180,720,285),(-120,315,-720)),0,0,23⟩
/-- Rotation entry 200 in the panel certificates modulo 53. -/
noncomputable def e53x200 : Entry := ⟨((-120,-315,-720),(-765,-120,180),(180,-720,285)),0,0,25⟩
/-- Rotation entry 201 in the panel certificates modulo 53. -/
noncomputable def e53x201 : Entry := ⟨((405,-660,180),(420,405,540),(-540,-180,555)),0,0,39⟩
/-- Rotation entry 202 in the panel certificates modulo 53. -/
noncomputable def e53x202 : Entry := ⟨((540,-405,-420),(180,660,-405),(-555,-180,-540)),0,0,46⟩
/-- Rotation entry 203 in the panel certificates modulo 53. -/
noncomputable def e53x203 : Entry := ⟨((55,-530,590),(730,265,170),(310,-530,-505)),2,0,3⟩
/-- Rotation entry 204 in the panel certificates modulo 53. -/
noncomputable def e53x204 : Entry := ⟨((265,-530,530),(-170,505,590),(730,310,-55)),2,0,5⟩
/-- Rotation entry 205 in the panel certificates modulo 53. -/
noncomputable def e53x205 : Entry := ⟨((-310,-670,295),(-695,370,110),(230,215,730)),2,0,8⟩
/-- Rotation entry 206 in the panel certificates modulo 53. -/
noncomputable def e53x206 : Entry := ⟨((665,-370,-230),(70,505,-610),(-430,-490,-455)),2,0,50⟩
/-- Rotation entry 207 in the panel certificates modulo 53. -/
noncomputable def e53x207 : Entry := ⟨((-265,-530,-530),(-170,590,-505),(730,-55,-310)),4,0,8⟩
/-- Rotation entry 208 in the panel certificates modulo 53. -/
noncomputable def e53x208 : Entry := ⟨((310,-295,-670),(230,730,-215),(695,-110,370)),4,0,12⟩
/-- Rotation entry 209 in the panel certificates modulo 53. -/
noncomputable def e53x209 : Entry := ⟨((665,430,70),(-230,455,-610),(370,-490,-505)),4,0,17⟩
/-- Rotation entry 210 in the panel certificates modulo 53. -/
noncomputable def e53x210 : Entry := ⟨((670,-310,-295),(-215,230,-730),(370,695,110)),4,0,28⟩
/-- Rotation entry 211 in the panel certificates modulo 53. -/
noncomputable def e53x211 : Entry := ⟨((670,50,425),(-425,170,650),(-50,-775,170)),4,0,43⟩
/-- Rotation entry 212 in the panel certificates modulo 53. -/
noncomputable def e53x212 : Entry := ⟨((790,-55,-70),(-55,190,-770),(-70,-770,-185)),4,0,50⟩
/-- Rotation entry 213 in the panel certificates modulo 53. -/
noncomputable def e53x213 : Entry := ⟨((-69,-792,0),(0,0,-795),(-792,69,0)),0,1,1⟩
/-- Rotation entry 214 in the panel certificates modulo 53. -/
noncomputable def e53x214 : Entry := ⟨((675,0,-420),(-252,-636,-405),(336,-477,540)),0,1,3⟩
/-- Rotation entry 215 in the panel certificates modulo 53. -/
noncomputable def e53x215 : Entry := ⟨((720,-315,120),(-27,-336,-720),(336,648,-315)),0,1,5⟩
/-- Rotation entry 216 in the panel certificates modulo 53. -/
noncomputable def e53x216 : Entry := ⟨((-315,-120,720),(528,504,315),(504,-603,120)),0,1,17⟩
/-- Rotation entry 217 in the panel certificates modulo 53. -/
noncomputable def e53x217 : Entry := ⟨((-363,-684,180),(-180,285,720),(684,-288,285)),0,1,28⟩
/-- Rotation entry 218 in the panel certificates modulo 53. -/
noncomputable def e53x218 : Entry := ⟨((432,-99,-660),(-660,-180,-405),(99,-768,180)),0,1,36⟩
/-- Rotation entry 219 in the panel certificates modulo 53. -/
noncomputable def e53x219 : Entry := ⟨((180,-660,405),(-99,-432,-660),(768,99,-180)),0,1,47⟩
/-- Rotation entry 220 in the panel certificates modulo 53. -/
noncomputable def e53x220 : Entry := ⟨((660,405,180),(216,-12,-765),(387,-684,120)),0,1,54⟩
/-- Rotation entry 221 in the panel certificates modulo 53. -/
noncomputable def e53x221 : Entry := ⟨((-120,-720,315),(-180,-285,-720),(765,-180,-120)),0,0,21⟩
/-- Rotation entry 222 in the panel certificates modulo 53. -/
noncomputable def e53x222 : Entry := ⟨((405,-540,-420),(660,180,405),(180,555,-540)),0,0,36⟩
/-- Rotation entry 223 in the panel certificates modulo 53. -/
noncomputable def e53x223 : Entry := ⟨((-310,-730,55),(-505,170,-590),(530,-265,-530)),2,0,13⟩
/-- Rotation entry 224 in the panel certificates modulo 53. -/
noncomputable def e53x224 : Entry := ⟨((-350,-455,-550),(-650,-50,455),(295,-650,350)),2,0,26⟩
/-- Rotation entry 225 in the panel certificates modulo 53. -/
noncomputable def e53x225 : Entry := ⟨((670,-215,-370),(310,-230,695),(-295,-730,-110)),2,0,43⟩
/-- Rotation entry 226 in the panel certificates modulo 53. -/
noncomputable def e53x226 : Entry := ⟨((650,-350,295),(455,550,-350),(50,-455,-650)),4,0,13⟩
/-- Rotation entry 227 in the panel certificates modulo 53. -/
noncomputable def e53x227 : Entry := ⟨((670,-295,-310),(370,110,695),(-215,-730,230)),4,0,26⟩
/-- Rotation entry 228 in the panel certificates modulo 53. -/
noncomputable def e53x228 : Entry := ⟨((336,-540,-477),(-252,405,-636),(-675,-420,0)),0,2,1⟩
/-- Rotation entry 229 in the panel certificates modulo 53. -/
noncomputable def e53x229 : Entry := ⟨((747,-180,-204),(204,765,72),(-180,120,-765)),0,2,12⟩
/-- Rotation entry 230 in the panel certificates modulo 53. -/
noncomputable def e53x230 : Entry := ⟨((720,180,285),(-324,555,468),(-93,-540,576)),0,2,15⟩
/-- Rotation entry 231 in the panel certificates modulo 53. -/
noncomputable def e53x231 : Entry := ⟨((741,-288,0),(288,741,0),(0,0,795)),0,4,1⟩
/-- Rotation entry 232 in the panel certificates modulo 53. -/
noncomputable def e53x232 : Entry := ⟨((252,-636,405),(-675,0,420),(-336,-477,-540)),0,4,3⟩
/-- Rotation entry 233 in the panel certificates modulo 53. -/
noncomputable def e53x233 : Entry := ⟨((-285,-720,-180),(-576,93,540),(468,-324,555)),0,4,5⟩
/-- Rotation entry 234 in the panel certificates modulo 53. -/
noncomputable def e53x234 : Entry := ⟨((315,-120,-720),(-504,-603,-120),(528,-504,315)),0,4,15⟩
/-- Rotation entry 235 in the panel certificates modulo 53. -/
noncomputable def e53x235 : Entry := ⟨((-405,-252,636),(540,336,477),(420,-675,0)),0,6,1⟩
/-- Rotation entry 236 in the panel certificates modulo 53. -/
noncomputable def e53x236 : Entry := ⟨((405,-636,-252),(540,477,-336),(-420,0,-675)),0,6,3⟩
/-- Rotation entry 237 in the panel certificates modulo 53. -/
noncomputable def e53x237 : Entry := ⟨((-120,-504,-603),(-315,-528,504),(720,-315,120)),0,6,5⟩
/-- Rotation entry 238 in the panel certificates modulo 53. -/
noncomputable def e53x238 : Entry := ⟨((285,-684,-288),(-720,-180,-285),(180,363,-684)),0,6,15⟩
/-- Rotation entry 239 in the panel certificates modulo 53. -/
noncomputable def e53x239 : Entry := ⟨((-350,-650,-295),(-694,233,310),(167,-394,670)),2,1,12⟩
/-- Rotation entry 240 in the panel certificates modulo 53. -/
noncomputable def e53x240 : Entry := ⟨((650,26,457),(-50,793,26),(455,50,-650)),2,6,12⟩
/-- Rotation entry 241 in the panel certificates modulo 53. -/
noncomputable def e53x241 : Entry := ⟨((120,-720,315),(180,-285,-720),(-765,-180,-120)),0,0,28⟩
/-- Rotation entry 242 in the panel certificates modulo 53. -/
noncomputable def e53x242 : Entry := ⟨((-530,-265,530),(-106,742,265),(583,-106,530)),4,1,0⟩
/-- Rotation entry 243 in the panel certificates modulo 53. -/
noncomputable def e53x243 : Entry := ⟨((350,-650,295),(-455,50,650),(-550,-455,-350)),4,0,6⟩
/-- Rotation entry 244 in the panel certificates modulo 53. -/
noncomputable def e53x244 : Entry := ⟨((-50,-775,170),(425,-170,-650),(-670,-50,-425)),4,0,43⟩
/-- Rotation entry 245 in the panel certificates modulo 53. -/
noncomputable def e53x245 : Entry := ⟨((-27,-336,720),(-720,315,120),(336,648,315)),0,1,6⟩
/-- Rotation entry 246 in the panel certificates modulo 53. -/
noncomputable def e53x246 : Entry := ⟨((747,180,-204),(-180,-120,-765),(204,-765,72)),0,2,6⟩
/-- Rotation entry 247 in the panel certificates modulo 53. -/
noncomputable def e53x247 : Entry := ⟨((576,-93,540),(285,720,-180),(-468,324,555)),0,4,6⟩
/-- Rotation entry 248 in the panel certificates modulo 53. -/
noncomputable def e53x248 : Entry := ⟨((-660,-387,216),(-180,-120,-765),(405,-684,12)),0,6,6⟩
/-- Rotation entry 249 in the panel certificates modulo 53. -/
noncomputable def e53x249 : Entry := ⟨((720,120,315),(120,603,-504),(-315,504,528)),0,6,8⟩
/-- Rotation entry 250 in the panel certificates modulo 53. -/
noncomputable def e53x250 : Entry := ⟨((550,-350,455),(350,-295,-650),(455,650,-50)),2,0,7⟩
/-- Rotation entry 251 in the panel certificates modulo 53. -/
noncomputable def e53x251 : Entry := ⟨((-50,-455,650),(650,350,295),(455,-550,-350)),2,0,19⟩
/-- Rotation entry 252 in the panel certificates modulo 53. -/
noncomputable def e53x252 : Entry := ⟨((455,-430,490),(610,70,-505),(-230,-665,-370)),2,0,36⟩
/-- Rotation entry 253 in the panel certificates modulo 53. -/
noncomputable def e53x253 : Entry := ⟨((350,-650,295),(550,455,350),(455,-50,-650)),4,0,6⟩
/-- Rotation entry 254 in the panel certificates modulo 53. -/
noncomputable def e53x254 : Entry := ⟨((70,-430,665),(-610,-455,-230),(-505,490,370)),4,0,7⟩
/-- Rotation entry 255 in the panel certificates modulo 53. -/
noncomputable def e53x255 : Entry := ⟨((310,-730,-55),(530,265,-530),(505,170,590)),4,0,19⟩
/-- Rotation entry 256 in the panel certificates modulo 53. -/
noncomputable def e53x256 : Entry := ⟨((370,-670,215),(695,310,-230),(-110,-295,-730)),4,0,36⟩
/-- Rotation entry 257 in the panel certificates modulo 53. -/
noncomputable def e53x257 : Entry := ⟨((-455,-490,-430),(-610,505,70),(-230,-370,665)),4,0,37⟩
/-- Rotation entry 258 in the panel certificates modulo 53. -/
noncomputable def e53x258 : Entry := ⟨((684,12,405),(-120,765,180),(387,216,-660)),0,1,16⟩
/-- Rotation entry 259 in the panel certificates modulo 53. -/
noncomputable def e53x259 : Entry := ⟨((-252,-336,675),(405,540,420),(636,-477,0)),0,1,33⟩
/-- Rotation entry 260 in the panel certificates modulo 53. -/
noncomputable def e53x260 : Entry := ⟨((315,-120,720),(648,-315,-336),(-336,-720,27)),0,2,16⟩
/-- Rotation entry 261 in the panel certificates modulo 53. -/
noncomputable def e53x261 : Entry := ⟨((72,-540,-579),(-180,555,-540),(-771,-180,72)),0,2,33⟩
/-- Rotation entry 262 in the panel certificates modulo 53. -/
noncomputable def e53x262 : Entry := ⟨((315,-120,720),(-528,504,315),(-504,-603,120)),0,4,16⟩
/-- Rotation entry 263 in the panel certificates modulo 53. -/
noncomputable def e53x263 : Entry := ⟨((432,99,660),(660,-180,-405),(-99,-768,180)),0,4,33⟩
/-- Rotation entry 264 in the panel certificates modulo 53. -/
noncomputable def e53x264 : Entry := ⟨((120,-765,-180),(-765,-72,-204),(-180,-204,747)),0,6,16⟩
/-- Rotation entry 265 in the panel certificates modulo 53. -/
noncomputable def e53x265 : Entry := ⟨((730,-55,-310),(110,778,121),(295,-154,722)),4,6,8⟩
/-- Rotation entry 266 in the panel certificates modulo 53. -/
noncomputable def e53x266 : Entry := ⟨((370,89,698),(230,730,-215),(665,-302,-314)),4,6,12⟩
/-- Rotation entry 267 in the panel certificates modulo 53. -/
noncomputable def e53x267 : Entry := ⟨((-505,-218,574),(-310,-551,-482),(530,-530,265)),4,6,23⟩
/-- Rotation entry 268 in the panel certificates modulo 53. -/
noncomputable def e53x268 : Entry := ⟨((-265,-530,-530),(-530,530,-265),(-530,-265,530)),4,0,0⟩
/-- Rotation entry 269 in the panel certificates modulo 53. -/
noncomputable def e53x269 : Entry := ⟨((120,-315,-720),(765,-120,180),(-180,-720,285)),0,0,24⟩
/-- Rotation entry 270 in the panel certificates modulo 53. -/
noncomputable def e53x270 : Entry := ⟨((-490,-505,370),(-455,610,230),(-430,-70,-665)),2,0,28⟩
/-- Rotation entry 271 in the panel certificates modulo 53. -/
noncomputable def e53x271 : Entry := ⟨((-675,-420,0),(-252,405,-636),(336,-540,-477)),0,2,1⟩
/-- Rotation entry 272 in the panel certificates modulo 53. -/
noncomputable def e53x272 : Entry := ⟨((-720,-180,-285),(-315,120,720),(120,-765,180)),0,0,15⟩
/-- Rotation entry 273 in the panel certificates modulo 53. -/
noncomputable def e53x273 : Entry := ⟨((-555,-180,540),(-540,405,-420),(-180,-660,-405)),0,0,49⟩
/-- Rotation entry 274 in the panel certificates modulo 53. -/
noncomputable def e53x274 : Entry := ⟨((-530,265,530),(-530,-530,-265),(265,-530,530)),2,0,0⟩
/-- Rotation entry 275 in the panel certificates modulo 53. -/
noncomputable def e53x275 : Entry := ⟨((0,0,795),(636,477,0),(-477,636,0)),0,4,0⟩
/-- Rotation entry 276 in the panel certificates modulo 53. -/
noncomputable def e53x276 : Entry := ⟨((0,-477,636),(0,-636,-477),(-795,0,0)),0,6,0⟩
/-- Rotation entry 277 in the panel certificates modulo 53. -/
noncomputable def e53x277 : Entry := ⟨((180,120,765),(720,-315,-120),(-285,-720,180)),0,0,6⟩
/-- Rotation entry 278 in the panel certificates modulo 53. -/
noncomputable def e53x278 : Entry := ⟨((180,-765,120),(720,120,-315),(285,180,720)),0,0,7⟩
/-- Rotation entry 279 in the panel certificates modulo 53. -/
noncomputable def e53x279 : Entry := ⟨((720,-285,180),(120,-180,-765),(315,720,-120)),0,0,19⟩
/-- Rotation entry 280 in the panel certificates modulo 53. -/
noncomputable def e53x280 : Entry := ⟨((775,-50,170),(170,425,-650),(-50,670,425)),2,0,41⟩
/-- Rotation entry 281 in the panel certificates modulo 53. -/
noncomputable def e53x281 : Entry := ⟨((55,190,770),(790,55,-70),(70,-770,185)),2,0,45⟩
/-- Rotation entry 282 in the panel certificates modulo 53. -/
noncomputable def e53x282 : Entry := ⟨((790,70,-55),(-55,770,190),(70,-185,770)),2,0,46⟩
/-- Rotation entry 283 in the panel certificates modulo 53. -/
noncomputable def e53x283 : Entry := ⟨((55,-790,-70),(-770,-70,185),(-190,55,-770)),4,0,41⟩
/-- Rotation entry 284 in the panel certificates modulo 53. -/
noncomputable def e53x284 : Entry := ⟨((-295,-110,730),(-310,-695,-230),(670,-370,215)),4,0,46⟩
/-- Rotation entry 285 in the panel certificates modulo 53. -/
noncomputable def e53x285 : Entry := ⟨((-720,-315,120),(27,-336,-720),(336,-648,315)),0,4,12⟩
/-- Rotation entry 286 in the panel certificates modulo 53. -/
noncomputable def e53x286 : Entry := ⟨((-72,-579,540),(180,-540,-555),(-771,-72,-180)),0,4,37⟩
/-- Rotation entry 287 in the panel certificates modulo 53. -/
noncomputable def e53x287 : Entry := ⟨((324,93,720),(-468,-576,285),(555,-540,-180)),0,4,45⟩
/-- Rotation entry 288 in the panel certificates modulo 53. -/
noncomputable def e53x288 : Entry := ⟨((-540,-579,72),(-555,540,180),(-180,72,-771)),0,6,45⟩
/-- Rotation entry 289 in the panel certificates modulo 53. -/
noncomputable def e53x289 : Entry := ⟨((-675,-420,0),(-420,675,0),(0,0,795)),0,0,1⟩
/-- Rotation entry 290 in the panel certificates modulo 53. -/
noncomputable def e53x290 : Entry := ⟨((-285,-180,720),(-720,-120,-315),(-180,765,120)),0,0,8⟩
/-- Rotation entry 291 in the panel certificates modulo 53. -/
noncomputable def e53x291 : Entry := ⟨((285,-180,720),(720,-120,-315),(180,765,120)),0,0,9⟩
/-- Rotation entry 292 in the panel certificates modulo 53. -/
noncomputable def e53x292 : Entry := ⟨((-120,315,720),(765,-120,180),(-180,-720,285)),0,0,24⟩
/-- Rotation entry 293 in the panel certificates modulo 53. -/
noncomputable def e53x293 : Entry := ⟨((0,-675,420),(795,0,0),(0,-420,-675)),0,0,30⟩
/-- Rotation entry 294 in the panel certificates modulo 53. -/
noncomputable def e53x294 : Entry := ⟨((-660,-405,180),(-405,420,-540),(-180,540,555)),0,0,37⟩
/-- Rotation entry 295 in the panel certificates modulo 53. -/
noncomputable def e53x295 : Entry := ⟨((-55,310,730),(-530,530,-265),(-590,-505,170)),4,0,23⟩
/-- Rotation entry 296 in the panel certificates modulo 53. -/
noncomputable def e53x296 : Entry := ⟨((315,-528,504),(120,-504,-603),(720,315,-120)),0,6,12⟩
/-- Rotation entry 297 in the panel certificates modulo 53. -/
noncomputable def e53x297 : Entry := ⟨((-120,180,765),(720,-285,180),(-315,-720,120)),0,0,19⟩
/-- Rotation entry 298 in the panel certificates modulo 53. -/
noncomputable def e53x298 : Entry := ⟨((-660,180,405),(-405,-540,-420),(180,-555,540)),0,0,33⟩
/-- Rotation entry 299 in the panel certificates modulo 53. -/
noncomputable def e53x299 : Entry := ⟨((-420,-405,540),(540,180,555),(405,-660,-180)),0,0,38⟩
/-- Rotation entry 300 in the panel certificates modulo 53. -/
noncomputable def e53x300 : Entry := ⟨((-110,-370,695),(730,215,230),(295,-670,-310)),4,0,18⟩
/-- Rotation entry 301 in the panel certificates modulo 53. -/
noncomputable def e53x301 : Entry := ⟨((370,110,695),(215,730,-230),(670,-295,-310)),4,0,26⟩
/-- Rotation entry 302 in the panel certificates modulo 53. -/
noncomputable def e53x302 : Entry := ⟨((505,-610,-70),(-370,-230,-665),(-490,-455,430)),4,0,31⟩
/-- Rotation entry 303 in the panel certificates modulo 53. -/
noncomputable def e53x303 : Entry := ⟨((55,-790,-70),(-770,-70,185),(190,-55,770)),4,0,41⟩
/-- Rotation entry 304 in the panel certificates modulo 53. -/
noncomputable def e53x304 : Entry := ⟨((-288,-285,684),(-285,720,180),(684,180,363)),0,3,12⟩
/-- Rotation entry 305 in the panel certificates modulo 53. -/
noncomputable def e53x305 : Entry := ⟨((-336,-720,-27),(-648,315,-336),(315,-120,-720)),0,3,15⟩
/-- Rotation entry 306 in the panel certificates modulo 53. -/
noncomputable def e53x306 : Entry := ⟨((-720,-180,285),(-93,-540,-576),(324,-555,468)),0,3,16⟩
/-- Rotation entry 307 in the panel certificates modulo 53. -/
noncomputable def e53x307 : Entry := ⟨((-636,-405,-252),(-477,540,336),(0,-420,675)),0,3,29⟩
/-- Rotation entry 308 in the panel certificates modulo 53. -/
noncomputable def e53x308 : Entry := ⟨((-315,-528,504),(-120,-504,-603),(-720,315,-120)),0,6,5⟩
/-- Rotation entry 309 in the panel certificates modulo 53. -/
noncomputable def e53x309 : Entry := ⟨((0,-741,288),(-795,0,0),(0,-288,-741)),0,6,29⟩
/-- Rotation entry 310 in the panel certificates modulo 53. -/
noncomputable def e53x310 : Entry := ⟨((743,-170,226),(274,590,-457),(70,-505,-610)),4,3,45⟩
/-- Rotation entry 311 in the panel certificates modulo 53. -/
noncomputable def e53x311 : Entry := ⟨((583,-530,106),(106,265,742),(-530,-530,265)),1,3,0⟩
/-- Rotation entry 312 in the panel certificates modulo 53. -/
noncomputable def e53x312 : Entry := ⟨((-720,-285,-180),(-315,720,120),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 313 in the panel certificates modulo 53. -/
noncomputable def e53x313 : Entry := ⟨((110,-370,695),(-730,215,230),(-295,-670,-310)),1,0,15⟩
/-- Rotation entry 314 in the panel certificates modulo 53. -/
noncomputable def e53x314 : Entry := ⟨((-230,-455,610),(-665,430,70),(370,490,505)),1,0,16⟩
/-- Rotation entry 315 in the panel certificates modulo 53. -/
noncomputable def e53x315 : Entry := ⟨((-650,-350,295),(-455,550,-350),(-50,-455,-650)),1,0,20⟩
/-- Rotation entry 316 in the panel certificates modulo 53. -/
noncomputable def e53x316 : Entry := ⟨((-370,110,695),(-215,730,-230),(-670,-295,-310)),1,0,23⟩
/-- Rotation entry 317 in the panel certificates modulo 53. -/
noncomputable def e53x317 : Entry := ⟨((55,310,730),(530,530,-265),(590,-505,170)),1,0,26⟩
/-- Rotation entry 318 in the panel certificates modulo 53. -/
noncomputable def e53x318 : Entry := ⟨((-505,-610,-70),(370,-230,-665),(490,-455,430)),1,0,38⟩
/-- Rotation entry 319 in the panel certificates modulo 53. -/
noncomputable def e53x319 : Entry := ⟨((-55,-790,-70),(770,-70,185),(-190,-55,770)),1,0,40⟩
/-- Rotation entry 320 in the panel certificates modulo 53. -/
noncomputable def e53x320 : Entry := ⟨((-490,-430,455),(-370,665,230),(-505,-70,-610)),1,0,41⟩
/-- Rotation entry 321 in the panel certificates modulo 53. -/
noncomputable def e53x321 : Entry := ⟨((-665,-230,370),(70,610,505),(430,-455,490)),1,0,46⟩
/-- Rotation entry 322 in the panel certificates modulo 53. -/
noncomputable def e53x322 : Entry := ⟨((295,-110,730),(310,-695,-230),(-670,-370,215)),1,0,47⟩
/-- Rotation entry 323 in the panel certificates modulo 53. -/
noncomputable def e53x323 : Entry := ⟨((288,-285,684),(285,720,180),(-684,180,363)),0,2,5⟩
/-- Rotation entry 324 in the panel certificates modulo 53. -/
noncomputable def e53x324 : Entry := ⟨((720,-180,285),(93,-540,-576),(-324,-555,468)),0,2,17⟩
/-- Rotation entry 325 in the panel certificates modulo 53. -/
noncomputable def e53x325 : Entry := ⟨((336,-720,-27),(648,315,-336),(-315,-120,-720)),0,2,18⟩
/-- Rotation entry 326 in the panel certificates modulo 53. -/
noncomputable def e53x326 : Entry := ⟨((636,-405,-252),(477,540,336),(0,-420,675)),0,2,29⟩
/-- Rotation entry 327 in the panel certificates modulo 53. -/
noncomputable def e53x327 : Entry := ⟨((-120,-765,-180),(765,-72,-204),(180,-204,747)),0,6,17⟩
/-- Rotation entry 328 in the panel certificates modulo 53. -/
noncomputable def e53x328 : Entry := ⟨((540,-579,72),(555,540,180),(180,72,-771)),0,6,48⟩
/-- Rotation entry 329 in the panel certificates modulo 53. -/
noncomputable def e53x329 : Entry := ⟨((-743,-170,226),(-274,590,-457),(-70,-505,-610)),1,2,48⟩
/-- Rotation entry 330 in the panel certificates modulo 53. -/
noncomputable def e53x330 : Entry := ⟨((0,-795,0),(477,0,636),(-636,0,477)),0,2,0⟩
/-- Rotation entry 331 in the panel certificates modulo 53. -/
noncomputable def e53x331 : Entry := ⟨((180,-120,765),(285,-720,-180),(-720,-315,120)),0,0,12⟩
/-- Rotation entry 332 in the panel certificates modulo 53. -/
noncomputable def e53x332 : Entry := ⟨((-720,-285,180),(-120,-180,-765),(-315,720,-120)),0,0,14⟩
/-- Rotation entry 333 in the panel certificates modulo 53. -/
noncomputable def e53x333 : Entry := ⟨((-180,-555,540),(405,-540,-420),(660,180,405)),0,0,36⟩
/-- Rotation entry 334 in the panel certificates modulo 53. -/
noncomputable def e53x334 : Entry := ⟨((-670,-295,-310),(-370,110,695),(215,-730,230)),1,0,23⟩
/-- Rotation entry 335 in the panel certificates modulo 53. -/
noncomputable def e53x335 : Entry := ⟨((-55,-790,-70),(770,-70,185),(190,55,-770)),1,0,40⟩
/-- Rotation entry 336 in the panel certificates modulo 53. -/
noncomputable def e53x336 : Entry := ⟨((106,-742,265),(-530,-265,-530),(583,-106,-530)),3,1,0⟩
/-- Rotation entry 337 in the panel certificates modulo 53. -/
noncomputable def e53x337 : Entry := ⟨((0,0,795),(420,675,0),(675,-420,0)),0,0,4⟩
/-- Rotation entry 338 in the panel certificates modulo 53. -/
noncomputable def e53x338 : Entry := ⟨((-720,-120,-315),(285,180,-720),(180,-765,-120)),0,0,8⟩
/-- Rotation entry 339 in the panel certificates modulo 53. -/
noncomputable def e53x339 : Entry := ⟨((-350,-455,550),(-295,650,350),(-650,-50,-455)),1,0,25⟩
/-- Rotation entry 340 in the panel certificates modulo 53. -/
noncomputable def e53x340 : Entry := ⟨((455,-50,650),(350,-650,-295),(-550,-455,350)),3,0,5⟩
/-- Rotation entry 341 in the panel certificates modulo 53. -/
noncomputable def e53x341 : Entry := ⟨((310,-670,295),(695,370,110),(-230,215,730)),3,0,9⟩
/-- Rotation entry 342 in the panel certificates modulo 53. -/
noncomputable def e53x342 : Entry := ⟨((50,-650,455),(455,-350,-550),(650,295,350)),3,0,16⟩
/-- Rotation entry 343 in the panel certificates modulo 53. -/
noncomputable def e53x343 : Entry := ⟨((370,-490,505),(665,430,-70),(-230,455,610)),3,0,18⟩
/-- Rotation entry 344 in the panel certificates modulo 53. -/
noncomputable def e53x344 : Entry := ⟨((310,-730,55),(505,170,-590),(-530,-265,-530)),3,0,20⟩
/-- Rotation entry 345 in the panel certificates modulo 53. -/
noncomputable def e53x345 : Entry := ⟨((350,-455,-550),(650,-50,455),(-295,-650,350)),3,0,23⟩
/-- Rotation entry 346 in the panel certificates modulo 53. -/
noncomputable def e53x346 : Entry := ⟨((-215,-730,-230),(-670,295,-310),(-370,-110,695)),3,0,25⟩
/-- Rotation entry 347 in the panel certificates modulo 53. -/
noncomputable def e53x347 : Entry := ⟨((-455,230,610),(-490,370,-505),(-430,-665,-70)),3,0,26⟩
/-- Rotation entry 348 in the panel certificates modulo 53. -/
noncomputable def e53x348 : Entry := ⟨((185,-770,-70),(770,190,-55),(-70,55,-790)),3,0,32⟩
/-- Rotation entry 349 in the panel certificates modulo 53. -/
noncomputable def e53x349 : Entry := ⟨((-775,-50,170),(-170,425,-650),(50,670,425)),3,0,40⟩
/-- Rotation entry 350 in the panel certificates modulo 53. -/
noncomputable def e53x350 : Entry := ⟨((-215,-670,370),(730,-295,-110),(-230,-310,-695)),3,0,41⟩
/-- Rotation entry 351 in the panel certificates modulo 53. -/
noncomputable def e53x351 : Entry := ⟨((-670,-425,50),(50,-170,-775),(425,-650,170)),3,0,46⟩
/-- Rotation entry 352 in the panel certificates modulo 53. -/
noncomputable def e53x352 : Entry := ⟨((-790,70,-55),(55,770,190),(-70,-185,770)),3,0,47⟩
/-- Rotation entry 353 in the panel certificates modulo 53. -/
noncomputable def e53x353 : Entry := ⟨((-55,190,770),(-790,55,-70),(-70,-770,185)),3,0,48⟩
/-- Rotation entry 354 in the panel certificates modulo 53. -/
noncomputable def e53x354 : Entry := ⟨((720,-315,120),(-27,-336,-720),(-336,-648,315)),0,1,5⟩
/-- Rotation entry 355 in the panel certificates modulo 53. -/
noncomputable def e53x355 : Entry := ⟨((-180,-765,-120),(-747,204,-180),(-204,-72,765)),0,1,9⟩
/-- Rotation entry 356 in the panel certificates modulo 53. -/
noncomputable def e53x356 : Entry := ⟨((-765,-120,-180),(-216,387,660),(12,-684,405)),0,1,26⟩
/-- Rotation entry 357 in the panel certificates modulo 53. -/
noncomputable def e53x357 : Entry := ⟨((72,-579,540),(-180,-540,-555),(771,-72,-180)),0,1,32⟩
/-- Rotation entry 358 in the panel certificates modulo 53. -/
noncomputable def e53x358 : Entry := ⟨((-324,93,720),(468,-576,285),(-555,-540,-180)),0,1,48⟩
/-- Rotation entry 359 in the panel certificates modulo 53. -/
noncomputable def e53x359 : Entry := ⟨((-285,-684,-288),(720,-180,-285),(-180,363,-684)),0,6,18⟩
/-- Rotation entry 360 in the panel certificates modulo 53. -/
noncomputable def e53x360 : Entry := ⟨((-370,89,698),(-230,730,-215),(-665,-302,-314)),1,6,5⟩
/-- Rotation entry 361 in the panel certificates modulo 53. -/
noncomputable def e53x361 : Entry := ⟨((-730,-55,-310),(-110,778,121),(-295,-154,722)),1,6,9⟩
/-- Rotation entry 362 in the panel certificates modulo 53. -/
noncomputable def e53x362 : Entry := ⟨((505,-218,574),(310,-551,-482),(-530,-530,265)),1,6,26⟩
/-- Rotation entry 363 in the panel certificates modulo 53. -/
noncomputable def e53x363 : Entry := ⟨((-180,-765,120),(720,-120,315),(-285,180,720)),0,0,10⟩
/-- Rotation entry 364 in the panel certificates modulo 53. -/
noncomputable def e53x364 : Entry := ⟨((-720,180,-285),(315,120,-720),(-120,-765,-180)),0,0,17⟩
/-- Rotation entry 365 in the panel certificates modulo 53. -/
noncomputable def e53x365 : Entry := ⟨((-765,-120,-180),(-180,720,285),(120,315,-720)),0,0,26⟩
/-- Rotation entry 366 in the panel certificates modulo 53. -/
noncomputable def e53x366 : Entry := ⟨((-405,-540,-420),(-660,180,405),(-180,555,-540)),0,0,33⟩
/-- Rotation entry 367 in the panel certificates modulo 53. -/
noncomputable def e53x367 : Entry := ⟨((-405,-180,-660),(-540,555,180),(-420,-540,405)),0,0,40⟩
/-- Rotation entry 368 in the panel certificates modulo 53. -/
noncomputable def e53x368 : Entry := ⟨((-540,-405,-420),(-180,660,-405),(555,-180,-540)),0,0,47⟩
/-- Rotation entry 369 in the panel certificates modulo 53. -/
noncomputable def e53x369 : Entry := ⟨((-55,-530,590),(-730,265,170),(-310,-530,-505)),3,0,2⟩
/-- Rotation entry 370 in the panel certificates modulo 53. -/
noncomputable def e53x370 : Entry := ⟨((-741,-288,0),(-288,741,0),(0,0,795)),0,1,4⟩
/-- Rotation entry 371 in the panel certificates modulo 53. -/
noncomputable def e53x371 : Entry := ⟨((-27,-336,-720),(720,-315,120),(-336,-648,315)),0,1,5⟩
/-- Rotation entry 372 in the panel certificates modulo 53. -/
noncomputable def e53x372 : Entry := ⟨((675,-420,0),(252,405,-636),(-336,-540,-477)),0,3,4⟩
/-- Rotation entry 373 in the panel certificates modulo 53. -/
noncomputable def e53x373 : Entry := ⟨((-747,-180,-204),(-204,765,72),(180,120,-765)),0,3,5⟩
/-- Rotation entry 374 in the panel certificates modulo 53. -/
noncomputable def e53x374 : Entry := ⟨((69,-792,0),(0,0,-795),(792,69,0)),0,4,4⟩
/-- Rotation entry 375 in the panel certificates modulo 53. -/
noncomputable def e53x375 : Entry := ⟨((252,-336,675),(-405,540,420),(-636,-477,0)),0,4,36⟩
/-- Rotation entry 376 in the panel certificates modulo 53. -/
noncomputable def e53x376 : Entry := ⟨((405,-252,636),(-540,336,477),(-420,-675,0)),0,6,4⟩
/-- Rotation entry 377 in the panel certificates modulo 53. -/
noncomputable def e53x377 : Entry := ⟨((-650,26,457),(50,793,26),(-455,50,-650)),3,6,5⟩
/-- Rotation entry 378 in the panel certificates modulo 53. -/
noncomputable def e53x378 : Entry := ⟨((-265,-530,530),(170,505,590),(-730,310,-55)),3,0,12⟩
/-- Rotation entry 379 in the panel certificates modulo 53. -/
noncomputable def e53x379 : Entry := ⟨((490,-505,370),(455,610,230),(430,-70,-665)),3,0,21⟩
/-- Rotation entry 380 in the panel certificates modulo 53. -/
noncomputable def e53x380 : Entry := ⟨((530,-265,530),(106,742,265),(-583,-106,530)),1,4,0⟩
/-- Rotation entry 381 in the panel certificates modulo 53. -/
noncomputable def e53x381 : Entry := ⟨((-70,-430,665),(610,-455,-230),(505,490,370)),1,0,10⟩
/-- Rotation entry 382 in the panel certificates modulo 53. -/
noncomputable def e53x382 : Entry := ⟨((-350,-650,295),(-550,455,350),(-455,-50,-650)),1,0,11⟩
/-- Rotation entry 383 in the panel certificates modulo 53. -/
noncomputable def e53x383 : Entry := ⟨((-310,-730,-55),(-530,265,-530),(-505,170,590)),1,0,14⟩
/-- Rotation entry 384 in the panel certificates modulo 53. -/
noncomputable def e53x384 : Entry := ⟨((-530,-530,265),(310,55,730),(-505,590,170)),1,0,17⟩
/-- Rotation entry 385 in the panel certificates modulo 53. -/
noncomputable def e53x385 : Entry := ⟨((455,-490,-430),(610,505,70),(230,-370,665)),1,0,32⟩
/-- Rotation entry 386 in the panel certificates modulo 53. -/
noncomputable def e53x386 : Entry := ⟨((-370,-670,215),(-695,310,-230),(110,-295,-730)),1,0,33⟩
/-- Rotation entry 387 in the panel certificates modulo 53. -/
noncomputable def e53x387 : Entry := ⟨((50,-775,170),(-425,-170,-650),(670,-50,-425)),1,0,50⟩
/-- Rotation entry 388 in the panel certificates modulo 53. -/
noncomputable def e53x388 : Entry := ⟨((-550,-350,455),(-350,-295,-650),(-455,650,-50)),3,0,10⟩
/-- Rotation entry 389 in the panel certificates modulo 53. -/
noncomputable def e53x389 : Entry := ⟨((50,-455,650),(-650,350,295),(-455,-550,-350)),3,0,14⟩
/-- Rotation entry 390 in the panel certificates modulo 53. -/
noncomputable def e53x390 : Entry := ⟨((-455,-430,490),(-610,70,-505),(230,-665,-370)),3,0,33⟩
/-- Rotation entry 391 in the panel certificates modulo 53. -/
noncomputable def e53x391 : Entry := ⟨((-576,-93,540),(-285,720,-180),(468,324,555)),0,1,11⟩
/-- Rotation entry 392 in the panel certificates modulo 53. -/
noncomputable def e53x392 : Entry := ⟨((-432,99,660),(-660,-180,-405),(99,-768,180)),0,1,36⟩
/-- Rotation entry 393 in the panel certificates modulo 53. -/
noncomputable def e53x393 : Entry := ⟨((-336,-540,-477),(252,405,-636),(675,-420,0)),0,3,4⟩
/-- Rotation entry 394 in the panel certificates modulo 53. -/
noncomputable def e53x394 : Entry := ⟨((-747,180,-204),(180,-120,-765),(-204,-765,72)),0,3,11⟩
/-- Rotation entry 395 in the panel certificates modulo 53. -/
noncomputable def e53x395 : Entry := ⟨((-315,-120,720),(-648,-315,-336),(336,-720,27)),0,3,17⟩
/-- Rotation entry 396 in the panel certificates modulo 53. -/
noncomputable def e53x396 : Entry := ⟨((-72,-540,-579),(180,555,-540),(771,-180,72)),0,3,36⟩
/-- Rotation entry 397 in the panel certificates modulo 53. -/
noncomputable def e53x397 : Entry := ⟨((27,-336,720),(720,315,120),(-336,648,315)),0,4,11⟩
/-- Rotation entry 398 in the panel certificates modulo 53. -/
noncomputable def e53x398 : Entry := ⟨((-684,12,405),(120,765,180),(-387,216,-660)),0,4,17⟩
/-- Rotation entry 399 in the panel certificates modulo 53. -/
noncomputable def e53x399 : Entry := ⟨((660,-387,216),(180,-120,-765),(-405,-684,12)),0,6,11⟩
/-- Rotation entry 400 in the panel certificates modulo 53. -/
noncomputable def e53x400 : Entry := ⟨((-180,120,765),(285,-720,180),(-720,-315,-120)),0,0,11⟩
/-- Rotation entry 401 in the panel certificates modulo 53. -/
noncomputable def e53x401 : Entry := ⟨((-310,-295,-670),(-230,730,-215),(-695,-110,370)),1,0,5⟩
/-- Rotation entry 402 in the panel certificates modulo 53. -/
noncomputable def e53x402 : Entry := ⟨((-610,-505,-70),(455,-490,-430),(-230,370,-665)),1,0,32⟩
/-- Rotation entry 403 in the panel certificates modulo 53. -/
noncomputable def e53x403 : Entry := ⟨((-720,120,315),(-120,603,-504),(315,504,528)),0,6,9⟩
/-- Rotation entry 404 in the panel certificates modulo 53. -/
noncomputable def e53x404 : Entry := ⟨((265,-530,-530),(170,590,-505),(-730,-55,-310)),1,0,9⟩
/-- Rotation entry 405 in the panel certificates modulo 53. -/
noncomputable def e53x405 : Entry := ⟨((-350,-650,295),(455,50,650),(550,-455,-350)),1,0,11⟩
/-- Rotation entry 406 in the panel certificates modulo 53. -/
noncomputable def e53x406 : Entry := ⟨((-636,477,0),(0,0,795),(-477,-636,0)),0,1,0⟩
/-- Rotation entry 407 in the panel certificates modulo 53. -/
noncomputable def e53x407 : Entry := ⟨((-230,215,730),(310,-670,295),(-695,-370,-110)),3,0,9⟩
/-- Rotation entry 408 in the panel certificates modulo 53. -/
noncomputable def e53x408 : Entry := ⟨((-180,-555,-540),(660,180,-405),(405,-540,420)),0,0,53⟩
/-- Rotation entry 409 in the panel certificates modulo 53. -/
noncomputable def e53x409 : Entry := ⟨((-670,-310,-295),(215,230,-730),(-370,695,110)),1,0,21⟩
/-- Rotation entry 410 in the panel certificates modulo 53. -/
noncomputable def e53x410 : Entry := ⟨((-670,50,425),(425,170,650),(50,-775,170)),1,0,50⟩
/-- Rotation entry 411 in the panel certificates modulo 53. -/
noncomputable def e53x411 : Entry := ⟨((-670,-215,-370),(-310,-230,695),(295,-730,-110)),3,0,50⟩
/-- Rotation entry 412 in the panel certificates modulo 53. -/
noncomputable def e53x412 : Entry := ⟨((-252,-636,405),(675,0,420),(336,-477,-540)),0,1,2⟩
/-- Rotation entry 413 in the panel certificates modulo 53. -/
noncomputable def e53x413 : Entry := ⟨((285,-720,-180),(576,93,540),(-468,-324,555)),0,1,12⟩
/-- Rotation entry 414 in the panel certificates modulo 53. -/
noncomputable def e53x414 : Entry := ⟨((-315,-120,-720),(504,-603,-120),(-528,-504,315)),0,1,18⟩
/-- Rotation entry 415 in the panel certificates modulo 53. -/
noncomputable def e53x415 : Entry := ⟨((-720,180,285),(324,555,468),(93,-540,576)),0,3,18⟩
/-- Rotation entry 416 in the panel certificates modulo 53. -/
noncomputable def e53x416 : Entry := ⟨((-675,0,-420),(252,-636,-405),(-336,-477,540)),0,4,2⟩
/-- Rotation entry 417 in the panel certificates modulo 53. -/
noncomputable def e53x417 : Entry := ⟨((-720,-315,120),(27,-336,-720),(-336,648,-315)),0,4,12⟩
/-- Rotation entry 418 in the panel certificates modulo 53. -/
noncomputable def e53x418 : Entry := ⟨((363,-684,180),(180,285,720),(-684,-288,285)),0,4,21⟩
/-- Rotation entry 419 in the panel certificates modulo 53. -/
noncomputable def e53x419 : Entry := ⟨((-405,-636,-252),(-540,477,-336),(420,0,-675)),0,6,2⟩
/-- Rotation entry 420 in the panel certificates modulo 53. -/
noncomputable def e53x420 : Entry := ⟨((120,-504,-603),(315,-528,504),(-720,-315,120)),0,6,12⟩
/-- Rotation entry 421 in the panel certificates modulo 53. -/
noncomputable def e53x421 : Entry := ⟨((350,-650,-295),(694,233,310),(-167,-394,670)),3,4,5⟩
/-- Rotation entry 422 in the panel certificates modulo 53. -/
noncomputable def e53x422 : Entry := ⟨((-636,0,-477),(0,795,0),(477,0,-636)),0,3,0⟩
/-- Rotation entry 423 in the panel certificates modulo 53. -/
noncomputable def e53x423 : Entry := ⟨((-665,430,70),(230,455,-610),(-370,-490,-505)),1,0,16⟩
/-- Rotation entry 424 in the panel certificates modulo 53. -/
noncomputable def e53x424 : Entry := ⟨((-790,-55,-70),(55,190,-770),(70,-770,-185)),1,0,43⟩
/-- Rotation entry 425 in the panel certificates modulo 53. -/
noncomputable def e53x425 : Entry := ⟨((-665,-370,-230),(-70,505,-610),(430,-490,-455)),3,0,43⟩
/-- Rotation entry 426 in the panel certificates modulo 53. -/
noncomputable def e53x426 : Entry := ⟨((-432,-99,-660),(660,-180,-405),(-99,-768,180)),0,4,33⟩
/-- Rotation entry 427 in the panel certificates modulo 53. -/
noncomputable def e53x427 : Entry := ⟨((-180,-660,405),(99,-432,-660),(-768,99,-180)),0,4,46⟩
/-- Rotation entry 428 in the panel certificates modulo 53. -/
noncomputable def e53x428 : Entry := ⟨((-660,405,180),(-216,-12,-765),(-387,-684,120)),0,4,51⟩
/-- Rotation entry 429 in the panel certificates modulo 53. -/
noncomputable def e53x429 : Entry := ⟨((-555,180,540),(-180,660,-405),(540,405,420)),0,0,47⟩
/-- Rotation entry 430 in the panel certificates modulo 53. -/
noncomputable def e53x430 : Entry := ⟨((-530,106,583),(-530,265,-530),(265,742,106)),1,5,0⟩
/-- Rotation entry 431 in the panel certificates modulo 53. -/
noncomputable def e53x431 : Entry := ⟨((530,106,583),(530,265,-530),(-265,742,106)),4,5,0⟩
/-- Rotation entry 432 in the panel certificates modulo 53. -/
noncomputable def e53x432 : Entry := ⟨((-420,675,0),(-675,-420,0),(0,0,-795)),0,0,1⟩
/-- Rotation entry 433 in the panel certificates modulo 53. -/
noncomputable def e53x433 : Entry := ⟨((0,795,0),(420,0,-675),(-675,0,-420)),0,0,2⟩
/-- Rotation entry 434 in the panel certificates modulo 53. -/
noncomputable def e53x434 : Entry := ⟨((0,795,0),(-420,0,-675),(675,0,-420)),0,0,3⟩
/-- Rotation entry 435 in the panel certificates modulo 53. -/
noncomputable def e53x435 : Entry := ⟨((420,675,0),(675,-420,0),(0,0,-795)),0,0,4⟩
/-- Rotation entry 436 in the panel certificates modulo 53. -/
noncomputable def e53x436 : Entry := ⟨((720,315,-120),(-180,120,-765),(-285,720,180)),0,0,12⟩
/-- Rotation entry 437 in the panel certificates modulo 53. -/
noncomputable def e53x437 : Entry := ⟨((-315,720,120),(-720,-285,-180),(120,180,-765)),0,0,13⟩
/-- Rotation entry 438 in the panel certificates modulo 53. -/
noncomputable def e53x438 : Entry := ⟨((-315,120,720),(-720,-180,-285),(-120,765,-180)),0,0,15⟩
/-- Rotation entry 439 in the panel certificates modulo 53. -/
noncomputable def e53x439 : Entry := ⟨((-120,765,180),(-315,120,-720),(-720,-180,285)),0,0,16⟩
/-- Rotation entry 440 in the panel certificates modulo 53. -/
noncomputable def e53x440 : Entry := ⟨((120,765,180),(315,120,-720),(720,-180,285)),0,0,17⟩
/-- Rotation entry 441 in the panel certificates modulo 53. -/
noncomputable def e53x441 : Entry := ⟨((315,120,720),(720,-180,-285),(120,765,-180)),0,0,18⟩
/-- Rotation entry 442 in the panel certificates modulo 53. -/
noncomputable def e53x442 : Entry := ⟨((315,720,120),(720,-285,-180),(-120,180,-765)),0,0,20⟩
/-- Rotation entry 443 in the panel certificates modulo 53. -/
noncomputable def e53x443 : Entry := ⟨((180,720,285),(765,-120,-180),(120,-315,720)),0,0,23⟩
/-- Rotation entry 444 in the panel certificates modulo 53. -/
noncomputable def e53x444 : Entry := ⟨((-180,720,285),(-765,-120,-180),(-120,-315,720)),0,0,26⟩
/-- Rotation entry 445 in the panel certificates modulo 53. -/
noncomputable def e53x445 : Entry := ⟨((-540,180,555),(420,-405,540),(405,660,180)),0,0,31⟩
/-- Rotation entry 446 in the panel certificates modulo 53. -/
noncomputable def e53x446 : Entry := ⟨((420,540,405),(540,-555,180),(-405,-180,660)),0,0,34⟩
/-- Rotation entry 447 in the panel certificates modulo 53. -/
noncomputable def e53x447 : Entry := ⟨((-420,540,405),(-540,-555,180),(405,-180,660)),0,0,35⟩
/-- Rotation entry 448 in the panel certificates modulo 53. -/
noncomputable def e53x448 : Entry := ⟨((540,180,555),(-420,-405,540),(-405,660,180)),0,0,38⟩
/-- Rotation entry 449 in the panel certificates modulo 53. -/
noncomputable def e53x449 : Entry := ⟨((420,405,540),(405,-660,180),(-540,-180,555)),0,0,39⟩
/-- Rotation entry 450 in the panel certificates modulo 53. -/
noncomputable def e53x450 : Entry := ⟨((-540,555,180),(-405,-180,-660),(420,540,-405)),0,0,40⟩
/-- Rotation entry 451 in the panel certificates modulo 53. -/
noncomputable def e53x451 : Entry := ⟨((540,555,180),(405,-180,-660),(-420,540,-405)),0,0,41⟩
/-- Rotation entry 452 in the panel certificates modulo 53. -/
noncomputable def e53x452 : Entry := ⟨((-420,405,540),(-405,-660,180),(540,-180,555)),0,0,42⟩
/-- Rotation entry 453 in the panel certificates modulo 53. -/
noncomputable def e53x453 : Entry := ⟨((-180,660,405),(-540,-405,420),(555,-180,540)),0,0,44⟩
/-- Rotation entry 454 in the panel certificates modulo 53. -/
noncomputable def e53x454 : Entry := ⟨((555,540,-180),(180,-405,-660),(540,-420,405)),0,0,50⟩
/-- Rotation entry 455 in the panel certificates modulo 53. -/
noncomputable def e53x455 : Entry := ⟨((405,420,540),(180,540,-555),(-660,405,180)),0,0,51⟩
/-- Rotation entry 456 in the panel certificates modulo 53. -/
noncomputable def e53x456 : Entry := ⟨((-180,555,540),(-405,-540,420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 457 in the panel certificates modulo 53. -/
noncomputable def e53x457 : Entry := ⟨((180,555,540),(405,-540,420),(-660,-180,405)),0,0,53⟩
/-- Rotation entry 458 in the panel certificates modulo 53. -/
noncomputable def e53x458 : Entry := ⟨((-405,420,540),(-180,540,-555),(660,405,180)),0,0,54⟩
/-- Rotation entry 459 in the panel certificates modulo 53. -/
noncomputable def e53x459 : Entry := ⟨((-230,-215,730),(-310,-670,-295),(-695,370,-110)),1,0,7⟩
/-- Rotation entry 460 in the panel certificates modulo 53. -/
noncomputable def e53x460 : Entry := ⟨((505,490,370),(70,430,-665),(610,-455,-230)),1,0,10⟩
/-- Rotation entry 461 in the panel certificates modulo 53. -/
noncomputable def e53x461 : Entry := ⟨((-295,350,650),(350,-550,455),(650,455,50)),1,0,22⟩
/-- Rotation entry 462 in the panel certificates modulo 53. -/
noncomputable def e53x462 : Entry := ⟨((650,170,425),(425,50,-670),(170,-775,50)),1,0,37⟩
/-- Rotation entry 463 in the panel certificates modulo 53. -/
noncomputable def e53x463 : Entry := ⟨((70,505,610),(-665,370,-230),(430,490,-455)),1,0,48⟩
/-- Rotation entry 464 in the panel certificates modulo 53. -/
noncomputable def e53x464 : Entry := ⟨((-70,185,770),(790,70,55),(55,-770,190)),1,0,49⟩
/-- Rotation entry 465 in the panel certificates modulo 53. -/
noncomputable def e53x465 : Entry := ⟨((-505,490,370),(-70,430,-665),(-610,-455,-230)),4,0,7⟩
/-- Rotation entry 466 in the panel certificates modulo 53. -/
noncomputable def e53x466 : Entry := ⟨((695,370,-110),(230,-215,730),(-310,670,295)),4,0,10⟩
/-- Rotation entry 467 in the panel certificates modulo 53. -/
noncomputable def e53x467 : Entry := ⟨((430,-70,665),(490,-505,-370),(-455,-610,230)),4,0,22⟩
/-- Rotation entry 468 in the panel certificates modulo 53. -/
noncomputable def e53x468 : Entry := ⟨((-70,505,610),(665,370,-230),(-430,490,-455)),4,0,45⟩
/-- Rotation entry 469 in the panel certificates modulo 53. -/
noncomputable def e53x469 : Entry := ⟨((-425,650,170),(-670,-425,-50),(50,-170,775)),4,0,49⟩
/-- Rotation entry 470 in the panel certificates modulo 53. -/
noncomputable def e53x470 : Entry := ⟨((795,0,0),(0,-741,288),(0,288,741)),0,6,29⟩
/-- Rotation entry 471 in the panel certificates modulo 53. -/
noncomputable def e53x471 : Entry := ⟨((-765,-12,216),(120,-684,387),(180,405,660)),0,6,43⟩
/-- Rotation entry 472 in the panel certificates modulo 53. -/
noncomputable def e53x472 : Entry := ⟨((555,540,180),(540,-579,72),(-180,-72,771)),0,6,48⟩
/-- Rotation entry 473 in the panel certificates modulo 53. -/
noncomputable def e53x473 : Entry := ⟨((765,-120,180),(120,-315,-720),(180,720,-285)),0,0,24⟩
/-- Rotation entry 474 in the panel certificates modulo 53. -/
noncomputable def e53x474 : Entry := ⟨((730,310,55),(-170,505,-590),(-265,530,530)),1,0,6⟩
/-- Rotation entry 475 in the panel certificates modulo 53. -/
noncomputable def e53x475 : Entry := ⟨((-430,-70,665),(-490,-505,-370),(455,-610,230)),1,0,27⟩
/-- Rotation entry 476 in the panel certificates modulo 53. -/
noncomputable def e53x476 : Entry := ⟨((770,-70,185),(-55,-790,-70),(-190,-55,770)),1,0,40⟩
/-- Rotation entry 477 in the panel certificates modulo 53. -/
noncomputable def e53x477 : Entry := ⟨((-370,665,230),(490,430,-455),(505,70,610)),1,0,41⟩
/-- Rotation entry 478 in the panel certificates modulo 53. -/
noncomputable def e53x478 : Entry := ⟨((-295,-730,110),(310,-230,-695),(670,-215,370)),1,0,45⟩
/-- Rotation entry 479 in the panel certificates modulo 53. -/
noncomputable def e53x479 : Entry := ⟨((55,-770,190),(790,70,55),(-70,185,770)),1,0,49⟩
/-- Rotation entry 480 in the panel certificates modulo 53. -/
noncomputable def e53x480 : Entry := ⟨((425,170,650),(-670,50,425),(-50,775,-170)),1,0,50⟩
/-- Rotation entry 481 in the panel certificates modulo 53. -/
noncomputable def e53x481 : Entry := ⟨((-455,430,490),(-230,-665,370),(610,70,505)),1,0,53⟩
/-- Rotation entry 482 in the panel certificates modulo 53. -/
noncomputable def e53x482 : Entry := ⟨((0,-795,0),(741,0,-288),(288,0,741)),0,3,2⟩
/-- Rotation entry 483 in the panel certificates modulo 53. -/
noncomputable def e53x483 : Entry := ⟨((0,-420,675),(477,-540,-336),(636,405,252)),0,3,29⟩
/-- Rotation entry 484 in the panel certificates modulo 53. -/
noncomputable def e53x484 : Entry := ⟨((-189,540,552),(-420,405,-540),(-648,-420,189)),0,3,31⟩
/-- Rotation entry 485 in the panel certificates modulo 53. -/
noncomputable def e53x485 : Entry := ⟨((-93,-720,324),(-540,-180,-555),(-576,285,468)),0,3,38⟩
/-- Rotation entry 486 in the panel certificates modulo 53. -/
noncomputable def e53x486 : Entry := ⟨((-215,370,670),(-446,505,-422),(622,490,-71)),1,3,39⟩
/-- Rotation entry 487 in the panel certificates modulo 53. -/
noncomputable def e53x487 : Entry := ⟨((-180,720,285),(765,120,180),(-120,-315,720)),0,0,26⟩
/-- Rotation entry 488 in the panel certificates modulo 53. -/
noncomputable def e53x488 : Entry := ⟨((265,-170,730),(530,-505,-310),(-530,-590,55)),1,0,30⟩
/-- Rotation entry 489 in the panel certificates modulo 53. -/
noncomputable def e53x489 : Entry := ⟨((-505,-530,310),(590,-530,55),(170,265,730)),4,0,2⟩
/-- Rotation entry 490 in the panel certificates modulo 53. -/
noncomputable def e53x490 : Entry := ⟨((-370,505,490),(665,70,430),(-230,-610,455)),4,0,14⟩
/-- Rotation entry 491 in the panel certificates modulo 53. -/
noncomputable def e53x491 : Entry := ⟨((-265,-170,730),(-530,-505,-310),(530,-590,55)),4,0,30⟩
/-- Rotation entry 492 in the panel certificates modulo 53. -/
noncomputable def e53x492 : Entry := ⟨((370,665,230),(-490,430,-455),(-505,70,610)),4,0,40⟩
/-- Rotation entry 493 in the panel certificates modulo 53. -/
noncomputable def e53x493 : Entry := ⟨((295,-730,110),(-310,-230,-695),(-670,-215,370)),4,0,48⟩
/-- Rotation entry 494 in the panel certificates modulo 53. -/
noncomputable def e53x494 : Entry := ⟨((-603,-120,504),(-504,315,-528),(-120,-720,-315)),0,3,22⟩
/-- Rotation entry 495 in the panel certificates modulo 53. -/
noncomputable def e53x495 : Entry := ⟨((216,-660,387),(-12,-405,-684),(765,180,-120)),0,3,27⟩
/-- Rotation entry 496 in the panel certificates modulo 53. -/
noncomputable def e53x496 : Entry := ⟨((387,120,684),(216,-765,12),(660,180,-405)),0,3,53⟩
/-- Rotation entry 497 in the panel certificates modulo 53. -/
noncomputable def e53x497 : Entry := ⟨((170,-505,590),(730,310,55),(265,-530,-530)),1,0,6⟩
/-- Rotation entry 498 in the panel certificates modulo 53. -/
noncomputable def e53x498 : Entry := ⟨((-695,-110,370),(230,-730,215),(310,295,670)),1,0,5⟩
/-- Rotation entry 499 in the panel certificates modulo 53. -/
noncomputable def e53x499 : Entry := ⟨((-610,230,455),(-70,665,-430),(505,370,490)),1,0,12⟩
/-- Rotation entry 500 in the panel certificates modulo 53. -/
noncomputable def e53x500 : Entry := ⟨((370,505,490),(-665,70,430),(230,-610,455)),1,0,19⟩
/-- Rotation entry 501 in the panel certificates modulo 53. -/
noncomputable def e53x501 : Entry := ⟨((190,-770,55),(-55,-70,-790),(-770,-185,70)),1,0,31⟩
/-- Rotation entry 502 in the panel certificates modulo 53. -/
noncomputable def e53x502 : Entry := ⟨((-190,-770,55),(55,-70,-790),(770,-185,70)),4,0,38⟩
/-- Rotation entry 503 in the panel certificates modulo 53. -/
noncomputable def e53x503 : Entry := ⟨((648,-315,336),(-336,-720,-27),(-315,120,720)),0,3,15⟩
/-- Rotation entry 504 in the panel certificates modulo 53. -/
noncomputable def e53x504 : Entry := ⟨((324,555,468),(-720,180,285),(93,-540,576)),0,3,18⟩
/-- Rotation entry 505 in the panel certificates modulo 53. -/
noncomputable def e53x505 : Entry := ⟨((540,420,405),(477,0,-636),(336,-675,252)),0,3,45⟩
/-- Rotation entry 506 in the panel certificates modulo 53. -/
noncomputable def e53x506 : Entry := ⟨((-720,315,-120),(180,120,-765),(285,720,180)),0,0,5⟩
/-- Rotation entry 507 in the panel certificates modulo 53. -/
noncomputable def e53x507 : Entry := ⟨((-555,540,-180),(-180,-405,-660),(-540,-420,405)),0,0,43⟩
/-- Rotation entry 508 in the panel certificates modulo 53. -/
noncomputable def e53x508 : Entry := ⟨((180,660,405),(540,-405,420),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 509 in the panel certificates modulo 53. -/
noncomputable def e53x509 : Entry := ⟨((-695,370,-110),(-230,-215,730),(310,670,295)),1,0,7⟩
/-- Rotation entry 510 in the panel certificates modulo 53. -/
noncomputable def e53x510 : Entry := ⟨((425,650,170),(670,-425,-50),(-50,-170,775)),1,0,44⟩
/-- Rotation entry 511 in the panel certificates modulo 53. -/
noncomputable def e53x511 : Entry := ⟨((230,-215,730),(310,-670,-295),(695,370,-110)),4,0,10⟩
/-- Rotation entry 512 in the panel certificates modulo 53. -/
noncomputable def e53x512 : Entry := ⟨((295,350,650),(-350,-550,455),(-650,455,50)),4,0,27⟩
/-- Rotation entry 513 in the panel certificates modulo 53. -/
noncomputable def e53x513 : Entry := ⟨((-650,170,425),(-425,50,-670),(-170,-775,50)),4,0,32⟩
/-- Rotation entry 514 in the panel certificates modulo 53. -/
noncomputable def e53x514 : Entry := ⟨((70,185,770),(-790,70,55),(-55,-770,190)),4,0,44⟩
/-- Rotation entry 515 in the panel certificates modulo 53. -/
noncomputable def e53x515 : Entry := ⟨((-795,0,0),(0,-741,288),(0,288,741)),0,6,29⟩
/-- Rotation entry 516 in the panel certificates modulo 53. -/
noncomputable def e53x516 : Entry := ⟨((-555,540,180),(-540,-579,72),(180,-72,771)),0,6,45⟩
/-- Rotation entry 517 in the panel certificates modulo 53. -/
noncomputable def e53x517 : Entry := ⟨((765,-12,216),(-120,-684,387),(-180,405,660)),0,6,50⟩
/-- Rotation entry 518 in the panel certificates modulo 53. -/
noncomputable def e53x518 : Entry := ⟨((-765,-120,180),(-120,-315,-720),(-180,720,-285)),0,0,25⟩
/-- Rotation entry 519 in the panel certificates modulo 53. -/
noncomputable def e53x519 : Entry := ⟨((505,-530,310),(-590,-530,55),(-170,265,730)),1,0,3⟩
/-- Rotation entry 520 in the panel certificates modulo 53. -/
noncomputable def e53x520 : Entry := ⟨((-770,-70,185),(55,-790,-70),(190,-55,770)),4,0,41⟩
/-- Rotation entry 521 in the panel certificates modulo 53. -/
noncomputable def e53x521 : Entry := ⟨((455,430,490),(230,-665,370),(-610,70,505)),4,0,52⟩
/-- Rotation entry 522 in the panel certificates modulo 53. -/
noncomputable def e53x522 : Entry := ⟨((0,-795,0),(-741,0,-288),(-288,0,741)),0,2,3⟩
/-- Rotation entry 523 in the panel certificates modulo 53. -/
noncomputable def e53x523 : Entry := ⟨((-216,-660,387),(12,-405,-684),(-765,180,-120)),0,2,22⟩
/-- Rotation entry 524 in the panel certificates modulo 53. -/
noncomputable def e53x524 : Entry := ⟨((603,-120,504),(504,315,-528),(120,-720,-315)),0,2,27⟩
/-- Rotation entry 525 in the panel certificates modulo 53. -/
noncomputable def e53x525 : Entry := ⟨((0,-420,675),(-477,-540,-336),(-636,405,252)),0,2,29⟩
/-- Rotation entry 526 in the panel certificates modulo 53. -/
noncomputable def e53x526 : Entry := ⟨((93,-720,324),(540,-180,-555),(576,285,468)),0,2,31⟩
/-- Rotation entry 527 in the panel certificates modulo 53. -/
noncomputable def e53x527 : Entry := ⟨((189,540,552),(420,405,-540),(648,-420,189)),0,2,38⟩
/-- Rotation entry 528 in the panel certificates modulo 53. -/
noncomputable def e53x528 : Entry := ⟨((-387,120,684),(-216,-765,12),(-660,180,-405)),0,2,52⟩
/-- Rotation entry 529 in the panel certificates modulo 53. -/
noncomputable def e53x529 : Entry := ⟨((-170,-505,590),(-730,310,55),(-265,-530,-530)),4,0,11⟩
/-- Rotation entry 530 in the panel certificates modulo 53. -/
noncomputable def e53x530 : Entry := ⟨((610,230,455),(70,665,-430),(-505,370,490)),4,0,5⟩
/-- Rotation entry 531 in the panel certificates modulo 53. -/
noncomputable def e53x531 : Entry := ⟨((695,-110,370),(-230,-730,215),(-310,295,670)),4,0,12⟩
/-- Rotation entry 532 in the panel certificates modulo 53. -/
noncomputable def e53x532 : Entry := ⟨((-730,310,55),(170,505,-590),(265,530,530)),4,0,11⟩
/-- Rotation entry 533 in the panel certificates modulo 53. -/
noncomputable def e53x533 : Entry := ⟨((-425,170,650),(670,50,425),(50,775,-170)),4,0,43⟩
/-- Rotation entry 534 in the panel certificates modulo 53. -/
noncomputable def e53x534 : Entry := ⟨((-55,-770,190),(-790,70,55),(70,185,770)),4,0,44⟩
/-- Rotation entry 535 in the panel certificates modulo 53. -/
noncomputable def e53x535 : Entry := ⟨((215,370,670),(446,505,-422),(-622,490,-71)),4,2,42⟩
/-- Rotation entry 536 in the panel certificates modulo 53. -/
noncomputable def e53x536 : Entry := ⟨((-324,555,468),(720,180,285),(-93,-540,576)),0,2,15⟩
/-- Rotation entry 537 in the panel certificates modulo 53. -/
noncomputable def e53x537 : Entry := ⟨((-648,-315,336),(336,-720,-27),(315,120,720)),0,2,18⟩
/-- Rotation entry 538 in the panel certificates modulo 53. -/
noncomputable def e53x538 : Entry := ⟨((-540,420,405),(-477,0,-636),(-336,-675,252)),0,2,48⟩
/-- Rotation entry 539 in the panel certificates modulo 53. -/
noncomputable def e53x539 : Entry := ⟨((530,530,265),(-265,-106,742),(530,-583,106)),2,5,0⟩
/-- Rotation entry 540 in the panel certificates modulo 53. -/
noncomputable def e53x540 : Entry := ⟨((583,-106,-530),(-530,-265,-530),(106,-742,265)),3,1,0⟩
/-- Rotation entry 541 in the panel certificates modulo 53. -/
noncomputable def e53x541 : Entry := ⟨((530,265,-530),(530,106,583),(265,-742,-106)),4,5,0⟩
/-- Rotation entry 542 in the panel certificates modulo 53. -/
noncomputable def e53x542 : Entry := ⟨((-530,265,-530),(-530,106,583),(-265,-742,-106)),1,5,0⟩
/-- Rotation entry 543 in the panel certificates modulo 53. -/
noncomputable def e53x543 : Entry := ⟨((-583,-106,-530),(530,-265,-530),(-106,-742,265)),2,4,0⟩
/-- Rotation entry 544 in the panel certificates modulo 53. -/
noncomputable def e53x544 : Entry := ⟨((-530,530,265),(265,-106,742),(-530,-583,106)),3,5,0⟩
/-- Rotation entry 545 in the panel certificates modulo 53. -/
noncomputable def e53x545 : Entry := ⟨((-93,-720,-324),(540,180,-555),(576,-285,468)),0,2,39⟩
/-- Rotation entry 546 in the panel certificates modulo 53. -/
noncomputable def e53x546 : Entry := ⟨((720,-180,285),(324,555,-468),(-93,540,576)),0,2,17⟩
/-- Rotation entry 547 in the panel certificates modulo 53. -/
noncomputable def e53x547 : Entry := ⟨((765,180,120),(-72,-204,765),(204,-747,-180)),0,4,28⟩
/-- Rotation entry 548 in the panel certificates modulo 53. -/
noncomputable def e53x548 : Entry := ⟨((-120,-765,-180),(-180,204,-747),(-765,72,204)),0,6,17⟩
/-- Rotation entry 549 in the panel certificates modulo 53. -/
noncomputable def e53x549 : Entry := ⟨((70,-505,-610),(-430,490,-455),(-665,-370,230)),4,0,45⟩
/-- Rotation entry 550 in the panel certificates modulo 53. -/
noncomputable def e53x550 : Entry := ⟨((477,0,636),(540,420,-405),(336,-675,-252)),0,2,43⟩
/-- Rotation entry 551 in the panel certificates modulo 53. -/
noncomputable def e53x551 : Entry := ⟨((120,-684,387),(-765,-12,216),(-180,-405,-660)),0,6,43⟩
/-- Rotation entry 552 in the panel certificates modulo 53. -/
noncomputable def e53x552 : Entry := ⟨((-120,-180,-765),(-720,-285,180),(315,-720,120)),0,0,14⟩
/-- Rotation entry 553 in the panel certificates modulo 53. -/
noncomputable def e53x553 : Entry := ⟨((405,180,660),(-660,-99,432),(180,-768,99)),0,6,40⟩
/-- Rotation entry 554 in the panel certificates modulo 53. -/
noncomputable def e53x554 : Entry := ⟨((505,-590,170),(530,530,265),(-310,-55,730)),2,0,18⟩
/-- Rotation entry 555 in the panel certificates modulo 53. -/
noncomputable def e53x555 : Entry := ⟨((455,-650,-50),(550,350,455),(-350,-295,650)),4,0,9⟩
/-- Rotation entry 556 in the panel certificates modulo 53. -/
noncomputable def e53x556 : Entry := ⟨((336,315,648),(-720,120,315),(27,-720,336)),0,2,9⟩
/-- Rotation entry 557 in the panel certificates modulo 53. -/
noncomputable def e53x557 : Entry := ⟨((540,-555,-180),(579,540,72),(72,-180,771)),0,2,40⟩
/-- Rotation entry 558 in the panel certificates modulo 53. -/
noncomputable def e53x558 : Entry := ⟨((-336,315,648),(720,120,315),(-27,-720,336)),0,3,8⟩
/-- Rotation entry 559 in the panel certificates modulo 53. -/
noncomputable def e53x559 : Entry := ⟨((-180,-720,-285),(-684,285,-288),(363,180,-684)),0,3,23⟩
/-- Rotation entry 560 in the panel certificates modulo 53. -/
noncomputable def e53x560 : Entry := ⟨((-315,120,720),(-528,504,-315),(-504,-603,-120)),0,4,15⟩
/-- Rotation entry 561 in the panel certificates modulo 53. -/
noncomputable def e53x561 : Entry := ⟨((180,-555,540),(285,-468,-576),(720,324,93)),0,6,33⟩
/-- Rotation entry 562 in the panel certificates modulo 53. -/
noncomputable def e53x562 : Entry := ⟨((-180,-660,405),(120,387,684),(-765,216,12)),0,6,46⟩
/-- Rotation entry 563 in the panel certificates modulo 53. -/
noncomputable def e53x563 : Entry := ⟨((-455,-650,-50),(-550,350,455),(350,-295,650)),1,0,8⟩
/-- Rotation entry 564 in the panel certificates modulo 53. -/
noncomputable def e53x564 : Entry := ⟨((-505,-590,170),(-530,530,265),(310,-55,730)),3,0,15⟩
/-- Rotation entry 565 in the panel certificates modulo 53. -/
noncomputable def e53x565 : Entry := ⟨((315,120,720),(528,504,-315),(504,-603,-120)),0,1,18⟩
/-- Rotation entry 566 in the panel certificates modulo 53. -/
noncomputable def e53x566 : Entry := ⟨((180,-720,-285),(684,285,-288),(-363,180,-684)),0,2,26⟩
/-- Rotation entry 567 in the panel certificates modulo 53. -/
noncomputable def e53x567 : Entry := ⟨((-540,-555,-180),(-579,540,72),(-72,-180,771)),0,3,41⟩
/-- Rotation entry 568 in the panel certificates modulo 53. -/
noncomputable def e53x568 : Entry := ⟨((-180,-555,540),(-285,-468,-576),(-720,324,93)),0,6,36⟩
/-- Rotation entry 569 in the panel certificates modulo 53. -/
noncomputable def e53x569 : Entry := ⟨((180,-660,405),(-120,387,684),(765,216,12)),0,6,47⟩
/-- Rotation entry 570 in the panel certificates modulo 53. -/
noncomputable def e53x570 : Entry := ⟨((120,-180,-765),(720,-285,180),(-315,-720,120)),0,0,19⟩
/-- Rotation entry 571 in the panel certificates modulo 53. -/
noncomputable def e53x571 : Entry := ⟨((-405,180,660),(660,-99,432),(-180,-768,99)),0,6,41⟩
/-- Rotation entry 572 in the panel certificates modulo 53. -/
noncomputable def e53x572 : Entry := ⟨((-70,-505,-610),(430,490,-455),(665,-370,230)),1,0,48⟩
/-- Rotation entry 573 in the panel certificates modulo 53. -/
noncomputable def e53x573 : Entry := ⟨((-477,0,636),(-540,420,-405),(-336,-675,-252)),0,3,50⟩
/-- Rotation entry 574 in the panel certificates modulo 53. -/
noncomputable def e53x574 : Entry := ⟨((-120,-684,387),(765,-12,216),(180,-405,-660)),0,6,50⟩
/-- Rotation entry 575 in the panel certificates modulo 53. -/
noncomputable def e53x575 : Entry := ⟨((-765,180,120),(72,-204,765),(-204,-747,-180)),0,1,21⟩
/-- Rotation entry 576 in the panel certificates modulo 53. -/
noncomputable def e53x576 : Entry := ⟨((-720,-180,285),(-324,555,-468),(93,540,576)),0,3,16⟩
/-- Rotation entry 577 in the panel certificates modulo 53. -/
noncomputable def e53x577 : Entry := ⟨((120,-765,-180),(180,204,-747),(765,72,204)),0,6,16⟩
/-- Rotation entry 578 in the panel certificates modulo 53. -/
noncomputable def e53x578 : Entry := ⟨((93,-720,-324),(-540,180,-555),(-576,-285,468)),0,3,42⟩
/-- Rotation entry 579 in the panel certificates modulo 53. -/
noncomputable def e53x579 : Entry := ⟨((0,795,0),(-636,0,-477),(-477,0,636)),0,3,0⟩
/-- Rotation entry 580 in the panel certificates modulo 53. -/
noncomputable def e53x580 : Entry := ⟨((265,530,530),(-106,583,-530),(742,-106,-265)),4,4,0⟩
/-- Rotation entry 581 in the panel certificates modulo 53. -/
noncomputable def e53x581 : Entry := ⟨((730,265,-170),(-310,530,-505),(-55,530,590)),1,0,2⟩
/-- Rotation entry 582 in the panel certificates modulo 53. -/
noncomputable def e53x582 : Entry := ⟨((590,-55,530),(505,310,-530),(-170,730,265)),1,0,4⟩
/-- Rotation entry 583 in the panel certificates modulo 53. -/
noncomputable def e53x583 : Entry := ⟨((50,455,650),(-455,550,-350),(650,350,-295)),1,0,20⟩
/-- Rotation entry 584 in the panel certificates modulo 53. -/
noncomputable def e53x584 : Entry := ⟨((336,27,720),(-648,-336,315),(315,-720,-120)),0,4,13⟩
/-- Rotation entry 585 in the panel certificates modulo 53. -/
noncomputable def e53x585 : Entry := ⟨((-180,-285,720),(363,-684,-180),(684,288,285)),0,4,22⟩
/-- Rotation entry 586 in the panel certificates modulo 53. -/
noncomputable def e53x586 : Entry := ⟨((0,675,420),(-477,336,-540),(-636,-252,405)),0,4,29⟩
/-- Rotation entry 587 in the panel certificates modulo 53. -/
noncomputable def e53x587 : Entry := ⟨((468,576,285),(324,93,-720),(555,-540,180)),0,4,43⟩
/-- Rotation entry 588 in the panel certificates modulo 53. -/
noncomputable def e53x588 : Entry := ⟨((189,648,420),(-540,420,-405),(552,189,-540)),0,4,50⟩
/-- Rotation entry 589 in the panel certificates modulo 53. -/
noncomputable def e53x589 : Entry := ⟨((-405,-252,636),(420,-675,0),(540,336,477)),0,6,1⟩
/-- Rotation entry 590 in the panel certificates modulo 53. -/
noncomputable def e53x590 : Entry := ⟨((180,720,-285),(-540,-93,-576),(-555,324,468)),0,6,24⟩
/-- Rotation entry 591 in the panel certificates modulo 53. -/
noncomputable def e53x591 : Entry := ⟨((-334,-313,650),(713,-34,350),(-110,730,295)),1,4,51⟩
/-- Rotation entry 592 in the panel certificates modulo 53. -/
noncomputable def e53x592 : Entry := ⟨((-230,-215,730),(-695,370,-110),(-310,-670,-295)),1,0,7⟩
/-- Rotation entry 593 in the panel certificates modulo 53. -/
noncomputable def e53x593 : Entry := ⟨((-265,530,530),(-730,-55,-310),(-170,-590,505)),1,0,9⟩
/-- Rotation entry 594 in the panel certificates modulo 53. -/
noncomputable def e53x594 : Entry := ⟨((-295,650,350),(-350,-455,550),(650,50,455)),1,0,25⟩
/-- Rotation entry 595 in the panel certificates modulo 53. -/
noncomputable def e53x595 : Entry := ⟨((336,-540,477),(675,420,0),(-252,405,636)),0,3,1⟩
/-- Rotation entry 596 in the panel certificates modulo 53. -/
noncomputable def e53x596 : Entry := ⟨((12,-405,684),(-216,-660,-387),(-765,180,120)),0,3,21⟩
/-- Rotation entry 597 in the panel certificates modulo 53. -/
noncomputable def e53x597 : Entry := ⟨((-204,-180,747),(-765,120,-180),(72,765,204)),0,3,24⟩
/-- Rotation entry 598 in the panel certificates modulo 53. -/
noncomputable def e53x598 : Entry := ⟨((540,180,555),(576,-285,-468),(93,720,-324)),0,3,38⟩
/-- Rotation entry 599 in the panel certificates modulo 53. -/
noncomputable def e53x599 : Entry := ⟨((-99,-660,432),(-768,180,99),(180,405,660)),0,3,43⟩
/-- Rotation entry 600 in the panel certificates modulo 53. -/
noncomputable def e53x600 : Entry := ⟨((648,336,315),(-315,720,-120),(-336,-27,720)),0,4,14⟩
/-- Rotation entry 601 in the panel certificates modulo 53. -/
noncomputable def e53x601 : Entry := ⟨((-72,771,180),(540,180,-555),(579,-72,540)),0,4,39⟩
/-- Rotation entry 602 in the panel certificates modulo 53. -/
noncomputable def e53x602 : Entry := ⟨((2,-505,614),(89,-610,-502),(-790,-70,-55)),1,3,49⟩
/-- Rotation entry 603 in the panel certificates modulo 53. -/
noncomputable def e53x603 : Entry := ⟨((434,38,665),(665,-70,-430),(38,791,-70)),1,4,19⟩
/-- Rotation entry 604 in the panel certificates modulo 53. -/
noncomputable def e53x604 : Entry := ⟨((-216,-765,12),(-387,120,684),(660,-180,405)),0,2,52⟩
/-- Rotation entry 605 in the panel certificates modulo 53. -/
noncomputable def e53x605 : Entry := ⟨((-99,-180,768),(-660,-405,-180),(432,-660,-99)),0,2,54⟩
/-- Rotation entry 606 in the panel certificates modulo 53. -/
noncomputable def e53x606 : Entry := ⟨((432,-660,99),(-99,-180,-768),(-660,-405,180)),0,3,37⟩
/-- Rotation entry 607 in the panel certificates modulo 53. -/
noncomputable def e53x607 : Entry := ⟨((-425,-670,50),(-254,215,722),(622,-370,329)),4,3,53⟩
/-- Rotation entry 608 in the panel certificates modulo 53. -/
noncomputable def e53x608 : Entry := ⟨((0,795,0),(636,0,-477),(477,0,636)),0,2,0⟩
/-- Rotation entry 609 in the panel certificates modulo 53. -/
noncomputable def e53x609 : Entry := ⟨((-265,530,530),(106,583,-530),(-742,-106,-265)),1,1,0⟩
/-- Rotation entry 610 in the panel certificates modulo 53. -/
noncomputable def e53x610 : Entry := ⟨((-590,-55,530),(-505,310,-530),(170,730,265)),4,0,1⟩
/-- Rotation entry 611 in the panel certificates modulo 53. -/
noncomputable def e53x611 : Entry := ⟨((-730,265,-170),(310,530,-505),(55,530,590)),4,0,3⟩
/-- Rotation entry 612 in the panel certificates modulo 53. -/
noncomputable def e53x612 : Entry := ⟨((-50,455,650),(455,550,-350),(-650,350,-295)),4,0,13⟩
/-- Rotation entry 613 in the panel certificates modulo 53. -/
noncomputable def e53x613 : Entry := ⟨((-336,27,720),(648,-336,315),(-315,-720,-120)),0,1,20⟩
/-- Rotation entry 614 in the panel certificates modulo 53. -/
noncomputable def e53x614 : Entry := ⟨((180,-285,720),(-363,-684,-180),(-684,288,285)),0,1,27⟩
/-- Rotation entry 615 in the panel certificates modulo 53. -/
noncomputable def e53x615 : Entry := ⟨((0,675,420),(477,336,-540),(636,-252,405)),0,1,29⟩
/-- Rotation entry 616 in the panel certificates modulo 53. -/
noncomputable def e53x616 : Entry := ⟨((-189,648,420),(540,420,-405),(-552,189,-540)),0,1,43⟩
/-- Rotation entry 617 in the panel certificates modulo 53. -/
noncomputable def e53x617 : Entry := ⟨((-468,576,285),(-324,93,-720),(555,540,-180)),0,1,50⟩
/-- Rotation entry 618 in the panel certificates modulo 53. -/
noncomputable def e53x618 : Entry := ⟨((405,-252,636),(-420,-675,0),(-540,336,477)),0,6,4⟩
/-- Rotation entry 619 in the panel certificates modulo 53. -/
noncomputable def e53x619 : Entry := ⟨((-180,720,-285),(540,-93,-576),(555,324,468)),0,6,25⟩
/-- Rotation entry 620 in the panel certificates modulo 53. -/
noncomputable def e53x620 : Entry := ⟨((334,-313,650),(-713,-34,350),(110,730,295)),4,1,54⟩
/-- Rotation entry 621 in the panel certificates modulo 53. -/
noncomputable def e53x621 : Entry := ⟨((265,530,530),(730,-55,-310),(170,-590,505)),4,0,8⟩
/-- Rotation entry 622 in the panel certificates modulo 53. -/
noncomputable def e53x622 : Entry := ⟨((230,-215,730),(695,370,-110),(310,-670,-295)),4,0,10⟩
/-- Rotation entry 623 in the panel certificates modulo 53. -/
noncomputable def e53x623 : Entry := ⟨((295,650,350),(350,-455,550),(-650,50,455)),4,0,24⟩
/-- Rotation entry 624 in the panel certificates modulo 53. -/
noncomputable def e53x624 : Entry := ⟨((-648,336,315),(315,720,-120),(336,-27,720)),0,1,19⟩
/-- Rotation entry 625 in the panel certificates modulo 53. -/
noncomputable def e53x625 : Entry := ⟨((216,-387,660),(12,-684,-405),(765,120,-180)),0,1,25⟩
/-- Rotation entry 626 in the panel certificates modulo 53. -/
noncomputable def e53x626 : Entry := ⟨((-405,660,180),(-684,-387,-120),(-12,-216,765)),0,1,38⟩
/-- Rotation entry 627 in the panel certificates modulo 53. -/
noncomputable def e53x627 : Entry := ⟨((72,771,180),(-540,180,-555),(-579,-72,540)),0,1,42⟩
/-- Rotation entry 628 in the panel certificates modulo 53. -/
noncomputable def e53x628 : Entry := ⟨((-336,-540,477),(-675,420,0),(252,405,636)),0,2,4⟩
/-- Rotation entry 629 in the panel certificates modulo 53. -/
noncomputable def e53x629 : Entry := ⟨((-12,-405,684),(216,-660,-387),(765,180,120)),0,2,28⟩
/-- Rotation entry 630 in the panel certificates modulo 53. -/
noncomputable def e53x630 : Entry := ⟨((-540,180,555),(-576,-285,-468),(-93,720,-324)),0,2,31⟩
/-- Rotation entry 631 in the panel certificates modulo 53. -/
noncomputable def e53x631 : Entry := ⟨((-434,38,665),(-665,-70,-430),(-38,791,-70)),4,1,14⟩
/-- Rotation entry 632 in the panel certificates modulo 53. -/
noncomputable def e53x632 : Entry := ⟨((-2,-505,614),(-89,-610,-502),(790,-70,-55)),4,2,44⟩
/-- Rotation entry 633 in the panel certificates modulo 53. -/
noncomputable def e53x633 : Entry := ⟨((-216,-660,387),(-765,180,-120),(12,-405,-684)),0,2,22⟩
/-- Rotation entry 634 in the panel certificates modulo 53. -/
noncomputable def e53x634 : Entry := ⟨((-432,-660,99),(99,-180,-768),(660,-405,180)),0,2,32⟩
/-- Rotation entry 635 in the panel certificates modulo 53. -/
noncomputable def e53x635 : Entry := ⟨((189,-540,552),(648,420,189),(420,-405,-540)),0,2,42⟩
/-- Rotation entry 636 in the panel certificates modulo 53. -/
noncomputable def e53x636 : Entry := ⟨((252,-675,336),(636,0,-477),(405,420,540)),0,2,51⟩
/-- Rotation entry 637 in the panel certificates modulo 53. -/
noncomputable def e53x637 : Entry := ⟨((216,-765,12),(387,120,684),(-660,-180,405)),0,3,53⟩
/-- Rotation entry 638 in the panel certificates modulo 53. -/
noncomputable def e53x638 : Entry := ⟨((425,-670,50),(254,215,722),(-622,-370,329)),1,2,52⟩
/-- Rotation entry 639 in the panel certificates modulo 53. -/
noncomputable def e53x639 : Entry := ⟨((0,795,0),(0,0,795),(795,0,0)),0,0,0⟩
/-- Rotation entry 640 in the panel certificates modulo 53. -/
noncomputable def e53x640 : Entry := ⟨((0,0,795),(0,795,0),(795,0,0)),0,0,0⟩
/-- Rotation entry 641 in the panel certificates modulo 53. -/
noncomputable def e53x641 : Entry := ⟨((265,-530,-530),(-530,265,-530),(-530,-530,265)),1,0,0⟩
/-- Rotation entry 642 in the panel certificates modulo 53. -/
noncomputable def e53x642 : Entry := ⟨((530,530,265),(-530,265,530),(265,-530,530)),2,0,0⟩
/-- Rotation entry 643 in the panel certificates modulo 53. -/
noncomputable def e53x643 : Entry := ⟨((530,265,530),(-530,530,265),(265,530,-530)),3,0,0⟩
/-- Rotation entry 644 in the panel certificates modulo 53. -/
noncomputable def e53x644 : Entry := ⟨((530,265,-530),(-265,-530,-530),(-530,530,-265)),4,0,0⟩
/-- Rotation entry 645 in the panel certificates modulo 53. -/
noncomputable def e53x645 : Entry := ⟨((0,0,-795),(477,636,0),(636,-477,0)),0,1,0⟩
/-- Rotation entry 646 in the panel certificates modulo 53. -/
noncomputable def e53x646 : Entry := ⟨((0,-795,0),(477,0,636),(636,0,-477)),0,2,0⟩
/-- Rotation entry 647 in the panel certificates modulo 53. -/
noncomputable def e53x647 : Entry := ⟨((795,0,0),(0,-636,477),(0,-477,-636)),0,5,0⟩
/-- Rotation entry 648 in the panel certificates modulo 53. -/
noncomputable def e53x648 : Entry := ⟨((795,0,0),(0,477,-636),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 649 in the panel certificates modulo 53. -/
noncomputable def e53x649 : Entry := ⟨((265,-530,530),(-742,-265,106),(106,-530,-583)),2,3,0⟩
/-- Rotation entry 650 in the panel certificates modulo 53. -/
noncomputable def e53x650 : Entry := ⟨((265,530,-530),(-742,106,-265),(106,-583,-530)),3,4,0⟩
/-- Rotation entry 651 in the panel certificates modulo 53. -/
noncomputable def e53x651 : Entry := ⟨((106,530,-583),(265,530,530),(742,-265,-106)),4,3,0⟩
/-- Rotation entry 652 in the panel certificates modulo 53. -/
noncomputable def e53x652 : Entry := ⟨((106,-583,530),(265,530,530),(742,-106,-265)),4,4,0⟩
/-- Rotation entry 653 in the panel certificates modulo 53. -/
noncomputable def e53x653 : Entry := ⟨((675,420,0),(-420,675,0),(0,0,795)),0,0,1⟩
/-- Rotation entry 654 in the panel certificates modulo 53. -/
noncomputable def e53x654 : Entry := ⟨((675,0,420),(-420,0,675),(0,795,0)),0,0,2⟩
/-- Rotation entry 655 in the panel certificates modulo 53. -/
noncomputable def e53x655 : Entry := ⟨((720,-315,-120),(285,720,-180),(180,120,765)),0,0,6⟩
/-- Rotation entry 656 in the panel certificates modulo 53. -/
noncomputable def e53x656 : Entry := ⟨((720,-120,-315),(285,-180,720),(180,765,120)),0,0,9⟩
/-- Rotation entry 657 in the panel certificates modulo 53. -/
noncomputable def e53x657 : Entry := ⟨((720,-120,315),(-285,180,720),(180,765,-120)),0,0,10⟩
/-- Rotation entry 658 in the panel certificates modulo 53. -/
noncomputable def e53x658 : Entry := ⟨((720,315,-120),(-285,720,180),(180,-120,765)),0,0,12⟩
/-- Rotation entry 659 in the panel certificates modulo 53. -/
noncomputable def e53x659 : Entry := ⟨((315,120,720),(120,765,-180),(720,-180,-285)),0,0,18⟩
/-- Rotation entry 660 in the panel certificates modulo 53. -/
noncomputable def e53x660 : Entry := ⟨((315,720,120),(120,-180,765),(720,-285,-180)),0,0,20⟩
/-- Rotation entry 661 in the panel certificates modulo 53. -/
noncomputable def e53x661 : Entry := ⟨((765,-120,180),(-120,315,720),(-180,-720,285)),0,0,24⟩
/-- Rotation entry 662 in the panel certificates modulo 53. -/
noncomputable def e53x662 : Entry := ⟨((120,315,-720),(-180,720,285),(765,120,180)),0,0,26⟩
/-- Rotation entry 663 in the panel certificates modulo 53. -/
noncomputable def e53x663 : Entry := ⟨((765,180,-120),(-120,720,315),(-180,285,-720)),0,0,27⟩
/-- Rotation entry 664 in the panel certificates modulo 53. -/
noncomputable def e53x664 : Entry := ⟨((120,-720,315),(-180,285,720),(765,180,120)),0,0,28⟩
/-- Rotation entry 665 in the panel certificates modulo 53. -/
noncomputable def e53x665 : Entry := ⟨((795,0,0),(0,675,420),(0,420,-675)),0,0,29⟩
/-- Rotation entry 666 in the panel certificates modulo 53. -/
noncomputable def e53x666 : Entry := ⟨((795,0,0),(0,420,675),(0,-675,420)),0,0,30⟩
/-- Rotation entry 667 in the panel certificates modulo 53. -/
noncomputable def e53x667 : Entry := ⟨((405,420,-540),(-660,405,-180),(180,540,555)),0,0,32⟩
/-- Rotation entry 668 in the panel certificates modulo 53. -/
noncomputable def e53x668 : Entry := ⟨((660,-180,-405),(-405,-540,-420),(-180,555,-540)),0,0,33⟩
/-- Rotation entry 669 in the panel certificates modulo 53. -/
noncomputable def e53x669 : Entry := ⟨((540,-555,180),(-405,-180,660),(-420,-540,-405)),0,0,34⟩
/-- Rotation entry 670 in the panel certificates modulo 53. -/
noncomputable def e53x670 : Entry := ⟨((405,-540,-420),(-660,-180,-405),(-180,-555,540)),0,0,36⟩
/-- Rotation entry 671 in the panel certificates modulo 53. -/
noncomputable def e53x671 : Entry := ⟨((660,405,-180),(-405,420,-540),(180,-540,-555)),0,0,37⟩
/-- Rotation entry 672 in the panel certificates modulo 53. -/
noncomputable def e53x672 : Entry := ⟨((420,405,-540),(540,180,555),(405,-660,-180)),0,0,38⟩
/-- Rotation entry 673 in the panel certificates modulo 53. -/
noncomputable def e53x673 : Entry := ⟨((540,180,-555),(-405,660,-180),(-420,-405,-540)),0,0,39⟩
/-- Rotation entry 674 in the panel certificates modulo 53. -/
noncomputable def e53x674 : Entry := ⟨((420,-540,405),(540,555,180),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 675 in the panel certificates modulo 53. -/
noncomputable def e53x675 : Entry := ⟨((555,-180,540),(-180,660,405),(540,405,-420)),0,0,44⟩
/-- Rotation entry 676 in the panel certificates modulo 53. -/
noncomputable def e53x676 : Entry := ⟨((555,-540,-180),(-540,-420,-405),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 677 in the panel certificates modulo 53. -/
noncomputable def e53x677 : Entry := ⟨((540,-405,-420),(-555,-180,-540),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 678 in the panel certificates modulo 53. -/
noncomputable def e53x678 : Entry := ⟨((555,-180,-540),(-540,-405,-420),(-180,660,-405)),0,0,47⟩
/-- Rotation entry 679 in the panel certificates modulo 53. -/
noncomputable def e53x679 : Entry := ⟨((540,-420,-405),(-555,-540,-180),(-180,405,-660)),0,0,48⟩
/-- Rotation entry 680 in the panel certificates modulo 53. -/
noncomputable def e53x680 : Entry := ⟨((555,540,-180),(-180,405,660),(540,-420,405)),0,0,50⟩
/-- Rotation entry 681 in the panel certificates modulo 53. -/
noncomputable def e53x681 : Entry := ⟨((660,-405,-180),(-405,-420,-540),(-180,-540,555)),0,0,51⟩
/-- Rotation entry 682 in the panel certificates modulo 53. -/
noncomputable def e53x682 : Entry := ⟨((180,-555,-540),(-405,-540,420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 683 in the panel certificates modulo 53. -/
noncomputable def e53x683 : Entry := ⟨((405,-540,420),(-180,-555,-540),(660,180,-405)),0,0,53⟩
/-- Rotation entry 684 in the panel certificates modulo 53. -/
noncomputable def e53x684 : Entry := ⟨((405,-420,-540),(-660,-405,-180),(-180,540,-555)),0,0,54⟩
/-- Rotation entry 685 in the panel certificates modulo 53. -/
noncomputable def e53x685 : Entry := ⟨((350,-295,-650),(-455,-650,50),(550,-350,455)),2,0,7⟩
/-- Rotation entry 686 in the panel certificates modulo 53. -/
noncomputable def e53x686 : Entry := ⟨((530,-265,-530),(-505,170,-590),(-310,-730,55)),2,0,13⟩
/-- Rotation entry 687 in the panel certificates modulo 53. -/
noncomputable def e53x687 : Entry := ⟨((-110,-695,-370),(-730,230,-215),(295,310,-670)),2,0,14⟩
/-- Rotation entry 688 in the panel certificates modulo 53. -/
noncomputable def e53x688 : Entry := ⟨((-230,-455,-610),(-370,-490,505),(665,-430,70)),2,0,15⟩
/-- Rotation entry 689 in the panel certificates modulo 53. -/
noncomputable def e53x689 : Entry := ⟨((455,350,550),(50,650,-455),(650,-295,-350)),2,0,17⟩
/-- Rotation entry 690 in the panel certificates modulo 53. -/
noncomputable def e53x690 : Entry := ⟨((455,-550,-350),(-650,-350,-295),(50,455,-650)),2,0,19⟩
/-- Rotation entry 691 in the panel certificates modulo 53. -/
noncomputable def e53x691 : Entry := ⟨((370,-695,110),(-215,-230,-730),(670,310,-295)),2,0,22⟩
/-- Rotation entry 692 in the panel certificates modulo 53. -/
noncomputable def e53x692 : Entry := ⟨((430,-665,-70),(455,230,610),(-490,-370,505)),2,0,23⟩
/-- Rotation entry 693 in the panel certificates modulo 53. -/
noncomputable def e53x693 : Entry := ⟨((775,-170,50),(170,650,-425),(50,425,670)),2,0,31⟩
/-- Rotation entry 694 in the panel certificates modulo 53. -/
noncomputable def e53x694 : Entry := ⟨((370,-665,230),(-505,-70,610),(490,430,455)),2,0,35⟩
/-- Rotation entry 695 in the panel certificates modulo 53. -/
noncomputable def e53x695 : Entry := ⟨((215,-670,370),(730,295,110),(230,-310,-695)),2,0,40⟩
/-- Rotation entry 696 in the panel certificates modulo 53. -/
noncomputable def e53x696 : Entry := ⟨((55,70,-790),(-190,770,55),(770,185,70)),2,0,42⟩
/-- Rotation entry 697 in the panel certificates modulo 53. -/
noncomputable def e53x697 : Entry := ⟨((670,-215,-370),(-310,230,-695),(295,730,110)),2,0,43⟩
/-- Rotation entry 698 in the panel certificates modulo 53. -/
noncomputable def e53x698 : Entry := ⟨((430,-455,-490),(-665,-230,-370),(70,610,-505)),2,0,49⟩
/-- Rotation entry 699 in the panel certificates modulo 53. -/
noncomputable def e53x699 : Entry := ⟨((350,-650,-295),(-455,50,-650),(550,455,-350)),3,0,5⟩
/-- Rotation entry 700 in the panel certificates modulo 53. -/
noncomputable def e53x700 : Entry := ⟨((-230,-610,-455),(-370,505,-490),(665,70,-430)),3,0,13⟩
/-- Rotation entry 701 in the panel certificates modulo 53. -/
noncomputable def e53x701 : Entry := ⟨((455,550,350),(50,-455,650),(650,-350,-295)),3,0,14⟩
/-- Rotation entry 702 in the panel certificates modulo 53. -/
noncomputable def e53x702 : Entry := ⟨((530,-530,-265),(-505,-590,170),(-310,55,-730)),3,0,15⟩
/-- Rotation entry 703 in the panel certificates modulo 53. -/
noncomputable def e53x703 : Entry := ⟨((455,-350,-550),(-650,-295,-350),(50,-650,455)),3,0,16⟩
/-- Rotation entry 704 in the panel certificates modulo 53. -/
noncomputable def e53x704 : Entry := ⟨((-110,-370,-695),(-730,-215,230),(295,-670,310)),3,0,17⟩
/-- Rotation entry 705 in the panel certificates modulo 53. -/
noncomputable def e53x705 : Entry := ⟨((490,-505,370),(-430,70,665),(-455,-610,-230)),3,0,21⟩
/-- Rotation entry 706 in the panel certificates modulo 53. -/
noncomputable def e53x706 : Entry := ⟨((670,-295,310),(-370,-110,695),(-215,-730,-230)),3,0,25⟩
/-- Rotation entry 707 in the panel certificates modulo 53. -/
noncomputable def e53x707 : Entry := ⟨((215,370,-670),(730,110,295),(230,-695,-310)),3,0,31⟩
/-- Rotation entry 708 in the panel certificates modulo 53. -/
noncomputable def e53x708 : Entry := ⟨((55,-790,70),(190,-55,-770),(770,70,185)),3,0,35⟩
/-- Rotation entry 709 in the panel certificates modulo 53. -/
noncomputable def e53x709 : Entry := ⟨((775,50,-170),(170,-425,650),(50,670,425)),3,0,40⟩
/-- Rotation entry 710 in the panel certificates modulo 53. -/
noncomputable def e53x710 : Entry := ⟨((490,455,430),(-505,610,-70),(370,230,-665)),3,0,42⟩
/-- Rotation entry 711 in the panel certificates modulo 53. -/
noncomputable def e53x711 : Entry := ⟨((430,-490,-455),(-665,-370,-230),(70,-505,610)),3,0,43⟩
/-- Rotation entry 712 in the panel certificates modulo 53. -/
noncomputable def e53x712 : Entry := ⟨((670,-370,-215),(-310,-695,230),(295,110,730)),3,0,49⟩
/-- Rotation entry 713 in the panel certificates modulo 53. -/
noncomputable def e53x713 : Entry := ⟨((792,0,69),(0,795,0),(-69,0,792)),0,3,3⟩
/-- Rotation entry 714 in the panel certificates modulo 53. -/
noncomputable def e53x714 : Entry := ⟨((252,405,-636),(-336,-540,-477),(675,-420,0)),0,3,4⟩
/-- Rotation entry 715 in the panel certificates modulo 53. -/
noncomputable def e53x715 : Entry := ⟨((468,555,-324),(-576,540,93),(285,180,720)),0,3,7⟩
/-- Rotation entry 716 in the panel certificates modulo 53. -/
noncomputable def e53x716 : Entry := ⟨((336,-315,-648),(-27,-720,336),(-720,-120,-315)),0,3,8⟩
/-- Rotation entry 717 in the panel certificates modulo 53. -/
noncomputable def e53x717 : Entry := ⟨((180,-120,-765),(-204,-765,72),(747,-180,204)),0,3,11⟩
/-- Rotation entry 718 in the panel certificates modulo 53. -/
noncomputable def e53x718 : Entry := ⟨((-120,-720,-315),(-504,315,-528),(603,120,-504)),0,3,22⟩
/-- Rotation entry 719 in the panel certificates modulo 53. -/
noncomputable def e53x719 : Entry := ⟨((363,180,-684),(180,720,285),(684,-285,288)),0,3,23⟩
/-- Rotation entry 720 in the panel certificates modulo 53. -/
noncomputable def e53x720 : Entry := ⟨((252,-636,405),(-336,-477,-540),(675,0,-420)),0,4,3⟩
/-- Rotation entry 721 in the panel certificates modulo 53. -/
noncomputable def e53x721 : Entry := ⟨((792,69,0),(0,0,795),(-69,792,0)),0,4,4⟩
/-- Rotation entry 722 in the panel certificates modulo 53. -/
noncomputable def e53x722 : Entry := ⟨((468,-324,555),(-576,93,540),(285,720,180)),0,4,5⟩
/-- Rotation entry 723 in the panel certificates modulo 53. -/
noncomputable def e53x723 : Entry := ⟨((180,-765,-120),(-204,72,-765),(747,204,-180)),0,4,8⟩
/-- Rotation entry 724 in the panel certificates modulo 53. -/
noncomputable def e53x724 : Entry := ⟨((336,-648,-315),(-27,336,-720),(-720,-315,-120)),0,4,11⟩
/-- Rotation entry 725 in the panel certificates modulo 53. -/
noncomputable def e53x725 : Entry := ⟨((363,-684,180),(180,285,720),(684,288,-285)),0,4,21⟩
/-- Rotation entry 726 in the panel certificates modulo 53. -/
noncomputable def e53x726 : Entry := ⟨((-120,-315,-720),(-504,-528,315),(603,-504,120)),0,4,25⟩
/-- Rotation entry 727 in the panel certificates modulo 53. -/
noncomputable def e53x727 : Entry := ⟨((530,-530,265),(-265,-530,-530),(-530,-265,530)),4,0,0⟩
/-- Rotation entry 728 in the panel certificates modulo 53. -/
noncomputable def e53x728 : Entry := ⟨((0,-795,0),(-477,0,636),(-636,0,-477)),0,3,0⟩
/-- Rotation entry 729 in the panel certificates modulo 53. -/
noncomputable def e53x729 : Entry := ⟨((0,0,-795),(-477,636,0),(-636,-477,0)),0,4,0⟩
/-- Rotation entry 730 in the panel certificates modulo 53. -/
noncomputable def e53x730 : Entry := ⟨((530,-106,583),(-265,-742,106),(530,-265,-530)),2,6,0⟩
/-- Rotation entry 731 in the panel certificates modulo 53. -/
noncomputable def e53x731 : Entry := ⟨((420,675,0),(-675,420,0),(0,0,-795)),0,0,4⟩
/-- Rotation entry 732 in the panel certificates modulo 53. -/
noncomputable def e53x732 : Entry := ⟨((-285,-180,-720),(180,-765,120),(720,120,-315)),0,0,7⟩
/-- Rotation entry 733 in the panel certificates modulo 53. -/
noncomputable def e53x733 : Entry := ⟨((180,765,120),(285,-180,720),(720,-120,-315)),0,0,9⟩
/-- Rotation entry 734 in the panel certificates modulo 53. -/
noncomputable def e53x734 : Entry := ⟨((285,-180,-720),(-180,-765,120),(-720,120,-315)),0,0,10⟩
/-- Rotation entry 735 in the panel certificates modulo 53. -/
noncomputable def e53x735 : Entry := ⟨((120,180,-765),(-720,-285,-180),(-315,720,120)),0,0,13⟩
/-- Rotation entry 736 in the panel certificates modulo 53. -/
noncomputable def e53x736 : Entry := ⟨((-120,-180,-765),(315,-720,120),(720,285,-180)),0,0,14⟩
/-- Rotation entry 737 in the panel certificates modulo 53. -/
noncomputable def e53x737 : Entry := ⟨((-315,120,-720),(120,-765,-180),(720,180,-285)),0,0,16⟩
/-- Rotation entry 738 in the panel certificates modulo 53. -/
noncomputable def e53x738 : Entry := ⟨((315,120,-720),(-120,-765,-180),(-720,180,-285)),0,0,17⟩
/-- Rotation entry 739 in the panel certificates modulo 53. -/
noncomputable def e53x739 : Entry := ⟨((720,-180,-285),(-120,-765,180),(-315,-120,-720)),0,0,18⟩
/-- Rotation entry 740 in the panel certificates modulo 53. -/
noncomputable def e53x740 : Entry := ⟨((120,-180,-765),(-315,-720,120),(-720,285,-180)),0,0,19⟩
/-- Rotation entry 741 in the panel certificates modulo 53. -/
noncomputable def e53x741 : Entry := ⟨((765,-120,-180),(120,-315,720),(-180,-720,-285)),0,0,23⟩
/-- Rotation entry 742 in the panel certificates modulo 53. -/
noncomputable def e53x742 : Entry := ⟨((540,-555,-180),(405,180,660),(420,540,-405)),0,0,40⟩
/-- Rotation entry 743 in the panel certificates modulo 53. -/
noncomputable def e53x743 : Entry := ⟨((405,660,-180),(-420,405,540),(-540,180,-555)),0,0,42⟩
/-- Rotation entry 744 in the panel certificates modulo 53. -/
noncomputable def e53x744 : Entry := ⟨((540,420,-405),(-180,-405,-660),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 745 in the panel certificates modulo 53. -/
noncomputable def e53x745 : Entry := ⟨((-180,-660,-405),(540,-405,420),(555,180,-540)),0,0,49⟩
/-- Rotation entry 746 in the panel certificates modulo 53. -/
noncomputable def e53x746 : Entry := ⟨((695,110,370),(-230,730,215),(310,295,-670)),2,0,6⟩
/-- Rotation entry 747 in the panel certificates modulo 53. -/
noncomputable def e53x747 : Entry := ⟨((505,530,310),(-590,530,55),(170,265,-730)),3,0,3⟩
/-- Rotation entry 748 in the panel certificates modulo 53. -/
noncomputable def e53x748 : Entry := ⟨((610,455,-230),(505,-490,370),(70,-430,-665)),3,0,8⟩
/-- Rotation entry 749 in the panel certificates modulo 53. -/
noncomputable def e53x749 : Entry := ⟨((430,-70,-665),(455,610,230),(-490,505,-370)),3,0,21⟩
/-- Rotation entry 750 in the panel certificates modulo 53. -/
noncomputable def e53x750 : Entry := ⟨((295,350,-650),(-650,455,-50),(-350,-550,-455)),3,0,28⟩
/-- Rotation entry 751 in the panel certificates modulo 53. -/
noncomputable def e53x751 : Entry := ⟨((747,180,204),(-180,-120,765),(-204,765,72)),0,3,5⟩
/-- Rotation entry 752 in the panel certificates modulo 53. -/
noncomputable def e53x752 : Entry := ⟨((684,-180,363),(-285,-720,180),(288,-285,-684)),0,3,6⟩
/-- Rotation entry 753 in the panel certificates modulo 53. -/
noncomputable def e53x753 : Entry := ⟨((120,-720,315),(-504,-315,-528),(603,-120,-504)),0,3,28⟩
/-- Rotation entry 754 in the panel certificates modulo 53. -/
noncomputable def e53x754 : Entry := ⟨((420,-405,540),(-189,540,552),(648,420,-189)),0,3,31⟩
/-- Rotation entry 755 in the panel certificates modulo 53. -/
noncomputable def e53x755 : Entry := ⟨((-405,180,-660),(-12,765,216),(684,120,-387)),0,3,35⟩
/-- Rotation entry 756 in the panel certificates modulo 53. -/
noncomputable def e53x756 : Entry := ⟨((405,684,-12),(660,-387,216),(180,-120,-765)),0,6,11⟩
/-- Rotation entry 757 in the panel certificates modulo 53. -/
noncomputable def e53x757 : Entry := ⟨((-315,336,-648),(-120,-720,-315),(720,27,-336)),0,6,22⟩
/-- Rotation entry 758 in the panel certificates modulo 53. -/
noncomputable def e53x758 : Entry := ⟨((675,252,-336),(0,636,477),(-420,405,-540)),0,6,31⟩
/-- Rotation entry 759 in the panel certificates modulo 53. -/
noncomputable def e53x759 : Entry := ⟨((420,-540,-405),(0,-477,636),(-675,-336,-252)),0,6,35⟩
/-- Rotation entry 760 in the panel certificates modulo 53. -/
noncomputable def e53x760 : Entry := ⟨((103,-230,-754),(-446,610,-247),(-650,-455,50)),2,3,21⟩
/-- Rotation entry 761 in the panel certificates modulo 53. -/
noncomputable def e53x761 : Entry := ⟨((-265,-530,-530),(530,-530,265),(530,265,-530)),4,0,0⟩
/-- Rotation entry 762 in the panel certificates modulo 53. -/
noncomputable def e53x762 : Entry := ⟨((477,0,-636),(636,0,477),(0,795,0)),0,3,0⟩
/-- Rotation entry 763 in the panel certificates modulo 53. -/
noncomputable def e53x763 : Entry := ⟨((636,477,0),(477,-636,0),(0,0,-795)),0,4,0⟩
/-- Rotation entry 764 in the panel certificates modulo 53. -/
noncomputable def e53x764 : Entry := ⟨((0,477,-636),(-795,0,0),(0,636,477)),0,6,0⟩
/-- Rotation entry 765 in the panel certificates modulo 53. -/
noncomputable def e53x765 : Entry := ⟨((0,-795,0),(-675,0,-420),(420,0,-675)),0,0,2⟩
/-- Rotation entry 766 in the panel certificates modulo 53. -/
noncomputable def e53x766 : Entry := ⟨((675,0,-420),(0,-795,0),(420,0,675)),0,0,3⟩
/-- Rotation entry 767 in the panel certificates modulo 53. -/
noncomputable def e53x767 : Entry := ⟨((180,120,-765),(-285,-720,-180),(-720,315,-120)),0,0,5⟩
/-- Rotation entry 768 in the panel certificates modulo 53. -/
noncomputable def e53x768 : Entry := ⟨((180,285,-720),(120,720,315),(-765,180,-120)),0,0,22⟩
/-- Rotation entry 769 in the panel certificates modulo 53. -/
noncomputable def e53x769 : Entry := ⟨((505,370,-490),(610,-230,455),(-70,665,430)),2,0,11⟩
/-- Rotation entry 770 in the panel certificates modulo 53. -/
noncomputable def e53x770 : Entry := ⟨((-430,-70,-665),(-455,610,230),(490,505,-370)),2,0,28⟩
/-- Rotation entry 771 in the panel certificates modulo 53. -/
noncomputable def e53x771 : Entry := ⟨((190,-55,-770),(55,-790,70),(-770,-70,-185)),3,0,35⟩
/-- Rotation entry 772 in the panel certificates modulo 53. -/
noncomputable def e53x772 : Entry := ⟨((765,-180,-120),(-216,-660,-387),(-12,405,-684)),0,3,21⟩
/-- Rotation entry 773 in the panel certificates modulo 53. -/
noncomputable def e53x773 : Entry := ⟨((99,660,-432),(180,405,660),(768,-180,-99)),0,3,43⟩
/-- Rotation entry 774 in the panel certificates modulo 53. -/
noncomputable def e53x774 : Entry := ⟨((590,-505,-170),(274,70,743),(457,610,-226)),2,3,25⟩
/-- Rotation entry 775 in the panel certificates modulo 53. -/
noncomputable def e53x775 : Entry := ⟨((-180,-405,-660),(540,420,-405),(555,-540,180)),0,0,43⟩
/-- Rotation entry 776 in the panel certificates modulo 53. -/
noncomputable def e53x776 : Entry := ⟨((555,-180,-540),(540,405,420),(-180,660,-405)),0,0,47⟩
/-- Rotation entry 777 in the panel certificates modulo 53. -/
noncomputable def e53x777 : Entry := ⟨((610,-230,455),(505,370,-490),(70,-665,-430)),2,0,11⟩
/-- Rotation entry 778 in the panel certificates modulo 53. -/
noncomputable def e53x778 : Entry := ⟨((665,430,-70),(-230,455,610),(-370,490,-505)),3,0,18⟩
/-- Rotation entry 779 in the panel certificates modulo 53. -/
noncomputable def e53x779 : Entry := ⟨((55,-790,70),(-190,55,770),(770,70,185)),3,0,35⟩
/-- Rotation entry 780 in the panel certificates modulo 53. -/
noncomputable def e53x780 : Entry := ⟨((370,230,-665),(-505,610,-70),(490,455,430)),3,0,42⟩
/-- Rotation entry 781 in the panel certificates modulo 53. -/
noncomputable def e53x781 : Entry := ⟨((720,180,-285),(324,-555,468),(93,540,576)),0,3,16⟩
/-- Rotation entry 782 in the panel certificates modulo 53. -/
noncomputable def e53x782 : Entry := ⟨((180,-720,285),(684,285,288),(363,-180,-684)),0,3,25⟩
/-- Rotation entry 783 in the panel certificates modulo 53. -/
noncomputable def e53x783 : Entry := ⟨((310,55,-730),(-86,790,23),(727,70,314)),2,3,18⟩
/-- Rotation entry 784 in the panel certificates modulo 53. -/
noncomputable def e53x784 : Entry := ⟨((530,583,-106),(-265,106,-742),(530,-530,-265)),3,5,0⟩
/-- Rotation entry 785 in the panel certificates modulo 53. -/
noncomputable def e53x785 : Entry := ⟨((420,0,675),(-675,0,420),(0,-795,0)),0,0,3⟩
/-- Rotation entry 786 in the panel certificates modulo 53. -/
noncomputable def e53x786 : Entry := ⟨((-285,-720,-180),(180,120,-765),(720,-315,120)),0,0,5⟩
/-- Rotation entry 787 in the panel certificates modulo 53. -/
noncomputable def e53x787 : Entry := ⟨((-180,-765,120),(285,-180,-720),(720,-120,315)),0,0,10⟩
/-- Rotation entry 788 in the panel certificates modulo 53. -/
noncomputable def e53x788 : Entry := ⟨((285,-720,-180),(-180,120,-765),(-720,-315,120)),0,0,12⟩
/-- Rotation entry 789 in the panel certificates modulo 53. -/
noncomputable def e53x789 : Entry := ⟨((315,-720,120),(-120,-180,-765),(-720,-285,180)),0,0,14⟩
/-- Rotation entry 790 in the panel certificates modulo 53. -/
noncomputable def e53x790 : Entry := ⟨((120,-765,180),(-720,-180,-285),(-315,120,720)),0,0,15⟩
/-- Rotation entry 791 in the panel certificates modulo 53. -/
noncomputable def e53x791 : Entry := ⟨((120,-765,-180),(-315,120,-720),(-720,-180,285)),0,0,16⟩
/-- Rotation entry 792 in the panel certificates modulo 53. -/
noncomputable def e53x792 : Entry := ⟨((-120,-765,-180),(315,120,-720),(720,-180,285)),0,0,17⟩
/-- Rotation entry 793 in the panel certificates modulo 53. -/
noncomputable def e53x793 : Entry := ⟨((-315,-720,120),(120,-180,-765),(720,-285,180)),0,0,19⟩
/-- Rotation entry 794 in the panel certificates modulo 53. -/
noncomputable def e53x794 : Entry := ⟨((720,-285,-180),(-120,180,-765),(-315,-720,-120)),0,0,20⟩
/-- Rotation entry 795 in the panel certificates modulo 53. -/
noncomputable def e53x795 : Entry := ⟨((765,-180,-120),(120,720,-315),(-180,-285,-720)),0,0,21⟩
/-- Rotation entry 796 in the panel certificates modulo 53. -/
noncomputable def e53x796 : Entry := ⟨((540,-180,-555),(405,660,180),(420,-405,540)),0,0,31⟩
/-- Rotation entry 797 in the panel certificates modulo 53. -/
noncomputable def e53x797 : Entry := ⟨((405,420,-540),(-180,-540,-555),(660,-405,180)),0,0,32⟩
/-- Rotation entry 798 in the panel certificates modulo 53. -/
noncomputable def e53x798 : Entry := ⟨((405,-180,660),(-420,540,405),(-540,-555,180)),0,0,35⟩
/-- Rotation entry 799 in the panel certificates modulo 53. -/
noncomputable def e53x799 : Entry := ⟨((540,-405,420),(-180,-660,-405),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 800 in the panel certificates modulo 53. -/
noncomputable def e53x800 : Entry := ⟨((505,310,530),(-590,55,530),(170,-730,265)),2,0,4⟩
/-- Rotation entry 801 in the panel certificates modulo 53. -/
noncomputable def e53x801 : Entry := ⟨((70,-665,-430),(505,370,-490),(610,-230,455)),2,0,11⟩
/-- Rotation entry 802 in the panel certificates modulo 53. -/
noncomputable def e53x802 : Entry := ⟨((295,-650,350),(-650,-50,455),(-350,-455,-550)),2,0,26⟩
/-- Rotation entry 803 in the panel certificates modulo 53. -/
noncomputable def e53x803 : Entry := ⟨((695,370,110),(-230,215,730),(310,-670,295)),3,0,9⟩
/-- Rotation entry 804 in the panel certificates modulo 53. -/
noncomputable def e53x804 : Entry := ⟨((747,204,180),(-180,765,-120),(-204,72,765)),0,4,7⟩
/-- Rotation entry 805 in the panel certificates modulo 53. -/
noncomputable def e53x805 : Entry := ⟨((684,363,-180),(-285,180,-720),(288,-684,-285)),0,4,9⟩
/-- Rotation entry 806 in the panel certificates modulo 53. -/
noncomputable def e53x806 : Entry := ⟨((120,315,-720),(-504,-528,-315),(603,-504,-120)),0,4,26⟩
/-- Rotation entry 807 in the panel certificates modulo 53. -/
noncomputable def e53x807 : Entry := ⟨((420,540,-405),(-189,552,540),(648,-189,420)),0,4,40⟩
/-- Rotation entry 808 in the panel certificates modulo 53. -/
noncomputable def e53x808 : Entry := ⟨((-405,-660,180),(-12,216,765),(684,-387,120)),0,4,42⟩
/-- Rotation entry 809 in the panel certificates modulo 53. -/
noncomputable def e53x809 : Entry := ⟨((405,-12,684),(660,216,-387),(180,-765,-120)),0,5,8⟩
/-- Rotation entry 810 in the panel certificates modulo 53. -/
noncomputable def e53x810 : Entry := ⟨((-315,-648,336),(-120,-315,-720),(720,-336,27)),0,5,25⟩
/-- Rotation entry 811 in the panel certificates modulo 53. -/
noncomputable def e53x811 : Entry := ⟨((675,-336,252),(0,477,636),(-420,-540,405)),0,5,40⟩
/-- Rotation entry 812 in the panel certificates modulo 53. -/
noncomputable def e53x812 : Entry := ⟨((420,-405,-540),(0,636,-477),(-675,-252,-336)),0,5,42⟩
/-- Rotation entry 813 in the panel certificates modulo 53. -/
noncomputable def e53x813 : Entry := ⟨((590,-170,-505),(274,743,70),(457,-226,610)),3,4,22⟩
/-- Rotation entry 814 in the panel certificates modulo 53. -/
noncomputable def e53x814 : Entry := ⟨((-265,-530,-530),(530,265,-530),(530,-530,265)),4,0,0⟩
/-- Rotation entry 815 in the panel certificates modulo 53. -/
noncomputable def e53x815 : Entry := ⟨((477,-636,0),(636,477,0),(0,0,795)),0,4,0⟩
/-- Rotation entry 816 in the panel certificates modulo 53. -/
noncomputable def e53x816 : Entry := ⟨((665,-70,430),(-230,610,455),(-370,-505,490)),2,0,20⟩
/-- Rotation entry 817 in the panel certificates modulo 53. -/
noncomputable def e53x817 : Entry := ⟨((720,-285,180),(324,468,-555),(93,576,540)),0,4,19⟩
/-- Rotation entry 818 in the panel certificates modulo 53. -/
noncomputable def e53x818 : Entry := ⟨((180,285,-720),(684,288,285),(363,-684,-180)),0,4,22⟩
/-- Rotation entry 819 in the panel certificates modulo 53. -/
noncomputable def e53x819 : Entry := ⟨((310,-730,55),(-86,23,790),(727,314,70)),3,4,20⟩
/-- Rotation entry 820 in the panel certificates modulo 53. -/
noncomputable def e53x820 : Entry := ⟨((0,-636,477),(-795,0,0),(0,477,636)),0,5,0⟩
/-- Rotation entry 821 in the panel certificates modulo 53. -/
noncomputable def e53x821 : Entry := ⟨((0,0,-795),(-675,-420,0),(420,-675,0)),0,0,1⟩
/-- Rotation entry 822 in the panel certificates modulo 53. -/
noncomputable def e53x822 : Entry := ⟨((675,-420,0),(0,0,-795),(420,675,0)),0,0,4⟩
/-- Rotation entry 823 in the panel certificates modulo 53. -/
noncomputable def e53x823 : Entry := ⟨((180,-765,120),(-285,-180,-720),(-720,-120,315)),0,0,7⟩
/-- Rotation entry 824 in the panel certificates modulo 53. -/
noncomputable def e53x824 : Entry := ⟨((180,-720,285),(120,315,720),(-765,-120,180)),0,0,25⟩
/-- Rotation entry 825 in the panel certificates modulo 53. -/
noncomputable def e53x825 : Entry := ⟨((190,-770,-55),(55,70,-790),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 826 in the panel certificates modulo 53. -/
noncomputable def e53x826 : Entry := ⟨((505,-490,370),(610,455,-230),(-70,430,665)),3,0,8⟩
/-- Rotation entry 827 in the panel certificates modulo 53. -/
noncomputable def e53x827 : Entry := ⟨((-430,-665,-70),(-455,230,610),(490,-370,505)),3,0,26⟩
/-- Rotation entry 828 in the panel certificates modulo 53. -/
noncomputable def e53x828 : Entry := ⟨((765,-120,-180),(-216,-387,-660),(-12,-684,405)),0,4,23⟩
/-- Rotation entry 829 in the panel certificates modulo 53. -/
noncomputable def e53x829 : Entry := ⟨((99,-432,660),(180,660,405),(768,-99,-180)),0,4,49⟩
/-- Rotation entry 830 in the panel certificates modulo 53. -/
noncomputable def e53x830 : Entry := ⟨((0,795,0),(0,0,795),(-795,0,0)),0,0,0⟩
/-- Rotation entry 831 in the panel certificates modulo 53. -/
noncomputable def e53x831 : Entry := ⟨((0,0,795),(0,795,0),(-795,0,0)),0,0,0⟩
/-- Rotation entry 832 in the panel certificates modulo 53. -/
noncomputable def e53x832 : Entry := ⟨((-530,265,-530),(265,-530,-530),(530,530,-265)),1,0,0⟩
/-- Rotation entry 833 in the panel certificates modulo 53. -/
noncomputable def e53x833 : Entry := ⟨((-530,265,530),(530,530,265),(265,-530,530)),2,0,0⟩
/-- Rotation entry 834 in the panel certificates modulo 53. -/
noncomputable def e53x834 : Entry := ⟨((-530,530,265),(530,265,530),(265,530,-530)),3,0,0⟩
/-- Rotation entry 835 in the panel certificates modulo 53. -/
noncomputable def e53x835 : Entry := ⟨((-795,0,0),(0,-636,477),(0,-477,-636)),0,5,0⟩
/-- Rotation entry 836 in the panel certificates modulo 53. -/
noncomputable def e53x836 : Entry := ⟨((-795,0,0),(0,477,-636),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 837 in the panel certificates modulo 53. -/
noncomputable def e53x837 : Entry := ⟨((-106,-583,530),(-265,530,530),(-742,-106,-265)),1,1,0⟩
/-- Rotation entry 838 in the panel certificates modulo 53. -/
noncomputable def e53x838 : Entry := ⟨((-106,530,-583),(-265,530,530),(-742,-265,-106)),1,2,0⟩
/-- Rotation entry 839 in the panel certificates modulo 53. -/
noncomputable def e53x839 : Entry := ⟨((-265,530,-530),(742,106,-265),(-106,-583,-530)),2,1,0⟩
/-- Rotation entry 840 in the panel certificates modulo 53. -/
noncomputable def e53x840 : Entry := ⟨((-265,-530,530),(742,-265,106),(-106,-530,-583)),3,2,0⟩
/-- Rotation entry 841 in the panel certificates modulo 53. -/
noncomputable def e53x841 : Entry := ⟨((-675,0,420),(420,0,675),(0,795,0)),0,0,3⟩
/-- Rotation entry 842 in the panel certificates modulo 53. -/
noncomputable def e53x842 : Entry := ⟨((-675,420,0),(420,675,0),(0,0,795)),0,0,4⟩
/-- Rotation entry 843 in the panel certificates modulo 53. -/
noncomputable def e53x843 : Entry := ⟨((-720,315,-120),(285,720,180),(-180,-120,765)),0,0,5⟩
/-- Rotation entry 844 in the panel certificates modulo 53. -/
noncomputable def e53x844 : Entry := ⟨((-720,-120,315),(285,180,720),(-180,765,-120)),0,0,7⟩
/-- Rotation entry 845 in the panel certificates modulo 53. -/
noncomputable def e53x845 : Entry := ⟨((-720,-120,-315),(-285,-180,720),(-180,765,120)),0,0,8⟩
/-- Rotation entry 846 in the panel certificates modulo 53. -/
noncomputable def e53x846 : Entry := ⟨((-720,-315,-120),(-285,720,-180),(-180,120,765)),0,0,11⟩
/-- Rotation entry 847 in the panel certificates modulo 53. -/
noncomputable def e53x847 : Entry := ⟨((-315,720,120),(-120,-180,765),(-720,-285,-180)),0,0,13⟩
/-- Rotation entry 848 in the panel certificates modulo 53. -/
noncomputable def e53x848 : Entry := ⟨((-315,120,720),(-120,765,-180),(-720,-180,-285)),0,0,15⟩
/-- Rotation entry 849 in the panel certificates modulo 53. -/
noncomputable def e53x849 : Entry := ⟨((-120,-720,315),(180,285,720),(-765,180,120)),0,0,21⟩
/-- Rotation entry 850 in the panel certificates modulo 53. -/
noncomputable def e53x850 : Entry := ⟨((-765,180,-120),(120,720,315),(180,285,-720)),0,0,22⟩
/-- Rotation entry 851 in the panel certificates modulo 53. -/
noncomputable def e53x851 : Entry := ⟨((-120,315,-720),(180,720,285),(-765,120,180)),0,0,23⟩
/-- Rotation entry 852 in the panel certificates modulo 53. -/
noncomputable def e53x852 : Entry := ⟨((-765,-120,180),(120,315,720),(180,-720,285)),0,0,25⟩
/-- Rotation entry 853 in the panel certificates modulo 53. -/
noncomputable def e53x853 : Entry := ⟨((-795,0,0),(0,675,420),(0,420,-675)),0,0,29⟩
/-- Rotation entry 854 in the panel certificates modulo 53. -/
noncomputable def e53x854 : Entry := ⟨((-795,0,0),(0,420,675),(0,-675,420)),0,0,30⟩
/-- Rotation entry 855 in the panel certificates modulo 53. -/
noncomputable def e53x855 : Entry := ⟨((-420,405,-540),(-540,180,555),(-405,-660,-180)),0,0,31⟩
/-- Rotation entry 856 in the panel certificates modulo 53. -/
noncomputable def e53x856 : Entry := ⟨((-660,405,-180),(405,420,-540),(-180,-540,-555)),0,0,32⟩
/-- Rotation entry 857 in the panel certificates modulo 53. -/
noncomputable def e53x857 : Entry := ⟨((-405,-540,-420),(660,-180,-405),(180,-555,540)),0,0,33⟩
/-- Rotation entry 858 in the panel certificates modulo 53. -/
noncomputable def e53x858 : Entry := ⟨((-540,-555,180),(405,-180,660),(420,-540,-405)),0,0,35⟩
/-- Rotation entry 859 in the panel certificates modulo 53. -/
noncomputable def e53x859 : Entry := ⟨((-660,-180,-405),(405,-540,-420),(180,555,-540)),0,0,36⟩
/-- Rotation entry 860 in the panel certificates modulo 53. -/
noncomputable def e53x860 : Entry := ⟨((-405,420,-540),(660,405,-180),(-180,540,555)),0,0,37⟩
/-- Rotation entry 861 in the panel certificates modulo 53. -/
noncomputable def e53x861 : Entry := ⟨((-420,-540,405),(-540,555,180),(-405,-180,-660)),0,0,40⟩
/-- Rotation entry 862 in the panel certificates modulo 53. -/
noncomputable def e53x862 : Entry := ⟨((-540,180,-555),(405,660,-180),(420,-405,-540)),0,0,42⟩
/-- Rotation entry 863 in the panel certificates modulo 53. -/
noncomputable def e53x863 : Entry := ⟨((-555,540,-180),(180,405,660),(-540,-420,405)),0,0,43⟩
/-- Rotation entry 864 in the panel certificates modulo 53. -/
noncomputable def e53x864 : Entry := ⟨((-540,-420,-405),(555,-540,-180),(180,405,-660)),0,0,45⟩
/-- Rotation entry 865 in the panel certificates modulo 53. -/
noncomputable def e53x865 : Entry := ⟨((-555,-180,-540),(540,-405,-420),(180,660,-405)),0,0,46⟩
/-- Rotation entry 866 in the panel certificates modulo 53. -/
noncomputable def e53x866 : Entry := ⟨((-540,-405,-420),(555,-180,-540),(180,-660,405)),0,0,47⟩
/-- Rotation entry 867 in the panel certificates modulo 53. -/
noncomputable def e53x867 : Entry := ⟨((-555,-540,-180),(540,-420,-405),(180,-405,660)),0,0,48⟩
/-- Rotation entry 868 in the panel certificates modulo 53. -/
noncomputable def e53x868 : Entry := ⟨((-555,-180,540),(180,660,405),(-540,405,-420)),0,0,49⟩
/-- Rotation entry 869 in the panel certificates modulo 53. -/
noncomputable def e53x869 : Entry := ⟨((-405,-420,-540),(660,-405,-180),(180,540,-555)),0,0,51⟩
/-- Rotation entry 870 in the panel certificates modulo 53. -/
noncomputable def e53x870 : Entry := ⟨((-405,-540,420),(180,-555,-540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 871 in the panel certificates modulo 53. -/
noncomputable def e53x871 : Entry := ⟨((-180,-555,-540),(405,-540,420),(-660,-180,405)),0,0,53⟩
/-- Rotation entry 872 in the panel certificates modulo 53. -/
noncomputable def e53x872 : Entry := ⟨((-660,-405,-180),(405,-420,-540),(180,-540,555)),0,0,54⟩
/-- Rotation entry 873 in the panel certificates modulo 53. -/
noncomputable def e53x873 : Entry := ⟨((-350,-650,-295),(455,50,-650),(-550,455,-350)),2,0,12⟩
/-- Rotation entry 874 in the panel certificates modulo 53. -/
noncomputable def e53x874 : Entry := ⟨((110,-370,-695),(730,-215,230),(-295,-670,310)),2,0,16⟩
/-- Rotation entry 875 in the panel certificates modulo 53. -/
noncomputable def e53x875 : Entry := ⟨((-455,-350,-550),(650,-295,-350),(-50,-650,455)),2,0,17⟩
/-- Rotation entry 876 in the panel certificates modulo 53. -/
noncomputable def e53x876 : Entry := ⟨((-530,-530,-265),(505,-590,170),(310,55,-730)),2,0,18⟩
/-- Rotation entry 877 in the panel certificates modulo 53. -/
noncomputable def e53x877 : Entry := ⟨((-455,550,350),(-50,-455,650),(-650,-350,-295)),2,0,19⟩
/-- Rotation entry 878 in the panel certificates modulo 53. -/
noncomputable def e53x878 : Entry := ⟨((230,-610,-455),(370,505,-490),(-665,70,-430)),2,0,20⟩
/-- Rotation entry 879 in the panel certificates modulo 53. -/
noncomputable def e53x879 : Entry := ⟨((-670,-295,310),(370,-110,695),(215,-730,-230)),2,0,24⟩
/-- Rotation entry 880 in the panel certificates modulo 53. -/
noncomputable def e53x880 : Entry := ⟨((-490,-505,370),(430,70,665),(455,-610,-230)),2,0,28⟩
/-- Rotation entry 881 in the panel certificates modulo 53. -/
noncomputable def e53x881 : Entry := ⟨((-55,-790,70),(-190,-55,-770),(-770,70,185)),2,0,34⟩
/-- Rotation entry 882 in the panel certificates modulo 53. -/
noncomputable def e53x882 : Entry := ⟨((-215,370,-670),(-730,110,295),(-230,-695,-310)),2,0,38⟩
/-- Rotation entry 883 in the panel certificates modulo 53. -/
noncomputable def e53x883 : Entry := ⟨((-490,455,430),(505,610,-70),(-370,230,-665)),2,0,39⟩
/-- Rotation entry 884 in the panel certificates modulo 53. -/
noncomputable def e53x884 : Entry := ⟨((-775,50,-170),(-170,-425,650),(-50,670,425)),2,0,41⟩
/-- Rotation entry 885 in the panel certificates modulo 53. -/
noncomputable def e53x885 : Entry := ⟨((-670,-370,-215),(310,-695,230),(-295,110,730)),2,0,44⟩
/-- Rotation entry 886 in the panel certificates modulo 53. -/
noncomputable def e53x886 : Entry := ⟨((-430,-490,-455),(665,-370,-230),(-70,-505,610)),2,0,50⟩
/-- Rotation entry 887 in the panel certificates modulo 53. -/
noncomputable def e53x887 : Entry := ⟨((-350,-295,-650),(455,-650,50),(-550,-350,455)),3,0,10⟩
/-- Rotation entry 888 in the panel certificates modulo 53. -/
noncomputable def e53x888 : Entry := ⟨((-455,-550,-350),(650,-350,-295),(-50,455,-650)),3,0,14⟩
/-- Rotation entry 889 in the panel certificates modulo 53. -/
noncomputable def e53x889 : Entry := ⟨((-455,350,550),(-50,650,-455),(-650,-295,-350)),3,0,16⟩
/-- Rotation entry 890 in the panel certificates modulo 53. -/
noncomputable def e53x890 : Entry := ⟨((230,-455,-610),(370,-490,505),(-665,-430,70)),3,0,18⟩
/-- Rotation entry 891 in the panel certificates modulo 53. -/
noncomputable def e53x891 : Entry := ⟨((110,-695,-370),(730,230,-215),(-295,310,-670)),3,0,19⟩
/-- Rotation entry 892 in the panel certificates modulo 53. -/
noncomputable def e53x892 : Entry := ⟨((-530,-265,-530),(505,170,-590),(310,-730,55)),3,0,20⟩
/-- Rotation entry 893 in the panel certificates modulo 53. -/
noncomputable def e53x893 : Entry := ⟨((-370,-695,110),(215,-230,-730),(-670,310,-295)),3,0,27⟩
/-- Rotation entry 894 in the panel certificates modulo 53. -/
noncomputable def e53x894 : Entry := ⟨((-370,-665,230),(505,-70,610),(-490,430,455)),3,0,34⟩
/-- Rotation entry 895 in the panel certificates modulo 53. -/
noncomputable def e53x895 : Entry := ⟨((-775,-170,50),(-170,650,-425),(-50,425,670)),3,0,38⟩
/-- Rotation entry 896 in the panel certificates modulo 53. -/
noncomputable def e53x896 : Entry := ⟨((-55,70,-790),(190,770,55),(-770,185,70)),3,0,39⟩
/-- Rotation entry 897 in the panel certificates modulo 53. -/
noncomputable def e53x897 : Entry := ⟨((-215,-670,370),(-730,295,110),(-230,-310,-695)),3,0,41⟩
/-- Rotation entry 898 in the panel certificates modulo 53. -/
noncomputable def e53x898 : Entry := ⟨((-430,-455,-490),(665,-230,-370),(-70,610,-505)),3,0,44⟩
/-- Rotation entry 899 in the panel certificates modulo 53. -/
noncomputable def e53x899 : Entry := ⟨((-670,-215,-370),(310,230,-695),(-295,730,110)),3,0,50⟩
/-- Rotation entry 900 in the panel certificates modulo 53. -/
noncomputable def e53x900 : Entry := ⟨((-792,69,0),(0,0,795),(-69,-792,0)),0,1,1⟩
/-- Rotation entry 901 in the panel certificates modulo 53. -/
noncomputable def e53x901 : Entry := ⟨((-252,-636,405),(336,-477,-540),(-675,0,-420)),0,1,2⟩
/-- Rotation entry 902 in the panel certificates modulo 53. -/
noncomputable def e53x902 : Entry := ⟨((-336,-648,-315),(27,336,-720),(720,-315,-120)),0,1,6⟩
/-- Rotation entry 903 in the panel certificates modulo 53. -/
noncomputable def e53x903 : Entry := ⟨((-180,-765,-120),(204,72,-765),(-747,204,-180)),0,1,9⟩
/-- Rotation entry 904 in the panel certificates modulo 53. -/
noncomputable def e53x904 : Entry := ⟨((-468,-324,555),(576,93,540),(-285,720,180)),0,1,12⟩
/-- Rotation entry 905 in the panel certificates modulo 53. -/
noncomputable def e53x905 : Entry := ⟨((120,-315,-720),(504,-528,315),(-603,-504,120)),0,1,24⟩
/-- Rotation entry 906 in the panel certificates modulo 53. -/
noncomputable def e53x906 : Entry := ⟨((-363,-684,180),(-180,285,720),(-684,288,-285)),0,1,28⟩
/-- Rotation entry 907 in the panel certificates modulo 53. -/
noncomputable def e53x907 : Entry := ⟨((-252,405,-636),(336,-540,-477),(-675,-420,0)),0,2,1⟩
/-- Rotation entry 908 in the panel certificates modulo 53. -/
noncomputable def e53x908 : Entry := ⟨((-792,0,69),(0,795,0),(-69,0,-792)),0,2,2⟩
/-- Rotation entry 909 in the panel certificates modulo 53. -/
noncomputable def e53x909 : Entry := ⟨((-180,-120,-765),(204,-765,72),(-747,-180,204)),0,2,6⟩
/-- Rotation entry 910 in the panel certificates modulo 53. -/
noncomputable def e53x910 : Entry := ⟨((-336,-315,-648),(27,-720,336),(720,-120,-315)),0,2,9⟩
/-- Rotation entry 911 in the panel certificates modulo 53. -/
noncomputable def e53x911 : Entry := ⟨((-468,555,-324),(576,540,93),(-285,180,720)),0,2,10⟩
/-- Rotation entry 912 in the panel certificates modulo 53. -/
noncomputable def e53x912 : Entry := ⟨((-363,180,-684),(-180,720,285),(-684,-285,288)),0,2,26⟩
/-- Rotation entry 913 in the panel certificates modulo 53. -/
noncomputable def e53x913 : Entry := ⟨((120,-720,-315),(504,315,-528),(-603,120,-504)),0,2,27⟩
/-- Rotation entry 914 in the panel certificates modulo 53. -/
noncomputable def e53x914 : Entry := ⟨((-530,265,530),(530,530,265),(-265,530,-530)),2,0,0⟩
/-- Rotation entry 915 in the panel certificates modulo 53. -/
noncomputable def e53x915 : Entry := ⟨((-530,-530,265),(265,-530,-530),(530,-265,530)),1,0,0⟩
/-- Rotation entry 916 in the panel certificates modulo 53. -/
noncomputable def e53x916 : Entry := ⟨((-530,530,265),(530,265,530),(-265,-530,530)),3,0,0⟩
/-- Rotation entry 917 in the panel certificates modulo 53. -/
noncomputable def e53x917 : Entry := ⟨((-530,-106,583),(265,-742,106),(-530,-265,-530)),3,6,0⟩
/-- Rotation entry 918 in the panel certificates modulo 53. -/
noncomputable def e53x918 : Entry := ⟨((-420,675,0),(675,420,0),(0,0,-795)),0,0,1⟩
/-- Rotation entry 919 in the panel certificates modulo 53. -/
noncomputable def e53x919 : Entry := ⟨((-180,765,120),(-285,-180,720),(-720,-120,-315)),0,0,8⟩
/-- Rotation entry 920 in the panel certificates modulo 53. -/
noncomputable def e53x920 : Entry := ⟨((-720,-180,-285),(120,-765,180),(315,-120,-720)),0,0,15⟩
/-- Rotation entry 921 in the panel certificates modulo 53. -/
noncomputable def e53x921 : Entry := ⟨((-120,180,-765),(720,-285,-180),(315,720,120)),0,0,20⟩
/-- Rotation entry 922 in the panel certificates modulo 53. -/
noncomputable def e53x922 : Entry := ⟨((-765,-120,-180),(-120,-315,720),(180,-720,-285)),0,0,26⟩
/-- Rotation entry 923 in the panel certificates modulo 53. -/
noncomputable def e53x923 : Entry := ⟨((-405,660,-180),(420,405,540),(540,180,-555)),0,0,39⟩
/-- Rotation entry 924 in the panel certificates modulo 53. -/
noncomputable def e53x924 : Entry := ⟨((-540,-555,-180),(-405,180,660),(-420,540,-405)),0,0,41⟩
/-- Rotation entry 925 in the panel certificates modulo 53. -/
noncomputable def e53x925 : Entry := ⟨((180,-660,-405),(-540,-405,420),(-555,180,-540)),0,0,44⟩
/-- Rotation entry 926 in the panel certificates modulo 53. -/
noncomputable def e53x926 : Entry := ⟨((-540,420,-405),(180,-405,-660),(555,540,-180)),0,0,50⟩
/-- Rotation entry 927 in the panel certificates modulo 53. -/
noncomputable def e53x927 : Entry := ⟨((-505,530,310),(590,530,55),(-170,265,-730)),2,0,2⟩
/-- Rotation entry 928 in the panel certificates modulo 53. -/
noncomputable def e53x928 : Entry := ⟨((-610,455,-230),(-505,-490,370),(-70,-430,-665)),2,0,9⟩
/-- Rotation entry 929 in the panel certificates modulo 53. -/
noncomputable def e53x929 : Entry := ⟨((-295,350,-650),(650,455,-50),(350,-550,-455)),2,0,21⟩
/-- Rotation entry 930 in the panel certificates modulo 53. -/
noncomputable def e53x930 : Entry := ⟨((-695,110,370),(230,730,215),(-310,295,-670)),3,0,11⟩
/-- Rotation entry 931 in the panel certificates modulo 53. -/
noncomputable def e53x931 : Entry := ⟨((-684,-180,363),(285,-720,180),(-288,-285,-684)),0,2,11⟩
/-- Rotation entry 932 in the panel certificates modulo 53. -/
noncomputable def e53x932 : Entry := ⟨((-747,180,204),(180,-120,765),(204,765,72)),0,2,12⟩
/-- Rotation entry 933 in the panel certificates modulo 53. -/
noncomputable def e53x933 : Entry := ⟨((-120,-720,315),(504,-315,-528),(-603,-120,-504)),0,2,21⟩
/-- Rotation entry 934 in the panel certificates modulo 53. -/
noncomputable def e53x934 : Entry := ⟨((405,180,-660),(12,765,216),(-684,120,-387)),0,2,34⟩
/-- Rotation entry 935 in the panel certificates modulo 53. -/
noncomputable def e53x935 : Entry := ⟨((-420,-405,540),(189,540,552),(-648,420,-189)),0,2,38⟩
/-- Rotation entry 936 in the panel certificates modulo 53. -/
noncomputable def e53x936 : Entry := ⟨((-405,684,-12),(-660,-387,216),(-180,-120,-765)),0,6,6⟩
/-- Rotation entry 937 in the panel certificates modulo 53. -/
noncomputable def e53x937 : Entry := ⟨((315,336,-648),(120,-720,-315),(-720,27,-336)),0,6,27⟩
/-- Rotation entry 938 in the panel certificates modulo 53. -/
noncomputable def e53x938 : Entry := ⟨((-420,-540,-405),(0,-477,636),(675,-336,-252)),0,6,34⟩
/-- Rotation entry 939 in the panel certificates modulo 53. -/
noncomputable def e53x939 : Entry := ⟨((-675,252,-336),(0,636,477),(420,405,-540)),0,6,38⟩
/-- Rotation entry 940 in the panel certificates modulo 53. -/
noncomputable def e53x940 : Entry := ⟨((-590,-505,-170),(-274,70,743),(-457,610,-226)),3,2,24⟩
/-- Rotation entry 941 in the panel certificates modulo 53. -/
noncomputable def e53x941 : Entry := ⟨((265,-530,-530),(-530,-530,265),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 942 in the panel certificates modulo 53. -/
noncomputable def e53x942 : Entry := ⟨((-636,477,0),(-477,-636,0),(0,0,-795)),0,1,0⟩
/-- Rotation entry 943 in the panel certificates modulo 53. -/
noncomputable def e53x943 : Entry := ⟨((-477,0,-636),(-636,0,477),(0,795,0)),0,2,0⟩
/-- Rotation entry 944 in the panel certificates modulo 53. -/
noncomputable def e53x944 : Entry := ⟨((0,477,-636),(795,0,0),(0,636,477)),0,6,0⟩
/-- Rotation entry 945 in the panel certificates modulo 53. -/
noncomputable def e53x945 : Entry := ⟨((-675,0,-420),(0,-795,0),(-420,0,675)),0,0,2⟩
/-- Rotation entry 946 in the panel certificates modulo 53. -/
noncomputable def e53x946 : Entry := ⟨((0,-795,0),(675,0,-420),(-420,0,-675)),0,0,3⟩
/-- Rotation entry 947 in the panel certificates modulo 53. -/
noncomputable def e53x947 : Entry := ⟨((-180,120,-765),(285,-720,-180),(720,315,-120)),0,0,12⟩
/-- Rotation entry 948 in the panel certificates modulo 53. -/
noncomputable def e53x948 : Entry := ⟨((-180,285,-720),(-120,720,315),(765,180,-120)),0,0,27⟩
/-- Rotation entry 949 in the panel certificates modulo 53. -/
noncomputable def e53x949 : Entry := ⟨((-190,-55,-770),(-55,-790,70),(770,-70,-185)),2,0,34⟩
/-- Rotation entry 950 in the panel certificates modulo 53. -/
noncomputable def e53x950 : Entry := ⟨((-505,370,-490),(-610,-230,455),(70,665,430)),3,0,6⟩
/-- Rotation entry 951 in the panel certificates modulo 53. -/
noncomputable def e53x951 : Entry := ⟨((-765,-180,-120),(216,-660,-387),(12,405,-684)),0,2,28⟩
/-- Rotation entry 952 in the panel certificates modulo 53. -/
noncomputable def e53x952 : Entry := ⟨((-99,660,-432),(-180,405,660),(-768,-180,-99)),0,2,50⟩
/-- Rotation entry 953 in the panel certificates modulo 53. -/
noncomputable def e53x953 : Entry := ⟨((-555,-180,-540),(-540,405,420),(180,660,-405)),0,0,46⟩
/-- Rotation entry 954 in the panel certificates modulo 53. -/
noncomputable def e53x954 : Entry := ⟨((180,-405,-660),(-540,420,-405),(-555,-540,180)),0,0,50⟩
/-- Rotation entry 955 in the panel certificates modulo 53. -/
noncomputable def e53x955 : Entry := ⟨((-665,430,-70),(230,455,610),(370,490,-505)),2,0,15⟩
/-- Rotation entry 956 in the panel certificates modulo 53. -/
noncomputable def e53x956 : Entry := ⟨((-55,-790,70),(190,55,770),(-770,70,185)),2,0,34⟩
/-- Rotation entry 957 in the panel certificates modulo 53. -/
noncomputable def e53x957 : Entry := ⟨((-370,230,-665),(505,610,-70),(-490,455,430)),2,0,39⟩
/-- Rotation entry 958 in the panel certificates modulo 53. -/
noncomputable def e53x958 : Entry := ⟨((-610,-230,455),(-505,370,-490),(-70,-665,-430)),3,0,6⟩
/-- Rotation entry 959 in the panel certificates modulo 53. -/
noncomputable def e53x959 : Entry := ⟨((-720,180,-285),(-324,-555,468),(-93,540,576)),0,2,17⟩
/-- Rotation entry 960 in the panel certificates modulo 53. -/
noncomputable def e53x960 : Entry := ⟨((-180,-720,285),(-684,285,288),(-363,-180,-684)),0,2,24⟩
/-- Rotation entry 961 in the panel certificates modulo 53. -/
noncomputable def e53x961 : Entry := ⟨((-310,55,-730),(86,790,23),(-727,70,314)),3,2,15⟩
/-- Rotation entry 962 in the panel certificates modulo 53. -/
noncomputable def e53x962 : Entry := ⟨((-530,583,-106),(265,106,-742),(-530,-530,-265)),2,5,0⟩
/-- Rotation entry 963 in the panel certificates modulo 53. -/
noncomputable def e53x963 : Entry := ⟨((-420,0,675),(675,0,420),(0,-795,0)),0,0,2⟩
/-- Rotation entry 964 in the panel certificates modulo 53. -/
noncomputable def e53x964 : Entry := ⟨((-720,-285,-180),(120,180,-765),(315,-720,-120)),0,0,13⟩
/-- Rotation entry 965 in the panel certificates modulo 53. -/
noncomputable def e53x965 : Entry := ⟨((-120,-765,180),(720,-180,-285),(315,120,720)),0,0,18⟩
/-- Rotation entry 966 in the panel certificates modulo 53. -/
noncomputable def e53x966 : Entry := ⟨((-765,-180,-120),(-120,720,-315),(180,-285,-720)),0,0,28⟩
/-- Rotation entry 967 in the panel certificates modulo 53. -/
noncomputable def e53x967 : Entry := ⟨((-405,-180,660),(420,540,405),(540,-555,180)),0,0,34⟩
/-- Rotation entry 968 in the panel certificates modulo 53. -/
noncomputable def e53x968 : Entry := ⟨((-405,420,-540),(180,-540,-555),(-660,-405,180)),0,0,37⟩
/-- Rotation entry 969 in the panel certificates modulo 53. -/
noncomputable def e53x969 : Entry := ⟨((-540,-180,-555),(-405,660,180),(-420,-405,540)),0,0,38⟩
/-- Rotation entry 970 in the panel certificates modulo 53. -/
noncomputable def e53x970 : Entry := ⟨((-540,-405,420),(180,-660,-405),(555,-180,540)),0,0,44⟩
/-- Rotation entry 971 in the panel certificates modulo 53. -/
noncomputable def e53x971 : Entry := ⟨((-695,370,110),(230,215,730),(-310,-670,295)),2,0,8⟩
/-- Rotation entry 972 in the panel certificates modulo 53. -/
noncomputable def e53x972 : Entry := ⟨((-505,310,530),(590,55,530),(-170,-730,265)),3,0,1⟩
/-- Rotation entry 973 in the panel certificates modulo 53. -/
noncomputable def e53x973 : Entry := ⟨((-70,-665,-430),(-505,370,-490),(-610,-230,455)),3,0,6⟩
/-- Rotation entry 974 in the panel certificates modulo 53. -/
noncomputable def e53x974 : Entry := ⟨((-295,-650,350),(650,-50,455),(350,-455,-550)),3,0,23⟩
/-- Rotation entry 975 in the panel certificates modulo 53. -/
noncomputable def e53x975 : Entry := ⟨((-684,363,-180),(285,180,-720),(-288,-684,-285)),0,1,8⟩
/-- Rotation entry 976 in the panel certificates modulo 53. -/
noncomputable def e53x976 : Entry := ⟨((-747,204,180),(180,765,-120),(204,72,765)),0,1,10⟩
/-- Rotation entry 977 in the panel certificates modulo 53. -/
noncomputable def e53x977 : Entry := ⟨((-120,315,-720),(504,-528,-315),(-603,-504,-120)),0,1,23⟩
/-- Rotation entry 978 in the panel certificates modulo 53. -/
noncomputable def e53x978 : Entry := ⟨((405,-660,180),(12,216,765),(-684,-387,120)),0,1,39⟩
/-- Rotation entry 979 in the panel certificates modulo 53. -/
noncomputable def e53x979 : Entry := ⟨((-420,540,-405),(189,552,540),(-648,-189,420)),0,1,41⟩
/-- Rotation entry 980 in the panel certificates modulo 53. -/
noncomputable def e53x980 : Entry := ⟨((-405,-12,684),(-660,216,-387),(-180,-765,-120)),0,5,9⟩
/-- Rotation entry 981 in the panel certificates modulo 53. -/
noncomputable def e53x981 : Entry := ⟨((315,-648,336),(120,-315,-720),(-720,-336,27)),0,5,24⟩
/-- Rotation entry 982 in the panel certificates modulo 53. -/
noncomputable def e53x982 : Entry := ⟨((-420,-405,-540),(0,636,-477),(675,-252,-336)),0,5,39⟩
/-- Rotation entry 983 in the panel certificates modulo 53. -/
noncomputable def e53x983 : Entry := ⟨((-675,-336,252),(0,477,636),(420,-540,405)),0,5,41⟩
/-- Rotation entry 984 in the panel certificates modulo 53. -/
noncomputable def e53x984 : Entry := ⟨((-103,-754,-230),(446,-247,610),(650,50,-455)),2,1,26⟩
/-- Rotation entry 985 in the panel certificates modulo 53. -/
noncomputable def e53x985 : Entry := ⟨((-477,-636,0),(-636,477,0),(0,0,795)),0,1,0⟩
/-- Rotation entry 986 in the panel certificates modulo 53. -/
noncomputable def e53x986 : Entry := ⟨((-665,-70,430),(230,610,455),(370,-505,490)),3,0,13⟩
/-- Rotation entry 987 in the panel certificates modulo 53. -/
noncomputable def e53x987 : Entry := ⟨((-720,-285,180),(-324,468,-555),(-93,576,540)),0,1,14⟩
/-- Rotation entry 988 in the panel certificates modulo 53. -/
noncomputable def e53x988 : Entry := ⟨((-180,285,-720),(-684,288,285),(-363,-684,-180)),0,1,27⟩
/-- Rotation entry 989 in the panel certificates modulo 53. -/
noncomputable def e53x989 : Entry := ⟨((-310,-730,55),(86,23,790),(-727,314,70)),2,1,13⟩
/-- Rotation entry 990 in the panel certificates modulo 53. -/
noncomputable def e53x990 : Entry := ⟨((0,-636,477),(795,0,0),(0,477,636)),0,5,0⟩
/-- Rotation entry 991 in the panel certificates modulo 53. -/
noncomputable def e53x991 : Entry := ⟨((-675,-420,0),(0,0,-795),(-420,675,0)),0,0,1⟩
/-- Rotation entry 992 in the panel certificates modulo 53. -/
noncomputable def e53x992 : Entry := ⟨((0,0,-795),(675,-420,0),(-420,-675,0)),0,0,4⟩
/-- Rotation entry 993 in the panel certificates modulo 53. -/
noncomputable def e53x993 : Entry := ⟨((-180,-720,285),(-120,315,720),(765,-120,180)),0,0,24⟩
/-- Rotation entry 994 in the panel certificates modulo 53. -/
noncomputable def e53x994 : Entry := ⟨((-505,-490,370),(-610,455,-230),(70,430,665)),2,0,9⟩
/-- Rotation entry 995 in the panel certificates modulo 53. -/
noncomputable def e53x995 : Entry := ⟨((-190,-770,-55),(-55,70,-790),(770,-185,-70)),3,0,39⟩
/-- Rotation entry 996 in the panel certificates modulo 53. -/
noncomputable def e53x996 : Entry := ⟨((-765,-120,-180),(216,-387,-660),(12,-684,405)),0,1,26⟩
/-- Rotation entry 997 in the panel certificates modulo 53. -/
noncomputable def e53x997 : Entry := ⟨((-99,-432,660),(-180,660,405),(-768,-99,-180)),0,1,44⟩
/-- Rotation entry 998 in the panel certificates modulo 53. -/
noncomputable def e53x998 : Entry := ⟨((-590,-170,-505),(-274,743,70),(-457,-226,610)),2,1,27⟩
/-- Rotation entry 999 in the panel certificates modulo 53. -/
noncomputable def e53x999 : Entry := ⟨((477,636,0),(0,0,-795),(-636,477,0)),0,1,0⟩
/-- Rotation entry 1000 in the panel certificates modulo 53. -/
noncomputable def e53x1000 : Entry := ⟨((477,0,636),(0,-795,0),(-636,0,477)),0,2,0⟩
/-- Rotation entry 1001 in the panel certificates modulo 53. -/
noncomputable def e53x1001 : Entry := ⟨((-477,636,0),(0,0,-795),(636,477,0)),0,4,0⟩
/-- Rotation entry 1002 in the panel certificates modulo 53. -/
noncomputable def e53x1002 : Entry := ⟨((530,530,-265),(583,-530,106),(106,265,742)),1,3,0⟩
/-- Rotation entry 1003 in the panel certificates modulo 53. -/
noncomputable def e53x1003 : Entry := ⟨((583,530,106),(530,-530,-265),(106,-265,742)),3,3,0⟩
/-- Rotation entry 1004 in the panel certificates modulo 53. -/
noncomputable def e53x1004 : Entry := ⟨((265,-106,742),(530,-530,-265),(530,583,-106)),3,5,0⟩
/-- Rotation entry 1005 in the panel certificates modulo 53. -/
noncomputable def e53x1005 : Entry := ⟨((530,106,583),(265,-742,-106),(530,265,-530)),4,5,0⟩
/-- Rotation entry 1006 in the panel certificates modulo 53. -/
noncomputable def e53x1006 : Entry := ⟨((285,720,180),(-720,315,-120),(180,120,-765)),0,0,5⟩
/-- Rotation entry 1007 in the panel certificates modulo 53. -/
noncomputable def e53x1007 : Entry := ⟨((285,720,-180),(720,-315,-120),(-180,-120,-765)),0,0,6⟩
/-- Rotation entry 1008 in the panel certificates modulo 53. -/
noncomputable def e53x1008 : Entry := ⟨((285,180,720),(-720,-120,315),(180,-765,120)),0,0,7⟩
/-- Rotation entry 1009 in the panel certificates modulo 53. -/
noncomputable def e53x1009 : Entry := ⟨((-285,720,-180),(-180,120,765),(720,315,120)),0,0,11⟩
/-- Rotation entry 1010 in the panel certificates modulo 53. -/
noncomputable def e53x1010 : Entry := ⟨((-120,765,-180),(-315,120,720),(720,180,285)),0,0,15⟩
/-- Rotation entry 1011 in the panel certificates modulo 53. -/
noncomputable def e53x1011 : Entry := ⟨((180,285,720),(-120,-720,315),(765,-180,-120)),0,0,21⟩
/-- Rotation entry 1012 in the panel certificates modulo 53. -/
noncomputable def e53x1012 : Entry := ⟨((120,720,315),(-765,180,-120),(-180,-285,720)),0,0,22⟩
/-- Rotation entry 1013 in the panel certificates modulo 53. -/
noncomputable def e53x1013 : Entry := ⟨((120,-315,720),(765,-120,-180),(180,720,285)),0,0,23⟩
/-- Rotation entry 1014 in the panel certificates modulo 53. -/
noncomputable def e53x1014 : Entry := ⟨((-120,315,720),(765,-120,180),(180,720,-285)),0,0,24⟩
/-- Rotation entry 1015 in the panel certificates modulo 53. -/
noncomputable def e53x1015 : Entry := ⟨((120,315,720),(-765,-120,180),(-180,720,-285)),0,0,25⟩
/-- Rotation entry 1016 in the panel certificates modulo 53. -/
noncomputable def e53x1016 : Entry := ⟨((-180,720,285),(120,315,-720),(-765,-120,-180)),0,0,26⟩
/-- Rotation entry 1017 in the panel certificates modulo 53. -/
noncomputable def e53x1017 : Entry := ⟨((-120,720,315),(-180,285,-720),(-765,-180,120)),0,0,27⟩
/-- Rotation entry 1018 in the panel certificates modulo 53. -/
noncomputable def e53x1018 : Entry := ⟨((-180,285,720),(120,-720,315),(-765,-180,-120)),0,0,28⟩
/-- Rotation entry 1019 in the panel certificates modulo 53. -/
noncomputable def e53x1019 : Entry := ⟨((0,675,420),(-795,0,0),(0,-420,675)),0,0,29⟩
/-- Rotation entry 1020 in the panel certificates modulo 53. -/
noncomputable def e53x1020 : Entry := ⟨((0,420,675),(-795,0,0),(0,675,-420)),0,0,30⟩
/-- Rotation entry 1021 in the panel certificates modulo 53. -/
noncomputable def e53x1021 : Entry := ⟨((405,660,180),(540,-180,-555),(-420,405,-540)),0,0,31⟩
/-- Rotation entry 1022 in the panel certificates modulo 53. -/
noncomputable def e53x1022 : Entry := ⟨((-660,180,405),(-180,555,-540),(405,540,420)),0,0,33⟩
/-- Rotation entry 1023 in the panel certificates modulo 53. -/
noncomputable def e53x1023 : Entry := ⟨((-405,-180,660),(540,-555,180),(420,540,405)),0,0,34⟩
/-- Rotation entry 1024 in the panel certificates modulo 53. -/
noncomputable def e53x1024 : Entry := ⟨((405,-180,660),(-540,-555,180),(-420,540,405)),0,0,35⟩
/-- Rotation entry 1025 in the panel certificates modulo 53. -/
noncomputable def e53x1025 : Entry := ⟨((660,180,405),(180,555,-540),(-405,540,420)),0,0,36⟩
/-- Rotation entry 1026 in the panel certificates modulo 53. -/
noncomputable def e53x1026 : Entry := ⟨((-405,660,180),(-540,-180,-555),(420,405,-540)),0,0,38⟩
/-- Rotation entry 1027 in the panel certificates modulo 53. -/
noncomputable def e53x1027 : Entry := ⟨((-405,660,-180),(540,180,-555),(420,405,540)),0,0,39⟩
/-- Rotation entry 1028 in the panel certificates modulo 53. -/
noncomputable def e53x1028 : Entry := ⟨((405,180,660),(540,-555,-180),(-420,-540,405)),0,0,40⟩
/-- Rotation entry 1029 in the panel certificates modulo 53. -/
noncomputable def e53x1029 : Entry := ⟨((540,555,180),(420,-540,405),(-405,180,660)),0,0,41⟩
/-- Rotation entry 1030 in the panel certificates modulo 53. -/
noncomputable def e53x1030 : Entry := ⟨((405,660,-180),(-540,180,-555),(-420,405,540)),0,0,42⟩
/-- Rotation entry 1031 in the panel certificates modulo 53. -/
noncomputable def e53x1031 : Entry := ⟨((180,405,660),(-555,540,-180),(540,420,-405)),0,0,43⟩
/-- Rotation entry 1032 in the panel certificates modulo 53. -/
noncomputable def e53x1032 : Entry := ⟨((540,420,405),(555,-540,-180),(180,405,-660)),0,0,45⟩
/-- Rotation entry 1033 in the panel certificates modulo 53. -/
noncomputable def e53x1033 : Entry := ⟨((540,405,420),(555,-180,-540),(180,-660,405)),0,0,47⟩
/-- Rotation entry 1034 in the panel certificates modulo 53. -/
noncomputable def e53x1034 : Entry := ⟨((180,660,405),(-555,-180,540),(540,-405,420)),0,0,49⟩
/-- Rotation entry 1035 in the panel certificates modulo 53. -/
noncomputable def e53x1035 : Entry := ⟨((-660,405,180),(-180,-540,555),(405,420,540)),0,0,51⟩
/-- Rotation entry 1036 in the panel certificates modulo 53. -/
noncomputable def e53x1036 : Entry := ⟨((660,-180,405),(-405,-540,420),(180,-555,-540)),0,0,52⟩
/-- Rotation entry 1037 in the panel certificates modulo 53. -/
noncomputable def e53x1037 : Entry := ⟨((405,-540,420),(-660,-180,405),(180,555,540)),0,0,53⟩
/-- Rotation entry 1038 in the panel certificates modulo 53. -/
noncomputable def e53x1038 : Entry := ⟨((660,405,180),(180,-540,555),(-405,420,540)),0,0,54⟩
/-- Rotation entry 1039 in the panel certificates modulo 53. -/
noncomputable def e53x1039 : Entry := ⟨((295,310,670),(-110,-695,370),(730,-230,-215)),1,0,13⟩
/-- Rotation entry 1040 in the panel certificates modulo 53. -/
noncomputable def e53x1040 : Entry := ⟨((-665,430,70),(-230,-455,610),(370,490,505)),1,0,16⟩
/-- Rotation entry 1041 in the panel certificates modulo 53. -/
noncomputable def e53x1041 : Entry := ⟨((650,-295,350),(-50,-650,-455),(455,350,-550)),1,0,18⟩
/-- Rotation entry 1042 in the panel certificates modulo 53. -/
noncomputable def e53x1042 : Entry := ⟨((650,350,-295),(-50,-455,-650),(455,-550,350)),1,0,20⟩
/-- Rotation entry 1043 in the panel certificates modulo 53. -/
noncomputable def e53x1043 : Entry := ⟨((425,650,170),(50,170,-775),(-670,425,50)),1,0,44⟩
/-- Rotation entry 1044 in the panel certificates modulo 53. -/
noncomputable def e53x1044 : Entry := ⟨((70,610,505),(430,-455,490),(-665,-230,370)),1,0,46⟩
/-- Rotation entry 1045 in the panel certificates modulo 53. -/
noncomputable def e53x1045 : Entry := ⟨((425,170,650),(50,-775,170),(-670,50,425)),1,0,50⟩
/-- Rotation entry 1046 in the panel certificates modulo 53. -/
noncomputable def e53x1046 : Entry := ⟨((310,505,530),(730,-170,-265),(55,-590,530)),2,0,1⟩
/-- Rotation entry 1047 in the panel certificates modulo 53. -/
noncomputable def e53x1047 : Entry := ⟨((230,215,730),(-695,370,110),(310,670,-295)),2,0,8⟩
/-- Rotation entry 1048 in the panel certificates modulo 53. -/
noncomputable def e53x1048 : Entry := ⟨((110,695,370),(-295,-310,670),(-730,230,-215)),2,0,14⟩
/-- Rotation entry 1049 in the panel certificates modulo 53. -/
noncomputable def e53x1049 : Entry := ⟨((730,-215,230),(110,-370,-695),(295,670,-310)),2,0,16⟩
/-- Rotation entry 1050 in the panel certificates modulo 53. -/
noncomputable def e53x1050 : Entry := ⟨((-505,590,-170),(-310,-55,730),(530,530,265)),2,0,18⟩
/-- Rotation entry 1051 in the panel certificates modulo 53. -/
noncomputable def e53x1051 : Entry := ⟨((370,505,-490),(230,-610,-455),(665,-70,430)),2,0,20⟩
/-- Rotation entry 1052 in the panel certificates modulo 53. -/
noncomputable def e53x1052 : Entry := ⟨((70,-185,770),(790,70,-55),(-55,770,190)),2,0,46⟩
/-- Rotation entry 1053 in the panel certificates modulo 53. -/
noncomputable def e53x1053 : Entry := ⟨((-50,775,170),(-425,-170,650),(670,-50,425)),2,0,48⟩
/-- Rotation entry 1054 in the panel certificates modulo 53. -/
noncomputable def e53x1054 : Entry := ⟨((265,530,530),(-730,55,310),(-170,590,-505)),4,0,8⟩
/-- Rotation entry 1055 in the panel certificates modulo 53. -/
noncomputable def e53x1055 : Entry := ⟨((550,350,455),(455,-650,-50),(-350,-295,650)),4,0,9⟩
/-- Rotation entry 1056 in the panel certificates modulo 53. -/
noncomputable def e53x1056 : Entry := ⟨((-370,505,490),(230,610,-455),(665,70,430)),4,0,14⟩
/-- Rotation entry 1057 in the panel certificates modulo 53. -/
noncomputable def e53x1057 : Entry := ⟨((530,-530,265),(310,-55,-730),(505,590,170)),4,0,16⟩
/-- Rotation entry 1058 in the panel certificates modulo 53. -/
noncomputable def e53x1058 : Entry := ⟨((665,430,70),(230,-455,610),(-370,490,505)),4,0,17⟩
/-- Rotation entry 1059 in the panel certificates modulo 53. -/
noncomputable def e53x1059 : Entry := ⟨((530,265,-530),(310,-730,-55),(505,170,590)),4,0,19⟩
/-- Rotation entry 1060 in the panel certificates modulo 53. -/
noncomputable def e53x1060 : Entry := ⟨((670,-370,215),(295,110,-730),(310,695,230)),4,0,46⟩
/-- Rotation entry 1061 in the panel certificates modulo 53. -/
noncomputable def e53x1061 : Entry := ⟨((670,215,-370),(295,-730,110),(310,230,695)),4,0,48⟩
/-- Rotation entry 1062 in the panel certificates modulo 53. -/
noncomputable def e53x1062 : Entry := ⟨((675,420,0),(252,-405,-636),(336,-540,477)),0,3,1⟩
/-- Rotation entry 1063 in the panel certificates modulo 53. -/
noncomputable def e53x1063 : Entry := ⟨((576,540,-93),(-285,180,-720),(-468,555,324)),0,3,9⟩
/-- Rotation entry 1064 in the panel certificates modulo 53. -/
noncomputable def e53x1064 : Entry := ⟨((-285,720,180),(288,285,-684),(684,180,363)),0,3,12⟩
/-- Rotation entry 1065 in the panel certificates modulo 53. -/
noncomputable def e53x1065 : Entry := ⟨((-315,720,120),(-528,-315,504),(504,120,603)),0,3,13⟩
/-- Rotation entry 1066 in the panel certificates modulo 53. -/
noncomputable def e53x1066 : Entry := ⟨((-315,-120,720),(336,-720,27),(648,315,336)),0,3,17⟩
/-- Rotation entry 1067 in the panel certificates modulo 53. -/
noncomputable def e53x1067 : Entry := ⟨((93,-540,576),(-720,180,285),(324,555,468)),0,3,18⟩
/-- Rotation entry 1068 in the panel certificates modulo 53. -/
noncomputable def e53x1068 : Entry := ⟨((684,405,-12),(-120,180,-765),(-387,660,216)),0,3,20⟩
/-- Rotation entry 1069 in the panel certificates modulo 53. -/
noncomputable def e53x1069 : Entry := ⟨((540,405,-420),(-189,-420,-648),(-552,540,-189)),0,3,44⟩
/-- Rotation entry 1070 in the panel certificates modulo 53. -/
noncomputable def e53x1070 : Entry := ⟨((405,252,636),(-540,-336,477),(420,-675,0)),0,5,1⟩
/-- Rotation entry 1071 in the panel certificates modulo 53. -/
noncomputable def e53x1071 : Entry := ⟨((660,216,-387),(405,-12,684),(-180,765,120)),0,5,8⟩
/-- Rotation entry 1072 in the panel certificates modulo 53. -/
noncomputable def e53x1072 : Entry := ⟨((180,765,120),(-405,-12,684),(-660,216,-387)),0,5,9⟩
/-- Rotation entry 1073 in the panel certificates modulo 53. -/
noncomputable def e53x1073 : Entry := ⟨((-180,684,-363),(-285,288,684),(720,285,180)),0,5,13⟩
/-- Rotation entry 1074 in the panel certificates modulo 53. -/
noncomputable def e53x1074 : Entry := ⟨((120,180,765),(-180,-747,204),(-765,204,72)),0,5,14⟩
/-- Rotation entry 1075 in the panel certificates modulo 53. -/
noncomputable def e53x1075 : Entry := ⟨((720,-180,285),(285,684,-288),(-180,363,684)),0,5,17⟩
/-- Rotation entry 1076 in the panel certificates modulo 53. -/
noncomputable def e53x1076 : Entry := ⟨((-120,180,765),(180,-747,204),(765,204,72)),0,5,19⟩
/-- Rotation entry 1077 in the panel certificates modulo 53. -/
noncomputable def e53x1077 : Entry := ⟨((120,684,387),(180,-405,660),(-765,12,216)),0,5,48⟩
/-- Rotation entry 1078 in the panel certificates modulo 53. -/
noncomputable def e53x1078 : Entry := ⟨((555,540,-180),(540,-579,-72),(180,72,771)),0,5,50⟩
/-- Rotation entry 1079 in the panel certificates modulo 53. -/
noncomputable def e53x1079 : Entry := ⟨((743,170,226),(-70,-505,610),(274,-590,-457)),2,3,50⟩
/-- Rotation entry 1080 in the panel certificates modulo 53. -/
noncomputable def e53x1080 : Entry := ⟨((610,247,446),(-455,-50,650),(230,-754,103)),2,5,12⟩
/-- Rotation entry 1081 in the panel certificates modulo 53. -/
noncomputable def e53x1081 : Entry := ⟨((-477,0,636),(0,-795,0),(636,0,477)),0,3,0⟩
/-- Rotation entry 1082 in the panel certificates modulo 53. -/
noncomputable def e53x1082 : Entry := ⟨((265,742,-106),(530,-265,-530),(530,-106,583)),2,6,0⟩
/-- Rotation entry 1083 in the panel certificates modulo 53. -/
noncomputable def e53x1083 : Entry := ⟨((-265,742,-106),(-530,-265,-530),(-530,-106,583)),3,6,0⟩
/-- Rotation entry 1084 in the panel certificates modulo 53. -/
noncomputable def e53x1084 : Entry := ⟨((530,583,106),(265,-106,-742),(530,-530,265)),4,6,0⟩
/-- Rotation entry 1085 in the panel certificates modulo 53. -/
noncomputable def e53x1085 : Entry := ⟨((-120,-180,765),(-315,720,120),(720,285,180)),0,0,13⟩
/-- Rotation entry 1086 in the panel certificates modulo 53. -/
noncomputable def e53x1086 : Entry := ⟨((-120,-315,720),(-765,-120,-180),(-180,720,285)),0,0,26⟩
/-- Rotation entry 1087 in the panel certificates modulo 53. -/
noncomputable def e53x1087 : Entry := ⟨((-405,180,660),(-540,-555,-180),(420,-540,405)),0,0,41⟩
/-- Rotation entry 1088 in the panel certificates modulo 53. -/
noncomputable def e53x1088 : Entry := ⟨((-550,350,455),(-455,-650,-50),(350,-295,650)),1,0,8⟩
/-- Rotation entry 1089 in the panel certificates modulo 53. -/
noncomputable def e53x1089 : Entry := ⟨((-665,70,430),(-230,610,-455),(370,505,490)),1,0,19⟩
/-- Rotation entry 1090 in the panel certificates modulo 53. -/
noncomputable def e53x1090 : Entry := ⟨((-170,775,-50),(425,50,-670),(650,170,425)),1,0,37⟩
/-- Rotation entry 1091 in the panel certificates modulo 53. -/
noncomputable def e53x1091 : Entry := ⟨((-170,-50,775),(425,-670,50),(650,425,170)),1,0,52⟩
/-- Rotation entry 1092 in the panel certificates modulo 53. -/
noncomputable def e53x1092 : Entry := ⟨((695,110,370),(310,295,-670),(-230,730,215)),2,0,6⟩
/-- Rotation entry 1093 in the panel certificates modulo 53. -/
noncomputable def e53x1093 : Entry := ⟨((185,770,70),(70,55,-790),(770,-190,55)),2,0,37⟩
/-- Rotation entry 1094 in the panel certificates modulo 53. -/
noncomputable def e53x1094 : Entry := ⟨((-425,-170,650),(-670,50,-425),(-50,775,170)),2,0,48⟩
/-- Rotation entry 1095 in the panel certificates modulo 53. -/
noncomputable def e53x1095 : Entry := ⟨((370,670,215),(-695,310,230),(-110,295,-730)),2,0,52⟩
/-- Rotation entry 1096 in the panel certificates modulo 53. -/
noncomputable def e53x1096 : Entry := ⟨((120,504,-603),(-720,315,120),(315,528,504)),0,5,6⟩
/-- Rotation entry 1097 in the panel certificates modulo 53. -/
noncomputable def e53x1097 : Entry := ⟨((180,120,765),(-405,684,-12),(-660,-387,216)),0,6,6⟩
/-- Rotation entry 1098 in the panel certificates modulo 53. -/
noncomputable def e53x1098 : Entry := ⟨((-120,603,-504),(-720,120,315),(315,504,528)),0,6,9⟩
/-- Rotation entry 1099 in the panel certificates modulo 53. -/
noncomputable def e53x1099 : Entry := ⟨((720,285,-180),(285,-288,684),(-180,684,363)),0,6,14⟩
/-- Rotation entry 1100 in the panel certificates modulo 53. -/
noncomputable def e53x1100 : Entry := ⟨((120,765,180),(-180,204,-747),(-765,72,204)),0,6,17⟩
/-- Rotation entry 1101 in the panel certificates modulo 53. -/
noncomputable def e53x1101 : Entry := ⟨((-285,720,-180),(-720,-315,-120),(180,-120,-765)),0,0,11⟩
/-- Rotation entry 1102 in the panel certificates modulo 53. -/
noncomputable def e53x1102 : Entry := ⟨((720,180,-285),(120,-765,-180),(-315,120,-720)),0,0,16⟩
/-- Rotation entry 1103 in the panel certificates modulo 53. -/
noncomputable def e53x1103 : Entry := ⟨((0,420,675),(795,0,0),(0,675,-420)),0,0,30⟩
/-- Rotation entry 1104 in the panel certificates modulo 53. -/
noncomputable def e53x1104 : Entry := ⟨((-180,660,405),(555,-180,540),(-540,-405,420)),0,0,44⟩
/-- Rotation entry 1105 in the panel certificates modulo 53. -/
noncomputable def e53x1105 : Entry := ⟨((-540,420,405),(-555,-540,-180),(-180,405,-660)),0,0,48⟩
/-- Rotation entry 1106 in the panel certificates modulo 53. -/
noncomputable def e53x1106 : Entry := ⟨((-430,455,-490),(-665,-230,370),(70,610,505)),1,0,46⟩
/-- Rotation entry 1107 in the panel certificates modulo 53. -/
noncomputable def e53x1107 : Entry := ⟨((230,665,-370),(-610,-70,-505),(455,-430,-490)),1,0,53⟩
/-- Rotation entry 1108 in the panel certificates modulo 53. -/
noncomputable def e53x1108 : Entry := ⟨((-310,530,505),(55,-530,590),(730,265,170)),2,0,3⟩
/-- Rotation entry 1109 in the panel certificates modulo 53. -/
noncomputable def e53x1109 : Entry := ⟨((-110,295,-730),(-695,310,230),(370,670,215)),2,0,52⟩
/-- Rotation entry 1110 in the panel certificates modulo 53. -/
noncomputable def e53x1110 : Entry := ⟨((70,790,-55),(-770,55,-190),(-185,70,770)),2,0,53⟩
/-- Rotation entry 1111 in the panel certificates modulo 53. -/
noncomputable def e53x1111 : Entry := ⟨((477,0,-636),(-540,420,-405),(336,675,252)),0,3,50⟩
/-- Rotation entry 1112 in the panel certificates modulo 53. -/
noncomputable def e53x1112 : Entry := ⟨((405,636,-252),(-420,0,-675),(540,-477,-336)),0,5,3⟩
/-- Rotation entry 1113 in the panel certificates modulo 53. -/
noncomputable def e53x1113 : Entry := ⟨((285,684,-288),(720,-180,285),(180,-363,-684)),0,5,17⟩
/-- Rotation entry 1114 in the panel certificates modulo 53. -/
noncomputable def e53x1114 : Entry := ⟨((-185,406,658),(-770,-158,-119),(70,-665,430)),1,5,12⟩
/-- Rotation entry 1115 in the panel certificates modulo 53. -/
noncomputable def e53x1115 : Entry := ⟨((530,265,-530),(530,106,583),(-265,742,106)),4,5,0⟩
/-- Rotation entry 1116 in the panel certificates modulo 53. -/
noncomputable def e53x1116 : Entry := ⟨((-540,405,420),(-555,-180,-540),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 1117 in the panel certificates modulo 53. -/
noncomputable def e53x1117 : Entry := ⟨((-185,70,770),(-70,-790,55),(-770,55,-190)),2,0,53⟩
/-- Rotation entry 1118 in the panel certificates modulo 53. -/
noncomputable def e53x1118 : Entry := ⟨((55,530,590),(-310,-530,505),(730,-265,170)),4,0,3⟩
/-- Rotation entry 1119 in the panel certificates modulo 53. -/
noncomputable def e53x1119 : Entry := ⟨((665,70,430),(230,610,-455),(-370,505,490)),4,0,14⟩
/-- Rotation entry 1120 in the panel certificates modulo 53. -/
noncomputable def e53x1120 : Entry := ⟨((-295,670,310),(110,370,-695),(-730,-215,-230)),4,0,18⟩
/-- Rotation entry 1121 in the panel certificates modulo 53. -/
noncomputable def e53x1121 : Entry := ⟨((170,-50,775),(-425,-670,50),(-650,425,170)),4,0,53⟩
/-- Rotation entry 1122 in the panel certificates modulo 53. -/
noncomputable def e53x1122 : Entry := ⟨((93,540,576),(324,-555,468),(720,180,-285)),0,3,16⟩
/-- Rotation entry 1123 in the panel certificates modulo 53. -/
noncomputable def e53x1123 : Entry := ⟨((-432,660,-99),(-660,-405,180),(-99,-180,-768)),0,3,37⟩
/-- Rotation entry 1124 in the panel certificates modulo 53. -/
noncomputable def e53x1124 : Entry := ⟨((-583,530,106),(-530,-530,-265),(-106,-265,742)),2,2,0⟩
/-- Rotation entry 1125 in the panel certificates modulo 53. -/
noncomputable def e53x1125 : Entry := ⟨((-530,530,-265),(-583,-530,106),(-106,265,742)),4,2,0⟩
/-- Rotation entry 1126 in the panel certificates modulo 53. -/
noncomputable def e53x1126 : Entry := ⟨((0,675,420),(795,0,0),(0,-420,675)),0,0,29⟩
/-- Rotation entry 1127 in the panel certificates modulo 53. -/
noncomputable def e53x1127 : Entry := ⟨((420,540,405),(-405,-180,660),(-540,555,-180)),0,0,34⟩
/-- Rotation entry 1128 in the panel certificates modulo 53. -/
noncomputable def e53x1128 : Entry := ⟨((505,490,370),(-70,-430,665),(-610,455,230)),1,0,10⟩
/-- Rotation entry 1129 in the panel certificates modulo 53. -/
noncomputable def e53x1129 : Entry := ⟨((295,670,310),(-110,370,-695),(730,-215,-230)),1,0,15⟩
/-- Rotation entry 1130 in the panel certificates modulo 53. -/
noncomputable def e53x1130 : Entry := ⟨((-170,505,590),(265,-530,530),(730,310,-55)),2,0,5⟩
/-- Rotation entry 1131 in the panel certificates modulo 53. -/
noncomputable def e53x1131 : Entry := ⟨((170,590,505),(265,-530,530),(-730,-55,310)),2,0,10⟩
/-- Rotation entry 1132 in the panel certificates modulo 53. -/
noncomputable def e53x1132 : Entry := ⟨((590,55,530),(-505,310,530),(170,730,-265)),3,0,1⟩
/-- Rotation entry 1133 in the panel certificates modulo 53. -/
noncomputable def e53x1133 : Entry := ⟨((-310,505,530),(-730,-170,-265),(-55,-590,530)),3,0,4⟩
/-- Rotation entry 1134 in the panel certificates modulo 53. -/
noncomputable def e53x1134 : Entry := ⟨((-170,590,505),(-265,-530,530),(730,-55,310)),3,0,7⟩
/-- Rotation entry 1135 in the panel certificates modulo 53. -/
noncomputable def e53x1135 : Entry := ⟨((170,505,590),(-265,-530,530),(-730,310,-55)),3,0,12⟩
/-- Rotation entry 1136 in the panel certificates modulo 53. -/
noncomputable def e53x1136 : Entry := ⟨((505,590,-170),(310,-55,730),(-530,530,265)),3,0,15⟩
/-- Rotation entry 1137 in the panel certificates modulo 53. -/
noncomputable def e53x1137 : Entry := ⟨((-50,650,-455),(-455,350,550),(650,295,350)),3,0,16⟩
/-- Rotation entry 1138 in the panel certificates modulo 53. -/
noncomputable def e53x1138 : Entry := ⟨((185,70,770),(70,-790,55),(770,55,-190)),3,0,52⟩
/-- Rotation entry 1139 in the panel certificates modulo 53. -/
noncomputable def e53x1139 : Entry := ⟨((-505,490,370),(70,-430,665),(610,455,230)),4,0,7⟩
/-- Rotation entry 1140 in the panel certificates modulo 53. -/
noncomputable def e53x1140 : Entry := ⟨((-310,670,295),(230,-215,730),(695,370,-110)),4,0,10⟩
/-- Rotation entry 1141 in the panel certificates modulo 53. -/
noncomputable def e53x1141 : Entry := ⟨((336,540,-477),(675,-420,0),(252,405,636)),0,2,4⟩
/-- Rotation entry 1142 in the panel certificates modulo 53. -/
noncomputable def e53x1142 : Entry := ⟨((336,-315,648),(720,120,-315),(27,720,336)),0,2,7⟩
/-- Rotation entry 1143 in the panel certificates modulo 53. -/
noncomputable def e53x1143 : Entry := ⟨((576,540,93),(468,-555,324),(285,-180,-720)),0,2,10⟩
/-- Rotation entry 1144 in the panel certificates modulo 53. -/
noncomputable def e53x1144 : Entry := ⟨((-93,540,576),(-324,-555,468),(-720,180,-285)),0,2,17⟩
/-- Rotation entry 1145 in the panel certificates modulo 53. -/
noncomputable def e53x1145 : Entry := ⟨((-336,720,27),(-315,-120,-720),(648,315,-336)),0,2,18⟩
/-- Rotation entry 1146 in the panel certificates modulo 53. -/
noncomputable def e53x1146 : Entry := ⟨((684,405,12),(387,-660,216),(120,-180,-765)),0,2,19⟩
/-- Rotation entry 1147 in the panel certificates modulo 53. -/
noncomputable def e53x1147 : Entry := ⟨((-576,540,93),(-468,-555,324),(-285,-180,-720)),0,3,7⟩
/-- Rotation entry 1148 in the panel certificates modulo 53. -/
noncomputable def e53x1148 : Entry := ⟨((336,720,27),(315,-120,-720),(-648,315,-336)),0,3,15⟩
/-- Rotation entry 1149 in the panel certificates modulo 53. -/
noncomputable def e53x1149 : Entry := ⟨((-336,720,-27),(-315,-120,720),(-648,-315,-336)),0,3,17⟩
/-- Rotation entry 1150 in the panel certificates modulo 53. -/
noncomputable def e53x1150 : Entry := ⟨((-420,675,0),(540,336,-477),(405,252,636)),0,5,1⟩
/-- Rotation entry 1151 in the panel certificates modulo 53. -/
noncomputable def e53x1151 : Entry := ⟨((420,675,0),(-540,336,-477),(-405,252,636)),0,5,4⟩
/-- Rotation entry 1152 in the panel certificates modulo 53. -/
noncomputable def e53x1152 : Entry := ⟨((660,387,216),(405,-684,-12),(180,120,-765)),0,5,5⟩
/-- Rotation entry 1153 in the panel certificates modulo 53. -/
noncomputable def e53x1153 : Entry := ⟨((-660,387,216),(-405,-684,-12),(-180,120,-765)),0,5,12⟩
/-- Rotation entry 1154 in the panel certificates modulo 53. -/
noncomputable def e53x1154 : Entry := ⟨((-285,684,-288),(-720,-180,285),(-180,-363,-684)),0,5,16⟩
/-- Rotation entry 1155 in the panel certificates modulo 53. -/
noncomputable def e53x1155 : Entry := ⟨((-180,555,540),(-720,-324,93),(-285,468,-576)),0,5,52⟩
/-- Rotation entry 1156 in the panel certificates modulo 53. -/
noncomputable def e53x1156 : Entry := ⟨((-281,-50,742),(730,-170,265),(142,775,106)),1,2,1⟩
/-- Rotation entry 1157 in the panel certificates modulo 53. -/
noncomputable def e53x1157 : Entry := ⟨((-169,170,758),(230,-730,215),(742,265,106)),1,2,5⟩
/-- Rotation entry 1158 in the panel certificates modulo 53. -/
noncomputable def e53x1158 : Entry := ⟨((-370,698,89),(-665,-314,-302),(230,215,-730)),1,5,7⟩
/-- Rotation entry 1159 in the panel certificates modulo 53. -/
noncomputable def e53x1159 : Entry := ⟨((758,215,106),(-169,230,742),(-170,730,-265)),2,3,4⟩
/-- Rotation entry 1160 in the panel certificates modulo 53. -/
noncomputable def e53x1160 : Entry := ⟨((670,-71,422),(370,490,-505),(-215,622,446)),2,5,15⟩
/-- Rotation entry 1161 in the panel certificates modulo 53. -/
noncomputable def e53x1161 : Entry := ⟨((550,455,-350),(553,-550,154),(154,350,697)),3,2,5⟩
/-- Rotation entry 1162 in the panel certificates modulo 53. -/
noncomputable def e53x1162 : Entry := ⟨((281,-50,742),(-730,-170,265),(-142,775,106)),4,3,4⟩
/-- Rotation entry 1163 in the panel certificates modulo 53. -/
noncomputable def e53x1163 : Entry := ⟨((722,295,154),(-121,-110,778),(-310,730,55)),4,3,19⟩
/-- Rotation entry 1164 in the panel certificates modulo 53. -/
noncomputable def e53x1164 : Entry := ⟨((-265,-106,742),(-530,-530,-265),(-530,583,-106)),2,5,0⟩
/-- Rotation entry 1165 in the panel certificates modulo 53. -/
noncomputable def e53x1165 : Entry := ⟨((-285,-180,720),(-180,765,120),(720,120,315)),0,0,8⟩
/-- Rotation entry 1166 in the panel certificates modulo 53. -/
noncomputable def e53x1166 : Entry := ⟨((790,55,70),(70,-770,-185),(-55,-190,770)),1,0,43⟩
/-- Rotation entry 1167 in the panel certificates modulo 53. -/
noncomputable def e53x1167 : Entry := ⟨((765,-72,204),(180,-204,-747),(-120,-765,180)),0,5,18⟩
/-- Rotation entry 1168 in the panel certificates modulo 53. -/
noncomputable def e53x1168 : Entry := ⟨((-530,106,583),(-265,-742,-106),(-530,265,-530)),1,5,0⟩
/-- Rotation entry 1169 in the panel certificates modulo 53. -/
noncomputable def e53x1169 : Entry := ⟨((720,-180,285),(-285,-684,288),(-180,363,684)),0,5,17⟩
/-- Rotation entry 1170 in the panel certificates modulo 53. -/
noncomputable def e53x1170 : Entry := ⟨((455,350,-550),(490,-626,7),(430,343,574)),1,5,18⟩
/-- Rotation entry 1171 in the panel certificates modulo 53. -/
noncomputable def e53x1171 : Entry := ⟨((-455,-50,650),(-610,-247,-446),(-230,754,-103)),2,5,12⟩
/-- Rotation entry 1172 in the panel certificates modulo 53. -/
noncomputable def e53x1172 : Entry := ⟨((350,713,34),(295,-110,-730),(650,-334,313)),2,5,44⟩
/-- Rotation entry 1173 in the panel certificates modulo 53. -/
noncomputable def e53x1173 : Entry := ⟨((-285,180,720),(720,-120,315),(-180,-765,120)),0,0,10⟩
/-- Rotation entry 1174 in the panel certificates modulo 53. -/
noncomputable def e53x1174 : Entry := ⟨((-285,720,180),(720,315,-120),(-180,120,-765)),0,0,12⟩
/-- Rotation entry 1175 in the panel certificates modulo 53. -/
noncomputable def e53x1175 : Entry := ⟨((120,765,-180),(315,120,720),(-720,180,285)),0,0,18⟩
/-- Rotation entry 1176 in the panel certificates modulo 53. -/
noncomputable def e53x1176 : Entry := ⟨((120,720,315),(180,285,-720),(765,-180,120)),0,0,22⟩
/-- Rotation entry 1177 in the panel certificates modulo 53. -/
noncomputable def e53x1177 : Entry := ⟨((-120,720,315),(765,180,-120),(180,-285,720)),0,0,27⟩
/-- Rotation entry 1178 in the panel certificates modulo 53. -/
noncomputable def e53x1178 : Entry := ⟨((310,530,505),(-55,-530,590),(-730,265,170)),3,0,2⟩
/-- Rotation entry 1179 in the panel certificates modulo 53. -/
noncomputable def e53x1179 : Entry := ⟨((-370,505,-490),(-230,-610,-455),(-665,-70,430)),3,0,13⟩
/-- Rotation entry 1180 in the panel certificates modulo 53. -/
noncomputable def e53x1180 : Entry := ⟨((-730,-215,230),(-110,-370,-695),(-295,670,-310)),3,0,17⟩
/-- Rotation entry 1181 in the panel certificates modulo 53. -/
noncomputable def e53x1181 : Entry := ⟨((-110,695,370),(295,-310,670),(730,230,-215)),3,0,19⟩
/-- Rotation entry 1182 in the panel certificates modulo 53. -/
noncomputable def e53x1182 : Entry := ⟨((-185,770,70),(-70,55,-790),(-770,-190,55)),3,0,32⟩
/-- Rotation entry 1183 in the panel certificates modulo 53. -/
noncomputable def e53x1183 : Entry := ⟨((-370,670,215),(695,310,230),(110,295,-730)),3,0,53⟩
/-- Rotation entry 1184 in the panel certificates modulo 53. -/
noncomputable def e53x1184 : Entry := ⟨((-650,350,-295),(50,-455,-650),(-455,-550,350)),4,0,13⟩
/-- Rotation entry 1185 in the panel certificates modulo 53. -/
noncomputable def e53x1185 : Entry := ⟨((-295,310,670),(110,-695,370),(-730,-230,-215)),4,0,20⟩
/-- Rotation entry 1186 in the panel certificates modulo 53. -/
noncomputable def e53x1186 : Entry := ⟨((170,775,-50),(-425,50,-670),(-650,170,425)),4,0,32⟩
/-- Rotation entry 1187 in the panel certificates modulo 53. -/
noncomputable def e53x1187 : Entry := ⟨((-425,170,650),(-50,-775,170),(670,50,425)),4,0,43⟩
/-- Rotation entry 1188 in the panel certificates modulo 53. -/
noncomputable def e53x1188 : Entry := ⟨((-425,650,170),(-50,170,-775),(670,425,50)),4,0,49⟩
/-- Rotation entry 1189 in the panel certificates modulo 53. -/
noncomputable def e53x1189 : Entry := ⟨((-230,665,-370),(610,-70,-505),(-455,-430,-490)),4,0,52⟩
/-- Rotation entry 1190 in the panel certificates modulo 53. -/
noncomputable def e53x1190 : Entry := ⟨((-405,636,-252),(420,0,-675),(-540,-477,-336)),0,5,2⟩
/-- Rotation entry 1191 in the panel certificates modulo 53. -/
noncomputable def e53x1191 : Entry := ⟨((-405,252,636),(540,-336,477),(-420,-675,0)),0,5,4⟩
/-- Rotation entry 1192 in the panel certificates modulo 53. -/
noncomputable def e53x1192 : Entry := ⟨((-720,-180,285),(285,-684,288),(180,363,684)),0,5,16⟩
/-- Rotation entry 1193 in the panel certificates modulo 53. -/
noncomputable def e53x1193 : Entry := ⟨((180,684,-363),(285,288,684),(-720,285,180)),0,5,20⟩
/-- Rotation entry 1194 in the panel certificates modulo 53. -/
noncomputable def e53x1194 : Entry := ⟨((-555,540,-180),(-540,-579,-72),(-180,72,771)),0,5,43⟩
/-- Rotation entry 1195 in the panel certificates modulo 53. -/
noncomputable def e53x1195 : Entry := ⟨((455,-50,650),(610,-247,-446),(230,754,-103)),3,5,5⟩
/-- Rotation entry 1196 in the panel certificates modulo 53. -/
noncomputable def e53x1196 : Entry := ⟨((-350,713,34),(-295,-110,-730),(-650,-334,313)),3,5,49⟩
/-- Rotation entry 1197 in the panel certificates modulo 53. -/
noncomputable def e53x1197 : Entry := ⟨((185,406,658),(770,-158,-119),(-70,-665,430)),4,5,5⟩
/-- Rotation entry 1198 in the panel certificates modulo 53. -/
noncomputable def e53x1198 : Entry := ⟨((-455,350,-550),(-490,-626,7),(-430,343,574)),4,5,15⟩
/-- Rotation entry 1199 in the panel certificates modulo 53. -/
noncomputable def e53x1199 : Entry := ⟨((120,-180,765),(315,720,120),(-720,285,180)),0,0,20⟩
/-- Rotation entry 1200 in the panel certificates modulo 53. -/
noncomputable def e53x1200 : Entry := ⟨((-405,-540,420),(660,-180,405),(-180,555,540)),0,0,52⟩
/-- Rotation entry 1201 in the panel certificates modulo 53. -/
noncomputable def e53x1201 : Entry := ⟨((-765,-72,204),(-180,-204,-747),(120,-765,180)),0,5,15⟩
/-- Rotation entry 1202 in the panel certificates modulo 53. -/
noncomputable def e53x1202 : Entry := ⟨((285,-180,720),(180,765,120),(-720,120,315)),0,0,9⟩
/-- Rotation entry 1203 in the panel certificates modulo 53. -/
noncomputable def e53x1203 : Entry := ⟨((-790,55,70),(-70,-770,-185),(55,-190,770)),4,0,50⟩
/-- Rotation entry 1204 in the panel certificates modulo 53. -/
noncomputable def e53x1204 : Entry := ⟨((-120,504,-603),(720,315,120),(-315,528,504)),0,5,11⟩
/-- Rotation entry 1205 in the panel certificates modulo 53. -/
noncomputable def e53x1205 : Entry := ⟨((-530,265,-530),(-530,106,583),(265,742,106)),1,5,0⟩
/-- Rotation entry 1206 in the panel certificates modulo 53. -/
noncomputable def e53x1206 : Entry := ⟨((180,720,285),(-120,315,-720),(765,-120,-180)),0,0,23⟩
/-- Rotation entry 1207 in the panel certificates modulo 53. -/
noncomputable def e53x1207 : Entry := ⟨((-420,540,405),(405,-180,660),(540,555,-180)),0,0,35⟩
/-- Rotation entry 1208 in the panel certificates modulo 53. -/
noncomputable def e53x1208 : Entry := ⟨((-540,555,180),(-420,-540,405),(405,180,660)),0,0,40⟩
/-- Rotation entry 1209 in the panel certificates modulo 53. -/
noncomputable def e53x1209 : Entry := ⟨((310,670,295),(-230,-215,730),(-695,370,-110)),1,0,7⟩
/-- Rotation entry 1210 in the panel certificates modulo 53. -/
noncomputable def e53x1210 : Entry := ⟨((-590,55,530),(505,310,530),(-170,730,-265)),2,0,4⟩
/-- Rotation entry 1211 in the panel certificates modulo 53. -/
noncomputable def e53x1211 : Entry := ⟨((50,650,-455),(455,350,550),(-650,295,350)),2,0,17⟩
/-- Rotation entry 1212 in the panel certificates modulo 53. -/
noncomputable def e53x1212 : Entry := ⟨((-70,790,-55),(770,55,-190),(185,70,770)),3,0,52⟩
/-- Rotation entry 1213 in the panel certificates modulo 53. -/
noncomputable def e53x1213 : Entry := ⟨((-675,420,0),(-252,-405,-636),(-336,-540,477)),0,2,4⟩
/-- Rotation entry 1214 in the panel certificates modulo 53. -/
noncomputable def e53x1214 : Entry := ⟨((285,720,180),(-288,285,-684),(-684,180,363)),0,2,5⟩
/-- Rotation entry 1215 in the panel certificates modulo 53. -/
noncomputable def e53x1215 : Entry := ⟨((336,720,-27),(315,-120,720),(648,-315,-336)),0,2,16⟩
/-- Rotation entry 1216 in the panel certificates modulo 53. -/
noncomputable def e53x1216 : Entry := ⟨((-336,540,-477),(-675,-420,0),(-252,405,636)),0,3,1⟩
/-- Rotation entry 1217 in the panel certificates modulo 53. -/
noncomputable def e53x1217 : Entry := ⟨((-336,-315,648),(-720,120,-315),(-27,720,336)),0,3,10⟩
/-- Rotation entry 1218 in the panel certificates modulo 53. -/
noncomputable def e53x1218 : Entry := ⟨((-684,405,12),(-387,-660,216),(-120,-180,-765)),0,3,14⟩
/-- Rotation entry 1219 in the panel certificates modulo 53. -/
noncomputable def e53x1219 : Entry := ⟨((180,555,540),(720,-324,93),(285,468,-576)),0,5,53⟩
/-- Rotation entry 1220 in the panel certificates modulo 53. -/
noncomputable def e53x1220 : Entry := ⟨((-722,295,154),(121,-110,778),(310,730,55)),1,2,14⟩
/-- Rotation entry 1221 in the panel certificates modulo 53. -/
noncomputable def e53x1221 : Entry := ⟨((-550,455,-350),(553,550,-154),(-154,350,697)),2,3,12⟩
/-- Rotation entry 1222 in the panel certificates modulo 53. -/
noncomputable def e53x1222 : Entry := ⟨((-758,215,106),(169,230,742),(170,730,-265)),3,2,1⟩
/-- Rotation entry 1223 in the panel certificates modulo 53. -/
noncomputable def e53x1223 : Entry := ⟨((-670,-71,422),(-370,490,-505),(215,622,446)),3,5,18⟩
/-- Rotation entry 1224 in the panel certificates modulo 53. -/
noncomputable def e53x1224 : Entry := ⟨((169,170,758),(-230,-730,215),(-742,265,106)),4,3,12⟩
/-- Rotation entry 1225 in the panel certificates modulo 53. -/
noncomputable def e53x1225 : Entry := ⟨((370,698,89),(665,-314,-302),(-230,215,-730)),4,5,10⟩
/-- Rotation entry 1226 in the panel certificates modulo 53. -/
noncomputable def e53x1226 : Entry := ⟨((-180,405,660),(555,540,-180),(-540,420,-405)),0,0,50⟩
/-- Rotation entry 1227 in the panel certificates modulo 53. -/
noncomputable def e53x1227 : Entry := ⟨((-55,530,590),(310,-530,505),(-730,-265,170)),1,0,2⟩
/-- Rotation entry 1228 in the panel certificates modulo 53. -/
noncomputable def e53x1228 : Entry := ⟨((-530,265,-530),(-310,-730,-55),(-505,170,590)),1,0,14⟩
/-- Rotation entry 1229 in the panel certificates modulo 53. -/
noncomputable def e53x1229 : Entry := ⟨((110,295,-730),(695,310,230),(-370,670,215)),3,0,53⟩
/-- Rotation entry 1230 in the panel certificates modulo 53. -/
noncomputable def e53x1230 : Entry := ⟨((432,660,-99),(660,-405,180),(99,-180,-768)),0,2,32⟩
/-- Rotation entry 1231 in the panel certificates modulo 53. -/
noncomputable def e53x1231 : Entry := ⟨((-720,180,-285),(-120,-765,-180),(315,120,-720)),0,0,17⟩
/-- Rotation entry 1232 in the panel certificates modulo 53. -/
noncomputable def e53x1232 : Entry := ⟨((-70,-185,770),(-790,70,-55),(55,770,190)),3,0,47⟩
/-- Rotation entry 1233 in the panel certificates modulo 53. -/
noncomputable def e53x1233 : Entry := ⟨((430,455,-490),(665,-230,370),(-70,610,505)),4,0,47⟩
/-- Rotation entry 1234 in the panel certificates modulo 53. -/
noncomputable def e53x1234 : Entry := ⟨((315,-120,720),(-336,-720,27),(-648,315,336)),0,2,16⟩
/-- Rotation entry 1235 in the panel certificates modulo 53. -/
noncomputable def e53x1235 : Entry := ⟨((315,720,120),(528,-315,504),(-504,120,603)),0,2,20⟩
/-- Rotation entry 1236 in the panel certificates modulo 53. -/
noncomputable def e53x1236 : Entry := ⟨((-477,0,-636),(540,420,-405),(-336,675,252)),0,2,43⟩
/-- Rotation entry 1237 in the panel certificates modulo 53. -/
noncomputable def e53x1237 : Entry := ⟨((-530,583,106),(-265,-106,-742),(-530,-530,265)),1,6,0⟩
/-- Rotation entry 1238 in the panel certificates modulo 53. -/
noncomputable def e53x1238 : Entry := ⟨((285,720,-180),(180,120,765),(-720,315,120)),0,0,6⟩
/-- Rotation entry 1239 in the panel certificates modulo 53. -/
noncomputable def e53x1239 : Entry := ⟨((-230,215,730),(695,370,110),(-310,670,-295)),3,0,9⟩
/-- Rotation entry 1240 in the panel certificates modulo 53. -/
noncomputable def e53x1240 : Entry := ⟨((-695,110,370),(-310,295,-670),(230,730,215)),3,0,11⟩
/-- Rotation entry 1241 in the panel certificates modulo 53. -/
noncomputable def e53x1241 : Entry := ⟨((425,-170,650),(670,50,-425),(50,775,170)),3,0,45⟩
/-- Rotation entry 1242 in the panel certificates modulo 53. -/
noncomputable def e53x1242 : Entry := ⟨((-650,-295,350),(50,-650,-455),(-455,350,-550)),4,0,15⟩
/-- Rotation entry 1243 in the panel certificates modulo 53. -/
noncomputable def e53x1243 : Entry := ⟨((-70,610,505),(-430,-455,490),(665,-230,370)),4,0,47⟩
/-- Rotation entry 1244 in the panel certificates modulo 53. -/
noncomputable def e53x1244 : Entry := ⟨((-180,765,120),(405,-12,684),(660,216,-387)),0,5,8⟩
/-- Rotation entry 1245 in the panel certificates modulo 53. -/
noncomputable def e53x1245 : Entry := ⟨((120,603,-504),(720,120,315),(-315,504,528)),0,6,8⟩
/-- Rotation entry 1246 in the panel certificates modulo 53. -/
noncomputable def e53x1246 : Entry := ⟨((-180,120,765),(405,684,-12),(660,-387,216)),0,6,11⟩
/-- Rotation entry 1247 in the panel certificates modulo 53. -/
noncomputable def e53x1247 : Entry := ⟨((-120,765,180),(180,204,-747),(765,72,204)),0,6,16⟩
/-- Rotation entry 1248 in the panel certificates modulo 53. -/
noncomputable def e53x1248 : Entry := ⟨((-720,285,-180),(285,288,-684),(180,684,363)),0,6,19⟩
/-- Rotation entry 1249 in the panel certificates modulo 53. -/
noncomputable def e53x1249 : Entry := ⟨((-660,-180,405),(405,-540,420),(-180,-555,-540)),0,0,53⟩
/-- Rotation entry 1250 in the panel certificates modulo 53. -/
noncomputable def e53x1250 : Entry := ⟨((-265,530,530),(730,55,310),(170,590,-505)),1,0,9⟩
/-- Rotation entry 1251 in the panel certificates modulo 53. -/
noncomputable def e53x1251 : Entry := ⟨((-530,-530,265),(-310,-55,-730),(-505,590,170)),1,0,17⟩
/-- Rotation entry 1252 in the panel certificates modulo 53. -/
noncomputable def e53x1252 : Entry := ⟨((370,505,490),(-230,610,-455),(-665,70,430)),1,0,19⟩
/-- Rotation entry 1253 in the panel certificates modulo 53. -/
noncomputable def e53x1253 : Entry := ⟨((-670,215,-370),(-295,-730,110),(-310,230,695)),1,0,45⟩
/-- Rotation entry 1254 in the panel certificates modulo 53. -/
noncomputable def e53x1254 : Entry := ⟨((-670,-370,215),(-295,110,-730),(-310,695,230)),1,0,47⟩
/-- Rotation entry 1255 in the panel certificates modulo 53. -/
noncomputable def e53x1255 : Entry := ⟨((50,775,170),(425,-170,650),(-670,-50,425)),3,0,45⟩
/-- Rotation entry 1256 in the panel certificates modulo 53. -/
noncomputable def e53x1256 : Entry := ⟨((-576,540,-93),(285,180,-720),(468,555,324)),0,2,8⟩
/-- Rotation entry 1257 in the panel certificates modulo 53. -/
noncomputable def e53x1257 : Entry := ⟨((-684,405,-12),(120,180,-765),(387,660,216)),0,2,13⟩
/-- Rotation entry 1258 in the panel certificates modulo 53. -/
noncomputable def e53x1258 : Entry := ⟨((-93,-540,576),(720,180,285),(-324,555,468)),0,2,15⟩
/-- Rotation entry 1259 in the panel certificates modulo 53. -/
noncomputable def e53x1259 : Entry := ⟨((-540,405,-420),(189,-420,-648),(552,540,-189)),0,2,49⟩
/-- Rotation entry 1260 in the panel certificates modulo 53. -/
noncomputable def e53x1260 : Entry := ⟨((-660,216,-387),(-405,-12,684),(180,765,120)),0,5,9⟩
/-- Rotation entry 1261 in the panel certificates modulo 53. -/
noncomputable def e53x1261 : Entry := ⟨((-120,684,387),(-180,-405,660),(765,12,216)),0,5,45⟩
/-- Rotation entry 1262 in the panel certificates modulo 53. -/
noncomputable def e53x1262 : Entry := ⟨((-743,170,226),(70,-505,610),(-274,-590,-457)),3,2,43⟩
/-- Rotation entry 1263 in the panel certificates modulo 53. -/
noncomputable def e53x1263 : Entry := ⟨((-610,247,446),(455,-50,650),(-230,-754,103)),3,5,5⟩
/-- Rotation entry 1264 in the panel certificates modulo 53. -/
noncomputable def e53x1264 : Entry := ⟨((742,106,-265),(-265,530,-530),(106,583,530)),2,1,0⟩
/-- Rotation entry 1265 in the panel certificates modulo 53. -/
noncomputable def e53x1265 : Entry := ⟨((583,-106,-530),(-106,742,-265),(530,265,530)),3,1,0⟩
/-- Rotation entry 1266 in the panel certificates modulo 53. -/
noncomputable def e53x1266 : Entry := ⟨((742,-265,106),(265,530,-530),(106,530,583)),3,2,0⟩
/-- Rotation entry 1267 in the panel certificates modulo 53. -/
noncomputable def e53x1267 : Entry := ⟨((180,-540,-555),(-405,420,-540),(660,405,-180)),0,0,37⟩
/-- Rotation entry 1268 in the panel certificates modulo 53. -/
noncomputable def e53x1268 : Entry := ⟨((-310,-670,295),(-695,370,110),(-230,-215,-730)),2,0,8⟩
/-- Rotation entry 1269 in the panel certificates modulo 53. -/
noncomputable def e53x1269 : Entry := ⟨((505,-170,590),(310,730,-55),(-530,265,530)),2,0,13⟩
/-- Rotation entry 1270 in the panel certificates modulo 53. -/
noncomputable def e53x1270 : Entry := ⟨((425,-670,-50),(-170,-50,-775),(650,425,-170)),2,0,33⟩
/-- Rotation entry 1271 in the panel certificates modulo 53. -/
noncomputable def e53x1271 : Entry := ⟨((730,-110,-295),(230,695,310),(215,-370,670)),2,0,38⟩
/-- Rotation entry 1272 in the panel certificates modulo 53. -/
noncomputable def e53x1272 : Entry := ⟨((670,-425,50),(425,650,-170),(-50,-170,-775)),2,0,47⟩
/-- Rotation entry 1273 in the panel certificates modulo 53. -/
noncomputable def e53x1273 : Entry := ⟨((660,-405,180),(432,660,-99),(-99,180,768)),0,2,32⟩
/-- Rotation entry 1274 in the panel certificates modulo 53. -/
noncomputable def e53x1274 : Entry := ⟨((576,-285,468),(93,720,324),(540,180,-555)),0,2,39⟩
/-- Rotation entry 1275 in the panel certificates modulo 53. -/
noncomputable def e53x1275 : Entry := ⟨((540,-555,-180),(-579,-540,-72),(-72,180,-771)),0,2,40⟩
/-- Rotation entry 1276 in the panel certificates modulo 53. -/
noncomputable def e53x1276 : Entry := ⟨((-285,-180,720),(-720,-120,-315),(180,-765,-120)),0,0,8⟩
/-- Rotation entry 1277 in the panel certificates modulo 53. -/
noncomputable def e53x1277 : Entry := ⟨((-555,-540,-180),(-540,420,405),(180,-405,660)),0,0,48⟩
/-- Rotation entry 1278 in the panel certificates modulo 53. -/
noncomputable def e53x1278 : Entry := ⟨((180,-540,555),(660,405,180),(405,-420,-540)),0,0,54⟩
/-- Rotation entry 1279 in the panel certificates modulo 53. -/
noncomputable def e53x1279 : Entry := ⟨((590,170,505),(55,730,-310),(530,-265,-530)),2,0,27⟩
/-- Rotation entry 1280 in the panel certificates modulo 53. -/
noncomputable def e53x1280 : Entry := ⟨((110,-730,295),(695,230,310),(-370,215,670)),2,0,32⟩
/-- Rotation entry 1281 in the panel certificates modulo 53. -/
noncomputable def e53x1281 : Entry := ⟨((336,-540,-477),(-252,405,-636),(675,420,0)),0,2,1⟩
/-- Rotation entry 1282 in the panel certificates modulo 53. -/
noncomputable def e53x1282 : Entry := ⟨((-648,-315,336),(-315,-120,-720),(336,-720,-27)),0,2,18⟩
/-- Rotation entry 1283 in the panel certificates modulo 53. -/
noncomputable def e53x1283 : Entry := ⟨((285,-180,720),(720,-120,-315),(-180,-765,-120)),0,0,9⟩
/-- Rotation entry 1284 in the panel certificates modulo 53. -/
noncomputable def e53x1284 : Entry := ⟨((-720,-285,180),(-120,-180,-765),(315,-720,120)),0,0,14⟩
/-- Rotation entry 1285 in the panel certificates modulo 53. -/
noncomputable def e53x1285 : Entry := ⟨((265,-530,530),(170,590,505),(730,55,-310)),2,0,10⟩
/-- Rotation entry 1286 in the panel certificates modulo 53. -/
noncomputable def e53x1286 : Entry := ⟨((265,-170,-730),(-530,-590,-55),(530,-505,310)),2,0,29⟩
/-- Rotation entry 1287 in the panel certificates modulo 53. -/
noncomputable def e53x1287 : Entry := ⟨((-636,0,477),(-477,0,-636),(0,-795,0)),0,2,0⟩
/-- Rotation entry 1288 in the panel certificates modulo 53. -/
noncomputable def e53x1288 : Entry := ⟨((265,-742,106),(-530,-106,583),(530,265,530)),3,6,0⟩
/-- Rotation entry 1289 in the panel certificates modulo 53. -/
noncomputable def e53x1289 : Entry := ⟨((-180,-540,-555),(405,420,-540),(-660,405,-180)),0,0,32⟩
/-- Rotation entry 1290 in the panel certificates modulo 53. -/
noncomputable def e53x1290 : Entry := ⟨((420,-675,0),(540,336,477),(-405,-252,636)),0,6,1⟩
/-- Rotation entry 1291 in the panel certificates modulo 53. -/
noncomputable def e53x1291 : Entry := ⟨((-420,-675,0),(-540,336,477),(405,-252,636)),0,6,4⟩
/-- Rotation entry 1292 in the panel certificates modulo 53. -/
noncomputable def e53x1292 : Entry := ⟨((180,-363,684),(285,684,288),(-720,180,285)),0,6,18⟩
/-- Rotation entry 1293 in the panel certificates modulo 53. -/
noncomputable def e53x1293 : Entry := ⟨((120,-720,-315),(315,336,-648),(720,-27,336)),0,6,27⟩
/-- Rotation entry 1294 in the panel certificates modulo 53. -/
noncomputable def e53x1294 : Entry := ⟨((795,0,0),(0,288,741),(0,-741,288)),0,6,29⟩
/-- Rotation entry 1295 in the panel certificates modulo 53. -/
noncomputable def e53x1295 : Entry := ⟨((405,-660,180),(180,-99,-768),(-660,-432,-99)),0,6,39⟩
/-- Rotation entry 1296 in the panel certificates modulo 53. -/
noncomputable def e53x1296 : Entry := ⟨((-180,-771,-72),(-540,72,579),(555,-180,540)),0,6,44⟩
/-- Rotation entry 1297 in the panel certificates modulo 53. -/
noncomputable def e53x1297 : Entry := ⟨((610,-446,-247),(455,650,-50),(-230,103,-754)),2,6,7⟩
/-- Rotation entry 1298 in the panel certificates modulo 53. -/
noncomputable def e53x1298 : Entry := ⟨((-530,-530,-265),(-265,-106,742),(530,-583,106)),2,5,0⟩
/-- Rotation entry 1299 in the panel certificates modulo 53. -/
noncomputable def e53x1299 : Entry := ⟨((555,-540,-180),(540,420,405),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 1300 in the panel certificates modulo 53. -/
noncomputable def e53x1300 : Entry := ⟨((590,-530,-55),(170,265,-730),(505,530,310)),3,0,3⟩
/-- Rotation entry 1301 in the panel certificates modulo 53. -/
noncomputable def e53x1301 : Entry := ⟨((310,-670,295),(695,370,110),(230,-215,-730)),3,0,9⟩
/-- Rotation entry 1302 in the panel certificates modulo 53. -/
noncomputable def e53x1302 : Entry := ⟨((550,350,-455),(-350,-295,-650),(455,-650,50)),3,0,10⟩
/-- Rotation entry 1303 in the panel certificates modulo 53. -/
noncomputable def e53x1303 : Entry := ⟨((215,-230,-730),(-370,-695,110),(670,-310,295)),3,0,27⟩
/-- Rotation entry 1304 in the panel certificates modulo 53. -/
noncomputable def e53x1304 : Entry := ⟨((-55,-770,-190),(70,185,-770),(790,-70,55)),3,0,47⟩
/-- Rotation entry 1305 in the panel certificates modulo 53. -/
noncomputable def e53x1305 : Entry := ⟨((790,-55,70),(70,770,-185),(55,-190,-770)),3,0,48⟩
/-- Rotation entry 1306 in the panel certificates modulo 53. -/
noncomputable def e53x1306 : Entry := ⟨((425,-50,-670),(170,775,50),(650,-170,425)),3,0,51⟩
/-- Rotation entry 1307 in the panel certificates modulo 53. -/
noncomputable def e53x1307 : Entry := ⟨((720,315,120),(-120,504,-603),(315,-528,-504)),0,5,11⟩
/-- Rotation entry 1308 in the panel certificates modulo 53. -/
noncomputable def e53x1308 : Entry := ⟨((-180,-747,204),(120,180,765),(765,-204,-72)),0,5,14⟩
/-- Rotation entry 1309 in the panel certificates modulo 53. -/
noncomputable def e53x1309 : Entry := ⟨((420,-648,-189),(-540,-189,-552),(405,420,-540)),0,5,32⟩
/-- Rotation entry 1310 in the panel certificates modulo 53. -/
noncomputable def e53x1310 : Entry := ⟨((420,189,-648),(405,540,420),(540,-552,189)),0,5,33⟩
/-- Rotation entry 1311 in the panel certificates modulo 53. -/
noncomputable def e53x1311 : Entry := ⟨((-215,-622,-446),(-370,490,-505),(670,71,-422)),3,5,18⟩
/-- Rotation entry 1312 in the panel certificates modulo 53. -/
noncomputable def e53x1312 : Entry := ⟨((55,-730,310),(-790,-23,86),(-70,-314,-727)),3,5,22⟩
/-- Rotation entry 1313 in the panel certificates modulo 53. -/
noncomputable def e53x1313 : Entry := ⟨((170,-650,425),(-650,119,442),(425,442,506)),3,5,38⟩
/-- Rotation entry 1314 in the panel certificates modulo 53. -/
noncomputable def e53x1314 : Entry := ⟨((650,334,-313),(-295,-110,-730),(350,-713,-34)),3,5,49⟩
/-- Rotation entry 1315 in the panel certificates modulo 53. -/
noncomputable def e53x1315 : Entry := ⟨((-265,-742,-106),(-530,106,583),(530,-265,530)),1,5,0⟩
/-- Rotation entry 1316 in the panel certificates modulo 53. -/
noncomputable def e53x1316 : Entry := ⟨((530,-530,-265),(265,-106,742),(-530,-583,106)),3,5,0⟩
/-- Rotation entry 1317 in the panel certificates modulo 53. -/
noncomputable def e53x1317 : Entry := ⟨((265,-742,-106),(530,106,583),(-530,-265,530)),4,5,0⟩
/-- Rotation entry 1318 in the panel certificates modulo 53. -/
noncomputable def e53x1318 : Entry := ⟨((-530,-530,-265),(-583,530,106),(106,265,-742)),2,2,0⟩
/-- Rotation entry 1319 in the panel certificates modulo 53. -/
noncomputable def e53x1319 : Entry := ⟨((530,-530,-265),(583,530,106),(-106,265,-742)),3,3,0⟩
/-- Rotation entry 1320 in the panel certificates modulo 53. -/
noncomputable def e53x1320 : Entry := ⟨((-590,-530,-55),(-170,265,-730),(-505,530,310)),2,0,2⟩
/-- Rotation entry 1321 in the panel certificates modulo 53. -/
noncomputable def e53x1321 : Entry := ⟨((-550,350,-455),(350,-295,-650),(-455,-650,50)),2,0,7⟩
/-- Rotation entry 1322 in the panel certificates modulo 53. -/
noncomputable def e53x1322 : Entry := ⟨((-215,-230,-730),(370,-695,110),(-670,-310,295)),2,0,22⟩
/-- Rotation entry 1323 in the panel certificates modulo 53. -/
noncomputable def e53x1323 : Entry := ⟨((-790,-55,70),(-70,770,-185),(-55,-190,-770)),2,0,45⟩
/-- Rotation entry 1324 in the panel certificates modulo 53. -/
noncomputable def e53x1324 : Entry := ⟨((55,-770,-190),(-70,185,-770),(-790,-70,55)),2,0,46⟩
/-- Rotation entry 1325 in the panel certificates modulo 53. -/
noncomputable def e53x1325 : Entry := ⟨((-425,-50,-670),(-170,775,50),(-650,-170,425)),2,0,54⟩
/-- Rotation entry 1326 in the panel certificates modulo 53. -/
noncomputable def e53x1326 : Entry := ⟨((-720,315,120),(120,504,-603),(-315,-528,-504)),0,5,6⟩
/-- Rotation entry 1327 in the panel certificates modulo 53. -/
noncomputable def e53x1327 : Entry := ⟨((180,-747,204),(-120,180,765),(-765,-204,-72)),0,5,19⟩
/-- Rotation entry 1328 in the panel certificates modulo 53. -/
noncomputable def e53x1328 : Entry := ⟨((-420,189,-648),(-405,540,420),(-540,-552,189)),0,5,36⟩
/-- Rotation entry 1329 in the panel certificates modulo 53. -/
noncomputable def e53x1329 : Entry := ⟨((-420,-648,-189),(540,-189,-552),(-405,420,-540)),0,5,37⟩
/-- Rotation entry 1330 in the panel certificates modulo 53. -/
noncomputable def e53x1330 : Entry := ⟨((215,-622,-446),(370,490,-505),(-670,71,-422)),2,5,15⟩
/-- Rotation entry 1331 in the panel certificates modulo 53. -/
noncomputable def e53x1331 : Entry := ⟨((-55,-730,310),(790,-23,86),(70,-314,-727)),2,5,27⟩
/-- Rotation entry 1332 in the panel certificates modulo 53. -/
noncomputable def e53x1332 : Entry := ⟨((-170,-650,425),(650,119,442),(-425,442,506)),2,5,31⟩
/-- Rotation entry 1333 in the panel certificates modulo 53. -/
noncomputable def e53x1333 : Entry := ⟨((-650,334,-313),(295,-110,-730),(-350,-713,-34)),2,5,44⟩
/-- Rotation entry 1334 in the panel certificates modulo 53. -/
noncomputable def e53x1334 : Entry := ⟨((636,0,477),(477,0,-636),(0,-795,0)),0,3,0⟩
/-- Rotation entry 1335 in the panel certificates modulo 53. -/
noncomputable def e53x1335 : Entry := ⟨((-265,-742,106),(530,-106,583),(-530,265,530)),2,6,0⟩
/-- Rotation entry 1336 in the panel certificates modulo 53. -/
noncomputable def e53x1336 : Entry := ⟨((720,-285,180),(120,-180,-765),(-315,-720,120)),0,0,19⟩
/-- Rotation entry 1337 in the panel certificates modulo 53. -/
noncomputable def e53x1337 : Entry := ⟨((-265,-530,530),(-170,590,505),(-730,55,-310)),3,0,7⟩
/-- Rotation entry 1338 in the panel certificates modulo 53. -/
noncomputable def e53x1338 : Entry := ⟨((-730,-110,-295),(-230,695,310),(-215,-370,670)),3,0,31⟩
/-- Rotation entry 1339 in the panel certificates modulo 53. -/
noncomputable def e53x1339 : Entry := ⟨((-180,-363,684),(-285,684,288),(720,180,285)),0,6,15⟩
/-- Rotation entry 1340 in the panel certificates modulo 53. -/
noncomputable def e53x1340 : Entry := ⟨((-120,-720,-315),(-315,336,-648),(-720,-27,336)),0,6,22⟩
/-- Rotation entry 1341 in the panel certificates modulo 53. -/
noncomputable def e53x1341 : Entry := ⟨((-795,0,0),(0,288,741),(0,-741,288)),0,6,29⟩
/-- Rotation entry 1342 in the panel certificates modulo 53. -/
noncomputable def e53x1342 : Entry := ⟨((-405,-660,180),(-180,-99,-768),(660,-432,-99)),0,6,42⟩
/-- Rotation entry 1343 in the panel certificates modulo 53. -/
noncomputable def e53x1343 : Entry := ⟨((180,-771,-72),(540,72,579),(-555,-180,540)),0,6,49⟩
/-- Rotation entry 1344 in the panel certificates modulo 53. -/
noncomputable def e53x1344 : Entry := ⟨((-610,-446,-247),(-455,650,-50),(230,103,-754)),3,6,10⟩
/-- Rotation entry 1345 in the panel certificates modulo 53. -/
noncomputable def e53x1345 : Entry := ⟨((-742,-265,106),(-265,530,-530),(-106,530,583)),2,3,0⟩
/-- Rotation entry 1346 in the panel certificates modulo 53. -/
noncomputable def e53x1346 : Entry := ⟨((-180,-540,555),(-660,405,180),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 1347 in the panel certificates modulo 53. -/
noncomputable def e53x1347 : Entry := ⟨((-265,-170,-730),(530,-590,-55),(-530,-505,310)),3,0,29⟩
/-- Rotation entry 1348 in the panel certificates modulo 53. -/
noncomputable def e53x1348 : Entry := ⟨((-110,-730,295),(-695,230,310),(370,215,670)),3,0,37⟩
/-- Rotation entry 1349 in the panel certificates modulo 53. -/
noncomputable def e53x1349 : Entry := ⟨((-336,-540,-477),(252,405,-636),(-675,420,0)),0,3,4⟩
/-- Rotation entry 1350 in the panel certificates modulo 53. -/
noncomputable def e53x1350 : Entry := ⟨((648,-315,336),(315,-120,-720),(-336,-720,-27)),0,3,15⟩
/-- Rotation entry 1351 in the panel certificates modulo 53. -/
noncomputable def e53x1351 : Entry := ⟨((-576,-285,468),(-93,720,324),(-540,180,-555)),0,3,42⟩
/-- Rotation entry 1352 in the panel certificates modulo 53. -/
noncomputable def e53x1352 : Entry := ⟨((-505,-170,590),(-310,730,-55),(530,265,530)),3,0,20⟩
/-- Rotation entry 1353 in the panel certificates modulo 53. -/
noncomputable def e53x1353 : Entry := ⟨((-590,170,505),(-55,730,-310),(-530,-265,-530)),3,0,22⟩
/-- Rotation entry 1354 in the panel certificates modulo 53. -/
noncomputable def e53x1354 : Entry := ⟨((-670,-425,50),(-425,650,-170),(50,-170,-775)),3,0,46⟩
/-- Rotation entry 1355 in the panel certificates modulo 53. -/
noncomputable def e53x1355 : Entry := ⟨((-583,-106,-530),(106,742,-265),(-530,265,530)),2,4,0⟩
/-- Rotation entry 1356 in the panel certificates modulo 53. -/
noncomputable def e53x1356 : Entry := ⟨((-742,106,-265),(265,530,-530),(-106,583,530)),3,4,0⟩
/-- Rotation entry 1357 in the panel certificates modulo 53. -/
noncomputable def e53x1357 : Entry := ⟨((-425,-670,-50),(170,-50,-775),(-650,425,-170)),3,0,36⟩
/-- Rotation entry 1358 in the panel certificates modulo 53. -/
noncomputable def e53x1358 : Entry := ⟨((-660,-405,180),(-432,660,-99),(99,180,768)),0,3,37⟩
/-- Rotation entry 1359 in the panel certificates modulo 53. -/
noncomputable def e53x1359 : Entry := ⟨((-540,-555,-180),(579,-540,-72),(72,180,-771)),0,3,41⟩
/-- Rotation entry 1360 in the panel certificates modulo 53. -/
noncomputable def e53x1360 : Entry := ⟨((-120,315,720),(-180,-720,285),(-765,120,-180)),0,0,24⟩
/-- Rotation entry 1361 in the panel certificates modulo 53. -/
noncomputable def e53x1361 : Entry := ⟨((-550,455,350),(-455,-50,-650),(350,650,-295)),1,0,11⟩
/-- Rotation entry 1362 in the panel certificates modulo 53. -/
noncomputable def e53x1362 : Entry := ⟨((70,505,610),(430,490,-455),(-665,370,-230)),1,0,48⟩
/-- Rotation entry 1363 in the panel certificates modulo 53. -/
noncomputable def e53x1363 : Entry := ⟨((695,370,110),(310,-670,295),(-230,215,730)),3,0,9⟩
/-- Rotation entry 1364 in the panel certificates modulo 53. -/
noncomputable def e53x1364 : Entry := ⟨((230,730,215),(-695,110,370),(310,-295,670)),3,0,11⟩
/-- Rotation entry 1365 in the panel certificates modulo 53. -/
noncomputable def e53x1365 : Entry := ⟨((110,370,695),(-295,670,-310),(-730,-215,230)),3,0,17⟩
/-- Rotation entry 1366 in the panel certificates modulo 53. -/
noncomputable def e53x1366 : Entry := ⟨((370,-490,505),(230,-455,-610),(665,430,-70)),3,0,18⟩
/-- Rotation entry 1367 in the panel certificates modulo 53. -/
noncomputable def e53x1367 : Entry := ⟨((730,230,-215),(110,-695,-370),(295,-310,670)),3,0,19⟩
/-- Rotation entry 1368 in the panel certificates modulo 53. -/
noncomputable def e53x1368 : Entry := ⟨((370,215,670),(-695,230,310),(-110,-730,295)),3,0,37⟩
/-- Rotation entry 1369 in the panel certificates modulo 53. -/
noncomputable def e53x1369 : Entry := ⟨((-425,650,-170),(-670,-425,50),(-50,170,775)),3,0,46⟩
/-- Rotation entry 1370 in the panel certificates modulo 53. -/
noncomputable def e53x1370 : Entry := ⟨((70,770,-185),(790,-55,70),(-55,190,770)),3,0,48⟩
/-- Rotation entry 1371 in the panel certificates modulo 53. -/
noncomputable def e53x1371 : Entry := ⟨((555,-180,540),(540,-72,-579),(180,771,72)),0,6,44⟩
/-- Rotation entry 1372 in the panel certificates modulo 53. -/
noncomputable def e53x1372 : Entry := ⟨((530,-265,530),(583,106,-530),(106,742,265)),1,4,0⟩
/-- Rotation entry 1373 in the panel certificates modulo 53. -/
noncomputable def e53x1373 : Entry := ⟨((583,106,530),(530,-265,-530),(106,742,-265)),2,4,0⟩
/-- Rotation entry 1374 in the panel certificates modulo 53. -/
noncomputable def e53x1374 : Entry := ⟨((540,180,555),(420,405,-540),(-405,660,180)),0,0,38⟩
/-- Rotation entry 1375 in the panel certificates modulo 53. -/
noncomputable def e53x1375 : Entry := ⟨((295,670,310),(-730,215,230),(110,-370,695)),1,0,15⟩
/-- Rotation entry 1376 in the panel certificates modulo 53. -/
noncomputable def e53x1376 : Entry := ⟨((310,530,505),(730,-265,-170),(55,530,-590)),3,0,2⟩
/-- Rotation entry 1377 in the panel certificates modulo 53. -/
noncomputable def e53x1377 : Entry := ⟨((-50,170,775),(-425,650,-170),(670,425,-50)),3,0,46⟩
/-- Rotation entry 1378 in the panel certificates modulo 53. -/
noncomputable def e53x1378 : Entry := ⟨((550,455,350),(455,-50,-650),(-350,650,-295)),4,0,6⟩
/-- Rotation entry 1379 in the panel certificates modulo 53. -/
noncomputable def e53x1379 : Entry := ⟨((265,530,530),(-730,310,55),(-170,-505,590)),4,0,11⟩
/-- Rotation entry 1380 in the panel certificates modulo 53. -/
noncomputable def e53x1380 : Entry := ⟨((-370,490,505),(230,-455,610),(665,430,70)),4,0,17⟩
/-- Rotation entry 1381 in the panel certificates modulo 53. -/
noncomputable def e53x1381 : Entry := ⟨((675,0,420),(252,-636,-405),(336,477,-540)),0,4,2⟩
/-- Rotation entry 1382 in the panel certificates modulo 53. -/
noncomputable def e53x1382 : Entry := ⟨((576,-93,540),(-285,-720,180),(-468,324,555)),0,4,6⟩
/-- Rotation entry 1383 in the panel certificates modulo 53. -/
noncomputable def e53x1383 : Entry := ⟨((-285,180,720),(288,-684,285),(684,363,180)),0,4,10⟩
/-- Rotation entry 1384 in the panel certificates modulo 53. -/
noncomputable def e53x1384 : Entry := ⟨((-315,720,-120),(336,27,-720),(648,336,315)),0,4,14⟩
/-- Rotation entry 1385 in the panel certificates modulo 53. -/
noncomputable def e53x1385 : Entry := ⟨((-315,120,720),(-528,504,-315),(504,603,120)),0,4,15⟩
/-- Rotation entry 1386 in the panel certificates modulo 53. -/
noncomputable def e53x1386 : Entry := ⟨((684,-12,405),(-120,-765,180),(-387,216,660)),0,4,18⟩
/-- Rotation entry 1387 in the panel certificates modulo 53. -/
noncomputable def e53x1387 : Entry := ⟨((93,576,-540),(-720,285,180),(324,468,555)),0,4,20⟩
/-- Rotation entry 1388 in the panel certificates modulo 53. -/
noncomputable def e53x1388 : Entry := ⟨((540,-420,405),(-189,-648,-420),(-552,-189,540)),0,4,50⟩
/-- Rotation entry 1389 in the panel certificates modulo 53. -/
noncomputable def e53x1389 : Entry := ⟨((405,636,252),(-540,477,-336),(420,0,-675)),0,6,2⟩
/-- Rotation entry 1390 in the panel certificates modulo 53. -/
noncomputable def e53x1390 : Entry := ⟨((660,-387,216),(405,684,-12),(-180,120,765)),0,6,11⟩
/-- Rotation entry 1391 in the panel certificates modulo 53. -/
noncomputable def e53x1391 : Entry := ⟨((120,387,684),(180,660,-405),(-765,216,12)),0,6,46⟩
/-- Rotation entry 1392 in the panel certificates modulo 53. -/
noncomputable def e53x1392 : Entry := ⟨((743,226,170),(-70,610,-505),(274,-457,-590)),3,4,44⟩
/-- Rotation entry 1393 in the panel certificates modulo 53. -/
noncomputable def e53x1393 : Entry := ⟨((610,446,247),(-455,650,-50),(230,103,-754)),3,6,10⟩
/-- Rotation entry 1394 in the panel certificates modulo 53. -/
noncomputable def e53x1394 : Entry := ⟨((790,70,55),(70,-185,-770),(-55,770,-190)),1,0,49⟩
/-- Rotation entry 1395 in the panel certificates modulo 53. -/
noncomputable def e53x1395 : Entry := ⟨((765,204,-72),(180,-747,-204),(-120,180,-765)),0,6,20⟩
/-- Rotation entry 1396 in the panel certificates modulo 53. -/
noncomputable def e53x1396 : Entry := ⟨((-180,120,765),(-285,720,-180),(-720,-315,-120)),0,0,11⟩
/-- Rotation entry 1397 in the panel certificates modulo 53. -/
noncomputable def e53x1397 : Entry := ⟨((230,-370,665),(-610,-505,-70),(455,-490,-430)),1,0,32⟩
/-- Rotation entry 1398 in the panel certificates modulo 53. -/
noncomputable def e53x1398 : Entry := ⟨((-310,505,530),(55,590,-530),(730,170,265)),3,0,4⟩
/-- Rotation entry 1399 in the panel certificates modulo 53. -/
noncomputable def e53x1399 : Entry := ⟨((405,-252,636),(-420,-675,0),(540,-336,-477)),0,6,4⟩
/-- Rotation entry 1400 in the panel certificates modulo 53. -/
noncomputable def e53x1400 : Entry := ⟨((720,285,-180),(-285,288,-684),(-180,684,363)),0,6,14⟩
/-- Rotation entry 1401 in the panel certificates modulo 53. -/
noncomputable def e53x1401 : Entry := ⟨((-185,658,406),(-770,-119,-158),(70,430,-665)),1,6,10⟩
/-- Rotation entry 1402 in the panel certificates modulo 53. -/
noncomputable def e53x1402 : Entry := ⟨((455,-550,350),(490,7,-626),(430,574,343)),1,6,20⟩
/-- Rotation entry 1403 in the panel certificates modulo 53. -/
noncomputable def e53x1403 : Entry := ⟨((-455,650,-50),(-610,-446,-247),(-230,-103,754)),3,6,10⟩
/-- Rotation entry 1404 in the panel certificates modulo 53. -/
noncomputable def e53x1404 : Entry := ⟨((350,34,713),(295,-730,-110),(650,313,-334)),3,6,50⟩
/-- Rotation entry 1405 in the panel certificates modulo 53. -/
noncomputable def e53x1405 : Entry := ⟨((-230,455,610),(665,430,-70),(370,-490,505)),3,0,18⟩
/-- Rotation entry 1406 in the panel certificates modulo 53. -/
noncomputable def e53x1406 : Entry := ⟨((70,-55,790),(-770,-190,55),(-185,770,70)),3,0,32⟩
/-- Rotation entry 1407 in the panel certificates modulo 53. -/
noncomputable def e53x1407 : Entry := ⟨((477,-636,0),(-540,-405,420),(336,252,675)),0,4,44⟩
/-- Rotation entry 1408 in the panel certificates modulo 53. -/
noncomputable def e53x1408 : Entry := ⟨((285,-288,684),(720,285,-180),(180,-684,-363)),0,6,14⟩
/-- Rotation entry 1409 in the panel certificates modulo 53. -/
noncomputable def e53x1409 : Entry := ⟨((55,590,530),(-310,505,-530),(730,170,-265)),4,0,4⟩
/-- Rotation entry 1410 in the panel certificates modulo 53. -/
noncomputable def e53x1410 : Entry := ⟨((93,576,540),(324,468,-555),(720,-285,180)),0,4,19⟩
/-- Rotation entry 1411 in the panel certificates modulo 53. -/
noncomputable def e53x1411 : Entry := ⟨((-432,-99,660),(-660,180,-405),(-99,-768,-180)),0,4,52⟩
/-- Rotation entry 1412 in the panel certificates modulo 53. -/
noncomputable def e53x1412 : Entry := ⟨((-583,106,530),(-530,-265,-530),(-106,742,-265)),3,1,0⟩
/-- Rotation entry 1413 in the panel certificates modulo 53. -/
noncomputable def e53x1413 : Entry := ⟨((-530,-265,530),(-583,106,-530),(-106,742,265)),4,1,0⟩
/-- Rotation entry 1414 in the panel certificates modulo 53. -/
noncomputable def e53x1414 : Entry := ⟨((180,120,765),(285,720,-180),(720,-315,-120)),0,0,6⟩
/-- Rotation entry 1415 in the panel certificates modulo 53. -/
noncomputable def e53x1415 : Entry := ⟨((420,405,540),(-405,660,-180),(-540,-180,555)),0,0,39⟩
/-- Rotation entry 1416 in the panel certificates modulo 53. -/
noncomputable def e53x1416 : Entry := ⟨((505,370,490),(-70,665,-430),(-610,230,455)),1,0,12⟩
/-- Rotation entry 1417 in the panel certificates modulo 53. -/
noncomputable def e53x1417 : Entry := ⟨((590,530,55),(-505,530,310),(170,-265,730)),2,0,2⟩
/-- Rotation entry 1418 in the panel certificates modulo 53. -/
noncomputable def e53x1418 : Entry := ⟨((-310,530,505),(-730,-265,-170),(-55,530,-590)),2,0,3⟩
/-- Rotation entry 1419 in the panel certificates modulo 53. -/
noncomputable def e53x1419 : Entry := ⟨((-170,505,590),(-265,530,-530),(730,310,-55)),2,0,5⟩
/-- Rotation entry 1420 in the panel certificates modulo 53. -/
noncomputable def e53x1420 : Entry := ⟨((170,590,505),(-265,530,-530),(-730,-55,310)),2,0,10⟩
/-- Rotation entry 1421 in the panel certificates modulo 53. -/
noncomputable def e53x1421 : Entry := ⟨((-50,-455,650),(-455,550,350),(650,350,295)),2,0,19⟩
/-- Rotation entry 1422 in the panel certificates modulo 53. -/
noncomputable def e53x1422 : Entry := ⟨((-170,590,505),(265,530,-530),(730,-55,310)),3,0,7⟩
/-- Rotation entry 1423 in the panel certificates modulo 53. -/
noncomputable def e53x1423 : Entry := ⟨((170,505,590),(265,530,-530),(-730,310,-55)),3,0,12⟩
/-- Rotation entry 1424 in the panel certificates modulo 53. -/
noncomputable def e53x1424 : Entry := ⟨((-505,370,490),(70,665,-430),(610,230,455)),4,0,5⟩
/-- Rotation entry 1425 in the panel certificates modulo 53. -/
noncomputable def e53x1425 : Entry := ⟨((-310,295,670),(230,730,-215),(695,-110,370)),4,0,12⟩
/-- Rotation entry 1426 in the panel certificates modulo 53. -/
noncomputable def e53x1426 : Entry := ⟨((336,-477,540),(675,0,-420),(252,636,405)),0,1,3⟩
/-- Rotation entry 1427 in the panel certificates modulo 53. -/
noncomputable def e53x1427 : Entry := ⟨((720,-315,120),(336,648,-315),(27,336,720)),0,1,5⟩
/-- Rotation entry 1428 in the panel certificates modulo 53. -/
noncomputable def e53x1428 : Entry := ⟨((576,93,540),(468,324,-555),(285,-720,-180)),0,1,12⟩
/-- Rotation entry 1429 in the panel certificates modulo 53. -/
noncomputable def e53x1429 : Entry := ⟨((-93,576,540),(-324,468,-555),(-720,-285,180)),0,1,14⟩
/-- Rotation entry 1430 in the panel certificates modulo 53. -/
noncomputable def e53x1430 : Entry := ⟨((-120,765,180),(387,216,-660),(-684,-12,-405)),0,1,16⟩
/-- Rotation entry 1431 in the panel certificates modulo 53. -/
noncomputable def e53x1431 : Entry := ⟨((-336,27,720),(-315,-720,-120),(648,-336,315)),0,1,20⟩
/-- Rotation entry 1432 in the panel certificates modulo 53. -/
noncomputable def e53x1432 : Entry := ⟨((-576,93,540),(-468,324,-555),(-285,-720,-180)),0,4,5⟩
/-- Rotation entry 1433 in the panel certificates modulo 53. -/
noncomputable def e53x1433 : Entry := ⟨((336,27,720),(315,-720,-120),(-648,-336,315)),0,4,13⟩
/-- Rotation entry 1434 in the panel certificates modulo 53. -/
noncomputable def e53x1434 : Entry := ⟨((-336,-27,720),(-315,720,-120),(-648,-336,-315)),0,4,14⟩
/-- Rotation entry 1435 in the panel certificates modulo 53. -/
noncomputable def e53x1435 : Entry := ⟨((-420,0,675),(540,-477,336),(405,636,252)),0,6,2⟩
/-- Rotation entry 1436 in the panel certificates modulo 53. -/
noncomputable def e53x1436 : Entry := ⟨((420,0,675),(-540,-477,336),(-405,636,252)),0,6,3⟩
/-- Rotation entry 1437 in the panel certificates modulo 53. -/
noncomputable def e53x1437 : Entry := ⟨((660,216,387),(405,-12,-684),(180,-765,120)),0,6,7⟩
/-- Rotation entry 1438 in the panel certificates modulo 53. -/
noncomputable def e53x1438 : Entry := ⟨((-660,216,387),(-405,-12,-684),(-180,-765,120)),0,6,10⟩
/-- Rotation entry 1439 in the panel certificates modulo 53. -/
noncomputable def e53x1439 : Entry := ⟨((-285,-288,684),(-720,285,-180),(-180,-684,-363)),0,6,19⟩
/-- Rotation entry 1440 in the panel certificates modulo 53. -/
noncomputable def e53x1440 : Entry := ⟨((-180,540,555),(-720,93,-324),(-285,-576,468)),0,6,37⟩
/-- Rotation entry 1441 in the panel certificates modulo 53. -/
noncomputable def e53x1441 : Entry := ⟨((-281,742,-50),(730,265,-170),(142,106,775)),1,1,2⟩
/-- Rotation entry 1442 in the panel certificates modulo 53. -/
noncomputable def e53x1442 : Entry := ⟨((-169,758,170),(230,215,-730),(742,106,265)),1,1,7⟩
/-- Rotation entry 1443 in the panel certificates modulo 53. -/
noncomputable def e53x1443 : Entry := ⟨((-370,89,698),(-665,-302,-314),(230,-730,215)),1,6,5⟩
/-- Rotation entry 1444 in the panel certificates modulo 53. -/
noncomputable def e53x1444 : Entry := ⟨((550,-350,455),(553,154,-550),(154,697,350)),2,1,7⟩
/-- Rotation entry 1445 in the panel certificates modulo 53. -/
noncomputable def e53x1445 : Entry := ⟨((758,106,215),(-169,742,230),(-170,-265,730)),3,4,3⟩
/-- Rotation entry 1446 in the panel certificates modulo 53. -/
noncomputable def e53x1446 : Entry := ⟨((370,-505,490),(215,-446,-622),(670,422,-71)),3,6,13⟩
/-- Rotation entry 1447 in the panel certificates modulo 53. -/
noncomputable def e53x1447 : Entry := ⟨((281,742,-50),(-730,265,-170),(-142,106,775)),4,4,3⟩
/-- Rotation entry 1448 in the panel certificates modulo 53. -/
noncomputable def e53x1448 : Entry := ⟨((-310,55,730),(-722,-154,-295),(-121,778,-110)),4,4,16⟩
/-- Rotation entry 1449 in the panel certificates modulo 53. -/
noncomputable def e53x1449 : Entry := ⟨((120,315,720),(180,-720,285),(765,120,-180)),0,0,25⟩
/-- Rotation entry 1450 in the panel certificates modulo 53. -/
noncomputable def e53x1450 : Entry := ⟨((-790,70,55),(-70,-185,-770),(55,770,-190)),4,0,44⟩
/-- Rotation entry 1451 in the panel certificates modulo 53. -/
noncomputable def e53x1451 : Entry := ⟨((-765,204,-72),(-180,-747,-204),(120,180,-765)),0,6,13⟩
/-- Rotation entry 1452 in the panel certificates modulo 53. -/
noncomputable def e53x1452 : Entry := ⟨((310,505,530),(-55,590,-530),(-730,170,265)),2,0,1⟩
/-- Rotation entry 1453 in the panel certificates modulo 53. -/
noncomputable def e53x1453 : Entry := ⟨((-730,230,-215),(-110,-695,-370),(-295,-310,670)),2,0,14⟩
/-- Rotation entry 1454 in the panel certificates modulo 53. -/
noncomputable def e53x1454 : Entry := ⟨((-370,-490,505),(-230,-455,-610),(-665,430,-70)),2,0,15⟩
/-- Rotation entry 1455 in the panel certificates modulo 53. -/
noncomputable def e53x1455 : Entry := ⟨((-110,370,695),(295,670,-310),(730,-215,230)),2,0,16⟩
/-- Rotation entry 1456 in the panel certificates modulo 53. -/
noncomputable def e53x1456 : Entry := ⟨((-370,215,670),(695,230,310),(110,-730,295)),2,0,32⟩
/-- Rotation entry 1457 in the panel certificates modulo 53. -/
noncomputable def e53x1457 : Entry := ⟨((-295,670,310),(730,215,230),(-110,-370,695)),4,0,18⟩
/-- Rotation entry 1458 in the panel certificates modulo 53. -/
noncomputable def e53x1458 : Entry := ⟨((-230,-370,665),(610,-505,-70),(-455,-490,-430)),4,0,37⟩
/-- Rotation entry 1459 in the panel certificates modulo 53. -/
noncomputable def e53x1459 : Entry := ⟨((-405,-252,636),(420,-675,0),(-540,-336,-477)),0,6,1⟩
/-- Rotation entry 1460 in the panel certificates modulo 53. -/
noncomputable def e53x1460 : Entry := ⟨((-405,636,252),(540,477,-336),(-420,0,-675)),0,6,3⟩
/-- Rotation entry 1461 in the panel certificates modulo 53. -/
noncomputable def e53x1461 : Entry := ⟨((-555,-180,540),(-540,-72,-579),(-180,771,72)),0,6,49⟩
/-- Rotation entry 1462 in the panel certificates modulo 53. -/
noncomputable def e53x1462 : Entry := ⟨((455,650,-50),(610,-446,-247),(230,-103,754)),2,6,7⟩
/-- Rotation entry 1463 in the panel certificates modulo 53. -/
noncomputable def e53x1463 : Entry := ⟨((-350,34,713),(-295,-730,-110),(-650,313,-334)),2,6,43⟩
/-- Rotation entry 1464 in the panel certificates modulo 53. -/
noncomputable def e53x1464 : Entry := ⟨((185,658,406),(770,-119,-158),(-70,430,-665)),4,6,7⟩
/-- Rotation entry 1465 in the panel certificates modulo 53. -/
noncomputable def e53x1465 : Entry := ⟨((-455,-550,350),(-490,7,-626),(-430,574,343)),4,6,13⟩
/-- Rotation entry 1466 in the panel certificates modulo 53. -/
noncomputable def e53x1466 : Entry := ⟨((-540,180,555),(-420,405,-540),(405,660,180)),0,0,31⟩
/-- Rotation entry 1467 in the panel certificates modulo 53. -/
noncomputable def e53x1467 : Entry := ⟨((-420,405,540),(405,660,-180),(540,-180,555)),0,0,42⟩
/-- Rotation entry 1468 in the panel certificates modulo 53. -/
noncomputable def e53x1468 : Entry := ⟨((310,295,670),(-230,730,-215),(-695,-110,370)),1,0,5⟩
/-- Rotation entry 1469 in the panel certificates modulo 53. -/
noncomputable def e53x1469 : Entry := ⟨((-70,-55,790),(770,-190,55),(185,770,70)),2,0,37⟩
/-- Rotation entry 1470 in the panel certificates modulo 53. -/
noncomputable def e53x1470 : Entry := ⟨((-590,530,55),(505,530,310),(-170,-265,730)),3,0,3⟩
/-- Rotation entry 1471 in the panel certificates modulo 53. -/
noncomputable def e53x1471 : Entry := ⟨((50,-455,650),(455,550,350),(-650,350,295)),3,0,14⟩
/-- Rotation entry 1472 in the panel certificates modulo 53. -/
noncomputable def e53x1472 : Entry := ⟨((-675,0,420),(-252,-636,-405),(-336,477,-540)),0,1,3⟩
/-- Rotation entry 1473 in the panel certificates modulo 53. -/
noncomputable def e53x1473 : Entry := ⟨((285,180,720),(-288,-684,285),(-684,363,180)),0,1,7⟩
/-- Rotation entry 1474 in the panel certificates modulo 53. -/
noncomputable def e53x1474 : Entry := ⟨((336,-27,720),(315,720,-120),(648,-336,-315)),0,1,19⟩
/-- Rotation entry 1475 in the panel certificates modulo 53. -/
noncomputable def e53x1475 : Entry := ⟨((-336,-477,540),(-675,0,-420),(-252,636,405)),0,4,2⟩
/-- Rotation entry 1476 in the panel certificates modulo 53. -/
noncomputable def e53x1476 : Entry := ⟨((-720,-315,120),(-336,648,-315),(-27,336,720)),0,4,12⟩
/-- Rotation entry 1477 in the panel certificates modulo 53. -/
noncomputable def e53x1477 : Entry := ⟨((120,765,180),(-387,216,-660),(684,-12,-405)),0,4,17⟩
/-- Rotation entry 1478 in the panel certificates modulo 53. -/
noncomputable def e53x1478 : Entry := ⟨((180,540,555),(720,93,-324),(285,-576,468)),0,6,32⟩
/-- Rotation entry 1479 in the panel certificates modulo 53. -/
noncomputable def e53x1479 : Entry := ⟨((310,55,730),(722,-154,-295),(121,778,-110)),1,1,17⟩
/-- Rotation entry 1480 in the panel certificates modulo 53. -/
noncomputable def e53x1480 : Entry := ⟨((-758,106,215),(169,742,230),(170,-265,730)),2,1,2⟩
/-- Rotation entry 1481 in the panel certificates modulo 53. -/
noncomputable def e53x1481 : Entry := ⟨((-370,-505,490),(-215,-446,-622),(-670,422,-71)),2,6,20⟩
/-- Rotation entry 1482 in the panel certificates modulo 53. -/
noncomputable def e53x1482 : Entry := ⟨((-550,-350,455),(553,-154,550),(-154,697,350)),3,4,10⟩
/-- Rotation entry 1483 in the panel certificates modulo 53. -/
noncomputable def e53x1483 : Entry := ⟨((169,758,170),(-230,215,-730),(-742,106,265)),4,4,10⟩
/-- Rotation entry 1484 in the panel certificates modulo 53. -/
noncomputable def e53x1484 : Entry := ⟨((370,89,698),(665,-302,-314),(-230,-730,215)),4,6,12⟩
/-- Rotation entry 1485 in the panel certificates modulo 53. -/
noncomputable def e53x1485 : Entry := ⟨((-55,590,530),(310,505,-530),(-730,170,-265)),1,0,1⟩
/-- Rotation entry 1486 in the panel certificates modulo 53. -/
noncomputable def e53x1486 : Entry := ⟨((432,-99,660),(660,180,-405),(99,-768,-180)),0,1,53⟩
/-- Rotation entry 1487 in the panel certificates modulo 53. -/
noncomputable def e53x1487 : Entry := ⟨((230,455,610),(-665,430,-70),(-370,-490,505)),2,0,15⟩
/-- Rotation entry 1488 in the panel certificates modulo 53. -/
noncomputable def e53x1488 : Entry := ⟨((-70,770,-185),(-790,-55,70),(55,190,770)),2,0,45⟩
/-- Rotation entry 1489 in the panel certificates modulo 53. -/
noncomputable def e53x1489 : Entry := ⟨((-70,505,610),(-430,490,-455),(665,370,-230)),4,0,45⟩
/-- Rotation entry 1490 in the panel certificates modulo 53. -/
noncomputable def e53x1490 : Entry := ⟨((315,120,720),(528,504,-315),(-504,603,120)),0,1,18⟩
/-- Rotation entry 1491 in the panel certificates modulo 53. -/
noncomputable def e53x1491 : Entry := ⟨((315,720,-120),(-336,27,-720),(-648,336,315)),0,1,19⟩
/-- Rotation entry 1492 in the panel certificates modulo 53. -/
noncomputable def e53x1492 : Entry := ⟨((-477,-636,0),(540,-405,420),(-336,252,675)),0,1,49⟩
/-- Rotation entry 1493 in the panel certificates modulo 53. -/
noncomputable def e53x1493 : Entry := ⟨((-230,730,215),(695,110,370),(-310,-295,670)),2,0,6⟩
/-- Rotation entry 1494 in the panel certificates modulo 53. -/
noncomputable def e53x1494 : Entry := ⟨((-695,370,110),(-310,-670,295),(230,215,730)),2,0,8⟩
/-- Rotation entry 1495 in the panel certificates modulo 53. -/
noncomputable def e53x1495 : Entry := ⟨((425,650,-170),(670,-425,50),(50,170,775)),2,0,47⟩
/-- Rotation entry 1496 in the panel certificates modulo 53. -/
noncomputable def e53x1496 : Entry := ⟨((-265,530,530),(730,310,55),(170,-505,590)),1,0,6⟩
/-- Rotation entry 1497 in the panel certificates modulo 53. -/
noncomputable def e53x1497 : Entry := ⟨((370,490,505),(-230,-455,610),(-665,430,70)),1,0,16⟩
/-- Rotation entry 1498 in the panel certificates modulo 53. -/
noncomputable def e53x1498 : Entry := ⟨((50,170,775),(425,650,-170),(-670,425,-50)),2,0,47⟩
/-- Rotation entry 1499 in the panel certificates modulo 53. -/
noncomputable def e53x1499 : Entry := ⟨((-576,-93,540),(285,-720,180),(468,324,555)),0,1,11⟩
/-- Rotation entry 1500 in the panel certificates modulo 53. -/
noncomputable def e53x1500 : Entry := ⟨((-93,576,-540),(720,285,180),(-324,468,555)),0,1,13⟩
/-- Rotation entry 1501 in the panel certificates modulo 53. -/
noncomputable def e53x1501 : Entry := ⟨((-684,-12,405),(120,-765,180),(387,216,660)),0,1,15⟩
/-- Rotation entry 1502 in the panel certificates modulo 53. -/
noncomputable def e53x1502 : Entry := ⟨((-540,-420,405),(189,-648,-420),(552,-189,540)),0,1,43⟩
/-- Rotation entry 1503 in the panel certificates modulo 53. -/
noncomputable def e53x1503 : Entry := ⟨((-660,-387,216),(-405,684,-12),(180,120,765)),0,6,6⟩
/-- Rotation entry 1504 in the panel certificates modulo 53. -/
noncomputable def e53x1504 : Entry := ⟨((-120,387,684),(-180,660,-405),(765,216,12)),0,6,47⟩
/-- Rotation entry 1505 in the panel certificates modulo 53. -/
noncomputable def e53x1505 : Entry := ⟨((-743,226,170),(70,610,-505),(-274,-457,-590)),2,1,49⟩
/-- Rotation entry 1506 in the panel certificates modulo 53. -/
noncomputable def e53x1506 : Entry := ⟨((-610,446,247),(455,650,-50),(-230,103,-754)),2,6,7⟩
/-- Rotation entry 1507 in the panel certificates modulo 53. -/
noncomputable def e53x1507 : Entry := ⟨((742,106,-265),(265,-530,530),(106,583,530)),2,1,0⟩
/-- Rotation entry 1508 in the panel certificates modulo 53. -/
noncomputable def e53x1508 : Entry := ⟨((583,-530,-106),(-106,-265,742),(530,530,265)),2,2,0⟩
/-- Rotation entry 1509 in the panel certificates modulo 53. -/
noncomputable def e53x1509 : Entry := ⟨((742,-265,106),(-265,-530,530),(106,530,583)),3,2,0⟩
/-- Rotation entry 1510 in the panel certificates modulo 53. -/
noncomputable def e53x1510 : Entry := ⟨((-180,555,-540),(-660,180,405),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 1511 in the panel certificates modulo 53. -/
noncomputable def e53x1511 : Entry := ⟨((-310,295,-670),(-695,110,370),(-230,-730,-215)),3,0,11⟩
/-- Rotation entry 1512 in the panel certificates modulo 53. -/
noncomputable def e53x1512 : Entry := ⟨((370,110,-695),(-215,-730,-230),(670,-295,310)),3,0,25⟩
/-- Rotation entry 1513 in the panel certificates modulo 53. -/
noncomputable def e53x1513 : Entry := ⟨((730,-295,-110),(230,310,695),(215,670,-370)),3,0,41⟩
/-- Rotation entry 1514 in the panel certificates modulo 53. -/
noncomputable def e53x1514 : Entry := ⟨((670,50,-425),(425,-170,650),(-50,-775,-170)),3,0,45⟩
/-- Rotation entry 1515 in the panel certificates modulo 53. -/
noncomputable def e53x1515 : Entry := ⟨((425,-50,-670),(-170,-775,-50),(650,-170,425)),3,0,51⟩
/-- Rotation entry 1516 in the panel certificates modulo 53. -/
noncomputable def e53x1516 : Entry := ⟨((540,-180,-555),(-579,-72,-540),(-72,-771,180)),0,1,31⟩
/-- Rotation entry 1517 in the panel certificates modulo 53. -/
noncomputable def e53x1517 : Entry := ⟨((576,468,-285),(93,324,720),(540,-555,180)),0,1,34⟩
/-- Rotation entry 1518 in the panel certificates modulo 53. -/
noncomputable def e53x1518 : Entry := ⟨((660,180,-405),(432,-99,660),(-99,768,180)),0,1,53⟩
/-- Rotation entry 1519 in the panel certificates modulo 53. -/
noncomputable def e53x1519 : Entry := ⟨((180,555,-540),(660,180,405),(405,-540,-420)),0,0,36⟩
/-- Rotation entry 1520 in the panel certificates modulo 53. -/
noncomputable def e53x1520 : Entry := ⟨((590,505,170),(55,-310,730),(530,-530,-265)),3,0,24⟩
/-- Rotation entry 1521 in the panel certificates modulo 53. -/
noncomputable def e53x1521 : Entry := ⟨((336,-477,-540),(-252,-636,405),(675,0,420)),0,1,2⟩
/-- Rotation entry 1522 in the panel certificates modulo 53. -/
noncomputable def e53x1522 : Entry := ⟨((-648,336,-315),(-315,-720,-120),(336,-27,-720)),0,1,20⟩
/-- Rotation entry 1523 in the panel certificates modulo 53. -/
noncomputable def e53x1523 : Entry := ⟨((265,530,-530),(170,505,590),(730,-310,55)),3,0,12⟩
/-- Rotation entry 1524 in the panel certificates modulo 53. -/
noncomputable def e53x1524 : Entry := ⟨((265,-730,-170),(-530,-55,-590),(530,310,-505)),3,0,30⟩
/-- Rotation entry 1525 in the panel certificates modulo 53. -/
noncomputable def e53x1525 : Entry := ⟨((265,106,-742),(-530,583,-106),(530,530,265)),2,5,0⟩
/-- Rotation entry 1526 in the panel certificates modulo 53. -/
noncomputable def e53x1526 : Entry := ⟨((420,0,-675),(540,477,336),(-405,636,-252)),0,5,2⟩
/-- Rotation entry 1527 in the panel certificates modulo 53. -/
noncomputable def e53x1527 : Entry := ⟨((-420,0,-675),(-540,477,336),(405,636,-252)),0,5,3⟩
/-- Rotation entry 1528 in the panel certificates modulo 53. -/
noncomputable def e53x1528 : Entry := ⟨((720,-285,-180),(-180,-684,363),(-285,-288,-684)),0,5,20⟩
/-- Rotation entry 1529 in the panel certificates modulo 53. -/
noncomputable def e53x1529 : Entry := ⟨((120,-315,-720),(315,-648,336),(720,336,-27)),0,5,24⟩
/-- Rotation entry 1530 in the panel certificates modulo 53. -/
noncomputable def e53x1530 : Entry := ⟨((795,0,0),(0,741,288),(0,288,-741)),0,5,30⟩
/-- Rotation entry 1531 in the panel certificates modulo 53. -/
noncomputable def e53x1531 : Entry := ⟨((405,180,-660),(180,-768,-99),(-660,-99,-432)),0,5,34⟩
/-- Rotation entry 1532 in the panel certificates modulo 53. -/
noncomputable def e53x1532 : Entry := ⟨((-180,-72,-771),(-540,579,72),(555,540,-180)),0,5,50⟩
/-- Rotation entry 1533 in the panel certificates modulo 53. -/
noncomputable def e53x1533 : Entry := ⟨((610,-247,-446),(455,-50,650),(-230,-754,103)),3,5,5⟩
/-- Rotation entry 1534 in the panel certificates modulo 53. -/
noncomputable def e53x1534 : Entry := ⟨((-530,-265,-530),(-265,742,-106),(530,106,-583)),3,6,0⟩
/-- Rotation entry 1535 in the panel certificates modulo 53. -/
noncomputable def e53x1535 : Entry := ⟨((590,-55,-530),(170,-730,265),(505,310,530)),2,0,4⟩
/-- Rotation entry 1536 in the panel certificates modulo 53. -/
noncomputable def e53x1536 : Entry := ⟨((310,295,-670),(695,110,370),(230,-730,-215)),2,0,6⟩
/-- Rotation entry 1537 in the panel certificates modulo 53. -/
noncomputable def e53x1537 : Entry := ⟨((550,-455,350),(-350,-650,-295),(455,50,-650)),2,0,12⟩
/-- Rotation entry 1538 in the panel certificates modulo 53. -/
noncomputable def e53x1538 : Entry := ⟨((215,-730,-230),(-370,110,-695),(670,295,-310)),2,0,24⟩
/-- Rotation entry 1539 in the panel certificates modulo 53. -/
noncomputable def e53x1539 : Entry := ⟨((425,-670,-50),(170,50,775),(650,425,-170)),2,0,33⟩
/-- Rotation entry 1540 in the panel certificates modulo 53. -/
noncomputable def e53x1540 : Entry := ⟨((-55,-190,-770),(70,-770,185),(790,55,-70)),2,0,45⟩
/-- Rotation entry 1541 in the panel certificates modulo 53. -/
noncomputable def e53x1541 : Entry := ⟨((790,70,-55),(70,-185,770),(55,-770,-190)),2,0,46⟩
/-- Rotation entry 1542 in the panel certificates modulo 53. -/
noncomputable def e53x1542 : Entry := ⟨((720,120,315),(-120,-603,504),(315,-504,-528)),0,6,8⟩
/-- Rotation entry 1543 in the panel certificates modulo 53. -/
noncomputable def e53x1543 : Entry := ⟨((-180,204,-747),(120,765,180),(765,-72,-204)),0,6,17⟩
/-- Rotation entry 1544 in the panel certificates modulo 53. -/
noncomputable def e53x1544 : Entry := ⟨((420,-648,189),(405,420,540),(540,189,-552)),0,6,51⟩
/-- Rotation entry 1545 in the panel certificates modulo 53. -/
noncomputable def e53x1545 : Entry := ⟨((420,-189,-648),(-540,-552,-189),(405,-540,420)),0,6,53⟩
/-- Rotation entry 1546 in the panel certificates modulo 53. -/
noncomputable def e53x1546 : Entry := ⟨((-215,-446,-622),(-370,-505,490),(670,-422,71)),2,6,20⟩
/-- Rotation entry 1547 in the panel certificates modulo 53. -/
noncomputable def e53x1547 : Entry := ⟨((55,310,-730),(-790,86,-23),(-70,-727,-314)),2,6,25⟩
/-- Rotation entry 1548 in the panel certificates modulo 53. -/
noncomputable def e53x1548 : Entry := ⟨((170,425,-650),(-650,442,119),(425,506,442)),2,6,41⟩
/-- Rotation entry 1549 in the panel certificates modulo 53. -/
noncomputable def e53x1549 : Entry := ⟨((650,-313,334),(-295,-730,-110),(350,-34,-713)),2,6,43⟩
/-- Rotation entry 1550 in the panel certificates modulo 53. -/
noncomputable def e53x1550 : Entry := ⟨((530,-265,-530),(265,742,-106),(-530,106,-583)),2,6,0⟩
/-- Rotation entry 1551 in the panel certificates modulo 53. -/
noncomputable def e53x1551 : Entry := ⟨((-530,-265,-530),(-583,106,530),(106,-742,265)),3,1,0⟩
/-- Rotation entry 1552 in the panel certificates modulo 53. -/
noncomputable def e53x1552 : Entry := ⟨((-265,-106,-742),(-530,583,106),(530,530,-265)),1,6,0⟩
/-- Rotation entry 1553 in the panel certificates modulo 53. -/
noncomputable def e53x1553 : Entry := ⟨((265,-106,-742),(530,583,106),(-530,530,-265)),4,6,0⟩
/-- Rotation entry 1554 in the panel certificates modulo 53. -/
noncomputable def e53x1554 : Entry := ⟨((-265,106,-742),(530,583,-106),(-530,530,265)),3,5,0⟩
/-- Rotation entry 1555 in the panel certificates modulo 53. -/
noncomputable def e53x1555 : Entry := ⟨((-265,530,-530),(-170,505,590),(-730,-310,55)),2,0,5⟩
/-- Rotation entry 1556 in the panel certificates modulo 53. -/
noncomputable def e53x1556 : Entry := ⟨((-370,110,-695),(215,-730,-230),(-670,-295,310)),2,0,24⟩
/-- Rotation entry 1557 in the panel certificates modulo 53. -/
noncomputable def e53x1557 : Entry := ⟨((-730,-295,-110),(-230,310,695),(-215,670,-370)),2,0,40⟩
/-- Rotation entry 1558 in the panel certificates modulo 53. -/
noncomputable def e53x1558 : Entry := ⟨((-720,-285,-180),(180,-684,363),(285,-288,-684)),0,5,13⟩
/-- Rotation entry 1559 in the panel certificates modulo 53. -/
noncomputable def e53x1559 : Entry := ⟨((-120,-315,-720),(-315,-648,336),(-720,336,-27)),0,5,25⟩
/-- Rotation entry 1560 in the panel certificates modulo 53. -/
noncomputable def e53x1560 : Entry := ⟨((-795,0,0),(0,741,288),(0,288,-741)),0,5,30⟩
/-- Rotation entry 1561 in the panel certificates modulo 53. -/
noncomputable def e53x1561 : Entry := ⟨((-405,180,-660),(-180,-768,-99),(660,-99,-432)),0,5,35⟩
/-- Rotation entry 1562 in the panel certificates modulo 53. -/
noncomputable def e53x1562 : Entry := ⟨((180,-72,-771),(540,579,72),(-555,540,-180)),0,5,43⟩
/-- Rotation entry 1563 in the panel certificates modulo 53. -/
noncomputable def e53x1563 : Entry := ⟨((-610,-247,-446),(-455,-50,650),(230,-754,103)),2,5,12⟩
/-- Rotation entry 1564 in the panel certificates modulo 53. -/
noncomputable def e53x1564 : Entry := ⟨((-742,106,-265),(-265,-530,530),(-106,583,530)),3,4,0⟩
/-- Rotation entry 1565 in the panel certificates modulo 53. -/
noncomputable def e53x1565 : Entry := ⟨((-265,-730,-170),(530,-55,-590),(-530,310,-505)),2,0,30⟩
/-- Rotation entry 1566 in the panel certificates modulo 53. -/
noncomputable def e53x1566 : Entry := ⟨((-336,-477,-540),(252,-636,405),(-675,0,420)),0,4,3⟩
/-- Rotation entry 1567 in the panel certificates modulo 53. -/
noncomputable def e53x1567 : Entry := ⟨((648,336,-315),(315,-720,-120),(-336,-27,-720)),0,4,13⟩
/-- Rotation entry 1568 in the panel certificates modulo 53. -/
noncomputable def e53x1568 : Entry := ⟨((-576,468,-285),(-93,324,720),(-540,-555,180)),0,4,35⟩
/-- Rotation entry 1569 in the panel certificates modulo 53. -/
noncomputable def e53x1569 : Entry := ⟨((-590,505,170),(-55,-310,730),(-530,-530,-265)),2,0,25⟩
/-- Rotation entry 1570 in the panel certificates modulo 53. -/
noncomputable def e53x1570 : Entry := ⟨((-670,50,-425),(-425,-170,650),(50,-775,-170)),2,0,48⟩
/-- Rotation entry 1571 in the panel certificates modulo 53. -/
noncomputable def e53x1571 : Entry := ⟨((-742,-265,106),(265,-530,530),(-106,530,583)),2,3,0⟩
/-- Rotation entry 1572 in the panel certificates modulo 53. -/
noncomputable def e53x1572 : Entry := ⟨((-583,-530,-106),(106,-265,742),(-530,530,265)),3,3,0⟩
/-- Rotation entry 1573 in the panel certificates modulo 53. -/
noncomputable def e53x1573 : Entry := ⟨((-425,-50,-670),(170,-775,-50),(-650,-170,425)),2,0,54⟩
/-- Rotation entry 1574 in the panel certificates modulo 53. -/
noncomputable def e53x1574 : Entry := ⟨((-540,-180,-555),(579,-72,-540),(72,-771,180)),0,4,38⟩
/-- Rotation entry 1575 in the panel certificates modulo 53. -/
noncomputable def e53x1575 : Entry := ⟨((-660,180,-405),(-432,-99,660),(99,768,180)),0,4,52⟩
/-- Rotation entry 1576 in the panel certificates modulo 53. -/
noncomputable def e53x1576 : Entry := ⟨((530,-265,-530),(583,106,530),(-106,-742,265)),2,4,0⟩
/-- Rotation entry 1577 in the panel certificates modulo 53. -/
noncomputable def e53x1577 : Entry := ⟨((-590,-55,-530),(-170,-730,265),(-505,310,530)),3,0,1⟩
/-- Rotation entry 1578 in the panel certificates modulo 53. -/
noncomputable def e53x1578 : Entry := ⟨((-550,-455,350),(350,-650,-295),(-455,50,-650)),3,0,5⟩
/-- Rotation entry 1579 in the panel certificates modulo 53. -/
noncomputable def e53x1579 : Entry := ⟨((-215,-730,-230),(370,110,-695),(-670,295,-310)),3,0,25⟩
/-- Rotation entry 1580 in the panel certificates modulo 53. -/
noncomputable def e53x1580 : Entry := ⟨((-425,-670,-50),(-170,50,775),(-650,425,-170)),3,0,36⟩
/-- Rotation entry 1581 in the panel certificates modulo 53. -/
noncomputable def e53x1581 : Entry := ⟨((-790,70,-55),(-70,-185,770),(-55,-770,-190)),3,0,47⟩
/-- Rotation entry 1582 in the panel certificates modulo 53. -/
noncomputable def e53x1582 : Entry := ⟨((55,-190,-770),(-70,-770,185),(-790,55,-70)),3,0,48⟩
/-- Rotation entry 1583 in the panel certificates modulo 53. -/
noncomputable def e53x1583 : Entry := ⟨((-720,120,315),(120,-603,504),(-315,-504,-528)),0,6,9⟩
/-- Rotation entry 1584 in the panel certificates modulo 53. -/
noncomputable def e53x1584 : Entry := ⟨((180,204,-747),(-120,765,180),(-765,-72,-204)),0,6,16⟩
/-- Rotation entry 1585 in the panel certificates modulo 53. -/
noncomputable def e53x1585 : Entry := ⟨((-420,-189,-648),(540,-552,-189),(-405,-540,420)),0,6,52⟩
/-- Rotation entry 1586 in the panel certificates modulo 53. -/
noncomputable def e53x1586 : Entry := ⟨((-420,-648,189),(-405,420,540),(-540,189,-552)),0,6,54⟩
/-- Rotation entry 1587 in the panel certificates modulo 53. -/
noncomputable def e53x1587 : Entry := ⟨((215,-446,-622),(370,-505,490),(-670,-422,71)),3,6,13⟩
/-- Rotation entry 1588 in the panel certificates modulo 53. -/
noncomputable def e53x1588 : Entry := ⟨((-55,310,-730),(790,86,-23),(70,-727,-314)),3,6,24⟩
/-- Rotation entry 1589 in the panel certificates modulo 53. -/
noncomputable def e53x1589 : Entry := ⟨((-170,425,-650),(650,442,119),(-425,506,442)),3,6,40⟩
/-- Rotation entry 1590 in the panel certificates modulo 53. -/
noncomputable def e53x1590 : Entry := ⟨((-650,-313,334),(295,-730,-110),(-350,-34,-713)),3,6,50⟩
/-- Rotation entry 1591 in the panel certificates modulo 53. -/
noncomputable def e53x1591 : Entry := ⟨((505,170,-590),(-530,-265,-530),(-310,730,-55)),3,0,20⟩
/-- Rotation entry 1592 in the panel certificates modulo 53. -/
noncomputable def e53x1592 : Entry := ⟨((285,288,-684),(-720,285,-180),(-180,-684,-363)),0,6,19⟩
/-- Rotation entry 1593 in the panel certificates modulo 53. -/
noncomputable def e53x1593 : Entry := ⟨((720,324,93),(180,-555,540),(285,-468,-576)),0,6,33⟩
/-- Rotation entry 1594 in the panel certificates modulo 53. -/
noncomputable def e53x1594 : Entry := ⟨((505,-590,170),(-530,-530,-265),(-310,-55,730)),2,0,18⟩
/-- Rotation entry 1595 in the panel certificates modulo 53. -/
noncomputable def e53x1595 : Entry := ⟨((285,-684,288),(-720,-180,285),(-180,-363,-684)),0,5,16⟩
/-- Rotation entry 1596 in the panel certificates modulo 53. -/
noncomputable def e53x1596 : Entry := ⟨((-505,170,-590),(530,-265,-530),(310,730,-55)),2,0,13⟩
/-- Rotation entry 1597 in the panel certificates modulo 53. -/
noncomputable def e53x1597 : Entry := ⟨((-285,288,-684),(720,285,-180),(180,-684,-363)),0,6,14⟩
/-- Rotation entry 1598 in the panel certificates modulo 53. -/
noncomputable def e53x1598 : Entry := ⟨((-720,324,93),(-180,-555,540),(-285,-468,-576)),0,6,36⟩
/-- Rotation entry 1599 in the panel certificates modulo 53. -/
noncomputable def e53x1599 : Entry := ⟨((-505,-590,170),(530,-530,-265),(310,-55,730)),3,0,15⟩
/-- Rotation entry 1600 in the panel certificates modulo 53. -/
noncomputable def e53x1600 : Entry := ⟨((-285,-684,288),(720,-180,285),(180,-363,-684)),0,5,17⟩
/-- Rotation entry 1601 in the panel certificates modulo 53. -/
noncomputable def e53x1601 : Entry := ⟨((-120,720,-315),(-765,-180,-120),(-180,285,720)),0,0,28⟩
/-- Rotation entry 1602 in the panel certificates modulo 53. -/
noncomputable def e53x1602 : Entry := ⟨((530,530,-265),(-55,-310,-730),(590,-505,170)),1,0,26⟩
/-- Rotation entry 1603 in the panel certificates modulo 53. -/
noncomputable def e53x1603 : Entry := ⟨((-370,665,230),(-505,-70,-610),(490,430,-455)),1,0,41⟩
/-- Rotation entry 1604 in the panel certificates modulo 53. -/
noncomputable def e53x1604 : Entry := ⟨((190,55,770),(-55,-790,70),(770,-70,-185)),2,0,34⟩
/-- Rotation entry 1605 in the panel certificates modulo 53. -/
noncomputable def e53x1605 : Entry := ⟨((-230,370,665),(-455,490,-430),(610,505,-70)),2,0,51⟩
/-- Rotation entry 1606 in the panel certificates modulo 53. -/
noncomputable def e53x1606 : Entry := ⟨((180,555,-540),(771,-180,72),(72,540,579)),0,3,36⟩
/-- Rotation entry 1607 in the panel certificates modulo 53. -/
noncomputable def e53x1607 : Entry := ⟨((552,540,189),(-189,420,-648),(540,-405,-420)),0,3,46⟩
/-- Rotation entry 1608 in the panel certificates modulo 53. -/
noncomputable def e53x1608 : Entry := ⟨((540,-93,576),(180,-720,-285),(-555,-324,468)),0,5,26⟩
/-- Rotation entry 1609 in the panel certificates modulo 53. -/
noncomputable def e53x1609 : Entry := ⟨((405,540,420),(420,189,-648),(-540,552,-189)),0,5,33⟩
/-- Rotation entry 1610 in the panel certificates modulo 53. -/
noncomputable def e53x1610 : Entry := ⟨((-180,768,99),(-660,-99,-432),(405,180,-660)),0,5,34⟩
/-- Rotation entry 1611 in the panel certificates modulo 53. -/
noncomputable def e53x1611 : Entry := ⟨((-405,540,420),(-420,189,-648),(540,552,-189)),0,5,36⟩
/-- Rotation entry 1612 in the panel certificates modulo 53. -/
noncomputable def e53x1612 : Entry := ⟨((0,477,636),(-675,-336,252),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 1613 in the panel certificates modulo 53. -/
noncomputable def e53x1613 : Entry := ⟨((720,315,-120),(315,-528,504),(-120,504,603)),0,6,12⟩
/-- Rotation entry 1614 in the panel certificates modulo 53. -/
noncomputable def e53x1614 : Entry := ⟨((405,540,420),(420,189,-648),(540,-552,189)),0,5,33⟩
/-- Rotation entry 1615 in the panel certificates modulo 53. -/
noncomputable def e53x1615 : Entry := ⟨((741,0,288),(-288,0,741),(0,795,0)),0,2,3⟩
/-- Rotation entry 1616 in the panel certificates modulo 53. -/
noncomputable def e53x1616 : Entry := ⟨((-741,0,288),(288,0,741),(0,795,0)),0,3,2⟩
/-- Rotation entry 1617 in the panel certificates modulo 53. -/
noncomputable def e53x1617 : Entry := ⟨((-190,55,770),(55,-790,70),(-770,-70,-185)),3,0,35⟩
/-- Rotation entry 1618 in the panel certificates modulo 53. -/
noncomputable def e53x1618 : Entry := ⟨((-552,540,189),(189,420,-648),(-540,-405,-420)),0,2,47⟩
/-- Rotation entry 1619 in the panel certificates modulo 53. -/
noncomputable def e53x1619 : Entry := ⟨((-405,540,420),(-420,189,-648),(-540,-552,189)),0,5,36⟩
/-- Rotation entry 1620 in the panel certificates modulo 53. -/
noncomputable def e53x1620 : Entry := ⟨((120,720,-315),(765,-180,-120),(180,285,720)),0,0,21⟩
/-- Rotation entry 1621 in the panel certificates modulo 53. -/
noncomputable def e53x1621 : Entry := ⟨((230,370,665),(455,490,-430),(-610,505,-70)),3,0,54⟩
/-- Rotation entry 1622 in the panel certificates modulo 53. -/
noncomputable def e53x1622 : Entry := ⟨((-530,530,-265),(55,-310,-730),(-590,-505,170)),4,0,23⟩
/-- Rotation entry 1623 in the panel certificates modulo 53. -/
noncomputable def e53x1623 : Entry := ⟨((370,665,230),(505,-70,-610),(-490,430,-455)),4,0,40⟩
/-- Rotation entry 1624 in the panel certificates modulo 53. -/
noncomputable def e53x1624 : Entry := ⟨((-180,555,-540),(-771,-180,72),(-72,540,579)),0,2,33⟩
/-- Rotation entry 1625 in the panel certificates modulo 53. -/
noncomputable def e53x1625 : Entry := ⟨((-540,-93,576),(-180,-720,-285),(555,-324,468)),0,5,23⟩
/-- Rotation entry 1626 in the panel certificates modulo 53. -/
noncomputable def e53x1626 : Entry := ⟨((180,768,99),(660,-99,-432),(-405,180,-660)),0,5,35⟩
/-- Rotation entry 1627 in the panel certificates modulo 53. -/
noncomputable def e53x1627 : Entry := ⟨((0,477,636),(675,-336,252),(420,540,-405)),0,5,40⟩
/-- Rotation entry 1628 in the panel certificates modulo 53. -/
noncomputable def e53x1628 : Entry := ⟨((-720,315,-120),(-315,-528,504),(120,504,603)),0,6,5⟩
/-- Rotation entry 1629 in the panel certificates modulo 53. -/
noncomputable def e53x1629 : Entry := ⟨((-265,-530,530),(-742,106,-265),(106,-583,-530)),3,4,0⟩
/-- Rotation entry 1630 in the panel certificates modulo 53. -/
noncomputable def e53x1630 : Entry := ⟨((-170,-425,650),(-775,50,-170),(50,-670,-425)),2,0,41⟩
/-- Rotation entry 1631 in the panel certificates modulo 53. -/
noncomputable def e53x1631 : Entry := ⟨((120,-315,720),(603,504,120),(504,-528,-315)),0,1,23⟩
/-- Rotation entry 1632 in the panel certificates modulo 53. -/
noncomputable def e53x1632 : Entry := ⟨((0,-675,-420),(-636,252,-405),(477,336,-540)),0,1,29⟩
/-- Rotation entry 1633 in the panel certificates modulo 53. -/
noncomputable def e53x1633 : Entry := ⟨((324,-93,-720),(555,540,180),(468,-576,285)),0,1,48⟩
/-- Rotation entry 1634 in the panel certificates modulo 53. -/
noncomputable def e53x1634 : Entry := ⟨((189,-420,-648),(-540,405,-420),(-552,-540,189)),0,2,49⟩
/-- Rotation entry 1635 in the panel certificates modulo 53. -/
noncomputable def e53x1635 : Entry := ⟨((180,-405,-660),(768,180,99),(99,-660,432)),0,2,50⟩
/-- Rotation entry 1636 in the panel certificates modulo 53. -/
noncomputable def e53x1636 : Entry := ⟨((775,-170,50),(-50,-425,-670),(-170,-650,425)),2,0,31⟩
/-- Rotation entry 1637 in the panel certificates modulo 53. -/
noncomputable def e53x1637 : Entry := ⟨((770,-190,55),(-70,-55,790),(-185,-770,-70)),2,0,37⟩
/-- Rotation entry 1638 in the panel certificates modulo 53. -/
noncomputable def e53x1638 : Entry := ⟨((675,-420,0),(336,540,-477),(-252,-405,-636)),0,2,4⟩
/-- Rotation entry 1639 in the panel certificates modulo 53. -/
noncomputable def e53x1639 : Entry := ⟨((336,-315,648),(720,120,-315),(-27,-720,-336)),0,2,7⟩
/-- Rotation entry 1640 in the panel certificates modulo 53. -/
noncomputable def e53x1640 : Entry := ⟨((315,-648,-336),(720,336,27),(-120,315,-720)),0,6,23⟩
/-- Rotation entry 1641 in the panel certificates modulo 53. -/
noncomputable def e53x1641 : Entry := ⟨((540,-552,-189),(405,540,-420),(-420,-189,-648)),0,6,52⟩
/-- Rotation entry 1642 in the panel certificates modulo 53. -/
noncomputable def e53x1642 : Entry := ⟨((697,-350,-154),(350,455,550),(-154,-550,553)),2,2,26⟩
/-- Rotation entry 1643 in the panel certificates modulo 53. -/
noncomputable def e53x1643 : Entry := ⟨((-770,-190,55),(70,-55,790),(185,-770,-70)),3,0,32⟩
/-- Rotation entry 1644 in the panel certificates modulo 53. -/
noncomputable def e53x1644 : Entry := ⟨((-775,-170,50),(50,-425,-670),(170,-650,425)),3,0,38⟩
/-- Rotation entry 1645 in the panel certificates modulo 53. -/
noncomputable def e53x1645 : Entry := ⟨((-675,-420,0),(-336,540,-477),(252,-405,-636)),0,3,1⟩
/-- Rotation entry 1646 in the panel certificates modulo 53. -/
noncomputable def e53x1646 : Entry := ⟨((-336,-315,648),(-720,120,-315),(27,-720,-336)),0,3,10⟩
/-- Rotation entry 1647 in the panel certificates modulo 53. -/
noncomputable def e53x1647 : Entry := ⟨((-189,-420,-648),(540,405,-420),(552,-540,189)),0,3,44⟩
/-- Rotation entry 1648 in the panel certificates modulo 53. -/
noncomputable def e53x1648 : Entry := ⟨((-315,-648,-336),(-720,336,27),(120,315,-720)),0,6,26⟩
/-- Rotation entry 1649 in the panel certificates modulo 53. -/
noncomputable def e53x1649 : Entry := ⟨((-540,-552,-189),(-405,540,-420),(420,-189,-648)),0,6,53⟩
/-- Rotation entry 1650 in the panel certificates modulo 53. -/
noncomputable def e53x1650 : Entry := ⟨((-697,-350,-154),(-350,455,550),(154,-550,553)),3,3,23⟩
/-- Rotation entry 1651 in the panel certificates modulo 53. -/
noncomputable def e53x1651 : Entry := ⟨((265,-530,530),(742,106,-265),(-106,-583,-530)),2,1,0⟩
/-- Rotation entry 1652 in the panel certificates modulo 53. -/
noncomputable def e53x1652 : Entry := ⟨((170,-425,650),(775,50,-170),(-50,-670,-425)),3,0,40⟩
/-- Rotation entry 1653 in the panel certificates modulo 53. -/
noncomputable def e53x1653 : Entry := ⟨((0,-420,675),(477,-540,-336),(-636,-405,-252)),0,3,29⟩
/-- Rotation entry 1654 in the panel certificates modulo 53. -/
noncomputable def e53x1654 : Entry := ⟨((-180,-405,-660),(-768,180,99),(-99,-660,432)),0,3,43⟩
/-- Rotation entry 1655 in the panel certificates modulo 53. -/
noncomputable def e53x1655 : Entry := ⟨((-120,-315,720),(-603,504,120),(-504,-528,-315)),0,4,26⟩
/-- Rotation entry 1656 in the panel certificates modulo 53. -/
noncomputable def e53x1656 : Entry := ⟨((-324,-93,-720),(-555,540,180),(-468,-576,285)),0,4,45⟩
/-- Rotation entry 1657 in the panel certificates modulo 53. -/
noncomputable def e53x1657 : Entry := ⟨((530,-265,530),(-55,-730,-310),(590,170,-505)),1,0,28⟩
/-- Rotation entry 1658 in the panel certificates modulo 53. -/
noncomputable def e53x1658 : Entry := ⟨((-370,230,665),(-505,-610,-70),(490,-455,430)),1,0,38⟩
/-- Rotation entry 1659 in the panel certificates modulo 53. -/
noncomputable def e53x1659 : Entry := ⟨((-230,665,370),(-455,-430,490),(610,-70,505)),3,0,33⟩
/-- Rotation entry 1660 in the panel certificates modulo 53. -/
noncomputable def e53x1660 : Entry := ⟨((190,770,55),(-55,70,-790),(770,-185,-70)),3,0,39⟩
/-- Rotation entry 1661 in the panel certificates modulo 53. -/
noncomputable def e53x1661 : Entry := ⟨((552,189,540),(-189,-648,420),(-540,420,405)),0,4,48⟩
/-- Rotation entry 1662 in the panel certificates modulo 53. -/
noncomputable def e53x1662 : Entry := ⟨((72,579,540),(-771,-72,180),(-180,540,-555)),0,4,54⟩
/-- Rotation entry 1663 in the panel certificates modulo 53. -/
noncomputable def e53x1663 : Entry := ⟨((540,477,336),(420,0,-675),(405,-636,252)),0,5,2⟩
/-- Rotation entry 1664 in the panel certificates modulo 53. -/
noncomputable def e53x1664 : Entry := ⟨((-120,-504,603),(-720,315,120),(315,528,504)),0,5,6⟩
/-- Rotation entry 1665 in the panel certificates modulo 53. -/
noncomputable def e53x1665 : Entry := ⟨((720,-120,315),(315,504,-528),(-120,603,504)),0,5,10⟩
/-- Rotation entry 1666 in the panel certificates modulo 53. -/
noncomputable def e53x1666 : Entry := ⟨((555,180,540),(-540,-72,579),(180,-771,72)),0,5,46⟩
/-- Rotation entry 1667 in the panel certificates modulo 53. -/
noncomputable def e53x1667 : Entry := ⟨((285,576,468),(-180,540,-555),(720,-93,-324)),0,5,54⟩
/-- Rotation entry 1668 in the panel certificates modulo 53. -/
noncomputable def e53x1668 : Entry := ⟨((120,-603,504),(-720,120,315),(315,504,528)),0,6,9⟩
/-- Rotation entry 1669 in the panel certificates modulo 53. -/
noncomputable def e53x1669 : Entry := ⟨((540,576,-93),(180,-285,-720),(-555,468,-324)),0,6,28⟩
/-- Rotation entry 1670 in the panel certificates modulo 53. -/
noncomputable def e53x1670 : Entry := ⟨((0,636,477),(-675,252,-336),(-420,-405,540)),0,6,38⟩
/-- Rotation entry 1671 in the panel certificates modulo 53. -/
noncomputable def e53x1671 : Entry := ⟨((-180,99,768),(-660,-432,-99),(405,-660,180)),0,6,39⟩
/-- Rotation entry 1672 in the panel certificates modulo 53. -/
noncomputable def e53x1672 : Entry := ⟨((405,420,540),(420,-648,189),(-540,-189,552)),0,6,51⟩
/-- Rotation entry 1673 in the panel certificates modulo 53. -/
noncomputable def e53x1673 : Entry := ⟨((552,189,540),(-189,-648,420),(540,-420,-405)),0,4,48⟩
/-- Rotation entry 1674 in the panel certificates modulo 53. -/
noncomputable def e53x1674 : Entry := ⟨((741,288,0),(-288,741,0),(0,0,795)),0,1,4⟩
/-- Rotation entry 1675 in the panel certificates modulo 53. -/
noncomputable def e53x1675 : Entry := ⟨((-741,288,0),(288,741,0),(0,0,795)),0,4,1⟩
/-- Rotation entry 1676 in the panel certificates modulo 53. -/
noncomputable def e53x1676 : Entry := ⟨((-190,770,55),(55,70,-790),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 1677 in the panel certificates modulo 53. -/
noncomputable def e53x1677 : Entry := ⟨((-552,189,540),(189,-648,420),(-540,-420,-405)),0,1,45⟩
/-- Rotation entry 1678 in the panel certificates modulo 53. -/
noncomputable def e53x1678 : Entry := ⟨((230,665,370),(455,-430,490),(-610,-70,505)),2,0,36⟩
/-- Rotation entry 1679 in the panel certificates modulo 53. -/
noncomputable def e53x1679 : Entry := ⟨((-530,-265,530),(55,-730,-310),(-590,170,-505)),4,0,21⟩
/-- Rotation entry 1680 in the panel certificates modulo 53. -/
noncomputable def e53x1680 : Entry := ⟨((370,230,665),(505,-610,-70),(-490,-455,430)),4,0,31⟩
/-- Rotation entry 1681 in the panel certificates modulo 53. -/
noncomputable def e53x1681 : Entry := ⟨((-552,189,540),(189,-648,420),(540,420,405)),0,1,45⟩
/-- Rotation entry 1682 in the panel certificates modulo 53. -/
noncomputable def e53x1682 : Entry := ⟨((-72,579,540),(771,-72,180),(180,540,-555)),0,1,51⟩
/-- Rotation entry 1683 in the panel certificates modulo 53. -/
noncomputable def e53x1683 : Entry := ⟨((-540,477,336),(-420,0,-675),(-405,-636,252)),0,5,3⟩
/-- Rotation entry 1684 in the panel certificates modulo 53. -/
noncomputable def e53x1684 : Entry := ⟨((-720,-120,315),(-315,504,-528),(120,603,504)),0,5,7⟩
/-- Rotation entry 1685 in the panel certificates modulo 53. -/
noncomputable def e53x1685 : Entry := ⟨((120,-504,603),(720,315,120),(-315,528,504)),0,5,11⟩
/-- Rotation entry 1686 in the panel certificates modulo 53. -/
noncomputable def e53x1686 : Entry := ⟨((-555,180,540),(540,-72,579),(-180,-771,72)),0,5,47⟩
/-- Rotation entry 1687 in the panel certificates modulo 53. -/
noncomputable def e53x1687 : Entry := ⟨((-285,576,468),(180,540,-555),(-720,-93,-324)),0,5,51⟩
/-- Rotation entry 1688 in the panel certificates modulo 53. -/
noncomputable def e53x1688 : Entry := ⟨((-120,-603,504),(720,120,315),(-315,504,528)),0,6,8⟩
/-- Rotation entry 1689 in the panel certificates modulo 53. -/
noncomputable def e53x1689 : Entry := ⟨((-540,576,-93),(-180,-285,-720),(555,468,-324)),0,6,21⟩
/-- Rotation entry 1690 in the panel certificates modulo 53. -/
noncomputable def e53x1690 : Entry := ⟨((0,636,477),(675,252,-336),(420,-405,540)),0,6,31⟩
/-- Rotation entry 1691 in the panel certificates modulo 53. -/
noncomputable def e53x1691 : Entry := ⟨((180,99,768),(660,-432,-99),(-405,-660,180)),0,6,42⟩
/-- Rotation entry 1692 in the panel certificates modulo 53. -/
noncomputable def e53x1692 : Entry := ⟨((-405,420,540),(-420,-648,189),(540,-189,552)),0,6,54⟩
/-- Rotation entry 1693 in the panel certificates modulo 53. -/
noncomputable def e53x1693 : Entry := ⟨((-265,530,-530),(-742,-265,106),(106,-530,-583)),2,3,0⟩
/-- Rotation entry 1694 in the panel certificates modulo 53. -/
noncomputable def e53x1694 : Entry := ⟨((50,-425,-670),(-775,-170,50),(-170,650,-425)),3,0,38⟩
/-- Rotation entry 1695 in the panel certificates modulo 53. -/
noncomputable def e53x1695 : Entry := ⟨((0,675,-420),(-477,-336,-540),(636,-252,-405)),0,1,30⟩
/-- Rotation entry 1696 in the panel certificates modulo 53. -/
noncomputable def e53x1696 : Entry := ⟨((189,-648,-420),(-540,-420,405),(-552,189,-540)),0,1,43⟩
/-- Rotation entry 1697 in the panel certificates modulo 53. -/
noncomputable def e53x1697 : Entry := ⟨((180,-660,-405),(768,99,180),(99,432,-660)),0,1,44⟩
/-- Rotation entry 1698 in the panel certificates modulo 53. -/
noncomputable def e53x1698 : Entry := ⟨((504,-315,-528),(-120,-720,315),(603,120,504)),0,2,21⟩
/-- Rotation entry 1699 in the panel certificates modulo 53. -/
noncomputable def e53x1699 : Entry := ⟨((324,-720,-93),(555,180,540),(468,285,-576)),0,2,46⟩
/-- Rotation entry 1700 in the panel certificates modulo 53. -/
noncomputable def e53x1700 : Entry := ⟨((775,50,-170),(-50,-670,-425),(-170,425,-650)),3,0,40⟩
/-- Rotation entry 1701 in the panel certificates modulo 53. -/
noncomputable def e53x1701 : Entry := ⟨((770,55,-190),(-70,790,-55),(-185,-70,-770)),3,0,52⟩
/-- Rotation entry 1702 in the panel certificates modulo 53. -/
noncomputable def e53x1702 : Entry := ⟨((675,0,-420),(336,-477,540),(-252,-636,-405)),0,1,3⟩
/-- Rotation entry 1703 in the panel certificates modulo 53. -/
noncomputable def e53x1703 : Entry := ⟨((336,648,-315),(720,-315,120),(-27,-336,-720)),0,1,5⟩
/-- Rotation entry 1704 in the panel certificates modulo 53. -/
noncomputable def e53x1704 : Entry := ⟨((315,-336,-648),(720,27,336),(-120,-720,315)),0,5,21⟩
/-- Rotation entry 1705 in the panel certificates modulo 53. -/
noncomputable def e53x1705 : Entry := ⟨((540,-189,-552),(405,-420,540),(-420,-648,-189)),0,5,37⟩
/-- Rotation entry 1706 in the panel certificates modulo 53. -/
noncomputable def e53x1706 : Entry := ⟨((697,-154,-350),(350,550,455),(-154,553,-550)),3,1,28⟩
/-- Rotation entry 1707 in the panel certificates modulo 53. -/
noncomputable def e53x1707 : Entry := ⟨((-775,50,-170),(50,-670,-425),(170,425,-650)),2,0,41⟩
/-- Rotation entry 1708 in the panel certificates modulo 53. -/
noncomputable def e53x1708 : Entry := ⟨((-770,55,-190),(70,790,-55),(185,-70,-770)),2,0,53⟩
/-- Rotation entry 1709 in the panel certificates modulo 53. -/
noncomputable def e53x1709 : Entry := ⟨((-675,0,-420),(-336,-477,540),(252,-636,-405)),0,4,2⟩
/-- Rotation entry 1710 in the panel certificates modulo 53. -/
noncomputable def e53x1710 : Entry := ⟨((-336,648,-315),(-720,-315,120),(27,-336,-720)),0,4,12⟩
/-- Rotation entry 1711 in the panel certificates modulo 53. -/
noncomputable def e53x1711 : Entry := ⟨((-189,-648,-420),(540,-420,405),(552,189,-540)),0,4,50⟩
/-- Rotation entry 1712 in the panel certificates modulo 53. -/
noncomputable def e53x1712 : Entry := ⟨((-315,-336,-648),(-720,27,336),(120,-720,315)),0,5,28⟩
/-- Rotation entry 1713 in the panel certificates modulo 53. -/
noncomputable def e53x1713 : Entry := ⟨((-540,-189,-552),(-405,-420,540),(420,-648,-189)),0,5,32⟩
/-- Rotation entry 1714 in the panel certificates modulo 53. -/
noncomputable def e53x1714 : Entry := ⟨((-697,-154,-350),(-350,550,455),(154,553,-550)),2,4,21⟩
/-- Rotation entry 1715 in the panel certificates modulo 53. -/
noncomputable def e53x1715 : Entry := ⟨((265,530,-530),(742,-265,106),(-106,-530,-583)),3,2,0⟩
/-- Rotation entry 1716 in the panel certificates modulo 53. -/
noncomputable def e53x1716 : Entry := ⟨((-50,-425,-670),(775,-170,50),(170,650,-425)),2,0,31⟩
/-- Rotation entry 1717 in the panel certificates modulo 53. -/
noncomputable def e53x1717 : Entry := ⟨((-504,-315,-528),(120,-720,315),(-603,120,504)),0,3,28⟩
/-- Rotation entry 1718 in the panel certificates modulo 53. -/
noncomputable def e53x1718 : Entry := ⟨((0,-420,-675),(636,-405,252),(-477,-540,336)),0,3,30⟩
/-- Rotation entry 1719 in the panel certificates modulo 53. -/
noncomputable def e53x1719 : Entry := ⟨((-324,-720,-93),(-555,180,540),(-468,285,-576)),0,3,47⟩
/-- Rotation entry 1720 in the panel certificates modulo 53. -/
noncomputable def e53x1720 : Entry := ⟨((-180,-660,-405),(-768,99,180),(-99,432,-660)),0,4,49⟩
/-- Rotation entry 1721 in the panel certificates modulo 53. -/
noncomputable def e53x1721 : Entry := ⟨((795,0,0),(0,0,-795),(0,-795,0)),0,0,0⟩
/-- Rotation entry 1722 in the panel certificates modulo 53. -/
noncomputable def e53x1722 : Entry := ⟨((530,530,-265),(265,-530,-530),(530,-265,530)),1,0,0⟩
/-- Rotation entry 1723 in the panel certificates modulo 53. -/
noncomputable def e53x1723 : Entry := ⟨((265,-530,530),(-530,265,530),(530,530,265)),2,0,0⟩
/-- Rotation entry 1724 in the panel certificates modulo 53. -/
noncomputable def e53x1724 : Entry := ⟨((636,-477,0),(0,0,795),(-477,-636,0)),0,1,0⟩
/-- Rotation entry 1725 in the panel certificates modulo 53. -/
noncomputable def e53x1725 : Entry := ⟨((477,0,636),(0,795,0),(636,0,-477)),0,2,0⟩
/-- Rotation entry 1726 in the panel certificates modulo 53. -/
noncomputable def e53x1726 : Entry := ⟨((636,0,477),(-477,0,636),(0,-795,0)),0,3,0⟩
/-- Rotation entry 1727 in the panel certificates modulo 53. -/
noncomputable def e53x1727 : Entry := ⟨((477,-636,0),(-636,-477,0),(0,0,795)),0,4,0⟩
/-- Rotation entry 1728 in the panel certificates modulo 53. -/
noncomputable def e53x1728 : Entry := ⟨((0,-477,-636),(0,636,-477),(795,0,0)),0,5,0⟩
/-- Rotation entry 1729 in the panel certificates modulo 53. -/
noncomputable def e53x1729 : Entry := ⟨((530,-530,265),(-265,106,742),(530,583,106)),4,6,0⟩
/-- Rotation entry 1730 in the panel certificates modulo 53. -/
noncomputable def e53x1730 : Entry := ⟨((420,0,-675),(0,-795,0),(675,0,420)),0,0,2⟩
/-- Rotation entry 1731 in the panel certificates modulo 53. -/
noncomputable def e53x1731 : Entry := ⟨((675,0,-420),(0,795,0),(-420,0,-675)),0,0,3⟩
/-- Rotation entry 1732 in the panel certificates modulo 53. -/
noncomputable def e53x1732 : Entry := ⟨((720,-315,-120),(-285,-720,180),(-180,-120,-765)),0,0,6⟩
/-- Rotation entry 1733 in the panel certificates modulo 53. -/
noncomputable def e53x1733 : Entry := ⟨((285,180,-720),(-180,765,120),(720,120,315)),0,0,8⟩
/-- Rotation entry 1734 in the panel certificates modulo 53. -/
noncomputable def e53x1734 : Entry := ⟨((720,-120,-315),(180,765,120),(-285,180,-720)),0,0,9⟩
/-- Rotation entry 1735 in the panel certificates modulo 53. -/
noncomputable def e53x1735 : Entry := ⟨((285,-180,-720),(180,765,-120),(720,-120,315)),0,0,10⟩
/-- Rotation entry 1736 in the panel certificates modulo 53. -/
noncomputable def e53x1736 : Entry := ⟨((180,-120,765),(-285,720,180),(720,315,-120)),0,0,12⟩
/-- Rotation entry 1737 in the panel certificates modulo 53. -/
noncomputable def e53x1737 : Entry := ⟨((720,285,180),(120,180,-765),(315,-720,-120)),0,0,13⟩
/-- Rotation entry 1738 in the panel certificates modulo 53. -/
noncomputable def e53x1738 : Entry := ⟨((315,-120,-720),(-720,-180,-285),(120,-765,180)),0,0,15⟩
/-- Rotation entry 1739 in the panel certificates modulo 53. -/
noncomputable def e53x1739 : Entry := ⟨((720,180,-285),(-120,765,180),(315,-120,720)),0,0,16⟩
/-- Rotation entry 1740 in the panel certificates modulo 53. -/
noncomputable def e53x1740 : Entry := ⟨((315,120,-720),(-120,-765,-180),(720,-180,285)),0,0,17⟩
/-- Rotation entry 1741 in the panel certificates modulo 53. -/
noncomputable def e53x1741 : Entry := ⟨((720,-285,180),(-315,-720,120),(-120,180,765)),0,0,19⟩
/-- Rotation entry 1742 in the panel certificates modulo 53. -/
noncomputable def e53x1742 : Entry := ⟨((120,-180,765),(-315,-720,-120),(720,-285,-180)),0,0,20⟩
/-- Rotation entry 1743 in the panel certificates modulo 53. -/
noncomputable def e53x1743 : Entry := ⟨((765,-180,-120),(-180,-285,-720),(-120,-720,315)),0,0,21⟩
/-- Rotation entry 1744 in the panel certificates modulo 53. -/
noncomputable def e53x1744 : Entry := ⟨((180,-720,-285),(120,315,-720),(765,120,180)),0,0,26⟩
/-- Rotation entry 1745 in the panel certificates modulo 53. -/
noncomputable def e53x1745 : Entry := ⟨((765,180,-120),(-120,720,315),(180,-285,720)),0,0,27⟩
/-- Rotation entry 1746 in the panel certificates modulo 53. -/
noncomputable def e53x1746 : Entry := ⟨((765,180,120),(-180,285,720),(120,-720,315)),0,0,28⟩
/-- Rotation entry 1747 in the panel certificates modulo 53. -/
noncomputable def e53x1747 : Entry := ⟨((795,0,0),(0,420,-675),(0,675,420)),0,0,29⟩
/-- Rotation entry 1748 in the panel certificates modulo 53. -/
noncomputable def e53x1748 : Entry := ⟨((0,-675,420),(0,-420,-675),(795,0,0)),0,0,30⟩
/-- Rotation entry 1749 in the panel certificates modulo 53. -/
noncomputable def e53x1749 : Entry := ⟨((420,-405,540),(405,660,180),(540,-180,-555)),0,0,31⟩
/-- Rotation entry 1750 in the panel certificates modulo 53. -/
noncomputable def e53x1750 : Entry := ⟨((405,420,-540),(180,540,555),(660,-405,180)),0,0,32⟩
/-- Rotation entry 1751 in the panel certificates modulo 53. -/
noncomputable def e53x1751 : Entry := ⟨((660,-180,-405),(-180,555,-540),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 1752 in the panel certificates modulo 53. -/
noncomputable def e53x1752 : Entry := ⟨((405,180,-660),(420,540,405),(540,-555,180)),0,0,34⟩
/-- Rotation entry 1753 in the panel certificates modulo 53. -/
noncomputable def e53x1753 : Entry := ⟨((420,-540,-405),(-540,-555,180),(405,-180,660)),0,0,35⟩
/-- Rotation entry 1754 in the panel certificates modulo 53. -/
noncomputable def e53x1754 : Entry := ⟨((180,-540,-555),(405,-420,540),(660,405,-180)),0,0,37⟩
/-- Rotation entry 1755 in the panel certificates modulo 53. -/
noncomputable def e53x1755 : Entry := ⟨((540,180,555),(-420,-405,540),(405,-660,-180)),0,0,38⟩
/-- Rotation entry 1756 in the panel certificates modulo 53. -/
noncomputable def e53x1756 : Entry := ⟨((540,180,-555),(420,405,540),(405,-660,180)),0,0,39⟩
/-- Rotation entry 1757 in the panel certificates modulo 53. -/
noncomputable def e53x1757 : Entry := ⟨((540,-555,-180),(-405,-180,-660),(420,540,-405)),0,0,40⟩
/-- Rotation entry 1758 in the panel certificates modulo 53. -/
noncomputable def e53x1758 : Entry := ⟨((540,555,180),(-420,540,-405),(-405,180,660)),0,0,41⟩
/-- Rotation entry 1759 in the panel certificates modulo 53. -/
noncomputable def e53x1759 : Entry := ⟨((405,660,-180),(-420,405,540),(540,-180,555)),0,0,42⟩
/-- Rotation entry 1760 in the panel certificates modulo 53. -/
noncomputable def e53x1760 : Entry := ⟨((540,420,-405),(-180,-405,-660),(555,-540,180)),0,0,43⟩
/-- Rotation entry 1761 in the panel certificates modulo 53. -/
noncomputable def e53x1761 : Entry := ⟨((555,-180,540),(180,-660,-405),(540,405,-420)),0,0,44⟩
/-- Rotation entry 1762 in the panel certificates modulo 53. -/
noncomputable def e53x1762 : Entry := ⟨((540,-405,-420),(-555,-180,-540),(180,660,-405)),0,0,46⟩
/-- Rotation entry 1763 in the panel certificates modulo 53. -/
noncomputable def e53x1763 : Entry := ⟨((180,-660,405),(-540,-405,-420),(555,-180,-540)),0,0,47⟩
/-- Rotation entry 1764 in the panel certificates modulo 53. -/
noncomputable def e53x1764 : Entry := ⟨((540,-420,-405),(180,-405,660),(-555,-540,-180)),0,0,48⟩
/-- Rotation entry 1765 in the panel certificates modulo 53. -/
noncomputable def e53x1765 : Entry := ⟨((555,180,-540),(-180,-660,-405),(-540,405,-420)),0,0,49⟩
/-- Rotation entry 1766 in the panel certificates modulo 53. -/
noncomputable def e53x1766 : Entry := ⟨((555,540,-180),(-540,420,-405),(180,-405,-660)),0,0,50⟩
/-- Rotation entry 1767 in the panel certificates modulo 53. -/
noncomputable def e53x1767 : Entry := ⟨((660,-405,-180),(-180,-540,555),(405,420,540)),0,0,51⟩
/-- Rotation entry 1768 in the panel certificates modulo 53. -/
noncomputable def e53x1768 : Entry := ⟨((730,170,265),(55,590,-530),(-310,505,530)),3,0,4⟩
/-- Rotation entry 1769 in the panel certificates modulo 53. -/
noncomputable def e53x1769 : Entry := ⟨((455,-50,650),(-550,-455,350),(350,-650,-295)),3,0,5⟩
/-- Rotation entry 1770 in the panel certificates modulo 53. -/
noncomputable def e53x1770 : Entry := ⟨((265,530,-530),(-170,590,505),(730,-55,310)),3,0,7⟩
/-- Rotation entry 1771 in the panel certificates modulo 53. -/
noncomputable def e53x1771 : Entry := ⟨((230,-455,-610),(-665,-430,70),(370,-490,505)),3,0,18⟩
/-- Rotation entry 1772 in the panel certificates modulo 53. -/
noncomputable def e53x1772 : Entry := ⟨((590,505,170),(-55,310,-730),(530,-530,-265)),3,0,24⟩
/-- Rotation entry 1773 in the panel certificates modulo 53. -/
noncomputable def e53x1773 : Entry := ⟨((170,-50,-775),(425,670,50),(650,-425,170)),3,0,36⟩
/-- Rotation entry 1774 in the panel certificates modulo 53. -/
noncomputable def e53x1774 : Entry := ⟨((670,50,-425),(-50,-775,-170),(-425,170,-650)),3,0,45⟩
/-- Rotation entry 1775 in the panel certificates modulo 53. -/
noncomputable def e53x1775 : Entry := ⟨((770,55,-190),(-70,790,-55),(185,70,770)),3,0,52⟩
/-- Rotation entry 1776 in the panel certificates modulo 53. -/
noncomputable def e53x1776 : Entry := ⟨((540,336,477),(-420,675,0),(405,252,-636)),0,6,1⟩
/-- Rotation entry 1777 in the panel certificates modulo 53. -/
noncomputable def e53x1777 : Entry := ⟨((180,-120,-765),(405,684,-12),(660,-387,216)),0,6,11⟩
/-- Rotation entry 1778 in the panel certificates modulo 53. -/
noncomputable def e53x1778 : Entry := ⟨((180,-684,-363),(-720,-285,180),(285,-288,684)),0,6,14⟩
/-- Rotation entry 1779 in the panel certificates modulo 53. -/
noncomputable def e53x1779 : Entry := ⟨((120,720,315),(-315,336,-648),(720,27,-336)),0,6,22⟩
/-- Rotation entry 1780 in the panel certificates modulo 53. -/
noncomputable def e53x1780 : Entry := ⟨((315,-648,-336),(-120,315,-720),(720,336,27)),0,6,23⟩
/-- Rotation entry 1781 in the panel certificates modulo 53. -/
noncomputable def e53x1781 : Entry := ⟨((540,-93,-576),(-555,-324,-468),(180,-720,285)),0,6,25⟩
/-- Rotation entry 1782 in the panel certificates modulo 53. -/
noncomputable def e53x1782 : Entry := ⟨((405,-540,420),(-420,189,648),(540,552,189)),0,6,53⟩
/-- Rotation entry 1783 in the panel certificates modulo 53. -/
noncomputable def e53x1783 : Entry := ⟨((0,-795,0),(-795,0,0),(0,0,-795)),0,0,0⟩
/-- Rotation entry 1784 in the panel certificates modulo 53. -/
noncomputable def e53x1784 : Entry := ⟨((530,530,-265),(-265,530,530),(530,-265,530)),1,0,0⟩
/-- Rotation entry 1785 in the panel certificates modulo 53. -/
noncomputable def e53x1785 : Entry := ⟨((180,120,-765),(-720,315,-120),(285,720,180)),0,0,5⟩
/-- Rotation entry 1786 in the panel certificates modulo 53. -/
noncomputable def e53x1786 : Entry := ⟨((720,120,-315),(285,180,720),(-180,765,-120)),0,0,7⟩
/-- Rotation entry 1787 in the panel certificates modulo 53. -/
noncomputable def e53x1787 : Entry := ⟨((720,180,-285),(315,-120,720),(-120,765,180)),0,0,16⟩
/-- Rotation entry 1788 in the panel certificates modulo 53. -/
noncomputable def e53x1788 : Entry := ⟨((-315,-120,-720),(-120,-765,180),(720,-180,-285)),0,0,18⟩
/-- Rotation entry 1789 in the panel certificates modulo 53. -/
noncomputable def e53x1789 : Entry := ⟨((765,-120,-180),(180,720,285),(120,-315,720)),0,0,23⟩
/-- Rotation entry 1790 in the panel certificates modulo 53. -/
noncomputable def e53x1790 : Entry := ⟨((0,675,-420),(0,-420,-675),(795,0,0)),0,0,30⟩
/-- Rotation entry 1791 in the panel certificates modulo 53. -/
noncomputable def e53x1791 : Entry := ⟨((420,-540,405),(-405,180,660),(540,555,180)),0,0,41⟩
/-- Rotation entry 1792 in the panel certificates modulo 53. -/
noncomputable def e53x1792 : Entry := ⟨((405,540,-420),(-180,555,540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 1793 in the panel certificates modulo 53. -/
noncomputable def e53x1793 : Entry := ⟨((310,505,530),(55,-590,530),(730,-170,-265)),2,0,1⟩
/-- Rotation entry 1794 in the panel certificates modulo 53. -/
noncomputable def e53x1794 : Entry := ⟨((70,-665,-430),(610,-230,455),(505,370,-490)),2,0,11⟩
/-- Rotation entry 1795 in the panel certificates modulo 53. -/
noncomputable def e53x1795 : Entry := ⟨((730,-230,215),(-295,-310,670),(-110,-695,-370)),2,0,14⟩
/-- Rotation entry 1796 in the panel certificates modulo 53. -/
noncomputable def e53x1796 : Entry := ⟨((370,505,-490),(-665,70,-430),(-230,610,455)),2,0,20⟩
/-- Rotation entry 1797 in the panel certificates modulo 53. -/
noncomputable def e53x1797 : Entry := ⟨((670,310,-295),(-215,-230,-730),(370,-695,110)),2,0,22⟩
/-- Rotation entry 1798 in the panel certificates modulo 53. -/
noncomputable def e53x1798 : Entry := ⟨((670,295,-310),(370,-110,695),(-215,730,230)),2,0,24⟩
/-- Rotation entry 1799 in the panel certificates modulo 53. -/
noncomputable def e53x1799 : Entry := ⟨((610,70,-505),(-455,430,-490),(-230,-665,-370)),2,0,36⟩
/-- Rotation entry 1800 in the panel certificates modulo 53. -/
noncomputable def e53x1800 : Entry := ⟨((70,-770,185),(55,190,770),(790,55,-70)),2,0,45⟩
/-- Rotation entry 1801 in the panel certificates modulo 53. -/
noncomputable def e53x1801 : Entry := ⟨((170,730,-265),(590,55,530),(505,-310,-530)),3,0,1⟩
/-- Rotation entry 1802 in the panel certificates modulo 53. -/
noncomputable def e53x1802 : Entry := ⟨((730,-310,55),(-170,-505,-590),(-265,-530,530)),3,0,12⟩
/-- Rotation entry 1803 in the panel certificates modulo 53. -/
noncomputable def e53x1803 : Entry := ⟨((505,170,-590),(-530,-265,-530),(310,-730,55)),3,0,20⟩
/-- Rotation entry 1804 in the panel certificates modulo 53. -/
noncomputable def e53x1804 : Entry := ⟨((420,675,0),(405,-252,636),(540,-336,-477)),0,6,4⟩
/-- Rotation entry 1805 in the panel certificates modulo 53. -/
noncomputable def e53x1805 : Entry := ⟨((720,315,-120),(-315,528,-504),(120,-504,-603)),0,6,12⟩
/-- Rotation entry 1806 in the panel certificates modulo 53. -/
noncomputable def e53x1806 : Entry := ⟨((765,-204,72),(-120,-180,765),(180,747,204)),0,6,13⟩
/-- Rotation entry 1807 in the panel certificates modulo 53. -/
noncomputable def e53x1807 : Entry := ⟨((420,648,-189),(-405,420,540),(540,-189,552)),0,6,54⟩
/-- Rotation entry 1808 in the panel certificates modulo 53. -/
noncomputable def e53x1808 : Entry := ⟨((505,-574,-218),(-530,-265,-530),(310,482,-551)),3,6,22⟩
/-- Rotation entry 1809 in the panel certificates modulo 53. -/
noncomputable def e53x1809 : Entry := ⟨((0,477,-636),(-795,0,0),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 1810 in the panel certificates modulo 53. -/
noncomputable def e53x1810 : Entry := ⟨((106,-530,-583),(-742,-265,106),(265,-530,530)),2,3,0⟩
/-- Rotation entry 1811 in the panel certificates modulo 53. -/
noncomputable def e53x1811 : Entry := ⟨((420,-675,0),(675,420,0),(0,0,-795)),0,0,1⟩
/-- Rotation entry 1812 in the panel certificates modulo 53. -/
noncomputable def e53x1812 : Entry := ⟨((720,-120,-315),(180,765,120),(285,-180,720)),0,0,9⟩
/-- Rotation entry 1813 in the panel certificates modulo 53. -/
noncomputable def e53x1813 : Entry := ⟨((-180,120,-765),(-720,-315,120),(-285,720,180)),0,0,12⟩
/-- Rotation entry 1814 in the panel certificates modulo 53. -/
noncomputable def e53x1814 : Entry := ⟨((720,285,-180),(315,-720,120),(120,180,765)),0,0,14⟩
/-- Rotation entry 1815 in the panel certificates modulo 53. -/
noncomputable def e53x1815 : Entry := ⟨((765,-180,-120),(180,285,720),(-120,-720,315)),0,0,21⟩
/-- Rotation entry 1816 in the panel certificates modulo 53. -/
noncomputable def e53x1816 : Entry := ⟨((-120,-720,-315),(-765,180,-120),(180,285,-720)),0,0,22⟩
/-- Rotation entry 1817 in the panel certificates modulo 53. -/
noncomputable def e53x1817 : Entry := ⟨((120,-315,-720),(-180,-720,285),(-765,120,-180)),0,0,24⟩
/-- Rotation entry 1818 in the panel certificates modulo 53. -/
noncomputable def e53x1818 : Entry := ⟨((540,420,-405),(180,405,660),(555,-540,180)),0,0,43⟩
/-- Rotation entry 1819 in the panel certificates modulo 53. -/
noncomputable def e53x1819 : Entry := ⟨((180,-660,-405),(555,-180,540),(540,405,-420)),0,0,44⟩
/-- Rotation entry 1820 in the panel certificates modulo 53. -/
noncomputable def e53x1820 : Entry := ⟨((180,405,-660),(-555,540,180),(-540,-420,-405)),0,0,45⟩
/-- Rotation entry 1821 in the panel certificates modulo 53. -/
noncomputable def e53x1821 : Entry := ⟨((-180,405,-660),(-555,-540,-180),(540,-420,-405)),0,0,48⟩
/-- Rotation entry 1822 in the panel certificates modulo 53. -/
noncomputable def e53x1822 : Entry := ⟨((555,540,-180),(540,-420,405),(180,-405,-660)),0,0,50⟩
/-- Rotation entry 1823 in the panel certificates modulo 53. -/
noncomputable def e53x1823 : Entry := ⟨((730,-265,-170),(-310,-530,-505),(-55,-530,590)),3,0,2⟩
/-- Rotation entry 1824 in the panel certificates modulo 53. -/
noncomputable def e53x1824 : Entry := ⟨((55,590,-530),(730,170,265),(310,-505,-530)),3,0,4⟩
/-- Rotation entry 1825 in the panel certificates modulo 53. -/
noncomputable def e53x1825 : Entry := ⟨((-170,-265,-730),(590,-530,55),(505,530,-310)),4,0,2⟩
/-- Rotation entry 1826 in the panel certificates modulo 53. -/
noncomputable def e53x1826 : Entry := ⟨((730,-310,-55),(265,530,530),(-170,-505,590)),4,0,11⟩
/-- Rotation entry 1827 in the panel certificates modulo 53. -/
noncomputable def e53x1827 : Entry := ⟨((650,-350,295),(50,-455,-650),(455,550,-350)),4,0,13⟩
/-- Rotation entry 1828 in the panel certificates modulo 53. -/
noncomputable def e53x1828 : Entry := ⟨((430,665,-70),(-455,230,-610),(490,-370,-505)),4,0,25⟩
/-- Rotation entry 1829 in the panel certificates modulo 53. -/
noncomputable def e53x1829 : Entry := ⟨((70,-790,-55),(-185,-70,770),(770,55,190)),4,0,33⟩
/-- Rotation entry 1830 in the panel certificates modulo 53. -/
noncomputable def e53x1830 : Entry := ⟨((55,-70,-790),(-770,185,-70),(190,770,-55)),4,0,38⟩
/-- Rotation entry 1831 in the panel certificates modulo 53. -/
noncomputable def e53x1831 : Entry := ⟨((-50,170,-775),(-670,-425,-50),(425,-650,-170)),4,0,49⟩
/-- Rotation entry 1832 in the panel certificates modulo 53. -/
noncomputable def e53x1832 : Entry := ⟨((650,-425,-170),(170,-50,775),(425,670,-50)),4,0,53⟩
/-- Rotation entry 1833 in the panel certificates modulo 53. -/
noncomputable def e53x1833 : Entry := ⟨((675,-420,0),(336,540,477),(252,405,-636)),0,3,4⟩
/-- Rotation entry 1834 in the panel certificates modulo 53. -/
noncomputable def e53x1834 : Entry := ⟨((315,-720,-120),(-504,-120,-603),(528,315,-504)),0,3,13⟩
/-- Rotation entry 1835 in the panel certificates modulo 53. -/
noncomputable def e53x1835 : Entry := ⟨((387,-660,-216),(-684,-405,12),(120,-180,765)),0,3,20⟩
/-- Rotation entry 1836 in the panel certificates modulo 53. -/
noncomputable def e53x1836 : Entry := ⟨((684,285,288),(-363,180,684),(180,-720,285)),0,3,25⟩
/-- Rotation entry 1837 in the panel certificates modulo 53. -/
noncomputable def e53x1837 : Entry := ⟨((636,405,252),(0,-420,675),(477,-540,-336)),0,3,29⟩
/-- Rotation entry 1838 in the panel certificates modulo 53. -/
noncomputable def e53x1838 : Entry := ⟨((216,765,12),(387,-120,684),(660,-180,-405)),0,3,33⟩
/-- Rotation entry 1839 in the panel certificates modulo 53. -/
noncomputable def e53x1839 : Entry := ⟨((180,555,-540),(72,540,579),(771,-180,72)),0,3,36⟩
/-- Rotation entry 1840 in the panel certificates modulo 53. -/
noncomputable def e53x1840 : Entry := ⟨((540,180,555),(93,720,-324),(576,-285,-468)),0,3,38⟩
/-- Rotation entry 1841 in the panel certificates modulo 53. -/
noncomputable def e53x1841 : Entry := ⟨((540,555,180),(-579,540,72),(72,180,-771)),0,3,41⟩
/-- Rotation entry 1842 in the panel certificates modulo 53. -/
noncomputable def e53x1842 : Entry := ⟨((-387,-120,-684),(216,-765,12),(660,180,-405)),0,3,53⟩
/-- Rotation entry 1843 in the panel certificates modulo 53. -/
noncomputable def e53x1843 : Entry := ⟨((636,0,477),(-405,420,540),(252,675,-336)),0,3,54⟩
/-- Rotation entry 1844 in the panel certificates modulo 53. -/
noncomputable def e53x1844 : Entry := ⟨((694,350,-167),(310,-295,670),(-233,650,394)),3,3,11⟩
/-- Rotation entry 1845 in the panel certificates modulo 53. -/
noncomputable def e53x1845 : Entry := ⟨((265,530,-530),(530,-530,-265),(530,265,530)),3,0,0⟩
/-- Rotation entry 1846 in the panel certificates modulo 53. -/
noncomputable def e53x1846 : Entry := ⟨((636,-477,0),(0,0,795),(477,636,0)),0,1,0⟩
/-- Rotation entry 1847 in the panel certificates modulo 53. -/
noncomputable def e53x1847 : Entry := ⟨((0,795,0),(-636,0,477),(477,0,636)),0,2,0⟩
/-- Rotation entry 1848 in the panel certificates modulo 53. -/
noncomputable def e53x1848 : Entry := ⟨((0,0,-795),(-477,636,0),(636,477,0)),0,4,0⟩
/-- Rotation entry 1849 in the panel certificates modulo 53. -/
noncomputable def e53x1849 : Entry := ⟨((795,0,0),(0,-636,-477),(0,477,-636)),0,6,0⟩
/-- Rotation entry 1850 in the panel certificates modulo 53. -/
noncomputable def e53x1850 : Entry := ⟨((530,-106,-583),(-530,265,-530),(265,742,106)),1,5,0⟩
/-- Rotation entry 1851 in the panel certificates modulo 53. -/
noncomputable def e53x1851 : Entry := ⟨((530,530,265),(-530,583,-106),(265,106,-742)),2,5,0⟩
/-- Rotation entry 1852 in the panel certificates modulo 53. -/
noncomputable def e53x1852 : Entry := ⟨((530,265,-530),(-530,-106,-583),(-265,742,106)),4,5,0⟩
/-- Rotation entry 1853 in the panel certificates modulo 53. -/
noncomputable def e53x1853 : Entry := ⟨((583,530,106),(106,-265,742),(-530,530,265)),3,3,0⟩
/-- Rotation entry 1854 in the panel certificates modulo 53. -/
noncomputable def e53x1854 : Entry := ⟨((530,583,-106),(-530,530,265),(-265,106,-742)),3,5,0⟩
/-- Rotation entry 1855 in the panel certificates modulo 53. -/
noncomputable def e53x1855 : Entry := ⟨((265,530,530),(-106,-530,583),(742,-265,-106)),4,3,0⟩
/-- Rotation entry 1856 in the panel certificates modulo 53. -/
noncomputable def e53x1856 : Entry := ⟨((675,420,0),(420,-675,0),(0,0,795)),0,0,1⟩
/-- Rotation entry 1857 in the panel certificates modulo 53. -/
noncomputable def e53x1857 : Entry := ⟨((0,795,0),(420,0,675),(675,0,-420)),0,0,3⟩
/-- Rotation entry 1858 in the panel certificates modulo 53. -/
noncomputable def e53x1858 : Entry := ⟨((285,-180,-720),(-720,120,-315),(-180,-765,120)),0,0,10⟩
/-- Rotation entry 1859 in the panel certificates modulo 53. -/
noncomputable def e53x1859 : Entry := ⟨((-180,555,-540),(-660,180,405),(405,540,420)),0,0,33⟩
/-- Rotation entry 1860 in the panel certificates modulo 53. -/
noncomputable def e53x1860 : Entry := ⟨((-405,180,-660),(-420,540,405),(540,555,-180)),0,0,35⟩
/-- Rotation entry 1861 in the panel certificates modulo 53. -/
noncomputable def e53x1861 : Entry := ⟨((350,650,295),(-455,-50,650),(-550,455,-350)),2,0,12⟩
/-- Rotation entry 1862 in the panel certificates modulo 53. -/
noncomputable def e53x1862 : Entry := ⟨((650,50,-455),(-350,-455,-550),(-295,650,-350)),2,0,26⟩
/-- Rotation entry 1863 in the panel certificates modulo 53. -/
noncomputable def e53x1863 : Entry := ⟨((775,-170,50),(50,425,670),(170,650,-425)),2,0,31⟩
/-- Rotation entry 1864 in the panel certificates modulo 53. -/
noncomputable def e53x1864 : Entry := ⟨((55,790,-70),(-770,70,185),(-190,-55,-770)),2,0,34⟩
/-- Rotation entry 1865 in the panel certificates modulo 53. -/
noncomputable def e53x1865 : Entry := ⟨((170,425,-650),(-775,50,-170),(50,-670,-425)),2,0,41⟩
/-- Rotation entry 1866 in the panel certificates modulo 53. -/
noncomputable def e53x1866 : Entry := ⟨((425,650,-170),(-670,425,-50),(50,170,775)),2,0,47⟩
/-- Rotation entry 1867 in the panel certificates modulo 53. -/
noncomputable def e53x1867 : Entry := ⟨((648,-420,-189),(-189,-540,552),(-420,-405,-540)),0,3,39⟩
/-- Rotation entry 1868 in the panel certificates modulo 53. -/
noncomputable def e53x1868 : Entry := ⟨((252,675,-336),(-636,0,-477),(-405,420,540)),0,3,54⟩
/-- Rotation entry 1869 in the panel certificates modulo 53. -/
noncomputable def e53x1869 : Entry := ⟨((38,665,-434),(-791,70,38),(-70,-430,-665)),2,3,9⟩
/-- Rotation entry 1870 in the panel certificates modulo 53. -/
noncomputable def e53x1870 : Entry := ⟨((0,0,-795),(-675,-420,0),(-420,675,0)),0,0,1⟩
/-- Rotation entry 1871 in the panel certificates modulo 53. -/
noncomputable def e53x1871 : Entry := ⟨((-110,695,-370),(730,230,215),(295,-310,-670)),4,0,20⟩
/-- Rotation entry 1872 in the panel certificates modulo 53. -/
noncomputable def e53x1872 : Entry := ⟨((670,-295,-310),(-370,-110,-695),(215,730,-230)),4,0,26⟩
/-- Rotation entry 1873 in the panel certificates modulo 53. -/
noncomputable def e53x1873 : Entry := ⟨((490,455,-430),(370,230,665),(505,-610,-70)),4,0,31⟩
/-- Rotation entry 1874 in the panel certificates modulo 53. -/
noncomputable def e53x1874 : Entry := ⟨((50,670,-425),(775,50,170),(170,-425,-650)),4,0,34⟩
/-- Rotation entry 1875 in the panel certificates modulo 53. -/
noncomputable def e53x1875 : Entry := ⟨((-120,-720,-315),(504,-315,528),(603,120,-504)),0,3,22⟩
/-- Rotation entry 1876 in the panel certificates modulo 53. -/
noncomputable def e53x1876 : Entry := ⟨((555,-180,-540),(-324,-720,-93),(468,-285,576)),0,3,47⟩
/-- Rotation entry 1877 in the panel certificates modulo 53. -/
noncomputable def e53x1877 : Entry := ⟨((106,530,-583),(265,530,530),(-742,265,106)),4,3,0⟩
/-- Rotation entry 1878 in the panel certificates modulo 53. -/
noncomputable def e53x1878 : Entry := ⟨((120,315,-720),(180,-720,-285),(-765,-120,-180)),0,0,26⟩
/-- Rotation entry 1879 in the panel certificates modulo 53. -/
noncomputable def e53x1879 : Entry := ⟨((-70,-430,-665),(-505,-490,370),(610,-455,230)),2,0,9⟩
/-- Rotation entry 1880 in the panel certificates modulo 53. -/
noncomputable def e53x1880 : Entry := ⟨((93,720,-324),(-576,285,468),(540,180,555)),0,3,38⟩
/-- Rotation entry 1881 in the panel certificates modulo 53. -/
noncomputable def e53x1881 : Entry := ⟨((583,-530,-106),(-530,-530,-265),(106,265,-742)),2,2,0⟩
/-- Rotation entry 1882 in the panel certificates modulo 53. -/
noncomputable def e53x1882 : Entry := ⟨((583,530,-106),(-106,265,742),(-530,530,-265)),4,2,0⟩
/-- Rotation entry 1883 in the panel certificates modulo 53. -/
noncomputable def e53x1883 : Entry := ⟨((-420,540,-405),(540,555,180),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 1884 in the panel certificates modulo 53. -/
noncomputable def e53x1884 : Entry := ⟨((405,-420,-540),(660,405,180),(-180,540,-555)),0,0,54⟩
/-- Rotation entry 1885 in the panel certificates modulo 53. -/
noncomputable def e53x1885 : Entry := ⟨((-505,170,-590),(-530,265,530),(310,730,-55)),2,0,13⟩
/-- Rotation entry 1886 in the panel certificates modulo 53. -/
noncomputable def e53x1886 : Entry := ⟨((-215,-230,-730),(-670,-310,295),(-370,695,-110)),2,0,22⟩
/-- Rotation entry 1887 in the panel certificates modulo 53. -/
noncomputable def e53x1887 : Entry := ⟨((55,590,-530),(310,-505,-530),(730,170,265)),3,0,4⟩
/-- Rotation entry 1888 in the panel certificates modulo 53. -/
noncomputable def e53x1888 : Entry := ⟨((-310,295,-670),(-695,110,370),(230,730,215)),3,0,11⟩
/-- Rotation entry 1889 in the panel certificates modulo 53. -/
noncomputable def e53x1889 : Entry := ⟨((590,-170,-505),(530,265,530),(-55,730,-310)),3,0,22⟩
/-- Rotation entry 1890 in the panel certificates modulo 53. -/
noncomputable def e53x1890 : Entry := ⟨((530,505,-310),(530,-590,-55),(265,170,730)),3,0,29⟩
/-- Rotation entry 1891 in the panel certificates modulo 53. -/
noncomputable def e53x1891 : Entry := ⟨((170,-50,-775),(650,-425,170),(425,670,50)),3,0,36⟩
/-- Rotation entry 1892 in the panel certificates modulo 53. -/
noncomputable def e53x1892 : Entry := ⟨((790,-70,55),(55,770,190),(70,185,-770)),3,0,47⟩
/-- Rotation entry 1893 in the panel certificates modulo 53. -/
noncomputable def e53x1893 : Entry := ⟨((-27,720,-336),(-720,120,315),(336,315,648)),0,2,9⟩
/-- Rotation entry 1894 in the panel certificates modulo 53. -/
noncomputable def e53x1894 : Entry := ⟨((765,120,-180),(72,-765,-204),(-204,180,-747)),0,2,25⟩
/-- Rotation entry 1895 in the panel certificates modulo 53. -/
noncomputable def e53x1895 : Entry := ⟨((540,-180,-555),(-576,-285,-468),(-93,720,-324)),0,2,31⟩
/-- Rotation entry 1896 in the panel certificates modulo 53. -/
noncomputable def e53x1896 : Entry := ⟨((420,405,-540),(-648,420,-189),(-189,-540,-552)),0,2,38⟩
/-- Rotation entry 1897 in the panel certificates modulo 53. -/
noncomputable def e53x1897 : Entry := ⟨((-180,-555,-540),(-771,180,72),(72,540,-579)),0,2,53⟩
/-- Rotation entry 1898 in the panel certificates modulo 53. -/
noncomputable def e53x1898 : Entry := ⟨((599,490,182),(182,-455,626),(-490,430,455)),3,2,34⟩
/-- Rotation entry 1899 in the panel certificates modulo 53. -/
noncomputable def e53x1899 : Entry := ⟨((310,-295,-670),(-695,110,-370),(-230,-730,215)),4,0,12⟩
/-- Rotation entry 1900 in the panel certificates modulo 53. -/
noncomputable def e53x1900 : Entry := ⟨((170,-650,-425),(-775,-170,-50),(-50,425,-670)),4,0,39⟩
/-- Rotation entry 1901 in the panel certificates modulo 53. -/
noncomputable def e53x1901 : Entry := ⟨((579,540,-72),(-72,180,771),(-540,555,-180)),0,3,34⟩
/-- Rotation entry 1902 in the panel certificates modulo 53. -/
noncomputable def e53x1902 : Entry := ⟨((555,-180,-540),(-468,285,-576),(324,720,93)),0,3,47⟩
/-- Rotation entry 1903 in the panel certificates modulo 53. -/
noncomputable def e53x1903 : Entry := ⟨((0,0,-795),(795,0,0),(0,795,0)),0,0,0⟩
/-- Rotation entry 1904 in the panel certificates modulo 53. -/
noncomputable def e53x1904 : Entry := ⟨((0,636,-477),(0,477,636),(-795,0,0)),0,5,0⟩
/-- Rotation entry 1905 in the panel certificates modulo 53. -/
noncomputable def e53x1905 : Entry := ⟨((720,-285,180),(-315,-720,120),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 1906 in the panel certificates modulo 53. -/
noncomputable def e53x1906 : Entry := ⟨((660,405,180),(405,-420,-540),(-180,540,-555)),0,0,54⟩
/-- Rotation entry 1907 in the panel certificates modulo 53. -/
noncomputable def e53x1907 : Entry := ⟨((490,370,-505),(-455,-230,-610),(430,-665,-70)),2,0,23⟩
/-- Rotation entry 1908 in the panel certificates modulo 53. -/
noncomputable def e53x1908 : Entry := ⟨((185,-70,-770),(770,-55,190),(70,790,-55)),2,0,53⟩
/-- Rotation entry 1909 in the panel certificates modulo 53. -/
noncomputable def e53x1909 : Entry := ⟨((0,675,420),(-795,0,0),(0,420,-675)),0,0,29⟩
/-- Rotation entry 1910 in the panel certificates modulo 53. -/
noncomputable def e53x1910 : Entry := ⟨((405,660,180),(420,-405,540),(-540,180,555)),0,0,31⟩
/-- Rotation entry 1911 in the panel certificates modulo 53. -/
noncomputable def e53x1911 : Entry := ⟨((660,-405,180),(180,540,555),(405,420,-540)),0,0,32⟩
/-- Rotation entry 1912 in the panel certificates modulo 53. -/
noncomputable def e53x1912 : Entry := ⟨((405,180,-660),(540,-555,180),(420,540,405)),0,0,34⟩
/-- Rotation entry 1913 in the panel certificates modulo 53. -/
noncomputable def e53x1913 : Entry := ⟨((610,-230,455),(70,-665,-430),(505,370,-490)),2,0,11⟩
/-- Rotation entry 1914 in the panel certificates modulo 53. -/
noncomputable def e53x1914 : Entry := ⟨((310,55,-730),(505,-590,170),(-530,-530,-265)),2,0,18⟩
/-- Rotation entry 1915 in the panel certificates modulo 53. -/
noncomputable def e53x1915 : Entry := ⟨((-215,730,230),(370,-110,695),(670,295,-310)),2,0,24⟩
/-- Rotation entry 1916 in the panel certificates modulo 53. -/
noncomputable def e53x1916 : Entry := ⟨((265,742,-106),(-530,265,530),(530,-106,583)),2,6,0⟩
/-- Rotation entry 1917 in the panel certificates modulo 53. -/
noncomputable def e53x1917 : Entry := ⟨((530,106,-583),(265,-742,106),(-530,-265,-530)),3,6,0⟩
/-- Rotation entry 1918 in the panel certificates modulo 53. -/
noncomputable def e53x1918 : Entry := ⟨((-795,0,0),(0,-795,0),(0,0,795)),0,0,0⟩
/-- Rotation entry 1919 in the panel certificates modulo 53. -/
noncomputable def e53x1919 : Entry := ⟨((265,-530,-530),(530,530,-265),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 1920 in the panel certificates modulo 53. -/
noncomputable def e53x1920 : Entry := ⟨((-530,265,530),(265,-530,530),(-530,-530,-265)),2,0,0⟩
/-- Rotation entry 1921 in the panel certificates modulo 53. -/
noncomputable def e53x1921 : Entry := ⟨((-530,530,-265),(-530,-265,530),(-265,-530,-530)),4,0,0⟩
/-- Rotation entry 1922 in the panel certificates modulo 53. -/
noncomputable def e53x1922 : Entry := ⟨((-636,0,477),(0,795,0),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 1923 in the panel certificates modulo 53. -/
noncomputable def e53x1923 : Entry := ⟨((-477,636,0),(0,0,-795),(-636,-477,0)),0,4,0⟩
/-- Rotation entry 1924 in the panel certificates modulo 53. -/
noncomputable def e53x1924 : Entry := ⟨((-795,0,0),(0,477,-636),(0,636,477)),0,6,0⟩
/-- Rotation entry 1925 in the panel certificates modulo 53. -/
noncomputable def e53x1925 : Entry := ⟨((-106,265,-742),(530,-530,-265),(-583,-530,-106)),3,3,0⟩
/-- Rotation entry 1926 in the panel certificates modulo 53. -/
noncomputable def e53x1926 : Entry := ⟨((-675,0,-420),(-420,0,675),(0,795,0)),0,0,2⟩
/-- Rotation entry 1927 in the panel certificates modulo 53. -/
noncomputable def e53x1927 : Entry := ⟨((-420,-675,0),(0,0,795),(-675,420,0)),0,0,4⟩
/-- Rotation entry 1928 in the panel certificates modulo 53. -/
noncomputable def e53x1928 : Entry := ⟨((-720,315,-120),(-180,-120,765),(-285,-720,-180)),0,0,5⟩
/-- Rotation entry 1929 in the panel certificates modulo 53. -/
noncomputable def e53x1929 : Entry := ⟨((-285,-720,180),(720,-315,-120),(180,120,765)),0,0,6⟩
/-- Rotation entry 1930 in the panel certificates modulo 53. -/
noncomputable def e53x1930 : Entry := ⟨((-720,120,-315),(285,-180,-720),(180,765,-120)),0,0,10⟩
/-- Rotation entry 1931 in the panel certificates modulo 53. -/
noncomputable def e53x1931 : Entry := ⟨((-285,720,-180),(-180,120,765),(-720,-315,-120)),0,0,11⟩
/-- Rotation entry 1932 in the panel certificates modulo 53. -/
noncomputable def e53x1932 : Entry := ⟨((-720,-285,-180),(-315,720,120),(120,180,-765)),0,0,13⟩
/-- Rotation entry 1933 in the panel certificates modulo 53. -/
noncomputable def e53x1933 : Entry := ⟨((-720,-180,-285),(315,-120,-720),(-120,765,-180)),0,0,15⟩
/-- Rotation entry 1934 in the panel certificates modulo 53. -/
noncomputable def e53x1934 : Entry := ⟨((-120,-765,-180),(315,120,-720),(-720,180,-285)),0,0,17⟩
/-- Rotation entry 1935 in the panel certificates modulo 53. -/
noncomputable def e53x1935 : Entry := ⟨((-720,180,285),(315,120,720),(120,765,-180)),0,0,18⟩
/-- Rotation entry 1936 in the panel certificates modulo 53. -/
noncomputable def e53x1936 : Entry := ⟨((-315,-720,120),(720,-285,180),(-120,180,765)),0,0,19⟩
/-- Rotation entry 1937 in the panel certificates modulo 53. -/
noncomputable def e53x1937 : Entry := ⟨((-315,-720,-120),(120,-180,765),(-720,285,180)),0,0,20⟩
/-- Rotation entry 1938 in the panel certificates modulo 53. -/
noncomputable def e53x1938 : Entry := ⟨((-180,-285,-720),(765,-180,-120),(120,720,-315)),0,0,21⟩
/-- Rotation entry 1939 in the panel certificates modulo 53. -/
noncomputable def e53x1939 : Entry := ⟨((-765,180,-120),(-180,-285,720),(-120,-720,-315)),0,0,22⟩
/-- Rotation entry 1940 in the panel certificates modulo 53. -/
noncomputable def e53x1940 : Entry := ⟨((-765,120,180),(120,-315,720),(-180,-720,-285)),0,0,23⟩
/-- Rotation entry 1941 in the panel certificates modulo 53. -/
noncomputable def e53x1941 : Entry := ⟨((-765,-120,180),(180,-720,285),(120,315,720)),0,0,25⟩
/-- Rotation entry 1942 in the panel certificates modulo 53. -/
noncomputable def e53x1942 : Entry := ⟨((-180,285,-720),(-120,720,315),(-765,-180,120)),0,0,27⟩
/-- Rotation entry 1943 in the panel certificates modulo 53. -/
noncomputable def e53x1943 : Entry := ⟨((180,-285,-720),(-120,720,-315),(-765,-180,-120)),0,0,28⟩
/-- Rotation entry 1944 in the panel certificates modulo 53. -/
noncomputable def e53x1944 : Entry := ⟨((-795,0,0),(0,675,420),(0,-420,675)),0,0,29⟩
/-- Rotation entry 1945 in the panel certificates modulo 53. -/
noncomputable def e53x1945 : Entry := ⟨((0,-420,-675),(0,-675,420),(-795,0,0)),0,0,30⟩
/-- Rotation entry 1946 in the panel certificates modulo 53. -/
noncomputable def e53x1946 : Entry := ⟨((-405,-660,-180),(-540,180,555),(-420,405,-540)),0,0,31⟩
/-- Rotation entry 1947 in the panel certificates modulo 53. -/
noncomputable def e53x1947 : Entry := ⟨((-660,180,405),(-180,555,-540),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 1948 in the panel certificates modulo 53. -/
noncomputable def e53x1948 : Entry := ⟨((-540,-555,180),(420,-540,-405),(-405,180,-660)),0,0,35⟩
/-- Rotation entry 1949 in the panel certificates modulo 53. -/
noncomputable def e53x1949 : Entry := ⟨((-405,540,420),(-180,-555,540),(-660,-180,-405)),0,0,36⟩
/-- Rotation entry 1950 in the panel certificates modulo 53. -/
noncomputable def e53x1950 : Entry := ⟨((-660,-405,180),(180,-540,-555),(405,-420,540)),0,0,37⟩
/-- Rotation entry 1951 in the panel certificates modulo 53. -/
noncomputable def e53x1951 : Entry := ⟨((-420,-405,540),(540,180,555),(-405,660,180)),0,0,38⟩
/-- Rotation entry 1952 in the panel certificates modulo 53. -/
noncomputable def e53x1952 : Entry := ⟨((-540,-180,555),(420,405,540),(405,-660,180)),0,0,39⟩
/-- Rotation entry 1953 in the panel certificates modulo 53. -/
noncomputable def e53x1953 : Entry := ⟨((-405,-180,-660),(540,-555,-180),(-420,-540,405)),0,0,40⟩
/-- Rotation entry 1954 in the panel certificates modulo 53. -/
noncomputable def e53x1954 : Entry := ⟨((-405,180,660),(420,-540,405),(-540,-555,-180)),0,0,41⟩
/-- Rotation entry 1955 in the panel certificates modulo 53. -/
noncomputable def e53x1955 : Entry := ⟨((-540,180,-555),(405,660,-180),(-420,405,540)),0,0,42⟩
/-- Rotation entry 1956 in the panel certificates modulo 53. -/
noncomputable def e53x1956 : Entry := ⟨((-180,-405,-660),(540,420,-405),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 1957 in the panel certificates modulo 53. -/
noncomputable def e53x1957 : Entry := ⟨((180,-660,-405),(555,-180,540),(-540,-405,420)),0,0,44⟩
/-- Rotation entry 1958 in the panel certificates modulo 53. -/
noncomputable def e53x1958 : Entry := ⟨((-180,-405,660),(-555,540,180),(-540,-420,-405)),0,0,45⟩
/-- Rotation entry 1959 in the panel certificates modulo 53. -/
noncomputable def e53x1959 : Entry := ⟨((-555,-180,-540),(540,-405,-420),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 1960 in the panel certificates modulo 53. -/
noncomputable def e53x1960 : Entry := ⟨((-180,-660,-405),(555,180,-540),(540,-405,420)),0,0,49⟩
/-- Rotation entry 1961 in the panel certificates modulo 53. -/
noncomputable def e53x1961 : Entry := ⟨((-540,420,-405),(555,540,-180),(-180,405,660)),0,0,50⟩
/-- Rotation entry 1962 in the panel certificates modulo 53. -/
noncomputable def e53x1962 : Entry := ⟨((-405,-420,-540),(180,540,-555),(660,-405,-180)),0,0,51⟩
/-- Rotation entry 1963 in the panel certificates modulo 53. -/
noncomputable def e53x1963 : Entry := ⟨((-405,540,-420),(-660,-180,405),(-180,-555,-540)),0,0,53⟩
/-- Rotation entry 1964 in the panel certificates modulo 53. -/
noncomputable def e53x1964 : Entry := ⟨((-505,-530,-310),(170,265,-730),(590,-530,-55)),3,0,3⟩
/-- Rotation entry 1965 in the panel certificates modulo 53. -/
noncomputable def e53x1965 : Entry := ⟨((-505,490,-370),(610,455,-230),(70,-430,-665)),3,0,8⟩
/-- Rotation entry 1966 in the panel certificates modulo 53. -/
noncomputable def e53x1966 : Entry := ⟨((-695,-370,-110),(-230,215,730),(310,-670,295)),3,0,9⟩
/-- Rotation entry 1967 in the panel certificates modulo 53. -/
noncomputable def e53x1967 : Entry := ⟨((-170,-505,-590),(730,-310,55),(265,530,-530)),3,0,12⟩
/-- Rotation entry 1968 in the panel certificates modulo 53. -/
noncomputable def e53x1968 : Entry := ⟨((-455,-550,-350),(-50,455,-650),(650,-350,-295)),3,0,14⟩
/-- Rotation entry 1969 in the panel certificates modulo 53. -/
noncomputable def e53x1969 : Entry := ⟨((-650,-295,-350),(-50,650,-455),(-455,350,550)),3,0,16⟩
/-- Rotation entry 1970 in the panel certificates modulo 53. -/
noncomputable def e53x1970 : Entry := ⟨((-370,-665,230),(-490,430,455),(-505,70,-610)),3,0,34⟩
/-- Rotation entry 1971 in the panel certificates modulo 53. -/
noncomputable def e53x1971 : Entry := ⟨((0,0,-795),(69,792,0),(-792,69,0)),0,1,1⟩
/-- Rotation entry 1972 in the panel certificates modulo 53. -/
noncomputable def e53x1972 : Entry := ⟨((-684,363,180),(288,684,-285),(285,180,720)),0,1,7⟩
/-- Rotation entry 1973 in the panel certificates modulo 53. -/
noncomputable def e53x1973 : Entry := ⟨((-180,-540,-555),(771,-72,-180),(-72,579,-540)),0,1,32⟩
/-- Rotation entry 1974 in the panel certificates modulo 53. -/
noncomputable def e53x1974 : Entry := ⟨((-768,-99,180),(99,432,660),(-180,660,-405)),0,1,47⟩
/-- Rotation entry 1975 in the panel certificates modulo 53. -/
noncomputable def e53x1975 : Entry := ⟨((-405,-540,420),(252,336,675),(636,-477,0)),0,1,52⟩
/-- Rotation entry 1976 in the panel certificates modulo 53. -/
noncomputable def e53x1976 : Entry := ⟨((-540,-336,477),(405,252,636),(420,-675,0)),0,5,1⟩
/-- Rotation entry 1977 in the panel certificates modulo 53. -/
noncomputable def e53x1977 : Entry := ⟨((-315,504,-528),(-120,-603,-504),(-720,-120,315)),0,5,7⟩
/-- Rotation entry 1978 in the panel certificates modulo 53. -/
noncomputable def e53x1978 : Entry := ⟨((-540,-189,-552),(-420,648,189),(405,420,-540)),0,5,32⟩
/-- Rotation entry 1979 in the panel certificates modulo 53. -/
noncomputable def e53x1979 : Entry := ⟨((-180,-771,72),(540,-72,579),(555,-180,-540)),0,5,47⟩
/-- Rotation entry 1980 in the panel certificates modulo 53. -/
noncomputable def e53x1980 : Entry := ⟨((-765,12,216),(120,684,387),(180,-405,660)),0,5,48⟩
/-- Rotation entry 1981 in the panel certificates modulo 53. -/
noncomputable def e53x1981 : Entry := ⟨((-285,-576,-468),(180,-540,555),(720,-93,-324)),0,5,54⟩
/-- Rotation entry 1982 in the panel certificates modulo 53. -/
noncomputable def e53x1982 : Entry := ⟨((-790,55,-70),(-89,-502,610),(-2,614,505)),3,1,48⟩
/-- Rotation entry 1983 in the panel certificates modulo 53. -/
noncomputable def e53x1983 : Entry := ⟨((-477,0,636),(636,0,477),(0,795,0)),0,3,0⟩
/-- Rotation entry 1984 in the panel certificates modulo 53. -/
noncomputable def e53x1984 : Entry := ⟨((-265,-742,-106),(530,-265,530),(530,-106,-583)),1,5,0⟩
/-- Rotation entry 1985 in the panel certificates modulo 53. -/
noncomputable def e53x1985 : Entry := ⟨((-675,-420,0),(0,0,-795),(420,-675,0)),0,0,1⟩
/-- Rotation entry 1986 in the panel certificates modulo 53. -/
noncomputable def e53x1986 : Entry := ⟨((0,-795,0),(420,0,-675),(-675,0,-420)),0,0,2⟩
/-- Rotation entry 1987 in the panel certificates modulo 53. -/
noncomputable def e53x1987 : Entry := ⟨((-720,-120,315),(180,-765,120),(285,180,720)),0,0,7⟩
/-- Rotation entry 1988 in the panel certificates modulo 53. -/
noncomputable def e53x1988 : Entry := ⟨((-285,720,180),(180,-120,765),(-720,-315,120)),0,0,12⟩
/-- Rotation entry 1989 in the panel certificates modulo 53. -/
noncomputable def e53x1989 : Entry := ⟨((-120,-765,180),(-315,-120,-720),(-720,180,285)),0,0,18⟩
/-- Rotation entry 1990 in the panel certificates modulo 53. -/
noncomputable def e53x1990 : Entry := ⟨((-420,405,540),(405,660,-180),(-540,180,-555)),0,0,42⟩
/-- Rotation entry 1991 in the panel certificates modulo 53. -/
noncomputable def e53x1991 : Entry := ⟨((-540,-405,-420),(180,-660,405),(-555,180,540)),0,0,47⟩
/-- Rotation entry 1992 in the panel certificates modulo 53. -/
noncomputable def e53x1992 : Entry := ⟨((-660,-180,405),(-405,540,-420),(180,555,540)),0,0,53⟩
/-- Rotation entry 1993 in the panel certificates modulo 53. -/
noncomputable def e53x1993 : Entry := ⟨((-590,-530,55),(-170,265,730),(505,-530,310)),1,0,3⟩
/-- Rotation entry 1994 in the panel certificates modulo 53. -/
noncomputable def e53x1994 : Entry := ⟨((-455,-650,-50),(550,-350,-455),(-350,295,-650)),1,0,8⟩
/-- Rotation entry 1995 in the panel certificates modulo 53. -/
noncomputable def e53x1995 : Entry := ⟨((-530,265,-530),(310,730,55),(505,-170,-590)),1,0,14⟩
/-- Rotation entry 1996 in the panel certificates modulo 53. -/
noncomputable def e53x1996 : Entry := ⟨((-670,-310,-295),(-370,695,110),(215,230,-730)),1,0,21⟩
/-- Rotation entry 1997 in the panel certificates modulo 53. -/
noncomputable def e53x1997 : Entry := ⟨((-650,-455,-50),(-295,350,650),(350,-550,455)),1,0,22⟩
/-- Rotation entry 1998 in the panel certificates modulo 53. -/
noncomputable def e53x1998 : Entry := ⟨((-490,-370,-505),(430,-665,70),(-455,-230,610)),1,0,24⟩
/-- Rotation entry 1999 in the panel certificates modulo 53. -/
noncomputable def e53x1999 : Entry := ⟨((-610,-505,-70),(455,-490,-430),(230,-370,665)),1,0,32⟩
/-- Rotation entry 2000 in the panel certificates modulo 53. -/
noncomputable def e53x2000 : Entry := ⟨((-730,-295,110),(215,-670,-370),(230,-310,695)),1,0,34⟩
/-- Rotation entry 2001 in the panel certificates modulo 53. -/
noncomputable def e53x2001 : Entry := ⟨((-665,370,-230),(70,505,610),(430,490,-455)),1,0,48⟩
/-- Rotation entry 2002 in the panel certificates modulo 53. -/
noncomputable def e53x2002 : Entry := ⟨((-770,190,55),(70,55,790),(-185,-770,70)),1,0,54⟩
/-- Rotation entry 2003 in the panel certificates modulo 53. -/
noncomputable def e53x2003 : Entry := ⟨((-490,505,-370),(-430,70,665),(-455,-610,-230)),3,0,21⟩
/-- Rotation entry 2004 in the panel certificates modulo 53. -/
noncomputable def e53x2004 : Entry := ⟨((-590,-505,-170),(530,-530,-265),(55,-310,730)),3,0,24⟩
/-- Rotation entry 2005 in the panel certificates modulo 53. -/
noncomputable def e53x2005 : Entry := ⟨((-730,-110,-295),(230,-695,-310),(215,370,-670)),3,0,31⟩
/-- Rotation entry 2006 in the panel certificates modulo 53. -/
noncomputable def e53x2006 : Entry := ⟨((-790,55,-70),(55,-190,-770),(70,770,-185)),3,0,48⟩
/-- Rotation entry 2007 in the panel certificates modulo 53. -/
noncomputable def e53x2007 : Entry := ⟨((70,-790,55),(-185,-70,-770),(-770,-55,190)),3,0,52⟩
/-- Rotation entry 2008 in the panel certificates modulo 53. -/
noncomputable def e53x2008 : Entry := ⟨((-747,204,-180),(204,72,-765),(180,765,120)),0,1,9⟩
/-- Rotation entry 2009 in the panel certificates modulo 53. -/
noncomputable def e53x2009 : Entry := ⟨((-387,-216,660),(684,12,405),(-120,765,180)),0,1,16⟩
/-- Rotation entry 2010 in the panel certificates modulo 53. -/
noncomputable def e53x2010 : Entry := ⟨((-765,-120,-180),(-12,684,-405),(-216,387,660)),0,1,26⟩
/-- Rotation entry 2011 in the panel certificates modulo 53. -/
noncomputable def e53x2011 : Entry := ⟨((-579,-72,-540),(72,771,-180),(540,-180,-555)),0,1,31⟩
/-- Rotation entry 2012 in the panel certificates modulo 53. -/
noncomputable def e53x2012 : Entry := ⟨((-660,-405,-180),(216,-12,-765),(-387,684,-120)),0,1,54⟩
/-- Rotation entry 2013 in the panel certificates modulo 53. -/
noncomputable def e53x2013 : Entry := ⟨((-555,-468,-324),(540,-576,-93),(180,285,-720)),0,5,22⟩
/-- Rotation entry 2014 in the panel certificates modulo 53. -/
noncomputable def e53x2014 : Entry := ⟨((-430,-665,-70),(70,38,-791),(-665,434,-38)),3,5,26⟩
/-- Rotation entry 2015 in the panel certificates modulo 53. -/
noncomputable def e53x2015 : Entry := ⟨((-106,-583,530),(742,106,265),(-265,530,530)),1,1,0⟩
/-- Rotation entry 2016 in the panel certificates modulo 53. -/
noncomputable def e53x2016 : Entry := ⟨((-583,530,-106),(-106,-265,-742),(-530,-530,265)),1,3,0⟩
/-- Rotation entry 2017 in the panel certificates modulo 53. -/
noncomputable def e53x2017 : Entry := ⟨((106,-742,265),(530,265,530),(-583,106,530)),3,1,0⟩
/-- Rotation entry 2018 in the panel certificates modulo 53. -/
noncomputable def e53x2018 : Entry := ⟨((-583,106,-530),(530,265,-530),(-106,742,265)),4,1,0⟩
/-- Rotation entry 2019 in the panel certificates modulo 53. -/
noncomputable def e53x2019 : Entry := ⟨((-106,-530,583),(265,530,530),(-742,265,106)),4,3,0⟩
/-- Rotation entry 2020 in the panel certificates modulo 53. -/
noncomputable def e53x2020 : Entry := ⟨((-530,-106,-583),(530,265,-530),(265,-742,-106)),4,5,0⟩
/-- Rotation entry 2021 in the panel certificates modulo 53. -/
noncomputable def e53x2021 : Entry := ⟨((-720,-315,-120),(-285,720,-180),(180,-120,-765)),0,0,11⟩
/-- Rotation entry 2022 in the panel certificates modulo 53. -/
noncomputable def e53x2022 : Entry := ⟨((315,-720,120),(120,180,765),(-720,-285,180)),0,0,14⟩
/-- Rotation entry 2023 in the panel certificates modulo 53. -/
noncomputable def e53x2023 : Entry := ⟨((-180,-555,540),(-405,540,420),(-660,-180,-405)),0,0,36⟩
/-- Rotation entry 2024 in the panel certificates modulo 53. -/
noncomputable def e53x2024 : Entry := ⟨((-110,-730,295),(695,-230,-310),(-370,-215,-670)),3,0,37⟩
/-- Rotation entry 2025 in the panel certificates modulo 53. -/
noncomputable def e53x2025 : Entry := ⟨((-405,12,-684),(660,216,-387),(-180,765,120)),0,5,8⟩
/-- Rotation entry 2026 in the panel certificates modulo 53. -/
noncomputable def e53x2026 : Entry := ⟨((180,-720,-285),(-540,93,-576),(-555,-324,468)),0,5,26⟩
/-- Rotation entry 2027 in the panel certificates modulo 53. -/
noncomputable def e53x2027 : Entry := ⟨((-555,-540,180),(-540,579,72),(180,72,771)),0,5,50⟩
/-- Rotation entry 2028 in the panel certificates modulo 53. -/
noncomputable def e53x2028 : Entry := ⟨((530,-530,-265),(265,530,-530),(-530,-265,-530)),3,0,0⟩
/-- Rotation entry 2029 in the panel certificates modulo 53. -/
noncomputable def e53x2029 : Entry := ⟨((-265,-530,-530),(106,-583,530),(742,-106,-265)),4,4,0⟩
/-- Rotation entry 2030 in the panel certificates modulo 53. -/
noncomputable def e53x2030 : Entry := ⟨((-660,-180,405),(180,555,540),(-405,540,-420)),0,0,53⟩
/-- Rotation entry 2031 in the panel certificates modulo 53. -/
noncomputable def e53x2031 : Entry := ⟨((-730,-110,-295),(-215,-370,670),(-230,695,310)),3,0,31⟩
/-- Rotation entry 2032 in the panel certificates modulo 53. -/
noncomputable def e53x2032 : Entry := ⟨((-70,-770,185),(790,-55,70),(-55,190,770)),3,0,48⟩
/-- Rotation entry 2033 in the panel certificates modulo 53. -/
noncomputable def e53x2033 : Entry := ⟨((-69,-792,0),(792,-69,0),(0,0,795)),0,1,1⟩
/-- Rotation entry 2034 in the panel certificates modulo 53. -/
noncomputable def e53x2034 : Entry := ⟨((387,-684,120),(-216,12,765),(-660,-405,-180)),0,1,54⟩
/-- Rotation entry 2035 in the panel certificates modulo 53. -/
noncomputable def e53x2035 : Entry := ⟨((-120,-603,-504),(315,-504,528),(720,120,-315)),0,5,7⟩
/-- Rotation entry 2036 in the panel certificates modulo 53. -/
noncomputable def e53x2036 : Entry := ⟨((-285,-576,-468),(-180,540,-555),(720,-93,-324)),0,5,54⟩
/-- Rotation entry 2037 in the panel certificates modulo 53. -/
noncomputable def e53x2037 : Entry := ⟨((106,-742,265),(530,265,530),(583,-106,-530)),3,1,0⟩
/-- Rotation entry 2038 in the panel certificates modulo 53. -/
noncomputable def e53x2038 : Entry := ⟨((265,-742,-106),(-530,-106,-583),(-530,-265,530)),4,5,0⟩
/-- Rotation entry 2039 in the panel certificates modulo 53. -/
noncomputable def e53x2039 : Entry := ⟨((315,-720,120),(720,285,-180),(-120,-180,-765)),0,0,14⟩
/-- Rotation entry 2040 in the panel certificates modulo 53. -/
noncomputable def e53x2040 : Entry := ⟨((-420,-405,540),(-405,660,180),(540,180,555)),0,0,38⟩
/-- Rotation entry 2041 in the panel certificates modulo 53. -/
noncomputable def e53x2041 : Entry := ⟨((-555,-540,-180),(-180,405,-660),(-540,420,405)),0,0,48⟩
/-- Rotation entry 2042 in the panel certificates modulo 53. -/
noncomputable def e53x2042 : Entry := ⟨((-550,-350,455),(455,-650,50),(350,295,650)),3,0,10⟩
/-- Rotation entry 2043 in the panel certificates modulo 53. -/
noncomputable def e53x2043 : Entry := ⟨((-670,310,-295),(370,695,-110),(-215,230,730)),3,0,27⟩
/-- Rotation entry 2044 in the panel certificates modulo 53. -/
noncomputable def e53x2044 : Entry := ⟨((-770,-70,-185),(-55,790,-70),(190,-55,-770)),3,0,35⟩
/-- Rotation entry 2045 in the panel certificates modulo 53. -/
noncomputable def e53x2045 : Entry := ⟨((-405,-660,-180),(660,-432,99),(180,99,-768)),0,5,31⟩
/-- Rotation entry 2046 in the panel certificates modulo 53. -/
noncomputable def e53x2046 : Entry := ⟨((-730,55,-310),(295,-154,-722),(-110,-778,121)),3,5,7⟩
/-- Rotation entry 2047 in the panel certificates modulo 53. -/
noncomputable def e53x2047 : Entry := ⟨((-530,-265,530),(-530,530,-265),(265,530,530)),4,0,0⟩
/-- Rotation entry 2048 in the panel certificates modulo 53. -/
noncomputable def e53x2048 : Entry := ⟨((0,0,795),(636,-477,0),(-477,-636,0)),0,1,0⟩
/-- Rotation entry 2049 in the panel certificates modulo 53. -/
noncomputable def e53x2049 : Entry := ⟨((265,-106,742),(-530,530,265),(-530,-583,106)),3,5,0⟩
/-- Rotation entry 2050 in the panel certificates modulo 53. -/
noncomputable def e53x2050 : Entry := ⟨((-530,530,265),(530,583,-106),(265,-106,742)),3,5,0⟩
/-- Rotation entry 2051 in the panel certificates modulo 53. -/
noncomputable def e53x2051 : Entry := ⟨((-720,-315,120),(-180,120,-765),(285,-720,-180)),0,0,12⟩
/-- Rotation entry 2052 in the panel certificates modulo 53. -/
noncomputable def e53x2052 : Entry := ⟨((-180,-720,285),(120,-315,-720),(765,-120,180)),0,0,24⟩
/-- Rotation entry 2053 in the panel certificates modulo 53. -/
noncomputable def e53x2053 : Entry := ⟨((405,-420,540),(180,-540,-555),(-660,-405,180)),0,0,37⟩
/-- Rotation entry 2054 in the panel certificates modulo 53. -/
noncomputable def e53x2054 : Entry := ⟨((-405,-12,684),(660,-216,387),(180,765,120)),0,5,9⟩
/-- Rotation entry 2055 in the panel certificates modulo 53. -/
noncomputable def e53x2055 : Entry := ⟨((70,-430,-665),(185,658,-406),(-770,119,-158)),3,5,8⟩
/-- Rotation entry 2056 in the panel certificates modulo 53. -/
noncomputable def e53x2056 : Entry := ⟨((-265,530,530),(530,530,-265),(-530,265,-530)),1,0,0⟩
/-- Rotation entry 2057 in the panel certificates modulo 53. -/
noncomputable def e53x2057 : Entry := ⟨((-530,-265,-530),(-265,-530,530),(-530,530,265)),3,0,0⟩
/-- Rotation entry 2058 in the panel certificates modulo 53. -/
noncomputable def e53x2058 : Entry := ⟨((-530,-265,530),(-265,-530,-530),(530,-530,265)),4,0,0⟩
/-- Rotation entry 2059 in the panel certificates modulo 53. -/
noncomputable def e53x2059 : Entry := ⟨((-530,265,-530),(530,-106,-583),(-265,-742,-106)),1,5,0⟩
/-- Rotation entry 2060 in the panel certificates modulo 53. -/
noncomputable def e53x2060 : Entry := ⟨((-636,-477,0),(477,-636,0),(0,0,-795)),0,4,0⟩
/-- Rotation entry 2061 in the panel certificates modulo 53. -/
noncomputable def e53x2061 : Entry := ⟨((-720,315,-120),(180,120,-765),(-285,-720,-180)),0,0,5⟩
/-- Rotation entry 2062 in the panel certificates modulo 53. -/
noncomputable def e53x2062 : Entry := ⟨((-765,180,-120),(-120,-720,-315),(-180,-285,720)),0,0,22⟩
/-- Rotation entry 2063 in the panel certificates modulo 53. -/
noncomputable def e53x2063 : Entry := ⟨((555,-180,540),(180,-660,-405),(-540,-405,420)),0,0,44⟩
/-- Rotation entry 2064 in the panel certificates modulo 53. -/
noncomputable def e53x2064 : Entry := ⟨((-180,-660,-405),(-540,405,-420),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 2065 in the panel certificates modulo 53. -/
noncomputable def e53x2065 : Entry := ⟨((-180,-540,555),(660,-405,-180),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 2066 in the panel certificates modulo 53. -/
noncomputable def e53x2066 : Entry := ⟨((-170,265,730),(590,530,-55),(-505,530,-310)),1,0,3⟩
/-- Rotation entry 2067 in the panel certificates modulo 53. -/
noncomputable def e53x2067 : Entry := ⟨((-670,-295,-310),(215,-730,230),(-370,110,695)),1,0,23⟩
/-- Rotation entry 2068 in the panel certificates modulo 53. -/
noncomputable def e53x2068 : Entry := ⟨((55,310,730),(-590,505,-170),(-530,-530,265)),1,0,26⟩
/-- Rotation entry 2069 in the panel certificates modulo 53. -/
noncomputable def e53x2069 : Entry := ⟨((-490,-505,-370),(455,-610,230),(-430,-70,665)),1,0,27⟩
/-- Rotation entry 2070 in the panel certificates modulo 53. -/
noncomputable def e53x2070 : Entry := ⟨((530,-265,530),(55,730,310),(-590,-170,505)),1,0,28⟩
/-- Rotation entry 2071 in the panel certificates modulo 53. -/
noncomputable def e53x2071 : Entry := ⟨((-530,-590,55),(265,-170,730),(530,-505,-310)),1,0,30⟩
/-- Rotation entry 2072 in the panel certificates modulo 53. -/
noncomputable def e53x2072 : Entry := ⟨((55,70,790),(770,185,-70),(190,-770,55)),1,0,31⟩
/-- Rotation entry 2073 in the panel certificates modulo 53. -/
noncomputable def e53x2073 : Entry := ⟨((-405,252,636),(420,675,0),(540,-336,477)),0,5,4⟩
/-- Rotation entry 2074 in the panel certificates modulo 53. -/
noncomputable def e53x2074 : Entry := ⟨((315,-504,528),(-120,-603,-504),(-720,-120,315)),0,5,7⟩
/-- Rotation entry 2075 in the panel certificates modulo 53. -/
noncomputable def e53x2075 : Entry := ⟨((285,-684,288),(-180,-363,-684),(-720,-180,285)),0,5,16⟩
/-- Rotation entry 2076 in the panel certificates modulo 53. -/
noncomputable def e53x2076 : Entry := ⟨((-555,540,-180),(180,-72,-771),(-540,-579,-72)),0,5,43⟩
/-- Rotation entry 2077 in the panel certificates modulo 53. -/
noncomputable def e53x2077 : Entry := ⟨((180,72,771),(-540,579,72),(-555,-540,180)),0,5,50⟩
/-- Rotation entry 2078 in the panel certificates modulo 53. -/
noncomputable def e53x2078 : Entry := ⟨((285,-468,576),(-180,555,540),(-720,-324,93)),0,5,52⟩
/-- Rotation entry 2079 in the panel certificates modulo 53. -/
noncomputable def e53x2079 : Entry := ⟨((110,-334,713),(730,313,34),(-295,650,350)),1,5,25⟩
/-- Rotation entry 2080 in the panel certificates modulo 53. -/
noncomputable def e53x2080 : Entry := ⟨((530,530,265),(530,-265,-530),(-265,530,-530)),2,0,0⟩
/-- Rotation entry 2081 in the panel certificates modulo 53. -/
noncomputable def e53x2081 : Entry := ⟨((0,0,795),(636,-477,0),(477,636,0)),0,1,0⟩
/-- Rotation entry 2082 in the panel certificates modulo 53. -/
noncomputable def e53x2082 : Entry := ⟨((0,477,636),(0,636,-477),(795,0,0)),0,5,0⟩
/-- Rotation entry 2083 in the panel certificates modulo 53. -/
noncomputable def e53x2083 : Entry := ⟨((0,795,0),(675,0,-420),(420,0,675)),0,0,3⟩
/-- Rotation entry 2084 in the panel certificates modulo 53. -/
noncomputable def e53x2084 : Entry := ⟨((0,0,795),(-420,-675,0),(-675,420,0)),0,0,4⟩
/-- Rotation entry 2085 in the panel certificates modulo 53. -/
noncomputable def e53x2085 : Entry := ⟨((-180,-120,765),(-720,315,-120),(285,720,180)),0,0,5⟩
/-- Rotation entry 2086 in the panel certificates modulo 53. -/
noncomputable def e53x2086 : Entry := ⟨((285,180,720),(720,120,-315),(180,-765,120)),0,0,7⟩
/-- Rotation entry 2087 in the panel certificates modulo 53. -/
noncomputable def e53x2087 : Entry := ⟨((-180,765,120),(285,180,-720),(-720,-120,-315)),0,0,8⟩
/-- Rotation entry 2088 in the panel certificates modulo 53. -/
noncomputable def e53x2088 : Entry := ⟨((180,765,120),(720,-120,-315),(-285,180,-720)),0,0,9⟩
/-- Rotation entry 2089 in the panel certificates modulo 53. -/
noncomputable def e53x2089 : Entry := ⟨((180,765,-120),(285,-180,-720),(-720,120,-315)),0,0,10⟩
/-- Rotation entry 2090 in the panel certificates modulo 53. -/
noncomputable def e53x2090 : Entry := ⟨((-285,720,-180),(-720,-315,-120),(-180,120,765)),0,0,11⟩
/-- Rotation entry 2091 in the panel certificates modulo 53. -/
noncomputable def e53x2091 : Entry := ⟨((-315,720,120),(-720,-285,-180),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 2092 in the panel certificates modulo 53. -/
noncomputable def e53x2092 : Entry := ⟨((315,120,720),(-720,180,285),(-120,-765,180)),0,0,18⟩
/-- Rotation entry 2093 in the panel certificates modulo 53. -/
noncomputable def e53x2093 : Entry := ⟨((180,285,720),(765,-180,-120),(120,720,-315)),0,0,21⟩
/-- Rotation entry 2094 in the panel certificates modulo 53. -/
noncomputable def e53x2094 : Entry := ⟨((-180,-285,720),(-765,180,-120),(120,720,315)),0,0,22⟩
/-- Rotation entry 2095 in the panel certificates modulo 53. -/
noncomputable def e53x2095 : Entry := ⟨((120,-315,720),(-765,120,180),(180,720,285)),0,0,23⟩
/-- Rotation entry 2096 in the panel certificates modulo 53. -/
noncomputable def e53x2096 : Entry := ⟨((-120,720,315),(-180,285,-720),(765,180,-120)),0,0,27⟩
/-- Rotation entry 2097 in the panel certificates modulo 53. -/
noncomputable def e53x2097 : Entry := ⟨((-120,720,-315),(180,-285,-720),(765,180,120)),0,0,28⟩
/-- Rotation entry 2098 in the panel certificates modulo 53. -/
noncomputable def e53x2098 : Entry := ⟨((180,540,555),(660,-405,180),(-405,-420,540)),0,0,32⟩
/-- Rotation entry 2099 in the panel certificates modulo 53. -/
noncomputable def e53x2099 : Entry := ⟨((-420,540,405),(-405,180,-660),(-540,-555,180)),0,0,35⟩
/-- Rotation entry 2100 in the panel certificates modulo 53. -/
noncomputable def e53x2100 : Entry := ⟨((-405,540,420),(-180,-555,540),(660,180,405)),0,0,36⟩
/-- Rotation entry 2101 in the panel certificates modulo 53. -/
noncomputable def e53x2101 : Entry := ⟨((-405,660,180),(-420,-405,540),(-540,-180,-555)),0,0,38⟩
/-- Rotation entry 2102 in the panel certificates modulo 53. -/
noncomputable def e53x2102 : Entry := ⟨((420,405,540),(-540,-180,555),(-405,660,-180)),0,0,39⟩
/-- Rotation entry 2103 in the panel certificates modulo 53. -/
noncomputable def e53x2103 : Entry := ⟨((405,660,-180),(-540,180,-555),(420,-405,-540)),0,0,42⟩
/-- Rotation entry 2104 in the panel certificates modulo 53. -/
noncomputable def e53x2104 : Entry := ⟨((-555,540,180),(180,405,-660),(540,420,405)),0,0,45⟩
/-- Rotation entry 2105 in the panel certificates modulo 53. -/
noncomputable def e53x2105 : Entry := ⟨((180,-405,660),(540,-420,-405),(555,540,180)),0,0,48⟩
/-- Rotation entry 2106 in the panel certificates modulo 53. -/
noncomputable def e53x2106 : Entry := ⟨((180,540,-555),(-405,-420,-540),(-660,405,180)),0,0,51⟩
/-- Rotation entry 2107 in the panel certificates modulo 53. -/
noncomputable def e53x2107 : Entry := ⟨((180,555,540),(-660,-180,405),(405,-540,420)),0,0,53⟩
/-- Rotation entry 2108 in the panel certificates modulo 53. -/
noncomputable def e53x2108 : Entry := ⟨((660,405,180),(405,-420,-540),(180,-540,555)),0,0,54⟩
/-- Rotation entry 2109 in the panel certificates modulo 53. -/
noncomputable def e53x2109 : Entry := ⟨((-590,530,-55),(-505,-530,310),(170,265,730)),4,0,2⟩
/-- Rotation entry 2110 in the panel certificates modulo 53. -/
noncomputable def e53x2110 : Entry := ⟨((-455,50,650),(-350,650,-295),(550,455,350)),4,0,6⟩
/-- Rotation entry 2111 in the panel certificates modulo 53. -/
noncomputable def e53x2111 : Entry := ⟨((455,-350,550),(650,295,-350),(-50,650,455)),4,0,15⟩
/-- Rotation entry 2112 in the panel certificates modulo 53. -/
noncomputable def e53x2112 : Entry := ⟨((295,650,350),(-350,455,-550),(-650,50,455)),4,0,24⟩
/-- Rotation entry 2113 in the panel certificates modulo 53. -/
noncomputable def e53x2113 : Entry := ⟨((215,730,-230),(670,-295,-310),(370,110,695)),4,0,26⟩
/-- Rotation entry 2114 in the panel certificates modulo 53. -/
noncomputable def e53x2114 : Entry := ⟨((-505,610,70),(-370,-230,-665),(490,455,-430)),4,0,31⟩
/-- Rotation entry 2115 in the panel certificates modulo 53. -/
noncomputable def e53x2115 : Entry := ⟨((-610,505,70),(230,370,-665),(455,490,430)),4,0,37⟩
/-- Rotation entry 2116 in the panel certificates modulo 53. -/
noncomputable def e53x2116 : Entry := ⟨((505,-70,-610),(490,-430,455),(370,665,230)),4,0,40⟩
/-- Rotation entry 2117 in the panel certificates modulo 53. -/
noncomputable def e53x2117 : Entry := ⟨((190,-55,770),(55,-790,-70),(770,70,-185)),4,0,41⟩
/-- Rotation entry 2118 in the panel certificates modulo 53. -/
noncomputable def e53x2118 : Entry := ⟨((295,110,-730),(670,-370,215),(310,695,230)),4,0,46⟩
/-- Rotation entry 2119 in the panel certificates modulo 53. -/
noncomputable def e53x2119 : Entry := ⟨((120,765,180),(684,-12,-405),(387,-216,660)),0,4,17⟩
/-- Rotation entry 2120 in the panel certificates modulo 53. -/
noncomputable def e53x2120 : Entry := ⟨((-477,636,0),(336,252,-675),(540,405,420)),0,4,47⟩
/-- Rotation entry 2121 in the panel certificates modulo 53. -/
noncomputable def e53x2121 : Entry := ⟨((-99,432,-660),(-768,99,180),(180,660,405)),0,4,49⟩
/-- Rotation entry 2122 in the panel certificates modulo 53. -/
noncomputable def e53x2122 : Entry := ⟨((106,742,-265),(-583,-106,-530),(-530,265,530)),2,4,0⟩
/-- Rotation entry 2123 in the panel certificates modulo 53. -/
noncomputable def e53x2123 : Entry := ⟨((120,-180,765),(-720,285,180),(315,720,120)),0,0,20⟩
/-- Rotation entry 2124 in the panel certificates modulo 53. -/
noncomputable def e53x2124 : Entry := ⟨((-555,540,180),(-180,-405,660),(540,420,405)),0,0,45⟩
/-- Rotation entry 2125 in the panel certificates modulo 53. -/
noncomputable def e53x2125 : Entry := ⟨((-350,650,-295),(-455,50,650),(550,455,350)),4,0,6⟩
/-- Rotation entry 2126 in the panel certificates modulo 53. -/
noncomputable def e53x2126 : Entry := ⟨((650,295,-350),(455,-350,550),(50,-650,-455)),4,0,15⟩
/-- Rotation entry 2127 in the panel certificates modulo 53. -/
noncomputable def e53x2127 : Entry := ⟨((-295,670,310),(-110,-370,695),(730,215,230)),4,0,18⟩
/-- Rotation entry 2128 in the panel certificates modulo 53. -/
noncomputable def e53x2128 : Entry := ⟨((215,670,370),(-730,295,-110),(230,310,-695)),4,0,35⟩
/-- Rotation entry 2129 in the panel certificates modulo 53. -/
noncomputable def e53x2129 : Entry := ⟨((-295,730,-110),(-310,-230,-695),(-670,-215,370)),4,0,48⟩
/-- Rotation entry 2130 in the panel certificates modulo 53. -/
noncomputable def e53x2130 : Entry := ⟨((336,477,540),(252,-636,405),(-675,0,420)),0,4,3⟩
/-- Rotation entry 2131 in the panel certificates modulo 53. -/
noncomputable def e53x2131 : Entry := ⟨((-69,792,0),(-792,-69,0),(0,0,795)),0,4,4⟩
/-- Rotation entry 2132 in the panel certificates modulo 53. -/
noncomputable def e53x2132 : Entry := ⟨((-336,648,-315),(-27,336,720),(720,315,-120)),0,4,12⟩
/-- Rotation entry 2133 in the panel certificates modulo 53. -/
noncomputable def e53x2133 : Entry := ⟨((180,285,-720),(-363,684,180),(684,288,285)),0,4,22⟩
/-- Rotation entry 2134 in the panel certificates modulo 53. -/
noncomputable def e53x2134 : Entry := ⟨((12,684,-405),(-216,-387,-660),(-765,120,180)),0,4,23⟩
/-- Rotation entry 2135 in the panel certificates modulo 53. -/
noncomputable def e53x2135 : Entry := ⟨((771,72,180),(-72,-579,540),(180,-540,-555)),0,4,37⟩
/-- Rotation entry 2136 in the panel certificates modulo 53. -/
noncomputable def e53x2136 : Entry := ⟨((553,-154,-550),(-550,-350,-455),(-154,697,-350)),4,4,9⟩
/-- Rotation entry 2137 in the panel certificates modulo 53. -/
noncomputable def e53x2137 : Entry := ⟨((761,202,-110),(2,-386,-695),(230,-665,370)),4,4,52⟩
/-- Rotation entry 2138 in the panel certificates modulo 53. -/
noncomputable def e53x2138 : Entry := ⟨((-55,310,730),(-590,-505,170),(-530,530,-265)),4,0,23⟩
/-- Rotation entry 2139 in the panel certificates modulo 53. -/
noncomputable def e53x2139 : Entry := ⟨((747,204,-180),(180,-765,-120),(204,-72,765)),0,4,8⟩
/-- Rotation entry 2140 in the panel certificates modulo 53. -/
noncomputable def e53x2140 : Entry := ⟨((-106,530,583),(265,-530,530),(742,265,-106)),2,3,0⟩
/-- Rotation entry 2141 in the panel certificates modulo 53. -/
noncomputable def e53x2141 : Entry := ⟨((120,315,-720),(765,120,180),(-180,720,285)),0,0,26⟩
/-- Rotation entry 2142 in the panel certificates modulo 53. -/
noncomputable def e53x2142 : Entry := ⟨((530,265,-530),(-310,730,55),(505,170,590)),4,0,19⟩
/-- Rotation entry 2143 in the panel certificates modulo 53. -/
noncomputable def e53x2143 : Entry := ⟨((675,0,-420),(252,-636,405),(-336,-477,-540)),0,4,3⟩
/-- Rotation entry 2144 in the panel certificates modulo 53. -/
noncomputable def e53x2144 : Entry := ⟨((432,99,-660),(-99,-768,-180),(-660,180,-405)),0,4,52⟩
/-- Rotation entry 2145 in the panel certificates modulo 53. -/
noncomputable def e53x2145 : Entry := ⟨((0,636,-477),(0,-477,-636),(-795,0,0)),0,5,0⟩
/-- Rotation entry 2146 in the panel certificates modulo 53. -/
noncomputable def e53x2146 : Entry := ⟨((-180,285,720),(765,180,120),(-120,720,-315)),0,0,28⟩
/-- Rotation entry 2147 in the panel certificates modulo 53. -/
noncomputable def e53x2147 : Entry := ⟨((504,603,120),(-528,504,-315),(-315,120,720)),0,4,15⟩
/-- Rotation entry 2148 in the panel certificates modulo 53. -/
noncomputable def e53x2148 : Entry := ⟨((-158,119,770),(-665,-430,-70),(-406,658,-185)),4,4,17⟩
/-- Rotation entry 2149 in the panel certificates modulo 53. -/
noncomputable def e53x2149 : Entry := ⟨((-490,505,370),(-455,-610,230),(-430,70,-665)),4,0,22⟩
/-- Rotation entry 2150 in the panel certificates modulo 53. -/
noncomputable def e53x2150 : Entry := ⟨((504,603,120),(-528,504,-315),(315,-120,-720)),0,4,15⟩
/-- Rotation entry 2151 in the panel certificates modulo 53. -/
noncomputable def e53x2151 : Entry := ⟨((455,610,-230),(-638,359,-310),(-134,362,695)),4,4,22⟩
/-- Rotation entry 2152 in the panel certificates modulo 53. -/
noncomputable def e53x2152 : Entry := ⟨((-540,555,180),(-420,-540,405),(-405,-180,-660)),0,0,40⟩
/-- Rotation entry 2153 in the panel certificates modulo 53. -/
noncomputable def e53x2153 : Entry := ⟨((-555,180,540),(-540,-405,-420),(-180,660,-405)),0,0,47⟩
/-- Rotation entry 2154 in the panel certificates modulo 53. -/
noncomputable def e53x2154 : Entry := ⟨((-432,-99,660),(-660,180,-405),(99,768,180)),0,4,52⟩
/-- Rotation entry 2155 in the panel certificates modulo 53. -/
noncomputable def e53x2155 : Entry := ⟨((0,795,0),(477,0,636),(-636,0,477)),0,2,0⟩
/-- Rotation entry 2156 in the panel certificates modulo 53. -/
noncomputable def e53x2156 : Entry := ⟨((550,350,455),(350,295,-650),(-455,650,50)),4,0,9⟩
/-- Rotation entry 2157 in the panel certificates modulo 53. -/
noncomputable def e53x2157 : Entry := ⟨((-455,350,-550),(50,-650,-455),(650,295,-350)),4,0,15⟩
/-- Rotation entry 2158 in the panel certificates modulo 53. -/
noncomputable def e53x2158 : Entry := ⟨((-310,730,55),(-505,-170,-590),(530,265,-530)),4,0,19⟩
/-- Rotation entry 2159 in the panel certificates modulo 53. -/
noncomputable def e53x2159 : Entry := ⟨((765,-120,180),(-216,-387,660),(12,684,405)),0,4,24⟩
/-- Rotation entry 2160 in the panel certificates modulo 53. -/
noncomputable def e53x2160 : Entry := ⟨((-93,324,-720),(-540,-555,-180),(-576,468,285)),0,4,41⟩
/-- Rotation entry 2161 in the panel certificates modulo 53. -/
noncomputable def e53x2161 : Entry := ⟨((540,405,-420),(-336,-252,-675),(-477,636,0)),0,4,44⟩
/-- Rotation entry 2162 in the panel certificates modulo 53. -/
noncomputable def e53x2162 : Entry := ⟨((-540,405,420),(-180,-660,405),(-555,-180,-540)),0,0,46⟩
/-- Rotation entry 2163 in the panel certificates modulo 53. -/
noncomputable def e53x2163 : Entry := ⟨((-540,405,-420),(-180,-660,-405),(555,180,-540)),0,0,49⟩
/-- Rotation entry 2164 in the panel certificates modulo 53. -/
noncomputable def e53x2164 : Entry := ⟨((540,477,-336),(405,-636,-252),(-420,0,-675)),0,6,3⟩
/-- Rotation entry 2165 in the panel certificates modulo 53. -/
noncomputable def e53x2165 : Entry := ⟨((765,-72,-204),(180,-204,747),(120,765,180)),0,6,17⟩
/-- Rotation entry 2166 in the panel certificates modulo 53. -/
noncomputable def e53x2166 : Entry := ⟨((-180,747,204),(-765,-204,72),(120,-180,765)),0,6,20⟩
/-- Rotation entry 2167 in the panel certificates modulo 53. -/
noncomputable def e53x2167 : Entry := ⟨((180,720,-285),(-540,-93,-576),(555,-324,-468)),0,6,24⟩
/-- Rotation entry 2168 in the panel certificates modulo 53. -/
noncomputable def e53x2168 : Entry := ⟨((0,477,-636),(420,-540,-405),(-675,-336,-252)),0,6,35⟩
/-- Rotation entry 2169 in the panel certificates modulo 53. -/
noncomputable def e53x2169 : Entry := ⟨((660,-99,432),(405,-180,-660),(180,768,-99)),0,6,41⟩
/-- Rotation entry 2170 in the panel certificates modulo 53. -/
noncomputable def e53x2170 : Entry := ⟨((180,771,72),(540,-72,-579),(555,-180,540)),0,6,44⟩
/-- Rotation entry 2171 in the panel certificates modulo 53. -/
noncomputable def e53x2171 : Entry := ⟨((-540,552,189),(420,189,648),(405,540,-420)),0,6,52⟩
/-- Rotation entry 2172 in the panel certificates modulo 53. -/
noncomputable def e53x2172 : Entry := ⟨((-530,530,-265),(-106,265,742),(583,530,-106)),4,2,0⟩
/-- Rotation entry 2173 in the panel certificates modulo 53. -/
noncomputable def e53x2173 : Entry := ⟨((180,720,285),(765,-120,-180),(-120,315,-720)),0,0,23⟩
/-- Rotation entry 2174 in the panel certificates modulo 53. -/
noncomputable def e53x2174 : Entry := ⟨((420,540,405),(405,180,-660),(-540,555,-180)),0,0,34⟩
/-- Rotation entry 2175 in the panel certificates modulo 53. -/
noncomputable def e53x2175 : Entry := ⟨((-650,455,50),(350,550,-455),(295,350,650)),4,0,27⟩
/-- Rotation entry 2176 in the panel certificates modulo 53. -/
noncomputable def e53x2176 : Entry := ⟨((455,490,430),(230,370,-665),(-610,505,70)),4,0,37⟩
/-- Rotation entry 2177 in the panel certificates modulo 53. -/
noncomputable def e53x2177 : Entry := ⟨((670,50,425),(-425,170,650),(50,775,-170)),4,0,43⟩
/-- Rotation entry 2178 in the panel certificates modulo 53. -/
noncomputable def e53x2178 : Entry := ⟨((-180,765,-120),(-405,12,684),(-660,-216,-387)),0,6,7⟩
/-- Rotation entry 2179 in the panel certificates modulo 53. -/
noncomputable def e53x2179 : Entry := ⟨((-180,771,72),(-555,-180,540),(-540,-72,-579)),0,6,49⟩
/-- Rotation entry 2180 in the panel certificates modulo 53. -/
noncomputable def e53x2180 : Entry := ⟨((420,189,648),(540,-552,-189),(-405,-540,420)),0,6,52⟩
/-- Rotation entry 2181 in the panel certificates modulo 53. -/
noncomputable def e53x2181 : Entry := ⟨((670,71,422),(370,-490,-505),(215,622,-446)),4,6,17⟩
/-- Rotation entry 2182 in the panel certificates modulo 53. -/
noncomputable def e53x2182 : Entry := ⟨((-120,765,180),(720,180,-285),(-315,120,-720)),0,0,16⟩
/-- Rotation entry 2183 in the panel certificates modulo 53. -/
noncomputable def e53x2183 : Entry := ⟨((-315,120,720),(-720,-180,-285),(120,-765,180)),0,0,15⟩
/-- Rotation entry 2184 in the panel certificates modulo 53. -/
noncomputable def e53x2184 : Entry := ⟨((70,770,185),(-55,190,-770),(790,-55,-70)),4,0,50⟩
/-- Rotation entry 2185 in the panel certificates modulo 53. -/
noncomputable def e53x2185 : Entry := ⟨((-315,528,-504),(720,315,-120),(-120,504,603)),0,6,12⟩
/-- Rotation entry 2186 in the panel certificates modulo 53. -/
noncomputable def e53x2186 : Entry := ⟨((-660,387,216),(-180,120,-765),(405,684,12)),0,5,12⟩
/-- Rotation entry 2187 in the panel certificates modulo 53. -/
noncomputable def e53x2187 : Entry := ⟨((285,684,-288),(180,-363,-684),(-720,180,-285)),0,5,17⟩
/-- Rotation entry 2188 in the panel certificates modulo 53. -/
noncomputable def e53x2188 : Entry := ⟨((-120,315,720),(315,-648,336),(720,336,-27)),0,5,24⟩
/-- Rotation entry 2189 in the panel certificates modulo 53. -/
noncomputable def e53x2189 : Entry := ⟨((765,216,-12),(-120,387,-684),(-180,660,405)),0,5,44⟩
/-- Rotation entry 2190 in the panel certificates modulo 53. -/
noncomputable def e53x2190 : Entry := ⟨((120,387,-684),(765,-216,12),(180,660,405)),0,5,49⟩
/-- Rotation entry 2191 in the panel certificates modulo 53. -/
noncomputable def e53x2191 : Entry := ⟨((-555,324,468),(-540,-93,-576),(-180,-720,285)),0,6,24⟩
/-- Rotation entry 2192 in the panel certificates modulo 53. -/
noncomputable def e53x2192 : Entry := ⟨((120,180,765),(315,-720,120),(720,285,-180)),0,0,14⟩
/-- Rotation entry 2193 in the panel certificates modulo 53. -/
noncomputable def e53x2193 : Entry := ⟨((-120,720,315),(765,180,-120),(-180,285,-720)),0,0,27⟩
/-- Rotation entry 2194 in the panel certificates modulo 53. -/
noncomputable def e53x2194 : Entry := ⟨((180,540,555),(405,420,-540),(-660,405,-180)),0,0,32⟩
/-- Rotation entry 2195 in the panel certificates modulo 53. -/
noncomputable def e53x2195 : Entry := ⟨((180,405,660),(540,420,-405),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 2196 in the panel certificates modulo 53. -/
noncomputable def e53x2196 : Entry := ⟨((-660,180,-405),(-405,-540,420),(-180,555,540)),0,0,52⟩
/-- Rotation entry 2197 in the panel certificates modulo 53. -/
noncomputable def e53x2197 : Entry := ⟨((-55,530,590),(-730,-265,170),(-310,530,-505)),1,0,2⟩
/-- Rotation entry 2198 in the panel certificates modulo 53. -/
noncomputable def e53x2198 : Entry := ⟨((-265,530,530),(170,-505,590),(-730,-310,-55)),1,0,6⟩
/-- Rotation entry 2199 in the panel certificates modulo 53. -/
noncomputable def e53x2199 : Entry := ⟨((310,670,295),(695,-370,110),(-230,-215,730)),1,0,7⟩
/-- Rotation entry 2200 in the panel certificates modulo 53. -/
noncomputable def e53x2200 : Entry := ⟨((505,370,490),(70,-665,430),(610,-230,-455)),1,0,12⟩
/-- Rotation entry 2201 in the panel certificates modulo 53. -/
noncomputable def e53x2201 : Entry := ⟨((-230,610,-455),(-665,70,430),(370,505,490)),1,0,19⟩
/-- Rotation entry 2202 in the panel certificates modulo 53. -/
noncomputable def e53x2202 : Entry := ⟨((-455,-230,610),(-490,-370,-505),(-430,665,-70)),1,0,24⟩
/-- Rotation entry 2203 in the panel certificates modulo 53. -/
noncomputable def e53x2203 : Entry := ⟨((-295,650,350),(350,455,-550),(-650,-50,-455)),1,0,25⟩
/-- Rotation entry 2204 in the panel certificates modulo 53. -/
noncomputable def e53x2204 : Entry := ⟨((265,730,-170),(530,-310,-505),(-530,55,-590)),1,0,29⟩
/-- Rotation entry 2205 in the panel certificates modulo 53. -/
noncomputable def e53x2205 : Entry := ⟨((-670,425,50),(50,170,-775),(425,650,170)),1,0,44⟩
/-- Rotation entry 2206 in the panel certificates modulo 53. -/
noncomputable def e53x2206 : Entry := ⟨((110,370,695),(-730,-215,230),(-295,670,-310)),3,0,17⟩
/-- Rotation entry 2207 in the panel certificates modulo 53. -/
noncomputable def e53x2207 : Entry := ⟨((-370,-110,695),(-215,-730,-230),(-670,295,-310)),3,0,25⟩
/-- Rotation entry 2208 in the panel certificates modulo 53. -/
noncomputable def e53x2208 : Entry := ⟨((-455,230,610),(490,-370,505),(430,665,70)),3,0,26⟩
/-- Rotation entry 2209 in the panel certificates modulo 53. -/
noncomputable def e53x2209 : Entry := ⟨((-505,610,-70),(370,230,-665),(490,455,430)),3,0,42⟩
/-- Rotation entry 2210 in the panel certificates modulo 53. -/
noncomputable def e53x2210 : Entry := ⟨((310,695,-230),(295,110,730),(-670,370,215)),3,0,49⟩
/-- Rotation entry 2211 in the panel certificates modulo 53. -/
noncomputable def e53x2211 : Entry := ⟨((-650,50,455),(-295,-650,-350),(-350,455,-550)),4,0,24⟩
/-- Rotation entry 2212 in the panel certificates modulo 53. -/
noncomputable def e53x2212 : Entry := ⟨((430,665,-70),(490,-370,-505),(-455,230,-610)),4,0,25⟩
/-- Rotation entry 2213 in the panel certificates modulo 53. -/
noncomputable def e53x2213 : Entry := ⟨((336,-315,648),(-720,-120,315),(27,720,336)),0,2,7⟩
/-- Rotation entry 2214 in the panel certificates modulo 53. -/
noncomputable def e53x2214 : Entry := ⟨((-747,180,204),(-204,-765,-72),(-180,120,-765)),0,2,12⟩
/-- Rotation entry 2215 in the panel certificates modulo 53. -/
noncomputable def e53x2215 : Entry := ⟨((-120,180,765),(684,405,12),(-387,660,-216)),0,2,19⟩
/-- Rotation entry 2216 in the panel certificates modulo 53. -/
noncomputable def e53x2216 : Entry := ⟨((180,720,-285),(-363,-180,-684),(-684,285,288)),0,2,24⟩
/-- Rotation entry 2217 in the panel certificates modulo 53. -/
noncomputable def e53x2217 : Entry := ⟨((-180,720,285),(-363,180,-684),(-684,-285,288)),0,2,26⟩
/-- Rotation entry 2218 in the panel certificates modulo 53. -/
noncomputable def e53x2218 : Entry := ⟨((252,675,336),(636,0,-477),(405,-420,540)),0,2,37⟩
/-- Rotation entry 2219 in the panel certificates modulo 53. -/
noncomputable def e53x2219 : Entry := ⟨((648,420,189),(420,-405,-540),(-189,540,-552)),0,2,42⟩
/-- Rotation entry 2220 in the panel certificates modulo 53. -/
noncomputable def e53x2220 : Entry := ⟨((-468,285,576),(-324,-720,93),(555,-180,540)),0,2,44⟩
/-- Rotation entry 2221 in the panel certificates modulo 53. -/
noncomputable def e53x2221 : Entry := ⟨((-540,420,405),(477,0,636),(336,675,-252)),0,2,48⟩
/-- Rotation entry 2222 in the panel certificates modulo 53. -/
noncomputable def e53x2222 : Entry := ⟨((-189,420,648),(-552,-540,189),(-540,405,-420)),0,2,49⟩
/-- Rotation entry 2223 in the panel certificates modulo 53. -/
noncomputable def e53x2223 : Entry := ⟨((310,530,505),(551,-530,218),(-482,-265,574)),3,2,2⟩
/-- Rotation entry 2224 in the panel certificates modulo 53. -/
noncomputable def e53x2224 : Entry := ⟨((-434,665,38),(-665,-430,-70),(-38,-70,791)),4,2,17⟩
/-- Rotation entry 2225 in the panel certificates modulo 53. -/
noncomputable def e53x2225 : Entry := ⟨((650,295,-350),(394,-670,167),(233,310,694)),4,2,15⟩
/-- Rotation entry 2226 in the panel certificates modulo 53. -/
noncomputable def e53x2226 : Entry := ⟨((530,-265,-530),(530,530,265),(265,-530,530)),2,0,0⟩
/-- Rotation entry 2227 in the panel certificates modulo 53. -/
noncomputable def e53x2227 : Entry := ⟨((-265,-530,530),(-530,-265,-530),(530,-530,-265)),3,0,0⟩
/-- Rotation entry 2228 in the panel certificates modulo 53. -/
noncomputable def e53x2228 : Entry := ⟨((-265,-530,-530),(-530,-265,530),(-530,530,-265)),4,0,0⟩
/-- Rotation entry 2229 in the panel certificates modulo 53. -/
noncomputable def e53x2229 : Entry := ⟨((0,-636,-477),(795,0,0),(0,-477,636)),0,6,0⟩
/-- Rotation entry 2230 in the panel certificates modulo 53. -/
noncomputable def e53x2230 : Entry := ⟨((180,-765,120),(-720,-120,315),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 2231 in the panel certificates modulo 53. -/
noncomputable def e53x2231 : Entry := ⟨((-180,-720,285),(-765,120,-180),(-120,315,720)),0,0,24⟩
/-- Rotation entry 2232 in the panel certificates modulo 53. -/
noncomputable def e53x2232 : Entry := ⟨((-765,-120,180),(180,-720,285),(-120,-315,-720)),0,0,25⟩
/-- Rotation entry 2233 in the panel certificates modulo 53. -/
noncomputable def e53x2233 : Entry := ⟨((0,-420,-675),(0,675,-420),(-795,0,0)),0,0,30⟩
/-- Rotation entry 2234 in the panel certificates modulo 53. -/
noncomputable def e53x2234 : Entry := ⟨((540,-555,180),(405,180,-660),(-420,-540,-405)),0,0,34⟩
/-- Rotation entry 2235 in the panel certificates modulo 53. -/
noncomputable def e53x2235 : Entry := ⟨((-180,-555,540),(-405,540,420),(660,180,405)),0,0,36⟩
/-- Rotation entry 2236 in the panel certificates modulo 53. -/
noncomputable def e53x2236 : Entry := ⟨((-540,-405,-420),(-555,180,540),(180,-660,405)),0,0,47⟩
/-- Rotation entry 2237 in the panel certificates modulo 53. -/
noncomputable def e53x2237 : Entry := ⟨((-405,-540,420),(-660,180,-405),(180,-555,-540)),0,0,52⟩
/-- Rotation entry 2238 in the panel certificates modulo 53. -/
noncomputable def e53x2238 : Entry := ⟨((405,-420,-540),(660,405,180),(180,-540,555)),0,0,54⟩
/-- Rotation entry 2239 in the panel certificates modulo 53. -/
noncomputable def e53x2239 : Entry := ⟨((-265,-530,-530),(-730,55,310),(170,-590,505)),4,0,8⟩
/-- Rotation entry 2240 in the panel certificates modulo 53. -/
noncomputable def e53x2240 : Entry := ⟨((530,-530,265),(505,590,170),(310,-55,-730)),4,0,16⟩
/-- Rotation entry 2241 in the panel certificates modulo 53. -/
noncomputable def e53x2241 : Entry := ⟨((-110,-370,695),(-295,670,310),(-730,-215,-230)),4,0,18⟩
/-- Rotation entry 2242 in the panel certificates modulo 53. -/
noncomputable def e53x2242 : Entry := ⟨((55,-730,-310),(530,265,-530),(-590,170,-505)),4,0,21⟩
/-- Rotation entry 2243 in the panel certificates modulo 53. -/
noncomputable def e53x2243 : Entry := ⟨((-425,50,-670),(-650,170,425),(-170,-775,50)),4,0,32⟩
/-- Rotation entry 2244 in the panel certificates modulo 53. -/
noncomputable def e53x2244 : Entry := ⟨((730,-295,110),(-230,-310,695),(-215,-670,-370)),4,0,35⟩
/-- Rotation entry 2245 in the panel certificates modulo 53. -/
noncomputable def e53x2245 : Entry := ⟨((55,-790,-70),(190,-55,770),(-770,-70,185)),4,0,41⟩
/-- Rotation entry 2246 in the panel certificates modulo 53. -/
noncomputable def e53x2246 : Entry := ⟨((-730,-110,295),(230,-695,310),(-215,-370,-670)),4,0,42⟩
/-- Rotation entry 2247 in the panel certificates modulo 53. -/
noncomputable def e53x2247 : Entry := ⟨((-790,55,70),(-55,190,-770),(-70,-770,-185)),4,0,50⟩
/-- Rotation entry 2248 in the panel certificates modulo 53. -/
noncomputable def e53x2248 : Entry := ⟨((27,-720,336),(336,315,648),(720,-120,-315)),0,2,9⟩
/-- Rotation entry 2249 in the panel certificates modulo 53. -/
noncomputable def e53x2249 : Entry := ⟨((252,-636,405),(336,477,540),(675,0,-420)),0,4,3⟩
/-- Rotation entry 2250 in the panel certificates modulo 53. -/
noncomputable def e53x2250 : Entry := ⟨((288,-684,-285),(285,-180,720),(684,363,-180)),0,4,9⟩
/-- Rotation entry 2251 in the panel certificates modulo 53. -/
noncomputable def e53x2251 : Entry := ⟨((-765,-180,120),(-204,747,-180),(-72,-204,-765)),0,4,27⟩
/-- Rotation entry 2252 in the panel certificates modulo 53. -/
noncomputable def e53x2252 : Entry := ⟨((-686,-265,302),(55,530,590),(398,-530,439)),4,2,3⟩
/-- Rotation entry 2253 in the panel certificates modulo 53. -/
noncomputable def e53x2253 : Entry := ⟨((170,-590,505),(-730,55,310),(-265,-530,-530)),4,0,8⟩
/-- Rotation entry 2254 in the panel certificates modulo 53. -/
noncomputable def e53x2254 : Entry := ⟨((-505,-590,-170),(530,-530,265),(-310,55,730)),4,0,16⟩
/-- Rotation entry 2255 in the panel certificates modulo 53. -/
noncomputable def e53x2255 : Entry := ⟨((-295,-650,-350),(-650,50,455),(350,-455,550)),4,0,24⟩
/-- Rotation entry 2256 in the panel certificates modulo 53. -/
noncomputable def e53x2256 : Entry := ⟨((-770,185,-70),(55,-70,-790),(-190,-770,55)),4,0,38⟩
/-- Rotation entry 2257 in the panel certificates modulo 53. -/
noncomputable def e53x2257 : Entry := ⟨((0,-795,0),(288,0,-741),(-741,0,-288)),0,2,3⟩
/-- Rotation entry 2258 in the panel certificates modulo 53. -/
noncomputable def e53x2258 : Entry := ⟨((93,-540,-576),(720,-180,285),(-324,-555,468)),0,2,17⟩
/-- Rotation entry 2259 in the panel certificates modulo 53. -/
noncomputable def e53x2259 : Entry := ⟨((-665,-430,-70),(-158,119,770),(406,-658,185)),4,4,17⟩
/-- Rotation entry 2260 in the panel certificates modulo 53. -/
noncomputable def e53x2260 : Entry := ⟨((265,-530,530),(-106,530,583),(-742,-265,106)),2,3,0⟩
/-- Rotation entry 2261 in the panel certificates modulo 53. -/
noncomputable def e53x2261 : Entry := ⟨((-583,-106,-530),(106,742,-265),(530,-265,-530)),2,4,0⟩
/-- Rotation entry 2262 in the panel certificates modulo 53. -/
noncomputable def e53x2262 : Entry := ⟨((-720,-180,-285),(-315,120,720),(-120,765,-180)),0,0,15⟩
/-- Rotation entry 2263 in the panel certificates modulo 53. -/
noncomputable def e53x2263 : Entry := ⟨((-310,-670,295),(695,-370,-110),(230,215,730)),2,0,8⟩
/-- Rotation entry 2264 in the panel certificates modulo 53. -/
noncomputable def e53x2264 : Entry := ⟨((-505,-490,370),(-610,455,-230),(-70,-430,-665)),2,0,9⟩
/-- Rotation entry 2265 in the panel certificates modulo 53. -/
noncomputable def e53x2265 : Entry := ⟨((-295,-670,310),(-730,215,-230),(110,-370,-695)),2,0,16⟩
/-- Rotation entry 2266 in the panel certificates modulo 53. -/
noncomputable def e53x2266 : Entry := ⟨((-55,-730,310),(590,170,505),(530,-265,-530)),2,0,27⟩
/-- Rotation entry 2267 in the panel certificates modulo 53. -/
noncomputable def e53x2267 : Entry := ⟨((55,70,-790),(-190,770,55),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 2268 in the panel certificates modulo 53. -/
noncomputable def e53x2268 : Entry := ⟨((-70,-505,610),(665,-370,-230),(-430,-490,-455)),2,0,50⟩
/-- Rotation entry 2269 in the panel certificates modulo 53. -/
noncomputable def e53x2269 : Entry := ⟨((579,-540,72),(540,555,-180),(-72,-180,-771)),0,2,35⟩
/-- Rotation entry 2270 in the panel certificates modulo 53. -/
noncomputable def e53x2270 : Entry := ⟨((-684,-120,-387),(-405,180,660),(-12,765,-216)),0,2,41⟩
/-- Rotation entry 2271 in the panel certificates modulo 53. -/
noncomputable def e53x2271 : Entry := ⟨((-370,-490,505),(-665,430,-70),(-230,-455,-610)),2,0,15⟩
/-- Rotation entry 2272 in the panel certificates modulo 53. -/
noncomputable def e53x2272 : Entry := ⟨((370,-215,-670),(-695,-230,-310),(110,-730,295)),2,0,32⟩
/-- Rotation entry 2273 in the panel certificates modulo 53. -/
noncomputable def e53x2273 : Entry := ⟨((425,-670,-50),(650,425,-170),(170,50,775)),2,0,33⟩
/-- Rotation entry 2274 in the panel certificates modulo 53. -/
noncomputable def e53x2274 : Entry := ⟨((370,-665,230),(505,70,-610),(490,430,455)),2,0,35⟩
/-- Rotation entry 2275 in the panel certificates modulo 53. -/
noncomputable def e53x2275 : Entry := ⟨((665,-370,-230),(430,490,455),(-70,-505,610)),2,0,50⟩
/-- Rotation entry 2276 in the panel certificates modulo 53. -/
noncomputable def e53x2276 : Entry := ⟨((-27,-720,-336),(720,120,-315),(336,-315,648)),0,2,7⟩
/-- Rotation entry 2277 in the panel certificates modulo 53. -/
noncomputable def e53x2277 : Entry := ⟨((-648,-315,336),(-336,720,27),(315,120,720)),0,2,18⟩
/-- Rotation entry 2278 in the panel certificates modulo 53. -/
noncomputable def e53x2278 : Entry := ⟨((-120,-720,315),(-504,315,528),(-603,-120,-504)),0,2,21⟩
/-- Rotation entry 2279 in the panel certificates modulo 53. -/
noncomputable def e53x2279 : Entry := ⟨((72,-765,-204),(765,120,-180),(204,-180,747)),0,2,25⟩
/-- Rotation entry 2280 in the panel certificates modulo 53. -/
noncomputable def e53x2280 : Entry := ⟨((420,-405,-540),(648,420,189),(189,-540,552)),0,2,42⟩
/-- Rotation entry 2281 in the panel certificates modulo 53. -/
noncomputable def e53x2281 : Entry := ⟨((120,-720,-315),(-603,120,-504),(-504,-315,528)),0,2,27⟩
/-- Rotation entry 2282 in the panel certificates modulo 53. -/
noncomputable def e53x2282 : Entry := ⟨((-72,-579,540),(771,72,180),(-180,540,555)),0,4,37⟩
/-- Rotation entry 2283 in the panel certificates modulo 53. -/
noncomputable def e53x2283 : Entry := ⟨((-315,120,-720),(528,-504,-315),(-504,-603,120)),0,4,16⟩
/-- Rotation entry 2284 in the panel certificates modulo 53. -/
noncomputable def e53x2284 : Entry := ⟨((-765,120,-180),(-180,-720,285),(120,-315,-720)),0,0,24⟩
/-- Rotation entry 2285 in the panel certificates modulo 53. -/
noncomputable def e53x2285 : Entry := ⟨((-215,370,-670),(730,-110,-295),(-230,-695,-310)),2,0,38⟩
/-- Rotation entry 2286 in the panel certificates modulo 53. -/
noncomputable def e53x2286 : Entry := ⟨((-505,-610,70),(-490,455,430),(-370,230,-665)),2,0,39⟩
/-- Rotation entry 2287 in the panel certificates modulo 53. -/
noncomputable def e53x2287 : Entry := ⟨((185,-70,-770),(770,-55,190),(-70,-790,55)),2,0,53⟩
/-- Rotation entry 2288 in the panel certificates modulo 53. -/
noncomputable def e53x2288 : Entry := ⟨((-55,190,-770),(70,770,185),(-790,55,70)),4,0,50⟩
/-- Rotation entry 2289 in the panel certificates modulo 53. -/
noncomputable def e53x2289 : Entry := ⟨((-660,405,-180),(-99,180,768),(-432,-660,99)),0,2,32⟩
/-- Rotation entry 2290 in the panel certificates modulo 53. -/
noncomputable def e53x2290 : Entry := ⟨((69,0,-792),(-792,0,-69),(0,-795,0)),0,3,3⟩
/-- Rotation entry 2291 in the panel certificates modulo 53. -/
noncomputable def e53x2291 : Entry := ⟨((-27,-720,336),(-336,315,648),(720,120,315)),0,3,8⟩
/-- Rotation entry 2292 in the panel certificates modulo 53. -/
noncomputable def e53x2292 : Entry := ⟨((-285,180,-720),(-468,555,324),(-576,-540,93)),0,3,9⟩
/-- Rotation entry 2293 in the panel certificates modulo 53. -/
noncomputable def e53x2293 : Entry := ⟨((-405,-420,540),(-252,675,336),(-636,0,-477)),0,3,32⟩
/-- Rotation entry 2294 in the panel certificates modulo 53. -/
noncomputable def e53x2294 : Entry := ⟨((295,-670,-310),(-526,-425,418),(-518,50,-601)),4,3,18⟩
/-- Rotation entry 2295 in the panel certificates modulo 53. -/
noncomputable def e53x2295 : Entry := ⟨((-610,-455,-230),(-70,430,-665),(-505,490,370)),4,0,7⟩
/-- Rotation entry 2296 in the panel certificates modulo 53. -/
noncomputable def e53x2296 : Entry := ⟨((-216,-387,660),(765,-120,180),(-12,-684,-405)),0,4,24⟩
/-- Rotation entry 2297 in the panel certificates modulo 53. -/
noncomputable def e53x2297 : Entry := ⟨((180,-540,555),(72,579,540),(-771,-72,180)),0,4,54⟩
/-- Rotation entry 2298 in the panel certificates modulo 53. -/
noncomputable def e53x2298 : Entry := ⟨((-550,-350,-455),(553,-154,-550),(154,-697,350)),4,4,9⟩
/-- Rotation entry 2299 in the panel certificates modulo 53. -/
noncomputable def e53x2299 : Entry := ⟨((-617,-394,-310),(-106,583,-530),(490,-370,-505)),4,4,25⟩
/-- Rotation entry 2300 in the panel certificates modulo 53. -/
noncomputable def e53x2300 : Entry := ⟨((-230,-310,695),(713,166,310),(266,-713,-230)),4,4,35⟩
/-- Rotation entry 2301 in the panel certificates modulo 53. -/
noncomputable def e53x2301 : Entry := ⟨((-720,285,180),(120,-180,765),(-315,-720,-120)),0,0,20⟩
/-- Rotation entry 2302 in the panel certificates modulo 53. -/
noncomputable def e53x2302 : Entry := ⟨((-170,-730,-265),(-505,310,-530),(590,55,-530)),4,0,1⟩
/-- Rotation entry 2303 in the panel certificates modulo 53. -/
noncomputable def e53x2303 : Entry := ⟨((-370,-230,-665),(-505,610,70),(-490,-455,430)),4,0,31⟩
/-- Rotation entry 2304 in the panel certificates modulo 53. -/
noncomputable def e53x2304 : Entry := ⟨((-730,295,-110),(215,670,370),(-230,-310,695)),4,0,35⟩
/-- Rotation entry 2305 in the panel certificates modulo 53. -/
noncomputable def e53x2305 : Entry := ⟨((-285,180,-720),(288,-684,-285),(-684,-363,180)),0,4,9⟩
/-- Rotation entry 2306 in the panel certificates modulo 53. -/
noncomputable def e53x2306 : Entry := ⟨((-603,504,-120),(120,315,720),(-504,-528,315)),0,4,25⟩
/-- Rotation entry 2307 in the panel certificates modulo 53. -/
noncomputable def e53x2307 : Entry := ⟨((477,-636,0),(540,405,420),(-336,-252,675)),0,4,47⟩
/-- Rotation entry 2308 in the panel certificates modulo 53. -/
noncomputable def e53x2308 : Entry := ⟨((-99,-768,-180),(432,99,-660),(660,-180,405)),0,4,52⟩
/-- Rotation entry 2309 in the panel certificates modulo 53. -/
noncomputable def e53x2309 : Entry := ⟨((-742,106,265),(169,758,170),(-230,215,-730)),4,4,10⟩
/-- Rotation entry 2310 in the panel certificates modulo 53. -/
noncomputable def e53x2310 : Entry := ⟨((0,-795,0),(-636,0,-477),(-477,0,636)),0,3,0⟩
/-- Rotation entry 2311 in the panel certificates modulo 53. -/
noncomputable def e53x2311 : Entry := ⟨((420,0,675),(0,795,0),(-675,0,420)),0,0,3⟩
/-- Rotation entry 2312 in the panel certificates modulo 53. -/
noncomputable def e53x2312 : Entry := ⟨((-180,120,765),(-285,720,-180),(720,315,120)),0,0,11⟩
/-- Rotation entry 2313 in the panel certificates modulo 53. -/
noncomputable def e53x2313 : Entry := ⟨((315,-120,720),(720,180,-285),(120,-765,-180)),0,0,16⟩
/-- Rotation entry 2314 in the panel certificates modulo 53. -/
noncomputable def e53x2314 : Entry := ⟨((-420,-540,405),(-540,555,180),(405,180,660)),0,0,40⟩
/-- Rotation entry 2315 in the panel certificates modulo 53. -/
noncomputable def e53x2315 : Entry := ⟨((540,-420,405),(555,540,-180),(-180,405,660)),0,0,50⟩
/-- Rotation entry 2316 in the panel certificates modulo 53. -/
noncomputable def e53x2316 : Entry := ⟨((-70,-430,665),(-610,455,230),(-505,-490,-370)),1,0,10⟩
/-- Rotation entry 2317 in the panel certificates modulo 53. -/
noncomputable def e53x2317 : Entry := ⟨((-650,-350,295),(50,455,650),(455,-550,350)),1,0,20⟩
/-- Rotation entry 2318 in the panel certificates modulo 53. -/
noncomputable def e53x2318 : Entry := ⟨((370,-695,-110),(215,230,-730),(-670,-310,-295)),1,0,21⟩
/-- Rotation entry 2319 in the panel certificates modulo 53. -/
noncomputable def e53x2319 : Entry := ⟨((455,-610,230),(-490,-505,-370),(-430,-70,665)),1,0,27⟩
/-- Rotation entry 2320 in the panel certificates modulo 53. -/
noncomputable def e53x2320 : Entry := ⟨((-50,-425,670),(775,-170,-50),(-170,-650,-425)),1,0,42⟩
/-- Rotation entry 2321 in the panel certificates modulo 53. -/
noncomputable def e53x2321 : Entry := ⟨((-55,-190,770),(-790,-55,-70),(-70,770,185)),1,0,43⟩
/-- Rotation entry 2322 in the panel certificates modulo 53. -/
noncomputable def e53x2322 : Entry := ⟨((-185,-770,70),(-770,190,55),(-70,-55,-790)),1,0,54⟩
/-- Rotation entry 2323 in the panel certificates modulo 53. -/
noncomputable def e53x2323 : Entry := ⟨((-170,-590,-505),(-265,530,-530),(-730,-55,310)),2,0,10⟩
/-- Rotation entry 2324 in the panel certificates modulo 53. -/
noncomputable def e53x2324 : Entry := ⟨((-530,265,530),(-505,170,-590),(-310,-730,55)),2,0,13⟩
/-- Rotation entry 2325 in the panel certificates modulo 53. -/
noncomputable def e53x2325 : Entry := ⟨((-370,-505,490),(-230,610,455),(665,-70,430)),2,0,20⟩
/-- Rotation entry 2326 in the panel certificates modulo 53. -/
noncomputable def e53x2326 : Entry := ⟨((295,-350,650),(650,455,-50),(-350,550,455)),2,0,21⟩
/-- Rotation entry 2327 in the panel certificates modulo 53. -/
noncomputable def e53x2327 : Entry := ⟨((-350,-455,-550),(650,50,-455),(295,-650,350)),2,0,26⟩
/-- Rotation entry 2328 in the panel certificates modulo 53. -/
noncomputable def e53x2328 : Entry := ⟨((-770,-185,-70),(190,-770,-55),(-55,-70,790)),2,0,42⟩
/-- Rotation entry 2329 in the panel certificates modulo 53. -/
noncomputable def e53x2329 : Entry := ⟨((-650,-170,425),(-425,-50,-670),(-170,775,50)),2,0,54⟩
/-- Rotation entry 2330 in the panel certificates modulo 53. -/
noncomputable def e53x2330 : Entry := ⟨((180,-765,-120),(660,216,-387),(405,-12,684)),0,5,8⟩
/-- Rotation entry 2331 in the panel certificates modulo 53. -/
noncomputable def e53x2331 : Entry := ⟨((-180,-765,-120),(405,12,-684),(-660,216,-387)),0,5,9⟩
/-- Rotation entry 2332 in the panel certificates modulo 53. -/
noncomputable def e53x2332 : Entry := ⟨((720,-336,27),(120,315,720),(-315,-648,336)),0,5,25⟩
/-- Rotation entry 2333 in the panel certificates modulo 53. -/
noncomputable def e53x2333 : Entry := ⟨((120,-720,315),(-315,-336,-648),(-720,27,336)),0,5,28⟩
/-- Rotation entry 2334 in the panel certificates modulo 53. -/
noncomputable def e53x2334 : Entry := ⟨((-675,-336,252),(0,477,636),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 2335 in the panel certificates modulo 53. -/
noncomputable def e53x2335 : Entry := ⟨((555,-540,180),(-540,-579,-72),(-180,72,771)),0,5,43⟩
/-- Rotation entry 2336 in the panel certificates modulo 53. -/
noncomputable def e53x2336 : Entry := ⟨((265,-530,530),(730,310,-55),(-170,505,590)),2,0,5⟩
/-- Rotation entry 2337 in the panel certificates modulo 53. -/
noncomputable def e53x2337 : Entry := ⟨((-310,-55,730),(530,530,265),(505,-590,170)),2,0,18⟩
/-- Rotation entry 2338 in the panel certificates modulo 53. -/
noncomputable def e53x2338 : Entry := ⟨((-765,-180,-120),(-216,660,387),(12,405,-684)),0,2,28⟩
/-- Rotation entry 2339 in the panel certificates modulo 53. -/
noncomputable def e53x2339 : Entry := ⟨((252,-636,405),(675,0,-420),(336,477,540)),0,4,3⟩
/-- Rotation entry 2340 in the panel certificates modulo 53. -/
noncomputable def e53x2340 : Entry := ⟨((180,-765,120),(204,-72,-765),(-747,-204,-180)),0,4,7⟩
/-- Rotation entry 2341 in the panel certificates modulo 53. -/
noncomputable def e53x2341 : Entry := ⟨((204,-747,-180),(765,180,120),(72,204,-765)),0,4,28⟩
/-- Rotation entry 2342 in the panel certificates modulo 53. -/
noncomputable def e53x2342 : Entry := ⟨((660,-405,180),(-216,-12,765),(-387,-684,-120)),0,4,32⟩
/-- Rotation entry 2343 in the panel certificates modulo 53. -/
noncomputable def e53x2343 : Entry := ⟨((-540,-555,-180),(-93,324,-720),(576,-468,-285)),0,4,41⟩
/-- Rotation entry 2344 in the panel certificates modulo 53. -/
noncomputable def e53x2344 : Entry := ⟨((-405,-660,180),(-684,387,-120),(-12,216,765)),0,4,42⟩
/-- Rotation entry 2345 in the panel certificates modulo 53. -/
noncomputable def e53x2345 : Entry := ⟨((-650,-455,50),(26,50,793),(-457,650,-26)),2,2,21⟩
/-- Rotation entry 2346 in the panel certificates modulo 53. -/
noncomputable def e53x2346 : Entry := ⟨((-695,-230,-310),(134,455,-638),(362,-610,-359)),2,2,32⟩
/-- Rotation entry 2347 in the panel certificates modulo 53. -/
noncomputable def e53x2347 : Entry := ⟨((-778,-121,-110),(55,310,-730),(154,-722,-295)),2,4,25⟩
/-- Rotation entry 2348 in the panel certificates modulo 53. -/
noncomputable def e53x2348 : Entry := ⟨((530,-265,530),(-583,-106,530),(-106,-742,-265)),1,4,0⟩
/-- Rotation entry 2349 in the panel certificates modulo 53. -/
noncomputable def e53x2349 : Entry := ⟨((530,-583,106),(-265,-106,742),(-530,-530,-265)),2,5,0⟩
/-- Rotation entry 2350 in the panel certificates modulo 53. -/
noncomputable def e53x2350 : Entry := ⟨((-430,-70,-665),(455,-610,-230),(-490,-505,370)),2,0,28⟩
/-- Rotation entry 2351 in the panel certificates modulo 53. -/
noncomputable def e53x2351 : Entry := ⟨((-295,-730,-110),(-670,215,370),(-310,230,-695)),2,0,43⟩
/-- Rotation entry 2352 in the panel certificates modulo 53. -/
noncomputable def e53x2352 : Entry := ⟨((69,-792,0),(0,0,-795),(-792,-69,0)),0,4,4⟩
/-- Rotation entry 2353 in the panel certificates modulo 53. -/
noncomputable def e53x2353 : Entry := ⟨((-315,-720,120),(720,-285,180),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 2354 in the panel certificates modulo 53. -/
noncomputable def e53x2354 : Entry := ⟨((-550,-455,350),(455,-50,650),(-350,650,295)),3,0,5⟩
/-- Rotation entry 2355 in the panel certificates modulo 53. -/
noncomputable def e53x2355 : Entry := ⟨((-265,-530,530),(-730,55,-310),(-170,590,505)),3,0,7⟩
/-- Rotation entry 2356 in the panel certificates modulo 53. -/
noncomputable def e53x2356 : Entry := ⟨((490,-505,370),(455,610,230),(-430,70,665)),3,0,21⟩
/-- Rotation entry 2357 in the panel certificates modulo 53. -/
noncomputable def e53x2357 : Entry := ⟨((-370,-695,110),(-670,310,-295),(215,-230,-730)),3,0,27⟩
/-- Rotation entry 2358 in the panel certificates modulo 53. -/
noncomputable def e53x2358 : Entry := ⟨((-295,-350,650),(350,550,455),(650,-455,50)),3,0,28⟩
/-- Rotation entry 2359 in the panel certificates modulo 53. -/
noncomputable def e53x2359 : Entry := ⟨((70,-55,790),(770,190,-55),(185,-770,-70)),3,0,32⟩
/-- Rotation entry 2360 in the panel certificates modulo 53. -/
noncomputable def e53x2360 : Entry := ⟨((-665,-370,-230),(430,-490,-455),(70,-505,610)),3,0,43⟩
/-- Rotation entry 2361 in the panel certificates modulo 53. -/
noncomputable def e53x2361 : Entry := ⟨((610,-505,70),(455,490,-430),(-230,-370,-665)),3,0,54⟩
/-- Rotation entry 2362 in the panel certificates modulo 53. -/
noncomputable def e53x2362 : Entry := ⟨((180,-765,-120),(747,204,-180),(-204,72,-765)),0,4,8⟩
/-- Rotation entry 2363 in the panel certificates modulo 53. -/
noncomputable def e53x2363 : Entry := ⟨((-285,180,720),(-288,684,-285),(-684,-363,-180)),0,4,10⟩
/-- Rotation entry 2364 in the panel certificates modulo 53. -/
noncomputable def e53x2364 : Entry := ⟨((-505,-490,-370),(70,430,-665),(-610,455,230)),1,0,10⟩
/-- Rotation entry 2365 in the panel certificates modulo 53. -/
noncomputable def e53x2365 : Entry := ⟨((-455,-350,550),(50,650,455),(-650,295,-350)),1,0,18⟩
/-- Rotation entry 2366 in the panel certificates modulo 53. -/
noncomputable def e53x2366 : Entry := ⟨((-790,-55,-70),(-55,-190,770),(70,-770,-185)),1,0,43⟩
/-- Rotation entry 2367 in the panel certificates modulo 53. -/
noncomputable def e53x2367 : Entry := ⟨((425,-670,50),(650,425,170),(-170,-50,775)),1,0,52⟩
/-- Rotation entry 2368 in the panel certificates modulo 53. -/
noncomputable def e53x2368 : Entry := ⟨((-665,-430,70),(230,-455,-610),(-370,490,-505)),3,0,18⟩
/-- Rotation entry 2369 in the panel certificates modulo 53. -/
noncomputable def e53x2369 : Entry := ⟨((230,-695,-310),(-730,-110,-295),(-215,-370,670)),3,0,31⟩
/-- Rotation entry 2370 in the panel certificates modulo 53. -/
noncomputable def e53x2370 : Entry := ⟨((285,-180,720),(288,-684,-285),(-684,-363,180)),0,4,9⟩
/-- Rotation entry 2371 in the panel certificates modulo 53. -/
noncomputable def e53x2371 : Entry := ⟨((-684,-288,-285),(180,285,-720),(-363,684,180)),0,4,22⟩
/-- Rotation entry 2372 in the panel certificates modulo 53. -/
noncomputable def e53x2372 : Entry := ⟨((540,-420,405),(552,189,-540),(-189,-648,-420)),0,4,50⟩
/-- Rotation entry 2373 in the panel certificates modulo 53. -/
noncomputable def e53x2373 : Entry := ⟨((-742,106,-265),(265,530,-530),(106,-583,-530)),3,4,0⟩
/-- Rotation entry 2374 in the panel certificates modulo 53. -/
noncomputable def e53x2374 : Entry := ⟨((-295,-670,-310),(-110,370,-695),(-730,215,230)),1,0,15⟩
/-- Rotation entry 2375 in the panel certificates modulo 53. -/
noncomputable def e53x2375 : Entry := ⟨((-775,50,170),(-50,670,-425),(-170,-425,-650)),1,0,35⟩
/-- Rotation entry 2376 in the panel certificates modulo 53. -/
noncomputable def e53x2376 : Entry := ⟨((-505,-590,170),(-530,530,265),(-310,55,-730)),3,0,15⟩
/-- Rotation entry 2377 in the panel certificates modulo 53. -/
noncomputable def e53x2377 : Entry := ⟨((-310,-230,695),(-670,-215,-370),(295,-730,-110)),3,0,50⟩
/-- Rotation entry 2378 in the panel certificates modulo 53. -/
noncomputable def e53x2378 : Entry := ⟨((285,-180,720),(-468,555,324),(-576,-540,93)),0,3,9⟩
/-- Rotation entry 2379 in the panel certificates modulo 53. -/
noncomputable def e53x2379 : Entry := ⟨((-93,-540,-576),(-324,555,-468),(720,180,-285)),0,3,16⟩
/-- Rotation entry 2380 in the panel certificates modulo 53. -/
noncomputable def e53x2380 : Entry := ⟨((-684,-285,-288),(-180,720,-285),(-363,180,684)),0,3,25⟩
/-- Rotation entry 2381 in the panel certificates modulo 53. -/
noncomputable def e53x2381 : Entry := ⟨((-504,-315,-528),(-603,120,504),(120,-720,315)),0,3,28⟩
/-- Rotation entry 2382 in the panel certificates modulo 53. -/
noncomputable def e53x2382 : Entry := ⟨((189,-540,-552),(420,-405,540),(-648,-420,189)),0,3,31⟩
/-- Rotation entry 2383 in the panel certificates modulo 53. -/
noncomputable def e53x2383 : Entry := ⟨((-576,-285,468),(540,-180,555),(-93,720,324)),0,3,42⟩
/-- Rotation entry 2384 in the panel certificates modulo 53. -/
noncomputable def e53x2384 : Entry := ⟨((-336,-675,-252),(477,0,-636),(-540,420,-405)),0,3,50⟩
/-- Rotation entry 2385 in the panel certificates modulo 53. -/
noncomputable def e53x2385 : Entry := ⟨((-658,185,-406),(-430,-70,665),(-119,-770,-158)),1,3,27⟩
/-- Rotation entry 2386 in the panel certificates modulo 53. -/
noncomputable def e53x2386 : Entry := ⟨((-170,-590,505),(743,-274,-70),(-226,-457,-610)),1,4,9⟩
/-- Rotation entry 2387 in the panel certificates modulo 53. -/
noncomputable def e53x2387 : Entry := ⟨((-583,-106,530),(-190,770,-55),(506,167,590)),1,4,31⟩
/-- Rotation entry 2388 in the panel certificates modulo 53. -/
noncomputable def e53x2388 : Entry := ⟨((-314,-70,727),(730,-55,310),(-23,-790,-86)),3,3,7⟩
/-- Rotation entry 2389 in the panel certificates modulo 53. -/
noncomputable def e53x2389 : Entry := ⟨((-430,70,665),(-119,770,-158),(-658,-185,-406)),3,3,21⟩
/-- Rotation entry 2390 in the panel certificates modulo 53. -/
noncomputable def e53x2390 : Entry := ⟨((-226,-170,743),(457,590,274),(610,-505,70)),3,3,54⟩
/-- Rotation entry 2391 in the panel certificates modulo 53. -/
noncomputable def e53x2391 : Entry := ⟨((-420,-675,0),(0,0,795),(675,-420,0)),0,0,4⟩
/-- Rotation entry 2392 in the panel certificates modulo 53. -/
noncomputable def e53x2392 : Entry := ⟨((-490,-505,-370),(455,-610,230),(430,70,-665)),1,0,27⟩
/-- Rotation entry 2393 in the panel certificates modulo 53. -/
noncomputable def e53x2393 : Entry := ⟨((-720,-180,285),(324,-555,468),(-93,-540,-576)),0,3,16⟩
/-- Rotation entry 2394 in the panel certificates modulo 53. -/
noncomputable def e53x2394 : Entry := ⟨((-765,180,120),(216,660,387),(-12,405,-684)),0,3,21⟩
/-- Rotation entry 2395 in the panel certificates modulo 53. -/
noncomputable def e53x2395 : Entry := ⟨((-636,0,-477),(252,675,-336),(405,-420,-540)),0,3,54⟩
/-- Rotation entry 2396 in the panel certificates modulo 53. -/
noncomputable def e53x2396 : Entry := ⟨((-182,-599,490),(626,182,455),(-455,490,430)),1,4,32⟩
/-- Rotation entry 2397 in the panel certificates modulo 53. -/
noncomputable def e53x2397 : Entry := ⟨((-420,0,675),(-675,0,-420),(0,-795,0)),0,0,2⟩
/-- Rotation entry 2398 in the panel certificates modulo 53. -/
noncomputable def e53x2398 : Entry := ⟨((180,765,120),(720,-120,-315),(285,-180,720)),0,0,9⟩
/-- Rotation entry 2399 in the panel certificates modulo 53. -/
noncomputable def e53x2399 : Entry := ⟨((180,-720,285),(-765,-120,180),(120,315,720)),0,0,25⟩
/-- Rotation entry 2400 in the panel certificates modulo 53. -/
noncomputable def e53x2400 : Entry := ⟨((765,120,180),(120,315,-720),(180,-720,-285)),0,0,26⟩
/-- Rotation entry 2401 in the panel certificates modulo 53. -/
noncomputable def e53x2401 : Entry := ⟨((-540,180,555),(-405,-660,-180),(420,-405,540)),0,0,31⟩
/-- Rotation entry 2402 in the panel certificates modulo 53. -/
noncomputable def e53x2402 : Entry := ⟨((420,405,540),(540,180,-555),(-405,660,-180)),0,0,39⟩
/-- Rotation entry 2403 in the panel certificates modulo 53. -/
noncomputable def e53x2403 : Entry := ⟨((-180,555,540),(405,540,-420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 2404 in the panel certificates modulo 53. -/
noncomputable def e53x2404 : Entry := ⟨((505,-370,490),(-70,-665,-430),(610,230,-455)),3,0,6⟩
/-- Rotation entry 2405 in the panel certificates modulo 53. -/
noncomputable def e53x2405 : Entry := ⟨((455,610,230),(490,-505,370),(430,-70,-665)),3,0,21⟩
/-- Rotation entry 2406 in the panel certificates modulo 53. -/
noncomputable def e53x2406 : Entry := ⟨((-230,665,370),(-610,70,-505),(-455,-430,490)),3,0,33⟩
/-- Rotation entry 2407 in the panel certificates modulo 53. -/
noncomputable def e53x2407 : Entry := ⟨((50,670,425),(-775,-50,170),(170,-425,650)),3,0,40⟩
/-- Rotation entry 2408 in the panel certificates modulo 53. -/
noncomputable def e53x2408 : Entry := ⟨((-50,170,775),(-670,-425,50),(-425,650,-170)),3,0,46⟩
/-- Rotation entry 2409 in the panel certificates modulo 53. -/
noncomputable def e53x2409 : Entry := ⟨((650,-170,425),(-170,-775,-50),(-425,50,670)),3,0,51⟩
/-- Rotation entry 2410 in the panel certificates modulo 53. -/
noncomputable def e53x2410 : Entry := ⟨((-285,720,180),(-288,-285,684),(684,180,363)),0,3,12⟩
/-- Rotation entry 2411 in the panel certificates modulo 53. -/
noncomputable def e53x2411 : Entry := ⟨((-603,120,504),(-504,-315,-528),(-120,720,-315)),0,3,28⟩
/-- Rotation entry 2412 in the panel certificates modulo 53. -/
noncomputable def e53x2412 : Entry := ⟨((636,-405,252),(477,540,-336),(0,420,675)),0,3,30⟩
/-- Rotation entry 2413 in the panel certificates modulo 53. -/
noncomputable def e53x2413 : Entry := ⟨((-27,336,720),(-336,648,-315),(-720,-315,120)),0,4,12⟩
/-- Rotation entry 2414 in the panel certificates modulo 53. -/
noncomputable def e53x2414 : Entry := ⟨((765,180,120),(204,-747,-180),(-72,-204,765)),0,4,28⟩
/-- Rotation entry 2415 in the panel certificates modulo 53. -/
noncomputable def e53x2415 : Entry := ⟨((-477,336,540),(-636,-252,-405),(0,675,-420)),0,4,30⟩
/-- Rotation entry 2416 in the panel certificates modulo 53. -/
noncomputable def e53x2416 : Entry := ⟨((720,315,-120),(-315,528,-504),(-120,504,603)),0,6,12⟩
/-- Rotation entry 2417 in the panel certificates modulo 53. -/
noncomputable def e53x2417 : Entry := ⟨((540,576,-93),(555,-468,324),(-180,285,720)),0,6,28⟩
/-- Rotation entry 2418 in the panel certificates modulo 53. -/
noncomputable def e53x2418 : Entry := ⟨((795,0,0),(0,-792,-69),(0,-69,792)),0,6,30⟩
/-- Rotation entry 2419 in the panel certificates modulo 53. -/
noncomputable def e53x2419 : Entry := ⟨((-265,742,-106),(-530,-265,-530),(530,106,-583)),3,6,0⟩
/-- Rotation entry 2420 in the panel certificates modulo 53. -/
noncomputable def e53x2420 : Entry := ⟨((350,295,650),(455,-650,50),(-550,-350,455)),3,0,10⟩
/-- Rotation entry 2421 in the panel certificates modulo 53. -/
noncomputable def e53x2421 : Entry := ⟨((-230,665,370),(-455,-430,490),(-610,70,-505)),3,0,33⟩
/-- Rotation entry 2422 in the panel certificates modulo 53. -/
noncomputable def e53x2422 : Entry := ⟨((295,110,730),(310,695,-230),(670,-370,-215)),3,0,49⟩
/-- Rotation entry 2423 in the panel certificates modulo 53. -/
noncomputable def e53x2423 : Entry := ⟨((-720,180,285),(-93,540,-576),(324,555,468)),0,3,18⟩
/-- Rotation entry 2424 in the panel certificates modulo 53. -/
noncomputable def e53x2424 : Entry := ⟨((99,180,768),(660,405,-180),(432,-660,99)),0,3,37⟩
/-- Rotation entry 2425 in the panel certificates modulo 53. -/
noncomputable def e53x2425 : Entry := ⟨((285,720,-180),(576,-93,540),(-468,324,555)),0,4,6⟩
/-- Rotation entry 2426 in the panel certificates modulo 53. -/
noncomputable def e53x2426 : Entry := ⟨((684,-12,405),(387,-216,-660),(-120,-765,180)),0,4,18⟩
/-- Rotation entry 2427 in the panel certificates modulo 53. -/
noncomputable def e53x2427 : Entry := ⟨((180,120,765),(405,-684,12),(-660,-387,216)),0,6,6⟩
/-- Rotation entry 2428 in the panel certificates modulo 53. -/
noncomputable def e53x2428 : Entry := ⟨((180,-363,684),(720,-180,-285),(285,684,288)),0,6,18⟩
/-- Rotation entry 2429 in the panel certificates modulo 53. -/
noncomputable def e53x2429 : Entry := ⟨((610,455,-230),(-505,490,-370),(-70,430,665)),3,0,8⟩
/-- Rotation entry 2430 in the panel certificates modulo 53. -/
noncomputable def e53x2430 : Entry := ⟨((490,455,430),(-505,610,-70),(-370,-230,665)),3,0,42⟩
/-- Rotation entry 2431 in the panel certificates modulo 53. -/
noncomputable def e53x2431 : Entry := ⟨((468,285,576),(324,-720,93),(555,180,-540)),0,3,49⟩
/-- Rotation entry 2432 in the panel certificates modulo 53. -/
noncomputable def e53x2432 : Entry := ⟨((-530,583,106),(-530,-530,265),(265,106,742)),1,6,0⟩
/-- Rotation entry 2433 in the panel certificates modulo 53. -/
noncomputable def e53x2433 : Entry := ⟨((-180,-660,405),(-540,405,420),(555,180,540)),0,0,46⟩
/-- Rotation entry 2434 in the panel certificates modulo 53. -/
noncomputable def e53x2434 : Entry := ⟨((455,650,50),(-350,295,-650),(-550,350,455)),1,0,8⟩
/-- Rotation entry 2435 in the panel certificates modulo 53. -/
noncomputable def e53x2435 : Entry := ⟨((50,-670,425),(-170,-425,-650),(-775,50,170)),1,0,35⟩
/-- Rotation entry 2436 in the panel certificates modulo 53. -/
noncomputable def e53x2436 : Entry := ⟨((-70,185,770),(-55,770,-190),(-790,-70,-55)),1,0,49⟩
/-- Rotation entry 2437 in the panel certificates modulo 53. -/
noncomputable def e53x2437 : Entry := ⟨((370,-215,670),(110,-730,-295),(-695,-230,310)),1,0,51⟩
/-- Rotation entry 2438 in the panel certificates modulo 53. -/
noncomputable def e53x2438 : Entry := ⟨((-336,-315,648),(27,-720,-336),(-720,120,-315)),0,3,10⟩
/-- Rotation entry 2439 in the panel certificates modulo 53. -/
noncomputable def e53x2439 : Entry := ⟨((684,180,363),(288,285,-684),(285,-720,-180)),0,3,12⟩
/-- Rotation entry 2440 in the panel certificates modulo 53. -/
noncomputable def e53x2440 : Entry := ⟨((540,-180,555),(576,285,-468),(93,-720,-324)),0,3,42⟩
/-- Rotation entry 2441 in the panel certificates modulo 53. -/
noncomputable def e53x2441 : Entry := ⟨((-477,0,636),(-540,-420,-405),(-336,675,-252)),0,3,45⟩
/-- Rotation entry 2442 in the panel certificates modulo 53. -/
noncomputable def e53x2442 : Entry := ⟨((551,-310,482),(530,530,-265),(218,-505,-574)),1,3,17⟩
/-- Rotation entry 2443 in the panel certificates modulo 53. -/
noncomputable def e53x2443 : Entry := ⟨((55,730,310),(778,-110,121),(-154,-295,722)),1,3,28⟩
/-- Rotation entry 2444 in the panel certificates modulo 53. -/
noncomputable def e53x2444 : Entry := ⟨((-180,765,120),(720,120,315),(-285,-180,720)),0,0,8⟩
/-- Rotation entry 2445 in the panel certificates modulo 53. -/
noncomputable def e53x2445 : Entry := ⟨((430,665,70),(455,-230,-610),(490,-370,505)),3,0,26⟩
/-- Rotation entry 2446 in the panel certificates modulo 53. -/
noncomputable def e53x2446 : Entry := ⟨((93,-540,576),(-324,-555,-468),(720,-180,-285)),0,3,18⟩
/-- Rotation entry 2447 in the panel certificates modulo 53. -/
noncomputable def e53x2447 : Entry := ⟨((530,-265,530),(505,-170,-590),(-310,-730,-55)),1,0,14⟩
/-- Rotation entry 2448 in the panel certificates modulo 53. -/
noncomputable def e53x2448 : Entry := ⟨((50,650,455),(455,350,-550),(650,-295,350)),1,0,18⟩
/-- Rotation entry 2449 in the panel certificates modulo 53. -/
noncomputable def e53x2449 : Entry := ⟨((670,295,310),(370,-110,-695),(215,-730,230)),1,0,23⟩
/-- Rotation entry 2450 in the panel certificates modulo 53. -/
noncomputable def e53x2450 : Entry := ⟨((-370,-670,215),(695,-310,230),(-110,295,730)),1,0,33⟩
/-- Rotation entry 2451 in the panel certificates modulo 53. -/
noncomputable def e53x2451 : Entry := ⟨((-742,-106,265),(-265,530,-530),(106,583,530)),2,1,0⟩
/-- Rotation entry 2452 in the panel certificates modulo 53. -/
noncomputable def e53x2452 : Entry := ⟨((530,-106,583),(530,-265,-530),(-265,-742,106)),2,6,0⟩
/-- Rotation entry 2453 in the panel certificates modulo 53. -/
noncomputable def e53x2453 : Entry := ⟨((-530,-530,265),(-310,-55,-730),(505,-590,-170)),1,0,17⟩
/-- Rotation entry 2454 in the panel certificates modulo 53. -/
noncomputable def e53x2454 : Entry := ⟨((0,675,420),(-636,252,-405),(-477,-336,540)),0,1,29⟩
/-- Rotation entry 2455 in the panel certificates modulo 53. -/
noncomputable def e53x2455 : Entry := ⟨((-315,504,528),(-720,-120,-315),(120,603,-504)),0,6,8⟩
/-- Rotation entry 2456 in the panel certificates modulo 53. -/
noncomputable def e53x2456 : Entry := ⟨((-405,-252,636),(-420,675,0),(-540,-336,-477)),0,6,1⟩
/-- Rotation entry 2457 in the panel certificates modulo 53. -/
noncomputable def e53x2457 : Entry := ⟨((0,-741,288),(0,-288,-741),(795,0,0)),0,6,29⟩
/-- Rotation entry 2458 in the panel certificates modulo 53. -/
noncomputable def e53x2458 : Entry := ⟨((730,55,310),(170,590,-505),(-265,530,530)),1,0,9⟩
/-- Rotation entry 2459 in the panel certificates modulo 53. -/
noncomputable def e53x2459 : Entry := ⟨((295,310,670),(730,-230,-215),(110,695,-370)),1,0,13⟩
/-- Rotation entry 2460 in the panel certificates modulo 53. -/
noncomputable def e53x2460 : Entry := ⟨((505,-590,-170),(-310,-55,-730),(-530,-530,265)),1,0,17⟩
/-- Rotation entry 2461 in the panel certificates modulo 53. -/
noncomputable def e53x2461 : Entry := ⟨((230,215,730),(310,670,-295),(695,-370,-110)),2,0,8⟩
/-- Rotation entry 2462 in the panel certificates modulo 53. -/
noncomputable def e53x2462 : Entry := ⟨((-265,170,730),(-530,505,-310),(530,590,55)),2,0,29⟩
/-- Rotation entry 2463 in the panel certificates modulo 53. -/
noncomputable def e53x2463 : Entry := ⟨((-70,-610,505),(-430,455,490),(-665,-230,-370)),2,0,49⟩
/-- Rotation entry 2464 in the panel certificates modulo 53. -/
noncomputable def e53x2464 : Entry := ⟨((204,72,765),(747,-204,-180),(180,765,-120)),0,1,10⟩
/-- Rotation entry 2465 in the panel certificates modulo 53. -/
noncomputable def e53x2465 : Entry := ⟨((-315,-120,720),(-528,-504,-315),(-504,603,-120)),0,1,17⟩
/-- Rotation entry 2466 in the panel certificates modulo 53. -/
noncomputable def e53x2466 : Entry := ⟨((-180,285,720),(363,684,-180),(684,-288,285)),0,1,28⟩
/-- Rotation entry 2467 in the panel certificates modulo 53. -/
noncomputable def e53x2467 : Entry := ⟨((-648,-189,420),(-420,540,-405),(189,552,540)),0,1,41⟩
/-- Rotation entry 2468 in the panel certificates modulo 53. -/
noncomputable def e53x2468 : Entry := ⟨((660,-99,432),(405,-180,-660),(-180,-768,99)),0,6,41⟩
/-- Rotation entry 2469 in the panel certificates modulo 53. -/
noncomputable def e53x2469 : Entry := ⟨((518,-601,-50),(295,310,-670),(526,418,425)),2,1,14⟩
/-- Rotation entry 2470 in the panel certificates modulo 53. -/
noncomputable def e53x2470 : Entry := ⟨((-530,265,530),(265,742,-106),(-530,106,-583)),2,6,0⟩
/-- Rotation entry 2471 in the panel certificates modulo 53. -/
noncomputable def e53x2471 : Entry := ⟨((455,-610,230),(-490,-505,-370),(430,70,-665)),1,0,27⟩
/-- Rotation entry 2472 in the panel certificates modulo 53. -/
noncomputable def e53x2472 : Entry := ⟨((405,-252,636),(420,675,0),(-540,336,477)),0,6,4⟩
/-- Rotation entry 2473 in the panel certificates modulo 53. -/
noncomputable def e53x2473 : Entry := ⟨((-106,-583,530),(742,106,265),(265,-530,-530)),1,1,0⟩
/-- Rotation entry 2474 in the panel certificates modulo 53. -/
noncomputable def e53x2474 : Entry := ⟨((-170,-650,-425),(775,-170,-50),(-50,-425,670)),1,0,42⟩
/-- Rotation entry 2475 in the panel certificates modulo 53. -/
noncomputable def e53x2475 : Entry := ⟨((370,-215,670),(-110,730,295),(-695,-230,310)),1,0,51⟩
/-- Rotation entry 2476 in the panel certificates modulo 53. -/
noncomputable def e53x2476 : Entry := ⟨((590,170,505),(55,730,-310),(-530,265,530)),2,0,27⟩
/-- Rotation entry 2477 in the panel certificates modulo 53. -/
noncomputable def e53x2477 : Entry := ⟨((288,-741,0),(741,288,0),(0,0,-795)),0,1,4⟩
/-- Rotation entry 2478 in the panel certificates modulo 53. -/
noncomputable def e53x2478 : Entry := ⟨((-180,-765,-120),(747,-204,180),(-204,-72,765)),0,1,9⟩
/-- Rotation entry 2479 in the panel certificates modulo 53. -/
noncomputable def e53x2479 : Entry := ⟨((720,285,180),(-324,468,555),(93,-576,540)),0,1,13⟩
/-- Rotation entry 2480 in the panel certificates modulo 53. -/
noncomputable def e53x2480 : Entry := ⟨((771,-72,-180),(-180,-540,-555),(72,-579,540)),0,1,32⟩
/-- Rotation entry 2481 in the panel certificates modulo 53. -/
noncomputable def e53x2481 : Entry := ⟨((-252,-336,675),(405,540,420),(-636,477,0)),0,1,33⟩
/-- Rotation entry 2482 in the panel certificates modulo 53. -/
noncomputable def e53x2482 : Entry := ⟨((-540,-420,405),(-189,648,420),(-552,189,-540)),0,1,43⟩
/-- Rotation entry 2483 in the panel certificates modulo 53. -/
noncomputable def e53x2483 : Entry := ⟨((720,-120,315),(-120,603,504),(-315,-504,528)),0,5,10⟩
/-- Rotation entry 2484 in the panel certificates modulo 53. -/
noncomputable def e53x2484 : Entry := ⟨((-285,288,684),(-180,684,-363),(720,285,180)),0,5,13⟩
/-- Rotation entry 2485 in the panel certificates modulo 53. -/
noncomputable def e53x2485 : Entry := ⟨((0,477,636),(-675,-336,252),(420,-540,405)),0,5,41⟩
/-- Rotation entry 2486 in the panel certificates modulo 53. -/
noncomputable def e53x2486 : Entry := ⟨((-420,405,540),(675,252,336),(0,-636,477)),0,5,42⟩
/-- Rotation entry 2487 in the panel certificates modulo 53. -/
noncomputable def e53x2487 : Entry := ⟨((285,-576,-468),(720,93,324),(-180,-540,555)),0,5,51⟩
/-- Rotation entry 2488 in the panel certificates modulo 53. -/
noncomputable def e53x2488 : Entry := ⟨((265,-530,530),(686,398,55),(-302,439,590)),2,1,10⟩
/-- Rotation entry 2489 in the panel certificates modulo 53. -/
noncomputable def e53x2489 : Entry := ⟨((-610,-505,70),(-502,614,55),(89,2,790)),2,1,51⟩
/-- Rotation entry 2490 in the panel certificates modulo 53. -/
noncomputable def e53x2490 : Entry := ⟨((530,-265,530),(-265,-742,-106),(-530,106,583)),1,5,0⟩
/-- Rotation entry 2491 in the panel certificates modulo 53. -/
noncomputable def e53x2491 : Entry := ⟨((455,230,610),(490,370,-505),(-430,665,70)),2,0,23⟩
/-- Rotation entry 2492 in the panel certificates modulo 53. -/
noncomputable def e53x2492 : Entry := ⟨((-670,215,370),(-295,-730,-110),(310,-230,695)),2,0,43⟩
/-- Rotation entry 2493 in the panel certificates modulo 53. -/
noncomputable def e53x2493 : Entry := ⟨((70,-185,770),(-790,-70,55),(-55,770,190)),2,0,46⟩
/-- Rotation entry 2494 in the panel certificates modulo 53. -/
noncomputable def e53x2494 : Entry := ⟨((-70,-610,505),(665,230,370),(430,-455,-490)),2,0,49⟩
/-- Rotation entry 2495 in the panel certificates modulo 53. -/
noncomputable def e53x2495 : Entry := ⟨((-555,-324,468),(-540,93,-576),(180,-720,-285)),0,5,26⟩
/-- Rotation entry 2496 in the panel certificates modulo 53. -/
noncomputable def e53x2496 : Entry := ⟨((-675,-336,252),(0,-477,-636),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 2497 in the panel certificates modulo 53. -/
noncomputable def e53x2497 : Entry := ⟨((650,50,455),(350,455,-550),(295,-650,-350)),1,0,25⟩
/-- Rotation entry 2498 in the panel certificates modulo 53. -/
noncomputable def e53x2498 : Entry := ⟨((55,-770,-190),(-70,185,-770),(790,70,-55)),2,0,46⟩
/-- Rotation entry 2499 in the panel certificates modulo 53. -/
noncomputable def e53x2499 : Entry := ⟨((-170,-743,226),(-505,-70,-610),(-590,274,457)),1,5,41⟩
/-- Rotation entry 2500 in the panel certificates modulo 53. -/
noncomputable def e53x2500 : Entry := ⟨((-790,89,2),(-70,-610,-505),(-55,-502,614)),1,5,46⟩
/-- Rotation entry 2501 in the panel certificates modulo 53. -/
noncomputable def e53x2501 : Entry := ⟨((505,-446,422),(370,-215,-670),(490,622,71)),2,5,32⟩
/-- Rotation entry 2502 in the panel certificates modulo 53. -/
noncomputable def e53x2502 : Entry := ⟨((720,-336,27),(-120,-315,-720),(-315,-648,336)),0,5,25⟩
/-- Rotation entry 2503 in the panel certificates modulo 53. -/
noncomputable def e53x2503 : Entry := ⟨((720,120,315),(-180,765,120),(285,180,-720)),0,0,8⟩
/-- Rotation entry 2504 in the panel certificates modulo 53. -/
noncomputable def e53x2504 : Entry := ⟨((610,70,-505),(-230,-665,-370),(-455,430,-490)),2,0,36⟩
/-- Rotation entry 2505 in the panel certificates modulo 53. -/
noncomputable def e53x2505 : Entry := ⟨((-636,0,-477),(0,-795,0),(477,0,-636)),0,3,0⟩
/-- Rotation entry 2506 in the panel certificates modulo 53. -/
noncomputable def e53x2506 : Entry := ⟨((-583,106,-530),(-106,742,265),(530,265,-530)),4,1,0⟩
/-- Rotation entry 2507 in the panel certificates modulo 53. -/
noncomputable def e53x2507 : Entry := ⟨((-370,505,-490),(-665,-70,430),(230,610,455)),3,0,13⟩
/-- Rotation entry 2508 in the panel certificates modulo 53. -/
noncomputable def e53x2508 : Entry := ⟨((-265,730,170),(530,55,590),(530,310,-505)),3,0,30⟩
/-- Rotation entry 2509 in the panel certificates modulo 53. -/
noncomputable def e53x2509 : Entry := ⟨((55,770,190),(790,-70,55),(70,185,-770)),3,0,47⟩
/-- Rotation entry 2510 in the panel certificates modulo 53. -/
noncomputable def e53x2510 : Entry := ⟨((0,0,-795),(-741,-288,0),(-288,741,0)),0,1,4⟩
/-- Rotation entry 2511 in the panel certificates modulo 53. -/
noncomputable def e53x2511 : Entry := ⟨((765,120,-180),(216,-387,660),(-12,684,405)),0,1,25⟩
/-- Rotation entry 2512 in the panel certificates modulo 53. -/
noncomputable def e53x2512 : Entry := ⟨((50,-425,-670),(-329,-622,370),(-722,254,-215)),3,1,38⟩
/-- Rotation entry 2513 in the panel certificates modulo 53. -/
noncomputable def e53x2513 : Entry := ⟨((295,650,-350),(650,-50,455),(350,-455,-550)),3,0,23⟩
/-- Rotation entry 2514 in the panel certificates modulo 53. -/
noncomputable def e53x2514 : Entry := ⟨((-684,120,-387),(-12,-765,-216),(405,180,-660)),0,2,34⟩
/-- Rotation entry 2515 in the panel certificates modulo 53. -/
noncomputable def e53x2515 : Entry := ⟨((-120,-765,-180),(-720,180,-285),(315,120,-720)),0,0,17⟩
/-- Rotation entry 2516 in the panel certificates modulo 53. -/
noncomputable def e53x2516 : Entry := ⟨((120,180,-765),(387,660,216),(684,-405,12)),0,2,13⟩
/-- Rotation entry 2517 in the panel certificates modulo 53. -/
noncomputable def e53x2517 : Entry := ⟨((-363,180,-684),(-180,720,285),(684,285,-288)),0,2,26⟩
/-- Rotation entry 2518 in the panel certificates modulo 53. -/
noncomputable def e53x2518 : Entry := ⟨((0,420,-675),(-477,-540,-336),(636,-405,-252)),0,2,29⟩
/-- Rotation entry 2519 in the panel certificates modulo 53. -/
noncomputable def e53x2519 : Entry := ⟨((660,180,405),(216,-765,-12),(387,120,-684)),0,2,36⟩
/-- Rotation entry 2520 in the panel certificates modulo 53. -/
noncomputable def e53x2520 : Entry := ⟨((-50,455,-650),(-455,-550,-350),(-650,350,295)),3,0,14⟩
/-- Rotation entry 2521 in the panel certificates modulo 53. -/
noncomputable def e53x2521 : Entry := ⟨((-350,-550,-455),(-650,455,-50),(295,350,-650)),3,0,28⟩
/-- Rotation entry 2522 in the panel certificates modulo 53. -/
noncomputable def e53x2522 : Entry := ⟨((315,720,120),(528,-315,504),(504,-120,-603)),0,2,20⟩
/-- Rotation entry 2523 in the panel certificates modulo 53. -/
noncomputable def e53x2523 : Entry := ⟨((-660,-180,-405),(216,-765,-12),(387,120,-684)),0,2,36⟩
/-- Rotation entry 2524 in the panel certificates modulo 53. -/
noncomputable def e53x2524 : Entry := ⟨((665,70,-430),(-158,770,-119),(406,185,658)),3,2,13⟩
/-- Rotation entry 2525 in the panel certificates modulo 53. -/
noncomputable def e53x2525 : Entry := ⟨((-265,530,-530),(-742,-106,265),(-106,-583,-530)),2,1,0⟩
/-- Rotation entry 2526 in the panel certificates modulo 53. -/
noncomputable def e53x2526 : Entry := ⟨((336,648,-315),(27,336,720),(720,-315,120)),0,1,5⟩
/-- Rotation entry 2527 in the panel certificates modulo 53. -/
noncomputable def e53x2527 : Entry := ⟨((315,720,-120),(648,-336,-315),(-336,27,-720)),0,1,19⟩
/-- Rotation entry 2528 in the panel certificates modulo 53. -/
noncomputable def e53x2528 : Entry := ⟨((336,-27,-720),(648,-336,315),(-315,-720,-120)),0,1,20⟩
/-- Rotation entry 2529 in the panel certificates modulo 53. -/
noncomputable def e53x2529 : Entry := ⟨((405,-660,-180),(-684,-387,-120),(12,216,-765)),0,1,38⟩
/-- Rotation entry 2530 in the panel certificates modulo 53. -/
noncomputable def e53x2530 : Entry := ⟨((72,-579,-540),(-180,-540,555),(-771,72,-180)),0,1,51⟩
/-- Rotation entry 2531 in the panel certificates modulo 53. -/
noncomputable def e53x2531 : Entry := ⟨((-288,285,-684),(285,720,180),(-684,180,363)),0,2,5⟩
/-- Rotation entry 2532 in the panel certificates modulo 53. -/
noncomputable def e53x2532 : Entry := ⟨((684,405,12),(-120,180,765),(387,-660,216)),0,2,19⟩
/-- Rotation entry 2533 in the panel certificates modulo 53. -/
noncomputable def e53x2533 : Entry := ⟨((-252,675,-336),(405,420,540),(636,0,-477)),0,2,51⟩
/-- Rotation entry 2534 in the panel certificates modulo 53. -/
noncomputable def e53x2534 : Entry := ⟨((-62,50,-791),(-166,775,62),(-775,-170,50)),3,2,38⟩
/-- Rotation entry 2535 in the panel certificates modulo 53. -/
noncomputable def e53x2535 : Entry := ⟨((120,180,-765),(720,285,180),(-315,720,120)),0,0,13⟩
/-- Rotation entry 2536 in the panel certificates modulo 53. -/
noncomputable def e53x2536 : Entry := ⟨((-636,252,-405),(0,675,420),(477,336,-540)),0,1,29⟩
/-- Rotation entry 2537 in the panel certificates modulo 53. -/
noncomputable def e53x2537 : Entry := ⟨((-660,-180,-405),(-99,768,-180),(432,-99,-660)),0,1,36⟩
/-- Rotation entry 2538 in the panel certificates modulo 53. -/
noncomputable def e53x2538 : Entry := ⟨((106,742,-265),(583,106,530),(-530,265,530)),2,4,0⟩
/-- Rotation entry 2539 in the panel certificates modulo 53. -/
noncomputable def e53x2539 : Entry := ⟨((-70,-665,-430),(505,-370,490),(-610,-230,455)),3,0,6⟩
/-- Rotation entry 2540 in the panel certificates modulo 53. -/
noncomputable def e53x2540 : Entry := ⟨((-665,-70,430),(370,-505,490),(-230,-610,-455)),3,0,13⟩
/-- Rotation entry 2541 in the panel certificates modulo 53. -/
noncomputable def e53x2541 : Entry := ⟨((-370,-215,-670),(-110,-730,295),(-695,230,310)),3,0,37⟩
/-- Rotation entry 2542 in the panel certificates modulo 53. -/
noncomputable def e53x2542 : Entry := ⟨((-190,-770,-55),(-55,70,-790),(-770,185,70)),3,0,39⟩
/-- Rotation entry 2543 in the panel certificates modulo 53. -/
noncomputable def e53x2543 : Entry := ⟨((-425,170,-650),(50,775,170),(-670,-50,425)),3,0,45⟩
/-- Rotation entry 2544 in the panel certificates modulo 53. -/
noncomputable def e53x2544 : Entry := ⟨((-295,-110,-730),(670,-370,-215),(-310,-695,230)),3,0,49⟩
/-- Rotation entry 2545 in the panel certificates modulo 53. -/
noncomputable def e53x2545 : Entry := ⟨((-650,170,-425),(425,-50,-670),(-170,-775,-50)),3,0,51⟩
/-- Rotation entry 2546 in the panel certificates modulo 53. -/
noncomputable def e53x2546 : Entry := ⟨((-636,477,0),(405,540,-420),(-252,-336,-675)),0,1,52⟩
/-- Rotation entry 2547 in the panel certificates modulo 53. -/
noncomputable def e53x2547 : Entry := ⟨((-405,-684,-12),(180,-120,765),(-660,387,216)),0,5,12⟩
/-- Rotation entry 2548 in the panel certificates modulo 53. -/
noncomputable def e53x2548 : Entry := ⟨((-120,-180,-765),(-180,-747,204),(-765,204,72)),0,5,14⟩
/-- Rotation entry 2549 in the panel certificates modulo 53. -/
noncomputable def e53x2549 : Entry := ⟨((-754,103,230),(247,446,610),(50,-650,455)),3,1,16⟩
/-- Rotation entry 2550 in the panel certificates modulo 53. -/
noncomputable def e53x2550 : Entry := ⟨((-697,154,350),(350,550,455),(-154,553,-550)),3,1,28⟩
/-- Rotation entry 2551 in the panel certificates modulo 53. -/
noncomputable def e53x2551 : Entry := ⟨((-455,-490,430),(626,-182,455),(-182,599,490)),3,1,54⟩
/-- Rotation entry 2552 in the panel certificates modulo 53. -/
noncomputable def e53x2552 : Entry := ⟨((70,665,-430),(-610,-230,-455),(-505,370,490)),4,0,5⟩
/-- Rotation entry 2553 in the panel certificates modulo 53. -/
noncomputable def e53x2553 : Entry := ⟨((-204,747,-180),(-765,-180,120),(72,204,765)),0,4,27⟩
/-- Rotation entry 2554 in the panel certificates modulo 53. -/
noncomputable def e53x2554 : Entry := ⟨((552,189,-540),(-540,420,-405),(189,648,420)),0,4,50⟩
/-- Rotation entry 2555 in the panel certificates modulo 53. -/
noncomputable def e53x2555 : Entry := ⟨((-180,765,-120),(-405,12,684),(660,216,387)),0,6,7⟩
/-- Rotation entry 2556 in the panel certificates modulo 53. -/
noncomputable def e53x2556 : Entry := ⟨((0,741,-288),(0,-288,-741),(795,0,0)),0,6,29⟩
/-- Rotation entry 2557 in the panel certificates modulo 53. -/
noncomputable def e53x2557 : Entry := ⟨((420,540,405),(0,-477,636),(-675,336,252)),0,6,34⟩
/-- Rotation entry 2558 in the panel certificates modulo 53. -/
noncomputable def e53x2558 : Entry := ⟨((-420,540,405),(-675,-336,-252),(0,477,-636)),0,6,35⟩
/-- Rotation entry 2559 in the panel certificates modulo 53. -/
noncomputable def e53x2559 : Entry := ⟨((180,660,-405),(-765,216,12),(120,387,684)),0,6,46⟩
/-- Rotation entry 2560 in the panel certificates modulo 53. -/
noncomputable def e53x2560 : Entry := ⟨((730,302,89),(230,-665,370),(-215,314,698)),4,6,52⟩
/-- Rotation entry 2561 in the panel certificates modulo 53. -/
noncomputable def e53x2561 : Entry := ⟨((-180,555,-540),(660,-180,-405),(405,540,420)),0,0,33⟩
/-- Rotation entry 2562 in the panel certificates modulo 53. -/
noncomputable def e53x2562 : Entry := ⟨((-55,70,790),(-770,185,-70),(190,770,-55)),4,0,38⟩
/-- Rotation entry 2563 in the panel certificates modulo 53. -/
noncomputable def e53x2563 : Entry := ⟨((-185,770,-70),(-770,-190,-55),(70,-55,-790)),4,0,51⟩
/-- Rotation entry 2564 in the panel certificates modulo 53. -/
noncomputable def e53x2564 : Entry := ⟨((180,660,405),(-99,432,-660),(768,-99,-180)),0,4,49⟩
/-- Rotation entry 2565 in the panel certificates modulo 53. -/
noncomputable def e53x2565 : Entry := ⟨((795,0,0),(0,288,-741),(0,741,288)),0,5,30⟩
/-- Rotation entry 2566 in the panel certificates modulo 53. -/
noncomputable def e53x2566 : Entry := ⟨((420,540,-405),(-675,336,-252),(0,477,636)),0,5,40⟩
/-- Rotation entry 2567 in the panel certificates modulo 53. -/
noncomputable def e53x2567 : Entry := ⟨((555,180,540),(540,72,-579),(-180,771,-72)),0,5,46⟩
/-- Rotation entry 2568 in the panel certificates modulo 53. -/
noncomputable def e53x2568 : Entry := ⟨((180,660,405),(120,387,-684),(-765,216,-12)),0,5,49⟩
/-- Rotation entry 2569 in the panel certificates modulo 53. -/
noncomputable def e53x2569 : Entry := ⟨((-660,432,99),(-405,-660,180),(180,99,768)),0,6,42⟩
/-- Rotation entry 2570 in the panel certificates modulo 53. -/
noncomputable def e53x2570 : Entry := ⟨((313,-334,650),(730,110,-295),(34,713,350)),4,4,42⟩
/-- Rotation entry 2571 in the panel certificates modulo 53. -/
noncomputable def e53x2571 : Entry := ⟨((530,265,-530),(-583,106,-530),(106,-742,-265)),4,1,0⟩
/-- Rotation entry 2572 in the panel certificates modulo 53. -/
noncomputable def e53x2572 : Entry := ⟨((-106,742,265),(-583,106,-530),(-530,-265,530)),4,1,0⟩
/-- Rotation entry 2573 in the panel certificates modulo 53. -/
noncomputable def e53x2573 : Entry := ⟨((720,-315,-120),(-180,-120,-765),(-285,-720,180)),0,0,6⟩
/-- Rotation entry 2574 in the panel certificates modulo 53. -/
noncomputable def e53x2574 : Entry := ⟨((-505,-530,310),(-590,530,-55),(-170,-265,-730)),4,0,2⟩
/-- Rotation entry 2575 in the panel certificates modulo 53. -/
noncomputable def e53x2575 : Entry := ⟨((-610,-230,-455),(70,665,-430),(505,-370,-490)),4,0,5⟩
/-- Rotation entry 2576 in the panel certificates modulo 53. -/
noncomputable def e53x2576 : Entry := ⟨((-505,-170,-590),(-310,730,55),(-530,-265,530)),4,0,19⟩
/-- Rotation entry 2577 in the panel certificates modulo 53. -/
noncomputable def e53x2577 : Entry := ⟨((-590,-505,170),(-55,310,730),(530,-530,265)),4,0,23⟩
/-- Rotation entry 2578 in the panel certificates modulo 53. -/
noncomputable def e53x2578 : Entry := ⟨((-477,-540,-336),(0,420,-675),(-636,405,252)),0,2,29⟩
/-- Rotation entry 2579 in the panel certificates modulo 53. -/
noncomputable def e53x2579 : Entry := ⟨((50,-650,-455),(-455,350,-550),(-650,-295,350)),4,0,15⟩
/-- Rotation entry 2580 in the panel certificates modulo 53. -/
noncomputable def e53x2580 : Entry := ⟨((-530,-310,-505),(-530,-55,590),(-265,730,-170)),4,0,29⟩
/-- Rotation entry 2581 in the panel certificates modulo 53. -/
noncomputable def e53x2581 : Entry := ⟨((-770,185,-70),(-55,70,790),(-190,-770,55)),4,0,38⟩
/-- Rotation entry 2582 in the panel certificates modulo 53. -/
noncomputable def e53x2582 : Entry := ⟨((-363,-180,-684),(180,720,-285),(684,-285,-288)),0,2,24⟩
/-- Rotation entry 2583 in the panel certificates modulo 53. -/
noncomputable def e53x2583 : Entry := ⟨((-72,-579,540),(-180,540,555),(771,72,180)),0,4,37⟩
/-- Rotation entry 2584 in the panel certificates modulo 53. -/
noncomputable def e53x2584 : Entry := ⟨((-770,-55,-190),(-70,790,55),(185,70,-770)),4,0,33⟩
/-- Rotation entry 2585 in the panel certificates modulo 53. -/
noncomputable def e53x2585 : Entry := ⟨((-106,-583,-530),(-265,530,-530),(742,106,-265)),2,1,0⟩
/-- Rotation entry 2586 in the panel certificates modulo 53. -/
noncomputable def e53x2586 : Entry := ⟨((230,-730,-215),(310,295,-670),(-695,-110,-370)),2,0,6⟩
/-- Rotation entry 2587 in the panel certificates modulo 53. -/
noncomputable def e53x2587 : Entry := ⟨((-455,-350,-550),(650,-295,-350),(50,650,-455)),2,0,17⟩
/-- Rotation entry 2588 in the panel certificates modulo 53. -/
noncomputable def e53x2588 : Entry := ⟨((-170,-50,-775),(650,425,-170),(-425,670,50)),2,0,33⟩
/-- Rotation entry 2589 in the panel certificates modulo 53. -/
noncomputable def e53x2589 : Entry := ⟨((-185,-770,-70),(770,-190,55),(70,55,-790)),2,0,37⟩
/-- Rotation entry 2590 in the panel certificates modulo 53. -/
noncomputable def e53x2590 : Entry := ⟨((-730,-295,-110),(-230,310,695),(215,-670,370)),2,0,40⟩
/-- Rotation entry 2591 in the panel certificates modulo 53. -/
noncomputable def e53x2591 : Entry := ⟨((-790,-70,55),(70,-185,770),(55,-770,-190)),2,0,46⟩
/-- Rotation entry 2592 in the panel certificates modulo 53. -/
noncomputable def e53x2592 : Entry := ⟨((-370,-110,-695),(670,-295,-310),(-215,-730,230)),4,0,26⟩
/-- Rotation entry 2593 in the panel certificates modulo 53. -/
noncomputable def e53x2593 : Entry := ⟨((-665,-370,230),(-70,505,610),(-430,490,-455)),4,0,45⟩
/-- Rotation entry 2594 in the panel certificates modulo 53. -/
noncomputable def e53x2594 : Entry := ⟨((-747,-180,204),(204,-765,72),(-180,-120,-765)),0,2,6⟩
/-- Rotation entry 2595 in the panel certificates modulo 53. -/
noncomputable def e53x2595 : Entry := ⟨((-720,120,315),(-27,720,-336),(-336,-315,-648)),0,2,9⟩
/-- Rotation entry 2596 in the panel certificates modulo 53. -/
noncomputable def e53x2596 : Entry := ⟨((-204,-765,-72),(-747,180,204),(180,-120,765)),0,2,12⟩
/-- Rotation entry 2597 in the panel certificates modulo 53. -/
noncomputable def e53x2597 : Entry := ⟨((-363,-180,-684),(684,-285,-288),(180,720,-285)),0,2,24⟩
/-- Rotation entry 2598 in the panel certificates modulo 53. -/
noncomputable def e53x2598 : Entry := ⟨((-579,-540,-72),(72,-180,771),(-540,555,180)),0,2,40⟩
/-- Rotation entry 2599 in the panel certificates modulo 53. -/
noncomputable def e53x2599 : Entry := ⟨((-180,-555,-540),(-72,-540,579),(771,-180,-72)),0,2,53⟩
/-- Rotation entry 2600 in the panel certificates modulo 53. -/
noncomputable def e53x2600 : Entry := ⟨((12,-765,-216),(-684,-120,387),(-405,180,-660)),0,3,35⟩
/-- Rotation entry 2601 in the panel certificates modulo 53. -/
noncomputable def e53x2601 : Entry := ⟨((-99,-180,-768),(660,405,-180),(432,-660,99)),0,3,37⟩
/-- Rotation entry 2602 in the panel certificates modulo 53. -/
noncomputable def e53x2602 : Entry := ⟨((-552,-540,-189),(-540,405,420),(-189,420,-648)),0,3,46⟩
/-- Rotation entry 2603 in the panel certificates modulo 53. -/
noncomputable def e53x2603 : Entry := ⟨((106,-265,-742),(775,170,50),(142,-730,281)),4,2,39⟩
/-- Rotation entry 2604 in the panel certificates modulo 53. -/
noncomputable def e53x2604 : Entry := ⟨((106,742,265),(-530,265,-530),(583,106,-530)),1,4,0⟩
/-- Rotation entry 2605 in the panel certificates modulo 53. -/
noncomputable def e53x2605 : Entry := ⟨((650,295,350),(-50,650,-455),(-455,350,550)),3,0,16⟩
/-- Rotation entry 2606 in the panel certificates modulo 53. -/
noncomputable def e53x2606 : Entry := ⟨((295,-310,670),(110,-695,-370),(730,230,-215)),3,0,19⟩
/-- Rotation entry 2607 in the panel certificates modulo 53. -/
noncomputable def e53x2607 : Entry := ⟨((-430,70,665),(-490,505,-370),(455,610,230)),3,0,21⟩
/-- Rotation entry 2608 in the panel certificates modulo 53. -/
noncomputable def e53x2608 : Entry := ⟨((-50,425,670),(-775,-170,50),(-170,650,-425)),3,0,38⟩
/-- Rotation entry 2609 in the panel certificates modulo 53. -/
noncomputable def e53x2609 : Entry := ⟨((405,180,660),(684,-120,-387),(12,765,-216)),0,3,40⟩
/-- Rotation entry 2610 in the panel certificates modulo 53. -/
noncomputable def e53x2610 : Entry := ⟨((-180,540,555),(-72,-579,540),(-771,-72,-180)),0,4,37⟩
/-- Rotation entry 2611 in the panel certificates modulo 53. -/
noncomputable def e53x2611 : Entry := ⟨((-324,-93,720),(555,-540,180),(468,576,285)),0,4,43⟩
/-- Rotation entry 2612 in the panel certificates modulo 53. -/
noncomputable def e53x2612 : Entry := ⟨((180,405,660),(765,12,-216),(120,-684,387)),0,6,43⟩
/-- Rotation entry 2613 in the panel certificates modulo 53. -/
noncomputable def e53x2613 : Entry := ⟨((120,765,180),(-765,72,204),(180,-204,747)),0,6,17⟩
/-- Rotation entry 2614 in the panel certificates modulo 53. -/
noncomputable def e53x2614 : Entry := ⟨((180,285,720),(540,-576,93),(-555,-468,324)),0,6,21⟩
/-- Rotation entry 2615 in the panel certificates modulo 53. -/
noncomputable def e53x2615 : Entry := ⟨((180,99,768),(-660,432,99),(405,660,-180)),0,6,42⟩
/-- Rotation entry 2616 in the panel certificates modulo 53. -/
noncomputable def e53x2616 : Entry := ⟨((795,0,0),(0,-795,0),(0,0,-795)),0,0,0⟩
/-- Rotation entry 2617 in the panel certificates modulo 53. -/
noncomputable def e53x2617 : Entry := ⟨((530,-265,530),(265,-530,-530),(530,530,-265)),1,0,0⟩
/-- Rotation entry 2618 in the panel certificates modulo 53. -/
noncomputable def e53x2618 : Entry := ⟨((265,530,-530),(-530,530,265),(530,265,530)),3,0,0⟩
/-- Rotation entry 2619 in the panel certificates modulo 53. -/
noncomputable def e53x2619 : Entry := ⟨((477,636,0),(0,0,795),(636,-477,0)),0,1,0⟩
/-- Rotation entry 2620 in the panel certificates modulo 53. -/
noncomputable def e53x2620 : Entry := ⟨((477,0,-636),(-636,0,-477),(0,795,0)),0,3,0⟩
/-- Rotation entry 2621 in the panel certificates modulo 53. -/
noncomputable def e53x2621 : Entry := ⟨((530,265,-530),(-265,742,106),(530,106,583)),4,5,0⟩
/-- Rotation entry 2622 in the panel certificates modulo 53. -/
noncomputable def e53x2622 : Entry := ⟨((530,-106,583),(-530,265,530),(-265,-742,106)),2,6,0⟩
/-- Rotation entry 2623 in the panel certificates modulo 53. -/
noncomputable def e53x2623 : Entry := ⟨((530,265,530),(-530,-106,583),(265,-742,106)),3,6,0⟩
/-- Rotation entry 2624 in the panel certificates modulo 53. -/
noncomputable def e53x2624 : Entry := ⟨((265,-106,-742),(-530,-583,-106),(-530,530,-265)),4,6,0⟩
/-- Rotation entry 2625 in the panel certificates modulo 53. -/
noncomputable def e53x2625 : Entry := ⟨((420,-675,0),(0,0,-795),(675,420,0)),0,0,1⟩
/-- Rotation entry 2626 in the panel certificates modulo 53. -/
noncomputable def e53x2626 : Entry := ⟨((675,-420,0),(0,0,795),(-420,-675,0)),0,0,4⟩
/-- Rotation entry 2627 in the panel certificates modulo 53. -/
noncomputable def e53x2627 : Entry := ⟨((720,-315,120),(285,720,180),(-180,-120,765)),0,0,5⟩
/-- Rotation entry 2628 in the panel certificates modulo 53. -/
noncomputable def e53x2628 : Entry := ⟨((720,-315,-120),(180,120,765),(-285,-720,180)),0,0,6⟩
/-- Rotation entry 2629 in the panel certificates modulo 53. -/
noncomputable def e53x2629 : Entry := ⟨((720,315,120),(-180,120,765),(285,-720,180)),0,0,11⟩
/-- Rotation entry 2630 in the panel certificates modulo 53. -/
noncomputable def e53x2630 : Entry := ⟨((285,-720,-180),(-720,-315,120),(-180,120,-765)),0,0,12⟩
/-- Rotation entry 2631 in the panel certificates modulo 53. -/
noncomputable def e53x2631 : Entry := ⟨((315,-720,-120),(-720,-285,-180),(120,180,-765)),0,0,13⟩
/-- Rotation entry 2632 in the panel certificates modulo 53. -/
noncomputable def e53x2632 : Entry := ⟨((315,-720,120),(-120,-180,-765),(720,285,-180)),0,0,14⟩
/-- Rotation entry 2633 in the panel certificates modulo 53. -/
noncomputable def e53x2633 : Entry := ⟨((720,-285,180),(315,720,-120),(-120,180,765)),0,0,19⟩
/-- Rotation entry 2634 in the panel certificates modulo 53. -/
noncomputable def e53x2634 : Entry := ⟨((-315,-720,-120),(-120,180,-765),(720,-285,-180)),0,0,20⟩
/-- Rotation entry 2635 in the panel certificates modulo 53. -/
noncomputable def e53x2635 : Entry := ⟨((765,180,120),(120,-720,315),(180,-285,-720)),0,0,28⟩
/-- Rotation entry 2636 in the panel certificates modulo 53. -/
noncomputable def e53x2636 : Entry := ⟨((405,-180,660),(-540,-555,180),(420,-540,-405)),0,0,35⟩
/-- Rotation entry 2637 in the panel certificates modulo 53. -/
noncomputable def e53x2637 : Entry := ⟨((420,405,-540),(-405,660,180),(540,180,555)),0,0,38⟩
/-- Rotation entry 2638 in the panel certificates modulo 53. -/
noncomputable def e53x2638 : Entry := ⟨((420,540,-405),(405,180,660),(540,-555,-180)),0,0,40⟩
/-- Rotation entry 2639 in the panel certificates modulo 53. -/
noncomputable def e53x2639 : Entry := ⟨((555,-180,540),(-540,-405,420),(180,-660,-405)),0,0,44⟩
/-- Rotation entry 2640 in the panel certificates modulo 53. -/
noncomputable def e53x2640 : Entry := ⟨((540,-405,420),(-180,-660,-405),(555,180,-540)),0,0,49⟩
/-- Rotation entry 2641 in the panel certificates modulo 53. -/
noncomputable def e53x2641 : Entry := ⟨((180,-555,-540),(405,540,-420),(660,-180,405)),0,0,52⟩
/-- Rotation entry 2642 in the panel certificates modulo 53. -/
noncomputable def e53x2642 : Entry := ⟨((660,180,-405),(180,555,540),(405,-540,420)),0,0,53⟩
/-- Rotation entry 2643 in the panel certificates modulo 53. -/
noncomputable def e53x2643 : Entry := ⟨((650,455,50),(350,-550,455),(295,-350,-650)),1,0,22⟩
/-- Rotation entry 2644 in the panel certificates modulo 53. -/
noncomputable def e53x2644 : Entry := ⟨((455,230,-610),(-490,-370,-505),(-430,665,-70)),1,0,24⟩
/-- Rotation entry 2645 in the panel certificates modulo 53. -/
noncomputable def e53x2645 : Entry := ⟨((530,-310,-505),(-265,-730,170),(530,-55,590)),1,0,29⟩
/-- Rotation entry 2646 in the panel certificates modulo 53. -/
noncomputable def e53x2646 : Entry := ⟨((530,-505,-310),(-265,170,-730),(530,590,-55)),1,0,30⟩
/-- Rotation entry 2647 in the panel certificates modulo 53. -/
noncomputable def e53x2647 : Entry := ⟨((665,230,-370),(-430,455,-490),(-70,-610,-505)),1,0,46⟩
/-- Rotation entry 2648 in the panel certificates modulo 53. -/
noncomputable def e53x2648 : Entry := ⟨((665,-370,230),(-430,-490,455),(-70,-505,-610)),1,0,48⟩
/-- Rotation entry 2649 in the panel certificates modulo 53. -/
noncomputable def e53x2649 : Entry := ⟨((540,93,-576),(180,720,285),(555,-324,468)),0,5,23⟩
/-- Rotation entry 2650 in the panel certificates modulo 53. -/
noncomputable def e53x2650 : Entry := ⟨((180,-768,-99),(-405,-180,660),(660,99,432)),0,5,34⟩
/-- Rotation entry 2651 in the panel certificates modulo 53. -/
noncomputable def e53x2651 : Entry := ⟨((420,-189,648),(540,552,-189),(405,-540,-420)),0,5,36⟩
/-- Rotation entry 2652 in the panel certificates modulo 53. -/
noncomputable def e53x2652 : Entry := ⟨((0,636,-477),(420,405,540),(675,-252,-336)),0,5,39⟩
/-- Rotation entry 2653 in the panel certificates modulo 53. -/
noncomputable def e53x2653 : Entry := ⟨((555,-180,-540),(-180,-771,72),(-540,72,-579)),0,5,47⟩
/-- Rotation entry 2654 in the panel certificates modulo 53. -/
noncomputable def e53x2654 : Entry := ⟨((540,-576,93),(180,285,720),(555,468,-324)),0,6,21⟩
/-- Rotation entry 2655 in the panel certificates modulo 53. -/
noncomputable def e53x2655 : Entry := ⟨((0,-477,636),(420,540,405),(675,-336,-252)),0,6,34⟩
/-- Rotation entry 2656 in the panel certificates modulo 53. -/
noncomputable def e53x2656 : Entry := ⟨((-285,-468,-576),(180,555,-540),(720,-324,-93)),0,6,36⟩
/-- Rotation entry 2657 in the panel certificates modulo 53. -/
noncomputable def e53x2657 : Entry := ⟨((180,-99,-768),(-405,660,-180),(660,432,99)),0,6,39⟩
/-- Rotation entry 2658 in the panel certificates modulo 53. -/
noncomputable def e53x2658 : Entry := ⟨((555,-540,-180),(-180,72,-771),(-540,-579,72)),0,6,45⟩
/-- Rotation entry 2659 in the panel certificates modulo 53. -/
noncomputable def e53x2659 : Entry := ⟨((420,648,-189),(540,-189,552),(405,-420,-540)),0,6,54⟩
/-- Rotation entry 2660 in the panel certificates modulo 53. -/
noncomputable def e53x2660 : Entry := ⟨((665,386,-202),(-370,695,110),(230,2,761)),1,5,21⟩
/-- Rotation entry 2661 in the panel certificates modulo 53. -/
noncomputable def e53x2661 : Entry := ⟨((665,-202,386),(-370,110,695),(230,761,2)),1,6,23⟩
/-- Rotation entry 2662 in the panel certificates modulo 53. -/
noncomputable def e53x2662 : Entry := ⟨((530,-265,-530),(265,-530,530),(-530,-530,-265)),2,0,0⟩
/-- Rotation entry 2663 in the panel certificates modulo 53. -/
noncomputable def e53x2663 : Entry := ⟨((0,-636,477),(-795,0,0),(0,-477,-636)),0,5,0⟩
/-- Rotation entry 2664 in the panel certificates modulo 53. -/
noncomputable def e53x2664 : Entry := ⟨((-530,530,265),(265,530,-530),(-530,-265,-530)),3,0,0⟩
/-- Rotation entry 2665 in the panel certificates modulo 53. -/
noncomputable def e53x2665 : Entry := ⟨((0,0,795),(477,636,0),(-636,477,0)),0,1,0⟩
/-- Rotation entry 2666 in the panel certificates modulo 53. -/
noncomputable def e53x2666 : Entry := ⟨((-795,0,0),(0,-636,477),(0,477,636)),0,5,0⟩
/-- Rotation entry 2667 in the panel certificates modulo 53. -/
noncomputable def e53x2667 : Entry := ⟨((-530,-530,265),(106,265,742),(-583,530,-106)),1,3,0⟩
/-- Rotation entry 2668 in the panel certificates modulo 53. -/
noncomputable def e53x2668 : Entry := ⟨((-530,265,-530),(106,742,265),(-583,-106,530)),1,4,0⟩
/-- Rotation entry 2669 in the panel certificates modulo 53. -/
noncomputable def e53x2669 : Entry := ⟨((0,0,795),(675,-420,0),(420,675,0)),0,0,4⟩
/-- Rotation entry 2670 in the panel certificates modulo 53. -/
noncomputable def e53x2670 : Entry := ⟨((285,720,180),(720,-315,120),(180,120,-765)),0,0,5⟩
/-- Rotation entry 2671 in the panel certificates modulo 53. -/
noncomputable def e53x2671 : Entry := ⟨((180,120,765),(720,-315,-120),(285,720,-180)),0,0,6⟩
/-- Rotation entry 2672 in the panel certificates modulo 53. -/
noncomputable def e53x2672 : Entry := ⟨((-180,120,765),(720,315,120),(-285,720,-180)),0,0,11⟩
/-- Rotation entry 2673 in the panel certificates modulo 53. -/
noncomputable def e53x2673 : Entry := ⟨((-720,-315,120),(285,-720,-180),(180,-120,765)),0,0,12⟩
/-- Rotation entry 2674 in the panel certificates modulo 53. -/
noncomputable def e53x2674 : Entry := ⟨((-720,-285,-180),(315,-720,-120),(-120,-180,765)),0,0,13⟩
/-- Rotation entry 2675 in the panel certificates modulo 53. -/
noncomputable def e53x2675 : Entry := ⟨((-765,180,120),(120,720,-315),(-180,-285,-720)),0,0,21⟩
/-- Rotation entry 2676 in the panel certificates modulo 53. -/
noncomputable def e53x2676 : Entry := ⟨((-765,180,-120),(180,285,-720),(-120,-720,-315)),0,0,22⟩
/-- Rotation entry 2677 in the panel certificates modulo 53. -/
noncomputable def e53x2677 : Entry := ⟨((-120,315,720),(-180,-720,285),(765,-120,180)),0,0,24⟩
/-- Rotation entry 2678 in the panel certificates modulo 53. -/
noncomputable def e53x2678 : Entry := ⟨((-660,405,-180),(-405,-420,540),(180,540,555)),0,0,32⟩
/-- Rotation entry 2679 in the panel certificates modulo 53. -/
noncomputable def e53x2679 : Entry := ⟨((-540,-555,180),(405,-180,660),(-420,540,405)),0,0,35⟩
/-- Rotation entry 2680 in the panel certificates modulo 53. -/
noncomputable def e53x2680 : Entry := ⟨((-180,540,555),(405,-420,540),(660,405,-180)),0,0,37⟩
/-- Rotation entry 2681 in the panel certificates modulo 53. -/
noncomputable def e53x2681 : Entry := ⟨((-405,660,180),(420,405,-540),(-540,-180,-555)),0,0,38⟩
/-- Rotation entry 2682 in the panel certificates modulo 53. -/
noncomputable def e53x2682 : Entry := ⟨((405,180,660),(420,540,-405),(-540,555,180)),0,0,40⟩
/-- Rotation entry 2683 in the panel certificates modulo 53. -/
noncomputable def e53x2683 : Entry := ⟨((-540,-420,405),(-180,-405,-660),(555,-540,180)),0,0,43⟩
/-- Rotation entry 2684 in the panel certificates modulo 53. -/
noncomputable def e53x2684 : Entry := ⟨((-540,-405,420),(555,-180,540),(-180,660,405)),0,0,44⟩
/-- Rotation entry 2685 in the panel certificates modulo 53. -/
noncomputable def e53x2685 : Entry := ⟨((-555,-180,-540),(-180,-660,405),(-540,405,420)),0,0,46⟩
/-- Rotation entry 2686 in the panel certificates modulo 53. -/
noncomputable def e53x2686 : Entry := ⟨((180,555,540),(660,180,-405),(-405,540,-420)),0,0,53⟩
/-- Rotation entry 2687 in the panel certificates modulo 53. -/
noncomputable def e53x2687 : Entry := ⟨((-370,505,490),(665,70,430),(230,610,-455)),4,0,14⟩
/-- Rotation entry 2688 in the panel certificates modulo 53. -/
noncomputable def e53x2688 : Entry := ⟨((505,590,170),(530,-530,265),(-310,55,730)),4,0,16⟩
/-- Rotation entry 2689 in the panel certificates modulo 53. -/
noncomputable def e53x2689 : Entry := ⟨((-370,490,505),(665,430,70),(230,-455,610)),4,0,17⟩
/-- Rotation entry 2690 in the panel certificates modulo 53. -/
noncomputable def e53x2690 : Entry := ⟨((505,170,590),(530,265,-530),(-310,730,55)),4,0,19⟩
/-- Rotation entry 2691 in the panel certificates modulo 53. -/
noncomputable def e53x2691 : Entry := ⟨((215,730,-230),(-370,-110,-695),(-670,295,310)),4,0,26⟩
/-- Rotation entry 2692 in the panel certificates modulo 53. -/
noncomputable def e53x2692 : Entry := ⟨((215,-230,730),(-370,-695,-110),(-670,310,295)),4,0,28⟩
/-- Rotation entry 2693 in the panel certificates modulo 53. -/
noncomputable def e53x2693 : Entry := ⟨((-185,-70,770),(70,-790,-55),(-770,-55,-190)),4,0,33⟩
/-- Rotation entry 2694 in the panel certificates modulo 53. -/
noncomputable def e53x2694 : Entry := ⟨((-170,425,650),(50,670,-425),(-775,-50,-170)),4,0,34⟩
/-- Rotation entry 2695 in the panel certificates modulo 53. -/
noncomputable def e53x2695 : Entry := ⟨((110,295,730),(-695,-310,230),(-370,670,-215)),4,0,36⟩
/-- Rotation entry 2696 in the panel certificates modulo 53. -/
noncomputable def e53x2696 : Entry := ⟨((-170,650,425),(50,-425,670),(-775,-170,-50)),4,0,39⟩
/-- Rotation entry 2697 in the panel certificates modulo 53. -/
noncomputable def e53x2697 : Entry := ⟨((-185,770,-70),(70,-55,-790),(-770,-190,-55)),4,0,51⟩
/-- Rotation entry 2698 in the panel certificates modulo 53. -/
noncomputable def e53x2698 : Entry := ⟨((110,730,295),(-695,230,-310),(-370,-215,670)),4,0,54⟩
/-- Rotation entry 2699 in the panel certificates modulo 53. -/
noncomputable def e53x2699 : Entry := ⟨((0,795,0),(741,0,-288),(288,0,741)),0,3,2⟩
/-- Rotation entry 2700 in the panel certificates modulo 53. -/
noncomputable def e53x2700 : Entry := ⟨((-477,540,336),(-636,-405,-252),(0,-420,675)),0,3,29⟩
/-- Rotation entry 2701 in the panel certificates modulo 53. -/
noncomputable def e53x2701 : Entry := ⟨((-636,405,-252),(0,-420,-675),(-477,-540,336)),0,3,30⟩
/-- Rotation entry 2702 in the panel certificates modulo 53. -/
noncomputable def e53x2702 : Entry := ⟨((0,0,795),(741,-288,0),(288,741,0)),0,4,1⟩
/-- Rotation entry 2703 in the panel certificates modulo 53. -/
noncomputable def e53x2703 : Entry := ⟨((-720,285,180),(-93,-576,540),(324,468,555)),0,4,20⟩
/-- Rotation entry 2704 in the panel certificates modulo 53. -/
noncomputable def e53x2704 : Entry := ⟨((0,675,420),(477,-336,540),(636,252,-405)),0,4,29⟩
/-- Rotation entry 2705 in the panel certificates modulo 53. -/
noncomputable def e53x2705 : Entry := ⟨((170,730,265),(169,230,-742),(-758,215,-106)),4,3,1⟩
/-- Rotation entry 2706 in the panel certificates modulo 53. -/
noncomputable def e53x2706 : Entry := ⟨((170,265,730),(169,-742,230),(-758,-106,215)),4,4,2⟩
/-- Rotation entry 2707 in the panel certificates modulo 53. -/
noncomputable def e53x2707 : Entry := ⟨((-285,180,720),(180,765,-120),(-720,120,-315)),0,0,10⟩
/-- Rotation entry 2708 in the panel certificates modulo 53. -/
noncomputable def e53x2708 : Entry := ⟨((-765,-180,120),(-180,285,-720),(120,-720,-315)),0,0,27⟩
/-- Rotation entry 2709 in the panel certificates modulo 53. -/
noncomputable def e53x2709 : Entry := ⟨((-555,180,540),(180,-660,405),(540,405,420)),0,0,47⟩
/-- Rotation entry 2710 in the panel certificates modulo 53. -/
noncomputable def e53x2710 : Entry := ⟨((-610,-230,-455),(-70,-665,430),(-505,370,490)),4,0,5⟩
/-- Rotation entry 2711 in the panel certificates modulo 53. -/
noncomputable def e53x2711 : Entry := ⟨((-310,55,730),(-505,-590,-170),(530,-530,265)),4,0,16⟩
/-- Rotation entry 2712 in the panel certificates modulo 53. -/
noncomputable def e53x2712 : Entry := ⟨((-730,-215,-230),(295,-670,-310),(110,370,-695)),4,0,18⟩
/-- Rotation entry 2713 in the panel certificates modulo 53. -/
noncomputable def e53x2713 : Entry := ⟨((-730,-230,-215),(295,-310,-670),(110,-695,370)),4,0,20⟩
/-- Rotation entry 2714 in the panel certificates modulo 53. -/
noncomputable def e53x2714 : Entry := ⟨((-425,170,650),(670,50,425),(-50,-775,170)),4,0,43⟩
/-- Rotation entry 2715 in the panel certificates modulo 53. -/
noncomputable def e53x2715 : Entry := ⟨((-425,650,170),(670,425,50),(-50,170,-775)),4,0,49⟩
/-- Rotation entry 2716 in the panel certificates modulo 53. -/
noncomputable def e53x2716 : Entry := ⟨((-540,555,-180),(420,540,405),(405,180,-660)),0,0,34⟩
/-- Rotation entry 2717 in the panel certificates modulo 53. -/
noncomputable def e53x2717 : Entry := ⟨((-336,540,-477),(252,-405,-636),(675,420,0)),0,3,1⟩
/-- Rotation entry 2718 in the panel certificates modulo 53. -/
noncomputable def e53x2718 : Entry := ⟨((-405,420,540),(636,0,477),(-252,-675,336)),0,3,54⟩
/-- Rotation entry 2719 in the panel certificates modulo 53. -/
noncomputable def e53x2719 : Entry := ⟨((-771,-72,180),(-72,-579,-540),(180,-540,555)),0,4,54⟩
/-- Rotation entry 2720 in the panel certificates modulo 53. -/
noncomputable def e53x2720 : Entry := ⟨((-674,407,110),(-110,-370,695),(-407,-574,-370)),4,4,18⟩
/-- Rotation entry 2721 in the panel certificates modulo 53. -/
noncomputable def e53x2721 : Entry := ⟨((-720,180,285),(120,765,-180),(-315,-120,-720)),0,0,18⟩
/-- Rotation entry 2722 in the panel certificates modulo 53. -/
noncomputable def e53x2722 : Entry := ⟨((-120,-315,720),(180,-720,-285),(765,120,180)),0,0,26⟩
/-- Rotation entry 2723 in the panel certificates modulo 53. -/
noncomputable def e53x2723 : Entry := ⟨((-405,420,540),(-180,540,-555),(-660,-405,-180)),0,0,54⟩
/-- Rotation entry 2724 in the panel certificates modulo 53. -/
noncomputable def e53x2724 : Entry := ⟨((-771,180,-72),(-72,-540,-579),(180,555,-540)),0,3,36⟩
/-- Rotation entry 2725 in the panel certificates modulo 53. -/
noncomputable def e53x2725 : Entry := ⟨((-336,-477,540),(252,-636,-405),(675,0,420)),0,4,2⟩
/-- Rotation entry 2726 in the panel certificates modulo 53. -/
noncomputable def e53x2726 : Entry := ⟨((-405,540,420),(636,477,0),(-252,336,-675)),0,4,36⟩
/-- Rotation entry 2727 in the panel certificates modulo 53. -/
noncomputable def e53x2727 : Entry := ⟨((-674,110,407),(-110,695,-370),(-407,-370,-574)),4,3,20⟩
/-- Rotation entry 2728 in the panel certificates modulo 53. -/
noncomputable def e53x2728 : Entry := ⟨((-636,0,-477),(477,0,-636),(0,-795,0)),0,3,0⟩
/-- Rotation entry 2729 in the panel certificates modulo 53. -/
noncomputable def e53x2729 : Entry := ⟨((-530,583,106),(-265,-106,-742),(530,530,-265)),1,6,0⟩
/-- Rotation entry 2730 in the panel certificates modulo 53. -/
noncomputable def e53x2730 : Entry := ⟨((-265,106,742),(530,-530,265),(-530,-583,-106)),4,6,0⟩
/-- Rotation entry 2731 in the panel certificates modulo 53. -/
noncomputable def e53x2731 : Entry := ⟨((-530,106,583),(-265,-742,-106),(530,-265,530)),1,5,0⟩
/-- Rotation entry 2732 in the panel certificates modulo 53. -/
noncomputable def e53x2732 : Entry := ⟨((-265,742,106),(530,265,-530),(-530,-106,-583)),4,5,0⟩
/-- Rotation entry 2733 in the panel certificates modulo 53. -/
noncomputable def e53x2733 : Entry := ⟨((-180,555,-540),(660,-180,-405),(-405,-540,-420)),0,0,33⟩
/-- Rotation entry 2734 in the panel certificates modulo 53. -/
noncomputable def e53x2734 : Entry := ⟨((-265,730,-170),(530,310,505),(530,55,-590)),4,0,29⟩
/-- Rotation entry 2735 in the panel certificates modulo 53. -/
noncomputable def e53x2735 : Entry := ⟨((-315,120,-720),(504,603,-120),(-528,504,315)),0,4,16⟩
/-- Rotation entry 2736 in the panel certificates modulo 53. -/
noncomputable def e53x2736 : Entry := ⟨((-684,-288,285),(363,-684,180),(-180,-285,-720)),0,4,21⟩
/-- Rotation entry 2737 in the panel certificates modulo 53. -/
noncomputable def e53x2737 : Entry := ⟨((-742,106,-265),(106,-583,-530),(-265,-530,530)),3,4,0⟩
/-- Rotation entry 2738 in the panel certificates modulo 53. -/
noncomputable def e53x2738 : Entry := ⟨((-650,455,50),(-295,-350,-650),(-350,-550,455)),4,0,27⟩
/-- Rotation entry 2739 in the panel certificates modulo 53. -/
noncomputable def e53x2739 : Entry := ⟨((170,775,-50),(650,-170,-425),(-425,50,-670)),4,0,32⟩
/-- Rotation entry 2740 in the panel certificates modulo 53. -/
noncomputable def e53x2740 : Entry := ⟨((-230,665,-370),(455,430,490),(-610,70,505)),4,0,52⟩
/-- Rotation entry 2741 in the panel certificates modulo 53. -/
noncomputable def e53x2741 : Entry := ⟨((0,0,795),(-288,-741,0),(-741,288,0)),0,4,1⟩
/-- Rotation entry 2742 in the panel certificates modulo 53. -/
noncomputable def e53x2742 : Entry := ⟨((-285,180,-720),(-684,-363,180),(-288,684,285)),0,4,9⟩
/-- Rotation entry 2743 in the panel certificates modulo 53. -/
noncomputable def e53x2743 : Entry := ⟨((-720,285,-180),(324,468,-555),(-93,-576,-540)),0,4,19⟩
/-- Rotation entry 2744 in the panel certificates modulo 53. -/
noncomputable def e53x2744 : Entry := ⟨((-648,189,-420),(189,-552,-540),(420,540,-405)),0,4,40⟩
/-- Rotation entry 2745 in the panel certificates modulo 53. -/
noncomputable def e53x2745 : Entry := ⟨((-530,265,-530),(-106,-742,-265),(-583,-106,530)),1,4,0⟩
/-- Rotation entry 2746 in the panel certificates modulo 53. -/
noncomputable def e53x2746 : Entry := ⟨((-180,765,120),(-285,-180,720),(720,120,315)),0,0,8⟩
/-- Rotation entry 2747 in the panel certificates modulo 53. -/
noncomputable def e53x2747 : Entry := ⟨((-180,285,-720),(-765,-180,120),(-120,720,315)),0,0,27⟩
/-- Rotation entry 2748 in the panel certificates modulo 53. -/
noncomputable def e53x2748 : Entry := ⟨((189,648,-420),(540,-420,-405),(-552,-189,-540)),0,4,48⟩
/-- Rotation entry 2749 in the panel certificates modulo 53. -/
noncomputable def e53x2749 : Entry := ⟨((-285,-180,720),(-180,765,120),(-720,-120,-315)),0,0,8⟩
/-- Rotation entry 2750 in the panel certificates modulo 53. -/
noncomputable def e53x2750 : Entry := ⟨((0,795,0),(-420,0,-675),(-675,0,420)),0,0,3⟩
/-- Rotation entry 2751 in the panel certificates modulo 53. -/
noncomputable def e53x2751 : Entry := ⟨((-765,-120,180),(-180,720,-285),(-120,-315,-720)),0,0,25⟩
/-- Rotation entry 2752 in the panel certificates modulo 53. -/
noncomputable def e53x2752 : Entry := ⟨((-180,-540,555),(660,-405,-180),(405,420,540)),0,0,51⟩
/-- Rotation entry 2753 in the panel certificates modulo 53. -/
noncomputable def e53x2753 : Entry := ⟨((-265,-170,730),(530,505,310),(530,-590,55)),4,0,30⟩
/-- Rotation entry 2754 in the panel certificates modulo 53. -/
noncomputable def e53x2754 : Entry := ⟨((285,-180,720),(576,540,-93),(-468,555,324)),0,3,9⟩
/-- Rotation entry 2755 in the panel certificates modulo 53. -/
noncomputable def e53x2755 : Entry := ⟨((-315,-720,120),(504,-120,603),(-528,315,504)),0,3,19⟩
/-- Rotation entry 2756 in the panel certificates modulo 53. -/
noncomputable def e53x2756 : Entry := ⟨((-684,285,-288),(363,180,-684),(-180,-720,-285)),0,3,23⟩
/-- Rotation entry 2757 in the panel certificates modulo 53. -/
noncomputable def e53x2757 : Entry := ⟨((-742,-265,106),(106,-530,-583),(-265,530,-530)),2,3,0⟩
/-- Rotation entry 2758 in the panel certificates modulo 53. -/
noncomputable def e53x2758 : Entry := ⟨((-505,70,610),(-370,-665,-230),(490,-430,455)),4,0,40⟩
/-- Rotation entry 2759 in the panel certificates modulo 53. -/
noncomputable def e53x2759 : Entry := ⟨((170,-50,775),(650,-425,-170),(-425,-670,50)),4,0,53⟩
/-- Rotation entry 2760 in the panel certificates modulo 53. -/
noncomputable def e53x2760 : Entry := ⟨((0,795,0),(-288,0,-741),(-741,0,288)),0,3,2⟩
/-- Rotation entry 2761 in the panel certificates modulo 53. -/
noncomputable def e53x2761 : Entry := ⟨((-285,-720,180),(-684,180,-363),(-288,285,684)),0,3,6⟩
/-- Rotation entry 2762 in the panel certificates modulo 53. -/
noncomputable def e53x2762 : Entry := ⟨((-648,-420,189),(189,-540,-552),(420,-405,540)),0,3,31⟩
/-- Rotation entry 2763 in the panel certificates modulo 53. -/
noncomputable def e53x2763 : Entry := ⟨((-530,-530,265),(-106,-265,-742),(-583,530,-106)),1,3,0⟩
/-- Rotation entry 2764 in the panel certificates modulo 53. -/
noncomputable def e53x2764 : Entry := ⟨((-720,-120,315),(-180,765,-120),(-285,-180,-720)),0,0,7⟩
/-- Rotation entry 2765 in the panel certificates modulo 53. -/
noncomputable def e53x2765 : Entry := ⟨((0,-420,675),(0,-675,-420),(795,0,0)),0,0,29⟩
/-- Rotation entry 2766 in the panel certificates modulo 53. -/
noncomputable def e53x2766 : Entry := ⟨((-540,180,555),(-420,405,-540),(-405,-660,-180)),0,0,31⟩
/-- Rotation entry 2767 in the panel certificates modulo 53. -/
noncomputable def e53x2767 : Entry := ⟨((189,-420,648),(540,-405,-420),(-552,-540,-189)),0,3,46⟩
/-- Rotation entry 2768 in the panel certificates modulo 53. -/
noncomputable def e53x2768 : Entry := ⟨((-583,-530,106),(530,-530,265),(-106,265,742)),4,2,0⟩
/-- Rotation entry 2769 in the panel certificates modulo 53. -/
noncomputable def e53x2769 : Entry := ⟨((0,0,-795),(420,-675,0),(-675,-420,0)),0,0,1⟩
/-- Rotation entry 2770 in the panel certificates modulo 53. -/
noncomputable def e53x2770 : Entry := ⟨((-120,-180,-765),(315,-720,120),(-720,-285,180)),0,0,14⟩
/-- Rotation entry 2771 in the panel certificates modulo 53. -/
noncomputable def e53x2771 : Entry := ⟨((-315,120,-720),(720,180,-285),(120,-765,-180)),0,0,16⟩
/-- Rotation entry 2772 in the panel certificates modulo 53. -/
noncomputable def e53x2772 : Entry := ⟨((-180,-720,285),(-120,315,720),(-765,120,-180)),0,0,24⟩
/-- Rotation entry 2773 in the panel certificates modulo 53. -/
noncomputable def e53x2773 : Entry := ⟨((-795,0,0),(0,420,675),(0,675,-420)),0,0,30⟩
/-- Rotation entry 2774 in the panel certificates modulo 53. -/
noncomputable def e53x2774 : Entry := ⟨((-405,180,660),(-420,540,-405),(-540,-555,-180)),0,0,41⟩
/-- Rotation entry 2775 in the panel certificates modulo 53. -/
noncomputable def e53x2775 : Entry := ⟨((-180,-405,-660),(-540,-420,405),(-555,540,-180)),0,0,43⟩
/-- Rotation entry 2776 in the panel certificates modulo 53. -/
noncomputable def e53x2776 : Entry := ⟨((-180,-660,-405),(540,-405,420),(-555,-180,540)),0,0,49⟩
/-- Rotation entry 2777 in the panel certificates modulo 53. -/
noncomputable def e53x2777 : Entry := ⟨((-590,55,-530),(-170,730,265),(505,310,-530)),1,0,4⟩
/-- Rotation entry 2778 in the panel certificates modulo 53. -/
noncomputable def e53x2778 : Entry := ⟨((-265,530,530),(170,590,-505),(-730,-55,-310)),1,0,9⟩
/-- Rotation entry 2779 in the panel certificates modulo 53. -/
noncomputable def e53x2779 : Entry := ⟨((-530,-530,265),(590,-505,170),(55,310,730)),1,0,26⟩
/-- Rotation entry 2780 in the panel certificates modulo 53. -/
noncomputable def e53x2780 : Entry := ⟨((-530,265,-530),(590,170,-505),(55,730,310)),1,0,28⟩
/-- Rotation entry 2781 in the panel certificates modulo 53. -/
noncomputable def e53x2781 : Entry := ⟨((-425,-50,670),(650,170,425),(-170,775,-50)),1,0,37⟩
/-- Rotation entry 2782 in the panel certificates modulo 53. -/
noncomputable def e53x2782 : Entry := ⟨((-670,215,-370),(295,730,-110),(-310,230,695)),1,0,45⟩
/-- Rotation entry 2783 in the panel certificates modulo 53. -/
noncomputable def e53x2783 : Entry := ⟨((-670,-370,215),(295,-110,730),(-310,695,230)),1,0,47⟩
/-- Rotation entry 2784 in the panel certificates modulo 53. -/
noncomputable def e53x2784 : Entry := ⟨((-425,670,-50),(650,425,170),(-170,-50,775)),1,0,52⟩
/-- Rotation entry 2785 in the panel certificates modulo 53. -/
noncomputable def e53x2785 : Entry := ⟨((265,-530,-530),(530,-265,530),(-530,-530,265)),1,0,0⟩
/-- Rotation entry 2786 in the panel certificates modulo 53. -/
noncomputable def e53x2786 : Entry := ⟨((-530,-265,530),(-530,530,-265),(-265,-530,-530)),4,0,0⟩
/-- Rotation entry 2787 in the panel certificates modulo 53. -/
noncomputable def e53x2787 : Entry := ⟨((-420,0,-675),(0,795,0),(675,0,-420)),0,0,3⟩
/-- Rotation entry 2788 in the panel certificates modulo 53. -/
noncomputable def e53x2788 : Entry := ⟨((-180,-120,-765),(720,-315,-120),(285,720,-180)),0,0,6⟩
/-- Rotation entry 2789 in the panel certificates modulo 53. -/
noncomputable def e53x2789 : Entry := ⟨((180,-720,-285),(-120,-315,720),(-765,-120,-180)),0,0,26⟩
/-- Rotation entry 2790 in the panel certificates modulo 53. -/
noncomputable def e53x2790 : Entry := ⟨((-540,420,405),(-180,405,-660),(-555,-540,-180)),0,0,48⟩
/-- Rotation entry 2791 in the panel certificates modulo 53. -/
noncomputable def e53x2791 : Entry := ⟨((-170,775,-50),(-425,-50,670),(-650,-170,-425)),1,0,37⟩
/-- Rotation entry 2792 in the panel certificates modulo 53. -/
noncomputable def e53x2792 : Entry := ⟨((215,-370,-670),(230,695,-310),(-730,110,-295)),1,0,39⟩
/-- Rotation entry 2793 in the panel certificates modulo 53. -/
noncomputable def e53x2793 : Entry := ⟨((-540,180,555),(-72,-771,180),(-579,-72,-540)),0,1,31⟩
/-- Rotation entry 2794 in the panel certificates modulo 53. -/
noncomputable def e53x2794 : Entry := ⟨((-432,99,-660),(660,180,-405),(-99,768,180)),0,1,53⟩
/-- Rotation entry 2795 in the panel certificates modulo 53. -/
noncomputable def e53x2795 : Entry := ⟨((-93,720,-324),(540,-180,-555),(-576,-285,-468)),0,2,31⟩
/-- Rotation entry 2796 in the panel certificates modulo 53. -/
noncomputable def e53x2796 : Entry := ⟨((-636,0,477),(405,420,540),(252,-675,336)),0,2,51⟩
/-- Rotation entry 2797 in the panel certificates modulo 53. -/
noncomputable def e53x2797 : Entry := ⟨((-180,-765,-120),(720,-120,-315),(285,-180,720)),0,0,9⟩
/-- Rotation entry 2798 in the panel certificates modulo 53. -/
noncomputable def e53x2798 : Entry := ⟨((215,-670,-370),(230,-310,695),(-730,-295,110)),1,0,34⟩
/-- Rotation entry 2799 in the panel certificates modulo 53. -/
noncomputable def e53x2799 : Entry := ⟨((-170,-50,775),(-425,670,-50),(-650,-425,-170)),1,0,52⟩
/-- Rotation entry 2800 in the panel certificates modulo 53. -/
noncomputable def e53x2800 : Entry := ⟨((-636,477,0),(405,540,420),(252,336,-675)),0,1,33⟩
/-- Rotation entry 2801 in the panel certificates modulo 53. -/
noncomputable def e53x2801 : Entry := ⟨((-540,555,180),(-72,180,-771),(-579,-540,-72)),0,2,40⟩
/-- Rotation entry 2802 in the panel certificates modulo 53. -/
noncomputable def e53x2802 : Entry := ⟨((0,-795,0),(795,0,0),(0,0,795)),0,0,0⟩
/-- Rotation entry 2803 in the panel certificates modulo 53. -/
noncomputable def e53x2803 : Entry := ⟨((0,0,-795),(-636,-477,0),(-477,636,0)),0,4,0⟩
/-- Rotation entry 2804 in the panel certificates modulo 53. -/
noncomputable def e53x2804 : Entry := ⟨((-530,-106,583),(530,265,530),(-265,742,-106)),3,6,0⟩
/-- Rotation entry 2805 in the panel certificates modulo 53. -/
noncomputable def e53x2805 : Entry := ⟨((-555,540,180),(-540,-420,-405),(-180,-405,660)),0,0,45⟩
/-- Rotation entry 2806 in the panel certificates modulo 53. -/
noncomputable def e53x2806 : Entry := ⟨((405,540,-420),(180,-555,-540),(-660,180,-405)),0,0,52⟩
/-- Rotation entry 2807 in the panel certificates modulo 53. -/
noncomputable def e53x2807 : Entry := ⟨((-230,610,-455),(370,505,490),(-665,70,430)),1,0,19⟩
/-- Rotation entry 2808 in the panel certificates modulo 53. -/
noncomputable def e53x2808 : Entry := ⟨((265,730,-170),(-530,55,-590),(-530,310,505)),1,0,29⟩
/-- Rotation entry 2809 in the panel certificates modulo 53. -/
noncomputable def e53x2809 : Entry := ⟨((-50,670,-425),(775,-50,-170),(-170,-425,-650)),1,0,35⟩
/-- Rotation entry 2810 in the panel certificates modulo 53. -/
noncomputable def e53x2810 : Entry := ⟨((-665,370,-230),(-70,-505,-610),(430,490,-455)),1,0,48⟩
/-- Rotation entry 2811 in the panel certificates modulo 53. -/
noncomputable def e53x2811 : Entry := ⟨((-730,295,-110),(230,310,-695),(-215,-670,-370)),4,0,35⟩
/-- Rotation entry 2812 in the panel certificates modulo 53. -/
noncomputable def e53x2812 : Entry := ⟨((-420,675,0),(540,336,477),(-405,-252,636)),0,6,1⟩
/-- Rotation entry 2813 in the panel certificates modulo 53. -/
noncomputable def e53x2813 : Entry := ⟨((-540,477,-336),(405,636,252),(420,0,-675)),0,6,2⟩
/-- Rotation entry 2814 in the panel certificates modulo 53. -/
noncomputable def e53x2814 : Entry := ⟨((-720,-285,180),(285,-288,684),(-180,684,363)),0,6,14⟩
/-- Rotation entry 2815 in the panel certificates modulo 53. -/
noncomputable def e53x2815 : Entry := ⟨((285,684,288),(720,-180,-285),(-180,363,-684)),0,6,18⟩
/-- Rotation entry 2816 in the panel certificates modulo 53. -/
noncomputable def e53x2816 : Entry := ⟨((285,288,-684),(-180,-684,-363),(-720,285,-180)),0,6,19⟩
/-- Rotation entry 2817 in the panel certificates modulo 53. -/
noncomputable def e53x2817 : Entry := ⟨((-555,-468,324),(180,285,720),(-540,576,-93)),0,6,21⟩
/-- Rotation entry 2818 in the panel certificates modulo 53. -/
noncomputable def e53x2818 : Entry := ⟨((-675,-252,336),(420,-405,540),(0,636,477)),0,6,31⟩
/-- Rotation entry 2819 in the panel certificates modulo 53. -/
noncomputable def e53x2819 : Entry := ⟨((-405,660,-180),(180,-99,-768),(-660,-432,-99)),0,6,39⟩
/-- Rotation entry 2820 in the panel certificates modulo 53. -/
noncomputable def e53x2820 : Entry := ⟨((180,72,-771),(555,540,180),(-540,579,-72)),0,6,48⟩
/-- Rotation entry 2821 in the panel certificates modulo 53. -/
noncomputable def e53x2821 : Entry := ⟨((-405,-420,-540),(540,189,-552),(-420,648,-189)),0,6,51⟩
/-- Rotation entry 2822 in the panel certificates modulo 53. -/
noncomputable def e53x2822 : Entry := ⟨((-695,370,-110),(110,407,674),(-370,-574,407)),1,6,7⟩
/-- Rotation entry 2823 in the panel certificates modulo 53. -/
noncomputable def e53x2823 : Entry := ⟨((-590,439,-302),(-530,-530,265),(55,-398,-686)),1,6,17⟩
/-- Rotation entry 2824 in the panel certificates modulo 53. -/
noncomputable def e53x2824 : Entry := ⟨((-610,247,-446),(455,-50,-650),(230,754,103)),4,6,6⟩
/-- Rotation entry 2825 in the panel certificates modulo 53. -/
noncomputable def e53x2825 : Entry := ⟨((-505,-446,-422),(-370,-215,670),(-490,622,-71)),4,6,54⟩
/-- Rotation entry 2826 in the panel certificates modulo 53. -/
noncomputable def e53x2826 : Entry := ⟨((-265,530,530),(742,106,265),(106,583,-530)),1,1,0⟩
/-- Rotation entry 2827 in the panel certificates modulo 53. -/
noncomputable def e53x2827 : Entry := ⟨((-730,-265,170),(-55,530,590),(-310,530,-505)),1,0,2⟩
/-- Rotation entry 2828 in the panel certificates modulo 53. -/
noncomputable def e53x2828 : Entry := ⟨((-310,-295,-670),(695,110,-370),(-230,730,-215)),1,0,5⟩
/-- Rotation entry 2829 in the panel certificates modulo 53. -/
noncomputable def e53x2829 : Entry := ⟨((-310,-55,-730),(505,-590,-170),(530,530,-265)),1,0,17⟩
/-- Rotation entry 2830 in the panel certificates modulo 53. -/
noncomputable def e53x2830 : Entry := ⟨((-650,295,-350),(50,650,455),(455,350,-550)),1,0,18⟩
/-- Rotation entry 2831 in the panel certificates modulo 53. -/
noncomputable def e53x2831 : Entry := ⟨((-265,170,-730),(530,-505,-310),(-530,-590,55)),1,0,30⟩
/-- Rotation entry 2832 in the panel certificates modulo 53. -/
noncomputable def e53x2832 : Entry := ⟨((-310,505,-530),(-55,-590,-530),(-730,-170,265)),4,0,4⟩
/-- Rotation entry 2833 in the panel certificates modulo 53. -/
noncomputable def e53x2833 : Entry := ⟨((-455,650,50),(-350,-295,650),(550,350,455)),4,0,9⟩
/-- Rotation entry 2834 in the panel certificates modulo 53. -/
noncomputable def e53x2834 : Entry := ⟨((-530,590,-55),(-265,-170,730),(530,505,310)),4,0,30⟩
/-- Rotation entry 2835 in the panel certificates modulo 53. -/
noncomputable def e53x2835 : Entry := ⟨((-650,425,170),(-425,-670,50),(170,-50,775)),4,0,53⟩
/-- Rotation entry 2836 in the panel certificates modulo 53. -/
noncomputable def e53x2836 : Entry := ⟨((-180,-120,-765),(405,-684,12),(-660,-387,216)),0,6,6⟩
/-- Rotation entry 2837 in the panel certificates modulo 53. -/
noncomputable def e53x2837 : Entry := ⟨((-720,285,-180),(-180,-684,-363),(285,288,-684)),0,6,19⟩
/-- Rotation entry 2838 in the panel certificates modulo 53. -/
noncomputable def e53x2838 : Entry := ⟨((120,315,-720),(-315,-648,-336),(-720,336,27)),0,6,26⟩
/-- Rotation entry 2839 in the panel certificates modulo 53. -/
noncomputable def e53x2839 : Entry := ⟨((-285,576,-468),(720,93,-324),(180,540,555)),0,6,32⟩
/-- Rotation entry 2840 in the panel certificates modulo 53. -/
noncomputable def e53x2840 : Entry := ⟨((-420,189,648),(405,-540,420),(-540,-552,-189)),0,6,53⟩
/-- Rotation entry 2841 in the panel certificates modulo 53. -/
noncomputable def e53x2841 : Entry := ⟨((-530,55,-590),(530,398,-439),(-265,686,302)),1,6,29⟩
/-- Rotation entry 2842 in the panel certificates modulo 53. -/
noncomputable def e53x2842 : Entry := ⟨((-730,170,-265),(-55,590,530),(310,505,-530)),1,0,1⟩
/-- Rotation entry 2843 in the panel certificates modulo 53. -/
noncomputable def e53x2843 : Entry := ⟨((-675,0,420),(252,636,405),(336,-477,540)),0,1,3⟩
/-- Rotation entry 2844 in the panel certificates modulo 53. -/
noncomputable def e53x2844 : Entry := ⟨((-72,579,-540),(-180,-540,-555),(-771,72,180)),0,1,32⟩
/-- Rotation entry 2845 in the panel certificates modulo 53. -/
noncomputable def e53x2845 : Entry := ⟨((-771,72,-180),(72,-579,-540),(-180,-540,555)),0,1,51⟩
/-- Rotation entry 2846 in the panel certificates modulo 53. -/
noncomputable def e53x2846 : Entry := ⟨((-720,-120,315),(336,-315,648),(-27,-720,-336)),0,2,7⟩
/-- Rotation entry 2847 in the panel certificates modulo 53. -/
noncomputable def e53x2847 : Entry := ⟨((-603,-120,-504),(504,-315,-528),(-120,-720,315)),0,2,21⟩
/-- Rotation entry 2848 in the panel certificates modulo 53. -/
noncomputable def e53x2848 : Entry := ⟨((-405,636,252),(420,0,675),(540,477,-336)),0,6,3⟩
/-- Rotation entry 2849 in the panel certificates modulo 53. -/
noncomputable def e53x2849 : Entry := ⟨((-439,530,398),(590,530,-55),(302,-265,686)),1,2,3⟩
/-- Rotation entry 2850 in the panel certificates modulo 53. -/
noncomputable def e53x2850 : Entry := ⟨((-530,583,-106),(530,530,265),(-265,-106,742)),2,5,0⟩
/-- Rotation entry 2851 in the panel certificates modulo 53. -/
noncomputable def e53x2851 : Entry := ⟨((120,-765,180),(720,180,285),(-315,120,720)),0,0,15⟩
/-- Rotation entry 2852 in the panel certificates modulo 53. -/
noncomputable def e53x2852 : Entry := ⟨((120,-720,315),(765,180,120),(-180,285,720)),0,0,28⟩
/-- Rotation entry 2853 in the panel certificates modulo 53. -/
noncomputable def e53x2853 : Entry := ⟨((-55,590,530),(-730,170,-265),(-310,-505,530)),1,0,1⟩
/-- Rotation entry 2854 in the panel certificates modulo 53. -/
noncomputable def e53x2854 : Entry := ⟨((-230,-455,610),(370,490,505),(-665,430,70)),1,0,16⟩
/-- Rotation entry 2855 in the panel certificates modulo 53. -/
noncomputable def e53x2855 : Entry := ⟨((265,-170,730),(-530,-590,55),(-530,505,310)),1,0,30⟩
/-- Rotation entry 2856 in the panel certificates modulo 53. -/
noncomputable def e53x2856 : Entry := ⟨((-770,55,190),(70,790,55),(-185,70,-770)),1,0,36⟩
/-- Rotation entry 2857 in the panel certificates modulo 53. -/
noncomputable def e53x2857 : Entry := ⟨((-665,-230,370),(-70,-610,-505),(430,-455,490)),1,0,46⟩
/-- Rotation entry 2858 in the panel certificates modulo 53. -/
noncomputable def e53x2858 : Entry := ⟨((-420,675,0),(-405,-252,-636),(-540,-336,477)),0,5,1⟩
/-- Rotation entry 2859 in the panel certificates modulo 53. -/
noncomputable def e53x2859 : Entry := ⟨((-540,-477,-336),(-405,636,-252),(-420,0,675)),0,5,2⟩
/-- Rotation entry 2860 in the panel certificates modulo 53. -/
noncomputable def e53x2860 : Entry := ⟨((-720,180,-285),(285,684,-288),(-180,363,684)),0,5,17⟩
/-- Rotation entry 2861 in the panel certificates modulo 53. -/
noncomputable def e53x2861 : Entry := ⟨((285,288,684),(720,-285,-180),(-180,-684,363)),0,5,20⟩
/-- Rotation entry 2862 in the panel certificates modulo 53. -/
noncomputable def e53x2862 : Entry := ⟨((-555,324,-468),(180,720,285),(-540,-93,576)),0,5,23⟩
/-- Rotation entry 2863 in the panel certificates modulo 53. -/
noncomputable def e53x2863 : Entry := ⟨((-405,-540,-420),(540,-552,189),(-420,-189,648)),0,5,33⟩
/-- Rotation entry 2864 in the panel certificates modulo 53. -/
noncomputable def e53x2864 : Entry := ⟨((-405,-180,660),(180,-768,-99),(-660,-99,-432)),0,5,34⟩
/-- Rotation entry 2865 in the panel certificates modulo 53. -/
noncomputable def e53x2865 : Entry := ⟨((-675,336,-252),(420,540,-405),(0,477,636)),0,5,40⟩
/-- Rotation entry 2866 in the panel certificates modulo 53. -/
noncomputable def e53x2866 : Entry := ⟨((180,-771,72),(555,180,540),(-540,-72,579)),0,5,46⟩
/-- Rotation entry 2867 in the panel certificates modulo 53. -/
noncomputable def e53x2867 : Entry := ⟨((-695,-110,370),(110,674,407),(-370,407,-574)),1,5,5⟩
/-- Rotation entry 2868 in the panel certificates modulo 53. -/
noncomputable def e53x2868 : Entry := ⟨((-590,-302,439),(-530,265,-530),(55,-686,-398)),1,5,14⟩
/-- Rotation entry 2869 in the panel certificates modulo 53. -/
noncomputable def e53x2869 : Entry := ⟨((-610,-446,247),(455,-650,-50),(230,103,754)),4,5,9⟩
/-- Rotation entry 2870 in the panel certificates modulo 53. -/
noncomputable def e53x2870 : Entry := ⟨((-505,-422,-446),(-370,670,-215),(-490,-71,622)),4,5,36⟩
/-- Rotation entry 2871 in the panel certificates modulo 53. -/
noncomputable def e53x2871 : Entry := ⟨((-265,530,530),(742,265,106),(106,-530,583)),1,2,0⟩
/-- Rotation entry 2872 in the panel certificates modulo 53. -/
noncomputable def e53x2872 : Entry := ⟨((-730,170,-265),(-55,590,530),(-310,-505,530)),1,0,1⟩
/-- Rotation entry 2873 in the panel certificates modulo 53. -/
noncomputable def e53x2873 : Entry := ⟨((-310,-670,-295),(695,-370,110),(-230,-215,730)),1,0,7⟩
/-- Rotation entry 2874 in the panel certificates modulo 53. -/
noncomputable def e53x2874 : Entry := ⟨((-310,-730,-55),(505,-170,-590),(530,-265,530)),1,0,14⟩
/-- Rotation entry 2875 in the panel certificates modulo 53. -/
noncomputable def e53x2875 : Entry := ⟨((-265,-730,170),(530,-310,-505),(-530,55,-590)),1,0,29⟩
/-- Rotation entry 2876 in the panel certificates modulo 53. -/
noncomputable def e53x2876 : Entry := ⟨((-425,-50,670),(-170,775,-50),(650,170,425)),1,0,37⟩
/-- Rotation entry 2877 in the panel certificates modulo 53. -/
noncomputable def e53x2877 : Entry := ⟨((-730,265,-170),(310,530,-505),(-55,-530,-590)),4,0,3⟩
/-- Rotation entry 2878 in the panel certificates modulo 53. -/
noncomputable def e53x2878 : Entry := ⟨((-530,-55,590),(-265,730,-170),(530,310,505)),4,0,29⟩
/-- Rotation entry 2879 in the panel certificates modulo 53. -/
noncomputable def e53x2879 : Entry := ⟨((-650,170,425),(-425,50,-670),(170,775,-50)),4,0,32⟩
/-- Rotation entry 2880 in the panel certificates modulo 53. -/
noncomputable def e53x2880 : Entry := ⟨((-660,-387,-216),(405,-684,-12),(180,120,-765)),0,5,5⟩
/-- Rotation entry 2881 in the panel certificates modulo 53. -/
noncomputable def e53x2881 : Entry := ⟨((-720,-180,285),(-180,-363,-684),(285,-684,288)),0,5,16⟩
/-- Rotation entry 2882 in the panel certificates modulo 53. -/
noncomputable def e53x2882 : Entry := ⟨((-420,648,189),(405,420,-540),(540,189,552)),0,5,32⟩
/-- Rotation entry 2883 in the panel certificates modulo 53. -/
noncomputable def e53x2883 : Entry := ⟨((-285,-468,576),(720,-324,93),(180,555,540)),0,5,53⟩
/-- Rotation entry 2884 in the panel certificates modulo 53. -/
noncomputable def e53x2884 : Entry := ⟨((-530,439,-398),(-265,302,686),(-530,-590,55)),1,5,30⟩
/-- Rotation entry 2885 in the panel certificates modulo 53. -/
noncomputable def e53x2885 : Entry := ⟨((-730,-265,170),(-55,530,590),(310,-530,505)),1,0,2⟩
/-- Rotation entry 2886 in the panel certificates modulo 53. -/
noncomputable def e53x2886 : Entry := ⟨((-720,315,-120),(336,648,-315),(-27,-336,-720)),0,1,5⟩
/-- Rotation entry 2887 in the panel certificates modulo 53. -/
noncomputable def e53x2887 : Entry := ⟨((-603,-504,-120),(504,-528,-315),(-120,315,-720)),0,1,23⟩
/-- Rotation entry 2888 in the panel certificates modulo 53. -/
noncomputable def e53x2888 : Entry := ⟨((-93,-324,720),(540,-555,-180),(-576,-468,-285)),0,1,40⟩
/-- Rotation entry 2889 in the panel certificates modulo 53. -/
noncomputable def e53x2889 : Entry := ⟨((-675,420,0),(252,405,636),(336,540,-477)),0,2,4⟩
/-- Rotation entry 2890 in the panel certificates modulo 53. -/
noncomputable def e53x2890 : Entry := ⟨((-771,-180,72),(72,-540,-579),(-180,555,-540)),0,2,33⟩
/-- Rotation entry 2891 in the panel certificates modulo 53. -/
noncomputable def e53x2891 : Entry := ⟨((-72,-540,579),(-180,-555,-540),(-771,180,72)),0,2,53⟩
/-- Rotation entry 2892 in the panel certificates modulo 53. -/
noncomputable def e53x2892 : Entry := ⟨((-420,648,189),(405,420,-540),(-540,-189,-552)),0,5,32⟩
/-- Rotation entry 2893 in the panel certificates modulo 53. -/
noncomputable def e53x2893 : Entry := ⟨((-439,398,530),(590,-55,530),(302,686,-265)),1,1,4⟩
/-- Rotation entry 2894 in the panel certificates modulo 53. -/
noncomputable def e53x2894 : Entry := ⟨((-530,530,-265),(-530,-265,530),(265,530,530)),4,0,0⟩
/-- Rotation entry 2895 in the panel certificates modulo 53. -/
noncomputable def e53x2895 : Entry := ⟨((0,795,0),(636,0,-477),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 2896 in the panel certificates modulo 53. -/
noncomputable def e53x2896 : Entry := ⟨((0,636,477),(0,-477,636),(795,0,0)),0,6,0⟩
/-- Rotation entry 2897 in the panel certificates modulo 53. -/
noncomputable def e53x2897 : Entry := ⟨((675,0,420),(420,0,-675),(0,795,0)),0,0,2⟩
/-- Rotation entry 2898 in the panel certificates modulo 53. -/
noncomputable def e53x2898 : Entry := ⟨((-180,765,-120),(-720,-120,315),(285,180,720)),0,0,7⟩
/-- Rotation entry 2899 in the panel certificates modulo 53. -/
noncomputable def e53x2899 : Entry := ⟨((720,180,285),(120,-765,180),(315,-120,-720)),0,0,15⟩
/-- Rotation entry 2900 in the panel certificates modulo 53. -/
noncomputable def e53x2900 : Entry := ⟨((720,-180,285),(315,120,-720),(120,765,180)),0,0,17⟩
/-- Rotation entry 2901 in the panel certificates modulo 53. -/
noncomputable def e53x2901 : Entry := ⟨((120,765,-180),(-720,180,285),(315,120,720)),0,0,18⟩
/-- Rotation entry 2902 in the panel certificates modulo 53. -/
noncomputable def e53x2902 : Entry := ⟨((315,720,-120),(720,-285,180),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 2903 in the panel certificates modulo 53. -/
noncomputable def e53x2903 : Entry := ⟨((120,720,-315),(-765,180,120),(180,285,720)),0,0,21⟩
/-- Rotation entry 2904 in the panel certificates modulo 53. -/
noncomputable def e53x2904 : Entry := ⟨((-180,720,-285),(-765,-120,180),(120,315,720)),0,0,25⟩
/-- Rotation entry 2905 in the panel certificates modulo 53. -/
noncomputable def e53x2905 : Entry := ⟨((-420,540,-405),(-405,180,660),(540,555,180)),0,0,41⟩
/-- Rotation entry 2906 in the panel certificates modulo 53. -/
noncomputable def e53x2906 : Entry := ⟨((-180,405,-660),(-540,420,405),(555,540,180)),0,0,48⟩
/-- Rotation entry 2907 in the panel certificates modulo 53. -/
noncomputable def e53x2907 : Entry := ⟨((555,540,-180),(180,-405,-660),(-540,420,-405)),0,0,50⟩
/-- Rotation entry 2908 in the panel certificates modulo 53. -/
noncomputable def e53x2908 : Entry := ⟨((-265,530,-530),(-170,-590,-505),(730,55,-310)),2,0,10⟩
/-- Rotation entry 2909 in the panel certificates modulo 53. -/
noncomputable def e53x2909 : Entry := ⟨((310,730,-55),(530,-265,-530),(505,-170,590)),2,0,13⟩
/-- Rotation entry 2910 in the panel certificates modulo 53. -/
noncomputable def e53x2910 : Entry := ⟨((-295,110,730),(-310,695,-230),(670,370,215)),2,0,44⟩
/-- Rotation entry 2911 in the panel certificates modulo 53. -/
noncomputable def e53x2911 : Entry := ⟨((665,230,370),(-70,-610,505),(-430,455,490)),2,0,49⟩
/-- Rotation entry 2912 in the panel certificates modulo 53. -/
noncomputable def e53x2912 : Entry := ⟨((-455,490,-430),(-230,370,665),(610,505,-70)),2,0,51⟩
/-- Rotation entry 2913 in the panel certificates modulo 53. -/
noncomputable def e53x2913 : Entry := ⟨((70,790,-55),(770,-55,190),(185,-70,-770)),2,0,53⟩
/-- Rotation entry 2914 in the panel certificates modulo 53. -/
noncomputable def e53x2914 : Entry := ⟨((-505,-70,610),(370,-665,230),(490,430,455)),2,0,35⟩
/-- Rotation entry 2915 in the panel certificates modulo 53. -/
noncomputable def e53x2915 : Entry := ⟨((-50,775,170),(-670,50,-425),(-425,-170,650)),2,0,48⟩
/-- Rotation entry 2916 in the panel certificates modulo 53. -/
noncomputable def e53x2916 : Entry := ⟨((610,505,-70),(-455,490,-430),(230,-370,-665)),2,0,51⟩
/-- Rotation entry 2917 in the panel certificates modulo 53. -/
noncomputable def e53x2917 : Entry := ⟨((180,765,-120),(747,-204,-180),(204,72,765)),0,1,10⟩
/-- Rotation entry 2918 in the panel certificates modulo 53. -/
noncomputable def e53x2918 : Entry := ⟨((336,315,-648),(-720,120,-315),(-27,720,336)),0,3,10⟩
/-- Rotation entry 2919 in the panel certificates modulo 53. -/
noncomputable def e53x2919 : Entry := ⟨((684,363,180),(288,-684,285),(285,-180,-720)),0,4,10⟩
/-- Rotation entry 2920 in the panel certificates modulo 53. -/
noncomputable def e53x2920 : Entry := ⟨((540,-93,576),(555,324,-468),(-180,720,285)),0,5,26⟩
/-- Rotation entry 2921 in the panel certificates modulo 53. -/
noncomputable def e53x2921 : Entry := ⟨((180,285,-720),(-765,180,-120),(120,720,315)),0,0,22⟩
/-- Rotation entry 2922 in the panel certificates modulo 53. -/
noncomputable def e53x2922 : Entry := ⟨((-430,665,70),(-490,-370,505),(455,230,610)),2,0,23⟩
/-- Rotation entry 2923 in the panel certificates modulo 53. -/
noncomputable def e53x2923 : Entry := ⟨((-295,110,730),(310,-695,230),(670,370,215)),2,0,44⟩
/-- Rotation entry 2924 in the panel certificates modulo 53. -/
noncomputable def e53x2924 : Entry := ⟨((540,555,-180),(576,-468,285),(93,-324,-720)),0,4,35⟩
/-- Rotation entry 2925 in the panel certificates modulo 53. -/
noncomputable def e53x2925 : Entry := ⟨((180,660,-405),(-768,99,-180),(-99,432,660)),0,4,46⟩
/-- Rotation entry 2926 in the panel certificates modulo 53. -/
noncomputable def e53x2926 : Entry := ⟨((405,-180,660),(-660,99,432),(180,768,99)),0,5,35⟩
/-- Rotation entry 2927 in the panel certificates modulo 53. -/
noncomputable def e53x2927 : Entry := ⟨((555,180,540),(180,-771,72),(540,72,-579)),0,5,46⟩
/-- Rotation entry 2928 in the panel certificates modulo 53. -/
noncomputable def e53x2928 : Entry := ⟨((-70,665,430),(610,-230,455),(505,370,-490)),2,0,11⟩
/-- Rotation entry 2929 in the panel certificates modulo 53. -/
noncomputable def e53x2929 : Entry := ⟨((230,455,610),(665,-430,70),(-370,-490,505)),2,0,15⟩
/-- Rotation entry 2930 in the panel certificates modulo 53. -/
noncomputable def e53x2930 : Entry := ⟨((530,530,265),(-310,-55,730),(-505,590,-170)),2,0,18⟩
/-- Rotation entry 2931 in the panel certificates modulo 53. -/
noncomputable def e53x2931 : Entry := ⟨((-230,610,455),(-370,-505,490),(-665,70,-430)),2,0,20⟩
/-- Rotation entry 2932 in the panel certificates modulo 53. -/
noncomputable def e53x2932 : Entry := ⟨((285,684,-288),(-720,180,-285),(180,-363,-684)),0,5,17⟩
/-- Rotation entry 2933 in the panel certificates modulo 53. -/
noncomputable def e53x2933 : Entry := ⟨((-695,370,110),(230,215,730),(310,670,-295)),2,0,8⟩
/-- Rotation entry 2934 in the panel certificates modulo 53. -/
noncomputable def e53x2934 : Entry := ⟨((295,730,110),(310,-230,695),(670,-215,-370)),2,0,43⟩
/-- Rotation entry 2935 in the panel certificates modulo 53. -/
noncomputable def e53x2935 : Entry := ⟨((180,540,-555),(771,-72,180),(-72,579,540)),0,1,51⟩
/-- Rotation entry 2936 in the panel certificates modulo 53. -/
noncomputable def e53x2936 : Entry := ⟨((-660,405,180),(99,-180,768),(432,660,99)),0,3,51⟩
/-- Rotation entry 2937 in the panel certificates modulo 53. -/
noncomputable def e53x2937 : Entry := ⟨((-93,324,720),(576,-468,285),(-540,-555,180)),0,4,35⟩
/-- Rotation entry 2938 in the panel certificates modulo 53. -/
noncomputable def e53x2938 : Entry := ⟨((295,154,722),(110,-778,121),(730,55,-310)),2,5,10⟩
/-- Rotation entry 2939 in the panel certificates modulo 53. -/
noncomputable def e53x2939 : Entry := ⟨((265,-530,530),(530,-265,-530),(530,530,265)),2,0,0⟩
/-- Rotation entry 2940 in the panel certificates modulo 53. -/
noncomputable def e53x2940 : Entry := ⟨((-420,405,-540),(-540,180,555),(405,660,180)),0,0,31⟩
/-- Rotation entry 2941 in the panel certificates modulo 53. -/
noncomputable def e53x2941 : Entry := ⟨((-216,387,660),(-765,-120,-180),(12,-684,405)),0,1,26⟩
/-- Rotation entry 2942 in the panel certificates modulo 53. -/
noncomputable def e53x2942 : Entry := ⟨((765,120,180),(204,-180,-747),(-72,765,-204)),0,3,26⟩
/-- Rotation entry 2943 in the panel certificates modulo 53. -/
noncomputable def e53x2943 : Entry := ⟨((-603,504,120),(-504,-528,-315),(-120,-315,720)),0,4,26⟩
/-- Rotation entry 2944 in the panel certificates modulo 53. -/
noncomputable def e53x2944 : Entry := ⟨((720,-120,315),(120,-603,-504),(-315,-504,528)),0,5,10⟩
/-- Rotation entry 2945 in the panel certificates modulo 53. -/
noncomputable def e53x2945 : Entry := ⟨((350,650,295),(455,50,-650),(-550,455,-350)),2,0,12⟩
/-- Rotation entry 2946 in the panel certificates modulo 53. -/
noncomputable def e53x2946 : Entry := ⟨((-230,370,665),(-455,490,-430),(-610,-505,70)),2,0,51⟩
/-- Rotation entry 2947 in the panel certificates modulo 53. -/
noncomputable def e53x2947 : Entry := ⟨((-555,540,-180),(-180,72,771),(540,579,72)),0,5,43⟩
/-- Rotation entry 2948 in the panel certificates modulo 53. -/
noncomputable def e53x2948 : Entry := ⟨((-684,363,-180),(285,180,-720),(288,684,285)),0,1,8⟩
/-- Rotation entry 2949 in the panel certificates modulo 53. -/
noncomputable def e53x2949 : Entry := ⟨((-336,315,648),(-27,-720,336),(-720,-120,-315)),0,3,8⟩
/-- Rotation entry 2950 in the panel certificates modulo 53. -/
noncomputable def e53x2950 : Entry := ⟨((99,768,180),(660,-180,405),(432,99,-660)),0,4,52⟩
/-- Rotation entry 2951 in the panel certificates modulo 53. -/
noncomputable def e53x2951 : Entry := ⟨((-285,468,-576),(-720,-324,93),(-180,555,540)),0,5,52⟩
/-- Rotation entry 2952 in the panel certificates modulo 53. -/
noncomputable def e53x2952 : Entry := ⟨((583,106,530),(106,742,-265),(-530,265,530)),2,4,0⟩
/-- Rotation entry 2953 in the panel certificates modulo 53. -/
noncomputable def e53x2953 : Entry := ⟨((-265,-106,742),(-530,-530,-265),(530,-583,106)),2,5,0⟩
/-- Rotation entry 2954 in the panel certificates modulo 53. -/
noncomputable def e53x2954 : Entry := ⟨((0,420,675),(-795,0,0),(0,-675,420)),0,0,30⟩
/-- Rotation entry 2955 in the panel certificates modulo 53. -/
noncomputable def e53x2955 : Entry := ⟨((295,670,-310),(110,-370,-695),(-730,215,-230)),2,0,16⟩
/-- Rotation entry 2956 in the panel certificates modulo 53. -/
noncomputable def e53x2956 : Entry := ⟨((-490,455,430),(-370,230,-665),(-505,-610,70)),2,0,39⟩
/-- Rotation entry 2957 in the panel certificates modulo 53. -/
noncomputable def e53x2957 : Entry := ⟨((-50,670,425),(-775,50,-170),(-170,-425,650)),2,0,41⟩
/-- Rotation entry 2958 in the panel certificates modulo 53. -/
noncomputable def e53x2958 : Entry := ⟨((-55,-70,790),(770,185,70),(-190,770,55)),2,0,42⟩
/-- Rotation entry 2959 in the panel certificates modulo 53. -/
noncomputable def e53x2959 : Entry := ⟨((110,-295,730),(-370,-670,-215),(-695,310,230)),2,0,52⟩
/-- Rotation entry 2960 in the panel certificates modulo 53. -/
noncomputable def e53x2960 : Entry := ⟨((315,720,-120),(504,-120,603),(-528,315,504)),0,3,19⟩
/-- Rotation entry 2961 in the panel certificates modulo 53. -/
noncomputable def e53x2961 : Entry := ⟨((-72,180,771),(-579,-540,72),(540,-555,180)),0,3,34⟩
/-- Rotation entry 2962 in the panel certificates modulo 53. -/
noncomputable def e53x2962 : Entry := ⟨((-432,660,-99),(-660,-405,180),(99,180,768)),0,3,37⟩
/-- Rotation entry 2963 in the panel certificates modulo 53. -/
noncomputable def e53x2963 : Entry := ⟨((180,405,660),(-99,-660,432),(768,-180,-99)),0,3,43⟩
/-- Rotation entry 2964 in the panel certificates modulo 53. -/
noncomputable def e53x2964 : Entry := ⟨((574,505,218),(265,-530,530),(482,-310,-551)),2,3,10⟩
/-- Rotation entry 2965 in the panel certificates modulo 53. -/
noncomputable def e53x2965 : Entry := ⟨((106,265,742),(-530,-530,265),(583,-530,106)),1,3,0⟩
/-- Rotation entry 2966 in the panel certificates modulo 53. -/
noncomputable def e53x2966 : Entry := ⟨((370,490,505),(665,-430,-70),(-230,-455,610)),1,0,16⟩
/-- Rotation entry 2967 in the panel certificates modulo 53. -/
noncomputable def e53x2967 : Entry := ⟨((-295,350,650),(-650,-455,-50),(-350,550,-455)),1,0,22⟩
/-- Rotation entry 2968 in the panel certificates modulo 53. -/
noncomputable def e53x2968 : Entry := ⟨((-295,650,350),(-650,-50,-455),(-350,-455,550)),1,0,25⟩
/-- Rotation entry 2969 in the panel certificates modulo 53. -/
noncomputable def e53x2969 : Entry := ⟨((120,180,765),(-387,-660,216),(-684,405,12)),0,3,14⟩
/-- Rotation entry 2970 in the panel certificates modulo 53. -/
noncomputable def e53x2970 : Entry := ⟨((-315,-120,720),(648,315,336),(-336,720,-27)),0,3,17⟩
/-- Rotation entry 2971 in the panel certificates modulo 53. -/
noncomputable def e53x2971 : Entry := ⟨((216,660,387),(12,-405,684),(765,-180,-120)),0,3,21⟩
/-- Rotation entry 2972 in the panel certificates modulo 53. -/
noncomputable def e53x2972 : Entry := ⟨((70,55,790),(-770,190,55),(185,770,-70)),1,0,54⟩
/-- Rotation entry 2973 in the panel certificates modulo 53. -/
noncomputable def e53x2973 : Entry := ⟨((216,660,387),(-12,405,-684),(765,-180,-120)),0,3,21⟩
/-- Rotation entry 2974 in the panel certificates modulo 53. -/
noncomputable def e53x2974 : Entry := ⟨((110,695,-370),(730,-230,-215),(295,310,670)),1,0,13⟩
/-- Rotation entry 2975 in the panel certificates modulo 53. -/
noncomputable def e53x2975 : Entry := ⟨((675,420,0),(-336,540,-477),(-252,405,636)),0,3,1⟩
/-- Rotation entry 2976 in the panel certificates modulo 53. -/
noncomputable def e53x2976 : Entry := ⟨((-315,120,720),(-648,315,-336),(336,720,27)),0,3,15⟩
/-- Rotation entry 2977 in the panel certificates modulo 53. -/
noncomputable def e53x2977 : Entry := ⟨((-610,230,455),(505,370,490),(70,-665,430)),1,0,12⟩
/-- Rotation entry 2978 in the panel certificates modulo 53. -/
noncomputable def e53x2978 : Entry := ⟨((350,455,-550),(650,50,455),(-295,650,350)),1,0,25⟩
/-- Rotation entry 2979 in the panel certificates modulo 53. -/
noncomputable def e53x2979 : Entry := ⟨((-790,-55,-70),(70,-770,-185),(-55,-190,770)),1,0,43⟩
/-- Rotation entry 2980 in the panel certificates modulo 53. -/
noncomputable def e53x2980 : Entry := ⟨((-505,310,530),(590,55,530),(170,730,-265)),3,0,1⟩
/-- Rotation entry 2981 in the panel certificates modulo 53. -/
noncomputable def e53x2981 : Entry := ⟨((-730,265,170),(-310,-530,-505),(-55,-530,590)),3,0,2⟩
/-- Rotation entry 2982 in the panel certificates modulo 53. -/
noncomputable def e53x2982 : Entry := ⟨((-505,370,-490),(-70,-665,-430),(-610,-230,455)),3,0,6⟩
/-- Rotation entry 2983 in the panel certificates modulo 53. -/
noncomputable def e53x2983 : Entry := ⟨((-650,350,295),(-455,-550,-350),(-50,455,-650)),3,0,14⟩
/-- Rotation entry 2984 in the panel certificates modulo 53. -/
noncomputable def e53x2984 : Entry := ⟨((-50,650,-455),(455,-350,-550),(-650,-295,-350)),3,0,16⟩
/-- Rotation entry 2985 in the panel certificates modulo 53. -/
noncomputable def e53x2985 : Entry := ⟨((-730,-215,230),(110,370,695),(-295,670,-310)),3,0,17⟩
/-- Rotation entry 2986 in the panel certificates modulo 53. -/
noncomputable def e53x2986 : Entry := ⟨((-55,730,-310),(-530,-265,-530),(-590,170,505)),3,0,22⟩
/-- Rotation entry 2987 in the panel certificates modulo 53. -/
noncomputable def e53x2987 : Entry := ⟨((-490,430,455),(-370,-665,230),(-505,70,-610)),3,0,34⟩
/-- Rotation entry 2988 in the panel certificates modulo 53. -/
noncomputable def e53x2988 : Entry := ⟨((-55,790,-70),(770,70,185),(-190,55,770)),3,0,35⟩
/-- Rotation entry 2989 in the panel certificates modulo 53. -/
noncomputable def e53x2989 : Entry := ⟨((-70,505,-610),(430,-490,-455),(665,370,230)),3,0,43⟩
/-- Rotation entry 2990 in the panel certificates modulo 53. -/
noncomputable def e53x2990 : Entry := ⟨((-70,610,-505),(665,-230,-370),(-430,-455,-490)),3,0,44⟩
/-- Rotation entry 2991 in the panel certificates modulo 53. -/
noncomputable def e53x2991 : Entry := ⟨((315,120,720),(-528,-504,315),(-504,603,120)),0,1,18⟩
/-- Rotation entry 2992 in the panel certificates modulo 53. -/
noncomputable def e53x2992 : Entry := ⟨((-765,180,120),(-72,204,-765),(204,747,180)),0,1,21⟩
/-- Rotation entry 2993 in the panel certificates modulo 53. -/
noncomputable def e53x2993 : Entry := ⟨((-12,405,-684),(216,660,387),(-765,180,120)),0,3,21⟩
/-- Rotation entry 2994 in the panel certificates modulo 53. -/
noncomputable def e53x2994 : Entry := ⟨((-742,169,230),(-265,-170,-730),(-106,-758,215)),3,1,29⟩
/-- Rotation entry 2995 in the panel certificates modulo 53. -/
noncomputable def e53x2995 : Entry := ⟨((106,530,-583),(-265,-530,-530),(-742,265,106)),4,3,0⟩
/-- Rotation entry 2996 in the panel certificates modulo 53. -/
noncomputable def e53x2996 : Entry := ⟨((-695,110,-370),(310,-295,-670),(230,730,-215)),4,0,12⟩
/-- Rotation entry 2997 in the panel certificates modulo 53. -/
noncomputable def e53x2997 : Entry := ⟨((-650,350,-295),(-455,-550,350),(50,-455,-650)),4,0,13⟩
/-- Rotation entry 2998 in the panel certificates modulo 53. -/
noncomputable def e53x2998 : Entry := ⟨((-457,226,610),(-274,-743,70),(590,-170,505)),4,4,21⟩
/-- Rotation entry 2999 in the panel certificates modulo 53. -/
noncomputable def e53x2999 : Entry := ⟨((-55,530,590),(-730,-265,170),(310,-530,505)),1,0,2⟩
/-- Rotation entry 3000 in the panel certificates modulo 53. -/
noncomputable def e53x3000 : Entry := ⟨((-590,505,-170),(-530,-530,265),(-55,-310,-730)),1,0,26⟩
/-- Rotation entry 3001 in the panel certificates modulo 53. -/
noncomputable def e53x3001 : Entry := ⟨((-288,-285,684),(684,180,363),(-285,720,180)),0,3,12⟩
/-- Rotation entry 3002 in the panel certificates modulo 53. -/
noncomputable def e53x3002 : Entry := ⟨((-215,670,370),(722,50,329),(-254,-425,622)),1,3,34⟩
/-- Rotation entry 3003 in the panel certificates modulo 53. -/
noncomputable def e53x3003 : Entry := ⟨((134,455,638),(695,230,-310),(362,-610,359)),1,3,51⟩
/-- Rotation entry 3004 in the panel certificates modulo 53. -/
noncomputable def e53x3004 : Entry := ⟨((636,0,-477),(0,795,0),(477,0,636)),0,2,0⟩
/-- Rotation entry 3005 in the panel certificates modulo 53. -/
noncomputable def e53x3005 : Entry := ⟨((180,765,-120),(-285,180,720),(720,-120,315)),0,0,10⟩
/-- Rotation entry 3006 in the panel certificates modulo 53. -/
noncomputable def e53x3006 : Entry := ⟨((420,540,405),(-540,555,-180),(-405,-180,660)),0,0,34⟩
/-- Rotation entry 3007 in the panel certificates modulo 53. -/
noncomputable def e53x3007 : Entry := ⟨((405,-660,180),(540,180,-555),(420,405,540)),0,0,39⟩
/-- Rotation entry 3008 in the panel certificates modulo 53. -/
noncomputable def e53x3008 : Entry := ⟨((610,-70,505),(-455,-430,490),(230,-665,-370)),3,0,33⟩
/-- Rotation entry 3009 in the panel certificates modulo 53. -/
noncomputable def e53x3009 : Entry := ⟨((665,370,230),(-70,505,-610),(-430,490,455)),3,0,43⟩
/-- Rotation entry 3010 in the panel certificates modulo 53. -/
noncomputable def e53x3010 : Entry := ⟨((670,425,-50),(-425,650,-170),(-50,170,775)),3,0,46⟩
/-- Rotation entry 3011 in the panel certificates modulo 53. -/
noncomputable def e53x3011 : Entry := ⟨((180,-120,765),(747,-180,-204),(204,765,72)),0,2,12⟩
/-- Rotation entry 3012 in the panel certificates modulo 53. -/
noncomputable def e53x3012 : Entry := ⟨((-12,-405,684),(-765,-180,-120),(216,-660,-387)),0,2,28⟩
/-- Rotation entry 3013 in the panel certificates modulo 53. -/
noncomputable def e53x3013 : Entry := ⟨((336,-648,315),(-720,-315,120),(-27,336,720)),0,4,12⟩
/-- Rotation entry 3014 in the panel certificates modulo 53. -/
noncomputable def e53x3014 : Entry := ⟨((720,315,-120),(120,-504,-603),(-315,528,-504)),0,6,12⟩
/-- Rotation entry 3015 in the panel certificates modulo 53. -/
noncomputable def e53x3015 : Entry := ⟨((660,180,405),(405,-540,-420),(180,555,-540)),0,0,36⟩
/-- Rotation entry 3016 in the panel certificates modulo 53. -/
noncomputable def e53x3016 : Entry := ⟨((55,-70,790),(-770,185,70),(-190,-770,-55)),3,0,39⟩
/-- Rotation entry 3017 in the panel certificates modulo 53. -/
noncomputable def e53x3017 : Entry := ⟨((-555,-180,540),(-180,771,72),(540,72,579)),0,6,49⟩
/-- Rotation entry 3018 in the panel certificates modulo 53. -/
noncomputable def e53x3018 : Entry := ⟨((-295,730,110),(-310,-230,695),(670,215,370)),3,0,50⟩
/-- Rotation entry 3019 in the panel certificates modulo 53. -/
noncomputable def e53x3019 : Entry := ⟨((310,-55,730),(530,-530,-265),(505,590,-170)),3,0,15⟩
/-- Rotation entry 3020 in the panel certificates modulo 53. -/
noncomputable def e53x3020 : Entry := ⟨((295,-310,670),(110,-695,-370),(-730,-230,215)),3,0,19⟩
/-- Rotation entry 3021 in the panel certificates modulo 53. -/
noncomputable def e53x3021 : Entry := ⟨((110,730,-295),(-370,-215,-670),(-695,230,310)),3,0,37⟩
/-- Rotation entry 3022 in the panel certificates modulo 53. -/
noncomputable def e53x3022 : Entry := ⟨((-336,648,315),(-27,336,-720),(-720,-315,-120)),0,4,11⟩
/-- Rotation entry 3023 in the panel certificates modulo 53. -/
noncomputable def e53x3023 : Entry := ⟨((315,-120,720),(504,603,-120),(-528,504,315)),0,4,16⟩
/-- Rotation entry 3024 in the panel certificates modulo 53. -/
noncomputable def e53x3024 : Entry := ⟨((-72,771,180),(-579,72,-540),(540,180,-555)),0,4,39⟩
/-- Rotation entry 3025 in the panel certificates modulo 53. -/
noncomputable def e53x3025 : Entry := ⟨((574,218,505),(265,530,-530),(482,-551,-310)),3,4,12⟩
/-- Rotation entry 3026 in the panel certificates modulo 53. -/
noncomputable def e53x3026 : Entry := ⟨((288,285,684),(285,-720,180),(-684,-180,363)),0,2,11⟩
/-- Rotation entry 3027 in the panel certificates modulo 53. -/
noncomputable def e53x3027 : Entry := ⟨((-216,660,387),(-765,-180,-120),(12,405,-684)),0,2,28⟩
/-- Rotation entry 3028 in the panel certificates modulo 53. -/
noncomputable def e53x3028 : Entry := ⟨((-285,-576,468),(-720,93,-324),(-180,540,555)),0,6,37⟩
/-- Rotation entry 3029 in the panel certificates modulo 53. -/
noncomputable def e53x3029 : Entry := ⟨((295,722,154),(110,121,-778),(730,-310,55)),3,6,12⟩
/-- Rotation entry 3030 in the panel certificates modulo 53. -/
noncomputable def e53x3030 : Entry := ⟨((-265,-530,530),(-170,-505,-590),(730,-310,55)),3,0,12⟩
/-- Rotation entry 3031 in the panel certificates modulo 53. -/
noncomputable def e53x3031 : Entry := ⟨((-455,-430,490),(-230,665,370),(610,-70,505)),3,0,33⟩
/-- Rotation entry 3032 in the panel certificates modulo 53. -/
noncomputable def e53x3032 : Entry := ⟨((-70,430,665),(610,455,-230),(505,-490,370)),3,0,8⟩
/-- Rotation entry 3033 in the panel certificates modulo 53. -/
noncomputable def e53x3033 : Entry := ⟨((490,-505,370),(-455,-610,-230),(430,-70,-665)),3,0,21⟩
/-- Rotation entry 3034 in the panel certificates modulo 53. -/
noncomputable def e53x3034 : Entry := ⟨((70,770,-185),(-790,55,-70),(-55,190,770)),3,0,48⟩
/-- Rotation entry 3035 in the panel certificates modulo 53. -/
noncomputable def e53x3035 : Entry := ⟨((-295,730,110),(310,230,-695),(670,215,370)),3,0,50⟩
/-- Rotation entry 3036 in the panel certificates modulo 53. -/
noncomputable def e53x3036 : Entry := ⟨((405,660,-180),(-660,432,99),(180,99,768)),0,6,42⟩
/-- Rotation entry 3037 in the panel certificates modulo 53. -/
noncomputable def e53x3037 : Entry := ⟨((-405,-420,540),(-660,405,-180),(-180,-540,-555)),0,0,32⟩
/-- Rotation entry 3038 in the panel certificates modulo 53. -/
noncomputable def e53x3038 : Entry := ⟨((-477,0,636),(336,-675,252),(540,420,405)),0,3,45⟩
/-- Rotation entry 3039 in the panel certificates modulo 53. -/
noncomputable def e53x3039 : Entry := ⟨((555,540,180),(180,72,-771),(540,-579,72)),0,6,48⟩
/-- Rotation entry 3040 in the panel certificates modulo 53. -/
noncomputable def e53x3040 : Entry := ⟨((-695,110,370),(230,730,215),(310,-295,670)),3,0,11⟩
/-- Rotation entry 3041 in the panel certificates modulo 53. -/
noncomputable def e53x3041 : Entry := ⟨((370,-505,490),(-665,-70,430),(230,610,455)),3,0,13⟩
/-- Rotation entry 3042 in the panel certificates modulo 53. -/
noncomputable def e53x3042 : Entry := ⟨((530,265,530),(-310,730,-55),(-505,-170,590)),3,0,20⟩
/-- Rotation entry 3043 in the panel certificates modulo 53. -/
noncomputable def e53x3043 : Entry := ⟨((180,-555,540),(771,180,-72),(-72,540,579)),0,2,33⟩
/-- Rotation entry 3044 in the panel certificates modulo 53. -/
noncomputable def e53x3044 : Entry := ⟨((-660,180,405),(-387,120,-684),(-216,-765,-12)),0,3,33⟩
/-- Rotation entry 3045 in the panel certificates modulo 53. -/
noncomputable def e53x3045 : Entry := ⟨((-660,180,405),(99,768,-180),(432,99,660)),0,4,33⟩
/-- Rotation entry 3046 in the panel certificates modulo 53. -/
noncomputable def e53x3046 : Entry := ⟨((-230,455,610),(-370,490,-505),(-665,-430,70)),3,0,18⟩
/-- Rotation entry 3047 in the panel certificates modulo 53. -/
noncomputable def e53x3047 : Entry := ⟨((120,180,765),(684,-405,-12),(387,660,-216)),0,3,14⟩
/-- Rotation entry 3048 in the panel certificates modulo 53. -/
noncomputable def e53x3048 : Entry := ⟨((285,-288,684),(-720,-285,180),(180,-684,-363)),0,6,14⟩
/-- Rotation entry 3049 in the panel certificates modulo 53. -/
noncomputable def e53x3049 : Entry := ⟨((310,295,670),(695,110,-370),(-230,730,-215)),1,0,5⟩
/-- Rotation entry 3050 in the panel certificates modulo 53. -/
noncomputable def e53x3050 : Entry := ⟨((110,-370,695),(730,-215,-230),(295,670,310)),1,0,15⟩
/-- Rotation entry 3051 in the panel certificates modulo 53. -/
noncomputable def e53x3051 : Entry := ⟨((370,505,490),(665,-70,-430),(-230,610,-455)),1,0,19⟩
/-- Rotation entry 3052 in the panel certificates modulo 53. -/
noncomputable def e53x3052 : Entry := ⟨((50,455,650),(455,-550,350),(650,350,-295)),1,0,20⟩
/-- Rotation entry 3053 in the panel certificates modulo 53. -/
noncomputable def e53x3053 : Entry := ⟨((70,790,55),(-770,55,190),(185,-70,770)),1,0,36⟩
/-- Rotation entry 3054 in the panel certificates modulo 53. -/
noncomputable def e53x3054 : Entry := ⟨((-55,770,-190),(-790,-70,-55),(-70,185,770)),1,0,49⟩
/-- Rotation entry 3055 in the panel certificates modulo 53. -/
noncomputable def e53x3055 : Entry := ⟨((675,0,420),(-336,-477,540),(-252,636,405)),0,4,2⟩
/-- Rotation entry 3056 in the panel certificates modulo 53. -/
noncomputable def e53x3056 : Entry := ⟨((-315,720,120),(-648,-336,315),(336,27,720)),0,4,13⟩
/-- Rotation entry 3057 in the panel certificates modulo 53. -/
noncomputable def e53x3057 : Entry := ⟨((-315,720,-120),(648,336,315),(-336,-27,720)),0,4,14⟩
/-- Rotation entry 3058 in the panel certificates modulo 53. -/
noncomputable def e53x3058 : Entry := ⟨((120,765,180),(-387,216,-660),(-684,12,405)),0,4,17⟩
/-- Rotation entry 3059 in the panel certificates modulo 53. -/
noncomputable def e53x3059 : Entry := ⟨((579,-72,540),(-72,771,180),(-540,-180,555)),0,4,39⟩
/-- Rotation entry 3060 in the panel certificates modulo 53. -/
noncomputable def e53x3060 : Entry := ⟨((216,387,660),(12,684,-405),(765,-120,-180)),0,4,23⟩
/-- Rotation entry 3061 in the panel certificates modulo 53. -/
noncomputable def e53x3061 : Entry := ⟨((-670,50,425),(50,-775,170),(-425,-170,-650)),1,0,50⟩
/-- Rotation entry 3062 in the panel certificates modulo 53. -/
noncomputable def e53x3062 : Entry := ⟨((-55,590,530),(-730,170,-265),(310,505,-530)),1,0,1⟩
/-- Rotation entry 3063 in the panel certificates modulo 53. -/
noncomputable def e53x3063 : Entry := ⟨((-590,-170,505),(-530,265,-530),(-55,-730,-310)),1,0,28⟩
/-- Rotation entry 3064 in the panel certificates modulo 53. -/
noncomputable def e53x3064 : Entry := ⟨((-288,684,-285),(684,363,180),(-285,180,720)),0,4,10⟩
/-- Rotation entry 3065 in the panel certificates modulo 53. -/
noncomputable def e53x3065 : Entry := ⟨((134,638,455),(695,-310,230),(362,359,-610)),1,4,33⟩
/-- Rotation entry 3066 in the panel certificates modulo 53. -/
noncomputable def e53x3066 : Entry := ⟨((-215,370,670),(722,329,50),(-254,622,-425)),1,4,39⟩
/-- Rotation entry 3067 in the panel certificates modulo 53. -/
noncomputable def e53x3067 : Entry := ⟨((-610,455,230),(505,490,370),(70,430,-665)),1,0,10⟩
/-- Rotation entry 3068 in the panel certificates modulo 53. -/
noncomputable def e53x3068 : Entry := ⟨((350,-550,455),(650,455,50),(-295,350,650)),1,0,22⟩
/-- Rotation entry 3069 in the panel certificates modulo 53. -/
noncomputable def e53x3069 : Entry := ⟨((-790,-70,-55),(70,-185,-770),(-55,770,-190)),1,0,49⟩
/-- Rotation entry 3070 in the panel certificates modulo 53. -/
noncomputable def e53x3070 : Entry := ⟨((-730,170,265),(-310,-505,-530),(-55,590,-530)),2,0,1⟩
/-- Rotation entry 3071 in the panel certificates modulo 53. -/
noncomputable def e53x3071 : Entry := ⟨((-505,530,310),(590,530,55),(170,-265,730)),2,0,2⟩
/-- Rotation entry 3072 in the panel certificates modulo 53. -/
noncomputable def e53x3072 : Entry := ⟨((-505,-490,370),(-70,-430,-665),(-610,455,-230)),2,0,9⟩
/-- Rotation entry 3073 in the panel certificates modulo 53. -/
noncomputable def e53x3073 : Entry := ⟨((110,695,370),(-730,230,-215),(-295,-310,670)),2,0,14⟩
/-- Rotation entry 3074 in the panel certificates modulo 53. -/
noncomputable def e53x3074 : Entry := ⟨((-650,295,350),(-455,-350,-550),(-50,-650,455)),2,0,17⟩
/-- Rotation entry 3075 in the panel certificates modulo 53. -/
noncomputable def e53x3075 : Entry := ⟨((-50,-455,650),(455,-550,-350),(-650,-350,-295)),2,0,19⟩
/-- Rotation entry 3076 in the panel certificates modulo 53. -/
noncomputable def e53x3076 : Entry := ⟨((-370,695,-110),(-215,-230,-730),(-670,-310,295)),2,0,22⟩
/-- Rotation entry 3077 in the panel certificates modulo 53. -/
noncomputable def e53x3077 : Entry := ⟨((-55,-310,730),(-530,-530,-265),(-590,505,170)),2,0,25⟩
/-- Rotation entry 3078 in the panel certificates modulo 53. -/
noncomputable def e53x3078 : Entry := ⟨((-790,-70,55),(55,-770,-190),(70,-185,770)),2,0,46⟩
/-- Rotation entry 3079 in the panel certificates modulo 53. -/
noncomputable def e53x3079 : Entry := ⟨((-70,-610,505),(430,-455,-490),(665,230,370)),2,0,49⟩
/-- Rotation entry 3080 in the panel certificates modulo 53. -/
noncomputable def e53x3080 : Entry := ⟨((315,720,120),(-528,315,-504),(-504,120,603)),0,2,20⟩
/-- Rotation entry 3081 in the panel certificates modulo 53. -/
noncomputable def e53x3081 : Entry := ⟨((-765,120,180),(-72,-765,204),(204,180,747)),0,2,23⟩
/-- Rotation entry 3082 in the panel certificates modulo 53. -/
noncomputable def e53x3082 : Entry := ⟨((-660,-180,-405),(216,-765,-12),(-387,-120,684)),0,2,36⟩
/-- Rotation entry 3083 in the panel certificates modulo 53. -/
noncomputable def e53x3083 : Entry := ⟨((-742,230,169),(-265,-730,-170),(-106,215,-758)),2,2,30⟩
/-- Rotation entry 3084 in the panel certificates modulo 53. -/
noncomputable def e53x3084 : Entry := ⟨((106,-583,530),(-265,-530,-530),(-742,106,265)),4,4,0⟩
/-- Rotation entry 3085 in the panel certificates modulo 53. -/
noncomputable def e53x3085 : Entry := ⟨((-695,-370,110),(310,-670,-295),(230,-215,730)),4,0,10⟩
/-- Rotation entry 3086 in the panel certificates modulo 53. -/
noncomputable def e53x3086 : Entry := ⟨((-650,-295,350),(-455,350,-550),(50,-650,-455)),4,0,15⟩
/-- Rotation entry 3087 in the panel certificates modulo 53. -/
noncomputable def e53x3087 : Entry := ⟨((110,-695,370),(-407,-370,-574),(-674,110,407)),4,3,20⟩
/-- Rotation entry 3088 in the panel certificates modulo 53. -/
noncomputable def e53x3088 : Entry := ⟨((-457,610,226),(-274,70,-743),(590,505,-170)),4,3,23⟩
/-- Rotation entry 3089 in the panel certificates modulo 53. -/
noncomputable def e53x3089 : Entry := ⟨((-636,-477,0),(0,0,-795),(477,-636,0)),0,4,0⟩
/-- Rotation entry 3090 in the panel certificates modulo 53. -/
noncomputable def e53x3090 : Entry := ⟨((-265,-530,-530),(106,530,-583),(742,-265,-106)),4,3,0⟩
/-- Rotation entry 3091 in the panel certificates modulo 53. -/
noncomputable def e53x3091 : Entry := ⟨((180,-285,720),(-540,-576,-93),(555,-468,-324)),0,5,27⟩
/-- Rotation entry 3092 in the panel certificates modulo 53. -/
noncomputable def e53x3092 : Entry := ⟨((420,-405,-540),(-540,180,-555),(405,660,-180)),0,0,42⟩
/-- Rotation entry 3093 in the panel certificates modulo 53. -/
noncomputable def e53x3093 : Entry := ⟨((110,-370,-695),(295,670,-310),(730,-215,230)),2,0,16⟩
/-- Rotation entry 3094 in the panel certificates modulo 53. -/
noncomputable def e53x3094 : Entry := ⟨((455,-550,-350),(-50,-455,650),(650,350,295)),2,0,19⟩
/-- Rotation entry 3095 in the panel certificates modulo 53. -/
noncomputable def e53x3095 : Entry := ⟨((-215,-230,-730),(-370,695,-110),(670,310,-295)),2,0,22⟩
/-- Rotation entry 3096 in the panel certificates modulo 53. -/
noncomputable def e53x3096 : Entry := ⟨((590,-505,-170),(530,530,265),(-55,-310,730)),2,0,25⟩
/-- Rotation entry 3097 in the panel certificates modulo 53. -/
noncomputable def e53x3097 : Entry := ⟨((530,-505,310),(-530,-590,-55),(265,-170,-730)),2,0,29⟩
/-- Rotation entry 3098 in the panel certificates modulo 53. -/
noncomputable def e53x3098 : Entry := ⟨((530,-55,-590),(-530,310,-505),(-265,-730,-170)),2,0,30⟩
/-- Rotation entry 3099 in the panel certificates modulo 53. -/
noncomputable def e53x3099 : Entry := ⟨((-55,-790,70),(-190,-55,-770),(770,-70,-185)),2,0,34⟩
/-- Rotation entry 3100 in the panel certificates modulo 53. -/
noncomputable def e53x3100 : Entry := ⟨((790,55,-70),(55,190,770),(70,-770,185)),2,0,45⟩
/-- Rotation entry 3101 in the panel certificates modulo 53. -/
noncomputable def e53x3101 : Entry := ⟨((55,-770,-190),(-790,-70,55),(-70,185,-770)),2,0,46⟩
/-- Rotation entry 3102 in the panel certificates modulo 53. -/
noncomputable def e53x3102 : Entry := ⟨((-370,-670,-215),(110,-295,730),(695,-310,-230)),2,0,52⟩
/-- Rotation entry 3103 in the panel certificates modulo 53. -/
noncomputable def e53x3103 : Entry := ⟨((455,-350,-550),(-50,650,-455),(650,295,350)),3,0,16⟩
/-- Rotation entry 3104 in the panel certificates modulo 53. -/
noncomputable def e53x3104 : Entry := ⟨((110,-695,-370),(295,-310,670),(730,230,-215)),3,0,19⟩
/-- Rotation entry 3105 in the panel certificates modulo 53. -/
noncomputable def e53x3105 : Entry := ⟨((-530,-265,-530),(-55,730,-310),(590,-170,-505)),3,0,22⟩
/-- Rotation entry 3106 in the panel certificates modulo 53. -/
noncomputable def e53x3106 : Entry := ⟨((-55,310,-730),(590,505,170),(530,-530,-265)),3,0,24⟩
/-- Rotation entry 3107 in the panel certificates modulo 53. -/
noncomputable def e53x3107 : Entry := ⟨((-215,-730,-230),(-370,-110,695),(670,-295,310)),3,0,25⟩
/-- Rotation entry 3108 in the panel certificates modulo 53. -/
noncomputable def e53x3108 : Entry := ⟨((530,-590,-55),(-530,-505,310),(-265,-170,-730)),3,0,29⟩
/-- Rotation entry 3109 in the panel certificates modulo 53. -/
noncomputable def e53x3109 : Entry := ⟨((530,310,-505),(-530,-55,-590),(265,-730,-170)),3,0,30⟩
/-- Rotation entry 3110 in the panel certificates modulo 53. -/
noncomputable def e53x3110 : Entry := ⟨((-370,-215,-670),(110,730,-295),(695,-230,-310)),3,0,37⟩
/-- Rotation entry 3111 in the panel certificates modulo 53. -/
noncomputable def e53x3111 : Entry := ⟨((-55,70,-790),(-190,-770,-55),(770,-185,-70)),3,0,39⟩
/-- Rotation entry 3112 in the panel certificates modulo 53. -/
noncomputable def e53x3112 : Entry := ⟨((70,185,-770),(55,770,190),(790,-70,55)),3,0,47⟩
/-- Rotation entry 3113 in the panel certificates modulo 53. -/
noncomputable def e53x3113 : Entry := ⟨((55,-190,-770),(-790,55,-70),(-70,-770,185)),3,0,48⟩
/-- Rotation entry 3114 in the panel certificates modulo 53. -/
noncomputable def e53x3114 : Entry := ⟨((610,-505,70),(-455,-490,430),(-230,-370,-665)),3,0,54⟩
/-- Rotation entry 3115 in the panel certificates modulo 53. -/
noncomputable def e53x3115 : Entry := ⟨((-405,-252,-636),(-420,675,0),(540,336,-477)),0,5,1⟩
/-- Rotation entry 3116 in the panel certificates modulo 53. -/
noncomputable def e53x3116 : Entry := ⟨((765,-204,-72),(180,747,-204),(120,180,765)),0,5,14⟩
/-- Rotation entry 3117 in the panel certificates modulo 53. -/
noncomputable def e53x3117 : Entry := ⟨((180,-363,-684),(-720,180,-285),(285,684,-288)),0,5,17⟩
/-- Rotation entry 3118 in the panel certificates modulo 53. -/
noncomputable def e53x3118 : Entry := ⟨((-120,-720,315),(-720,-27,-336),(315,-336,-648)),0,5,21⟩
/-- Rotation entry 3119 in the panel certificates modulo 53. -/
noncomputable def e53x3119 : Entry := ⟨((540,-189,-552),(-405,420,-540),(-420,-648,-189)),0,5,37⟩
/-- Rotation entry 3120 in the panel certificates modulo 53. -/
noncomputable def e53x3120 : Entry := ⟨((675,-252,-336),(0,-636,477),(420,405,540)),0,5,39⟩
/-- Rotation entry 3121 in the panel certificates modulo 53. -/
noncomputable def e53x3121 : Entry := ⟨((120,-684,-387),(-180,-405,660),(-765,-12,-216)),0,5,45⟩
/-- Rotation entry 3122 in the panel certificates modulo 53. -/
noncomputable def e53x3122 : Entry := ⟨((-405,-636,-252),(-420,0,675),(540,-477,336)),0,6,2⟩
/-- Rotation entry 3123 in the panel certificates modulo 53. -/
noncomputable def e53x3123 : Entry := ⟨((540,-552,-189),(-405,-540,420),(-420,-189,-648)),0,6,52⟩
/-- Rotation entry 3124 in the panel certificates modulo 53. -/
noncomputable def e53x3124 : Entry := ⟨((670,295,-310),(425,-526,418),(-50,-518,-601)),2,6,24⟩
/-- Rotation entry 3125 in the panel certificates modulo 53. -/
noncomputable def e53x3125 : Entry := ⟨((670,-310,295),(425,418,-526),(-50,-601,-518)),3,5,27⟩
/-- Rotation entry 3126 in the panel certificates modulo 53. -/
noncomputable def e53x3126 : Entry := ⟨((-295,670,310),(-518,50,-601),(526,425,-418)),4,3,18⟩
/-- Rotation entry 3127 in the panel certificates modulo 53. -/
noncomputable def e53x3127 : Entry := ⟨((-650,-50,-455),(-295,650,350),(350,455,-550)),1,0,25⟩
/-- Rotation entry 3128 in the panel certificates modulo 53. -/
noncomputable def e53x3128 : Entry := ⟨((-747,-180,204),(204,-765,72),(180,120,765)),0,2,6⟩
/-- Rotation entry 3129 in the panel certificates modulo 53. -/
noncomputable def e53x3129 : Entry := ⟨((-230,310,-695),(266,713,230),(-713,166,310)),1,1,34⟩
/-- Rotation entry 3130 in the panel certificates modulo 53. -/
noncomputable def e53x3130 : Entry := ⟨((-391,362,590),(238,-566,505),(-650,-425,-170)),1,1,52⟩
/-- Rotation entry 3131 in the panel certificates modulo 53. -/
noncomputable def e53x3131 : Entry := ⟨((-391,590,362),(238,505,-566),(-650,-170,-425)),1,2,37⟩
/-- Rotation entry 3132 in the panel certificates modulo 53. -/
noncomputable def e53x3132 : Entry := ⟨((-190,55,-770),(770,70,-185),(-55,790,70)),4,0,41⟩
/-- Rotation entry 3133 in the panel certificates modulo 53. -/
noncomputable def e53x3133 : Entry := ⟨((-747,-204,-180),(180,-765,120),(-204,72,765)),0,4,7⟩
/-- Rotation entry 3134 in the panel certificates modulo 53. -/
noncomputable def e53x3134 : Entry := ⟨((-180,540,-555),(72,579,540),(-771,-72,180)),0,4,54⟩
/-- Rotation entry 3135 in the panel certificates modulo 53. -/
noncomputable def e53x3135 : Entry := ⟨((-720,27,-336),(-315,-336,648),(120,-720,-315)),0,6,27⟩
/-- Rotation entry 3136 in the panel certificates modulo 53. -/
noncomputable def e53x3136 : Entry := ⟨((-420,540,405),(675,336,252),(0,477,-636)),0,6,35⟩
/-- Rotation entry 3137 in the panel certificates modulo 53. -/
noncomputable def e53x3137 : Entry := ⟨((-670,310,295),(394,233,650),(167,694,-350)),4,4,28⟩
/-- Rotation entry 3138 in the panel certificates modulo 53. -/
noncomputable def e53x3138 : Entry := ⟨((-790,70,55),(-86,-727,-310),(-23,314,-730)),4,4,44⟩
/-- Rotation entry 3139 in the panel certificates modulo 53. -/
noncomputable def e53x3139 : Entry := ⟨((-70,505,610),(-55,-614,502),(-790,-2,-89)),4,6,45⟩
/-- Rotation entry 3140 in the panel certificates modulo 53. -/
noncomputable def e53x3140 : Entry := ⟨((-477,-636,0),(540,-405,420),(336,-252,-675)),0,1,49⟩
/-- Rotation entry 3141 in the panel certificates modulo 53. -/
noncomputable def e53x3141 : Entry := ⟨((-552,-540,189),(-189,420,648),(-540,405,-420)),0,2,49⟩
/-- Rotation entry 3142 in the panel certificates modulo 53. -/
noncomputable def e53x3142 : Entry := ⟨((-190,-770,55),(770,-185,70),(-55,70,790)),4,0,38⟩
/-- Rotation entry 3143 in the panel certificates modulo 53. -/
noncomputable def e53x3143 : Entry := ⟨((-55,-770,190),(70,185,770),(-790,70,55)),4,0,44⟩
/-- Rotation entry 3144 in the panel certificates modulo 53. -/
noncomputable def e53x3144 : Entry := ⟨((-747,-180,-204),(180,120,-765),(-204,765,72)),0,3,5⟩
/-- Rotation entry 3145 in the panel certificates modulo 53. -/
noncomputable def e53x3145 : Entry := ⟨((-180,-555,540),(72,540,579),(-771,180,-72)),0,3,36⟩
/-- Rotation entry 3146 in the panel certificates modulo 53. -/
noncomputable def e53x3146 : Entry := ⟨((-180,555,540),(-72,540,-579),(-771,-180,-72)),0,3,52⟩
/-- Rotation entry 3147 in the panel certificates modulo 53. -/
noncomputable def e53x3147 : Entry := ⟨((-720,-336,27),(-315,648,-336),(120,-315,-720)),0,5,24⟩
/-- Rotation entry 3148 in the panel certificates modulo 53. -/
noncomputable def e53x3148 : Entry := ⟨((-670,295,310),(394,650,233),(167,-350,694)),4,3,26⟩
/-- Rotation entry 3149 in the panel certificates modulo 53. -/
noncomputable def e53x3149 : Entry := ⟨((-790,55,70),(-86,-310,-727),(-23,-730,314)),4,3,50⟩
/-- Rotation entry 3150 in the panel certificates modulo 53. -/
noncomputable def e53x3150 : Entry := ⟨((-70,610,505),(-55,502,-614),(-790,-89,-2)),4,5,47⟩
/-- Rotation entry 3151 in the panel certificates modulo 53. -/
noncomputable def e53x3151 : Entry := ⟨((-552,189,-540),(-189,648,420),(-540,-420,405)),0,1,43⟩
/-- Rotation entry 3152 in the panel certificates modulo 53. -/
noncomputable def e53x3152 : Entry := ⟨((-477,0,-636),(540,420,-405),(336,-675,-252)),0,2,43⟩
/-- Rotation entry 3153 in the panel certificates modulo 53. -/
noncomputable def e53x3153 : Entry := ⟨((189,552,-540),(-648,-189,-420),(420,-540,-405)),0,1,35⟩
/-- Rotation entry 3154 in the panel certificates modulo 53. -/
noncomputable def e53x3154 : Entry := ⟨((-99,768,180),(-660,-180,405),(432,-99,660)),0,1,53⟩
/-- Rotation entry 3155 in the panel certificates modulo 53. -/
noncomputable def e53x3155 : Entry := ⟨((-468,555,324),(-285,180,-720),(576,540,-93)),0,3,9⟩
/-- Rotation entry 3156 in the panel certificates modulo 53. -/
noncomputable def e53x3156 : Entry := ⟨((-216,765,-12),(-387,-120,-684),(-660,-180,405)),0,3,53⟩
/-- Rotation entry 3157 in the panel certificates modulo 53. -/
noncomputable def e53x3157 : Entry := ⟨((180,765,120),(405,12,-684),(-660,216,-387)),0,5,9⟩
/-- Rotation entry 3158 in the panel certificates modulo 53. -/
noncomputable def e53x3158 : Entry := ⟨((-477,636,0),(-540,-405,-420),(-336,-252,675)),0,4,47⟩
/-- Rotation entry 3159 in the panel certificates modulo 53. -/
noncomputable def e53x3159 : Entry := ⟨((50,425,670),(775,-170,50),(-170,-650,425)),2,0,31⟩
/-- Rotation entry 3160 in the panel certificates modulo 53. -/
noncomputable def e53x3160 : Entry := ⟨((-230,310,695),(-730,-295,-110),(-215,670,-370)),2,0,40⟩
/-- Rotation entry 3161 in the panel certificates modulo 53. -/
noncomputable def e53x3161 : Entry := ⟨((-189,648,420),(-552,189,-540),(540,420,-405)),0,1,43⟩
/-- Rotation entry 3162 in the panel certificates modulo 53. -/
noncomputable def e53x3162 : Entry := ⟨((626,182,-455),(455,-490,430),(182,599,490)),2,4,51⟩
/-- Rotation entry 3163 in the panel certificates modulo 53. -/
noncomputable def e53x3163 : Entry := ⟨((720,180,-285),(-315,120,-720),(-120,765,180)),0,0,16⟩
/-- Rotation entry 3164 in the panel certificates modulo 53. -/
noncomputable def e53x3164 : Entry := ⟨((530,583,-106),(530,-530,-265),(-265,106,-742)),3,5,0⟩
/-- Rotation entry 3165 in the panel certificates modulo 53. -/
noncomputable def e53x3165 : Entry := ⟨((230,610,455),(665,70,-430),(-370,505,-490)),3,0,13⟩
/-- Rotation entry 3166 in the panel certificates modulo 53. -/
noncomputable def e53x3166 : Entry := ⟨((-530,530,265),(310,-55,730),(-505,-590,170)),3,0,15⟩
/-- Rotation entry 3167 in the panel certificates modulo 53. -/
noncomputable def e53x3167 : Entry := ⟨((-350,455,550),(-295,-650,350),(-650,50,-455)),3,0,23⟩
/-- Rotation entry 3168 in the panel certificates modulo 53. -/
noncomputable def e53x3168 : Entry := ⟨((230,310,695),(-215,-670,370),(-730,295,110)),3,0,41⟩
/-- Rotation entry 3169 in the panel certificates modulo 53. -/
noncomputable def e53x3169 : Entry := ⟨((455,490,-430),(610,-505,70),(230,370,665)),3,0,54⟩
/-- Rotation entry 3170 in the panel certificates modulo 53. -/
noncomputable def e53x3170 : Entry := ⟨((-648,336,-315),(-336,27,720),(315,720,120)),0,1,20⟩
/-- Rotation entry 3171 in the panel certificates modulo 53. -/
noncomputable def e53x3171 : Entry := ⟨((-12,684,405),(216,-387,660),(765,120,-180)),0,1,25⟩
/-- Rotation entry 3172 in the panel certificates modulo 53. -/
noncomputable def e53x3172 : Entry := ⟨((252,336,675),(-405,-540,420),(-636,477,0)),0,1,52⟩
/-- Rotation entry 3173 in the panel certificates modulo 53. -/
noncomputable def e53x3173 : Entry := ⟨((336,540,477),(675,-420,0),(-252,-405,636)),0,3,4⟩
/-- Rotation entry 3174 in the panel certificates modulo 53. -/
noncomputable def e53x3174 : Entry := ⟨((-336,720,-27),(-648,-315,-336),(315,120,-720)),0,3,17⟩
/-- Rotation entry 3175 in the panel certificates modulo 53. -/
noncomputable def e53x3175 : Entry := ⟨((324,555,468),(93,-540,576),(720,-180,-285)),0,3,18⟩
/-- Rotation entry 3176 in the panel certificates modulo 53. -/
noncomputable def e53x3176 : Entry := ⟨((-405,180,-660),(-684,-120,387),(-12,765,216)),0,3,35⟩
/-- Rotation entry 3177 in the panel certificates modulo 53. -/
noncomputable def e53x3177 : Entry := ⟨((-72,540,-579),(180,-555,-540),(771,180,72)),0,3,52⟩
/-- Rotation entry 3178 in the panel certificates modulo 53. -/
noncomputable def e53x3178 : Entry := ⟨((252,675,-336),(405,-420,-540),(-636,0,-477)),0,3,54⟩
/-- Rotation entry 3179 in the panel certificates modulo 53. -/
noncomputable def e53x3179 : Entry := ⟨((-189,552,-540),(-420,-540,-405),(-648,189,420)),0,4,34⟩
/-- Rotation entry 3180 in the panel certificates modulo 53. -/
noncomputable def e53x3180 : Entry := ⟨((-684,387,-120),(-405,-660,180),(12,-216,-765)),0,4,42⟩
/-- Rotation entry 3181 in the panel certificates modulo 53. -/
noncomputable def e53x3181 : Entry := ⟨((-660,405,180),(-387,-684,120),(-216,-12,-765)),0,4,51⟩
/-- Rotation entry 3182 in the panel certificates modulo 53. -/
noncomputable def e53x3182 : Entry := ⟨((405,252,636),(-540,-336,477),(-420,675,0)),0,5,1⟩
/-- Rotation entry 3183 in the panel certificates modulo 53. -/
noncomputable def e53x3183 : Entry := ⟨((420,675,0),(405,-252,-636),(-540,336,-477)),0,5,4⟩
/-- Rotation entry 3184 in the panel certificates modulo 53. -/
noncomputable def e53x3184 : Entry := ⟨((180,747,-204),(765,-204,-72),(-120,-180,-765)),0,5,14⟩
/-- Rotation entry 3185 in the panel certificates modulo 53. -/
noncomputable def e53x3185 : Entry := ⟨((-120,765,-180),(765,72,-204),(-180,-204,-747)),0,5,15⟩
/-- Rotation entry 3186 in the panel certificates modulo 53. -/
noncomputable def e53x3186 : Entry := ⟨((120,765,-180),(180,-204,-747),(765,-72,204)),0,5,18⟩
/-- Rotation entry 3187 in the panel certificates modulo 53. -/
noncomputable def e53x3187 : Entry := ⟨((-720,93,324),(180,-540,555),(285,576,468)),0,5,54⟩
/-- Rotation entry 3188 in the panel certificates modulo 53. -/
noncomputable def e53x3188 : Entry := ⟨((-215,730,-230),(-106,-265,-742),(-758,-170,169)),1,3,23⟩
/-- Rotation entry 3189 in the panel certificates modulo 53. -/
noncomputable def e53x3189 : Entry := ⟨((-775,170,50),(-142,-730,281),(106,265,742)),1,3,42⟩
/-- Rotation entry 3190 in the panel certificates modulo 53. -/
noncomputable def e53x3190 : Entry := ⟨((-89,610,502),(2,-505,614),(790,70,55)),1,3,49⟩
/-- Rotation entry 3191 in the panel certificates modulo 53. -/
noncomputable def e53x3191 : Entry := ⟨((-550,350,455),(-574,-343,-430),(-7,626,-490)),1,4,8⟩
/-- Rotation entry 3192 in the panel certificates modulo 53. -/
noncomputable def e53x3192 : Entry := ⟨((106,742,265),(-215,-230,730),(758,-169,170)),1,4,21⟩
/-- Rotation entry 3193 in the panel certificates modulo 53. -/
noncomputable def e53x3193 : Entry := ⟨((-370,110,695),(574,-407,370),(407,674,110)),1,4,23⟩
/-- Rotation entry 3194 in the panel certificates modulo 53. -/
noncomputable def e53x3194 : Entry := ⟨((7,574,550),(626,-343,350),(490,430,-455)),1,4,41⟩
/-- Rotation entry 3195 in the panel certificates modulo 53. -/
noncomputable def e53x3195 : Entry := ⟨((-665,230,370),(-202,-761,110),(-386,2,-695)),3,1,44⟩
/-- Rotation entry 3196 in the panel certificates modulo 53. -/
noncomputable def e53x3196 : Entry := ⟨((-528,504,-315),(504,603,120),(-315,120,720)),0,4,15⟩
/-- Rotation entry 3197 in the panel certificates modulo 53. -/
noncomputable def e53x3197 : Entry := ⟨((-370,695,110),(574,370,-407),(407,110,674)),1,3,21⟩
/-- Rotation entry 3198 in the panel certificates modulo 53. -/
noncomputable def e53x3198 : Entry := ⟨((530,-530,265),(-583,-530,106),(106,-265,-742)),4,2,0⟩
/-- Rotation entry 3199 in the panel certificates modulo 53. -/
noncomputable def e53x3199 : Entry := ⟨((420,0,-675),(675,0,420),(0,-795,0)),0,0,2⟩
/-- Rotation entry 3200 in the panel certificates modulo 53. -/
noncomputable def e53x3200 : Entry := ⟨((315,120,-720),(720,-180,285),(-120,-765,-180)),0,0,17⟩
/-- Rotation entry 3201 in the panel certificates modulo 53. -/
noncomputable def e53x3201 : Entry := ⟨((0,-675,-420),(0,-420,675),(-795,0,0)),0,0,29⟩
/-- Rotation entry 3202 in the panel certificates modulo 53. -/
noncomputable def e53x3202 : Entry := ⟨((405,-540,-420),(660,180,405),(-180,-555,540)),0,0,36⟩
/-- Rotation entry 3203 in the panel certificates modulo 53. -/
noncomputable def e53x3203 : Entry := ⟨((-540,-420,-405),(-555,540,180),(180,405,-660)),0,0,45⟩
/-- Rotation entry 3204 in the panel certificates modulo 53. -/
noncomputable def e53x3204 : Entry := ⟨((-180,-660,405),(-555,-180,-540),(540,-405,-420)),0,0,46⟩
/-- Rotation entry 3205 in the panel certificates modulo 53. -/
noncomputable def e53x3205 : Entry := ⟨((180,-405,-660),(555,540,-180),(540,-420,405)),0,0,50⟩
/-- Rotation entry 3206 in the panel certificates modulo 53. -/
noncomputable def e53x3206 : Entry := ⟨((660,-405,-180),(-180,-540,555),(-405,-420,-540)),0,0,51⟩
/-- Rotation entry 3207 in the panel certificates modulo 53. -/
noncomputable def e53x3207 : Entry := ⟨((505,-370,-490),(610,230,455),(70,665,-430)),4,0,5⟩
/-- Rotation entry 3208 in the panel certificates modulo 53. -/
noncomputable def e53x3208 : Entry := ⟨((505,-490,-370),(610,455,230),(70,-430,665)),4,0,7⟩
/-- Rotation entry 3209 in the panel certificates modulo 53. -/
noncomputable def e53x3209 : Entry := ⟨((-265,-530,-530),(-730,310,55),(170,505,-590)),4,0,11⟩
/-- Rotation entry 3210 in the panel certificates modulo 53. -/
noncomputable def e53x3210 : Entry := ⟨((295,-670,-310),(730,215,230),(-110,-370,695)),4,0,18⟩
/-- Rotation entry 3211 in the panel certificates modulo 53. -/
noncomputable def e53x3211 : Entry := ⟨((295,-310,-670),(730,230,215),(-110,695,-370)),4,0,20⟩
/-- Rotation entry 3212 in the panel certificates modulo 53. -/
noncomputable def e53x3212 : Entry := ⟨((-295,-350,-650),(-650,455,50),(350,550,-455)),4,0,27⟩
/-- Rotation entry 3213 in the panel certificates modulo 53. -/
noncomputable def e53x3213 : Entry := ⟨((-370,-665,-230),(-505,70,610),(-490,430,-455)),4,0,40⟩
/-- Rotation entry 3214 in the panel certificates modulo 53. -/
noncomputable def e53x3214 : Entry := ⟨((-425,-670,50),(-650,425,170),(-170,50,-775)),4,0,53⟩
/-- Rotation entry 3215 in the panel certificates modulo 53. -/
noncomputable def e53x3215 : Entry := ⟨((-180,-285,-720),(684,288,-285),(363,-684,180)),0,4,21⟩
/-- Rotation entry 3216 in the panel certificates modulo 53. -/
noncomputable def e53x3216 : Entry := ⟨((-120,-315,-720),(504,528,-315),(603,-504,120)),0,4,25⟩
/-- Rotation entry 3217 in the panel certificates modulo 53. -/
noncomputable def e53x3217 : Entry := ⟨((540,-420,-405),(189,648,-420),(552,189,540)),0,4,48⟩
/-- Rotation entry 3218 in the panel certificates modulo 53. -/
noncomputable def e53x3218 : Entry := ⟨((765,-204,72),(-120,-180,765),(-180,-747,-204)),0,6,13⟩
/-- Rotation entry 3219 in the panel certificates modulo 53. -/
noncomputable def e53x3219 : Entry := ⟨((-120,315,-720),(-720,-336,-27),(315,-648,-336)),0,6,23⟩
/-- Rotation entry 3220 in the panel certificates modulo 53. -/
noncomputable def e53x3220 : Entry := ⟨((-285,-576,468),(-720,93,-324),(180,-540,-555)),0,6,37⟩
/-- Rotation entry 3221 in the panel certificates modulo 53. -/
noncomputable def e53x3221 : Entry := ⟨((0,-636,-477),(-675,252,-336),(420,405,-540)),0,6,38⟩
/-- Rotation entry 3222 in the panel certificates modulo 53. -/
noncomputable def e53x3222 : Entry := ⟨((134,-362,-695),(-638,359,-310),(-455,-610,230)),4,4,22⟩
/-- Rotation entry 3223 in the panel certificates modulo 53. -/
noncomputable def e53x3223 : Entry := ⟨((730,-295,110),(310,722,-121),(55,-154,-778)),4,6,35⟩
/-- Rotation entry 3224 in the panel certificates modulo 53. -/
noncomputable def e53x3224 : Entry := ⟨((-230,695,310),(-730,-110,-295),(-215,-370,670)),3,0,31⟩
/-- Rotation entry 3225 in the panel certificates modulo 53. -/
noncomputable def e53x3225 : Entry := ⟨((50,670,425),(775,50,-170),(-170,425,-650)),3,0,40⟩
/-- Rotation entry 3226 in the panel certificates modulo 53. -/
noncomputable def e53x3226 : Entry := ⟨((-99,180,768),(-660,405,-180),(432,660,-99)),0,2,32⟩
/-- Rotation entry 3227 in the panel certificates modulo 53. -/
noncomputable def e53x3227 : Entry := ⟨((-216,-12,765),(-387,-684,-120),(-660,405,-180)),0,4,32⟩
/-- Rotation entry 3228 in the panel certificates modulo 53. -/
noncomputable def e53x3228 : Entry := ⟨((626,-455,182),(455,430,-490),(182,490,599)),3,3,33⟩
/-- Rotation entry 3229 in the panel certificates modulo 53. -/
noncomputable def e53x3229 : Entry := ⟨((189,-540,552),(-648,-420,-189),(420,-405,-540)),0,2,42⟩
/-- Rotation entry 3230 in the panel certificates modulo 53. -/
noncomputable def e53x3230 : Entry := ⟨((-468,324,555),(-285,-720,180),(576,-93,540)),0,4,6⟩
/-- Rotation entry 3231 in the panel certificates modulo 53. -/
noncomputable def e53x3231 : Entry := ⟨((180,-405,660),(-768,-180,99),(-99,660,432)),0,3,48⟩
/-- Rotation entry 3232 in the panel certificates modulo 53. -/
noncomputable def e53x3232 : Entry := ⟨((-670,50,425),(50,-775,170),(425,170,650)),1,0,50⟩
/-- Rotation entry 3233 in the panel certificates modulo 53. -/
noncomputable def e53x3233 : Entry := ⟨((55,-530,590),(310,-530,-505),(730,265,170)),2,0,3⟩
/-- Rotation entry 3234 in the panel certificates modulo 53. -/
noncomputable def e53x3234 : Entry := ⟨((-530,265,530),(310,730,-55),(-505,170,-590)),2,0,13⟩
/-- Rotation entry 3235 in the panel certificates modulo 53. -/
noncomputable def e53x3235 : Entry := ⟨((-350,550,455),(-295,350,-650),(-650,-455,50)),2,0,21⟩
/-- Rotation entry 3236 in the panel certificates modulo 53. -/
noncomputable def e53x3236 : Entry := ⟨((455,-430,490),(610,70,-505),(230,665,370)),2,0,36⟩
/-- Rotation entry 3237 in the panel certificates modulo 53. -/
noncomputable def e53x3237 : Entry := ⟨((230,695,310),(-215,370,-670),(-730,110,295)),2,0,38⟩
/-- Rotation entry 3238 in the panel certificates modulo 53. -/
noncomputable def e53x3238 : Entry := ⟨((310,-230,695),(295,730,110),(-670,215,370)),2,0,43⟩
/-- Rotation entry 3239 in the panel certificates modulo 53. -/
noncomputable def e53x3239 : Entry := ⟨((-12,405,684),(216,660,-387),(765,-180,120)),0,2,22⟩
/-- Rotation entry 3240 in the panel certificates modulo 53. -/
noncomputable def e53x3240 : Entry := ⟨((252,675,336),(-405,420,-540),(-636,0,477)),0,2,37⟩
/-- Rotation entry 3241 in the panel certificates modulo 53. -/
noncomputable def e53x3241 : Entry := ⟨((0,420,675),(477,540,-336),(636,-405,252)),0,3,30⟩
/-- Rotation entry 3242 in the panel certificates modulo 53. -/
noncomputable def e53x3242 : Entry := ⟨((-684,-120,387),(-405,180,-660),(12,-765,-216)),0,3,35⟩
/-- Rotation entry 3243 in the panel certificates modulo 53. -/
noncomputable def e53x3243 : Entry := ⟨((-189,-540,552),(-420,-405,-540),(-648,420,189)),0,3,39⟩
/-- Rotation entry 3244 in the panel certificates modulo 53. -/
noncomputable def e53x3244 : Entry := ⟨((-93,720,324),(576,285,-468),(-540,180,-555)),0,3,42⟩
/-- Rotation entry 3245 in the panel certificates modulo 53. -/
noncomputable def e53x3245 : Entry := ⟨((336,477,540),(675,0,-420),(-252,636,-405)),0,4,3⟩
/-- Rotation entry 3246 in the panel certificates modulo 53. -/
noncomputable def e53x3246 : Entry := ⟨((-336,-27,720),(-648,-336,-315),(315,-720,120)),0,4,14⟩
/-- Rotation entry 3247 in the panel certificates modulo 53. -/
noncomputable def e53x3247 : Entry := ⟨((324,468,555),(93,576,-540),(720,-285,-180)),0,4,20⟩
/-- Rotation entry 3248 in the panel certificates modulo 53. -/
noncomputable def e53x3248 : Entry := ⟨((252,-336,675),(405,-540,-420),(-636,-477,0)),0,4,36⟩
/-- Rotation entry 3249 in the panel certificates modulo 53. -/
noncomputable def e53x3249 : Entry := ⟨((-72,-579,540),(180,-540,-555),(771,72,180)),0,4,37⟩
/-- Rotation entry 3250 in the panel certificates modulo 53. -/
noncomputable def e53x3250 : Entry := ⟨((405,636,252),(-540,477,-336),(-420,0,675)),0,6,2⟩
/-- Rotation entry 3251 in the panel certificates modulo 53. -/
noncomputable def e53x3251 : Entry := ⟨((420,0,675),(405,-636,-252),(-540,-477,336)),0,6,3⟩
/-- Rotation entry 3252 in the panel certificates modulo 53. -/
noncomputable def e53x3252 : Entry := ⟨((-120,-180,765),(765,-204,72),(-180,-747,-204)),0,6,13⟩
/-- Rotation entry 3253 in the panel certificates modulo 53. -/
noncomputable def e53x3253 : Entry := ⟨((180,-204,747),(765,-72,-204),(-120,-765,-180)),0,6,17⟩
/-- Rotation entry 3254 in the panel certificates modulo 53. -/
noncomputable def e53x3254 : Entry := ⟨((120,-180,765),(180,-747,-204),(765,204,-72)),0,6,20⟩
/-- Rotation entry 3255 in the panel certificates modulo 53. -/
noncomputable def e53x3255 : Entry := ⟨((-720,324,93),(180,555,-540),(285,468,576)),0,6,36⟩
/-- Rotation entry 3256 in the panel certificates modulo 53. -/
noncomputable def e53x3256 : Entry := ⟨((-550,455,350),(-574,-430,-343),(-7,-490,626)),1,3,11⟩
/-- Rotation entry 3257 in the panel certificates modulo 53. -/
noncomputable def e53x3257 : Entry := ⟨((106,265,742),(-215,730,-230),(758,170,-169)),1,3,23⟩
/-- Rotation entry 3258 in the panel certificates modulo 53. -/
noncomputable def e53x3258 : Entry := ⟨((7,550,574),(626,350,-343),(490,-455,430)),1,3,38⟩
/-- Rotation entry 3259 in the panel certificates modulo 53. -/
noncomputable def e53x3259 : Entry := ⟨((-215,-230,730),(-106,-742,-265),(-758,169,-170)),1,4,21⟩
/-- Rotation entry 3260 in the panel certificates modulo 53. -/
noncomputable def e53x3260 : Entry := ⟨((-775,50,170),(-142,281,-730),(106,742,265)),1,4,35⟩
/-- Rotation entry 3261 in the panel certificates modulo 53. -/
noncomputable def e53x3261 : Entry := ⟨((-665,370,230),(-202,110,-761),(-386,-695,2)),2,2,50⟩
/-- Rotation entry 3262 in the panel certificates modulo 53. -/
noncomputable def e53x3262 : Entry := ⟨((-528,-315,504),(504,120,603),(-315,720,120)),0,3,13⟩
/-- Rotation entry 3263 in the panel certificates modulo 53. -/
noncomputable def e53x3263 : Entry := ⟨((216,765,12),(387,-120,684),(-660,180,405)),0,3,33⟩
/-- Rotation entry 3264 in the panel certificates modulo 53. -/
noncomputable def e53x3264 : Entry := ⟨((-457,650,26),(26,50,-793),(650,455,50)),1,3,22⟩
/-- Rotation entry 3265 in the panel certificates modulo 53. -/
noncomputable def e53x3265 : Entry := ⟨((540,180,-555),(405,-660,180),(-420,-405,-540)),0,0,39⟩
/-- Rotation entry 3266 in the panel certificates modulo 53. -/
noncomputable def e53x3266 : Entry := ⟨((310,-670,-295),(-695,-370,110),(-230,215,-730)),4,0,10⟩
/-- Rotation entry 3267 in the panel certificates modulo 53. -/
noncomputable def e53x3267 : Entry := ⟨((-180,-720,-285),(684,-285,288),(363,180,-684)),0,3,23⟩
/-- Rotation entry 3268 in the panel certificates modulo 53. -/
noncomputable def e53x3268 : Entry := ⟨((540,-405,-420),(189,-420,648),(552,540,189)),0,3,46⟩
/-- Rotation entry 3269 in the panel certificates modulo 53. -/
noncomputable def e53x3269 : Entry := ⟨((765,72,-204),(-120,765,-180),(-180,-204,-747)),0,5,15⟩
/-- Rotation entry 3270 in the panel certificates modulo 53. -/
noncomputable def e53x3270 : Entry := ⟨((-720,-27,-336),(-120,-720,315),(315,-336,-648)),0,5,21⟩
/-- Rotation entry 3271 in the panel certificates modulo 53. -/
noncomputable def e53x3271 : Entry := ⟨((0,-477,-636),(-675,-336,252),(-420,540,-405)),0,5,41⟩
/-- Rotation entry 3272 in the panel certificates modulo 53. -/
noncomputable def e53x3272 : Entry := ⟨((-285,468,-576),(-720,-324,93),(180,-555,-540)),0,5,52⟩
/-- Rotation entry 3273 in the panel certificates modulo 53. -/
noncomputable def e53x3273 : Entry := ⟨((134,-695,-362),(-638,-310,359),(-455,230,-610)),4,3,25⟩
/-- Rotation entry 3274 in the panel certificates modulo 53. -/
noncomputable def e53x3274 : Entry := ⟨((730,110,-295),(310,-121,722),(55,-778,-154)),4,5,42⟩
/-- Rotation entry 3275 in the panel certificates modulo 53. -/
noncomputable def e53x3275 : Entry := ⟨((795,0,0),(0,0,795),(0,795,0)),0,0,0⟩
/-- Rotation entry 3276 in the panel certificates modulo 53. -/
noncomputable def e53x3276 : Entry := ⟨((530,265,530),(-530,530,265),(-265,-530,530)),3,0,0⟩
/-- Rotation entry 3277 in the panel certificates modulo 53. -/
noncomputable def e53x3277 : Entry := ⟨((477,636,0),(-636,477,0),(0,0,-795)),0,1,0⟩
/-- Rotation entry 3278 in the panel certificates modulo 53. -/
noncomputable def e53x3278 : Entry := ⟨((636,477,0),(0,0,-795),(477,-636,0)),0,4,0⟩
/-- Rotation entry 3279 in the panel certificates modulo 53. -/
noncomputable def e53x3279 : Entry := ⟨((0,-477,636),(-795,0,0),(0,636,477)),0,6,0⟩
/-- Rotation entry 3280 in the panel certificates modulo 53. -/
noncomputable def e53x3280 : Entry := ⟨((-106,265,742),(-530,530,-265),(583,530,-106)),4,2,0⟩
/-- Rotation entry 3281 in the panel certificates modulo 53. -/
noncomputable def e53x3281 : Entry := ⟨((675,0,420),(0,-795,0),(-420,0,675)),0,0,2⟩
/-- Rotation entry 3282 in the panel certificates modulo 53. -/
noncomputable def e53x3282 : Entry := ⟨((285,180,720),(-720,-120,315),(-180,765,-120)),0,0,7⟩
/-- Rotation entry 3283 in the panel certificates modulo 53. -/
noncomputable def e53x3283 : Entry := ⟨((720,120,315),(180,-765,-120),(-285,-180,720)),0,0,8⟩
/-- Rotation entry 3284 in the panel certificates modulo 53. -/
noncomputable def e53x3284 : Entry := ⟨((720,-120,-315),(-180,-765,-120),(285,-180,720)),0,0,9⟩
/-- Rotation entry 3285 in the panel certificates modulo 53. -/
noncomputable def e53x3285 : Entry := ⟨((720,-120,315),(285,-180,-720),(-180,-765,120)),0,0,10⟩
/-- Rotation entry 3286 in the panel certificates modulo 53. -/
noncomputable def e53x3286 : Entry := ⟨((720,285,-180),(-315,720,-120),(-120,-180,-765)),0,0,14⟩
/-- Rotation entry 3287 in the panel certificates modulo 53. -/
noncomputable def e53x3287 : Entry := ⟨((-315,120,720),(-120,765,-180),(720,180,285)),0,0,15⟩
/-- Rotation entry 3288 in the panel certificates modulo 53. -/
noncomputable def e53x3288 : Entry := ⟨((315,-120,720),(-120,765,180),(720,180,-285)),0,0,16⟩
/-- Rotation entry 3289 in the panel certificates modulo 53. -/
noncomputable def e53x3289 : Entry := ⟨((720,-180,285),(315,120,-720),(-120,-765,-180)),0,0,17⟩
/-- Rotation entry 3290 in the panel certificates modulo 53. -/
noncomputable def e53x3290 : Entry := ⟨((315,120,720),(-720,180,285),(120,765,-180)),0,0,18⟩
/-- Rotation entry 3291 in the panel certificates modulo 53. -/
noncomputable def e53x3291 : Entry := ⟨((0,-675,420),(0,420,675),(795,0,0)),0,0,30⟩
/-- Rotation entry 3292 in the panel certificates modulo 53. -/
noncomputable def e53x3292 : Entry := ⟨((180,540,555),(405,420,-540),(660,-405,180)),0,0,32⟩
/-- Rotation entry 3293 in the panel certificates modulo 53. -/
noncomputable def e53x3293 : Entry := ⟨((420,540,405),(-540,555,-180),(405,180,-660)),0,0,34⟩
/-- Rotation entry 3294 in the panel certificates modulo 53. -/
noncomputable def e53x3294 : Entry := ⟨((660,405,-180),(180,-540,-555),(405,-420,540)),0,0,37⟩
/-- Rotation entry 3295 in the panel certificates modulo 53. -/
noncomputable def e53x3295 : Entry := ⟨((420,405,-540),(405,-660,-180),(540,180,555)),0,0,38⟩
/-- Rotation entry 3296 in the panel certificates modulo 53. -/
noncomputable def e53x3296 : Entry := ⟨((405,-660,180),(-540,-180,555),(420,405,540)),0,0,39⟩
/-- Rotation entry 3297 in the panel certificates modulo 53. -/
noncomputable def e53x3297 : Entry := ⟨((555,-540,180),(-540,-420,405),(180,405,660)),0,0,43⟩
/-- Rotation entry 3298 in the panel certificates modulo 53. -/
noncomputable def e53x3298 : Entry := ⟨((-180,-405,660),(-555,540,180),(540,420,405)),0,0,45⟩
/-- Rotation entry 3299 in the panel certificates modulo 53. -/
noncomputable def e53x3299 : Entry := ⟨((180,-405,660),(-555,-540,-180),(-540,420,405)),0,0,48⟩
/-- Rotation entry 3300 in the panel certificates modulo 53. -/
noncomputable def e53x3300 : Entry := ⟨((180,660,405),(555,180,-540),(540,-405,420)),0,0,49⟩
/-- Rotation entry 3301 in the panel certificates modulo 53. -/
noncomputable def e53x3301 : Entry := ⟨((660,405,180),(-180,540,-555),(405,-420,-540)),0,0,54⟩
/-- Rotation entry 3302 in the panel certificates modulo 53. -/
noncomputable def e53x3302 : Entry := ⟨((310,295,670),(-695,-110,370),(-230,730,-215)),1,0,5⟩
/-- Rotation entry 3303 in the panel certificates modulo 53. -/
noncomputable def e53x3303 : Entry := ⟨((430,-665,70),(-455,-230,610),(490,370,505)),1,0,24⟩
/-- Rotation entry 3304 in the panel certificates modulo 53. -/
noncomputable def e53x3304 : Entry := ⟨((530,530,-265),(-590,505,-170),(55,310,730)),1,0,26⟩
/-- Rotation entry 3305 in the panel certificates modulo 53. -/
noncomputable def e53x3305 : Entry := ⟨((370,670,-215),(-110,295,730),(695,-310,230)),1,0,33⟩
/-- Rotation entry 3306 in the panel certificates modulo 53. -/
noncomputable def e53x3306 : Entry := ⟨((204,180,747),(-765,120,180),(-72,-765,204)),0,2,23⟩
/-- Rotation entry 3307 in the panel certificates modulo 53. -/
noncomputable def e53x3307 : Entry := ⟨((-120,720,315),(504,315,-528),(603,-120,504)),0,2,27⟩
/-- Rotation entry 3308 in the panel certificates modulo 53. -/
noncomputable def e53x3308 : Entry := ⟨((540,-180,-555),(93,-720,324),(576,285,468)),0,2,31⟩
/-- Rotation entry 3309 in the panel certificates modulo 53. -/
noncomputable def e53x3309 : Entry := ⟨((540,-555,-180),(-579,-540,-72),(72,-180,771)),0,2,40⟩
/-- Rotation entry 3310 in the panel certificates modulo 53. -/
noncomputable def e53x3310 : Entry := ⟨((405,-180,-660),(12,-765,216),(684,120,387)),0,2,41⟩
/-- Rotation entry 3311 in the panel certificates modulo 53. -/
noncomputable def e53x3311 : Entry := ⟨((555,180,540),(-324,720,93),(468,285,-576)),0,2,46⟩
/-- Rotation entry 3312 in the panel certificates modulo 53. -/
noncomputable def e53x3312 : Entry := ⟨((540,405,420),(189,420,-648),(552,-540,-189)),0,2,47⟩
/-- Rotation entry 3313 in the panel certificates modulo 53. -/
noncomputable def e53x3313 : Entry := ⟨((636,0,-477),(-405,-420,-540),(252,-675,336)),0,2,51⟩
/-- Rotation entry 3314 in the panel certificates modulo 53. -/
noncomputable def e53x3314 : Entry := ⟨((315,720,-120),(720,-285,180),(-120,180,765)),0,0,19⟩
/-- Rotation entry 3315 in the panel certificates modulo 53. -/
noncomputable def e53x3315 : Entry := ⟨((720,-285,-180),(120,-180,765),(315,720,120)),0,0,20⟩
/-- Rotation entry 3316 in the panel certificates modulo 53. -/
noncomputable def e53x3316 : Entry := ⟨((-180,-285,720),(-120,-720,-315),(-765,180,-120)),0,0,22⟩
/-- Rotation entry 3317 in the panel certificates modulo 53. -/
noncomputable def e53x3317 : Entry := ⟨((765,-120,-180),(120,-315,720),(180,720,285)),0,0,23⟩
/-- Rotation entry 3318 in the panel certificates modulo 53. -/
noncomputable def e53x3318 : Entry := ⟨((-430,-70,665),(455,-610,230),(490,505,370)),1,0,27⟩
/-- Rotation entry 3319 in the panel certificates modulo 53. -/
noncomputable def e53x3319 : Entry := ⟨((-190,-55,770),(-770,70,-185),(-55,-790,-70)),1,0,40⟩
/-- Rotation entry 3320 in the panel certificates modulo 53. -/
noncomputable def e53x3320 : Entry := ⟨((720,-285,180),(315,720,-120),(120,-180,-765)),0,0,19⟩
/-- Rotation entry 3321 in the panel certificates modulo 53. -/
noncomputable def e53x3321 : Entry := ⟨((793,-50,-26),(-26,-650,457),(-50,-455,-650)),1,2,20⟩
/-- Rotation entry 3322 in the panel certificates modulo 53. -/
noncomputable def e53x3322 : Entry := ⟨((-50,-425,670),(-170,-650,-425),(775,-170,-50)),1,0,42⟩
/-- Rotation entry 3323 in the panel certificates modulo 53. -/
noncomputable def e53x3323 : Entry := ⟨((350,-455,550),(650,-50,-455),(-295,-650,-350)),4,0,24⟩
/-- Rotation entry 3324 in the panel certificates modulo 53. -/
noncomputable def e53x3324 : Entry := ⟨((70,-790,-55),(185,70,-770),(770,55,190)),4,0,33⟩
/-- Rotation entry 3325 in the panel certificates modulo 53. -/
noncomputable def e53x3325 : Entry := ⟨((70,185,770),(55,770,-190),(-790,70,55)),4,0,44⟩
/-- Rotation entry 3326 in the panel certificates modulo 53. -/
noncomputable def e53x3326 : Entry := ⟨((665,-230,370),(-430,-455,490),(-70,610,505)),4,0,47⟩
/-- Rotation entry 3327 in the panel certificates modulo 53. -/
noncomputable def e53x3327 : Entry := ⟨((-70,55,790),(-770,-190,-55),(185,-770,70)),4,0,51⟩
/-- Rotation entry 3328 in the panel certificates modulo 53. -/
noncomputable def e53x3328 : Entry := ⟨((603,-120,504),(504,315,-528),(-120,720,315)),0,2,27⟩
/-- Rotation entry 3329 in the panel certificates modulo 53. -/
noncomputable def e53x3329 : Entry := ⟨((-180,-120,765),(-660,-387,-216),(-405,684,12)),0,5,5⟩
/-- Rotation entry 3330 in the panel certificates modulo 53. -/
noncomputable def e53x3330 : Entry := ⟨((720,285,180),(285,-288,-684),(180,-684,363)),0,5,13⟩
/-- Rotation entry 3331 in the panel certificates modulo 53. -/
noncomputable def e53x3331 : Entry := ⟨((180,-720,-285),(-555,-324,468),(540,-93,576)),0,5,26⟩
/-- Rotation entry 3332 in the panel certificates modulo 53. -/
noncomputable def e53x3332 : Entry := ⟨((180,-285,720),(-555,468,324),(-540,-576,-93)),0,5,27⟩
/-- Rotation entry 3333 in the panel certificates modulo 53. -/
noncomputable def e53x3333 : Entry := ⟨((720,-27,-336),(-315,-336,-648),(-120,720,-315)),0,5,28⟩
/-- Rotation entry 3334 in the panel certificates modulo 53. -/
noncomputable def e53x3334 : Entry := ⟨((0,477,636),(-675,336,-252),(420,540,-405)),0,5,40⟩
/-- Rotation entry 3335 in the panel certificates modulo 53. -/
noncomputable def e53x3335 : Entry := ⟨((555,-180,-540),(-180,-771,72),(540,-72,579)),0,5,47⟩
/-- Rotation entry 3336 in the panel certificates modulo 53. -/
noncomputable def e53x3336 : Entry := ⟨((-285,576,468),(180,540,-555),(720,93,324)),0,5,51⟩
/-- Rotation entry 3337 in the panel certificates modulo 53. -/
noncomputable def e53x3337 : Entry := ⟨((-265,530,530),(106,583,-530),(742,106,265)),1,1,0⟩
/-- Rotation entry 3338 in the panel certificates modulo 53. -/
noncomputable def e53x3338 : Entry := ⟨((-530,-265,530),(106,-742,-265),(583,-106,530)),4,1,0⟩
/-- Rotation entry 3339 in the panel certificates modulo 53. -/
noncomputable def e53x3339 : Entry := ⟨((675,-420,0),(420,675,0),(0,0,-795)),0,0,4⟩
/-- Rotation entry 3340 in the panel certificates modulo 53. -/
noncomputable def e53x3340 : Entry := ⟨((720,315,120),(-180,120,765),(-285,720,-180)),0,0,11⟩
/-- Rotation entry 3341 in the panel certificates modulo 53. -/
noncomputable def e53x3341 : Entry := ⟨((765,180,120),(-180,285,720),(-120,720,-315)),0,0,28⟩
/-- Rotation entry 3342 in the panel certificates modulo 53. -/
noncomputable def e53x3342 : Entry := ⟨((-540,-405,420),(-180,660,405),(555,-180,540)),0,0,44⟩
/-- Rotation entry 3343 in the panel certificates modulo 53. -/
noncomputable def e53x3343 : Entry := ⟨((-55,530,590),(-310,530,-505),(730,265,-170)),1,0,2⟩
/-- Rotation entry 3344 in the panel certificates modulo 53. -/
noncomputable def e53x3344 : Entry := ⟨((350,-550,455),(-650,-455,-50),(-295,350,650)),1,0,22⟩
/-- Rotation entry 3345 in the panel certificates modulo 53. -/
noncomputable def e53x3345 : Entry := ⟨((455,-610,230),(-430,-70,665),(-490,-505,-370)),1,0,27⟩
/-- Rotation entry 3346 in the panel certificates modulo 53. -/
noncomputable def e53x3346 : Entry := ⟨((310,-695,-230),(-295,110,-730),(670,370,-215)),1,0,47⟩
/-- Rotation entry 3347 in the panel certificates modulo 53. -/
noncomputable def e53x3347 : Entry := ⟨((110,-730,-295),(695,230,-310),(370,-215,670)),1,0,51⟩
/-- Rotation entry 3348 in the panel certificates modulo 53. -/
noncomputable def e53x3348 : Entry := ⟨((505,-370,-490),(-610,-230,-455),(-70,-665,430)),4,0,5⟩
/-- Rotation entry 3349 in the panel certificates modulo 53. -/
noncomputable def e53x3349 : Entry := ⟨((730,230,215),(-295,310,670),(110,-695,370)),4,0,20⟩
/-- Rotation entry 3350 in the panel certificates modulo 53. -/
noncomputable def e53x3350 : Entry := ⟨((350,-455,550),(295,650,350),(-650,50,455)),4,0,24⟩
/-- Rotation entry 3351 in the panel certificates modulo 53. -/
noncomputable def e53x3351 : Entry := ⟨((-215,-730,230),(670,-295,-310),(370,110,695)),4,0,26⟩
/-- Rotation entry 3352 in the panel certificates modulo 53. -/
noncomputable def e53x3352 : Entry := ⟨((530,310,505),(-265,730,-170),(530,55,-590)),4,0,29⟩
/-- Rotation entry 3353 in the panel certificates modulo 53. -/
noncomputable def e53x3353 : Entry := ⟨((505,-70,-610),(370,665,230),(490,-430,455)),4,0,40⟩
/-- Rotation entry 3354 in the panel certificates modulo 53. -/
noncomputable def e53x3354 : Entry := ⟨((215,370,670),(230,-695,310),(730,110,-295)),4,0,42⟩
/-- Rotation entry 3355 in the panel certificates modulo 53. -/
noncomputable def e53x3355 : Entry := ⟨((636,-405,-252),(0,420,-675),(-477,-540,-336)),0,2,29⟩
/-- Rotation entry 3356 in the panel certificates modulo 53. -/
noncomputable def e53x3356 : Entry := ⟨((-180,-285,720),(-555,-468,-324),(540,-576,-93)),0,5,22⟩
/-- Rotation entry 3357 in the panel certificates modulo 53. -/
noncomputable def e53x3357 : Entry := ⟨((-540,-93,576),(180,720,285),(555,-324,468)),0,5,23⟩
/-- Rotation entry 3358 in the panel certificates modulo 53. -/
noncomputable def e53x3358 : Entry := ⟨((795,0,0),(0,-792,69),(0,69,792)),0,5,29⟩
/-- Rotation entry 3359 in the panel certificates modulo 53. -/
noncomputable def e53x3359 : Entry := ⟨((477,0,-636),(0,-795,0),(636,0,477)),0,3,0⟩
/-- Rotation entry 3360 in the panel certificates modulo 53. -/
noncomputable def e53x3360 : Entry := ⟨((265,-530,-530),(106,-530,583),(742,265,106)),1,2,0⟩
/-- Rotation entry 3361 in the panel certificates modulo 53. -/
noncomputable def e53x3361 : Entry := ⟨((106,-742,-265),(-530,-265,530),(583,-106,530)),4,1,0⟩
/-- Rotation entry 3362 in the panel certificates modulo 53. -/
noncomputable def e53x3362 : Entry := ⟨((-120,-720,-315),(-180,-285,720),(765,-180,120)),0,0,22⟩
/-- Rotation entry 3363 in the panel certificates modulo 53. -/
noncomputable def e53x3363 : Entry := ⟨((0,-675,-420),(-795,0,0),(0,-420,675)),0,0,29⟩
/-- Rotation entry 3364 in the panel certificates modulo 53. -/
noncomputable def e53x3364 : Entry := ⟨((405,-180,660),(540,555,-180),(420,-540,-405)),0,0,35⟩
/-- Rotation entry 3365 in the panel certificates modulo 53. -/
noncomputable def e53x3365 : Entry := ⟨((405,-660,-180),(420,405,-540),(-540,-180,-555)),0,0,38⟩
/-- Rotation entry 3366 in the panel certificates modulo 53. -/
noncomputable def e53x3366 : Entry := ⟨((420,-405,-540),(-540,180,-555),(-405,-660,180)),0,0,42⟩
/-- Rotation entry 3367 in the panel certificates modulo 53. -/
noncomputable def e53x3367 : Entry := ⟨((505,70,610),(490,430,-455),(370,-665,-230)),1,0,41⟩
/-- Rotation entry 3368 in the panel certificates modulo 53. -/
noncomputable def e53x3368 : Entry := ⟨((770,70,-185),(-190,55,-770),(-55,790,70)),4,0,41⟩
/-- Rotation entry 3369 in the panel certificates modulo 53. -/
noncomputable def e53x3369 : Entry := ⟨((285,-720,180),(-576,-93,540),(-468,-324,-555)),0,1,11⟩
/-- Rotation entry 3370 in the panel certificates modulo 53. -/
noncomputable def e53x3370 : Entry := ⟨((603,504,120),(-504,528,315),(-120,315,-720)),0,1,23⟩
/-- Rotation entry 3371 in the panel certificates modulo 53. -/
noncomputable def e53x3371 : Entry := ⟨((540,-405,-420),(-336,252,-675),(477,636,0)),0,1,46⟩
/-- Rotation entry 3372 in the panel certificates modulo 53. -/
noncomputable def e53x3372 : Entry := ⟨((-120,-180,765),(-387,-660,-216),(684,-405,12)),0,2,13⟩
/-- Rotation entry 3373 in the panel certificates modulo 53. -/
noncomputable def e53x3373 : Entry := ⟨((-72,-765,204),(-204,-180,-747),(-765,120,180)),0,2,23⟩
/-- Rotation entry 3374 in the panel certificates modulo 53. -/
noncomputable def e53x3374 : Entry := ⟨((315,-528,-504),(120,-504,603),(720,315,120)),0,5,11⟩
/-- Rotation entry 3375 in the panel certificates modulo 53. -/
noncomputable def e53x3375 : Entry := ⟨((-50,-170,775),(-670,425,50),(425,650,170)),1,0,44⟩
/-- Rotation entry 3376 in the panel certificates modulo 53. -/
noncomputable def e53x3376 : Entry := ⟨((295,-110,730),(670,370,-215),(310,-695,-230)),1,0,47⟩
/-- Rotation entry 3377 in the panel certificates modulo 53. -/
noncomputable def e53x3377 : Entry := ⟨((70,185,770),(-790,70,55),(55,770,-190)),4,0,44⟩
/-- Rotation entry 3378 in the panel certificates modulo 53. -/
noncomputable def e53x3378 : Entry := ⟨((0,69,792),(0,-792,69),(795,0,0)),0,5,29⟩
/-- Rotation entry 3379 in the panel certificates modulo 53. -/
noncomputable def e53x3379 : Entry := ⟨((730,-55,-310),(-170,590,-505),(265,530,530)),4,0,8⟩
/-- Rotation entry 3380 in the panel certificates modulo 53. -/
noncomputable def e53x3380 : Entry := ⟨((336,-477,-540),(252,636,-405),(675,0,420)),0,1,2⟩
/-- Rotation entry 3381 in the panel certificates modulo 53. -/
noncomputable def e53x3381 : Entry := ⟨((288,684,285),(285,180,-720),(684,-363,180)),0,1,8⟩
/-- Rotation entry 3382 in the panel certificates modulo 53. -/
noncomputable def e53x3382 : Entry := ⟨((69,0,792),(-792,0,69),(0,795,0)),0,2,2⟩
/-- Rotation entry 3383 in the panel certificates modulo 53. -/
noncomputable def e53x3383 : Entry := ⟨((468,555,324),(-576,540,-93),(-285,-180,720)),0,2,8⟩
/-- Rotation entry 3384 in the panel certificates modulo 53. -/
noncomputable def e53x3384 : Entry := ⟨((405,-12,684),(-180,765,120),(-660,-216,387)),0,5,8⟩
/-- Rotation entry 3385 in the panel certificates modulo 53. -/
noncomputable def e53x3385 : Entry := ⟨((-190,-583,506),(-770,106,-167),(-55,530,590)),1,5,2⟩
/-- Rotation entry 3386 in the panel certificates modulo 53. -/
noncomputable def e53x3386 : Entry := ⟨((505,530,-310),(370,-583,-394),(490,-106,617)),4,5,2⟩
/-- Rotation entry 3387 in the panel certificates modulo 53. -/
noncomputable def e53x3387 : Entry := ⟨((350,-295,650),(550,-350,-455),(-455,-650,-50)),1,0,8⟩
/-- Rotation entry 3388 in the panel certificates modulo 53. -/
noncomputable def e53x3388 : Entry := ⟨((315,-648,336),(-720,-336,27),(120,-315,-720)),0,5,24⟩
/-- Rotation entry 3389 in the panel certificates modulo 53. -/
noncomputable def e53x3389 : Entry := ⟨((-50,-518,601),(-670,-295,-310),(425,-526,-418)),1,5,23⟩
/-- Rotation entry 3390 in the panel certificates modulo 53. -/
noncomputable def e53x3390 : Entry := ⟨((310,-713,166),(-695,-230,310),(-230,-266,-713)),1,5,51⟩
/-- Rotation entry 3391 in the panel certificates modulo 53. -/
noncomputable def e53x3391 : Entry := ⟨((420,540,-405),(-405,-180,-660),(540,-555,-180)),0,0,40⟩
/-- Rotation entry 3392 in the panel certificates modulo 53. -/
noncomputable def e53x3392 : Entry := ⟨((505,70,610),(490,430,-455),(-370,665,230)),1,0,41⟩
/-- Rotation entry 3393 in the panel certificates modulo 53. -/
noncomputable def e53x3393 : Entry := ⟨((0,0,795),(795,0,0),(0,-795,0)),0,0,0⟩
/-- Rotation entry 3394 in the panel certificates modulo 53. -/
noncomputable def e53x3394 : Entry := ⟨((180,120,-765),(-285,-720,-180),(720,-315,120)),0,0,5⟩
/-- Rotation entry 3395 in the panel certificates modulo 53. -/
noncomputable def e53x3395 : Entry := ⟨((455,-350,550),(50,-650,-455),(-650,-295,350)),4,0,15⟩
/-- Rotation entry 3396 in the panel certificates modulo 53. -/
noncomputable def e53x3396 : Entry := ⟨((670,-295,-310),(-215,-730,230),(-370,-110,-695)),4,0,26⟩
/-- Rotation entry 3397 in the panel certificates modulo 53. -/
noncomputable def e53x3397 : Entry := ⟨((387,660,216),(-684,405,-12),(120,180,-765)),0,2,13⟩
/-- Rotation entry 3398 in the panel certificates modulo 53. -/
noncomputable def e53x3398 : Entry := ⟨((790,-70,-55),(89,610,502),(2,505,-614)),4,2,44⟩
/-- Rotation entry 3399 in the panel certificates modulo 53. -/
noncomputable def e53x3399 : Entry := ⟨((70,-727,314),(-790,-86,-23),(55,-310,-730)),4,5,23⟩
/-- Rotation entry 3400 in the panel certificates modulo 53. -/
noncomputable def e53x3400 : Entry := ⟨((530,530,-265),(-265,-106,-742),(530,-583,-106)),1,6,0⟩
/-- Rotation entry 3401 in the panel certificates modulo 53. -/
noncomputable def e53x3401 : Entry := ⟨((310,-730,-55),(-505,-170,-590),(530,265,-530)),4,0,19⟩
/-- Rotation entry 3402 in the panel certificates modulo 53. -/
noncomputable def e53x3402 : Entry := ⟨((350,550,-455),(-650,455,50),(295,350,650)),4,0,27⟩
/-- Rotation entry 3403 in the panel certificates modulo 53. -/
noncomputable def e53x3403 : Entry := ⟨((765,-204,72),(-180,-747,-204),(120,180,-765)),0,6,13⟩
/-- Rotation entry 3404 in the panel certificates modulo 53. -/
noncomputable def e53x3404 : Entry := ⟨((720,27,-336),(-315,336,-648),(120,720,315)),0,6,22⟩
/-- Rotation entry 3405 in the panel certificates modulo 53. -/
noncomputable def e53x3405 : Entry := ⟨((720,336,27),(-120,315,-720),(315,-648,-336)),0,6,23⟩
/-- Rotation entry 3406 in the panel certificates modulo 53. -/
noncomputable def e53x3406 : Entry := ⟨((650,50,455),(-350,-455,550),(295,-650,-350)),1,0,25⟩
/-- Rotation entry 3407 in the panel certificates modulo 53. -/
noncomputable def e53x3407 : Entry := ⟨((770,-70,185),(-190,-55,770),(55,790,70)),1,0,40⟩
/-- Rotation entry 3408 in the panel certificates modulo 53. -/
noncomputable def e53x3408 : Entry := ⟨((230,-695,310),(215,370,670),(730,110,-295)),4,0,42⟩
/-- Rotation entry 3409 in the panel certificates modulo 53. -/
noncomputable def e53x3409 : Entry := ⟨((120,-765,180),(-684,-12,405),(-387,-216,-660)),0,1,15⟩
/-- Rotation entry 3410 in the panel certificates modulo 53. -/
noncomputable def e53x3410 : Entry := ⟨((336,-27,-720),(-315,-720,-120),(648,-336,315)),0,1,20⟩
/-- Rotation entry 3411 in the panel certificates modulo 53. -/
noncomputable def e53x3411 : Entry := ⟨((216,-387,-660),(12,-684,405),(765,120,180)),0,1,26⟩
/-- Rotation entry 3412 in the panel certificates modulo 53. -/
noncomputable def e53x3412 : Entry := ⟨((120,-765,180),(180,204,747),(765,72,-204)),0,5,15⟩
/-- Rotation entry 3413 in the panel certificates modulo 53. -/
noncomputable def e53x3413 : Entry := ⟨((743,70,274),(170,505,-590),(-226,610,457)),4,2,11⟩
/-- Rotation entry 3414 in the panel certificates modulo 53. -/
noncomputable def e53x3414 : Entry := ⟨((490,-370,-505),(-622,-215,-446),(-71,-670,422)),4,2,25⟩
/-- Rotation entry 3415 in the panel certificates modulo 53. -/
noncomputable def e53x3415 : Entry := ⟨((-530,-265,-530),(265,530,-530),(-530,530,265)),3,0,0⟩
/-- Rotation entry 3416 in the panel certificates modulo 53. -/
noncomputable def e53x3416 : Entry := ⟨((265,530,530),(530,-530,265),(-530,-265,530)),4,0,0⟩
/-- Rotation entry 3417 in the panel certificates modulo 53. -/
noncomputable def e53x3417 : Entry := ⟨((-795,0,0),(0,-477,636),(0,-636,-477)),0,6,0⟩
/-- Rotation entry 3418 in the panel certificates modulo 53. -/
noncomputable def e53x3418 : Entry := ⟨((-583,-106,530),(530,-265,530),(-106,-742,-265)),1,4,0⟩
/-- Rotation entry 3419 in the panel certificates modulo 53. -/
noncomputable def e53x3419 : Entry := ⟨((265,742,106),(-530,106,583),(-530,265,-530)),1,5,0⟩
/-- Rotation entry 3420 in the panel certificates modulo 53. -/
noncomputable def e53x3420 : Entry := ⟨((-720,-285,-180),(120,180,-765),(-315,720,120)),0,0,13⟩
/-- Rotation entry 3421 in the panel certificates modulo 53. -/
noncomputable def e53x3421 : Entry := ⟨((-315,720,-120),(720,285,-180),(120,180,765)),0,0,14⟩
/-- Rotation entry 3422 in the panel certificates modulo 53. -/
noncomputable def e53x3422 : Entry := ⟨((-120,765,180),(315,-120,720),(-720,-180,285)),0,0,16⟩
/-- Rotation entry 3423 in the panel certificates modulo 53. -/
noncomputable def e53x3423 : Entry := ⟨((-720,180,285),(315,120,720),(-120,-765,180)),0,0,18⟩
/-- Rotation entry 3424 in the panel certificates modulo 53. -/
noncomputable def e53x3424 : Entry := ⟨((180,285,720),(-120,-720,315),(-765,180,120)),0,0,21⟩
/-- Rotation entry 3425 in the panel certificates modulo 53. -/
noncomputable def e53x3425 : Entry := ⟨((-765,120,-180),(180,720,-285),(-120,315,720)),0,0,24⟩
/-- Rotation entry 3426 in the panel certificates modulo 53. -/
noncomputable def e53x3426 : Entry := ⟨((-765,-120,-180),(120,315,-720),(-180,720,285)),0,0,26⟩
/-- Rotation entry 3427 in the panel certificates modulo 53. -/
noncomputable def e53x3427 : Entry := ⟨((-765,-180,120),(-180,285,-720),(-120,720,315)),0,0,27⟩
/-- Rotation entry 3428 in the panel certificates modulo 53. -/
noncomputable def e53x3428 : Entry := ⟨((-180,285,720),(765,180,120),(120,-720,315)),0,0,28⟩
/-- Rotation entry 3429 in the panel certificates modulo 53. -/
noncomputable def e53x3429 : Entry := ⟨((-795,0,0),(0,-675,-420),(0,420,-675)),0,0,29⟩
/-- Rotation entry 3430 in the panel certificates modulo 53. -/
noncomputable def e53x3430 : Entry := ⟨((540,555,-180),(405,-180,660),(-420,540,405)),0,0,35⟩
/-- Rotation entry 3431 in the panel certificates modulo 53. -/
noncomputable def e53x3431 : Entry := ⟨((-405,-180,-660),(420,540,-405),(-540,555,180)),0,0,40⟩
/-- Rotation entry 3432 in the panel certificates modulo 53. -/
noncomputable def e53x3432 : Entry := ⟨((-180,660,405),(-540,-405,420),(-555,180,-540)),0,0,44⟩
/-- Rotation entry 3433 in the panel certificates modulo 53. -/
noncomputable def e53x3433 : Entry := ⟨((-555,540,180),(-180,-405,660),(-540,-420,-405)),0,0,45⟩
/-- Rotation entry 3434 in the panel certificates modulo 53. -/
noncomputable def e53x3434 : Entry := ⟨((-180,540,-555),(660,405,180),(-405,420,540)),0,0,54⟩
/-- Rotation entry 3435 in the panel certificates modulo 53. -/
noncomputable def e53x3435 : Entry := ⟨((-230,730,-215),(310,295,670),(695,110,-370)),1,0,5⟩
/-- Rotation entry 3436 in the panel certificates modulo 53. -/
noncomputable def e53x3436 : Entry := ⟨((-730,-310,-55),(265,-530,-530),(-170,505,-590)),1,0,6⟩
/-- Rotation entry 3437 in the panel certificates modulo 53. -/
noncomputable def e53x3437 : Entry := ⟨((-610,455,230),(-70,-430,665),(-505,-490,-370)),1,0,10⟩
/-- Rotation entry 3438 in the panel certificates modulo 53. -/
noncomputable def e53x3438 : Entry := ⟨((-455,550,-350),(-650,-350,295),(-50,-455,-650)),1,0,20⟩
/-- Rotation entry 3439 in the panel certificates modulo 53. -/
noncomputable def e53x3439 : Entry := ⟨((-350,-455,550),(650,50,455),(-295,650,350)),1,0,25⟩
/-- Rotation entry 3440 in the panel certificates modulo 53. -/
noncomputable def e53x3440 : Entry := ⟨((-695,310,-230),(110,-295,-730),(370,670,-215)),1,0,33⟩
/-- Rotation entry 3441 in the panel certificates modulo 53. -/
noncomputable def e53x3441 : Entry := ⟨((70,790,55),(770,-55,-190),(-185,70,-770)),1,0,36⟩
/-- Rotation entry 3442 in the panel certificates modulo 53. -/
noncomputable def e53x3442 : Entry := ⟨((-55,-190,770),(70,-770,-185),(-790,-55,-70)),1,0,43⟩
/-- Rotation entry 3443 in the panel certificates modulo 53. -/
noncomputable def e53x3443 : Entry := ⟨((-765,120,180),(204,180,747),(72,765,-204)),0,2,23⟩
/-- Rotation entry 3444 in the panel certificates modulo 53. -/
noncomputable def e53x3444 : Entry := ⟨((189,420,-648),(540,405,420),(-552,540,189)),0,2,47⟩
/-- Rotation entry 3445 in the panel certificates modulo 53. -/
noncomputable def e53x3445 : Entry := ⟨((180,555,540),(-72,-540,579),(-771,180,72)),0,2,53⟩
/-- Rotation entry 3446 in the panel certificates modulo 53. -/
noncomputable def e53x3446 : Entry := ⟨((-526,425,-418),(518,50,-601),(-295,-670,-310)),1,2,15⟩
/-- Rotation entry 3447 in the panel certificates modulo 53. -/
noncomputable def e53x3447 : Entry := ⟨((0,0,-795),(636,477,0),(-477,636,0)),0,4,0⟩
/-- Rotation entry 3448 in the panel certificates modulo 53. -/
noncomputable def e53x3448 : Entry := ⟨((-530,265,-530),(-530,-530,265),(265,-530,-530)),1,0,0⟩
/-- Rotation entry 3449 in the panel certificates modulo 53. -/
noncomputable def e53x3449 : Entry := ⟨((-265,742,106),(530,265,-530),(530,106,583)),4,5,0⟩
/-- Rotation entry 3450 in the panel certificates modulo 53. -/
noncomputable def e53x3450 : Entry := ⟨((-285,-720,-180),(180,120,-765),(-720,315,-120)),0,0,5⟩
/-- Rotation entry 3451 in the panel certificates modulo 53. -/
noncomputable def e53x3451 : Entry := ⟨((-285,-720,180),(-180,-120,-765),(-720,315,120)),0,0,6⟩
/-- Rotation entry 3452 in the panel certificates modulo 53. -/
noncomputable def e53x3452 : Entry := ⟨((-420,405,-540),(-405,-660,-180),(540,-180,-555)),0,0,31⟩
/-- Rotation entry 3453 in the panel certificates modulo 53. -/
noncomputable def e53x3453 : Entry := ⟨((-405,-540,-420),(-180,555,-540),(-660,180,405)),0,0,33⟩
/-- Rotation entry 3454 in the panel certificates modulo 53. -/
noncomputable def e53x3454 : Entry := ⟨((-540,-420,405),(555,-540,180),(-180,-405,-660)),0,0,43⟩
/-- Rotation entry 3455 in the panel certificates modulo 53. -/
noncomputable def e53x3455 : Entry := ⟨((-540,-405,-420),(-180,660,-405),(-555,180,540)),0,0,47⟩
/-- Rotation entry 3456 in the panel certificates modulo 53. -/
noncomputable def e53x3456 : Entry := ⟨((-730,-170,265),(-55,-590,-530),(-310,505,-530)),4,0,4⟩
/-- Rotation entry 3457 in the panel certificates modulo 53. -/
noncomputable def e53x3457 : Entry := ⟨((-455,650,50),(550,350,455),(-350,-295,650)),4,0,9⟩
/-- Rotation entry 3458 in the panel certificates modulo 53. -/
noncomputable def e53x3458 : Entry := ⟨((-505,-170,-590),(310,-730,-55),(-530,-265,530)),4,0,19⟩
/-- Rotation entry 3459 in the panel certificates modulo 53. -/
noncomputable def e53x3459 : Entry := ⟨((-295,310,670),(730,230,215),(-110,695,-370)),4,0,20⟩
/-- Rotation entry 3460 in the panel certificates modulo 53. -/
noncomputable def e53x3460 : Entry := ⟨((-455,230,-610),(430,665,-70),(490,-370,-505)),4,0,25⟩
/-- Rotation entry 3461 in the panel certificates modulo 53. -/
noncomputable def e53x3461 : Entry := ⟨((-670,-215,370),(295,-730,110),(-310,-230,-695)),4,0,48⟩
/-- Rotation entry 3462 in the panel certificates modulo 53. -/
noncomputable def e53x3462 : Entry := ⟨((-660,-180,-405),(387,120,-684),(216,-765,-12)),0,2,36⟩
/-- Rotation entry 3463 in the panel certificates modulo 53. -/
noncomputable def e53x3463 : Entry := ⟨((-468,-285,576),(324,-720,-93),(555,180,540)),0,2,46⟩
/-- Rotation entry 3464 in the panel certificates modulo 53. -/
noncomputable def e53x3464 : Entry := ⟨((-420,540,-405),(-540,-555,-180),(405,-180,-660)),0,0,41⟩
/-- Rotation entry 3465 in the panel certificates modulo 53. -/
noncomputable def e53x3465 : Entry := ⟨((-540,180,-555),(420,-405,-540),(405,660,-180)),0,0,42⟩
/-- Rotation entry 3466 in the panel certificates modulo 53. -/
noncomputable def e53x3466 : Entry := ⟨((-660,180,-405),(-405,-540,420),(180,-555,-540)),0,0,52⟩
/-- Rotation entry 3467 in the panel certificates modulo 53. -/
noncomputable def e53x3467 : Entry := ⟨((-695,-110,370),(310,295,670),(230,-730,215)),1,0,5⟩
/-- Rotation entry 3468 in the panel certificates modulo 53. -/
noncomputable def e53x3468 : Entry := ⟨((-185,70,-770),(70,790,55),(-770,55,190)),1,0,36⟩
/-- Rotation entry 3469 in the panel certificates modulo 53. -/
noncomputable def e53x3469 : Entry := ⟨((-370,230,665),(-505,-610,-70),(-490,455,-430)),1,0,38⟩
/-- Rotation entry 3470 in the panel certificates modulo 53. -/
noncomputable def e53x3470 : Entry := ⟨((-540,336,-477),(405,-252,-636),(420,675,0)),0,5,4⟩
/-- Rotation entry 3471 in the panel certificates modulo 53. -/
noncomputable def e53x3471 : Entry := ⟨((285,684,-288),(-180,363,684),(-720,180,-285)),0,5,17⟩
/-- Rotation entry 3472 in the panel certificates modulo 53. -/
noncomputable def e53x3472 : Entry := ⟨((-120,180,765),(180,-747,204),(-765,-204,-72)),0,5,19⟩
/-- Rotation entry 3473 in the panel certificates modulo 53. -/
noncomputable def e53x3473 : Entry := ⟨((-555,540,-180),(-540,-579,-72),(180,-72,-771)),0,5,43⟩
/-- Rotation entry 3474 in the panel certificates modulo 53. -/
noncomputable def e53x3474 : Entry := ⟨((-180,771,-72),(540,72,-579),(555,180,540)),0,5,46⟩
/-- Rotation entry 3475 in the panel certificates modulo 53. -/
noncomputable def e53x3475 : Entry := ⟨((-720,324,-93),(-285,-468,576),(-180,-555,-540)),0,5,53⟩
/-- Rotation entry 3476 in the panel certificates modulo 53. -/
noncomputable def e53x3476 : Entry := ⟨((-106,583,-530),(742,-106,-265),(265,530,530)),4,4,0⟩
/-- Rotation entry 3477 in the panel certificates modulo 53. -/
noncomputable def e53x3477 : Entry := ⟨((-636,477,0),(477,636,0),(0,0,795)),0,1,0⟩
/-- Rotation entry 3478 in the panel certificates modulo 53. -/
noncomputable def e53x3478 : Entry := ⟨((0,0,-795),(-420,675,0),(-675,-420,0)),0,0,1⟩
/-- Rotation entry 3479 in the panel certificates modulo 53. -/
noncomputable def e53x3479 : Entry := ⟨((0,-795,0),(675,0,420),(420,0,-675)),0,0,2⟩
/-- Rotation entry 3480 in the panel certificates modulo 53. -/
noncomputable def e53x3480 : Entry := ⟨((-180,-765,-120),(720,-120,-315),(-285,180,-720)),0,0,9⟩
/-- Rotation entry 3481 in the panel certificates modulo 53. -/
noncomputable def e53x3481 : Entry := ⟨((-765,-120,180),(-180,720,-285),(120,315,720)),0,0,25⟩
/-- Rotation entry 3482 in the panel certificates modulo 53. -/
noncomputable def e53x3482 : Entry := ⟨((-540,555,-180),(420,540,405),(-405,-180,660)),0,0,34⟩
/-- Rotation entry 3483 in the panel certificates modulo 53. -/
noncomputable def e53x3483 : Entry := ⟨((-540,-180,555),(405,-660,180),(-420,-405,-540)),0,0,39⟩
/-- Rotation entry 3484 in the panel certificates modulo 53. -/
noncomputable def e53x3484 : Entry := ⟨((-555,-540,-180),(180,-405,660),(540,-420,-405)),0,0,48⟩
/-- Rotation entry 3485 in the panel certificates modulo 53. -/
noncomputable def e53x3485 : Entry := ⟨((-180,-555,-540),(405,-540,420),(660,180,-405)),0,0,53⟩
/-- Rotation entry 3486 in the panel certificates modulo 53. -/
noncomputable def e53x3486 : Entry := ⟨((-350,-650,-295),(550,-455,350),(-455,-50,650)),2,0,12⟩
/-- Rotation entry 3487 in the panel certificates modulo 53. -/
noncomputable def e53x3487 : Entry := ⟨((-665,70,-430),(370,505,-490),(-230,610,455)),2,0,20⟩
/-- Rotation entry 3488 in the panel certificates modulo 53. -/
noncomputable def e53x3488 : Entry := ⟨((-530,55,590),(530,-310,505),(-265,-730,-170)),2,0,30⟩
/-- Rotation entry 3489 in the panel certificates modulo 53. -/
noncomputable def e53x3489 : Entry := ⟨((-505,-70,610),(490,430,455),(-370,665,-230)),2,0,35⟩
/-- Rotation entry 3490 in the panel certificates modulo 53. -/
noncomputable def e53x3490 : Entry := ⟨((315,-720,120),(504,120,-603),(-528,-315,-504)),0,2,14⟩
/-- Rotation entry 3491 in the panel certificates modulo 53. -/
noncomputable def e53x3491 : Entry := ⟨((93,-720,324),(540,-180,-555),(-576,-285,-468)),0,2,31⟩
/-- Rotation entry 3492 in the panel certificates modulo 53. -/
noncomputable def e53x3492 : Entry := ⟨((216,-765,-12),(387,120,-684),(-660,-180,-405)),0,2,36⟩
/-- Rotation entry 3493 in the panel certificates modulo 53. -/
noncomputable def e53x3493 : Entry := ⟨((-636,0,477),(0,795,0),(477,0,636)),0,2,0⟩
/-- Rotation entry 3494 in the panel certificates modulo 53. -/
noncomputable def e53x3494 : Entry := ⟨((0,-636,477),(0,-477,-636),(-795,0,0)),0,5,0⟩
/-- Rotation entry 3495 in the panel certificates modulo 53. -/
noncomputable def e53x3495 : Entry := ⟨((-310,530,-505),(-55,530,590),(-730,-265,170)),1,0,2⟩
/-- Rotation entry 3496 in the panel certificates modulo 53. -/
noncomputable def e53x3496 : Entry := ⟨((-505,170,590),(-310,-730,-55),(-530,265,-530)),1,0,14⟩
/-- Rotation entry 3497 in the panel certificates modulo 53. -/
noncomputable def e53x3497 : Entry := ⟨((-370,-490,-505),(665,-430,-70),(230,455,-610)),1,0,16⟩
/-- Rotation entry 3498 in the panel certificates modulo 53. -/
noncomputable def e53x3498 : Entry := ⟨((-310,-55,-730),(505,-590,-170),(-530,-530,265)),1,0,17⟩
/-- Rotation entry 3499 in the panel certificates modulo 53. -/
noncomputable def e53x3499 : Entry := ⟨((-265,170,-730),(530,-505,-310),(530,590,-55)),1,0,30⟩
/-- Rotation entry 3500 in the panel certificates modulo 53. -/
noncomputable def e53x3500 : Entry := ⟨((-770,-185,70),(190,-770,55),(55,70,790)),1,0,31⟩
/-- Rotation entry 3501 in the panel certificates modulo 53. -/
noncomputable def e53x3501 : Entry := ⟨((-505,-610,-70),(-370,230,665),(490,-455,430)),1,0,38⟩
/-- Rotation entry 3502 in the panel certificates modulo 53. -/
noncomputable def e53x3502 : Entry := ⟨((-425,-170,-650),(670,-50,-425),(-50,775,-170)),1,0,50⟩
/-- Rotation entry 3503 in the panel certificates modulo 53. -/
noncomputable def e53x3503 : Entry := ⟨((-747,180,204),(180,-120,765),(-204,-765,-72)),0,2,12⟩
/-- Rotation entry 3504 in the panel certificates modulo 53. -/
noncomputable def e53x3504 : Entry := ⟨((-528,315,-504),(-504,120,603),(315,720,120)),0,2,20⟩
/-- Rotation entry 3505 in the panel certificates modulo 53. -/
noncomputable def e53x3505 : Entry := ⟨((-72,-180,-771),(579,-540,72),(540,555,-180)),0,2,35⟩
/-- Rotation entry 3506 in the panel certificates modulo 53. -/
noncomputable def e53x3506 : Entry := ⟨((-106,530,-583),(490,505,370),(-617,310,394)),1,2,27⟩
/-- Rotation entry 3507 in the panel certificates modulo 53. -/
noncomputable def e53x3507 : Entry := ⟨((-230,-455,610),(-665,430,70),(-370,-490,-505)),1,0,16⟩
/-- Rotation entry 3508 in the panel certificates modulo 53. -/
noncomputable def e53x3508 : Entry := ⟨((-170,-425,-650),(-50,670,-425),(775,-50,-170)),1,0,35⟩
/-- Rotation entry 3509 in the panel certificates modulo 53. -/
noncomputable def e53x3509 : Entry := ⟨((-55,-730,-310),(530,-265,530),(-590,-170,505)),1,0,28⟩
/-- Rotation entry 3510 in the panel certificates modulo 53. -/
noncomputable def e53x3510 : Entry := ⟨((-285,720,-180),(-684,-180,363),(-288,-285,-684)),0,2,11⟩
/-- Rotation entry 3511 in the panel certificates modulo 53. -/
noncomputable def e53x3511 : Entry := ⟨((-730,-265,170),(55,-530,-590),(310,-530,505)),1,0,2⟩
/-- Rotation entry 3512 in the panel certificates modulo 53. -/
noncomputable def e53x3512 : Entry := ⟨((-455,-50,-650),(-350,-650,295),(550,-455,-350)),1,0,11⟩
/-- Rotation entry 3513 in the panel certificates modulo 53. -/
noncomputable def e53x3513 : Entry := ⟨((-50,-455,-650),(-650,-350,295),(-455,550,-350)),1,0,20⟩
/-- Rotation entry 3514 in the panel certificates modulo 53. -/
noncomputable def e53x3514 : Entry := ⟨((-50,670,-425),(-170,-425,-650),(-775,50,170)),1,0,35⟩
/-- Rotation entry 3515 in the panel certificates modulo 53. -/
noncomputable def e53x3515 : Entry := ⟨((-505,-610,-70),(-370,230,665),(-490,455,-430)),1,0,38⟩
/-- Rotation entry 3516 in the panel certificates modulo 53. -/
noncomputable def e53x3516 : Entry := ⟨((-670,425,50),(-50,-170,775),(-425,-650,-170)),1,0,44⟩
/-- Rotation entry 3517 in the panel certificates modulo 53. -/
noncomputable def e53x3517 : Entry := ⟨((-324,720,93),(555,180,540),(-468,-285,576)),0,2,46⟩
/-- Rotation entry 3518 in the panel certificates modulo 53. -/
noncomputable def e53x3518 : Entry := ⟨((-180,-720,-285),(-540,-93,576),(-555,324,-468)),0,5,23⟩
/-- Rotation entry 3519 in the panel certificates modulo 53. -/
noncomputable def e53x3519 : Entry := ⟨((-555,468,324),(180,-285,720),(540,576,93)),0,5,27⟩
/-- Rotation entry 3520 in the panel certificates modulo 53. -/
noncomputable def e53x3520 : Entry := ⟨((-405,-420,-540),(-252,675,-336),(636,0,-477)),0,2,51⟩
/-- Rotation entry 3521 in the panel certificates modulo 53. -/
noncomputable def e53x3521 : Entry := ⟨((170,50,-775),(650,425,170),(-425,670,-50)),1,0,52⟩
/-- Rotation entry 3522 in the panel certificates modulo 53. -/
noncomputable def e53x3522 : Entry := ⟨((-405,-420,-540),(636,0,-477),(-252,675,-336)),0,2,51⟩
/-- Rotation entry 3523 in the panel certificates modulo 53. -/
noncomputable def e53x3523 : Entry := ⟨((-574,-550,-7),(430,-455,490),(-343,350,626)),1,2,46⟩
/-- Rotation entry 3524 in the panel certificates modulo 53. -/
noncomputable def e53x3524 : Entry := ⟨((0,-477,-636),(0,-636,477),(795,0,0)),0,5,0⟩
/-- Rotation entry 3525 in the panel certificates modulo 53. -/
noncomputable def e53x3525 : Entry := ⟨((-180,-120,-765),(-285,-720,180),(720,-315,-120)),0,0,6⟩
/-- Rotation entry 3526 in the panel certificates modulo 53. -/
noncomputable def e53x3526 : Entry := ⟨((-120,765,-180),(-315,120,720),(-720,-180,-285)),0,0,15⟩
/-- Rotation entry 3527 in the panel certificates modulo 53. -/
noncomputable def e53x3527 : Entry := ⟨((295,310,-670),(110,695,370),(-730,230,-215)),2,0,14⟩
/-- Rotation entry 3528 in the panel certificates modulo 53. -/
noncomputable def e53x3528 : Entry := ⟨((-730,110,295),(230,695,310),(215,-370,670)),2,0,38⟩
/-- Rotation entry 3529 in the panel certificates modulo 53. -/
noncomputable def e53x3529 : Entry := ⟨((-610,-505,70),(-230,370,665),(-455,490,-430)),2,0,51⟩
/-- Rotation entry 3530 in the panel certificates modulo 53. -/
noncomputable def e53x3530 : Entry := ⟨((-695,310,230),(-110,295,-730),(-370,-670,-215)),2,0,52⟩
/-- Rotation entry 3531 in the panel certificates modulo 53. -/
noncomputable def e53x3531 : Entry := ⟨((-387,-660,-216),(-120,-180,765),(-684,405,-12)),0,2,13⟩
/-- Rotation entry 3532 in the panel certificates modulo 53. -/
noncomputable def e53x3532 : Entry := ⟨((-765,-120,180),(-72,765,204),(-204,180,-747)),0,2,25⟩
/-- Rotation entry 3533 in the panel certificates modulo 53. -/
noncomputable def e53x3533 : Entry := ⟨((-636,-405,252),(477,-540,336),(0,420,675)),0,2,30⟩
/-- Rotation entry 3534 in the panel certificates modulo 53. -/
noncomputable def e53x3534 : Entry := ⟨((-576,-285,-468),(-93,720,-324),(540,-180,-555)),0,2,31⟩
/-- Rotation entry 3535 in the panel certificates modulo 53. -/
noncomputable def e53x3535 : Entry := ⟨((-742,265,-106),(106,530,583),(-265,-530,530)),3,2,0⟩
/-- Rotation entry 3536 in the panel certificates modulo 53. -/
noncomputable def e53x3536 : Entry := ⟨((-180,720,-285),(-765,-120,180),(-120,-315,-720)),0,0,25⟩
/-- Rotation entry 3537 in the panel certificates modulo 53. -/
noncomputable def e53x3537 : Entry := ⟨((-555,-180,-540),(-540,405,420),(-180,-660,405)),0,0,46⟩
/-- Rotation entry 3538 in the panel certificates modulo 53. -/
noncomputable def e53x3538 : Entry := ⟨((-741,0,-288),(0,-795,0),(-288,0,741)),0,2,3⟩
/-- Rotation entry 3539 in the panel certificates modulo 53. -/
noncomputable def e53x3539 : Entry := ⟨((154,550,-553),(350,455,550),(-697,350,154)),2,2,26⟩
/-- Rotation entry 3540 in the panel certificates modulo 53. -/
noncomputable def e53x3540 : Entry := ⟨((-530,265,530),(505,-170,590),(-310,-730,55)),2,0,13⟩
/-- Rotation entry 3541 in the panel certificates modulo 53. -/
noncomputable def e53x3541 : Entry := ⟨((-610,230,-455),(-359,310,638),(-362,-695,134)),2,2,11⟩
/-- Rotation entry 3542 in the panel certificates modulo 53. -/
noncomputable def e53x3542 : Entry := ⟨((-747,-180,204),(-204,765,-72),(180,120,765)),0,2,6⟩
/-- Rotation entry 3543 in the panel certificates modulo 53. -/
noncomputable def e53x3543 : Entry := ⟨((-120,-720,315),(180,285,720),(765,-180,-120)),0,0,21⟩
/-- Rotation entry 3544 in the panel certificates modulo 53. -/
noncomputable def e53x3544 : Entry := ⟨((-180,-555,540),(660,180,405),(405,-540,-420)),0,0,36⟩
/-- Rotation entry 3545 in the panel certificates modulo 53. -/
noncomputable def e53x3545 : Entry := ⟨((-230,-215,-730),(-695,370,110),(-310,-670,295)),2,0,8⟩
/-- Rotation entry 3546 in the panel certificates modulo 53. -/
noncomputable def e53x3546 : Entry := ⟨((-730,-55,310),(-265,530,-530),(170,590,505)),2,0,10⟩
/-- Rotation entry 3547 in the panel certificates modulo 53. -/
noncomputable def e53x3547 : Entry := ⟨((-170,-425,650),(775,-50,170),(50,-670,-425)),2,0,41⟩
/-- Rotation entry 3548 in the panel certificates modulo 53. -/
noncomputable def e53x3548 : Entry := ⟨((-540,180,555),(72,771,-180),(-579,-72,-540)),0,1,31⟩
/-- Rotation entry 3549 in the panel certificates modulo 53. -/
noncomputable def e53x3549 : Entry := ⟨((-765,120,180),(-12,-684,405),(-216,-387,-660)),0,4,23⟩
/-- Rotation entry 3550 in the panel certificates modulo 53. -/
noncomputable def e53x3550 : Entry := ⟨((180,-765,-120),(720,120,315),(285,180,-720)),0,0,8⟩
/-- Rotation entry 3551 in the panel certificates modulo 53. -/
noncomputable def e53x3551 : Entry := ⟨((120,-765,-180),(720,180,-285),(315,-120,720)),0,0,16⟩
/-- Rotation entry 3552 in the panel certificates modulo 53. -/
noncomputable def e53x3552 : Entry := ⟨((-665,430,-70),(230,455,610),(-370,-490,505)),2,0,15⟩
/-- Rotation entry 3553 in the panel certificates modulo 53. -/
noncomputable def e53x3553 : Entry := ⟨((-490,-430,-455),(-370,665,-230),(-505,-70,610)),2,0,35⟩
/-- Rotation entry 3554 in the panel certificates modulo 53. -/
noncomputable def e53x3554 : Entry := ⟨((-27,-336,720),(720,-315,-120),(-336,-648,-315)),0,1,6⟩
/-- Rotation entry 3555 in the panel certificates modulo 53. -/
noncomputable def e53x3555 : Entry := ⟨((-204,-72,-765),(180,765,-120),(747,-204,-180)),0,1,10⟩
/-- Rotation entry 3556 in the panel certificates modulo 53. -/
noncomputable def e53x3556 : Entry := ⟨((288,-684,285),(-285,180,720),(-684,-363,-180)),0,4,10⟩
/-- Rotation entry 3557 in the panel certificates modulo 53. -/
noncomputable def e53x3557 : Entry := ⟨((-405,-660,-180),(684,-387,-120),(12,-216,765)),0,4,31⟩
/-- Rotation entry 3558 in the panel certificates modulo 53. -/
noncomputable def e53x3558 : Entry := ⟨((-650,-350,-295),(455,-550,-350),(-50,-455,650)),2,0,19⟩
/-- Rotation entry 3559 in the panel certificates modulo 53. -/
noncomputable def e53x3559 : Entry := ⟨((-265,530,-530),(106,583,530),(-742,-106,265)),2,1,0⟩
/-- Rotation entry 3560 in the panel certificates modulo 53. -/
noncomputable def e53x3560 : Entry := ⟨((-720,-315,120),(-180,120,-765),(-285,720,180)),0,0,12⟩
/-- Rotation entry 3561 in the panel certificates modulo 53. -/
noncomputable def e53x3561 : Entry := ⟨((-540,-555,-180),(-420,540,-405),(-405,180,660)),0,0,41⟩
/-- Rotation entry 3562 in the panel certificates modulo 53. -/
noncomputable def e53x3562 : Entry := ⟨((-50,-425,-670),(-775,170,-50),(-170,-650,425)),2,0,31⟩
/-- Rotation entry 3563 in the panel certificates modulo 53. -/
noncomputable def e53x3563 : Entry := ⟨((-790,-55,70),(55,190,770),(70,-770,185)),2,0,45⟩
/-- Rotation entry 3564 in the panel certificates modulo 53. -/
noncomputable def e53x3564 : Entry := ⟨((265,530,530),(106,530,-583),(-742,265,106)),4,3,0⟩
/-- Rotation entry 3565 in the panel certificates modulo 53. -/
noncomputable def e53x3565 : Entry := ⟨((0,795,0),(-636,0,477),(-477,0,-636)),0,2,0⟩
/-- Rotation entry 3566 in the panel certificates modulo 53. -/
noncomputable def e53x3566 : Entry := ⟨((405,420,-540),(180,540,555),(-660,405,-180)),0,0,32⟩
/-- Rotation entry 3567 in the panel certificates modulo 53. -/
noncomputable def e53x3567 : Entry := ⟨((-530,590,-55),(265,170,-730),(530,505,310)),4,0,30⟩
/-- Rotation entry 3568 in the panel certificates modulo 53. -/
noncomputable def e53x3568 : Entry := ⟨((185,70,-770),(70,-790,-55),(-770,-55,-190)),4,0,33⟩
/-- Rotation entry 3569 in the panel certificates modulo 53. -/
noncomputable def e53x3569 : Entry := ⟨((-110,-295,-730),(-695,-310,230),(-370,670,-215)),4,0,36⟩
/-- Rotation entry 3570 in the panel certificates modulo 53. -/
noncomputable def e53x3570 : Entry := ⟨((190,770,-55),(770,-185,70),(55,-70,-790)),4,0,38⟩
/-- Rotation entry 3571 in the panel certificates modulo 53. -/
noncomputable def e53x3571 : Entry := ⟨((-765,180,120),(-216,-660,-387),(-12,405,-684)),0,3,21⟩
/-- Rotation entry 3572 in the panel certificates modulo 53. -/
noncomputable def e53x3572 : Entry := ⟨((-504,315,-528),(-120,-720,-315),(-603,-120,504)),0,3,22⟩
/-- Rotation entry 3573 in the panel certificates modulo 53. -/
noncomputable def e53x3573 : Entry := ⟨((180,720,285),(363,180,-684),(-684,285,-288)),0,3,23⟩
/-- Rotation entry 3574 in the panel certificates modulo 53. -/
noncomputable def e53x3574 : Entry := ⟨((72,765,204),(204,180,-747),(-765,120,-180)),0,3,24⟩
/-- Rotation entry 3575 in the panel certificates modulo 53. -/
noncomputable def e53x3575 : Entry := ⟨((-768,180,99),(180,405,660),(-99,-660,432)),0,3,43⟩
/-- Rotation entry 3576 in the panel certificates modulo 53. -/
noncomputable def e53x3576 : Entry := ⟨((-189,420,-648),(552,540,189),(540,-405,-420)),0,3,46⟩
/-- Rotation entry 3577 in the panel certificates modulo 53. -/
noncomputable def e53x3577 : Entry := ⟨((-660,-180,405),(387,120,684),(-216,765,-12)),0,3,53⟩
/-- Rotation entry 3578 in the panel certificates modulo 53. -/
noncomputable def e53x3578 : Entry := ⟨((0,420,675),(0,-675,420),(-795,0,0)),0,0,30⟩
/-- Rotation entry 3579 in the panel certificates modulo 53. -/
noncomputable def e53x3579 : Entry := ⟨((-530,-265,530),(590,-170,505),(-55,730,310)),4,0,21⟩
/-- Rotation entry 3580 in the panel certificates modulo 53. -/
noncomputable def e53x3580 : Entry := ⟨((-490,505,370),(455,610,-230),(430,-70,665)),4,0,22⟩
/-- Rotation entry 3581 in the panel certificates modulo 53. -/
noncomputable def e53x3581 : Entry := ⟨((370,695,110),(215,-230,730),(-670,310,295)),4,0,28⟩
/-- Rotation entry 3582 in the panel certificates modulo 53. -/
noncomputable def e53x3582 : Entry := ⟨((-770,-55,-190),(185,70,-770),(-70,790,55)),4,0,33⟩
/-- Rotation entry 3583 in the panel certificates modulo 53. -/
noncomputable def e53x3583 : Entry := ⟨((-771,180,-72),(72,540,579),(-180,-555,540)),0,3,36⟩
/-- Rotation entry 3584 in the panel certificates modulo 53. -/
noncomputable def e53x3584 : Entry := ⟨((-552,-540,-189),(540,-405,-420),(-189,420,-648)),0,3,46⟩
/-- Rotation entry 3585 in the panel certificates modulo 53. -/
noncomputable def e53x3585 : Entry := ⟨((-502,610,-89),(-55,70,790),(614,505,-2)),4,3,38⟩
/-- Rotation entry 3586 in the panel certificates modulo 53. -/
noncomputable def e53x3586 : Entry := ⟨((-265,-530,-530),(742,-265,-106),(106,530,-583)),4,3,0⟩
/-- Rotation entry 3587 in the panel certificates modulo 53. -/
noncomputable def e53x3587 : Entry := ⟨((55,-70,-790),(770,-185,70),(190,770,-55)),4,0,38⟩
/-- Rotation entry 3588 in the panel certificates modulo 53. -/
noncomputable def e53x3588 : Entry := ⟨((-285,-288,-684),(-180,-684,363),(720,-285,-180)),0,5,20⟩
/-- Rotation entry 3589 in the panel certificates modulo 53. -/
noncomputable def e53x3589 : Entry := ⟨((120,720,-315),(-315,336,648),(-720,-27,-336)),0,5,21⟩
/-- Rotation entry 3590 in the panel certificates modulo 53. -/
noncomputable def e53x3590 : Entry := ⟨((180,720,285),(-540,-93,576),(-555,324,-468)),0,5,23⟩
/-- Rotation entry 3591 in the panel certificates modulo 53. -/
noncomputable def e53x3591 : Entry := ⟨((-720,-336,27),(315,-648,336),(-120,315,720)),0,5,24⟩
/-- Rotation entry 3592 in the panel certificates modulo 53. -/
noncomputable def e53x3592 : Entry := ⟨((-315,-336,-648),(720,-27,-336),(120,-720,315)),0,5,28⟩
/-- Rotation entry 3593 in the panel certificates modulo 53. -/
noncomputable def e53x3593 : Entry := ⟨((-540,-72,579),(555,180,540),(-180,771,-72)),0,5,46⟩
/-- Rotation entry 3594 in the panel certificates modulo 53. -/
noncomputable def e53x3594 : Entry := ⟨((295,110,-730),(670,-370,215),(-310,-695,-230)),4,0,46⟩
/-- Rotation entry 3595 in the panel certificates modulo 53. -/
noncomputable def e53x3595 : Entry := ⟨((285,-288,-684),(720,285,180),(-180,684,-363)),0,5,13⟩
/-- Rotation entry 3596 in the panel certificates modulo 53. -/
noncomputable def e53x3596 : Entry := ⟨((180,99,-768),(660,-432,99),(405,660,180)),0,5,31⟩
/-- Rotation entry 3597 in the panel certificates modulo 53. -/
noncomputable def e53x3597 : Entry := ⟨((-405,180,-660),(180,768,99),(-660,99,432)),0,5,35⟩
/-- Rotation entry 3598 in the panel certificates modulo 53. -/
noncomputable def e53x3598 : Entry := ⟨((555,180,-540),(180,660,405),(-540,405,-420)),0,0,49⟩
/-- Rotation entry 3599 in the panel certificates modulo 53. -/
noncomputable def e53x3599 : Entry := ⟨((295,518,-526),(670,50,425),(-310,601,418)),4,5,43⟩
/-- Rotation entry 3600 in the panel certificates modulo 53. -/
noncomputable def e53x3600 : Entry := ⟨((-650,26,-457),(50,793,-26),(455,-50,-650)),4,5,6⟩
/-- Rotation entry 3601 in the panel certificates modulo 53. -/
noncomputable def e53x3601 : Entry := ⟨((180,-540,-555),(660,405,-180),(-405,420,-540)),0,0,37⟩
/-- Rotation entry 3602 in the panel certificates modulo 53. -/
noncomputable def e53x3602 : Entry := ⟨((310,-55,-730),(530,-530,265),(-505,-590,-170)),4,0,16⟩
/-- Rotation entry 3603 in the panel certificates modulo 53. -/
noncomputable def e53x3603 : Entry := ⟨((-555,-324,468),(180,-720,-285),(-540,93,-576)),0,5,26⟩
/-- Rotation entry 3604 in the panel certificates modulo 53. -/
noncomputable def e53x3604 : Entry := ⟨((-795,0,0),(0,-741,-288),(0,288,-741)),0,5,30⟩
/-- Rotation entry 3605 in the panel certificates modulo 53. -/
noncomputable def e53x3605 : Entry := ⟨((-106,-265,-742),(583,-530,106),(530,530,-265)),1,3,0⟩
/-- Rotation entry 3606 in the panel certificates modulo 53. -/
noncomputable def e53x3606 : Entry := ⟨((-265,-530,-530),(170,505,-590),(-730,310,55)),4,0,11⟩
/-- Rotation entry 3607 in the panel certificates modulo 53. -/
noncomputable def e53x3607 : Entry := ⟨((-650,350,-295),(50,-455,-650),(455,550,-350)),4,0,13⟩
/-- Rotation entry 3608 in the panel certificates modulo 53. -/
noncomputable def e53x3608 : Entry := ⟨((-505,-490,-370),(610,-455,-230),(-70,-430,665)),1,0,10⟩
/-- Rotation entry 3609 in the panel certificates modulo 53. -/
noncomputable def e53x3609 : Entry := ⟨((-670,-310,-295),(215,230,-730),(370,-695,-110)),1,0,21⟩
/-- Rotation entry 3610 in the panel certificates modulo 53. -/
noncomputable def e53x3610 : Entry := ⟨((-675,420,0),(336,540,477),(-252,-405,636)),0,3,4⟩
/-- Rotation entry 3611 in the panel certificates modulo 53. -/
noncomputable def e53x3611 : Entry := ⟨((-747,180,-204),(204,765,-72),(-180,120,765)),0,3,11⟩
/-- Rotation entry 3612 in the panel certificates modulo 53. -/
noncomputable def e53x3612 : Entry := ⟨((-387,660,216),(684,405,-12),(120,-180,765)),0,3,20⟩
/-- Rotation entry 3613 in the panel certificates modulo 53. -/
noncomputable def e53x3613 : Entry := ⟨((-180,-720,-285),(363,180,-684),(-684,285,-288)),0,3,23⟩
/-- Rotation entry 3614 in the panel certificates modulo 53. -/
noncomputable def e53x3614 : Entry := ⟨((-315,-648,336),(-120,-315,-720),(-720,336,-27)),0,5,25⟩
/-- Rotation entry 3615 in the panel certificates modulo 53. -/
noncomputable def e53x3615 : Entry := ⟨((-50,793,-26),(-650,-26,457),(-455,-50,-650)),1,5,11⟩
/-- Rotation entry 3616 in the panel certificates modulo 53. -/
noncomputable def e53x3616 : Entry := ⟨((-455,550,-350),(-350,154,697),(550,553,154)),1,5,20⟩
/-- Rotation entry 3617 in the panel certificates modulo 53. -/
noncomputable def e53x3617 : Entry := ⟨((-670,-295,-310),(-50,-518,601),(-425,526,418)),1,5,23⟩
/-- Rotation entry 3618 in the panel certificates modulo 53. -/
noncomputable def e53x3618 : Entry := ⟨((-530,530,-265),(-106,265,742),(-583,-530,106)),4,2,0⟩
/-- Rotation entry 3619 in the panel certificates modulo 53. -/
noncomputable def e53x3619 : Entry := ⟨((-490,-455,430),(-505,610,70),(-370,-230,-665)),4,0,31⟩
/-- Rotation entry 3620 in the panel certificates modulo 53. -/
noncomputable def e53x3620 : Entry := ⟨((-336,-315,-648),(-27,720,-336),(-720,120,315)),0,2,9⟩
/-- Rotation entry 3621 in the panel certificates modulo 53. -/
noncomputable def e53x3621 : Entry := ⟨((-285,180,-720),(576,540,-93),(468,-555,-324)),0,3,9⟩
/-- Rotation entry 3622 in the panel certificates modulo 53. -/
noncomputable def e53x3622 : Entry := ⟨((-405,660,180),(-180,99,-768),(-660,-432,99)),0,5,38⟩
/-- Rotation entry 3623 in the panel certificates modulo 53. -/
noncomputable def e53x3623 : Entry := ⟨((215,230,-730),(-370,695,110),(-670,-310,-295)),1,0,21⟩
/-- Rotation entry 3624 in the panel certificates modulo 53. -/
noncomputable def e53x3624 : Entry := ⟨((-650,455,50),(350,550,-455),(-295,-350,-650)),4,0,27⟩
/-- Rotation entry 3625 in the panel certificates modulo 53. -/
noncomputable def e53x3625 : Entry := ⟨((-265,742,106),(170,169,-758),(-730,-230,-215)),4,5,20⟩
/-- Rotation entry 3626 in the panel certificates modulo 53. -/
noncomputable def e53x3626 : Entry := ⟨((0,-795,0),(477,0,-636),(-636,0,-477)),0,3,0⟩
/-- Rotation entry 3627 in the panel certificates modulo 53. -/
noncomputable def e53x3627 : Entry := ⟨((-455,-650,-50),(-550,350,455),(-350,295,-650)),1,0,8⟩
/-- Rotation entry 3628 in the panel certificates modulo 53. -/
noncomputable def e53x3628 : Entry := ⟨((-387,120,684),(216,765,-12),(-660,180,-405)),0,2,52⟩
/-- Rotation entry 3629 in the panel certificates modulo 53. -/
noncomputable def e53x3629 : Entry := ⟨((-720,315,120),(120,504,-603),(315,528,504)),0,5,6⟩
/-- Rotation entry 3630 in the panel certificates modulo 53. -/
noncomputable def e53x3630 : Entry := ⟨((-405,-660,-180),(-420,405,-540),(-540,180,555)),0,0,31⟩
/-- Rotation entry 3631 in the panel certificates modulo 53. -/
noncomputable def e53x3631 : Entry := ⟨((-391,650,-238),(590,170,-505),(362,425,566)),1,2,28⟩
/-- Rotation entry 3632 in the panel certificates modulo 53. -/
noncomputable def e53x3632 : Entry := ⟨((530,530,265),(265,-530,530),(-530,265,530)),2,0,0⟩
/-- Rotation entry 3633 in the panel certificates modulo 53. -/
noncomputable def e53x3633 : Entry := ⟨((-420,675,0),(0,0,-795),(675,420,0)),0,0,1⟩
/-- Rotation entry 3634 in the panel certificates modulo 53. -/
noncomputable def e53x3634 : Entry := ⟨((420,675,0),(675,-420,0),(0,0,795)),0,0,4⟩
/-- Rotation entry 3635 in the panel certificates modulo 53. -/
noncomputable def e53x3635 : Entry := ⟨((-540,405,420),(-555,-180,-540),(180,660,-405)),0,0,46⟩
/-- Rotation entry 3636 in the panel certificates modulo 53. -/
noncomputable def e53x3636 : Entry := ⟨((-180,405,660),(540,-420,405),(-555,-540,180)),0,0,50⟩
/-- Rotation entry 3637 in the panel certificates modulo 53. -/
noncomputable def e53x3637 : Entry := ⟨((405,420,540),(660,-405,-180),(-180,-540,555)),0,0,51⟩
/-- Rotation entry 3638 in the panel certificates modulo 53. -/
noncomputable def e53x3638 : Entry := ⟨((-265,530,530),(-730,-55,-310),(170,590,-505)),1,0,9⟩
/-- Rotation entry 3639 in the panel certificates modulo 53. -/
noncomputable def e53x3639 : Entry := ⟨((505,370,490),(610,-230,-455),(70,-665,430)),1,0,12⟩
/-- Rotation entry 3640 in the panel certificates modulo 53. -/
noncomputable def e53x3640 : Entry := ⟨((530,530,-265),(505,-590,-170),(310,55,730)),1,0,17⟩
/-- Rotation entry 3641 in the panel certificates modulo 53. -/
noncomputable def e53x3641 : Entry := ⟨((670,370,-215),(295,-110,730),(-310,695,230)),1,0,47⟩
/-- Rotation entry 3642 in the panel certificates modulo 53. -/
noncomputable def e53x3642 : Entry := ⟨((650,425,170),(170,50,-775),(425,-670,50)),1,0,52⟩
/-- Rotation entry 3643 in the panel certificates modulo 53. -/
noncomputable def e53x3643 : Entry := ⟨((180,204,747),(120,-765,180),(-765,-72,204)),0,5,15⟩
/-- Rotation entry 3644 in the panel certificates modulo 53. -/
noncomputable def e53x3644 : Entry := ⟨((0,636,-477),(-420,-405,-540),(-675,252,336)),0,5,39⟩
/-- Rotation entry 3645 in the panel certificates modulo 53. -/
noncomputable def e53x3645 : Entry := ⟨((-180,405,-660),(-765,12,216),(120,684,387)),0,5,48⟩
/-- Rotation entry 3646 in the panel certificates modulo 53. -/
noncomputable def e53x3646 : Entry := ⟨((-180,540,-555),(-720,93,324),(285,576,468)),0,5,54⟩
/-- Rotation entry 3647 in the panel certificates modulo 53. -/
noncomputable def e53x3647 : Entry := ⟨((-70,-430,665),(-610,455,230),(505,490,370)),1,0,10⟩
/-- Rotation entry 3648 in the panel certificates modulo 53. -/
noncomputable def e53x3648 : Entry := ⟨((-285,-468,576),(-720,324,-93),(180,555,540)),0,5,53⟩
/-- Rotation entry 3649 in the panel certificates modulo 53. -/
noncomputable def e53x3649 : Entry := ⟨((-425,-50,670),(-650,-170,-425),(-170,775,-50)),1,0,37⟩
/-- Rotation entry 3650 in the panel certificates modulo 53. -/
noncomputable def e53x3650 : Entry := ⟨((530,265,530),(310,-730,55),(-505,-170,590)),3,0,20⟩
/-- Rotation entry 3651 in the panel certificates modulo 53. -/
noncomputable def e53x3651 : Entry := ⟨((55,-70,790),(-190,-770,-55),(-770,185,70)),3,0,39⟩
/-- Rotation entry 3652 in the panel certificates modulo 53. -/
noncomputable def e53x3652 : Entry := ⟨((-790,70,-55),(70,185,-770),(55,770,190)),3,0,47⟩
/-- Rotation entry 3653 in the panel certificates modulo 53. -/
noncomputable def e53x3653 : Entry := ⟨((185,70,770),(770,55,-190),(70,-790,55)),3,0,52⟩
/-- Rotation entry 3654 in the panel certificates modulo 53. -/
noncomputable def e53x3654 : Entry := ⟨((-370,670,215),(110,295,-730),(695,310,230)),3,0,53⟩
/-- Rotation entry 3655 in the panel certificates modulo 53. -/
noncomputable def e53x3655 : Entry := ⟨((-27,720,-336),(-336,-315,-648),(720,-120,-315)),0,2,9⟩
/-- Rotation entry 3656 in the panel certificates modulo 53. -/
noncomputable def e53x3656 : Entry := ⟨((-285,180,720),(468,-555,324),(-576,-540,-93)),0,2,10⟩
/-- Rotation entry 3657 in the panel certificates modulo 53. -/
noncomputable def e53x3657 : Entry := ⟨((-93,-540,576),(-720,-180,-285),(-324,555,468)),0,2,15⟩
/-- Rotation entry 3658 in the panel certificates modulo 53. -/
noncomputable def e53x3658 : Entry := ⟨((252,675,336),(-405,420,-540),(636,0,-477)),0,2,37⟩
/-- Rotation entry 3659 in the panel certificates modulo 53. -/
noncomputable def e53x3659 : Entry := ⟨((576,-285,468),(540,180,-555),(93,720,324)),0,2,39⟩
/-- Rotation entry 3660 in the panel certificates modulo 53. -/
noncomputable def e53x3660 : Entry := ⟨((-120,603,504),(315,504,-528),(720,-120,315)),0,5,10⟩
/-- Rotation entry 3661 in the panel certificates modulo 53. -/
noncomputable def e53x3661 : Entry := ⟨((-180,660,-405),(-540,-405,-420),(555,-180,-540)),0,0,47⟩
/-- Rotation entry 3662 in the panel certificates modulo 53. -/
noncomputable def e53x3662 : Entry := ⟨((-295,350,650),(-350,550,-455),(-650,-455,-50)),1,0,22⟩
/-- Rotation entry 3663 in the panel certificates modulo 53. -/
noncomputable def e53x3663 : Entry := ⟨((-55,730,-310),(590,-170,-505),(530,265,530)),3,0,22⟩
/-- Rotation entry 3664 in the panel certificates modulo 53. -/
noncomputable def e53x3664 : Entry := ⟨((-695,230,310),(370,215,670),(110,730,-295)),3,0,37⟩
/-- Rotation entry 3665 in the panel certificates modulo 53. -/
noncomputable def e53x3665 : Entry := ⟨((477,0,636),(336,-675,-252),(540,420,-405)),0,2,43⟩
/-- Rotation entry 3666 in the panel certificates modulo 53. -/
noncomputable def e53x3666 : Entry := ⟨((70,505,610),(430,490,-455),(665,-370,230)),1,0,48⟩
/-- Rotation entry 3667 in the panel certificates modulo 53. -/
noncomputable def e53x3667 : Entry := ⟨((70,770,-185),(55,-190,-770),(790,-55,70)),3,0,48⟩
/-- Rotation entry 3668 in the panel certificates modulo 53. -/
noncomputable def e53x3668 : Entry := ⟨((-648,315,336),(-336,-720,27),(-315,120,-720)),0,2,16⟩
/-- Rotation entry 3669 in the panel certificates modulo 53. -/
noncomputable def e53x3669 : Entry := ⟨((-70,505,-610),(665,370,230),(-430,490,455)),3,0,43⟩
/-- Rotation entry 3670 in the panel certificates modulo 53. -/
noncomputable def e53x3670 : Entry := ⟨((-285,-180,720),(-468,-555,-324),(-576,540,-93)),0,2,8⟩
/-- Rotation entry 3671 in the panel certificates modulo 53. -/
noncomputable def e53x3671 : Entry := ⟨((-12,405,684),(765,-180,120),(-216,-660,387)),0,2,22⟩
/-- Rotation entry 3672 in the panel certificates modulo 53. -/
noncomputable def e53x3672 : Entry := ⟨((555,468,324),(540,-576,-93),(-180,-285,720)),0,5,22⟩
/-- Rotation entry 3673 in the panel certificates modulo 53. -/
noncomputable def e53x3673 : Entry := ⟨((-518,-50,601),(-295,-670,-310),(-526,425,-418)),1,2,15⟩
/-- Rotation entry 3674 in the panel certificates modulo 53. -/
noncomputable def e53x3674 : Entry := ⟨((-713,310,166),(-230,-695,310),(-266,-230,-713)),1,2,39⟩
/-- Rotation entry 3675 in the panel certificates modulo 53. -/
noncomputable def e53x3675 : Entry := ⟨((-265,-530,530),(-742,106,-265),(-106,583,530)),3,4,0⟩
/-- Rotation entry 3676 in the panel certificates modulo 53. -/
noncomputable def e53x3676 : Entry := ⟨((-405,-540,420),(-660,180,-405),(-180,555,540)),0,0,52⟩
/-- Rotation entry 3677 in the panel certificates modulo 53. -/
noncomputable def e53x3677 : Entry := ⟨((230,730,215),(310,-295,670),(-695,110,370)),3,0,11⟩
/-- Rotation entry 3678 in the panel certificates modulo 53. -/
noncomputable def e53x3678 : Entry := ⟨((315,-120,720),(336,720,-27),(-648,315,336)),0,2,16⟩
/-- Rotation entry 3679 in the panel certificates modulo 53. -/
noncomputable def e53x3679 : Entry := ⟨((530,-55,590),(530,-310,-505),(265,730,-170)),1,0,29⟩
/-- Rotation entry 3680 in the panel certificates modulo 53. -/
noncomputable def e53x3680 : Entry := ⟨((-730,110,-295),(230,695,-310),(-215,370,670)),1,0,39⟩
/-- Rotation entry 3681 in the panel certificates modulo 53. -/
noncomputable def e53x3681 : Entry := ⟨((-455,350,550),(650,295,350),(50,-650,455)),3,0,16⟩
/-- Rotation entry 3682 in the panel certificates modulo 53. -/
noncomputable def e53x3682 : Entry := ⟨((-730,-215,230),(-295,670,-310),(110,370,695)),3,0,17⟩
/-- Rotation entry 3683 in the panel certificates modulo 53. -/
noncomputable def e53x3683 : Entry := ⟨((-27,336,-720),(-720,-315,-120),(-336,648,315)),0,4,11⟩
/-- Rotation entry 3684 in the panel certificates modulo 53. -/
noncomputable def e53x3684 : Entry := ⟨((504,603,120),(528,-504,315),(315,-120,-720)),0,4,15⟩
/-- Rotation entry 3685 in the panel certificates modulo 53. -/
noncomputable def e53x3685 : Entry := ⟨((684,288,285),(180,285,-720),(-363,684,180)),0,4,22⟩
/-- Rotation entry 3686 in the panel certificates modulo 53. -/
noncomputable def e53x3686 : Entry := ⟨((-477,336,-540),(636,252,-405),(0,675,420)),0,4,29⟩
/-- Rotation entry 3687 in the panel certificates modulo 53. -/
noncomputable def e53x3687 : Entry := ⟨((-405,540,-420),(252,-336,-675),(636,477,0)),0,4,53⟩
/-- Rotation entry 3688 in the panel certificates modulo 53. -/
noncomputable def e53x3688 : Entry := ⟨((-727,70,314),(-86,-790,-23),(-310,55,-730)),3,2,15⟩
/-- Rotation entry 3689 in the panel certificates modulo 53. -/
noncomputable def e53x3689 : Entry := ⟨((-180,555,-540),(-405,-540,-420),(660,-180,-405)),0,0,33⟩
/-- Rotation entry 3690 in the panel certificates modulo 53. -/
noncomputable def e53x3690 : Entry := ⟨((-720,285,180),(93,576,-540),(-324,-468,-555)),0,4,20⟩
/-- Rotation entry 3691 in the panel certificates modulo 53. -/
noncomputable def e53x3691 : Entry := ⟨((530,530,-265),(-106,-265,-742),(-583,530,-106)),1,3,0⟩
/-- Rotation entry 3692 in the panel certificates modulo 53. -/
noncomputable def e53x3692 : Entry := ⟨((550,350,-455),(455,-650,50),(350,295,650)),3,0,10⟩
/-- Rotation entry 3693 in the panel certificates modulo 53. -/
noncomputable def e53x3693 : Entry := ⟨((-730,310,-55),(-170,-505,-590),(265,530,-530)),3,0,12⟩
/-- Rotation entry 3694 in the panel certificates modulo 53. -/
noncomputable def e53x3694 : Entry := ⟨((-295,670,-310),(-730,-215,230),(-110,-370,-695)),3,0,17⟩
/-- Rotation entry 3695 in the panel certificates modulo 53. -/
noncomputable def e53x3695 : Entry := ⟨((-350,455,550),(-650,50,-455),(-295,-650,350)),3,0,23⟩
/-- Rotation entry 3696 in the panel certificates modulo 53. -/
noncomputable def e53x3696 : Entry := ⟨((-204,765,72),(-747,-180,-204),(180,120,-765)),0,3,5⟩
/-- Rotation entry 3697 in the panel certificates modulo 53. -/
noncomputable def e53x3697 : Entry := ⟨((27,720,-336),(336,-315,-648),(720,120,315)),0,3,8⟩
/-- Rotation entry 3698 in the panel certificates modulo 53. -/
noncomputable def e53x3698 : Entry := ⟨((670,295,310),(215,-730,230),(-370,110,695)),1,0,23⟩
/-- Rotation entry 3699 in the panel certificates modulo 53. -/
noncomputable def e53x3699 : Entry := ⟨((-70,790,-55),(610,89,502),(505,2,-614)),3,5,52⟩
/-- Rotation entry 3700 in the panel certificates modulo 53. -/
noncomputable def e53x3700 : Entry := ⟨((50,650,455),(-455,-350,550),(-650,295,-350)),1,0,18⟩
/-- Rotation entry 3701 in the panel certificates modulo 53. -/
noncomputable def e53x3701 : Entry := ⟨((-70,770,185),(-55,-190,770),(790,55,70)),1,0,43⟩
/-- Rotation entry 3702 in the panel certificates modulo 53. -/
noncomputable def e53x3702 : Entry := ⟨((-648,-315,336),(-315,-120,-720),(-336,720,27)),0,2,18⟩
/-- Rotation entry 3703 in the panel certificates modulo 53. -/
noncomputable def e53x3703 : Entry := ⟨((-387,216,-660),(-684,12,405),(120,765,180)),0,4,17⟩
/-- Rotation entry 3704 in the panel certificates modulo 53. -/
noncomputable def e53x3704 : Entry := ⟨((-720,285,180),(-93,-576,540),(-324,-468,-555)),0,4,20⟩
/-- Rotation entry 3705 in the panel certificates modulo 53. -/
noncomputable def e53x3705 : Entry := ⟨((530,505,-310),(-583,370,-394),(-106,490,617)),3,2,29⟩
/-- Rotation entry 3706 in the panel certificates modulo 53. -/
noncomputable def e53x3706 : Entry := ⟨((-370,490,-505),(-215,-622,-446),(-670,-71,422)),3,5,18⟩
/-- Rotation entry 3707 in the panel certificates modulo 53. -/
noncomputable def e53x3707 : Entry := ⟨((70,743,274),(505,170,-590),(610,-226,457)),3,5,20⟩
/-- Rotation entry 3708 in the panel certificates modulo 53. -/
noncomputable def e53x3708 : Entry := ⟨((265,-530,530),(530,530,265),(530,-265,-530)),2,0,0⟩
/-- Rotation entry 3709 in the panel certificates modulo 53. -/
noncomputable def e53x3709 : Entry := ⟨((742,265,106),(106,-530,583),(265,-530,-530)),1,2,0⟩
/-- Rotation entry 3710 in the panel certificates modulo 53. -/
noncomputable def e53x3710 : Entry := ⟨((660,-405,-180),(405,420,540),(180,540,-555)),0,0,51⟩
/-- Rotation entry 3711 in the panel certificates modulo 53. -/
noncomputable def e53x3711 : Entry := ⟨((405,-540,420),(-180,-555,-540),(-660,-180,405)),0,0,53⟩
/-- Rotation entry 3712 in the panel certificates modulo 53. -/
noncomputable def e53x3712 : Entry := ⟨((550,-455,-350),(-350,-650,295),(-455,-50,-650)),1,0,11⟩
/-- Rotation entry 3713 in the panel certificates modulo 53. -/
noncomputable def e53x3713 : Entry := ⟨((730,-230,-215),(295,310,670),(110,695,-370)),1,0,13⟩
/-- Rotation entry 3714 in the panel certificates modulo 53. -/
noncomputable def e53x3714 : Entry := ⟨((-310,-730,-55),(-505,170,590),(530,-265,530)),1,0,14⟩
/-- Rotation entry 3715 in the panel certificates modulo 53. -/
noncomputable def e53x3715 : Entry := ⟨((-455,-350,550),(50,650,455),(650,-295,350)),1,0,18⟩
/-- Rotation entry 3716 in the panel certificates modulo 53. -/
noncomputable def e53x3716 : Entry := ⟨((530,-265,530),(55,730,310),(590,170,-505)),1,0,28⟩
/-- Rotation entry 3717 in the panel certificates modulo 53. -/
noncomputable def e53x3717 : Entry := ⟨((230,-370,665),(-610,-505,-70),(-455,490,430)),1,0,32⟩
/-- Rotation entry 3718 in the panel certificates modulo 53. -/
noncomputable def e53x3718 : Entry := ⟨((790,70,55),(-55,770,-190),(70,-185,-770)),1,0,49⟩
/-- Rotation entry 3719 in the panel certificates modulo 53. -/
noncomputable def e53x3719 : Entry := ⟨((425,-526,-418),(50,518,-601),(-670,-295,-310)),1,5,23⟩
/-- Rotation entry 3720 in the panel certificates modulo 53. -/
noncomputable def e53x3720 : Entry := ⟨((540,-420,405),(-180,405,660),(555,540,-180)),0,0,50⟩
/-- Rotation entry 3721 in the panel certificates modulo 53. -/
noncomputable def e53x3721 : Entry := ⟨((-110,-695,370),(295,310,670),(-730,230,215)),1,0,13⟩
/-- Rotation entry 3722 in the panel certificates modulo 53. -/
noncomputable def e53x3722 : Entry := ⟨((70,-185,-770),(790,70,55),(55,-770,190)),1,0,49⟩
/-- Rotation entry 3723 in the panel certificates modulo 53. -/
noncomputable def e53x3723 : Entry := ⟨((336,-540,-477),(675,420,0),(-252,405,-636)),0,2,1⟩
/-- Rotation entry 3724 in the panel certificates modulo 53. -/
noncomputable def e53x3724 : Entry := ⟨((180,-120,765),(-747,180,204),(-204,-765,-72)),0,2,12⟩
/-- Rotation entry 3725 in the panel certificates modulo 53. -/
noncomputable def e53x3725 : Entry := ⟨((684,285,-288),(363,-180,684),(180,-720,-285)),0,2,26⟩
/-- Rotation entry 3726 in the panel certificates modulo 53. -/
noncomputable def e53x3726 : Entry := ⟨((324,-720,-93),(-468,-285,576),(-555,-180,-540)),0,2,46⟩
/-- Rotation entry 3727 in the panel certificates modulo 53. -/
noncomputable def e53x3727 : Entry := ⟨((771,-180,-72),(72,540,-579),(180,555,540)),0,2,53⟩
/-- Rotation entry 3728 in the panel certificates modulo 53. -/
noncomputable def e53x3728 : Entry := ⟨((-170,-730,265),(-590,-55,-530),(505,-310,-530)),3,0,1⟩
/-- Rotation entry 3729 in the panel certificates modulo 53. -/
noncomputable def e53x3729 : Entry := ⟨((310,-295,670),(230,730,215),(695,-110,-370)),3,0,11⟩
/-- Rotation entry 3730 in the panel certificates modulo 53. -/
noncomputable def e53x3730 : Entry := ⟨((-170,-505,-590),(-730,310,-55),(-265,-530,530)),3,0,12⟩
/-- Rotation entry 3731 in the panel certificates modulo 53. -/
noncomputable def e53x3731 : Entry := ⟨((530,-530,-265),(-310,55,-730),(-505,-590,170)),3,0,15⟩
/-- Rotation entry 3732 in the panel certificates modulo 53. -/
noncomputable def e53x3732 : Entry := ⟨((230,-455,-610),(665,430,-70),(-370,490,-505)),3,0,18⟩
/-- Rotation entry 3733 in the panel certificates modulo 53. -/
noncomputable def e53x3733 : Entry := ⟨((490,-370,505),(-455,230,610),(430,665,70)),3,0,26⟩
/-- Rotation entry 3734 in the panel certificates modulo 53. -/
noncomputable def e53x3734 : Entry := ⟨((670,-310,295),(-215,230,730),(370,695,-110)),3,0,27⟩
/-- Rotation entry 3735 in the panel certificates modulo 53. -/
noncomputable def e53x3735 : Entry := ⟨((650,-455,50),(350,550,455),(-295,-350,650)),3,0,28⟩
/-- Rotation entry 3736 in the panel certificates modulo 53. -/
noncomputable def e53x3736 : Entry := ⟨((-405,-420,540),(540,189,552),(420,-648,-189)),0,5,32⟩
/-- Rotation entry 3737 in the panel certificates modulo 53. -/
noncomputable def e53x3737 : Entry := ⟨((-180,-660,-405),(120,387,-684),(-765,216,-12)),0,5,49⟩
/-- Rotation entry 3738 in the panel certificates modulo 53. -/
noncomputable def e53x3738 : Entry := ⟨((530,265,530),(530,106,-583),(265,-742,106)),3,6,0⟩
/-- Rotation entry 3739 in the panel certificates modulo 53. -/
noncomputable def e53x3739 : Entry := ⟨((-180,120,-765),(-720,-315,120),(285,-720,-180)),0,0,12⟩
/-- Rotation entry 3740 in the panel certificates modulo 53. -/
noncomputable def e53x3740 : Entry := ⟨((120,180,-765),(-720,-285,-180),(315,-720,-120)),0,0,13⟩
/-- Rotation entry 3741 in the panel certificates modulo 53. -/
noncomputable def e53x3741 : Entry := ⟨((120,315,-720),(-765,-120,-180),(180,-720,-285)),0,0,26⟩
/-- Rotation entry 3742 in the panel certificates modulo 53. -/
noncomputable def e53x3742 : Entry := ⟨((770,190,-55),(-185,770,70),(-70,55,-790)),3,0,32⟩
/-- Rotation entry 3743 in the panel certificates modulo 53. -/
noncomputable def e53x3743 : Entry := ⟨((-295,-110,-730),(-310,-695,230),(670,-370,-215)),3,0,49⟩
/-- Rotation entry 3744 in the panel certificates modulo 53. -/
noncomputable def e53x3744 : Entry := ⟨((180,-765,120),(-660,-216,-387),(405,-12,-684)),0,6,7⟩
/-- Rotation entry 3745 in the panel certificates modulo 53. -/
noncomputable def e53x3745 : Entry := ⟨((315,-504,-528),(-720,-120,-315),(-120,-603,504)),0,6,8⟩
/-- Rotation entry 3746 in the panel certificates modulo 53. -/
noncomputable def e53x3746 : Entry := ⟨((-315,-504,-528),(-720,120,315),(120,-603,504)),0,6,9⟩
/-- Rotation entry 3747 in the panel certificates modulo 53. -/
noncomputable def e53x3747 : Entry := ⟨((720,180,285),(180,363,-684),(285,-684,-288)),0,6,15⟩
/-- Rotation entry 3748 in the panel certificates modulo 53. -/
noncomputable def e53x3748 : Entry := ⟨((765,72,204),(180,204,-747),(120,-765,-180)),0,6,16⟩
/-- Rotation entry 3749 in the panel certificates modulo 53. -/
noncomputable def e53x3749 : Entry := ⟨((180,-768,99),(405,180,660),(-660,-99,432)),0,6,40⟩
/-- Rotation entry 3750 in the panel certificates modulo 53. -/
noncomputable def e53x3750 : Entry := ⟨((-180,-660,405),(120,387,684),(765,-216,-12)),0,6,46⟩
/-- Rotation entry 3751 in the panel certificates modulo 53. -/
noncomputable def e53x3751 : Entry := ⟨((420,-189,-648),(540,552,189),(-405,540,-420)),0,6,53⟩
/-- Rotation entry 3752 in the panel certificates modulo 53. -/
noncomputable def e53x3752 : Entry := ⟨((-265,-530,530),(-170,590,505),(730,-55,310)),3,0,7⟩
/-- Rotation entry 3753 in the panel certificates modulo 53. -/
noncomputable def e53x3753 : Entry := ⟨((610,-502,-89),(70,-55,790),(505,614,-2)),3,6,32⟩
/-- Rotation entry 3754 in the panel certificates modulo 53. -/
noncomputable def e53x3754 : Entry := ⟨((-180,285,-720),(-765,-180,120),(120,-720,-315)),0,0,27⟩
/-- Rotation entry 3755 in the panel certificates modulo 53. -/
noncomputable def e53x3755 : Entry := ⟨((-70,55,-790),(-185,770,70),(770,190,-55)),3,0,32⟩
/-- Rotation entry 3756 in the panel certificates modulo 53. -/
noncomputable def e53x3756 : Entry := ⟨((70,185,-770),(-790,70,-55),(-55,-770,-190)),3,0,47⟩
/-- Rotation entry 3757 in the panel certificates modulo 53. -/
noncomputable def e53x3757 : Entry := ⟨((720,120,-315),(336,-315,648),(-27,-720,-336)),0,2,7⟩
/-- Rotation entry 3758 in the panel certificates modulo 53. -/
noncomputable def e53x3758 : Entry := ⟨((468,-555,324),(-285,180,720),(576,540,93)),0,2,10⟩
/-- Rotation entry 3759 in the panel certificates modulo 53. -/
noncomputable def e53x3759 : Entry := ⟨((-288,-285,-684),(-684,-180,363),(-285,720,-180)),0,2,11⟩
/-- Rotation entry 3760 in the panel certificates modulo 53. -/
noncomputable def e53x3760 : Entry := ⟨((720,180,285),(-93,-540,576),(324,-555,-468)),0,2,15⟩
/-- Rotation entry 3761 in the panel certificates modulo 53. -/
noncomputable def e53x3761 : Entry := ⟨((-336,-720,27),(-648,315,336),(315,-120,720)),0,2,16⟩
/-- Rotation entry 3762 in the panel certificates modulo 53. -/
noncomputable def e53x3762 : Entry := ⟨((-72,-540,579),(180,555,540),(771,-180,-72)),0,2,53⟩
/-- Rotation entry 3763 in the panel certificates modulo 53. -/
noncomputable def e53x3763 : Entry := ⟨((285,-180,-720),(720,-120,315),(180,765,-120)),0,0,10⟩
/-- Rotation entry 3764 in the panel certificates modulo 53. -/
noncomputable def e53x3764 : Entry := ⟨((-720,-180,-285),(-93,-540,576),(324,-555,-468)),0,2,15⟩
/-- Rotation entry 3765 in the panel certificates modulo 53. -/
noncomputable def e53x3765 : Entry := ⟨((518,295,-526),(50,670,425),(601,-310,418)),3,2,40⟩
/-- Rotation entry 3766 in the panel certificates modulo 53. -/
noncomputable def e53x3766 : Entry := ⟨((-120,-180,-765),(-720,-285,180),(-315,720,-120)),0,0,14⟩
/-- Rotation entry 3767 in the panel certificates modulo 53. -/
noncomputable def e53x3767 : Entry := ⟨((55,-790,70),(-770,-70,-185),(-190,55,770)),3,0,35⟩
/-- Rotation entry 3768 in the panel certificates modulo 53. -/
noncomputable def e53x3768 : Entry := ⟨((110,295,-730),(-370,670,215),(-695,-310,-230)),3,0,53⟩
/-- Rotation entry 3769 in the panel certificates modulo 53. -/
noncomputable def e53x3769 : Entry := ⟨((-288,285,-684),(285,720,180),(684,-180,-363)),0,2,5⟩
/-- Rotation entry 3770 in the panel certificates modulo 53. -/
noncomputable def e53x3770 : Entry := ⟨((99,180,-768),(-432,660,99),(660,405,180)),0,2,54⟩
/-- Rotation entry 3771 in the panel certificates modulo 53. -/
noncomputable def e53x3771 : Entry := ⟨((26,-650,-457),(793,50,-26),(-50,455,-650)),3,2,14⟩
/-- Rotation entry 3772 in the panel certificates modulo 53. -/
noncomputable def e53x3772 : Entry := ⟨((530,-530,265),(265,530,530),(530,265,-530)),4,0,0⟩
/-- Rotation entry 3773 in the panel certificates modulo 53. -/
noncomputable def e53x3773 : Entry := ⟨((-55,310,-730),(-530,530,265),(-590,-505,-170)),3,0,24⟩
/-- Rotation entry 3774 in the panel certificates modulo 53. -/
noncomputable def e53x3774 : Entry := ⟨((0,-795,0),(-741,0,-288),(288,0,-741)),0,2,3⟩
/-- Rotation entry 3775 in the panel certificates modulo 53. -/
noncomputable def e53x3775 : Entry := ⟨((-324,-555,468),(-720,180,-285),(93,-540,-576)),0,2,17⟩
/-- Rotation entry 3776 in the panel certificates modulo 53. -/
noncomputable def e53x3776 : Entry := ⟨((768,180,99),(-99,660,-432),(180,-405,-660)),0,2,50⟩
/-- Rotation entry 3777 in the panel certificates modulo 53. -/
noncomputable def e53x3777 : Entry := ⟨((-310,-670,-295),(230,215,-730),(-695,370,-110)),1,0,7⟩
/-- Rotation entry 3778 in the panel certificates modulo 53. -/
noncomputable def e53x3778 : Entry := ⟨((-55,-310,-730),(-590,505,-170),(-530,-530,265)),1,0,26⟩
/-- Rotation entry 3779 in the panel certificates modulo 53. -/
noncomputable def e53x3779 : Entry := ⟨((-610,-505,-70),(230,-370,665),(455,-490,-430)),1,0,32⟩
/-- Rotation entry 3780 in the panel certificates modulo 53. -/
noncomputable def e53x3780 : Entry := ⟨((-315,-120,-720),(-648,-315,336),(336,-720,-27)),0,2,18⟩
/-- Rotation entry 3781 in the panel certificates modulo 53. -/
noncomputable def e53x3781 : Entry := ⟨((-720,-180,-285),(180,363,-684),(285,-684,-288)),0,6,15⟩
/-- Rotation entry 3782 in the panel certificates modulo 53. -/
noncomputable def e53x3782 : Entry := ⟨((765,204,-72),(-120,180,-765),(180,-747,-204)),0,6,20⟩
/-- Rotation entry 3783 in the panel certificates modulo 53. -/
noncomputable def e53x3783 : Entry := ⟨((-574,-505,218),(482,-310,551),(265,-530,-530)),1,2,9⟩
/-- Rotation entry 3784 in the panel certificates modulo 53. -/
noncomputable def e53x3784 : Entry := ⟨((550,-455,-350),(154,-350,697),(553,550,154)),1,2,11⟩
/-- Rotation entry 3785 in the panel certificates modulo 53. -/
noncomputable def e53x3785 : Entry := ⟨((-295,-670,-310),(-518,-50,601),(526,-425,418)),1,2,15⟩
/-- Rotation entry 3786 in the panel certificates modulo 53. -/
noncomputable def e53x3786 : Entry := ⟨((455,-650,50),(550,350,-455),(-350,-295,-650)),3,0,10⟩
/-- Rotation entry 3787 in the panel certificates modulo 53. -/
noncomputable def e53x3787 : Entry := ⟨((315,-720,120),(504,120,-603),(528,315,504)),0,2,14⟩
/-- Rotation entry 3788 in the panel certificates modulo 53. -/
noncomputable def e53x3788 : Entry := ⟨((170,-265,-730),(-505,530,-310),(590,530,-55)),1,0,3⟩
/-- Rotation entry 3789 in the panel certificates modulo 53. -/
noncomputable def e53x3789 : Entry := ⟨((-185,-770,70),(-770,190,55),(70,55,790)),1,0,54⟩
/-- Rotation entry 3790 in the panel certificates modulo 53. -/
noncomputable def e53x3790 : Entry := ⟨((-455,-490,430),(610,-505,70),(-230,-370,-665)),3,0,54⟩
/-- Rotation entry 3791 in the panel certificates modulo 53. -/
noncomputable def e53x3791 : Entry := ⟨((660,-405,180),(99,-180,-768),(-432,-660,99)),0,2,32⟩
/-- Rotation entry 3792 in the panel certificates modulo 53. -/
noncomputable def e53x3792 : Entry := ⟨((-120,-765,180),(765,-72,204),(180,-204,-747)),0,5,18⟩
/-- Rotation entry 3793 in the panel certificates modulo 53. -/
noncomputable def e53x3793 : Entry := ⟨((720,-324,93),(180,555,540),(-285,-468,576)),0,5,53⟩
/-- Rotation entry 3794 in the panel certificates modulo 53. -/
noncomputable def e53x3794 : Entry := ⟨((180,-285,-720),(540,576,-93),(-555,468,-324)),0,6,28⟩
/-- Rotation entry 3795 in the panel certificates modulo 53. -/
noncomputable def e53x3795 : Entry := ⟨((230,215,-730),(695,-370,110),(-310,-670,-295)),1,0,7⟩
/-- Rotation entry 3796 in the panel certificates modulo 53. -/
noncomputable def e53x3796 : Entry := ⟨((742,-265,106),(169,170,-758),(-230,-730,-215)),3,2,11⟩
/-- Rotation entry 3797 in the panel certificates modulo 53. -/
noncomputable def e53x3797 : Entry := ⟨((50,170,-775),(425,650,170),(670,-425,-50)),1,0,44⟩
/-- Rotation entry 3798 in the panel certificates modulo 53. -/
noncomputable def e53x3798 : Entry := ⟨((670,-50,-425),(-425,-170,-650),(50,-775,170)),1,0,50⟩
/-- Rotation entry 3799 in the panel certificates modulo 53. -/
noncomputable def e53x3799 : Entry := ⟨((650,-391,-238),(170,590,-505),(425,362,566)),1,5,9⟩
/-- Rotation entry 3800 in the panel certificates modulo 53. -/
noncomputable def e53x3800 : Entry := ⟨((-650,-455,-50),(350,-550,455),(295,-350,-650)),1,0,22⟩
/-- Rotation entry 3801 in the panel certificates modulo 53. -/
noncomputable def e53x3801 : Entry := ⟨((27,-720,336),(720,-120,-315),(336,315,648)),0,2,9⟩
/-- Rotation entry 3802 in the panel certificates modulo 53. -/
noncomputable def e53x3802 : Entry := ⟨((120,-387,684),(765,216,-12),(180,-660,-405)),0,5,44⟩
/-- Rotation entry 3803 in the panel certificates modulo 53. -/
noncomputable def e53x3803 : Entry := ⟨((-720,-120,315),(285,180,720),(180,-765,120)),0,0,7⟩
/-- Rotation entry 3804 in the panel certificates modulo 53. -/
noncomputable def e53x3804 : Entry := ⟨((-530,-530,265),(-530,265,-530),(-265,530,530)),1,0,0⟩
/-- Rotation entry 3805 in the panel certificates modulo 53. -/
noncomputable def e53x3805 : Entry := ⟨((170,-505,590),(-730,-310,-55),(265,-530,-530)),1,0,6⟩
/-- Rotation entry 3806 in the panel certificates modulo 53. -/
noncomputable def e53x3806 : Entry := ⟨((-730,-55,-310),(-265,530,530),(-170,-590,505)),1,0,9⟩
/-- Rotation entry 3807 in the panel certificates modulo 53. -/
noncomputable def e53x3807 : Entry := ⟨((-265,-730,170),(-530,55,-590),(-530,310,505)),1,0,29⟩
/-- Rotation entry 3808 in the panel certificates modulo 53. -/
noncomputable def e53x3808 : Entry := ⟨((425,-670,50),(-170,-50,775),(-650,-425,-170)),1,0,52⟩
/-- Rotation entry 3809 in the panel certificates modulo 53. -/
noncomputable def e53x3809 : Entry := ⟨((-490,-370,-505),(-430,665,-70),(455,230,-610)),1,0,24⟩
/-- Rotation entry 3810 in the panel certificates modulo 53. -/
noncomputable def e53x3810 : Entry := ⟨((-610,-505,-70),(230,-370,665),(-455,490,430)),1,0,32⟩
/-- Rotation entry 3811 in the panel certificates modulo 53. -/
noncomputable def e53x3811 : Entry := ⟨((-420,-405,-540),(675,-252,-336),(0,636,-477)),0,5,39⟩
/-- Rotation entry 3812 in the panel certificates modulo 53. -/
noncomputable def e53x3812 : Entry := ⟨((530,-106,-583),(505,490,370),(310,-617,394)),1,5,10⟩
/-- Rotation entry 3813 in the panel certificates modulo 53. -/
noncomputable def e53x3813 : Entry := ⟨((-550,-574,-7),(-455,430,490),(350,-343,626)),1,5,53⟩
/-- Rotation entry 3814 in the panel certificates modulo 53. -/
noncomputable def e53x3814 : Entry := ⟨((530,-310,-505),(530,-55,590),(-265,-730,170)),1,0,29⟩
/-- Rotation entry 3815 in the panel certificates modulo 53. -/
noncomputable def e53x3815 : Entry := ⟨((-455,-230,610),(430,-665,70),(-490,-370,-505)),1,0,24⟩
/-- Rotation entry 3816 in the panel certificates modulo 53. -/
noncomputable def e53x3816 : Entry := ⟨((583,-530,-106),(106,265,-742),(-530,-530,-265)),2,2,0⟩
/-- Rotation entry 3817 in the panel certificates modulo 53. -/
noncomputable def e53x3817 : Entry := ⟨((55,-530,590),(-310,530,505),(-730,-265,-170)),2,0,3⟩
/-- Rotation entry 3818 in the panel certificates modulo 53. -/
noncomputable def e53x3818 : Entry := ⟨((-650,-350,-295),(-455,550,350),(-50,-455,650)),2,0,19⟩
/-- Rotation entry 3819 in the panel certificates modulo 53. -/
noncomputable def e53x3819 : Entry := ⟨((-370,110,-695),(-215,730,230),(-670,-295,310)),2,0,24⟩
/-- Rotation entry 3820 in the panel certificates modulo 53. -/
noncomputable def e53x3820 : Entry := ⟨((-70,-505,610),(430,490,455),(665,-370,-230)),2,0,50⟩
/-- Rotation entry 3821 in the panel certificates modulo 53. -/
noncomputable def e53x3821 : Entry := ⟨((-765,216,-12),(120,387,-684),(-180,-660,-405)),0,5,49⟩
/-- Rotation entry 3822 in the panel certificates modulo 53. -/
noncomputable def e53x3822 : Entry := ⟨((-285,-576,-468),(720,-93,-324),(-180,540,-555)),0,5,54⟩
/-- Rotation entry 3823 in the panel certificates modulo 53. -/
noncomputable def e53x3823 : Entry := ⟨((350,-295,-650),(455,650,-50),(-550,350,-455)),2,0,7⟩
/-- Rotation entry 3824 in the panel certificates modulo 53. -/
noncomputable def e53x3824 : Entry := ⟨((-70,-430,-665),(610,-455,230),(505,490,-370)),2,0,9⟩
/-- Rotation entry 3825 in the panel certificates modulo 53. -/
noncomputable def e53x3825 : Entry := ⟨((-505,-610,70),(370,-230,665),(490,-455,-430)),2,0,39⟩
/-- Rotation entry 3826 in the panel certificates modulo 53. -/
noncomputable def e53x3826 : Entry := ⟨((310,-695,230),(295,-110,-730),(-670,-370,-215)),2,0,44⟩
/-- Rotation entry 3827 in the panel certificates modulo 53. -/
noncomputable def e53x3827 : Entry := ⟨((-405,-636,252),(-540,477,336),(420,0,675)),0,5,3⟩
/-- Rotation entry 3828 in the panel certificates modulo 53. -/
noncomputable def e53x3828 : Entry := ⟨((405,-684,-12),(660,387,216),(-180,-120,765)),0,5,5⟩
/-- Rotation entry 3829 in the panel certificates modulo 53. -/
noncomputable def e53x3829 : Entry := ⟨((0,-741,-288),(-795,0,0),(0,-288,741)),0,5,30⟩
/-- Rotation entry 3830 in the panel certificates modulo 53. -/
noncomputable def e53x3830 : Entry := ⟨((550,154,-553),(455,350,550),(350,-697,154)),2,5,17⟩
/-- Rotation entry 3831 in the panel certificates modulo 53. -/
noncomputable def e53x3831 : Entry := ⟨((265,-530,530),(-170,505,590),(-730,-310,55)),2,0,5⟩
/-- Rotation entry 3832 in the panel certificates modulo 53. -/
noncomputable def e53x3832 : Entry := ⟨((530,-505,310),(530,590,55),(265,-170,-730)),2,0,29⟩
/-- Rotation entry 3833 in the panel certificates modulo 53. -/
noncomputable def e53x3833 : Entry := ⟨((-370,89,-698),(-230,730,215),(665,302,-314)),2,5,6⟩
/-- Rotation entry 3834 in the panel certificates modulo 53. -/
noncomputable def e53x3834 : Entry := ⟨((-765,72,-204),(180,-204,-747),(-120,-765,180)),0,5,18⟩
/-- Rotation entry 3835 in the panel certificates modulo 53. -/
noncomputable def e53x3835 : Entry := ⟨((-180,-747,204),(765,-204,-72),(120,180,765)),0,5,14⟩
/-- Rotation entry 3836 in the panel certificates modulo 53. -/
noncomputable def e53x3836 : Entry := ⟨((120,-180,765),(720,-285,-180),(-315,-720,-120)),0,0,20⟩
/-- Rotation entry 3837 in the panel certificates modulo 53. -/
noncomputable def e53x3837 : Entry := ⟨((120,-315,720),(765,-120,-180),(-180,-720,-285)),0,0,23⟩
/-- Rotation entry 3838 in the panel certificates modulo 53. -/
noncomputable def e53x3838 : Entry := ⟨((-55,-730,310),(530,-265,-530),(590,170,505)),2,0,27⟩
/-- Rotation entry 3839 in the panel certificates modulo 53. -/
noncomputable def e53x3839 : Entry := ⟨((-425,-170,650),(-50,775,170),(-670,50,-425)),2,0,48⟩
/-- Rotation entry 3840 in the panel certificates modulo 53. -/
noncomputable def e53x3840 : Entry := ⟨((315,-120,-720),(-528,504,-315),(-504,-603,-120)),0,4,15⟩
/-- Rotation entry 3841 in the panel certificates modulo 53. -/
noncomputable def e53x3841 : Entry := ⟨((180,-540,555),(771,72,-180),(-72,-579,-540)),0,4,54⟩
/-- Rotation entry 3842 in the panel certificates modulo 53. -/
noncomputable def e53x3842 : Entry := ⟨((-350,-650,-295),(-550,455,-350),(-455,-50,650)),2,0,12⟩
/-- Rotation entry 3843 in the panel certificates modulo 53. -/
noncomputable def e53x3843 : Entry := ⟨((-660,-405,-180),(-387,684,-120),(-216,12,765)),0,1,54⟩
/-- Rotation entry 3844 in the panel certificates modulo 53. -/
noncomputable def e53x3844 : Entry := ⟨((-684,288,285),(180,-285,720),(-363,-684,-180)),0,1,27⟩
/-- Rotation entry 3845 in the panel certificates modulo 53. -/
noncomputable def e53x3845 : Entry := ⟨((-72,-204,-765),(765,180,-120),(-204,747,-180)),0,4,27⟩
/-- Rotation entry 3846 in the panel certificates modulo 53. -/
noncomputable def e53x3846 : Entry := ⟨((505,-170,590),(-530,265,530),(310,730,-55)),2,0,13⟩
/-- Rotation entry 3847 in the panel certificates modulo 53. -/
noncomputable def e53x3847 : Entry := ⟨((-215,730,230),(-370,110,-695),(670,295,-310)),2,0,24⟩
/-- Rotation entry 3848 in the panel certificates modulo 53. -/
noncomputable def e53x3848 : Entry := ⟨((315,720,120),(-504,120,603),(-528,315,-504)),0,2,20⟩
/-- Rotation entry 3849 in the panel certificates modulo 53. -/
noncomputable def e53x3849 : Entry := ⟨((-72,540,579),(-771,-180,72),(-180,555,-540)),0,2,33⟩
/-- Rotation entry 3850 in the panel certificates modulo 53. -/
noncomputable def e53x3850 : Entry := ⟨((720,315,120),(120,-504,603),(315,-528,-504)),0,5,11⟩
/-- Rotation entry 3851 in the panel certificates modulo 53. -/
noncomputable def e53x3851 : Entry := ⟨((180,768,99),(-405,180,-660),(660,-99,-432)),0,5,35⟩
/-- Rotation entry 3852 in the panel certificates modulo 53. -/
noncomputable def e53x3852 : Entry := ⟨((540,-72,579),(-180,-771,72),(555,-180,-540)),0,5,47⟩
/-- Rotation entry 3853 in the panel certificates modulo 53. -/
noncomputable def e53x3853 : Entry := ⟨((601,310,418),(518,-295,-526),(-50,670,-425)),1,2,35⟩
/-- Rotation entry 3854 in the panel certificates modulo 53. -/
noncomputable def e53x3854 : Entry := ⟨((295,-518,526),(670,-50,-425),(310,601,418)),1,5,50⟩
/-- Rotation entry 3855 in the panel certificates modulo 53. -/
noncomputable def e53x3855 : Entry := ⟨((-359,310,638),(-610,230,-455),(362,695,-134)),2,2,11⟩
/-- Rotation entry 3856 in the panel certificates modulo 53. -/
noncomputable def e53x3856 : Entry := ⟨((310,-359,638),(230,-610,-455),(695,362,-134)),2,5,20⟩
/-- Rotation entry 3857 in the panel certificates modulo 53. -/
noncomputable def e53x3857 : Entry := ⟨((265,530,-530),(-530,-265,-530),(530,-530,-265)),3,0,0⟩
/-- Rotation entry 3858 in the panel certificates modulo 53. -/
noncomputable def e53x3858 : Entry := ⟨((315,120,-720),(720,-180,285),(120,765,180)),0,0,17⟩
/-- Rotation entry 3859 in the panel certificates modulo 53. -/
noncomputable def e53x3859 : Entry := ⟨((180,720,-285),(-765,120,-180),(120,-315,-720)),0,0,24⟩
/-- Rotation entry 3860 in the panel certificates modulo 53. -/
noncomputable def e53x3860 : Entry := ⟨((-70,-430,-665),(-505,-490,370),(-610,455,-230)),2,0,9⟩
/-- Rotation entry 3861 in the panel certificates modulo 53. -/
noncomputable def e53x3861 : Entry := ⟨((590,-505,-170),(-55,-310,730),(530,530,265)),2,0,25⟩
/-- Rotation entry 3862 in the panel certificates modulo 53. -/
noncomputable def e53x3862 : Entry := ⟨((-295,-730,-110),(310,-230,695),(670,-215,-370)),2,0,43⟩
/-- Rotation entry 3863 in the panel certificates modulo 53. -/
noncomputable def e53x3863 : Entry := ⟨((-50,-170,-775),(-670,425,-50),(-425,-650,170)),2,0,47⟩
/-- Rotation entry 3864 in the panel certificates modulo 53. -/
noncomputable def e53x3864 : Entry := ⟨((170,-775,-50),(-425,-50,-670),(650,170,-425)),2,0,54⟩
/-- Rotation entry 3865 in the panel certificates modulo 53. -/
noncomputable def e53x3865 : Entry := ⟨((-420,0,-675),(-405,636,252),(-540,-477,336)),0,6,3⟩
/-- Rotation entry 3866 in the panel certificates modulo 53. -/
noncomputable def e53x3866 : Entry := ⟨((180,-120,-765),(405,684,-12),(-660,387,-216)),0,6,11⟩
/-- Rotation entry 3867 in the panel certificates modulo 53. -/
noncomputable def e53x3867 : Entry := ⟨((180,363,-684),(720,180,285),(-285,684,288)),0,6,15⟩
/-- Rotation entry 3868 in the panel certificates modulo 53. -/
noncomputable def e53x3868 : Entry := ⟨((795,0,0),(0,792,69),(0,69,-792)),0,6,30⟩
/-- Rotation entry 3869 in the panel certificates modulo 53. -/
noncomputable def e53x3869 : Entry := ⟨((765,-12,216),(-120,-684,387),(180,-405,-660)),0,6,50⟩
/-- Rotation entry 3870 in the panel certificates modulo 53. -/
noncomputable def e53x3870 : Entry := ⟨((295,-722,-154),(110,-121,778),(730,310,-55)),2,6,5⟩
/-- Rotation entry 3871 in the panel certificates modulo 53. -/
noncomputable def e53x3871 : Entry := ⟨((-695,-110,-370),(230,-730,-215),(310,295,-670)),2,0,6⟩
/-- Rotation entry 3872 in the panel certificates modulo 53. -/
noncomputable def e53x3872 : Entry := ⟨((370,505,-490),(-665,70,-430),(230,-610,-455)),2,0,20⟩
/-- Rotation entry 3873 in the panel certificates modulo 53. -/
noncomputable def e53x3873 : Entry := ⟨((-55,-790,70),(770,-70,-185),(-190,-55,-770)),2,0,34⟩
/-- Rotation entry 3874 in the panel certificates modulo 53. -/
noncomputable def e53x3874 : Entry := ⟨((70,55,-790),(770,-190,55),(185,770,70)),2,0,37⟩
/-- Rotation entry 3875 in the panel certificates modulo 53. -/
noncomputable def e53x3875 : Entry := ⟨((650,170,-425),(-170,775,50),(-425,-50,-670)),2,0,54⟩
/-- Rotation entry 3876 in the panel certificates modulo 53. -/
noncomputable def e53x3876 : Entry := ⟨((-55,-530,-590),(-730,265,-170),(-310,-530,505)),4,0,3⟩
/-- Rotation entry 3877 in the panel certificates modulo 53. -/
noncomputable def e53x3877 : Entry := ⟨((455,-50,-650),(550,455,350),(350,-650,295)),4,0,6⟩
/-- Rotation entry 3878 in the panel certificates modulo 53. -/
noncomputable def e53x3878 : Entry := ⟨((50,-650,-455),(455,-350,550),(650,295,-350)),4,0,15⟩
/-- Rotation entry 3879 in the panel certificates modulo 53. -/
noncomputable def e53x3879 : Entry := ⟨((265,170,-730),(-530,590,-55),(-530,-505,-310)),4,0,30⟩
/-- Rotation entry 3880 in the panel certificates modulo 53. -/
noncomputable def e53x3880 : Entry := ⟨((610,-505,-70),(230,370,-665),(-455,-490,-430)),4,0,37⟩
/-- Rotation entry 3881 in the panel certificates modulo 53. -/
noncomputable def e53x3881 : Entry := ⟨((170,-650,-425),(50,-425,670),(-775,-170,-50)),4,0,39⟩
/-- Rotation entry 3882 in the panel certificates modulo 53. -/
noncomputable def e53x3882 : Entry := ⟨((-55,190,-770),(-790,55,70),(-70,-770,-185)),4,0,50⟩
/-- Rotation entry 3883 in the panel certificates modulo 53. -/
noncomputable def e53x3883 : Entry := ⟨((370,215,-670),(110,730,295),(-695,230,-310)),4,0,54⟩
/-- Rotation entry 3884 in the panel certificates modulo 53. -/
noncomputable def e53x3884 : Entry := ⟨((-120,180,-765),(765,204,-72),(-180,747,204)),0,6,20⟩
/-- Rotation entry 3885 in the panel certificates modulo 53. -/
noncomputable def e53x3885 : Entry := ⟨((-180,-285,-720),(-555,-468,324),(-540,576,-93)),0,6,21⟩
/-- Rotation entry 3886 in the panel certificates modulo 53. -/
noncomputable def e53x3886 : Entry := ⟨((-720,-324,-93),(180,-555,540),(285,-468,-576)),0,6,33⟩
/-- Rotation entry 3887 in the panel certificates modulo 53. -/
noncomputable def e53x3887 : Entry := ⟨((-420,-540,-405),(-675,336,252),(0,477,-636)),0,6,34⟩
/-- Rotation entry 3888 in the panel certificates modulo 53. -/
noncomputable def e53x3888 : Entry := ⟨((-765,-216,-12),(180,-660,405),(120,-387,-684)),0,6,47⟩
/-- Rotation entry 3889 in the panel certificates modulo 53. -/
noncomputable def e53x3889 : Entry := ⟨((180,-405,-660),(765,-12,216),(120,684,-387)),0,6,50⟩
/-- Rotation entry 3890 in the panel certificates modulo 53. -/
noncomputable def e53x3890 : Entry := ⟨((-530,-583,-106),(-505,370,490),(-310,394,-617)),4,6,5⟩
/-- Rotation entry 3891 in the panel certificates modulo 53. -/
noncomputable def e53x3891 : Entry := ⟨((110,-370,-695),(-730,215,-230),(-295,-670,310)),2,0,16⟩
/-- Rotation entry 3892 in the panel certificates modulo 53. -/
noncomputable def e53x3892 : Entry := ⟨((230,-310,-695),(-215,670,-370),(-730,-295,-110)),2,0,40⟩
/-- Rotation entry 3893 in the panel certificates modulo 53. -/
noncomputable def e53x3893 : Entry := ⟨((-660,99,-432),(180,768,-99),(405,-180,-660)),0,6,41⟩
/-- Rotation entry 3894 in the panel certificates modulo 53. -/
noncomputable def e53x3894 : Entry := ⟨((-530,-583,-106),(-265,106,742),(530,-530,265)),4,6,0⟩
/-- Rotation entry 3895 in the panel certificates modulo 53. -/
noncomputable def e53x3895 : Entry := ⟨((-285,576,-468),(-720,-93,324),(-180,-540,-555)),0,6,32⟩
/-- Rotation entry 3896 in the panel certificates modulo 53. -/
noncomputable def e53x3896 : Entry := ⟨((-265,-742,106),(-530,265,530),(530,-106,583)),2,6,0⟩
/-- Rotation entry 3897 in the panel certificates modulo 53. -/
noncomputable def e53x3897 : Entry := ⟨((-430,-70,-665),(-490,-505,370),(455,-610,-230)),2,0,28⟩
/-- Rotation entry 3898 in the panel certificates modulo 53. -/
noncomputable def e53x3898 : Entry := ⟨((-775,170,-50),(-50,-425,-670),(170,650,-425)),2,0,31⟩
/-- Rotation entry 3899 in the panel certificates modulo 53. -/
noncomputable def e53x3899 : Entry := ⟨((-170,-50,-775),(425,-670,-50),(-650,-425,170)),2,0,33⟩
/-- Rotation entry 3900 in the panel certificates modulo 53. -/
noncomputable def e53x3900 : Entry := ⟨((-190,770,55),(-55,-70,790),(-770,-185,-70)),2,0,42⟩
/-- Rotation entry 3901 in the panel certificates modulo 53. -/
noncomputable def e53x3901 : Entry := ⟨((69,0,-792),(792,0,69),(0,795,0)),0,3,3⟩
/-- Rotation entry 3902 in the panel certificates modulo 53. -/
noncomputable def e53x3902 : Entry := ⟨((-120,180,-765),(684,405,-12),(387,-660,-216)),0,3,20⟩
/-- Rotation entry 3903 in the panel certificates modulo 53. -/
noncomputable def e53x3903 : Entry := ⟨((-12,765,216),(-684,-120,387),(-405,180,-660)),0,3,35⟩
/-- Rotation entry 3904 in the panel certificates modulo 53. -/
noncomputable def e53x3904 : Entry := ⟨((-540,420,-405),(-477,0,636),(-336,-675,-252)),0,3,50⟩
/-- Rotation entry 3905 in the panel certificates modulo 53. -/
noncomputable def e53x3905 : Entry := ⟨((-722,295,-154),(-121,110,778),(310,730,-55)),2,3,13⟩
/-- Rotation entry 3906 in the panel certificates modulo 53. -/
noncomputable def e53x3906 : Entry := ⟨((505,370,-490),(70,-665,-430),(-610,230,-455)),2,0,11⟩
/-- Rotation entry 3907 in the panel certificates modulo 53. -/
noncomputable def e53x3907 : Entry := ⟨((170,650,-425),(775,-170,50),(-50,-425,-670)),2,0,31⟩
/-- Rotation entry 3908 in the panel certificates modulo 53. -/
noncomputable def e53x3908 : Entry := ⟨((-505,-530,-310),(590,-530,-55),(170,265,-730)),3,0,3⟩
/-- Rotation entry 3909 in the panel certificates modulo 53. -/
noncomputable def e53x3909 : Entry := ⟨((-50,455,-650),(455,550,350),(-650,350,295)),3,0,14⟩
/-- Rotation entry 3910 in the panel certificates modulo 53. -/
noncomputable def e53x3910 : Entry := ⟨((-650,50,-455),(-350,455,550),(295,650,-350)),3,0,23⟩
/-- Rotation entry 3911 in the panel certificates modulo 53. -/
noncomputable def e53x3911 : Entry := ⟨((-530,-55,-590),(265,-730,-170),(-530,-310,505)),3,0,30⟩
/-- Rotation entry 3912 in the panel certificates modulo 53. -/
noncomputable def e53x3912 : Entry := ⟨((-505,610,-70),(370,230,-665),(-490,-455,-430)),3,0,42⟩
/-- Rotation entry 3913 in the panel certificates modulo 53. -/
noncomputable def e53x3913 : Entry := ⟨((-650,170,-425),(-425,50,670),(-170,-775,-50)),3,0,51⟩
/-- Rotation entry 3914 in the panel certificates modulo 53. -/
noncomputable def e53x3914 : Entry := ⟨((-285,-180,-720),(-468,-555,324),(576,-540,-93)),0,3,7⟩
/-- Rotation entry 3915 in the panel certificates modulo 53. -/
noncomputable def e53x3915 : Entry := ⟨((180,-120,-765),(204,765,-72),(747,-180,204)),0,3,11⟩
/-- Rotation entry 3916 in the panel certificates modulo 53. -/
noncomputable def e53x3916 : Entry := ⟨((-216,-765,-12),(-660,180,405),(-387,120,-684)),0,3,33⟩
/-- Rotation entry 3917 in the panel certificates modulo 53. -/
noncomputable def e53x3917 : Entry := ⟨((-540,-420,-405),(336,-675,252),(477,0,-636)),0,3,45⟩
/-- Rotation entry 3918 in the panel certificates modulo 53. -/
noncomputable def e53x3918 : Entry := ⟨((-583,-530,-106),(370,-505,490),(394,-310,-617)),3,3,13⟩
/-- Rotation entry 3919 in the panel certificates modulo 53. -/
noncomputable def e53x3919 : Entry := ⟨((-310,230,-695),(670,-215,-370),(-295,-730,-110)),2,0,43⟩
/-- Rotation entry 3920 in the panel certificates modulo 53. -/
noncomputable def e53x3920 : Entry := ⟨((99,-660,-432),(768,180,-99),(-180,405,-660)),0,3,48⟩
/-- Rotation entry 3921 in the panel certificates modulo 53. -/
noncomputable def e53x3921 : Entry := ⟨((576,-285,-468),(-93,-720,324),(-540,-180,-555)),0,3,38⟩
/-- Rotation entry 3922 in the panel certificates modulo 53. -/
noncomputable def e53x3922 : Entry := ⟨((477,-540,336),(-636,-405,252),(0,-420,-675)),0,2,30⟩
/-- Rotation entry 3923 in the panel certificates modulo 53. -/
noncomputable def e53x3923 : Entry := ⟨((765,-180,120),(-12,405,684),(216,660,-387)),0,2,22⟩
/-- Rotation entry 3924 in the panel certificates modulo 53. -/
noncomputable def e53x3924 : Entry := ⟨((583,-530,106),(-106,-265,-742),(-530,-530,265)),1,3,0⟩
/-- Rotation entry 3925 in the panel certificates modulo 53. -/
noncomputable def e53x3925 : Entry := ⟨((555,-180,540),(324,720,-93),(468,-285,-576)),0,2,44⟩
/-- Rotation entry 3926 in the panel certificates modulo 53. -/
noncomputable def e53x3926 : Entry := ⟨((363,-180,684),(684,285,-288),(-180,720,285)),0,2,26⟩
/-- Rotation entry 3927 in the panel certificates modulo 53. -/
noncomputable def e53x3927 : Entry := ⟨((555,-324,-468),(180,720,-285),(540,93,576)),0,6,24⟩
/-- Rotation entry 3928 in the panel certificates modulo 53. -/
noncomputable def e53x3928 : Entry := ⟨((120,-720,-315),(-315,-336,648),(720,-27,336)),0,6,27⟩
/-- Rotation entry 3929 in the panel certificates modulo 53. -/
noncomputable def e53x3929 : Entry := ⟨((505,614,2),(-610,502,-89),(70,-55,-790)),4,5,51⟩
/-- Rotation entry 3930 in the panel certificates modulo 53. -/
noncomputable def e53x3930 : Entry := ⟨((770,-185,70),(55,-70,-790),(-190,-770,55)),4,0,38⟩
/-- Rotation entry 3931 in the panel certificates modulo 53. -/
noncomputable def e53x3931 : Entry := ⟨((610,-70,-505),(-230,665,-370),(455,430,490)),4,0,52⟩
/-- Rotation entry 3932 in the panel certificates modulo 53. -/
noncomputable def e53x3932 : Entry := ⟨((-770,-185,70),(-55,-70,-790),(-190,770,-55)),1,0,31⟩
/-- Rotation entry 3933 in the panel certificates modulo 53. -/
noncomputable def e53x3933 : Entry := ⟨((-387,660,-216),(120,-180,-765),(684,405,12)),0,2,19⟩
/-- Rotation entry 3934 in the panel certificates modulo 53. -/
noncomputable def e53x3934 : Entry := ⟨((-455,-50,-650),(-650,-26,457),(-50,793,-26)),1,5,11⟩
/-- Rotation entry 3935 in the panel certificates modulo 53. -/
noncomputable def e53x3935 : Entry := ⟨((70,-791,-38),(430,70,-665),(-665,-38,-434)),1,5,27⟩
/-- Rotation entry 3936 in the panel certificates modulo 53. -/
noncomputable def e53x3936 : Entry := ⟨((-505,530,-310),(170,-265,-730),(-590,-530,55)),1,0,3⟩
/-- Rotation entry 3937 in the panel certificates modulo 53. -/
noncomputable def e53x3937 : Entry := ⟨((-730,-310,-55),(170,-505,590),(-265,530,530)),1,0,6⟩
/-- Rotation entry 3938 in the panel certificates modulo 53. -/
noncomputable def e53x3938 : Entry := ⟨((-650,-50,-455),(-295,650,350),(-350,-455,550)),1,0,25⟩
/-- Rotation entry 3939 in the panel certificates modulo 53. -/
noncomputable def e53x3939 : Entry := ⟨((-590,505,-170),(530,530,-265),(-55,-310,-730)),1,0,26⟩
/-- Rotation entry 3940 in the panel certificates modulo 53. -/
noncomputable def e53x3940 : Entry := ⟨((-265,-742,-106),(730,-281,142),(170,50,-775)),1,5,52⟩
/-- Rotation entry 3941 in the panel certificates modulo 53. -/
noncomputable def e53x3941 : Entry := ⟨((-310,-230,-695),(295,-730,110),(-670,-215,370)),4,0,48⟩
/-- Rotation entry 3942 in the panel certificates modulo 53. -/
noncomputable def e53x3942 : Entry := ⟨((-720,120,-315),(-336,-315,648),(-27,720,336)),0,3,10⟩
/-- Rotation entry 3943 in the panel certificates modulo 53. -/
noncomputable def e53x3943 : Entry := ⟨((-350,455,-550),(626,490,7),(343,-430,-574)),4,3,24⟩
/-- Rotation entry 3944 in the panel certificates modulo 53. -/
noncomputable def e53x3944 : Entry := ⟨((55,730,310),(530,-265,530),(-590,-170,505)),1,0,28⟩
/-- Rotation entry 3945 in the panel certificates modulo 53. -/
noncomputable def e53x3945 : Entry := ⟨((-765,-180,120),(-12,-405,-684),(216,-660,387)),0,3,27⟩
/-- Rotation entry 3946 in the panel certificates modulo 53. -/
noncomputable def e53x3946 : Entry := ⟨((-771,-180,-72),(180,-555,-540),(72,-540,579)),0,3,52⟩
/-- Rotation entry 3947 in the panel certificates modulo 53. -/
noncomputable def e53x3947 : Entry := ⟨((-405,660,180),(660,432,-99),(180,-99,768)),0,5,38⟩
/-- Rotation entry 3948 in the panel certificates modulo 53. -/
noncomputable def e53x3948 : Entry := ⟨((741,0,288),(0,-795,0),(-288,0,741)),0,2,3⟩
/-- Rotation entry 3949 in the panel certificates modulo 53. -/
noncomputable def e53x3949 : Entry := ⟨((-432,660,99),(99,180,-768),(-660,-405,-180)),0,2,54⟩
/-- Rotation entry 3950 in the panel certificates modulo 53. -/
noncomputable def e53x3950 : Entry := ⟨((-540,420,405),(-477,0,-636),(336,675,-252)),0,2,48⟩
/-- Rotation entry 3951 in the panel certificates modulo 53. -/
noncomputable def e53x3951 : Entry := ⟨((614,505,2),(502,-610,-89),(-55,70,-790)),3,2,39⟩
/-- Rotation entry 3952 in the panel certificates modulo 53. -/
noncomputable def e53x3952 : Entry := ⟨((660,180,405),(-180,-555,540),(-405,540,420)),0,0,36⟩
/-- Rotation entry 3953 in the panel certificates modulo 53. -/
noncomputable def e53x3953 : Entry := ⟨((70,790,55),(-185,70,-770),(770,-55,-190)),1,0,36⟩
/-- Rotation entry 3954 in the panel certificates modulo 53. -/
noncomputable def e53x3954 : Entry := ⟨((-70,610,-505),(665,-230,-370),(430,455,490)),3,0,44⟩
/-- Rotation entry 3955 in the panel certificates modulo 53. -/
noncomputable def e53x3955 : Entry := ⟨((-185,-770,70),(-70,-55,-790),(770,-190,-55)),1,0,54⟩
/-- Rotation entry 3956 in the panel certificates modulo 53. -/
noncomputable def e53x3956 : Entry := ⟨((-50,-455,-650),(-26,-650,457),(793,-50,-26)),1,2,20⟩
/-- Rotation entry 3957 in the panel certificates modulo 53. -/
noncomputable def e53x3957 : Entry := ⟨((-230,-310,-695),(-730,295,110),(-215,-670,370)),3,0,41⟩
/-- Rotation entry 3958 in the panel certificates modulo 53. -/
noncomputable def e53x3958 : Entry := ⟨((684,-180,-363),(288,-285,684),(285,720,180)),0,2,5⟩
/-- Rotation entry 3959 in the panel certificates modulo 53. -/
noncomputable def e53x3959 : Entry := ⟨((-468,-555,-324),(-285,-180,720),(576,-540,93)),0,2,8⟩
/-- Rotation entry 3960 in the panel certificates modulo 53. -/
noncomputable def e53x3960 : Entry := ⟨((504,315,-528),(603,-120,504),(120,-720,-315)),0,2,27⟩
/-- Rotation entry 3961 in the panel certificates modulo 53. -/
noncomputable def e53x3961 : Entry := ⟨((455,-350,-550),(490,626,7),(-430,343,-574)),3,6,16⟩
/-- Rotation entry 3962 in the panel certificates modulo 53. -/
noncomputable def e53x3962 : Entry := ⟨((730,55,310),(-265,530,530),(-170,-590,505)),1,0,9⟩
/-- Rotation entry 3963 in the panel certificates modulo 53. -/
noncomputable def e53x3963 : Entry := ⟨((-180,-765,120),(-405,-12,-684),(-660,216,387)),0,6,10⟩
/-- Rotation entry 3964 in the panel certificates modulo 53. -/
noncomputable def e53x3964 : Entry := ⟨((387,-660,216),(684,405,12),(-120,180,765)),0,2,19⟩
/-- Rotation entry 3965 in the panel certificates modulo 53. -/
noncomputable def e53x3965 : Entry := ⟨((576,-285,468),(540,180,-555),(-93,-720,-324)),0,2,39⟩
/-- Rotation entry 3966 in the panel certificates modulo 53. -/
noncomputable def e53x3966 : Entry := ⟨((-686,55,-398),(-265,530,530),(-302,-590,439)),1,2,6⟩
/-- Rotation entry 3967 in the panel certificates modulo 53. -/
noncomputable def e53x3967 : Entry := ⟨((-791,70,-38),(70,430,-665),(-38,-665,-434)),1,2,10⟩
/-- Rotation entry 3968 in the panel certificates modulo 53. -/
noncomputable def e53x3968 : Entry := ⟨((0,-795,0),(741,0,288),(288,0,-741)),0,2,3⟩
/-- Rotation entry 3969 in the panel certificates modulo 53. -/
noncomputable def e53x3969 : Entry := ⟨((-583,-530,106),(-530,530,-265),(106,-265,-742)),4,2,0⟩
/-- Rotation entry 3970 in the panel certificates modulo 53. -/
noncomputable def e53x3970 : Entry := ⟨((505,-590,-170),(530,530,-265),(-310,-55,-730)),1,0,17⟩
/-- Rotation entry 3971 in the panel certificates modulo 53. -/
noncomputable def e53x3971 : Entry := ⟨((-50,-650,-455),(650,-295,350),(-455,-350,550)),1,0,18⟩
/-- Rotation entry 3972 in the panel certificates modulo 53. -/
noncomputable def e53x3972 : Entry := ⟨((530,-505,-310),(-265,170,-730),(-530,-590,55)),1,0,30⟩
/-- Rotation entry 3973 in the panel certificates modulo 53. -/
noncomputable def e53x3973 : Entry := ⟨((120,-180,-765),(-387,660,-216),(-684,-405,-12)),0,2,19⟩
/-- Rotation entry 3974 in the panel certificates modulo 53. -/
noncomputable def e53x3974 : Entry := ⟨((540,180,-555),(576,-285,468),(-93,-720,-324)),0,2,39⟩
/-- Rotation entry 3975 in the panel certificates modulo 53. -/
noncomputable def e53x3975 : Entry := ⟨((-742,-265,-106),(-281,730,142),(50,170,-775)),1,2,44⟩
/-- Rotation entry 3976 in the panel certificates modulo 53. -/
noncomputable def e53x3976 : Entry := ⟨((665,-430,-70),(-370,-490,-505),(-230,-455,610)),1,0,16⟩
/-- Rotation entry 3977 in the panel certificates modulo 53. -/
noncomputable def e53x3977 : Entry := ⟨((-430,665,-70),(-490,-370,-505),(-455,-230,610)),1,0,24⟩
/-- Rotation entry 3978 in the panel certificates modulo 53. -/
noncomputable def e53x3978 : Entry := ⟨((106,583,530),(-265,530,-530),(742,106,-265)),2,1,0⟩
/-- Rotation entry 3979 in the panel certificates modulo 53. -/
noncomputable def e53x3979 : Entry := ⟨((-55,590,-530),(310,505,530),(730,-170,-265)),2,0,1⟩
/-- Rotation entry 3980 in the panel certificates modulo 53. -/
noncomputable def e53x3980 : Entry := ⟨((590,-55,-530),(505,310,530),(-170,730,-265)),2,0,4⟩
/-- Rotation entry 3981 in the panel certificates modulo 53. -/
noncomputable def e53x3981 : Entry := ⟨((315,-120,-720),(336,720,27),(648,-315,336)),0,3,15⟩
/-- Rotation entry 3982 in the panel certificates modulo 53. -/
noncomputable def e53x3982 : Entry := ⟨((-504,120,-603),(-528,315,504),(315,720,-120)),0,3,19⟩
/-- Rotation entry 3983 in the panel certificates modulo 53. -/
noncomputable def e53x3983 : Entry := ⟨((0,420,-675),(636,405,252),(477,-540,-336)),0,3,29⟩
/-- Rotation entry 3984 in the panel certificates modulo 53. -/
noncomputable def e53x3984 : Entry := ⟨((252,-675,-336),(636,0,477),(405,420,-540)),0,3,32⟩
/-- Rotation entry 3985 in the panel certificates modulo 53. -/
noncomputable def e53x3985 : Entry := ⟨((189,540,-552),(648,-420,-189),(-420,-405,-540)),0,3,39⟩
/-- Rotation entry 3986 in the panel certificates modulo 53. -/
noncomputable def e53x3986 : Entry := ⟨((420,0,-675),(405,636,252),(-540,477,-336)),0,6,2⟩
/-- Rotation entry 3987 in the panel certificates modulo 53. -/
noncomputable def e53x3987 : Entry := ⟨((120,-504,-603),(315,-528,504),(720,315,-120)),0,6,12⟩
/-- Rotation entry 3988 in the panel certificates modulo 53. -/
noncomputable def e53x3988 : Entry := ⟨((540,189,-552),(-420,648,-189),(-405,-420,-540)),0,6,51⟩
/-- Rotation entry 3989 in the panel certificates modulo 53. -/
noncomputable def e53x3989 : Entry := ⟨((-265,530,-530),(-686,55,398),(-302,-590,-439)),2,3,5⟩
end Sun273568.Panels
