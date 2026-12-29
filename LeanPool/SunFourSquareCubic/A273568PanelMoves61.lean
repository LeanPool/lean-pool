/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves61 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds61 data for the panel moves61 construction. -/
def ds61 : List Vec :=
  [(1, 11, 0), (1, 21, 31), (1, 21, 30), (1, 31, 21), (1, 31, 40), (1, 0, 11), (1, 0, 50), (1,
    30, 21), (1, 30, 40), (1, 40, 31), (1, 40, 30), (1, 50, 0), (1, 32, 16), (1, 32, 45), (1, 16,
    32), (1, 16, 29), (1, 45, 32), (1, 45, 29), (1, 29, 16), (1, 29, 45), (1, 2, 42), (1, 2, 19),
    (1, 42, 2), (1, 42, 59), (1, 19, 2), (1, 19, 59), (1, 59, 42), (1, 59, 19), (0, 1, 11), (0,
    1, 50), (1, 13, 14), (1, 14, 48), (1, 47, 13), (1, 48, 47), (1, 22, 53), (1, 53, 39), (1, 8,
    22), (1, 39, 8), (1, 38, 43), (1, 25, 17), (1, 44, 25), (1, 43, 23), (1, 18, 38), (1, 17,
    36), (1, 36, 44), (1, 23, 18), (1, 48, 14), (1, 14, 13), (1, 47, 48), (1, 13, 47), (1, 36,
    17), (1, 23, 43), (1, 18, 23), (1, 17, 25), (1, 44, 36), (1, 43, 38), (1, 38, 18), (1, 25,
    44), (1, 8, 39), (1, 39, 53), (1, 22, 8), (1, 53, 22)]
/-- Rotation entry 0 in the panel certificates modulo 61. -/
def e61_0 : Entry := ⟨((915,0,0),(0,0,-915),(0,915,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 61. -/
def e61_1 : Entry := ⟨((0,0,-915),(-915,0,0),(0,-915,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 61. -/
def e61_2 : Entry := ⟨((610,-305,610),(-305,610,610),(610,610,-305)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 61. -/
def e61_3 : Entry := ⟨((610,-610,-305),(305,610,-610),(610,305,610)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 61. -/
def e61_4 : Entry := ⟨((305,610,610),(-610,-305,610),(610,-610,305)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 61. -/
def e61_5 : Entry := ⟨((549,732,0),(-732,549,0),(0,0,915)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 61. -/
def e61_6 : Entry := ⟨((549,0,732),(0,-915,0),(732,0,-549)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 61. -/
def e61_7 : Entry := ⟨((732,549,0),(-549,732,0),(0,0,-915)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 61. -/
def e61_8 : Entry := ⟨((915,0,0),(0,-549,-732),(0,-732,549)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 61. -/
def e61_9 : Entry := ⟨((305,-610,610),(122,-610,-671),(854,305,-122)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 61. -/
def e61_10 : Entry := ⟨((305,854,-122),(-610,305,610),(-610,122,-671)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 61. -/
def e61_11 : Entry := ⟨((610,-610,-305),(610,305,610),(305,610,-610)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 61. -/
def e61_12 : Entry := ⟨((0,-732,-549),(0,-549,732),(915,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 61. -/
def e61_13 : Entry := ⟨((122,610,-671),(-854,305,122),(305,610,610)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 61. -/
def e61_14 : Entry := ⟨((-305,610,-610),(-610,-610,-305),(610,-305,-610)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 61. -/
def e61_15 : Entry := ⟨((610,-610,305),(-610,-671,-122),(305,-122,-854)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 61. -/
def e61_16 : Entry := ⟨((-915,0,0),(0,0,-915),(0,915,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 61. -/
def e61_17 : Entry := ⟨((0,0,-915),(915,0,0),(0,-915,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 61. -/
def e61_18 : Entry := ⟨((-305,610,610),(610,-305,610),(-610,-610,305)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 61. -/
def e61_19 : Entry := ⟨((-610,-610,-305),(-305,610,-610),(-610,305,610)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 61. -/
def e61_20 : Entry := ⟨((-610,-305,610),(305,610,610),(-610,610,-305)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 61. -/
def e61_21 : Entry := ⟨((-732,549,0),(549,732,0),(0,0,-915)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 61. -/
def e61_22 : Entry := ⟨((-549,0,732),(0,-915,0),(-732,0,-549)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 61. -/
def e61_23 : Entry := ⟨((-549,732,0),(732,549,0),(0,0,915)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 61. -/
def e61_24 : Entry := ⟨((-915,0,0),(0,-549,-732),(0,-732,549)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 61. -/
def e61_25 : Entry := ⟨((-305,-610,610),(-122,-610,-671),(-854,305,-122)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 61. -/
def e61_26 : Entry := ⟨((-305,854,-122),(610,305,610),(610,122,-671)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 61. -/
def e61_27 : Entry := ⟨((-610,-610,-305),(-610,305,610),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 61. -/
def e61_28 : Entry := ⟨((0,-732,-549),(0,-549,732),(-915,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 61. -/
def e61_29 : Entry := ⟨((-122,610,-671),(854,305,122),(-305,610,610)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 61. -/
def e61_30 : Entry := ⟨((305,610,-610),(610,-610,-305),(-610,-305,-610)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 61. -/
def e61_31 : Entry := ⟨((-610,-610,305),(610,-671,-122),(-305,-122,-854)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 61. -/
def e61_32 : Entry := ⟨((610,610,-305),(305,-610,-610),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 61. -/
def e61_33 : Entry := ⟨((-610,610,-305),(-305,-610,-610),(610,305,-610)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 61. -/
def e61_34 : Entry := ⟨((305,-610,-610),(610,610,-305),(610,-305,610)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 61. -/
def e61_35 : Entry := ⟨((-305,-610,-610),(-610,610,-305),(-610,-305,610)),4,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 61. -/
def e61_36 : Entry := ⟨((732,0,-549),(0,915,0),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 37 in the panel certificates modulo 61. -/
def e61_37 : Entry := ⟨((0,-915,0),(-549,0,732),(732,0,549)),0,3,0⟩
/-- Rotation entry 38 in the panel certificates modulo 61. -/
def e61_38 : Entry := ⟨((732,549,0),(0,0,915),(549,-732,0)),0,4,0⟩
/-- Rotation entry 39 in the panel certificates modulo 61. -/
def e61_39 : Entry := ⟨((0,-549,732),(0,-732,-549),(915,0,0)),0,6,0⟩
/-- Rotation entry 40 in the panel certificates modulo 61. -/
def e61_40 : Entry := ⟨((900,-165,0),(0,0,-915),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 41 in the panel certificates modulo 61. -/
def e61_41 : Entry := ⟨((720,-435,360),(540,360,-645),(-165,-720,-540)),0,0,2⟩
/-- Rotation entry 42 in the panel certificates modulo 61. -/
def e61_42 : Entry := ⟨((720,-435,-360),(165,720,-540),(-540,-360,-645)),0,0,3⟩
/-- Rotation entry 43 in the panel certificates modulo 61. -/
def e61_43 : Entry := ⟨((-165,-540,-720),(-720,-360,435),(540,-645,360)),0,0,4⟩
/-- Rotation entry 44 in the panel certificates modulo 61. -/
def e61_44 : Entry := ⟨((165,0,900),(-900,0,165),(0,-915,0)),0,0,6⟩
/-- Rotation entry 45 in the panel certificates modulo 61. -/
def e61_45 : Entry := ⟨((-165,0,900),(-900,0,-165),(0,-915,0)),0,0,7⟩
/-- Rotation entry 46 in the panel certificates modulo 61. -/
def e61_46 : Entry := ⟨((165,-540,720),(-540,-645,-360),(-720,360,435)),0,0,8⟩
/-- Rotation entry 47 in the panel certificates modulo 61. -/
def e61_47 : Entry := ⟨((720,-360,435),(-540,-645,360),(-165,540,720)),0,0,9⟩
/-- Rotation entry 48 in the panel certificates modulo 61. -/
def e61_48 : Entry := ⟨((165,-720,540),(-540,360,645),(720,435,360)),0,0,10⟩
/-- Rotation entry 49 in the panel certificates modulo 61. -/
def e61_49 : Entry := ⟨((900,165,0),(0,0,-915),(165,-900,0)),0,0,12⟩
/-- Rotation entry 50 in the panel certificates modulo 61. -/
def e61_50 : Entry := ⟨((720,165,540),(360,540,-645),(435,-720,-360)),0,0,13⟩
/-- Rotation entry 51 in the panel certificates modulo 61. -/
def e61_51 : Entry := ⟨((435,-720,360),(720,165,-540),(360,540,645)),0,0,14⟩
/-- Rotation entry 52 in the panel certificates modulo 61. -/
def e61_52 : Entry := ⟨((360,-645,-540),(-435,360,-720),(-720,-540,165)),0,0,16⟩
/-- Rotation entry 53 in the panel certificates modulo 61. -/
def e61_53 : Entry := ⟨((-360,-645,-540),(435,360,-720),(720,-540,165)),0,0,17⟩
/-- Rotation entry 54 in the panel certificates modulo 61. -/
def e61_54 : Entry := ⟨((435,360,720),(360,645,-540),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 55 in the panel certificates modulo 61. -/
def e61_55 : Entry := ⟨((-435,-720,360),(-720,165,-540),(-360,540,645)),0,0,19⟩
/-- Rotation entry 56 in the panel certificates modulo 61. -/
def e61_56 : Entry := ⟨((360,-540,645),(435,720,360),(720,-165,-540)),0,0,20⟩
/-- Rotation entry 57 in the panel certificates modulo 61. -/
def e61_57 : Entry := ⟨((-360,-720,435),(-645,540,360),(-540,-165,-720)),0,0,21⟩
/-- Rotation entry 58 in the panel certificates modulo 61. -/
def e61_58 : Entry := ⟨((645,-540,360),(-540,-165,720),(-360,-720,-435)),0,0,22⟩
/-- Rotation entry 59 in the panel certificates modulo 61. -/
def e61_59 : Entry := ⟨((645,-360,-540),(540,720,165),(-360,435,-720)),0,0,23⟩
/-- Rotation entry 60 in the panel certificates modulo 61. -/
def e61_60 : Entry := ⟨((645,-360,540),(-360,435,720),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 61 in the panel certificates modulo 61. -/
def e61_61 : Entry := ⟨((-645,-360,540),(360,435,720),(540,-720,165)),0,0,25⟩
/-- Rotation entry 62 in the panel certificates modulo 61. -/
def e61_62 : Entry := ⟨((-645,-540,360),(540,-165,720),(360,-720,-435)),0,0,27⟩
/-- Rotation entry 63 in the panel certificates modulo 61. -/
def e61_63 : Entry := ⟨((540,-165,-720),(-360,720,-435),(645,540,360)),0,0,28⟩
/-- Rotation entry 64 in the panel certificates modulo 61. -/
def e61_64 : Entry := ⟨((915,0,0),(0,165,900),(0,-900,165)),0,0,29⟩
/-- Rotation entry 65 in the panel certificates modulo 61. -/
def e61_65 : Entry := ⟨((915,0,0),(0,-165,900),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 66 in the panel certificates modulo 61. -/
def e61_66 : Entry := ⟨((-675,-540,-300),(-540,300,675),(300,-675,540)),0,0,31⟩
/-- Rotation entry 67 in the panel certificates modulo 61. -/
def e61_67 : Entry := ⟨((540,-675,300),(-675,-300,540),(-300,-540,-675)),0,0,32⟩
/-- Rotation entry 68 in the panel certificates modulo 61. -/
def e61_68 : Entry := ⟨((675,-300,540),(-540,-675,300),(-300,540,675)),0,0,33⟩
/-- Rotation entry 69 in the panel certificates modulo 61. -/
def e61_69 : Entry := ⟨((675,-540,-300),(540,300,675),(-300,-675,540)),0,0,34⟩
/-- Rotation entry 70 in the panel certificates modulo 61. -/
def e61_70 : Entry := ⟨((840,-315,-180),(-360,-780,-315),(45,-360,840)),0,0,36⟩
/-- Rotation entry 71 in the panel certificates modulo 61. -/
def e61_71 : Entry := ⟨((360,-780,-315),(-840,-315,-180),(45,360,-840)),0,0,37⟩
/-- Rotation entry 72 in the panel certificates modulo 61. -/
def e61_72 : Entry := ⟨((840,-180,315),(360,315,-780),(45,840,360)),0,0,38⟩
/-- Rotation entry 73 in the panel certificates modulo 61. -/
def e61_73 : Entry := ⟨((360,-45,840),(-315,840,180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 74 in the panel certificates modulo 61. -/
def e61_74 : Entry := ⟨((840,-45,-360),(-180,-840,-315),(315,-360,780)),0,0,40⟩
/-- Rotation entry 75 in the panel certificates modulo 61. -/
def e61_75 : Entry := ⟨((315,-780,-360),(-180,315,-840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 76 in the panel certificates modulo 61. -/
def e61_76 : Entry := ⟨((780,-315,-360),(-315,180,-840),(360,840,45)),0,0,42⟩
/-- Rotation entry 77 in the panel certificates modulo 61. -/
def e61_77 : Entry := ⟨((315,180,-840),(-780,-315,-360),(360,-840,-45)),0,0,43⟩
/-- Rotation entry 78 in the panel certificates modulo 61. -/
def e61_78 : Entry := ⟨((180,-840,-315),(-840,-45,-360),(315,360,-780)),0,0,45⟩
/-- Rotation entry 79 in the panel certificates modulo 61. -/
def e61_79 : Entry := ⟨((360,45,-840),(315,840,180),(780,-360,315)),0,0,46⟩
/-- Rotation entry 80 in the panel certificates modulo 61. -/
def e61_80 : Entry := ⟨((-540,-300,675),(300,675,540),(675,-540,300)),0,0,47⟩
/-- Rotation entry 81 in the panel certificates modulo 61. -/
def e61_81 : Entry := ⟨((675,-300,-540),(-300,540,-675),(-540,-675,-300)),0,0,49⟩
/-- Rotation entry 82 in the panel certificates modulo 61. -/
def e61_82 : Entry := ⟨((540,-300,675),(-300,675,540),(-675,-540,300)),0,0,50⟩
/-- Rotation entry 83 in the panel certificates modulo 61. -/
def e61_83 : Entry := ⟨((-315,-360,-780),(840,45,-360),(180,-840,315)),0,0,51⟩
/-- Rotation entry 84 in the panel certificates modulo 61. -/
def e61_84 : Entry := ⟨((360,-840,45),(-315,-180,-840),(780,315,-360)),0,0,53⟩
/-- Rotation entry 85 in the panel certificates modulo 61. -/
def e61_85 : Entry := ⟨((315,-180,-840),(-360,-840,45),(780,-315,360)),0,0,56⟩
/-- Rotation entry 86 in the panel certificates modulo 61. -/
def e61_86 : Entry := ⟨((360,-45,-840),(780,360,315),(315,-840,180)),0,0,57⟩
/-- Rotation entry 87 in the panel certificates modulo 61. -/
def e61_87 : Entry := ⟨((315,-360,-780),(-840,45,-360),(-180,-840,315)),0,0,58⟩
/-- Rotation entry 88 in the panel certificates modulo 61. -/
def e61_88 : Entry := ⟨((360,-780,315),(-840,-315,180),(-45,-360,-840)),0,0,59⟩
/-- Rotation entry 89 in the panel certificates modulo 61. -/
def e61_89 : Entry := ⟨((-45,-840,360),(-360,-315,-780),(840,-180,-315)),0,0,60⟩
/-- Rotation entry 90 in the panel certificates modulo 61. -/
def e61_90 : Entry := ⟨((840,180,315),(-45,840,-360),(-360,315,780)),0,0,61⟩
/-- Rotation entry 91 in the panel certificates modulo 61. -/
def e61_91 : Entry := ⟨((840,-315,180),(360,780,-315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 92 in the panel certificates modulo 61. -/
def e61_92 : Entry := ⟨((230,-865,190),(785,290,370),(-410,70,815)),2,0,11⟩
/-- Rotation entry 93 in the panel certificates modulo 61. -/
def e61_93 : Entry := ⟨((815,-70,-410),(-190,-865,-230),(370,-290,785)),2,0,26⟩
/-- Rotation entry 94 in the panel certificates modulo 61. -/
def e61_94 : Entry := ⟨((815,-370,190),(-70,290,865),(410,785,-230)),2,0,35⟩
/-- Rotation entry 95 in the panel certificates modulo 61. -/
def e61_95 : Entry := ⟨((865,70,290),(-190,815,370),(-230,-410,785)),2,0,52⟩
/-- Rotation entry 96 in the panel certificates modulo 61. -/
def e61_96 : Entry := ⟨((410,-655,490),(-610,-610,-305),(-545,190,710)),2,0,54⟩
/-- Rotation entry 97 in the panel certificates modulo 61. -/
def e61_97 : Entry := ⟨((50,-850,-335),(575,290,-650),(710,-175,550)),2,0,55⟩
/-- Rotation entry 98 in the panel certificates modulo 61. -/
def e61_98 : Entry := ⟨((531,-192,-720),(-192,819,-360),(-720,-360,-435)),0,1,5⟩
/-- Rotation entry 99 in the panel certificates modulo 61. -/
def e61_99 : Entry := ⟨((360,-645,540),(837,216,-300),(-84,-612,-675)),0,1,15⟩
/-- Rotation entry 100 in the panel certificates modulo 61. -/
def e61_100 : Entry := ⟨((756,408,315),(-180,-315,840),(483,-756,-180)),0,1,44⟩
/-- Rotation entry 101 in the panel certificates modulo 61. -/
def e61_101 : Entry := ⟨((-165,-720,540),(540,360,645),(-720,435,360)),0,0,3⟩
/-- Rotation entry 102 in the panel certificates modulo 61. -/
def e61_102 : Entry := ⟨((-165,0,900),(900,0,165),(0,-915,0)),0,0,7⟩
/-- Rotation entry 103 in the panel certificates modulo 61. -/
def e61_103 : Entry := ⟨((-720,-435,360),(-540,360,-645),(165,-720,-540)),0,0,11⟩
/-- Rotation entry 104 in the panel certificates modulo 61. -/
def e61_104 : Entry := ⟨((-315,-780,-360),(180,315,-840),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 105 in the panel certificates modulo 61. -/
def e61_105 : Entry := ⟨((180,315,840),(315,780,-360),(840,-360,-45)),0,0,54⟩
/-- Rotation entry 106 in the panel certificates modulo 61. -/
def e61_106 : Entry := ⟨((45,-840,360),(360,-315,-780),(-840,-180,-315)),0,0,61⟩
/-- Rotation entry 107 in the panel certificates modulo 61. -/
def e61_107 : Entry := ⟨((456,45,-792),(720,360,435),(333,-840,144)),0,2,5⟩
/-- Rotation entry 108 in the panel certificates modulo 61. -/
def e61_108 : Entry := ⟨((435,-360,-720),(-792,-45,-456),(-144,-840,333)),0,2,15⟩
/-- Rotation entry 109 in the panel certificates modulo 61. -/
def e61_109 : Entry := ⟨((-540,-645,-360),(165,-540,720),(720,-360,-435)),0,0,8⟩
/-- Rotation entry 110 in the panel certificates modulo 61. -/
def e61_110 : Entry := ⟨((-540,-675,300),(-675,300,-540),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 111 in the panel certificates modulo 61. -/
def e61_111 : Entry := ⟨((190,-710,545),(655,490,410),(610,-305,-610)),2,0,39⟩
/-- Rotation entry 112 in the panel certificates modulo 61. -/
def e61_112 : Entry := ⟨((-650,-575,290),(-335,-50,-850),(550,-710,-175)),2,0,61⟩
/-- Rotation entry 113 in the panel certificates modulo 61. -/
def e61_113 : Entry := ⟨((-99,-732,540),(132,-549,-720),(900,0,165)),0,1,7⟩
/-- Rotation entry 114 in the panel certificates modulo 61. -/
def e61_114 : Entry := ⟨((699,-468,360),(360,780,315),(468,99,-780)),0,1,36⟩
/-- Rotation entry 115 in the panel certificates modulo 61. -/
def e61_115 : Entry := ⟨((0,-915,0),(549,0,732),(-732,0,549)),0,2,0⟩
/-- Rotation entry 116 in the panel certificates modulo 61. -/
def e61_116 : Entry := ⟨((-540,-645,360),(720,-360,435),(165,-540,-720)),0,0,9⟩
/-- Rotation entry 117 in the panel certificates modulo 61. -/
def e61_117 : Entry := ⟨((0,-732,-549),(165,540,-720),(-900,99,-132)),0,6,5⟩
/-- Rotation entry 118 in the panel certificates modulo 61. -/
def e61_118 : Entry := ⟨((720,-192,531),(-435,360,720),(360,819,-192)),0,6,15⟩
/-- Rotation entry 119 in the panel certificates modulo 61. -/
def e61_119 : Entry := ⟨((-315,-408,-756),(-840,315,180),(-180,-756,483)),0,6,36⟩
/-- Rotation entry 120 in the panel certificates modulo 61. -/
def e61_120 : Entry := ⟨((360,-720,435),(645,540,360),(540,-165,-720)),0,0,28⟩
/-- Rotation entry 121 in the panel certificates modulo 61. -/
def e61_121 : Entry := ⟨((865,-290,-70),(190,370,815),(230,785,-410)),2,0,43⟩
/-- Rotation entry 122 in the panel certificates modulo 61. -/
def e61_122 : Entry := ⟨((385,10,830),(-430,785,190),(710,470,-335)),2,0,46⟩
/-- Rotation entry 123 in the panel certificates modulo 61. -/
def e61_123 : Entry := ⟨((385,-830,-10),(-430,-190,-785),(-710,-335,470)),2,0,56⟩
/-- Rotation entry 124 in the panel certificates modulo 61. -/
def e61_124 : Entry := ⟨((477,36,780),(540,645,-360),(564,-648,-315)),0,1,9⟩
/-- Rotation entry 125 in the panel certificates modulo 61. -/
def e61_125 : Entry := ⟨((-333,-840,-144),(-456,45,792),(-720,360,-435)),0,2,9⟩
/-- Rotation entry 126 in the panel certificates modulo 61. -/
def e61_126 : Entry := ⟨((300,216,837),(-540,-645,360),(675,-612,-84)),0,6,9⟩
/-- Rotation entry 127 in the panel certificates modulo 61. -/
def e61_127 : Entry := ⟨((-175,-850,-290),(14,-298,865),(898,-161,-70)),2,1,5⟩
/-- Rotation entry 128 in the panel certificates modulo 61. -/
def e61_128 : Entry := ⟨((-610,-305,610),(-122,854,305),(671,-122,610)),4,1,0⟩
/-- Rotation entry 129 in the panel certificates modulo 61. -/
def e61_129 : Entry := ⟨((-671,-610,122),(-122,305,854),(610,-610,305)),4,2,0⟩
/-- Rotation entry 130 in the panel certificates modulo 61. -/
def e61_130 : Entry := ⟨((-360,-45,840),(315,840,180),(780,-360,315)),0,0,46⟩
/-- Rotation entry 131 in the panel certificates modulo 61. -/
def e61_131 : Entry := ⟨((50,-575,-710),(-850,-290,175),(335,-650,550)),4,0,26⟩
/-- Rotation entry 132 in the panel certificates modulo 61. -/
def e61_132 : Entry := ⟨((785,190,430),(470,-335,-710),(-10,-830,385)),4,0,35⟩
/-- Rotation entry 133 in the panel certificates modulo 61. -/
def e61_133 : Entry := ⟨((-385,-830,10),(-430,190,-785),(710,-335,-470)),4,0,43⟩
/-- Rotation entry 134 in the panel certificates modulo 61. -/
def e61_134 : Entry := ⟨((430,-385,710),(190,830,335),(-785,-10,470)),4,0,48⟩
/-- Rotation entry 135 in the panel certificates modulo 61. -/
def e61_135 : Entry := ⟨((655,-490,410),(190,710,545),(610,305,-610)),4,0,52⟩
/-- Rotation entry 136 in the panel certificates modulo 61. -/
def e61_136 : Entry := ⟨((830,385,10),(-335,710,470),(190,-430,785)),4,0,54⟩
/-- Rotation entry 137 in the panel certificates modulo 61. -/
def e61_137 : Entry := ⟨((-564,-27,720),(675,300,540),(252,-864,165)),0,1,48⟩
/-- Rotation entry 138 in the panel certificates modulo 61. -/
def e61_138 : Entry := ⟨((-333,-840,-144),(-720,360,-435),(-456,45,792)),0,2,9⟩
/-- Rotation entry 139 in the panel certificates modulo 61. -/
def e61_139 : Entry := ⟨((477,-36,780),(564,648,-315),(-540,645,360)),0,4,5⟩
/-- Rotation entry 140 in the panel certificates modulo 61. -/
def e61_140 : Entry := ⟨((-192,-819,-360),(-720,360,-435),(531,192,-720)),0,4,9⟩
/-- Rotation entry 141 in the panel certificates modulo 61. -/
def e61_141 : Entry := ⟨((-720,-540,-165),(132,99,-900),(549,-732,0)),0,4,15⟩
/-- Rotation entry 142 in the panel certificates modulo 61. -/
def e61_142 : Entry := ⟨((756,-408,315),(483,756,-180),(-180,315,840)),0,4,55⟩
/-- Rotation entry 143 in the panel certificates modulo 61. -/
def e61_143 : Entry := ⟨((840,360,45),(-45,216,-888),(360,-813,-216)),0,6,55⟩
/-- Rotation entry 144 in the panel certificates modulo 61. -/
def e61_144 : Entry := ⟨((-122,-854,305),(610,-305,-610),(-671,-122,-610)),2,4,0⟩
/-- Rotation entry 145 in the panel certificates modulo 61. -/
def e61_145 : Entry := ⟨((720,-360,435),(165,-540,-720),(540,645,-360)),0,0,9⟩
/-- Rotation entry 146 in the panel certificates modulo 61. -/
def e61_146 : Entry := ⟨((-540,-165,720),(360,720,435),(645,-540,360)),0,0,22⟩
/-- Rotation entry 147 in the panel certificates modulo 61. -/
def e61_147 : Entry := ⟨((780,315,360),(-360,840,45),(-315,-180,840)),0,0,43⟩
/-- Rotation entry 148 in the panel certificates modulo 61. -/
def e61_148 : Entry := ⟨((-300,-540,675),(-675,-300,-540),(-540,675,300)),0,0,48⟩
/-- Rotation entry 149 in the panel certificates modulo 61. -/
def e61_149 : Entry := ⟨((360,45,840),(315,840,-180),(-780,360,315)),0,0,52⟩
/-- Rotation entry 150 in the panel certificates modulo 61. -/
def e61_150 : Entry := ⟨((190,-785,-430),(335,470,-710),(830,-10,385)),2,0,51⟩
/-- Rotation entry 151 in the panel certificates modulo 61. -/
def e61_151 : Entry := ⟨((575,-650,-290),(-50,335,-850),(710,550,175)),4,0,51⟩
/-- Rotation entry 152 in the panel certificates modulo 61. -/
def e61_152 : Entry := ⟨((-477,-564,540),(-780,315,-360),(36,-648,-645)),0,4,56⟩
/-- Rotation entry 153 in the panel certificates modulo 61. -/
def e61_153 : Entry := ⟨((720,-333,-456),(-435,144,-792),(360,840,-45)),0,6,56⟩
/-- Rotation entry 154 in the panel certificates modulo 61. -/
def e61_154 : Entry := ⟨((-494,-767,-70),(-770,490,65),(17,-94,910)),2,1,15⟩
/-- Rotation entry 155 in the panel certificates modulo 61. -/
def e61_155 : Entry := ⟨((0,0,915),(-732,549,0),(549,732,0)),0,1,0⟩
/-- Rotation entry 156 in the panel certificates modulo 61. -/
def e61_156 : Entry := ⟨((540,-675,300),(675,300,-540),(-300,-540,-675)),0,0,32⟩
/-- Rotation entry 157 in the panel certificates modulo 61. -/
def e61_157 : Entry := ⟨((-360,-840,45),(315,-180,-840),(-780,315,-360)),0,0,56⟩
/-- Rotation entry 158 in the panel certificates modulo 61. -/
def e61_158 : Entry := ⟨((10,-910,95),(895,-10,-190),(-190,-95,-890)),4,0,5⟩
/-- Rotation entry 159 in the panel certificates modulo 61. -/
def e61_159 : Entry := ⟨((645,-360,-540),(648,315,564),(-36,-780,477)),0,2,23⟩
/-- Rotation entry 160 in the panel certificates modulo 61. -/
def e61_160 : Entry := ⟨((216,45,888),(-813,-360,216),(360,-840,-45)),0,2,43⟩
/-- Rotation entry 161 in the panel certificates modulo 61. -/
def e61_161 : Entry := ⟨((-315,-180,840),(-840,252,-261),(-180,-861,-252)),0,6,43⟩
/-- Rotation entry 162 in the panel certificates modulo 61. -/
def e61_162 : Entry := ⟨((477,-564,-540),(36,648,-645),(780,315,360)),0,1,43⟩
/-- Rotation entry 163 in the panel certificates modulo 61. -/
def e61_163 : Entry := ⟨((-192,-819,-360),(531,192,-720),(-720,360,-435)),0,4,9⟩
/-- Rotation entry 164 in the panel certificates modulo 61. -/
def e61_164 : Entry := ⟨((720,-360,-435),(540,645,360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 165 in the panel certificates modulo 61. -/
def e61_165 : Entry := ⟨((165,-540,-720),(720,-360,435),(-540,-645,360)),0,0,9⟩
/-- Rotation entry 166 in the panel certificates modulo 61. -/
def e61_166 : Entry := ⟨((-180,-840,-315),(840,-45,-360),(315,-360,780)),0,0,40⟩
/-- Rotation entry 167 in the panel certificates modulo 61. -/
def e61_167 : Entry := ⟨((-190,-865,-230),(815,-70,-410),(-370,290,-785)),2,0,26⟩
/-- Rotation entry 168 in the panel certificates modulo 61. -/
def e61_168 : Entry := ⟨((-610,-610,-305),(545,-190,-710),(410,-655,490)),2,0,54⟩
/-- Rotation entry 169 in the panel certificates modulo 61. -/
def e61_169 : Entry := ⟨((-531,192,720),(-720,-360,-435),(192,-819,360)),0,1,5⟩
/-- Rotation entry 170 in the panel certificates modulo 61. -/
def e61_170 : Entry := ⟨((-837,-216,300),(-84,-612,-675),(360,-645,540)),0,1,15⟩
/-- Rotation entry 171 in the panel certificates modulo 61. -/
def e61_171 : Entry := ⟨((720,-540,-165),(549,732,0),(132,-99,900)),0,1,18⟩
/-- Rotation entry 172 in the panel certificates modulo 61. -/
def e61_172 : Entry := ⟨((-540,-720,-165),(-732,549,0),(99,132,-900)),0,1,23⟩
/-- Rotation entry 173 in the panel certificates modulo 61. -/
def e61_173 : Entry := ⟨((-27,-300,864),(564,675,252),(-720,540,165)),0,2,18⟩
/-- Rotation entry 174 in the panel certificates modulo 61. -/
def e61_174 : Entry := ⟨((-720,-540,-165),(-549,732,0),(-132,-99,900)),0,4,15⟩
/-- Rotation entry 175 in the panel certificates modulo 61. -/
def e61_175 : Entry := ⟨((837,-216,300),(84,-612,-675),(-360,-645,540)),0,4,18⟩
/-- Rotation entry 176 in the panel certificates modulo 61. -/
def e61_176 : Entry := ⟨((-216,-837,300),(612,84,675),(-645,360,540)),0,4,23⟩
/-- Rotation entry 177 in the panel certificates modulo 61. -/
def e61_177 : Entry := ⟨((435,360,720),(-720,-192,531),(360,-819,192)),0,6,18⟩
/-- Rotation entry 178 in the panel certificates modulo 61. -/
def e61_178 : Entry := ⟨((175,-710,-550),(290,575,-650),(850,-50,335)),2,0,42⟩
/-- Rotation entry 179 in the panel certificates modulo 61. -/
def e61_179 : Entry := ⟨((850,-335,50),(290,650,-575),(175,550,710)),2,0,57⟩
/-- Rotation entry 180 in the panel certificates modulo 61. -/
def e61_180 : Entry := ⟨((540,-720,-165),(-300,-27,-864),(675,564,-252)),0,6,26⟩
/-- Rotation entry 181 in the panel certificates modulo 61. -/
def e61_181 : Entry := ⟨((-315,-180,840),(-840,252,-261),(180,861,252)),0,6,43⟩
/-- Rotation entry 182 in the panel certificates modulo 61. -/
def e61_182 : Entry := ⟨((-673,-550,286),(-286,650,577),(-550,335,-650)),2,2,5⟩
/-- Rotation entry 183 in the panel certificates modulo 61. -/
def e61_183 : Entry := ⟨((890,95,190),(-95,910,-10),(190,10,-895)),2,0,18⟩
/-- Rotation entry 184 in the panel certificates modulo 61. -/
def e61_184 : Entry := ⟨((-564,-648,315),(477,-36,780),(540,-645,-360)),0,4,5⟩
/-- Rotation entry 185 in the panel certificates modulo 61. -/
def e61_185 : Entry := ⟨((815,-190,370),(410,230,-785),(-70,-865,-290)),2,0,59⟩
/-- Rotation entry 186 in the panel certificates modulo 61. -/
def e61_186 : Entry := ⟨((756,-483,180),(315,180,-840),(408,756,315)),0,4,43⟩
/-- Rotation entry 187 in the panel certificates modulo 61. -/
def e61_187 : Entry := ⟨((-610,305,610),(-610,-610,-305),(305,-610,610)),2,0,0⟩
/-- Rotation entry 188 in the panel certificates modulo 61. -/
def e61_188 : Entry := ⟨((610,305,610),(610,-610,-305),(-305,-610,610)),3,0,0⟩
/-- Rotation entry 189 in the panel certificates modulo 61. -/
def e61_189 : Entry := ⟨((0,0,915),(732,549,0),(-549,732,0)),0,4,0⟩
/-- Rotation entry 190 in the panel certificates modulo 61. -/
def e61_190 : Entry := ⟨((0,-549,732),(0,-732,-549),(-915,0,0)),0,6,0⟩
/-- Rotation entry 191 in the panel certificates modulo 61. -/
def e61_191 : Entry := ⟨((540,-165,720),(-360,720,435),(-645,-540,360)),0,0,27⟩
/-- Rotation entry 192 in the panel certificates modulo 61. -/
def e61_192 : Entry := ⟨((0,-165,900),(-915,0,0),(0,900,165)),0,0,30⟩
/-- Rotation entry 193 in the panel certificates modulo 61. -/
def e61_193 : Entry := ⟨((-315,-780,-360),(840,-360,45),(-180,-315,840)),0,0,44⟩
/-- Rotation entry 194 in the panel certificates modulo 61. -/
def e61_194 : Entry := ⟨((300,-540,675),(675,-300,-540),(540,675,300)),0,0,49⟩
/-- Rotation entry 195 in the panel certificates modulo 61. -/
def e61_195 : Entry := ⟨((180,-840,315),(840,45,-360),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 196 in the panel certificates modulo 61. -/
def e61_196 : Entry := ⟨((-180,-840,315),(-840,45,-360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 197 in the panel certificates modulo 61. -/
def e61_197 : Entry := ⟨((385,310,770),(-490,770,-65),(-670,-385,490)),2,0,23⟩
/-- Rotation entry 198 in the panel certificates modulo 61. -/
def e61_198 : Entry := ⟨((-470,-710,335),(-10,-385,-830),(785,-430,190)),2,0,37⟩
/-- Rotation entry 199 in the panel certificates modulo 61. -/
def e61_199 : Entry := ⟨((190,370,815),(865,-290,-70),(-230,-785,410)),2,0,43⟩
/-- Rotation entry 200 in the panel certificates modulo 61. -/
def e61_200 : Entry := ⟨((-190,-545,-710),(655,410,-490),(610,-610,305)),4,0,42⟩
/-- Rotation entry 201 in the panel certificates modulo 61. -/
def e61_201 : Entry := ⟨((710,-470,-335),(-385,10,-830),(-430,-785,190)),4,0,57⟩
/-- Rotation entry 202 in the panel certificates modulo 61. -/
def e61_202 : Entry := ⟨((360,-315,780),(-699,360,468),(468,780,99)),0,2,35⟩
/-- Rotation entry 203 in the panel certificates modulo 61. -/
def e61_203 : Entry := ⟨((360,-780,-315),(-468,99,-780),(-699,-468,360)),0,4,37⟩
/-- Rotation entry 204 in the panel certificates modulo 61. -/
def e61_204 : Entry := ⟨((0,-732,-549),(165,540,-720),(900,-99,132)),0,6,5⟩
/-- Rotation entry 205 in the panel certificates modulo 61. -/
def e61_205 : Entry := ⟨((315,-408,-756),(840,315,180),(180,-756,483)),0,6,37⟩
/-- Rotation entry 206 in the panel certificates modulo 61. -/
def e61_206 : Entry := ⟨((-641,-650,62),(538,-575,-466),(370,-290,785)),2,2,26⟩
/-- Rotation entry 207 in the panel certificates modulo 61. -/
def e61_207 : Entry := ⟨((70,-598,689),(910,95,-10),(-65,686,602)),4,6,23⟩
/-- Rotation entry 208 in the panel certificates modulo 61. -/
def e61_208 : Entry := ⟨((0,-165,900),(915,0,0),(0,900,165)),0,0,30⟩
/-- Rotation entry 209 in the panel certificates modulo 61. -/
def e61_209 : Entry := ⟨((-360,45,840),(-315,840,-180),(780,360,315)),0,0,57⟩
/-- Rotation entry 210 in the panel certificates modulo 61. -/
def e61_210 : Entry := ⟨((-10,190,895),(-95,890,-190),(-910,-95,10)),4,0,23⟩
/-- Rotation entry 211 in the panel certificates modulo 61. -/
def e61_211 : Entry := ⟨((490,-655,410),(-305,-610,-610),(-710,-190,545)),4,0,37⟩
/-- Rotation entry 212 in the panel certificates modulo 61. -/
def e61_212 : Entry := ⟨((540,-645,360),(-300,216,837),(675,612,84)),0,6,4⟩
/-- Rotation entry 213 in the panel certificates modulo 61. -/
def e61_213 : Entry := ⟨((720,-192,531),(360,819,-192),(-435,360,720)),0,6,15⟩
/-- Rotation entry 214 in the panel certificates modulo 61. -/
def e61_214 : Entry := ⟨((305,-610,610),(-854,-305,122),(-122,610,671)),2,3,0⟩
/-- Rotation entry 215 in the panel certificates modulo 61. -/
def e61_215 : Entry := ⟨((-720,-360,-435),(-540,645,360),(-165,-540,720)),0,0,5⟩
/-- Rotation entry 216 in the panel certificates modulo 61. -/
def e61_216 : Entry := ⟨((-10,-910,-95),(895,10,-190),(190,-95,890)),2,0,9⟩
/-- Rotation entry 217 in the panel certificates modulo 61. -/
def e61_217 : Entry := ⟨((95,-910,10),(890,95,190),(-190,-10,895)),2,0,18⟩
/-- Rotation entry 218 in the panel certificates modulo 61. -/
def e61_218 : Entry := ⟨((180,-840,-315),(-840,-45,-360),(-315,-360,780)),0,0,45⟩
/-- Rotation entry 219 in the panel certificates modulo 61. -/
def e61_219 : Entry := ⟨((-180,315,840),(-315,780,-360),(-840,-360,-45)),0,0,55⟩
/-- Rotation entry 220 in the panel certificates modulo 61. -/
def e61_220 : Entry := ⟨((-840,-315,180),(-360,780,-315),(45,360,840)),0,0,59⟩
/-- Rotation entry 221 in the panel certificates modulo 61. -/
def e61_221 : Entry := ⟨((175,-850,290),(710,-50,-575),(550,335,650)),4,0,9⟩
/-- Rotation entry 222 in the panel certificates modulo 61. -/
def e61_222 : Entry := ⟨((410,-545,610),(-655,190,610),(490,710,305)),4,0,12⟩
/-- Rotation entry 223 in the panel certificates modulo 61. -/
def e61_223 : Entry := ⟨((-305,-490,710),(-610,655,190),(610,410,545)),4,0,29⟩
/-- Rotation entry 224 in the panel certificates modulo 61. -/
def e61_224 : Entry := ⟨((333,-840,-144),(720,360,-435),(456,45,792)),0,3,4⟩
/-- Rotation entry 225 in the panel certificates modulo 61. -/
def e61_225 : Entry := ⟨((27,-300,864),(-564,675,252),(720,540,165)),0,3,15⟩
/-- Rotation entry 226 in the panel certificates modulo 61. -/
def e61_226 : Entry := ⟨((-564,-675,252),(-27,-300,-864),(-720,540,-165)),0,3,17⟩
/-- Rotation entry 227 in the panel certificates modulo 61. -/
def e61_227 : Entry := ⟨((645,360,540),(-648,315,564),(36,-780,477)),0,3,26⟩
/-- Rotation entry 228 in the panel certificates modulo 61. -/
def e61_228 : Entry := ⟨((-360,-645,-540),(-780,36,477),(315,-648,564)),0,6,17⟩
/-- Rotation entry 229 in the panel certificates modulo 61. -/
def e61_229 : Entry := ⟨((315,-180,840),(840,252,-261),(-180,861,252)),0,6,42⟩
/-- Rotation entry 230 in the panel certificates modulo 61. -/
def e61_230 : Entry := ⟨((671,-610,122),(122,305,854),(-610,-610,305)),1,3,0⟩
/-- Rotation entry 231 in the panel certificates modulo 61. -/
def e61_231 : Entry := ⟨((-900,-165,0),(0,0,-915),(165,-900,0)),0,0,12⟩
/-- Rotation entry 232 in the panel certificates modulo 61. -/
def e61_232 : Entry := ⟨((-360,-540,645),(-435,720,360),(-720,-165,-540)),0,0,13⟩
/-- Rotation entry 233 in the panel certificates modulo 61. -/
def e61_233 : Entry := ⟨((-435,360,720),(-360,645,-540),(-720,-540,-165)),0,0,15⟩
/-- Rotation entry 234 in the panel certificates modulo 61. -/
def e61_234 : Entry := ⟨((-720,165,540),(-360,540,-645),(-435,-720,-360)),0,0,20⟩
/-- Rotation entry 235 in the panel certificates modulo 61. -/
def e61_235 : Entry := ⟨((-840,-180,315),(-360,315,-780),(-45,840,360)),0,0,35⟩
/-- Rotation entry 236 in the panel certificates modulo 61. -/
def e61_236 : Entry := ⟨((-840,-315,-180),(360,-780,-315),(-45,-360,840)),0,0,37⟩
/-- Rotation entry 237 in the panel certificates modulo 61. -/
def e61_237 : Entry := ⟨((315,-780,-360),(-840,-360,45),(180,-315,840)),0,0,41⟩
/-- Rotation entry 238 in the panel certificates modulo 61. -/
def e61_238 : Entry := ⟨((-410,-545,610),(655,190,610),(-490,710,305)),1,0,1⟩
/-- Rotation entry 239 in the panel certificates modulo 61. -/
def e61_239 : Entry := ⟨((-175,-850,290),(-710,-50,-575),(-550,335,650)),1,0,4⟩
/-- Rotation entry 240 in the panel certificates modulo 61. -/
def e61_240 : Entry := ⟨((-10,-910,95),(-895,-10,-190),(190,-95,-890)),1,0,8⟩
/-- Rotation entry 241 in the panel certificates modulo 61. -/
def e61_241 : Entry := ⟨((10,190,895),(95,890,-190),(910,-95,10)),1,0,26⟩
/-- Rotation entry 242 in the panel certificates modulo 61. -/
def e61_242 : Entry := ⟨((305,-490,710),(610,655,190),(-610,410,545)),1,0,29⟩
/-- Rotation entry 243 in the panel certificates modulo 61. -/
def e61_243 : Entry := ⟨((-490,-655,410),(305,-610,-610),(710,-190,545)),1,0,36⟩
/-- Rotation entry 244 in the panel certificates modulo 61. -/
def e61_244 : Entry := ⟨((-785,190,430),(-470,-335,-710),(10,-830,385)),1,0,38⟩
/-- Rotation entry 245 in the panel certificates modulo 61. -/
def e61_245 : Entry := ⟨((385,-830,10),(430,190,-785),(-710,-335,-470)),1,0,42⟩
/-- Rotation entry 246 in the panel certificates modulo 61. -/
def e61_246 : Entry := ⟨((564,-675,252),(27,-300,-864),(720,540,-165)),0,2,16⟩
/-- Rotation entry 247 in the panel certificates modulo 61. -/
def e61_247 : Entry := ⟨((-645,360,540),(648,315,564),(-36,-780,477)),0,2,23⟩
/-- Rotation entry 248 in the panel certificates modulo 61. -/
def e61_248 : Entry := ⟨((360,-645,-540),(780,36,477),(-315,-648,564)),0,6,16⟩
/-- Rotation entry 249 in the panel certificates modulo 61. -/
def e61_249 : Entry := ⟨((-720,-192,531),(-360,819,-192),(435,360,720)),0,6,18⟩
/-- Rotation entry 250 in the panel certificates modulo 61. -/
def e61_250 : Entry := ⟨((-540,-720,-165),(300,-27,-864),(-675,564,-252)),0,6,23⟩
/-- Rotation entry 251 in the panel certificates modulo 61. -/
def e61_251 : Entry := ⟨((-305,-610,610),(854,-305,122),(122,610,671)),3,2,0⟩
/-- Rotation entry 252 in the panel certificates modulo 61. -/
def e61_252 : Entry := ⟨((-900,165,0),(0,0,-915),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 253 in the panel certificates modulo 61. -/
def e61_253 : Entry := ⟨((-915,0,0),(0,165,900),(0,-900,165)),0,0,29⟩
/-- Rotation entry 254 in the panel certificates modulo 61. -/
def e61_254 : Entry := ⟨((10,-910,-95),(-895,10,-190),(-190,-95,890)),3,0,4⟩
/-- Rotation entry 255 in the panel certificates modulo 61. -/
def e61_255 : Entry := ⟨((-95,-910,10),(-890,95,190),(190,-10,895)),3,0,15⟩
/-- Rotation entry 256 in the panel certificates modulo 61. -/
def e61_256 : Entry := ⟨((190,-865,-230),(-815,-70,-410),(370,290,-785)),3,0,23⟩
/-- Rotation entry 257 in the panel certificates modulo 61. -/
def e61_257 : Entry := ⟨((-385,310,770),(490,770,-65),(670,-385,490)),3,0,26⟩
/-- Rotation entry 258 in the panel certificates modulo 61. -/
def e61_258 : Entry := ⟨((470,-710,335),(10,-385,-830),(-785,-430,190)),3,0,36⟩
/-- Rotation entry 259 in the panel certificates modulo 61. -/
def e61_259 : Entry := ⟨((-190,370,815),(-865,-290,-70),(230,-785,410)),3,0,42⟩
/-- Rotation entry 260 in the panel certificates modulo 61. -/
def e61_260 : Entry := ⟨((-175,-710,-550),(-290,575,-650),(-850,-50,335)),3,0,43⟩
/-- Rotation entry 261 in the panel certificates modulo 61. -/
def e61_261 : Entry := ⟨((-50,-850,-335),(-575,290,-650),(-710,-175,550)),3,0,54⟩
/-- Rotation entry 262 in the panel certificates modulo 61. -/
def e61_262 : Entry := ⟨((-815,-190,370),(-410,230,-785),(70,-865,-290)),3,0,62⟩
/-- Rotation entry 263 in the panel certificates modulo 61. -/
def e61_263 : Entry := ⟨((-435,-360,-720),(792,-45,-456),(144,-840,333)),0,3,18⟩
/-- Rotation entry 264 in the panel certificates modulo 61. -/
def e61_264 : Entry := ⟨((-720,-360,435),(-165,-540,-720),(-540,645,-360)),0,0,4⟩
/-- Rotation entry 265 in the panel certificates modulo 61. -/
def e61_265 : Entry := ⟨((-360,-780,315),(840,-315,180),(45,-360,-840)),0,0,62⟩
/-- Rotation entry 266 in the panel certificates modulo 61. -/
def e61_266 : Entry := ⟨((-50,-575,-710),(850,-290,175),(-335,-650,550)),1,0,23⟩
/-- Rotation entry 267 in the panel certificates modulo 61. -/
def e61_267 : Entry := ⟨((190,-545,-710),(-655,410,-490),(-610,-610,305)),1,0,43⟩
/-- Rotation entry 268 in the panel certificates modulo 61. -/
def e61_268 : Entry := ⟨((-540,-645,360),(300,216,837),(-675,612,84)),0,6,9⟩
/-- Rotation entry 269 in the panel certificates modulo 61. -/
def e61_269 : Entry := ⟨((122,-854,305),(-610,-305,-610),(671,-122,-610)),3,1,0⟩
/-- Rotation entry 270 in the panel certificates modulo 61. -/
def e61_270 : Entry := ⟨((-165,-540,720),(540,-645,-360),(720,360,435)),0,0,5⟩
/-- Rotation entry 271 in the panel certificates modulo 61. -/
def e61_271 : Entry := ⟨((-710,-470,-335),(385,10,-830),(430,-785,190)),1,0,52⟩
/-- Rotation entry 272 in the panel certificates modulo 61. -/
def e61_272 : Entry := ⟨((-850,-335,50),(-290,650,-575),(-175,550,710)),3,0,52⟩
/-- Rotation entry 273 in the panel certificates modulo 61. -/
def e61_273 : Entry := ⟨((720,-540,-165),(-132,99,-900),(-549,-732,0)),0,1,18⟩
/-- Rotation entry 274 in the panel certificates modulo 61. -/
def e61_274 : Entry := ⟨((-360,-780,-315),(468,99,-780),(699,-468,360)),0,1,36⟩
/-- Rotation entry 275 in the panel certificates modulo 61. -/
def e61_275 : Entry := ⟨((-756,-408,315),(-483,756,-180),(180,315,840)),0,1,54⟩
/-- Rotation entry 276 in the panel certificates modulo 61. -/
def e61_276 : Entry := ⟨((-360,-315,780),(699,360,468),(-468,780,99)),0,3,38⟩
/-- Rotation entry 277 in the panel certificates modulo 61. -/
def e61_277 : Entry := ⟨((0,-732,-549),(-165,540,-720),(-900,-99,132)),0,6,8⟩
/-- Rotation entry 278 in the panel certificates modulo 61. -/
def e61_278 : Entry := ⟨((-720,-192,531),(435,360,720),(-360,819,-192)),0,6,18⟩
/-- Rotation entry 279 in the panel certificates modulo 61. -/
def e61_279 : Entry := ⟨((-70,-598,689),(-910,95,-10),(65,686,602)),1,6,26⟩
/-- Rotation entry 280 in the panel certificates modulo 61. -/
def e61_280 : Entry := ⟨((641,-650,62),(-538,-575,-466),(-370,-290,785)),3,3,23⟩
/-- Rotation entry 281 in the panel certificates modulo 61. -/
def e61_281 : Entry := ⟨((-645,-360,-540),(-540,720,165),(360,435,-720)),0,0,26⟩
/-- Rotation entry 282 in the panel certificates modulo 61. -/
def e61_282 : Entry := ⟨((-915,0,0),(0,-165,900),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 283 in the panel certificates modulo 61. -/
def e61_283 : Entry := ⟨((-360,-780,-315),(840,-315,-180),(-45,360,-840)),0,0,36⟩
/-- Rotation entry 284 in the panel certificates modulo 61. -/
def e61_284 : Entry := ⟨((-780,-315,-360),(315,180,-840),(-360,840,45)),0,0,43⟩
/-- Rotation entry 285 in the panel certificates modulo 61. -/
def e61_285 : Entry := ⟨((-675,-300,-540),(300,540,-675),(540,-675,-300)),0,0,48⟩
/-- Rotation entry 286 in the panel certificates modulo 61. -/
def e61_286 : Entry := ⟨((-360,-45,-840),(-780,360,315),(-315,-840,180)),0,0,52⟩
/-- Rotation entry 287 in the panel certificates modulo 61. -/
def e61_287 : Entry := ⟨((-815,-370,190),(70,290,865),(-410,785,-230)),3,0,38⟩
/-- Rotation entry 288 in the panel certificates modulo 61. -/
def e61_288 : Entry := ⟨((610,-610,-305),(-545,-190,-710),(-410,-655,490)),3,0,55⟩
/-- Rotation entry 289 in the panel certificates modulo 61. -/
def e61_289 : Entry := ⟨((-865,70,290),(190,815,370),(230,-410,785)),3,0,57⟩
/-- Rotation entry 290 in the panel certificates modulo 61. -/
def e61_290 : Entry := ⟨((650,-575,290),(335,-50,-850),(-550,-710,-175)),3,0,60⟩
/-- Rotation entry 291 in the panel certificates modulo 61. -/
def e61_291 : Entry := ⟨((564,-648,315),(-477,-36,780),(-540,-645,-360)),0,1,8⟩
/-- Rotation entry 292 in the panel certificates modulo 61. -/
def e61_292 : Entry := ⟨((-756,-483,180),(-315,180,-840),(-408,756,315)),0,1,42⟩
/-- Rotation entry 293 in the panel certificates modulo 61. -/
def e61_293 : Entry := ⟨((-456,45,-792),(-720,360,435),(-333,-840,144)),0,3,8⟩
/-- Rotation entry 294 in the panel certificates modulo 61. -/
def e61_294 : Entry := ⟨((-216,45,888),(813,-360,216),(-360,-840,-45)),0,3,42⟩
/-- Rotation entry 295 in the panel certificates modulo 61. -/
def e61_295 : Entry := ⟨((-360,-645,540),(-837,216,-300),(84,-612,-675)),0,4,18⟩
/-- Rotation entry 296 in the panel certificates modulo 61. -/
def e61_296 : Entry := ⟨((-477,-564,-540),(-36,648,-645),(-780,315,360)),0,4,42⟩
/-- Rotation entry 297 in the panel certificates modulo 61. -/
def e61_297 : Entry := ⟨((564,-27,720),(-675,300,540),(-252,-864,165)),0,4,49⟩
/-- Rotation entry 298 in the panel certificates modulo 61. -/
def e61_298 : Entry := ⟨((0,-732,-549),(-165,540,-720),(900,99,-132)),0,6,8⟩
/-- Rotation entry 299 in the panel certificates modulo 61. -/
def e61_299 : Entry := ⟨((-435,360,720),(720,-192,531),(-360,-819,192)),0,6,15⟩
/-- Rotation entry 300 in the panel certificates modulo 61. -/
def e61_300 : Entry := ⟨((315,-180,840),(840,252,-261),(180,-861,-252)),0,6,42⟩
/-- Rotation entry 301 in the panel certificates modulo 61. -/
def e61_301 : Entry := ⟨((-840,-45,-360),(180,-840,-315),(-315,-360,780)),0,0,45⟩
/-- Rotation entry 302 in the panel certificates modulo 61. -/
def e61_302 : Entry := ⟨((-890,95,190),(95,910,-10),(-190,10,-895)),3,0,15⟩
/-- Rotation entry 303 in the panel certificates modulo 61. -/
def e61_303 : Entry := ⟨((-815,-70,-410),(190,-865,-230),(-370,-290,785)),3,0,23⟩
/-- Rotation entry 304 in the panel certificates modulo 61. -/
def e61_304 : Entry := ⟨((-865,-290,-70),(-190,370,815),(-230,785,-410)),3,0,42⟩
/-- Rotation entry 305 in the panel certificates modulo 61. -/
def e61_305 : Entry := ⟨((-410,-655,490),(610,-610,-305),(545,190,710)),3,0,55⟩
/-- Rotation entry 306 in the panel certificates modulo 61. -/
def e61_306 : Entry := ⟨((192,-819,-360),(-531,192,-720),(720,360,-435)),0,1,4⟩
/-- Rotation entry 307 in the panel certificates modulo 61. -/
def e61_307 : Entry := ⟨((-477,-36,780),(-564,648,-315),(540,645,360)),0,1,8⟩
/-- Rotation entry 308 in the panel certificates modulo 61. -/
def e61_308 : Entry := ⟨((333,-840,-144),(456,45,792),(720,360,-435)),0,3,4⟩
/-- Rotation entry 309 in the panel certificates modulo 61. -/
def e61_309 : Entry := ⟨((-477,36,780),(-540,645,-360),(-564,-648,-315)),0,4,4⟩
/-- Rotation entry 310 in the panel certificates modulo 61. -/
def e61_310 : Entry := ⟨((-300,216,837),(540,-645,360),(-675,-612,-84)),0,6,4⟩
/-- Rotation entry 311 in the panel certificates modulo 61. -/
def e61_311 : Entry := ⟨((-315,180,-840),(780,-315,-360),(-360,-840,-45)),0,0,42⟩
/-- Rotation entry 312 in the panel certificates modulo 61. -/
def e61_312 : Entry := ⟨((-531,-192,-720),(192,819,-360),(720,-360,-435)),0,4,8⟩
/-- Rotation entry 313 in the panel certificates modulo 61. -/
def e61_313 : Entry := ⟨((-385,-830,-10),(430,-190,-785),(710,-335,470)),3,0,53⟩
/-- Rotation entry 314 in the panel certificates modulo 61. -/
def e61_314 : Entry := ⟨((-645,-360,-540),(-648,315,564),(36,-780,477)),0,3,26⟩
/-- Rotation entry 315 in the panel certificates modulo 61. -/
def e61_315 : Entry := ⟨((673,-550,286),(286,650,577),(550,335,-650)),3,3,8⟩
/-- Rotation entry 316 in the panel certificates modulo 61. -/
def e61_316 : Entry := ⟨((216,-837,300),(-612,84,675),(645,360,540)),0,1,26⟩
/-- Rotation entry 317 in the panel certificates modulo 61. -/
def e61_317 : Entry := ⟨((531,192,720),(720,-360,-435),(-192,-819,360)),0,4,8⟩
/-- Rotation entry 318 in the panel certificates modulo 61. -/
def e61_318 : Entry := ⟨((540,-720,-165),(732,549,0),(-99,132,-900)),0,4,26⟩
/-- Rotation entry 319 in the panel certificates modulo 61. -/
def e61_319 : Entry := ⟨((-840,360,45),(45,216,-888),(-360,-813,-216)),0,6,54⟩
/-- Rotation entry 320 in the panel certificates modulo 61. -/
def e61_320 : Entry := ⟨((610,-305,610),(122,854,305),(-671,-122,610)),1,4,0⟩
/-- Rotation entry 321 in the panel certificates modulo 61. -/
def e61_321 : Entry := ⟨((-780,315,360),(360,840,45),(315,-180,840)),0,0,42⟩
/-- Rotation entry 322 in the panel certificates modulo 61. -/
def e61_322 : Entry := ⟨((-575,-650,-290),(50,335,-850),(-710,550,175)),1,0,58⟩
/-- Rotation entry 323 in the panel certificates modulo 61. -/
def e61_323 : Entry := ⟨((-190,-785,-430),(-335,470,-710),(-830,-10,385)),3,0,58⟩
/-- Rotation entry 324 in the panel certificates modulo 61. -/
def e61_324 : Entry := ⟨((477,-564,540),(780,315,-360),(-36,-648,-645)),0,1,53⟩
/-- Rotation entry 325 in the panel certificates modulo 61. -/
def e61_325 : Entry := ⟨((-720,-333,-456),(435,144,-792),(-360,840,-45)),0,6,53⟩
/-- Rotation entry 326 in the panel certificates modulo 61. -/
def e61_326 : Entry := ⟨((175,-850,-290),(-14,-298,865),(-898,-161,-70)),3,4,8⟩
/-- Rotation entry 327 in the panel certificates modulo 61. -/
def e61_327 : Entry := ⟨((494,-767,-70),(770,490,65),(-17,-94,910)),3,4,18⟩
/-- Rotation entry 328 in the panel certificates modulo 61. -/
def e61_328 : Entry := ⟨((-430,-385,710),(-190,830,335),(785,-10,470)),1,0,49⟩
/-- Rotation entry 329 in the panel certificates modulo 61. -/
def e61_329 : Entry := ⟨((-830,385,10),(335,710,470),(-190,-430,785)),1,0,55⟩
/-- Rotation entry 330 in the panel certificates modulo 61. -/
def e61_330 : Entry := ⟨((-655,-490,410),(-190,710,545),(-610,305,-610)),1,0,57⟩
/-- Rotation entry 331 in the panel certificates modulo 61. -/
def e61_331 : Entry := ⟨((192,-819,-360),(720,360,-435),(-531,192,-720)),0,1,4⟩
/-- Rotation entry 332 in the panel certificates modulo 61. -/
def e61_332 : Entry := ⟨((-732,549,0),(0,0,915),(-549,-732,0)),0,1,0⟩
/-- Rotation entry 333 in the panel certificates modulo 61. -/
def e61_333 : Entry := ⟨((165,0,900),(900,0,-165),(0,-915,0)),0,0,6⟩
/-- Rotation entry 334 in the panel certificates modulo 61. -/
def e61_334 : Entry := ⟨((-385,10,830),(430,785,190),(-710,470,-335)),3,0,39⟩
/-- Rotation entry 335 in the panel certificates modulo 61. -/
def e61_335 : Entry := ⟨((540,-645,360),(-720,-360,435),(-165,-540,-720)),0,0,4⟩
/-- Rotation entry 336 in the panel certificates modulo 61. -/
def e61_336 : Entry := ⟨((540,-645,-360),(-165,-540,720),(-720,-360,-435)),0,0,5⟩
/-- Rotation entry 337 in the panel certificates modulo 61. -/
def e61_337 : Entry := ⟨((-540,-165,-720),(360,720,-435),(-645,540,360)),0,0,21⟩
/-- Rotation entry 338 in the panel certificates modulo 61. -/
def e61_338 : Entry := ⟨((-360,45,-840),(-315,840,180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 339 in the panel certificates modulo 61. -/
def e61_339 : Entry := ⟨((-315,-180,-840),(360,-840,45),(-780,-315,360)),0,0,53⟩
/-- Rotation entry 340 in the panel certificates modulo 61. -/
def e61_340 : Entry := ⟨((-699,-468,360),(-360,780,315),(-468,99,-780)),0,4,37⟩
/-- Rotation entry 341 in the panel certificates modulo 61. -/
def e61_341 : Entry := ⟨((-732,0,-549),(0,915,0),(549,0,-732)),0,3,0⟩
/-- Rotation entry 342 in the panel certificates modulo 61. -/
def e61_342 : Entry := ⟨((-720,-360,435),(540,-645,360),(165,540,720)),0,0,4⟩
/-- Rotation entry 343 in the panel certificates modulo 61. -/
def e61_343 : Entry := ⟨((-720,-435,-360),(-165,720,-540),(540,-360,-645)),0,0,10⟩
/-- Rotation entry 344 in the panel certificates modulo 61. -/
def e61_344 : Entry := ⟨((-540,-675,300),(675,-300,540),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 345 in the panel certificates modulo 61. -/
def e61_345 : Entry := ⟨((-230,-865,190),(-785,290,370),(410,70,815)),3,0,2⟩
/-- Rotation entry 346 in the panel certificates modulo 61. -/
def e61_346 : Entry := ⟨((-190,-710,545),(-655,490,410),(-610,-305,-610)),3,0,46⟩
/-- Rotation entry 347 in the panel certificates modulo 61. -/
def e61_347 : Entry := ⟨((99,-732,540),(-132,-549,-720),(-900,0,165)),0,4,6⟩
/-- Rotation entry 348 in the panel certificates modulo 61. -/
def e61_348 : Entry := ⟨((-756,408,315),(180,-315,840),(-483,-756,-180)),0,4,41⟩
/-- Rotation entry 349 in the panel certificates modulo 61. -/
def e61_349 : Entry := ⟨((-675,-300,540),(540,-675,300),(300,540,675)),0,0,32⟩
/-- Rotation entry 350 in the panel certificates modulo 61. -/
def e61_350 : Entry := ⟨((-840,180,315),(45,840,-360),(360,315,780)),0,0,60⟩
/-- Rotation entry 351 in the panel certificates modulo 61. -/
def e61_351 : Entry := ⟨((-610,122,671),(-610,305,-610),(305,854,122)),1,5,0⟩
/-- Rotation entry 352 in the panel certificates modulo 61. -/
def e61_352 : Entry := ⟨((610,122,671),(610,305,-610),(-305,854,122)),4,5,0⟩
/-- Rotation entry 353 in the panel certificates modulo 61. -/
def e61_353 : Entry := ⟨((165,720,-540),(720,-435,-360),(540,360,645)),0,0,3⟩
/-- Rotation entry 354 in the panel certificates modulo 61. -/
def e61_354 : Entry := ⟨((-540,360,645),(165,-720,540),(-720,-435,-360)),0,0,10⟩
/-- Rotation entry 355 in the panel certificates modulo 61. -/
def e61_355 : Entry := ⟨((-435,720,360),(-360,-540,645),(720,165,540)),0,0,13⟩
/-- Rotation entry 356 in the panel certificates modulo 61. -/
def e61_356 : Entry := ⟨((720,540,-165),(-435,360,-720),(-360,645,540)),0,0,16⟩
/-- Rotation entry 357 in the panel certificates modulo 61. -/
def e61_357 : Entry := ⟨((-720,540,-165),(435,360,-720),(360,645,540)),0,0,17⟩
/-- Rotation entry 358 in the panel certificates modulo 61. -/
def e61_358 : Entry := ⟨((435,720,360),(360,-540,645),(-720,165,540)),0,0,20⟩
/-- Rotation entry 359 in the panel certificates modulo 61. -/
def e61_359 : Entry := ⟨((-645,540,360),(-360,-720,435),(540,165,720)),0,0,21⟩
/-- Rotation entry 360 in the panel certificates modulo 61. -/
def e61_360 : Entry := ⟨((-540,-165,720),(645,-540,360),(360,720,435)),0,0,22⟩
/-- Rotation entry 361 in the panel certificates modulo 61. -/
def e61_361 : Entry := ⟨((540,720,165),(645,-360,-540),(360,-435,720)),0,0,23⟩
/-- Rotation entry 362 in the panel certificates modulo 61. -/
def e61_362 : Entry := ⟨((-360,435,720),(-540,-720,165),(-645,360,-540)),0,0,24⟩
/-- Rotation entry 363 in the panel certificates modulo 61. -/
def e61_363 : Entry := ⟨((360,435,720),(540,-720,165),(645,360,-540)),0,0,25⟩
/-- Rotation entry 364 in the panel certificates modulo 61. -/
def e61_364 : Entry := ⟨((-540,720,165),(-645,-360,-540),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 365 in the panel certificates modulo 61. -/
def e61_365 : Entry := ⟨((540,-165,720),(-645,-540,360),(-360,720,435)),0,0,27⟩
/-- Rotation entry 366 in the panel certificates modulo 61. -/
def e61_366 : Entry := ⟨((645,540,360),(360,-720,435),(-540,165,720)),0,0,28⟩
/-- Rotation entry 367 in the panel certificates modulo 61. -/
def e61_367 : Entry := ⟨((0,165,900),(915,0,0),(0,900,-165)),0,0,29⟩
/-- Rotation entry 368 in the panel certificates modulo 61. -/
def e61_368 : Entry := ⟨((-540,300,675),(-675,-540,-300),(-300,675,-540)),0,0,31⟩
/-- Rotation entry 369 in the panel certificates modulo 61. -/
def e61_369 : Entry := ⟨((540,300,675),(675,-540,-300),(300,675,-540)),0,0,34⟩
/-- Rotation entry 370 in the panel certificates modulo 61. -/
def e61_370 : Entry := ⟨((-45,840,360),(-360,315,-780),(-840,-180,315)),0,0,35⟩
/-- Rotation entry 371 in the panel certificates modulo 61. -/
def e61_371 : Entry := ⟨((360,780,315),(-45,360,-840),(-840,315,180)),0,0,36⟩
/-- Rotation entry 372 in the panel certificates modulo 61. -/
def e61_372 : Entry := ⟨((-360,780,315),(45,360,-840),(840,315,180)),0,0,37⟩
/-- Rotation entry 373 in the panel certificates modulo 61. -/
def e61_373 : Entry := ⟨((45,840,360),(360,315,-780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 374 in the panel certificates modulo 61. -/
def e61_374 : Entry := ⟨((-315,840,180),(-360,45,-840),(780,360,-315)),0,0,39⟩
/-- Rotation entry 375 in the panel certificates modulo 61. -/
def e61_375 : Entry := ⟨((315,840,180),(360,45,-840),(-780,360,-315)),0,0,46⟩
/-- Rotation entry 376 in the panel certificates modulo 61. -/
def e61_376 : Entry := ⟨((-780,360,315),(-360,-45,-840),(315,840,-180)),0,0,52⟩
/-- Rotation entry 377 in the panel certificates modulo 61. -/
def e61_377 : Entry := ⟨((840,-315,180),(-360,-780,315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 378 in the panel certificates modulo 61. -/
def e61_378 : Entry := ⟨((710,575,50),(-175,290,-850),(-550,650,335)),1,0,2⟩
/-- Rotation entry 379 in the panel certificates modulo 61. -/
def e61_379 : Entry := ⟨((-770,310,385),(-490,-385,-670),(-65,-770,490)),1,0,11⟩
/-- Rotation entry 380 in the panel certificates modulo 61. -/
def e61_380 : Entry := ⟨((-545,-410,610),(-710,490,-305),(190,655,610)),1,0,12⟩
/-- Rotation entry 381 in the panel certificates modulo 61. -/
def e61_381 : Entry := ⟨((-95,10,910),(-890,190,-95),(-190,-895,-10)),1,0,14⟩
/-- Rotation entry 382 in the panel certificates modulo 61. -/
def e61_382 : Entry := ⟨((-410,655,490),(610,610,-305),(-545,190,-710)),1,0,44⟩
/-- Rotation entry 383 in the panel certificates modulo 61. -/
def e61_383 : Entry := ⟨((335,470,710),(-190,785,-430),(830,-10,-385)),1,0,45⟩
/-- Rotation entry 384 in the panel certificates modulo 61. -/
def e61_384 : Entry := ⟨((335,830,-190),(-470,10,-785),(-710,385,430)),1,0,47⟩
/-- Rotation entry 385 in the panel certificates modulo 61. -/
def e61_385 : Entry := ⟨((70,910,-65),(65,-70,-910),(910,-65,70)),1,0,50⟩
/-- Rotation entry 386 in the panel certificates modulo 61. -/
def e61_386 : Entry := ⟨((-410,490,655),(-545,-710,190),(610,-305,610)),1,0,51⟩
/-- Rotation entry 387 in the panel certificates modulo 61. -/
def e61_387 : Entry := ⟨((230,785,410),(-865,290,-70),(-190,-370,815)),1,0,53⟩
/-- Rotation entry 388 in the panel certificates modulo 61. -/
def e61_388 : Entry := ⟨((-175,710,-550),(-850,50,335),(290,575,650)),1,0,56⟩
/-- Rotation entry 389 in the panel certificates modulo 61. -/
def e61_389 : Entry := ⟨((575,650,290),(710,-550,-175),(50,335,-850)),1,0,58⟩
/-- Rotation entry 390 in the panel certificates modulo 61. -/
def e61_390 : Entry := ⟨((-10,-385,830),(-470,-710,-335),(785,-430,-190)),1,0,59⟩
/-- Rotation entry 391 in the panel certificates modulo 61. -/
def e61_391 : Entry := ⟨((545,-410,610),(710,490,-305),(-190,655,610)),4,0,1⟩
/-- Rotation entry 392 in the panel certificates modulo 61. -/
def e61_392 : Entry := ⟨((770,310,385),(490,-385,-670),(65,-770,490)),4,0,2⟩
/-- Rotation entry 393 in the panel certificates modulo 61. -/
def e61_393 : Entry := ⟨((-710,575,50),(175,290,-850),(550,650,335)),4,0,11⟩
/-- Rotation entry 394 in the panel certificates modulo 61. -/
def e61_394 : Entry := ⟨((770,-65,490),(385,-490,-670),(310,770,-385)),4,0,14⟩
/-- Rotation entry 395 in the panel certificates modulo 61. -/
def e61_395 : Entry := ⟨((95,10,910),(890,190,-95),(190,-895,-10)),4,0,19⟩
/-- Rotation entry 396 in the panel certificates modulo 61. -/
def e61_396 : Entry := ⟨((-335,470,710),(190,785,-430),(-830,-10,-385)),4,0,40⟩
/-- Rotation entry 397 in the panel certificates modulo 61. -/
def e61_397 : Entry := ⟨((410,655,490),(-610,610,-305),(545,190,-710)),4,0,41⟩
/-- Rotation entry 398 in the panel certificates modulo 61. -/
def e61_398 : Entry := ⟨((430,-190,785),(-710,335,470),(385,830,-10)),4,0,43⟩
/-- Rotation entry 399 in the panel certificates modulo 61. -/
def e61_399 : Entry := ⟨((-70,910,-65),(-65,-70,-910),(-910,-65,70)),4,0,47⟩
/-- Rotation entry 400 in the panel certificates modulo 61. -/
def e61_400 : Entry := ⟨((-335,830,-190),(470,10,-785),(710,385,430)),4,0,50⟩
/-- Rotation entry 401 in the panel certificates modulo 61. -/
def e61_401 : Entry := ⟨((-575,650,290),(-710,-550,-175),(-50,335,-850)),4,0,51⟩
/-- Rotation entry 402 in the panel certificates modulo 61. -/
def e61_402 : Entry := ⟨((190,-370,815),(230,-785,-410),(865,290,-70)),4,0,56⟩
/-- Rotation entry 403 in the panel certificates modulo 61. -/
def e61_403 : Entry := ⟨((410,490,655),(545,-710,190),(-610,-305,610)),4,0,58⟩
/-- Rotation entry 404 in the panel certificates modulo 61. -/
def e61_404 : Entry := ⟨((335,850,-50),(650,-290,-575),(-550,175,-710)),4,0,59⟩
/-- Rotation entry 405 in the panel certificates modulo 61. -/
def e61_405 : Entry := ⟨((-165,900,0),(-540,-99,732),(720,132,549)),0,6,12⟩
/-- Rotation entry 406 in the panel certificates modulo 61. -/
def e61_406 : Entry := ⟨((315,-360,780),(-780,-468,99),(-360,699,468)),0,6,40⟩
/-- Rotation entry 407 in the panel certificates modulo 61. -/
def e61_407 : Entry := ⟨((-315,780,360),(-780,-99,-468),(360,468,-699)),0,6,41⟩
/-- Rotation entry 408 in the panel certificates modulo 61. -/
def e61_408 : Entry := ⟨((315,780,360),(780,-99,-468),(-360,468,-699)),0,6,44⟩
/-- Rotation entry 409 in the panel certificates modulo 61. -/
def e61_409 : Entry := ⟨((-315,-360,780),(780,-468,99),(360,699,468)),0,6,45⟩
/-- Rotation entry 410 in the panel certificates modulo 61. -/
def e61_410 : Entry := ⟨((-360,840,-45),(-720,-333,-456),(-435,-144,792)),0,6,53⟩
/-- Rotation entry 411 in the panel certificates modulo 61. -/
def e61_411 : Entry := ⟨((-310,770,-385),(385,-242,-794),(770,431,242)),1,6,19⟩
/-- Rotation entry 412 in the panel certificates modulo 61. -/
def e61_412 : Entry := ⟨((-470,367,694),(10,-806,433),(-785,-230,-410)),1,6,54⟩
/-- Rotation entry 413 in the panel certificates modulo 61. -/
def e61_413 : Entry := ⟨((540,-360,645),(165,-720,-540),(-720,-435,360)),0,0,11⟩
/-- Rotation entry 414 in the panel certificates modulo 61. -/
def e61_414 : Entry := ⟨((645,360,540),(-540,720,165),(360,435,-720)),0,0,26⟩
/-- Rotation entry 415 in the panel certificates modulo 61. -/
def e61_415 : Entry := ⟨((360,-840,45),(-780,-315,360),(315,180,840)),0,0,53⟩
/-- Rotation entry 416 in the panel certificates modulo 61. -/
def e61_416 : Entry := ⟨((180,315,840),(315,780,-360),(-840,360,45)),0,0,54⟩
/-- Rotation entry 417 in the panel certificates modulo 61. -/
def e61_417 : Entry := ⟨((-180,315,840),(-315,780,-360),(840,360,45)),0,0,55⟩
/-- Rotation entry 418 in the panel certificates modulo 61. -/
def e61_418 : Entry := ⟨((780,-315,360),(-360,-840,45),(315,-180,-840)),0,0,56⟩
/-- Rotation entry 419 in the panel certificates modulo 61. -/
def e61_419 : Entry := ⟨((-310,-385,770),(-385,-670,-490),(770,-490,65)),1,0,16⟩
/-- Rotation entry 420 in the panel certificates modulo 61. -/
def e61_420 : Entry := ⟨((190,10,895),(-95,910,10),(-890,-95,190)),1,0,17⟩
/-- Rotation entry 421 in the panel certificates modulo 61. -/
def e61_421 : Entry := ⟨((385,-770,310),(-490,65,770),(670,490,385)),1,0,27⟩
/-- Rotation entry 422 in the panel certificates modulo 61. -/
def e61_422 : Entry := ⟨((370,-815,190),(290,-70,-865),(-785,-410,-230)),1,0,40⟩
/-- Rotation entry 423 in the panel certificates modulo 61. -/
def e61_423 : Entry := ⟨((50,-850,335),(-575,-290,-650),(-710,175,550)),1,0,41⟩
/-- Rotation entry 424 in the panel certificates modulo 61. -/
def e61_424 : Entry := ⟨((610,-305,610),(410,-490,-655),(-545,-710,190)),1,0,51⟩
/-- Rotation entry 425 in the panel certificates modulo 61. -/
def e61_425 : Entry := ⟨((710,-550,-175),(575,650,290),(-50,-335,850)),1,0,58⟩
/-- Rotation entry 426 in the panel certificates modulo 61. -/
def e61_426 : Entry := ⟨((900,-165,0),(99,540,-732),(132,720,549)),0,3,1⟩
/-- Rotation entry 427 in the panel certificates modulo 61. -/
def e61_427 : Entry := ⟨((252,165,864),(-564,720,27),(675,540,-300)),0,3,50⟩
/-- Rotation entry 428 in the panel certificates modulo 61. -/
def e61_428 : Entry := ⟨((-529,-190,722),(-190,890,95),(-722,-95,-554)),1,3,3⟩
/-- Rotation entry 429 in the panel certificates modulo 61. -/
def e61_429 : Entry := ⟨((-290,-785,370),(865,-230,190),(-70,410,815)),1,0,20⟩
/-- Rotation entry 430 in the panel certificates modulo 61. -/
def e61_430 : Entry := ⟨((-70,-865,290),(-410,-230,-785),(815,-190,-370)),1,0,37⟩
/-- Rotation entry 431 in the panel certificates modulo 61. -/
def e61_431 : Entry := ⟨((36,780,477),(-645,360,-540),(-648,-315,564)),0,3,24⟩
/-- Rotation entry 432 in the panel certificates modulo 61. -/
def e61_432 : Entry := ⟨((-192,-720,531),(-360,-435,-720),(-819,360,192)),0,3,25⟩
/-- Rotation entry 433 in the panel certificates modulo 61. -/
def e61_433 : Entry := ⟨((-540,-720,165),(-360,435,720),(645,-360,540)),0,0,24⟩
/-- Rotation entry 434 in the panel certificates modulo 61. -/
def e61_434 : Entry := ⟨((0,165,900),(-915,0,0),(0,900,-165)),0,0,29⟩
/-- Rotation entry 435 in the panel certificates modulo 61. -/
def e61_435 : Entry := ⟨((540,300,675),(300,675,-540),(675,-540,-300)),0,0,34⟩
/-- Rotation entry 436 in the panel certificates modulo 61. -/
def e61_436 : Entry := ⟨((410,-70,815),(-785,-290,370),(-230,865,190)),1,0,10⟩
/-- Rotation entry 437 in the panel certificates modulo 61. -/
def e61_437 : Entry := ⟨((290,-850,-175),(650,335,-550),(575,50,710)),1,0,15⟩
/-- Rotation entry 438 in the panel certificates modulo 61. -/
def e61_438 : Entry := ⟨((670,490,385),(-490,65,770),(385,-770,310)),1,0,27⟩
/-- Rotation entry 439 in the panel certificates modulo 61. -/
def e61_439 : Entry := ⟨((95,-190,890),(-910,-10,95),(-10,-895,-190)),1,0,28⟩
/-- Rotation entry 440 in the panel certificates modulo 61. -/
def e61_440 : Entry := ⟨((-385,-430,710),(-830,190,-335),(-10,785,470)),1,0,31⟩
/-- Rotation entry 441 in the panel certificates modulo 61. -/
def e61_441 : Entry := ⟨((910,70,-65),(-65,910,70),(70,-65,910)),1,0,33⟩
/-- Rotation entry 442 in the panel certificates modulo 61. -/
def e61_442 : Entry := ⟨((-70,-910,65),(65,-70,-910),(910,-65,70)),1,0,50⟩
/-- Rotation entry 443 in the panel certificates modulo 61. -/
def e61_443 : Entry := ⟨((-564,-315,648),(-540,-360,-645),(477,-780,36)),0,2,3⟩
/-- Rotation entry 444 in the panel certificates modulo 61. -/
def e61_444 : Entry := ⟨((-699,360,468),(-468,-780,-99),(360,-315,780)),0,2,35⟩
/-- Rotation entry 445 in the panel certificates modulo 61. -/
def e61_445 : Entry := ⟨((840,-360,45),(-333,-720,456),(144,435,792)),0,2,44⟩
/-- Rotation entry 446 in the panel certificates modulo 61. -/
def e61_446 : Entry := ⟨((813,-360,-216),(360,840,-45),(216,-45,888)),0,2,56⟩
/-- Rotation entry 447 in the panel certificates modulo 61. -/
def e61_447 : Entry := ⟨((410,-70,815),(230,-865,-190),(785,290,-370)),1,0,10⟩
/-- Rotation entry 448 in the panel certificates modulo 61. -/
def e61_448 : Entry := ⟨((370,-815,190),(290,-70,-865),(785,410,230)),1,0,40⟩
/-- Rotation entry 449 in the panel certificates modulo 61. -/
def e61_449 : Entry := ⟨((290,575,650),(-850,50,335),(-175,710,-550)),1,0,56⟩
/-- Rotation entry 450 in the panel certificates modulo 61. -/
def e61_450 : Entry := ⟨((-410,-70,815),(-230,-865,-190),(-785,290,-370)),4,0,3⟩
/-- Rotation entry 451 in the panel certificates modulo 61. -/
def e61_451 : Entry := ⟨((-190,10,895),(95,910,10),(890,-95,190)),4,0,16⟩
/-- Rotation entry 452 in the panel certificates modulo 61. -/
def e61_452 : Entry := ⟨((310,-385,770),(385,-670,-490),(-770,-490,65)),4,0,17⟩
/-- Rotation entry 453 in the panel certificates modulo 61. -/
def e61_453 : Entry := ⟨((370,785,290),(190,230,-865),(815,-410,70)),4,0,27⟩
/-- Rotation entry 454 in the panel certificates modulo 61. -/
def e61_454 : Entry := ⟨((305,610,610),(710,190,-545),(-490,655,-410)),4,0,37⟩
/-- Rotation entry 455 in the panel certificates modulo 61. -/
def e61_455 : Entry := ⟨((-190,-815,370),(230,-410,-785),(865,-70,290)),4,0,39⟩
/-- Rotation entry 456 in the panel certificates modulo 61. -/
def e61_456 : Entry := ⟨((-50,-850,335),(575,-290,-650),(710,175,550)),4,0,44⟩
/-- Rotation entry 457 in the panel certificates modulo 61. -/
def e61_457 : Entry := ⟨((-230,785,410),(865,290,-70),(190,-370,815)),4,0,56⟩
/-- Rotation entry 458 in the panel certificates modulo 61. -/
def e61_458 : Entry := ⟨((-610,-305,610),(-410,-490,-655),(545,-710,190)),4,0,58⟩
/-- Rotation entry 459 in the panel certificates modulo 61. -/
def e61_459 : Entry := ⟨((564,-315,648),(540,-360,-645),(-477,-780,36)),0,3,10⟩
/-- Rotation entry 460 in the panel certificates modulo 61. -/
def e61_460 : Entry := ⟨((-99,540,732),(-132,720,-549),(900,165,0)),0,3,12⟩
/-- Rotation entry 461 in the panel certificates modulo 61. -/
def e61_461 : Entry := ⟨((612,-675,84),(645,540,-360),(216,300,837)),0,3,27⟩
/-- Rotation entry 462 in the panel certificates modulo 61. -/
def e61_462 : Entry := ⟨((675,-540,300),(612,645,-216),(-84,360,837)),0,3,47⟩
/-- Rotation entry 463 in the panel certificates modulo 61. -/
def e61_463 : Entry := ⟨((315,360,780),(564,540,-477),(-648,645,-36)),0,3,51⟩
/-- Rotation entry 464 in the panel certificates modulo 61. -/
def e61_464 : Entry := ⟨((-180,-840,315),(-756,315,408),(483,180,756)),0,3,58⟩
/-- Rotation entry 465 in the panel certificates modulo 61. -/
def e61_465 : Entry := ⟨((850,-335,-50),(337,850,34),(34,-50,913)),1,3,39⟩
/-- Rotation entry 466 in the panel certificates modulo 61. -/
def e61_466 : Entry := ⟨((192,-360,819),(531,720,192),(720,-435,-360)),0,3,3⟩
/-- Rotation entry 467 in the panel certificates modulo 61. -/
def e61_467 : Entry := ⟨((-192,-720,531),(-819,360,192),(-360,-435,-720)),0,3,25⟩
/-- Rotation entry 468 in the panel certificates modulo 61. -/
def e61_468 : Entry := ⟨((-216,-360,813),(45,-840,-360),(-888,45,-216)),0,3,35⟩
/-- Rotation entry 469 in the panel certificates modulo 61. -/
def e61_469 : Entry := ⟨((99,780,468),(-468,-360,699),(780,-315,360)),0,3,56⟩
/-- Rotation entry 470 in the panel certificates modulo 61. -/
def e61_470 : Entry := ⟨((-540,300,675),(-300,675,-540),(-675,-540,-300)),0,0,31⟩
/-- Rotation entry 471 in the panel certificates modulo 61. -/
def e61_471 : Entry := ⟨((-360,-840,45),(780,-315,360),(-315,180,840)),0,0,56⟩
/-- Rotation entry 472 in the panel certificates modulo 61. -/
def e61_472 : Entry := ⟨((410,-610,545),(655,610,190),(490,-305,-710)),1,0,6⟩
/-- Rotation entry 473 in the panel certificates modulo 61. -/
def e61_473 : Entry := ⟨((99,540,732),(132,720,-549),(-900,165,0)),0,2,1⟩
/-- Rotation entry 474 in the panel certificates modulo 61. -/
def e61_474 : Entry := ⟨((-36,780,477),(645,360,-540),(648,-315,564)),0,2,25⟩
/-- Rotation entry 475 in the panel certificates modulo 61. -/
def e61_475 : Entry := ⟨((-531,-720,-192),(720,-435,-360),(192,-360,819)),0,3,3⟩
/-- Rotation entry 476 in the panel certificates modulo 61. -/
def e61_476 : Entry := ⟨((-612,-675,-84),(645,-540,-360),(216,-300,837)),0,3,21⟩
/-- Rotation entry 477 in the panel certificates modulo 61. -/
def e61_477 : Entry := ⟨((881,-190,158),(-50,-710,-575),(-242,-545,694)),1,2,21⟩
/-- Rotation entry 478 in the panel certificates modulo 61. -/
def e61_478 : Entry := ⟨((-622,-10,671),(-655,-190,-610),(146,-895,122)),1,3,1⟩
/-- Rotation entry 479 in the panel certificates modulo 61. -/
def e61_479 : Entry := ⟨((682,-545,274),(610,610,-305),(1,-410,-818)),1,3,44⟩
/-- Rotation entry 480 in the panel certificates modulo 61. -/
def e61_480 : Entry := ⟨((-230,-865,-190),(-410,-70,815),(785,-290,370)),4,0,3⟩
/-- Rotation entry 481 in the panel certificates modulo 61. -/
def e61_481 : Entry := ⟨((895,-190,-10),(10,95,-910),(-190,-890,-95)),4,0,10⟩
/-- Rotation entry 482 in the panel certificates modulo 61. -/
def e61_482 : Entry := ⟨((374,-815,-182),(518,70,751),(-655,-410,490)),4,3,42⟩
/-- Rotation entry 483 in the panel certificates modulo 61. -/
def e61_483 : Entry := ⟨((540,360,645),(-165,-720,540),(720,-435,-360)),0,0,3⟩
/-- Rotation entry 484 in the panel certificates modulo 61. -/
def e61_484 : Entry := ⟨((-165,720,-540),(-720,-435,-360),(-540,360,645)),0,0,10⟩
/-- Rotation entry 485 in the panel certificates modulo 61. -/
def e61_485 : Entry := ⟨((780,360,315),(360,-45,-840),(-315,840,-180)),0,0,57⟩
/-- Rotation entry 486 in the panel certificates modulo 61. -/
def e61_486 : Entry := ⟨((-840,-315,180),(360,-780,315),(45,360,840)),0,0,59⟩
/-- Rotation entry 487 in the panel certificates modulo 61. -/
def e61_487 : Entry := ⟨((-770,-65,490),(-385,-490,-670),(-310,770,-385)),1,0,19⟩
/-- Rotation entry 488 in the panel certificates modulo 61. -/
def e61_488 : Entry := ⟨((-430,-190,785),(710,335,470),(-385,830,-10)),1,0,42⟩
/-- Rotation entry 489 in the panel certificates modulo 61. -/
def e61_489 : Entry := ⟨((-190,-370,815),(-230,-785,-410),(-865,290,-70)),1,0,53⟩
/-- Rotation entry 490 in the panel certificates modulo 61. -/
def e61_490 : Entry := ⟨((-335,850,-50),(-650,-290,-575),(550,175,-710)),1,0,62⟩
/-- Rotation entry 491 in the panel certificates modulo 61. -/
def e61_491 : Entry := ⟨((175,710,-550),(850,50,335),(-290,575,650)),4,0,53⟩
/-- Rotation entry 492 in the panel certificates modulo 61. -/
def e61_492 : Entry := ⟨((10,-385,830),(470,-710,-335),(-785,-430,-190)),4,0,62⟩
/-- Rotation entry 493 in the panel certificates modulo 61. -/
def e61_493 : Entry := ⟨((165,900,0),(540,-99,732),(-720,132,549)),0,6,1⟩
/-- Rotation entry 494 in the panel certificates modulo 61. -/
def e61_494 : Entry := ⟨((360,840,-45),(720,-333,-456),(435,-144,792)),0,6,56⟩
/-- Rotation entry 495 in the panel certificates modulo 61. -/
def e61_495 : Entry := ⟨((310,770,-385),(-385,-242,-794),(-770,431,242)),4,6,14⟩
/-- Rotation entry 496 in the panel certificates modulo 61. -/
def e61_496 : Entry := ⟨((470,367,694),(-10,-806,433),(785,-230,-410)),4,6,55⟩
/-- Rotation entry 497 in the panel certificates modulo 61. -/
def e61_497 : Entry := ⟨((-540,-360,645),(-165,-720,-540),(720,-435,360)),0,0,2⟩
/-- Rotation entry 498 in the panel certificates modulo 61. -/
def e61_498 : Entry := ⟨((-645,360,540),(540,720,165),(-360,435,-720)),0,0,23⟩
/-- Rotation entry 499 in the panel certificates modulo 61. -/
def e61_499 : Entry := ⟨((-540,720,165),(645,360,540),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 500 in the panel certificates modulo 61. -/
def e61_500 : Entry := ⟨((-370,785,290),(-190,230,-865),(-815,-410,70)),1,0,22⟩
/-- Rotation entry 501 in the panel certificates modulo 61. -/
def e61_501 : Entry := ⟨((-305,610,610),(-710,190,-545),(490,655,-410)),1,0,36⟩
/-- Rotation entry 502 in the panel certificates modulo 61. -/
def e61_502 : Entry := ⟨((190,-815,370),(-230,-410,-785),(-865,-70,290)),1,0,46⟩
/-- Rotation entry 503 in the panel certificates modulo 61. -/
def e61_503 : Entry := ⟨((70,-865,290),(410,-230,-785),(-815,-190,-370)),4,0,36⟩
/-- Rotation entry 504 in the panel certificates modulo 61. -/
def e61_504 : Entry := ⟨((-370,-815,190),(-290,-70,-865),(-785,410,230)),4,0,45⟩
/-- Rotation entry 505 in the panel certificates modulo 61. -/
def e61_505 : Entry := ⟨((-290,575,650),(850,50,335),(175,710,-550)),4,0,53⟩
/-- Rotation entry 506 in the panel certificates modulo 61. -/
def e61_506 : Entry := ⟨((-900,-165,0),(-99,540,-732),(-132,720,549)),0,2,12⟩
/-- Rotation entry 507 in the panel certificates modulo 61. -/
def e61_507 : Entry := ⟨((-612,-675,84),(-645,540,-360),(-216,300,837)),0,2,22⟩
/-- Rotation entry 508 in the panel certificates modulo 61. -/
def e61_508 : Entry := ⟨((-252,165,864),(564,720,27),(-675,540,-300)),0,2,47⟩
/-- Rotation entry 509 in the panel certificates modulo 61. -/
def e61_509 : Entry := ⟨((-675,-540,300),(-612,645,-216),(84,360,837)),0,2,50⟩
/-- Rotation entry 510 in the panel certificates modulo 61. -/
def e61_510 : Entry := ⟨((180,-840,315),(756,315,408),(-483,180,756)),0,2,51⟩
/-- Rotation entry 511 in the panel certificates modulo 61. -/
def e61_511 : Entry := ⟨((-315,360,780),(-564,540,-477),(648,645,-36)),0,2,58⟩
/-- Rotation entry 512 in the panel certificates modulo 61. -/
def e61_512 : Entry := ⟨((529,-190,722),(190,890,95),(722,-95,-554)),4,2,10⟩
/-- Rotation entry 513 in the panel certificates modulo 61. -/
def e61_513 : Entry := ⟨((-850,-335,-50),(-337,850,34),(-34,-50,913)),4,2,46⟩
/-- Rotation entry 514 in the panel certificates modulo 61. -/
def e61_514 : Entry := ⟨((540,-720,165),(360,435,720),(-645,-360,540)),0,0,25⟩
/-- Rotation entry 515 in the panel certificates modulo 61. -/
def e61_515 : Entry := ⟨((-670,490,385),(490,65,770),(-385,-770,310)),4,0,22⟩
/-- Rotation entry 516 in the panel certificates modulo 61. -/
def e61_516 : Entry := ⟨((-192,-360,819),(-531,720,192),(-720,-435,-360)),0,2,10⟩
/-- Rotation entry 517 in the panel certificates modulo 61. -/
def e61_517 : Entry := ⟨((192,-720,531),(819,360,192),(360,-435,-720)),0,2,24⟩
/-- Rotation entry 518 in the panel certificates modulo 61. -/
def e61_518 : Entry := ⟨((216,-360,813),(-45,-840,-360),(888,45,-216)),0,2,38⟩
/-- Rotation entry 519 in the panel certificates modulo 61. -/
def e61_519 : Entry := ⟨((-99,780,468),(468,-360,699),(-780,-315,360)),0,2,53⟩
/-- Rotation entry 520 in the panel certificates modulo 61. -/
def e61_520 : Entry := ⟨((-410,-610,545),(-655,610,190),(-490,-305,-710)),4,0,7⟩
/-- Rotation entry 521 in the panel certificates modulo 61. -/
def e61_521 : Entry := ⟨((-95,-190,890),(910,-10,95),(10,-895,-190)),4,0,21⟩
/-- Rotation entry 522 in the panel certificates modulo 61. -/
def e61_522 : Entry := ⟨((70,-910,65),(-65,-70,-910),(-910,-65,70)),4,0,47⟩
/-- Rotation entry 523 in the panel certificates modulo 61. -/
def e61_523 : Entry := ⟨((531,-720,-192),(-720,-435,-360),(-192,-360,819)),0,2,10⟩
/-- Rotation entry 524 in the panel certificates modulo 61. -/
def e61_524 : Entry := ⟨((612,-675,-84),(-645,-540,-360),(-216,-300,837)),0,2,28⟩
/-- Rotation entry 525 in the panel certificates modulo 61. -/
def e61_525 : Entry := ⟨((699,360,468),(468,-780,-99),(-360,-315,780)),0,3,38⟩
/-- Rotation entry 526 in the panel certificates modulo 61. -/
def e61_526 : Entry := ⟨((622,-10,671),(655,-190,-610),(-146,-895,122)),4,2,12⟩
/-- Rotation entry 527 in the panel certificates modulo 61. -/
def e61_527 : Entry := ⟨((-682,-545,274),(-610,610,-305),(-1,-410,-818)),4,2,41⟩
/-- Rotation entry 528 in the panel certificates modulo 61. -/
def e61_528 : Entry := ⟨((-881,-190,158),(50,-710,-575),(242,-545,694)),4,3,28⟩
/-- Rotation entry 529 in the panel certificates modulo 61. -/
def e61_529 : Entry := ⟨((-780,-315,360),(360,-840,45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 530 in the panel certificates modulo 61. -/
def e61_530 : Entry := ⟨((-385,-770,310),(490,65,770),(-670,490,385)),4,0,22⟩
/-- Rotation entry 531 in the panel certificates modulo 61. -/
def e61_531 : Entry := ⟨((-710,-550,-175),(-575,650,290),(50,-335,850)),4,0,51⟩
/-- Rotation entry 532 in the panel certificates modulo 61. -/
def e61_532 : Entry := ⟨((290,-785,370),(-865,-230,190),(70,410,815)),4,0,13⟩
/-- Rotation entry 533 in the panel certificates modulo 61. -/
def e61_533 : Entry := ⟨((192,-720,531),(360,-435,-720),(819,360,192)),0,2,24⟩
/-- Rotation entry 534 in the panel certificates modulo 61. -/
def e61_534 : Entry := ⟨((-410,-70,815),(785,-290,370),(230,865,190)),4,0,3⟩
/-- Rotation entry 535 in the panel certificates modulo 61. -/
def e61_535 : Entry := ⟨((-290,-850,-175),(-650,335,-550),(-575,50,710)),4,0,18⟩
/-- Rotation entry 536 in the panel certificates modulo 61. -/
def e61_536 : Entry := ⟨((-910,70,-65),(65,910,70),(-70,-65,910)),4,0,32⟩
/-- Rotation entry 537 in the panel certificates modulo 61. -/
def e61_537 : Entry := ⟨((385,-430,710),(830,190,-335),(10,785,470)),4,0,34⟩
/-- Rotation entry 538 in the panel certificates modulo 61. -/
def e61_538 : Entry := ⟨((-840,-360,45),(333,-720,456),(-144,435,792)),0,3,41⟩
/-- Rotation entry 539 in the panel certificates modulo 61. -/
def e61_539 : Entry := ⟨((-813,-360,-216),(-360,840,-45),(-216,-45,888)),0,3,53⟩
/-- Rotation entry 540 in the panel certificates modulo 61. -/
def e61_540 : Entry := ⟨((-895,-190,-10),(-10,95,-910),(190,-890,-95)),1,0,3⟩
/-- Rotation entry 541 in the panel certificates modulo 61. -/
def e61_541 : Entry := ⟨((230,-865,-190),(410,-70,815),(-785,-290,370)),1,0,10⟩
/-- Rotation entry 542 in the panel certificates modulo 61. -/
def e61_542 : Entry := ⟨((-374,-815,-182),(-518,70,751),(655,-410,490)),1,2,43⟩
/-- Rotation entry 543 in the panel certificates modulo 61. -/
def e61_543 : Entry := ⟨((610,610,305),(-305,-122,854),(610,-671,122)),2,5,0⟩
/-- Rotation entry 544 in the panel certificates modulo 61. -/
def e61_544 : Entry := ⟨((671,-122,-610),(-610,-305,-610),(122,-854,305)),3,1,0⟩
/-- Rotation entry 545 in the panel certificates modulo 61. -/
def e61_545 : Entry := ⟨((610,305,-610),(610,122,671),(305,-854,-122)),4,5,0⟩
/-- Rotation entry 546 in the panel certificates modulo 61. -/
def e61_546 : Entry := ⟨((-610,305,-610),(-610,122,671),(-305,-854,-122)),1,5,0⟩
/-- Rotation entry 547 in the panel certificates modulo 61. -/
def e61_547 : Entry := ⟨((-671,-122,-610),(610,-305,-610),(-122,-854,305)),2,4,0⟩
/-- Rotation entry 548 in the panel certificates modulo 61. -/
def e61_548 : Entry := ⟨((-610,610,305),(305,-122,854),(-610,-671,122)),3,5,0⟩
/-- Rotation entry 549 in the panel certificates modulo 61. -/
def e61_549 : Entry := ⟨((564,-315,-648),(-540,360,-645),(-477,-780,-36)),0,2,11⟩
/-- Rotation entry 550 in the panel certificates modulo 61. -/
def e61_550 : Entry := ⟨((-10,-910,-95),(190,-95,890),(895,10,-190)),2,0,9⟩
/-- Rotation entry 551 in the panel certificates modulo 61. -/
def e61_551 : Entry := ⟨((45,-360,840),(-216,813,360),(-888,-216,-45)),0,4,36⟩
/-- Rotation entry 552 in the panel certificates modulo 61. -/
def e61_552 : Entry := ⟨((840,-360,45),(-315,-780,-360),(180,315,-840)),0,0,44⟩
/-- Rotation entry 553 in the panel certificates modulo 61. -/
def e61_553 : Entry := ⟨((333,144,840),(-456,792,45),(-720,-435,360)),0,1,11⟩
/-- Rotation entry 554 in the panel certificates modulo 61. -/
def e61_554 : Entry := ⟨((864,-165,252),(27,-720,-564),(-300,-540,675)),0,2,48⟩
/-- Rotation entry 555 in the panel certificates modulo 61. -/
def e61_555 : Entry := ⟨((-670,-385,490),(-602,214,-655),(161,-802,-410)),2,1,23⟩
/-- Rotation entry 556 in the panel certificates modulo 61. -/
def e61_556 : Entry := ⟨((610,610,305),(122,305,-854),(671,-610,-122)),2,2,0⟩
/-- Rotation entry 557 in the panel certificates modulo 61. -/
def e61_557 : Entry := ⟨((-216,-837,300),(612,84,675),(645,-360,-540)),0,4,23⟩
/-- Rotation entry 558 in the panel certificates modulo 61. -/
def e61_558 : Entry := ⟨((575,-290,-650),(-710,-175,-550),(-50,-850,335)),4,0,44⟩
/-- Rotation entry 559 in the panel certificates modulo 61. -/
def e61_559 : Entry := ⟨((780,-99,-468),(315,780,360),(360,-468,699)),0,6,44⟩
/-- Rotation entry 560 in the panel certificates modulo 61. -/
def e61_560 : Entry := ⟨((216,-837,300),(-612,84,675),(-645,-360,-540)),0,1,26⟩
/-- Rotation entry 561 in the panel certificates modulo 61. -/
def e61_561 : Entry := ⟨((-27,-300,864),(-720,540,165),(564,675,252)),0,2,18⟩
/-- Rotation entry 562 in the panel certificates modulo 61. -/
def e61_562 : Entry := ⟨((27,-720,-564),(864,-165,252),(-300,-540,675)),0,2,48⟩
/-- Rotation entry 563 in the panel certificates modulo 61. -/
def e61_563 : Entry := ⟨((840,180,-315),(-261,-252,-840),(252,-861,180)),0,4,35⟩
/-- Rotation entry 564 in the panel certificates modulo 61. -/
def e61_564 : Entry := ⟨((-645,-612,216),(-540,675,300),(-360,84,-837)),0,6,48⟩
/-- Rotation entry 565 in the panel certificates modulo 61. -/
def e61_565 : Entry := ⟨((840,-360,-45),(45,216,-888),(-360,-813,-216)),0,6,54⟩
/-- Rotation entry 566 in the panel certificates modulo 61. -/
def e61_566 : Entry := ⟨((490,-410,-655),(710,545,190),(305,-610,610)),2,0,38⟩
/-- Rotation entry 567 in the panel certificates modulo 61. -/
def e61_567 : Entry := ⟨((-468,-699,360),(-780,360,-315),(-99,468,780)),0,1,46⟩
/-- Rotation entry 568 in the panel certificates modulo 61. -/
def e61_568 : Entry := ⟨((840,-315,-180),(252,180,861),(-261,-840,252)),0,2,36⟩
/-- Rotation entry 569 in the panel certificates modulo 61. -/
def e61_569 : Entry := ⟨((-36,-645,-648),(-780,360,-315),(477,540,-564)),0,2,46⟩
/-- Rotation entry 570 in the panel certificates modulo 61. -/
def e61_570 : Entry := ⟨((840,-261,-252),(180,-252,861),(-315,-840,-180)),0,6,46⟩
/-- Rotation entry 571 in the panel certificates modulo 61. -/
def e61_571 : Entry := ⟨((686,65,-602),(-598,-70,-689),(95,-910,10)),2,2,18⟩
/-- Rotation entry 572 in the panel certificates modulo 61. -/
def e61_572 : Entry := ⟨((610,-545,410),(305,710,490),(-610,-190,655)),2,0,29⟩
/-- Rotation entry 573 in the panel certificates modulo 61. -/
def e61_573 : Entry := ⟨((-610,-655,190),(-305,490,710),(610,-410,545)),2,0,30⟩
/-- Rotation entry 574 in the panel certificates modulo 61. -/
def e61_574 : Entry := ⟨((305,-710,490),(610,545,410),(-610,190,655)),4,0,30⟩
/-- Rotation entry 575 in the panel certificates modulo 61. -/
def e61_575 : Entry := ⟨((650,-575,-290),(550,710,-175),(335,-50,850)),4,0,38⟩
/-- Rotation entry 576 in the panel certificates modulo 61. -/
def e61_576 : Entry := ⟨((-840,-315,-180),(-252,180,861),(261,-840,252)),0,3,37⟩
/-- Rotation entry 577 in the panel certificates modulo 61. -/
def e61_577 : Entry := ⟨((-144,-435,792),(-840,360,45),(333,720,456)),0,3,54⟩
/-- Rotation entry 578 in the panel certificates modulo 61. -/
def e61_578 : Entry := ⟨((-252,-840,261),(-861,180,-252),(-180,315,840)),0,3,55⟩
/-- Rotation entry 579 in the panel certificates modulo 61. -/
def e61_579 : Entry := ⟨((-468,99,780),(699,468,360),(360,-780,315)),0,4,59⟩
/-- Rotation entry 580 in the panel certificates modulo 61. -/
def e61_580 : Entry := ⟨((95,-890,190),(722,190,529),(554,-95,-722)),4,3,23⟩
/-- Rotation entry 581 in the panel certificates modulo 61. -/
def e61_581 : Entry := ⟨((-305,-710,490),(-610,545,410),(610,190,655)),1,0,30⟩
/-- Rotation entry 582 in the panel certificates modulo 61. -/
def e61_582 : Entry := ⟨((-650,-575,-290),(-550,710,-175),(-335,-50,850)),1,0,35⟩
/-- Rotation entry 583 in the panel certificates modulo 61. -/
def e61_583 : Entry := ⟨((-610,-545,410),(-305,710,490),(610,-190,655)),3,0,29⟩
/-- Rotation entry 584 in the panel certificates modulo 61. -/
def e61_584 : Entry := ⟨((610,-655,190),(305,490,710),(-610,-410,545)),3,0,30⟩
/-- Rotation entry 585 in the panel certificates modulo 61. -/
def e61_585 : Entry := ⟨((-490,-410,-655),(-710,545,190),(-305,-610,610)),3,0,35⟩
/-- Rotation entry 586 in the panel certificates modulo 61. -/
def e61_586 : Entry := ⟨((468,99,780),(-699,468,360),(-360,-780,315)),0,1,62⟩
/-- Rotation entry 587 in the panel certificates modulo 61. -/
def e61_587 : Entry := ⟨((252,-840,261),(861,180,-252),(180,315,840)),0,2,54⟩
/-- Rotation entry 588 in the panel certificates modulo 61. -/
def e61_588 : Entry := ⟨((144,-435,792),(840,360,45),(-333,720,456)),0,2,55⟩
/-- Rotation entry 589 in the panel certificates modulo 61. -/
def e61_589 : Entry := ⟨((-840,-360,-45),(-45,216,-888),(360,-813,-216)),0,6,55⟩
/-- Rotation entry 590 in the panel certificates modulo 61. -/
def e61_590 : Entry := ⟨((-95,-890,190),(-722,190,529),(-554,-95,-722)),1,2,26⟩
/-- Rotation entry 591 in the panel certificates modulo 61. -/
def e61_591 : Entry := ⟨((-45,-360,840),(216,813,360),(888,-216,-45)),0,1,37⟩
/-- Rotation entry 592 in the panel certificates modulo 61. -/
def e61_592 : Entry := ⟨((36,-645,-648),(780,360,-315),(-477,540,-564)),0,3,39⟩
/-- Rotation entry 593 in the panel certificates modulo 61. -/
def e61_593 : Entry := ⟨((468,-699,360),(780,360,-315),(99,468,780)),0,4,39⟩
/-- Rotation entry 594 in the panel certificates modulo 61. -/
def e61_594 : Entry := ⟨((-840,-261,-252),(-180,-252,861),(315,-840,-180)),0,6,39⟩
/-- Rotation entry 595 in the panel certificates modulo 61. -/
def e61_595 : Entry := ⟨((-686,65,-602),(598,-70,-689),(-95,-910,10)),3,3,15⟩
/-- Rotation entry 596 in the panel certificates modulo 61. -/
def e61_596 : Entry := ⟨((-840,180,-315),(261,-252,-840),(-252,-861,180)),0,1,38⟩
/-- Rotation entry 597 in the panel certificates modulo 61. -/
def e61_597 : Entry := ⟨((27,-300,864),(720,540,165),(-564,675,252)),0,3,15⟩
/-- Rotation entry 598 in the panel certificates modulo 61. -/
def e61_598 : Entry := ⟨((-27,-720,-564),(-864,-165,252),(300,-540,675)),0,3,49⟩
/-- Rotation entry 599 in the panel certificates modulo 61. -/
def e61_599 : Entry := ⟨((645,-612,216),(540,675,300),(360,84,-837)),0,6,49⟩
/-- Rotation entry 600 in the panel certificates modulo 61. -/
def e61_600 : Entry := ⟨((-575,-290,-650),(710,-175,-550),(50,-850,335)),1,0,41⟩
/-- Rotation entry 601 in the panel certificates modulo 61. -/
def e61_601 : Entry := ⟨((-780,-99,-468),(-315,780,360),(-360,-468,699)),0,6,41⟩
/-- Rotation entry 602 in the panel certificates modulo 61. -/
def e61_602 : Entry := ⟨((-864,-165,252),(-27,-720,-564),(300,-540,675)),0,3,49⟩
/-- Rotation entry 603 in the panel certificates modulo 61. -/
def e61_603 : Entry := ⟨((670,-385,490),(602,214,-655),(-161,-802,-410)),3,4,26⟩
/-- Rotation entry 604 in the panel certificates modulo 61. -/
def e61_604 : Entry := ⟨((-165,-720,-540),(-252,564,-675),(-864,-27,300)),0,1,2⟩
/-- Rotation entry 605 in the panel certificates modulo 61. -/
def e61_605 : Entry := ⟨((-564,-315,-648),(540,360,-645),(477,-780,-36)),0,3,2⟩
/-- Rotation entry 606 in the panel certificates modulo 61. -/
def e61_606 : Entry := ⟨((-610,610,305),(-122,305,-854),(-671,-610,-122)),3,3,0⟩
/-- Rotation entry 607 in the panel certificates modulo 61. -/
def e61_607 : Entry := ⟨((-840,-360,45),(315,-780,-360),(-180,315,-840)),0,0,41⟩
/-- Rotation entry 608 in the panel certificates modulo 61. -/
def e61_608 : Entry := ⟨((10,-910,-95),(-190,-95,890),(-895,10,-190)),3,0,4⟩
/-- Rotation entry 609 in the panel certificates modulo 61. -/
def e61_609 : Entry := ⟨((0,915,0),(-732,0,-549),(-549,0,732)),0,3,0⟩
/-- Rotation entry 610 in the panel certificates modulo 61. -/
def e61_610 : Entry := ⟨((305,610,610),(-122,671,-610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 611 in the panel certificates modulo 61. -/
def e61_611 : Entry := ⟨((-95,910,10),(-190,-10,-895),(890,95,-190)),1,0,17⟩
/-- Rotation entry 612 in the panel certificates modulo 61. -/
def e61_612 : Entry := ⟨((0,0,915),(-819,-408,0),(408,-819,0)),0,4,1⟩
/-- Rotation entry 613 in the panel certificates modulo 61. -/
def e61_613 : Entry := ⟨((-252,-564,675),(-864,27,-300),(-165,720,540)),0,4,11⟩
/-- Rotation entry 614 in the panel certificates modulo 61. -/
def e61_614 : Entry := ⟨((435,720,-360),(-792,456,-45),(144,333,840)),0,4,19⟩
/-- Rotation entry 615 in the panel certificates modulo 61. -/
def e61_615 : Entry := ⟨((333,456,720),(144,-792,435),(840,-45,-360)),0,4,40⟩
/-- Rotation entry 616 in the panel certificates modulo 61. -/
def e61_616 : Entry := ⟨((180,-315,840),(756,-408,-315),(483,756,180)),0,4,41⟩
/-- Rotation entry 617 in the panel certificates modulo 61. -/
def e61_617 : Entry := ⟨((315,780,360),(648,36,-645),(564,-477,540)),0,4,44⟩
/-- Rotation entry 618 in the panel certificates modulo 61. -/
def e61_618 : Entry := ⟨((675,300,540),(-84,837,-360),(-612,216,645)),0,4,48⟩
/-- Rotation entry 619 in the panel certificates modulo 61. -/
def e61_619 : Entry := ⟨((-216,888,45),(813,216,-360),(360,45,840)),0,4,52⟩
/-- Rotation entry 620 in the panel certificates modulo 61. -/
def e61_620 : Entry := ⟨((-564,477,540),(-648,-36,-645),(-315,-780,360)),0,4,54⟩
/-- Rotation entry 621 in the panel certificates modulo 61. -/
def e61_621 : Entry := ⟨((-315,564,648),(-780,-477,36),(-360,540,-645)),0,6,20⟩
/-- Rotation entry 622 in the panel certificates modulo 61. -/
def e61_622 : Entry := ⟨((122,305,854),(671,-610,122),(610,610,-305)),1,3,0⟩
/-- Rotation entry 623 in the panel certificates modulo 61. -/
def e61_623 : Entry := ⟨((-545,-610,410),(-710,305,-490),(-190,610,655)),4,0,6⟩
/-- Rotation entry 624 in the panel certificates modulo 61. -/
def e61_624 : Entry := ⟨((-95,-190,890),(-910,10,-95),(10,-895,-190)),4,0,21⟩
/-- Rotation entry 625 in the panel certificates modulo 61. -/
def e61_625 : Entry := ⟨((-65,-770,490),(770,-310,-385),(-490,-385,-670)),1,0,11⟩
/-- Rotation entry 626 in the panel certificates modulo 61. -/
def e61_626 : Entry := ⟨((410,-815,70),(-785,-370,290),(230,190,865)),4,0,8⟩
/-- Rotation entry 627 in the panel certificates modulo 61. -/
def e61_627 : Entry := ⟨((-430,-710,385),(-785,470,-10),(190,335,830)),4,0,31⟩
/-- Rotation entry 628 in the panel certificates modulo 61. -/
def e61_628 : Entry := ⟨((261,-840,-252),(840,315,-180),(252,-180,861)),0,2,59⟩
/-- Rotation entry 629 in the panel certificates modulo 61. -/
def e61_629 : Entry := ⟨((192,360,819),(720,435,-360),(531,-720,192)),0,3,11⟩
/-- Rotation entry 630 in the panel certificates modulo 61. -/
def e61_630 : Entry := ⟨((766,-410,-287),(410,815,-70),(287,-70,866)),1,2,5⟩
/-- Rotation entry 631 in the panel certificates modulo 61. -/
def e61_631 : Entry := ⟨((602,65,686),(-689,70,598),(-10,-910,95)),1,2,8⟩
/-- Rotation entry 632 in the panel certificates modulo 61. -/
def e61_632 : Entry := ⟨((-238,-175,866),(241,850,238),(850,-290,175)),1,2,23⟩
/-- Rotation entry 633 in the panel certificates modulo 61. -/
def e61_633 : Entry := ⟨((-106,-785,-458),(-895,10,190),(158,-470,769)),4,2,5⟩
/-- Rotation entry 634 in the panel certificates modulo 61. -/
def e61_634 : Entry := ⟨((-122,305,854),(770,490,-65),(479,-710,322)),4,2,17⟩
/-- Rotation entry 635 in the panel certificates modulo 61. -/
def e61_635 : Entry := ⟨((0,915,0),(732,0,-549),(549,0,732)),0,2,0⟩
/-- Rotation entry 636 in the panel certificates modulo 61. -/
def e61_636 : Entry := ⟨((-305,610,610),(122,671,-610),(-854,-122,-305)),1,1,0⟩
/-- Rotation entry 637 in the panel certificates modulo 61. -/
def e61_637 : Entry := ⟨((95,910,10),(190,-10,-895),(-890,95,-190)),4,0,16⟩
/-- Rotation entry 638 in the panel certificates modulo 61. -/
def e61_638 : Entry := ⟨((252,-564,675),(864,27,-300),(165,720,540)),0,1,2⟩
/-- Rotation entry 639 in the panel certificates modulo 61. -/
def e61_639 : Entry := ⟨((0,0,915),(819,-408,0),(-408,-819,0)),0,1,12⟩
/-- Rotation entry 640 in the panel certificates modulo 61. -/
def e61_640 : Entry := ⟨((-435,720,-360),(792,456,-45),(-144,333,840)),0,1,14⟩
/-- Rotation entry 641 in the panel certificates modulo 61. -/
def e61_641 : Entry := ⟨((-315,780,360),(-648,36,-645),(-564,-477,540)),0,1,41⟩
/-- Rotation entry 642 in the panel certificates modulo 61. -/
def e61_642 : Entry := ⟨((-180,-315,840),(-756,-408,-315),(-483,756,180)),0,1,44⟩
/-- Rotation entry 643 in the panel certificates modulo 61. -/
def e61_643 : Entry := ⟨((-333,456,720),(-144,-792,435),(-840,-45,-360)),0,1,45⟩
/-- Rotation entry 644 in the panel certificates modulo 61. -/
def e61_644 : Entry := ⟨((-675,300,540),(84,837,-360),(612,216,645)),0,1,49⟩
/-- Rotation entry 645 in the panel certificates modulo 61. -/
def e61_645 : Entry := ⟨((564,477,540),(648,-36,-645),(315,-780,360)),0,1,55⟩
/-- Rotation entry 646 in the panel certificates modulo 61. -/
def e61_646 : Entry := ⟨((216,888,45),(-813,216,-360),(-360,45,840)),0,1,57⟩
/-- Rotation entry 647 in the panel certificates modulo 61. -/
def e61_647 : Entry := ⟨((315,564,648),(780,-477,36),(360,540,-645)),0,6,13⟩
/-- Rotation entry 648 in the panel certificates modulo 61. -/
def e61_648 : Entry := ⟨((-122,305,854),(-671,-610,122),(-610,610,-305)),4,2,0⟩
/-- Rotation entry 649 in the panel certificates modulo 61. -/
def e61_649 : Entry := ⟨((545,-610,410),(710,305,-490),(190,610,655)),1,0,7⟩
/-- Rotation entry 650 in the panel certificates modulo 61. -/
def e61_650 : Entry := ⟨((95,-190,890),(910,10,-95),(-10,-895,-190)),1,0,28⟩
/-- Rotation entry 651 in the panel certificates modulo 61. -/
def e61_651 : Entry := ⟨((99,-900,132),(732,0,-549),(-540,-165,-720)),0,2,21⟩
/-- Rotation entry 652 in the panel certificates modulo 61. -/
def e61_652 : Entry := ⟨((-410,-815,70),(785,-370,290),(-230,190,865)),1,0,5⟩
/-- Rotation entry 653 in the panel certificates modulo 61. -/
def e61_653 : Entry := ⟨((430,-710,385),(785,470,-10),(-190,335,830)),1,0,34⟩
/-- Rotation entry 654 in the panel certificates modulo 61. -/
def e61_654 : Entry := ⟨((65,-770,490),(-770,-310,-385),(490,-385,-670)),4,0,2⟩
/-- Rotation entry 655 in the panel certificates modulo 61. -/
def e61_655 : Entry := ⟨((-192,360,819),(-720,435,-360),(-531,-720,192)),0,2,2⟩
/-- Rotation entry 656 in the panel certificates modulo 61. -/
def e61_656 : Entry := ⟨((-45,360,840),(-456,720,-333),(-792,-435,144)),0,2,62⟩
/-- Rotation entry 657 in the panel certificates modulo 61. -/
def e61_657 : Entry := ⟨((106,-785,-458),(895,10,190),(-158,-470,769)),1,3,8⟩
/-- Rotation entry 658 in the panel certificates modulo 61. -/
def e61_658 : Entry := ⟨((122,305,854),(-770,490,-65),(-479,-710,322)),1,3,16⟩
/-- Rotation entry 659 in the panel certificates modulo 61. -/
def e61_659 : Entry := ⟨((-895,10,190),(-106,-785,-458),(158,-470,769)),4,2,5⟩
/-- Rotation entry 660 in the panel certificates modulo 61. -/
def e61_660 : Entry := ⟨((-766,-410,-287),(-410,815,-70),(-287,-70,866)),4,3,8⟩
/-- Rotation entry 661 in the panel certificates modulo 61. -/
def e61_661 : Entry := ⟨((0,915,0),(0,0,915),(915,0,0)),0,0,0⟩
/-- Rotation entry 662 in the panel certificates modulo 61. -/
def e61_662 : Entry := ⟨((0,0,915),(0,915,0),(915,0,0)),0,0,0⟩
/-- Rotation entry 663 in the panel certificates modulo 61. -/
def e61_663 : Entry := ⟨((305,-610,-610),(-610,305,-610),(-610,-610,305)),1,0,0⟩
/-- Rotation entry 664 in the panel certificates modulo 61. -/
def e61_664 : Entry := ⟨((610,610,305),(-610,305,610),(305,-610,610)),2,0,0⟩
/-- Rotation entry 665 in the panel certificates modulo 61. -/
def e61_665 : Entry := ⟨((610,305,610),(-610,610,305),(305,610,-610)),3,0,0⟩
/-- Rotation entry 666 in the panel certificates modulo 61. -/
def e61_666 : Entry := ⟨((610,305,-610),(-305,-610,-610),(-610,610,-305)),4,0,0⟩
/-- Rotation entry 667 in the panel certificates modulo 61. -/
def e61_667 : Entry := ⟨((0,0,-915),(549,732,0),(732,-549,0)),0,1,0⟩
/-- Rotation entry 668 in the panel certificates modulo 61. -/
def e61_668 : Entry := ⟨((0,-915,0),(549,0,732),(732,0,-549)),0,2,0⟩
/-- Rotation entry 669 in the panel certificates modulo 61. -/
def e61_669 : Entry := ⟨((915,0,0),(0,-732,549),(0,-549,-732)),0,5,0⟩
/-- Rotation entry 670 in the panel certificates modulo 61. -/
def e61_670 : Entry := ⟨((915,0,0),(0,549,-732),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 671 in the panel certificates modulo 61. -/
def e61_671 : Entry := ⟨((305,-610,610),(-854,-305,122),(122,-610,-671)),2,3,0⟩
/-- Rotation entry 672 in the panel certificates modulo 61. -/
def e61_672 : Entry := ⟨((305,610,-610),(-854,122,-305),(122,-671,-610)),3,4,0⟩
/-- Rotation entry 673 in the panel certificates modulo 61. -/
def e61_673 : Entry := ⟨((122,610,-671),(305,610,610),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 674 in the panel certificates modulo 61. -/
def e61_674 : Entry := ⟨((122,-671,610),(305,610,610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 675 in the panel certificates modulo 61. -/
def e61_675 : Entry := ⟨((-165,-900,0),(0,0,915),(900,-165,0)),0,0,1⟩
/-- Rotation entry 676 in the panel certificates modulo 61. -/
def e61_676 : Entry := ⟨((-165,-720,-540),(-540,-360,645),(720,-435,360)),0,0,2⟩
/-- Rotation entry 677 in the panel certificates modulo 61. -/
def e61_677 : Entry := ⟨((720,-435,-360),(-165,-720,540),(540,360,645)),0,0,3⟩
/-- Rotation entry 678 in the panel certificates modulo 61. -/
def e61_678 : Entry := ⟨((-165,-540,-720),(-540,645,-360),(720,360,-435)),0,0,4⟩
/-- Rotation entry 679 in the panel certificates modulo 61. -/
def e61_679 : Entry := ⟨((165,540,-720),(-720,-360,-435),(540,-645,-360)),0,0,5⟩
/-- Rotation entry 680 in the panel certificates modulo 61. -/
def e61_680 : Entry := ⟨((-165,0,-900),(0,915,0),(900,0,-165)),0,0,6⟩
/-- Rotation entry 681 in the panel certificates modulo 61. -/
def e61_681 : Entry := ⟨((165,0,-900),(0,915,0),(900,0,165)),0,0,7⟩
/-- Rotation entry 682 in the panel certificates modulo 61. -/
def e61_682 : Entry := ⟨((720,-360,-435),(-165,540,-720),(540,645,360)),0,0,8⟩
/-- Rotation entry 683 in the panel certificates modulo 61. -/
def e61_683 : Entry := ⟨((540,645,-360),(165,-540,-720),(720,-360,435)),0,0,9⟩
/-- Rotation entry 684 in the panel certificates modulo 61. -/
def e61_684 : Entry := ⟨((165,-720,540),(-720,-435,-360),(540,-360,-645)),0,0,10⟩
/-- Rotation entry 685 in the panel certificates modulo 61. -/
def e61_685 : Entry := ⟨((720,435,-360),(-165,720,540),(-540,360,-645)),0,0,11⟩
/-- Rotation entry 686 in the panel certificates modulo 61. -/
def e61_686 : Entry := ⟨((165,-900,0),(0,0,915),(900,165,0)),0,0,12⟩
/-- Rotation entry 687 in the panel certificates modulo 61. -/
def e61_687 : Entry := ⟨((435,-720,-360),(-360,-540,645),(720,165,540)),0,0,13⟩
/-- Rotation entry 688 in the panel certificates modulo 61. -/
def e61_688 : Entry := ⟨((435,-720,360),(-720,-165,540),(360,540,645)),0,0,14⟩
/-- Rotation entry 689 in the panel certificates modulo 61. -/
def e61_689 : Entry := ⟨((435,-360,-720),(-360,645,-540),(720,540,165)),0,0,15⟩
/-- Rotation entry 690 in the panel certificates modulo 61. -/
def e61_690 : Entry := ⟨((720,540,-165),(-435,360,-720),(360,-645,-540)),0,0,16⟩
/-- Rotation entry 691 in the panel certificates modulo 61. -/
def e61_691 : Entry := ⟨((435,360,-720),(-720,540,-165),(360,645,540)),0,0,17⟩
/-- Rotation entry 692 in the panel certificates modulo 61. -/
def e61_692 : Entry := ⟨((360,645,-540),(-435,-360,-720),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 693 in the panel certificates modulo 61. -/
def e61_693 : Entry := ⟨((720,-165,540),(-435,-720,360),(360,-540,-645)),0,0,19⟩
/-- Rotation entry 694 in the panel certificates modulo 61. -/
def e61_694 : Entry := ⟨((720,-165,-540),(-360,540,-645),(-435,-720,-360)),0,0,20⟩
/-- Rotation entry 695 in the panel certificates modulo 61. -/
def e61_695 : Entry := ⟨((540,165,720),(360,720,-435),(645,-540,-360)),0,0,21⟩
/-- Rotation entry 696 in the panel certificates modulo 61. -/
def e61_696 : Entry := ⟨((540,720,165),(360,-435,720),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 697 in the panel certificates modulo 61. -/
def e61_697 : Entry := ⟨((645,-360,540),(-360,435,720),(540,720,-165)),0,0,24⟩
/-- Rotation entry 698 in the panel certificates modulo 61. -/
def e61_698 : Entry := ⟨((645,540,-360),(-360,720,435),(540,-165,720)),0,0,27⟩
/-- Rotation entry 699 in the panel certificates modulo 61. -/
def e61_699 : Entry := ⟨((0,-165,-900),(0,-900,165),(915,0,0)),0,0,29⟩
/-- Rotation entry 700 in the panel certificates modulo 61. -/
def e61_700 : Entry := ⟨((0,165,-900),(0,-900,-165),(915,0,0)),0,0,30⟩
/-- Rotation entry 701 in the panel certificates modulo 61. -/
def e61_701 : Entry := ⟨((300,-675,540),(-675,-540,-300),(540,-300,-675)),0,0,31⟩
/-- Rotation entry 702 in the panel certificates modulo 61. -/
def e61_702 : Entry := ⟨((540,-675,300),(300,540,675),(-675,-300,540)),0,0,32⟩
/-- Rotation entry 703 in the panel certificates modulo 61. -/
def e61_703 : Entry := ⟨((675,-540,-300),(-300,-675,540),(540,300,675)),0,0,34⟩
/-- Rotation entry 704 in the panel certificates modulo 61. -/
def e61_704 : Entry := ⟨((360,-315,780),(-45,840,360),(840,180,-315)),0,0,35⟩
/-- Rotation entry 705 in the panel certificates modulo 61. -/
def e61_705 : Entry := ⟨((45,360,-840),(-840,-315,-180),(360,-780,-315)),0,0,37⟩
/-- Rotation entry 706 in the panel certificates modulo 61. -/
def e61_706 : Entry := ⟨((840,-180,315),(45,840,360),(360,315,-780)),0,0,38⟩
/-- Rotation entry 707 in the panel certificates modulo 61. -/
def e61_707 : Entry := ⟨((780,360,-315),(360,-45,840),(315,-840,-180)),0,0,39⟩
/-- Rotation entry 708 in the panel certificates modulo 61. -/
def e61_708 : Entry := ⟨((840,-45,-360),(315,-360,780),(180,840,315)),0,0,40⟩
/-- Rotation entry 709 in the panel certificates modulo 61. -/
def e61_709 : Entry := ⟨((840,360,-45),(180,-315,840),(-315,780,360)),0,0,41⟩
/-- Rotation entry 710 in the panel certificates modulo 61. -/
def e61_710 : Entry := ⟨((315,180,-840),(780,315,360),(360,-840,-45)),0,0,43⟩
/-- Rotation entry 711 in the panel certificates modulo 61. -/
def e61_711 : Entry := ⟨((540,300,-675),(300,675,540),(-675,540,-300)),0,0,47⟩
/-- Rotation entry 712 in the panel certificates modulo 61. -/
def e61_712 : Entry := ⟨((300,540,-675),(-675,-300,-540),(540,-675,-300)),0,0,48⟩
/-- Rotation entry 713 in the panel certificates modulo 61. -/
def e61_713 : Entry := ⟨((675,-300,-540),(-300,540,-675),(540,675,300)),0,0,49⟩
/-- Rotation entry 714 in the panel certificates modulo 61. -/
def e61_714 : Entry := ⟨((840,-360,-45),(315,780,-360),(180,315,840)),0,0,54⟩
/-- Rotation entry 715 in the panel certificates modulo 61. -/
def e61_715 : Entry := ⟨((780,-315,360),(360,840,-45),(315,-180,-840)),0,0,56⟩
/-- Rotation entry 716 in the panel certificates modulo 61. -/
def e61_716 : Entry := ⟨((315,-840,180),(780,360,315),(360,-45,-840)),0,0,57⟩
/-- Rotation entry 717 in the panel certificates modulo 61. -/
def e61_717 : Entry := ⟨((840,-45,360),(180,840,-315),(-315,360,780)),0,0,58⟩
/-- Rotation entry 718 in the panel certificates modulo 61. -/
def e61_718 : Entry := ⟨((840,315,-180),(45,360,840),(360,-780,315)),0,0,59⟩
/-- Rotation entry 719 in the panel certificates modulo 61. -/
def e61_719 : Entry := ⟨((45,-840,360),(-840,-180,-315),(360,-315,-780)),0,0,61⟩
/-- Rotation entry 720 in the panel certificates modulo 61. -/
def e61_720 : Entry := ⟨((360,780,-315),(-45,360,840),(840,-315,180)),0,0,62⟩
/-- Rotation entry 721 in the panel certificates modulo 61. -/
def e61_721 : Entry := ⟨((850,175,290),(-335,550,650),(-50,-710,575)),2,0,22⟩
/-- Rotation entry 722 in the panel certificates modulo 61. -/
def e61_722 : Entry := ⟨((815,-70,-410),(-370,290,-785),(-190,-865,-230)),2,0,26⟩
/-- Rotation entry 723 in the panel certificates modulo 61. -/
def e61_723 : Entry := ⟨((785,-10,-470),(-190,830,-335),(-430,-385,-710)),2,0,33⟩
/-- Rotation entry 724 in the panel certificates modulo 61. -/
def e61_724 : Entry := ⟨((550,175,710),(-650,-290,575),(335,-850,-50)),2,0,36⟩
/-- Rotation entry 725 in the panel certificates modulo 61. -/
def e61_725 : Entry := ⟨((190,-785,-430),(-335,-470,710),(-830,10,-385)),2,0,51⟩
/-- Rotation entry 726 in the panel certificates modulo 61. -/
def e61_726 : Entry := ⟨((190,-815,-370),(-230,-410,785),(865,70,290)),2,0,52⟩
/-- Rotation entry 727 in the panel certificates modulo 61. -/
def e61_727 : Entry := ⟨((710,-175,550),(50,-850,-335),(575,290,-650)),2,0,55⟩
/-- Rotation entry 728 in the panel certificates modulo 61. -/
def e61_728 : Entry := ⟨((470,335,-710),(-10,830,385),(785,-190,430)),2,0,60⟩
/-- Rotation entry 729 in the panel certificates modulo 61. -/
def e61_729 : Entry := ⟨((850,290,175),(-335,650,550),(-50,575,-710)),3,0,25⟩
/-- Rotation entry 730 in the panel certificates modulo 61. -/
def e61_730 : Entry := ⟨((815,-410,-70),(-370,-785,290),(-190,-230,-865)),3,0,28⟩
/-- Rotation entry 731 in the panel certificates modulo 61. -/
def e61_731 : Entry := ⟨((470,-710,335),(-10,385,830),(785,430,-190)),3,0,36⟩
/-- Rotation entry 732 in the panel certificates modulo 61. -/
def e61_732 : Entry := ⟨((190,-370,-815),(-230,785,-410),(865,290,70)),3,0,42⟩
/-- Rotation entry 733 in the panel certificates modulo 61. -/
def e61_733 : Entry := ⟨((190,-430,-785),(-335,710,-470),(-830,-385,10)),3,0,44⟩
/-- Rotation entry 734 in the panel certificates modulo 61. -/
def e61_734 : Entry := ⟨((710,550,-175),(50,-335,-850),(575,-650,290)),3,0,45⟩
/-- Rotation entry 735 in the panel certificates modulo 61. -/
def e61_735 : Entry := ⟨((785,-470,-10),(-190,-335,830),(-430,-710,-385)),3,0,50⟩
/-- Rotation entry 736 in the panel certificates modulo 61. -/
def e61_736 : Entry := ⟨((550,710,175),(-650,575,-290),(335,-50,-850)),3,0,60⟩
/-- Rotation entry 737 in the panel certificates modulo 61. -/
def e61_737 : Entry := ⟨((540,165,-720),(-99,900,132),(732,0,549)),0,3,22⟩
/-- Rotation entry 738 in the panel certificates modulo 61. -/
def e61_738 : Entry := ⟨((645,360,540),(-36,780,-477),(648,-315,-564)),0,3,26⟩
/-- Rotation entry 739 in the panel certificates modulo 61. -/
def e61_739 : Entry := ⟨((837,360,84),(-216,645,-612),(-300,540,675)),0,3,33⟩
/-- Rotation entry 740 in the panel certificates modulo 61. -/
def e61_740 : Entry := ⟨((-315,-840,-180),(408,-315,756),(756,-180,-483)),0,3,46⟩
/-- Rotation entry 741 in the panel certificates modulo 61. -/
def e61_741 : Entry := ⟨((-477,-540,-564),(36,645,-648),(780,-360,-315)),0,3,52⟩
/-- Rotation entry 742 in the panel certificates modulo 61. -/
def e61_742 : Entry := ⟨((360,-840,45),(-813,-360,-216),(216,45,-888)),0,3,53⟩
/-- Rotation entry 743 in the panel certificates modulo 61. -/
def e61_743 : Entry := ⟨((180,-315,-840),(-252,-840,261),(861,-180,252)),0,3,55⟩
/-- Rotation entry 744 in the panel certificates modulo 61. -/
def e61_744 : Entry := ⟨((732,549,0),(-540,720,-165),(-99,132,900)),0,4,25⟩
/-- Rotation entry 745 in the panel certificates modulo 61. -/
def e61_745 : Entry := ⟨((645,540,360),(-36,-477,780),(648,-564,-315)),0,4,28⟩
/-- Rotation entry 746 in the panel certificates modulo 61. -/
def e61_746 : Entry := ⟨((-477,-564,-540),(36,-648,645),(780,-315,-360)),0,4,42⟩
/-- Rotation entry 747 in the panel certificates modulo 61. -/
def e61_747 : Entry := ⟨((180,-840,-315),(-252,261,-840),(861,252,-180)),0,4,45⟩
/-- Rotation entry 748 in the panel certificates modulo 61. -/
def e61_748 : Entry := ⟨((360,45,-840),(-813,-216,-360),(216,-888,45)),0,4,46⟩
/-- Rotation entry 749 in the panel certificates modulo 61. -/
def e61_749 : Entry := ⟨((837,84,360),(-216,-612,645),(-300,675,540)),0,4,50⟩
/-- Rotation entry 750 in the panel certificates modulo 61. -/
def e61_750 : Entry := ⟨((-315,-180,-840),(408,756,-315),(756,-483,-180)),0,4,53⟩
/-- Rotation entry 751 in the panel certificates modulo 61. -/
def e61_751 : Entry := ⟨((610,-610,305),(-305,-610,-610),(-610,-305,610)),4,0,0⟩
/-- Rotation entry 752 in the panel certificates modulo 61. -/
def e61_752 : Entry := ⟨((0,-915,0),(-549,0,732),(-732,0,-549)),0,3,0⟩
/-- Rotation entry 753 in the panel certificates modulo 61. -/
def e61_753 : Entry := ⟨((0,0,-915),(-549,732,0),(-732,-549,0)),0,4,0⟩
/-- Rotation entry 754 in the panel certificates modulo 61. -/
def e61_754 : Entry := ⟨((-305,-610,-610),(610,-610,305),(610,305,-610)),4,0,0⟩
/-- Rotation entry 755 in the panel certificates modulo 61. -/
def e61_755 : Entry := ⟨((732,549,0),(549,-732,0),(0,0,-915)),0,4,0⟩
/-- Rotation entry 756 in the panel certificates modulo 61. -/
def e61_756 : Entry := ⟨((720,-360,-435),(-540,-645,-360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 757 in the panel certificates modulo 61. -/
def e61_757 : Entry := ⟨((720,-360,435),(-165,540,720),(-540,-645,360)),0,0,9⟩
/-- Rotation entry 758 in the panel certificates modulo 61. -/
def e61_758 : Entry := ⟨((-360,-720,-435),(-645,540,-360),(540,165,-720)),0,0,22⟩
/-- Rotation entry 759 in the panel certificates modulo 61. -/
def e61_759 : Entry := ⟨((-360,-435,-720),(-645,-360,540),(540,-720,165)),0,0,25⟩
/-- Rotation entry 760 in the panel certificates modulo 61. -/
def e61_760 : Entry := ⟨((540,-720,-165),(645,360,540),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 761 in the panel certificates modulo 61. -/
def e61_761 : Entry := ⟨((-300,-540,-675),(-675,-300,540),(540,-675,300)),0,0,32⟩
/-- Rotation entry 762 in the panel certificates modulo 61. -/
def e61_762 : Entry := ⟨((300,-540,-675),(675,-300,540),(-540,-675,300)),0,0,33⟩
/-- Rotation entry 763 in the panel certificates modulo 61. -/
def e61_763 : Entry := ⟨((-45,360,-840),(-840,315,180),(-360,-780,-315)),0,0,36⟩
/-- Rotation entry 764 in the panel certificates modulo 61. -/
def e61_764 : Entry := ⟨((45,360,-840),(840,315,180),(360,-780,-315)),0,0,37⟩
/-- Rotation entry 765 in the panel certificates modulo 61. -/
def e61_765 : Entry := ⟨((-300,-675,-540),(-675,540,-300),(540,300,-675)),0,0,47⟩
/-- Rotation entry 766 in the panel certificates modulo 61. -/
def e61_766 : Entry := ⟨((-180,840,-315),(315,360,780),(840,45,-360)),0,0,51⟩
/-- Rotation entry 767 in the panel certificates modulo 61. -/
def e61_767 : Entry := ⟨((-315,-180,-840),(-780,-315,360),(360,-840,45)),0,0,53⟩
/-- Rotation entry 768 in the panel certificates modulo 61. -/
def e61_768 : Entry := ⟨((180,840,-315),(840,-45,360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 769 in the panel certificates modulo 61. -/
def e61_769 : Entry := ⟨((840,-180,-315),(-45,-840,360),(360,315,780)),0,0,60⟩
/-- Rotation entry 770 in the panel certificates modulo 61. -/
def e61_770 : Entry := ⟨((575,710,-50),(290,-175,850),(650,-550,-335)),2,0,14⟩
/-- Rotation entry 771 in the panel certificates modulo 61. -/
def e61_771 : Entry := ⟨((70,-290,-865),(-815,370,-190),(-410,-785,230)),2,0,35⟩
/-- Rotation entry 772 in the panel certificates modulo 61. -/
def e61_772 : Entry := ⟨((175,-710,-550),(850,-50,335),(290,575,-650)),2,0,42⟩
/-- Rotation entry 773 in the panel certificates modulo 61. -/
def e61_773 : Entry := ⟨((-370,-190,-815),(290,-865,70),(785,230,-410)),2,0,44⟩
/-- Rotation entry 774 in the panel certificates modulo 61. -/
def e61_774 : Entry := ⟨((545,-190,-710),(610,610,305),(-410,655,-490)),2,0,54⟩
/-- Rotation entry 775 in the panel certificates modulo 61. -/
def e61_775 : Entry := ⟨((575,290,-650),(710,-175,550),(-50,850,335)),2,0,55⟩
/-- Rotation entry 776 in the panel certificates modulo 61. -/
def e61_776 : Entry := ⟨((650,575,-290),(-550,710,175),(335,50,850)),2,0,61⟩
/-- Rotation entry 777 in the panel certificates modulo 61. -/
def e61_777 : Entry := ⟨((865,230,190),(70,410,-815),(290,-785,-370)),3,0,14⟩
/-- Rotation entry 778 in the panel certificates modulo 61. -/
def e61_778 : Entry := ⟨((710,-545,-190),(-490,-410,-655),(-305,-610,610)),3,0,35⟩
/-- Rotation entry 779 in the panel certificates modulo 61. -/
def e61_779 : Entry := ⟨((710,550,-175),(575,-650,290),(50,-335,-850)),3,0,45⟩
/-- Rotation entry 780 in the panel certificates modulo 61. -/
def e61_780 : Entry := ⟨((655,-490,-410),(610,305,610),(-190,-710,545)),3,0,46⟩
/-- Rotation entry 781 in the panel certificates modulo 61. -/
def e61_781 : Entry := ⟨((-50,-850,-335),(-710,-175,550),(575,-290,650)),3,0,54⟩
/-- Rotation entry 782 in the panel certificates modulo 61. -/
def e61_782 : Entry := ⟨((-10,-830,-385),(-785,-190,430),(-470,335,-710)),3,0,61⟩
/-- Rotation entry 783 in the panel certificates modulo 61. -/
def e61_783 : Entry := ⟨((645,-540,-360),(-216,300,-837),(-612,-675,-84)),0,3,21⟩
/-- Rotation entry 784 in the panel certificates modulo 61. -/
def e61_784 : Entry := ⟨((540,-165,-720),(99,900,-132),(732,0,549)),0,3,28⟩
/-- Rotation entry 785 in the panel certificates modulo 61. -/
def e61_785 : Entry := ⟨((180,-840,-315),(483,-180,756),(756,315,-408)),0,3,45⟩
/-- Rotation entry 786 in the panel certificates modulo 61. -/
def e61_786 : Entry := ⟨((549,0,-732),(732,0,549),(0,915,0)),0,3,0⟩
/-- Rotation entry 787 in the panel certificates modulo 61. -/
def e61_787 : Entry := ⟨((0,549,-732),(-915,0,0),(0,732,549)),0,6,0⟩
/-- Rotation entry 788 in the panel certificates modulo 61. -/
def e61_788 : Entry := ⟨((540,-360,-645),(-720,-435,-360),(165,-720,540)),0,0,10⟩
/-- Rotation entry 789 in the panel certificates modulo 61. -/
def e61_789 : Entry := ⟨((540,675,300),(-300,540,-675),(675,-300,-540)),0,0,49⟩
/-- Rotation entry 790 in the panel certificates modulo 61. -/
def e61_790 : Entry := ⟨((315,840,-180),(-780,360,315),(-360,-45,-840)),0,0,52⟩
/-- Rotation entry 791 in the panel certificates modulo 61. -/
def e61_791 : Entry := ⟨((-10,-910,-95),(-190,95,-890),(895,10,-190)),2,0,9⟩
/-- Rotation entry 792 in the panel certificates modulo 61. -/
def e61_792 : Entry := ⟨((815,-70,-410),(370,-290,785),(-190,-865,-230)),2,0,26⟩
/-- Rotation entry 793 in the panel certificates modulo 61. -/
def e61_793 : Entry := ⟨((-490,65,-770),(-670,-490,385),(385,-770,-310)),2,0,28⟩
/-- Rotation entry 794 in the panel certificates modulo 61. -/
def e61_794 : Entry := ⟨((910,-65,-70),(70,910,65),(65,-70,910)),2,0,31⟩
/-- Rotation entry 795 in the panel certificates modulo 61. -/
def e61_795 : Entry := ⟨((230,785,-410),(-190,-370,-815),(865,-290,-70)),2,0,43⟩
/-- Rotation entry 796 in the panel certificates modulo 61. -/
def e61_796 : Entry := ⟨((545,-410,-610),(-190,655,-610),(-710,-490,-305)),3,0,1⟩
/-- Rotation entry 797 in the panel certificates modulo 61. -/
def e61_797 : Entry := ⟨((785,370,290),(-230,-190,865),(410,-815,-70)),3,0,9⟩
/-- Rotation entry 798 in the panel certificates modulo 61. -/
def e61_798 : Entry := ⟨((335,-830,-190),(-710,-385,430),(-470,-10,-785)),3,0,31⟩
/-- Rotation entry 799 in the panel certificates modulo 61. -/
def e61_799 : Entry := ⟨((-175,-710,-550),(-850,-50,335),(-290,575,-650)),3,0,43⟩
/-- Rotation entry 800 in the panel certificates modulo 61. -/
def e61_800 : Entry := ⟨((900,-165,0),(132,720,549),(99,540,-732)),0,3,1⟩
/-- Rotation entry 801 in the panel certificates modulo 61. -/
def e61_801 : Entry := ⟨((675,540,-300),(252,165,864),(564,-720,-27)),0,3,50⟩
/-- Rotation entry 802 in the panel certificates modulo 61. -/
def e61_802 : Entry := ⟨((144,435,-792),(-840,360,45),(333,720,456)),0,3,54⟩
/-- Rotation entry 803 in the panel certificates modulo 61. -/
def e61_803 : Entry := ⟨((540,-165,-720),(645,540,360),(-360,720,-435)),0,0,28⟩
/-- Rotation entry 804 in the panel certificates modulo 61. -/
def e61_804 : Entry := ⟨((-190,-785,-430),(335,-470,710),(830,10,-385)),3,0,58⟩
/-- Rotation entry 805 in the panel certificates modulo 61. -/
def e61_805 : Entry := ⟨((792,435,144),(-456,720,333),(45,-360,840)),0,3,36⟩
/-- Rotation entry 806 in the panel certificates modulo 61. -/
def e61_806 : Entry := ⟨((813,-360,216),(360,840,45),(-216,45,888)),0,3,42⟩
/-- Rotation entry 807 in the panel certificates modulo 61. -/
def e61_807 : Entry := ⟨((830,-335,-190),(223,50,886),(314,850,-127)),3,3,33⟩
/-- Rotation entry 808 in the panel certificates modulo 61. -/
def e61_808 : Entry := ⟨((-305,-610,-610),(610,305,-610),(610,-610,305)),4,0,0⟩
/-- Rotation entry 809 in the panel certificates modulo 61. -/
def e61_809 : Entry := ⟨((720,-435,-360),(-540,-360,-645),(165,720,-540)),0,0,3⟩
/-- Rotation entry 810 in the panel certificates modulo 61. -/
def e61_810 : Entry := ⟨((360,-645,-540),(720,540,-165),(435,-360,720)),0,0,16⟩
/-- Rotation entry 811 in the panel certificates modulo 61. -/
def e61_811 : Entry := ⟨((0,-900,-165),(0,165,-900),(915,0,0)),0,0,30⟩
/-- Rotation entry 812 in the panel certificates modulo 61. -/
def e61_812 : Entry := ⟨((840,-315,-180),(-45,360,-840),(360,780,315)),0,0,36⟩
/-- Rotation entry 813 in the panel certificates modulo 61. -/
def e61_813 : Entry := ⟨((180,-315,840),(840,360,-45),(315,-780,-360)),0,0,41⟩
/-- Rotation entry 814 in the panel certificates modulo 61. -/
def e61_814 : Entry := ⟨((-180,-315,840),(315,780,360),(840,-360,45)),0,0,44⟩
/-- Rotation entry 815 in the panel certificates modulo 61. -/
def e61_815 : Entry := ⟨((-315,-840,-180),(-780,360,-315),(360,45,-840)),0,0,46⟩
/-- Rotation entry 816 in the panel certificates modulo 61. -/
def e61_816 : Entry := ⟨((300,-675,-540),(675,540,-300),(-540,300,-675)),0,0,50⟩
/-- Rotation entry 817 in the panel certificates modulo 61. -/
def e61_817 : Entry := ⟨((-45,-840,360),(-840,180,315),(-360,-315,-780)),0,0,60⟩
/-- Rotation entry 818 in the panel certificates modulo 61. -/
def e61_818 : Entry := ⟨((45,-840,360),(840,180,315),(360,-315,-780)),0,0,61⟩
/-- Rotation entry 819 in the panel certificates modulo 61. -/
def e61_819 : Entry := ⟨((865,190,230),(70,-815,410),(290,-370,-785)),2,0,17⟩
/-- Rotation entry 820 in the panel certificates modulo 61. -/
def e61_820 : Entry := ⟨((-10,-385,-830),(-785,430,-190),(-470,-710,335)),2,0,37⟩
/-- Rotation entry 821 in the panel certificates modulo 61. -/
def e61_821 : Entry := ⟨((-50,-335,-850),(-710,550,-175),(575,650,-290)),2,0,40⟩
/-- Rotation entry 822 in the panel certificates modulo 61. -/
def e61_822 : Entry := ⟨((655,-410,-490),(610,610,305),(-190,545,-710)),2,0,53⟩
/-- Rotation entry 823 in the panel certificates modulo 61. -/
def e61_823 : Entry := ⟨((710,-175,550),(575,290,-650),(50,-850,-335)),2,0,55⟩
/-- Rotation entry 824 in the panel certificates modulo 61. -/
def e61_824 : Entry := ⟨((710,-190,-545),(-490,-655,-410),(-305,610,-610)),2,0,62⟩
/-- Rotation entry 825 in the panel certificates modulo 61. -/
def e61_825 : Entry := ⟨((575,-50,710),(290,850,-175),(650,-335,-550)),3,0,17⟩
/-- Rotation entry 826 in the panel certificates modulo 61. -/
def e61_826 : Entry := ⟨((550,-175,-710),(335,850,50),(650,-290,575)),3,0,37⟩
/-- Rotation entry 827 in the panel certificates modulo 61. -/
def e61_827 : Entry := ⟨((545,-710,-190),(610,305,610),(-410,-490,655)),3,0,40⟩
/-- Rotation entry 828 in the panel certificates modulo 61. -/
def e61_828 : Entry := ⟨((575,-650,290),(710,550,-175),(-50,335,850)),3,0,45⟩
/-- Rotation entry 829 in the panel certificates modulo 61. -/
def e61_829 : Entry := ⟨((-370,-815,-190),(290,70,-865),(785,-410,230)),3,0,51⟩
/-- Rotation entry 830 in the panel certificates modulo 61. -/
def e61_830 : Entry := ⟨((175,-550,-710),(850,335,-50),(290,-650,575)),3,0,52⟩
/-- Rotation entry 831 in the panel certificates modulo 61. -/
def e61_831 : Entry := ⟨((70,-865,-290),(-815,-190,370),(-410,230,-785)),3,0,62⟩
/-- Rotation entry 832 in the panel certificates modulo 61. -/
def e61_832 : Entry := ⟨((645,-360,-540),(-216,-837,300),(-612,-84,-675)),0,4,23⟩
/-- Rotation entry 833 in the panel certificates modulo 61. -/
def e61_833 : Entry := ⟨((732,549,0),(-540,720,165),(99,-132,900)),0,4,26⟩
/-- Rotation entry 834 in the panel certificates modulo 61. -/
def e61_834 : Entry := ⟨((675,-300,540),(252,864,165),(564,-27,-720)),0,4,33⟩
/-- Rotation entry 835 in the panel certificates modulo 61. -/
def e61_835 : Entry := ⟨((549,-732,0),(732,549,0),(0,0,915)),0,4,0⟩
/-- Rotation entry 836 in the panel certificates modulo 61. -/
def e61_836 : Entry := ⟨((830,-385,10),(190,430,785),(335,710,-470)),2,0,41⟩
/-- Rotation entry 837 in the panel certificates modulo 61. -/
def e61_837 : Entry := ⟨((483,756,180),(-180,315,-840),(756,-408,-315)),0,4,41⟩
/-- Rotation entry 838 in the panel certificates modulo 61. -/
def e61_838 : Entry := ⟨((813,216,-360),(360,45,840),(-216,888,45)),0,4,52⟩
/-- Rotation entry 839 in the panel certificates modulo 61. -/
def e61_839 : Entry := ⟨((180,-315,-840),(483,756,-180),(756,-408,315)),0,4,55⟩
/-- Rotation entry 840 in the panel certificates modulo 61. -/
def e61_840 : Entry := ⟨((830,-190,-335),(223,886,50),(314,-127,850)),2,4,50⟩
/-- Rotation entry 841 in the panel certificates modulo 61. -/
def e61_841 : Entry := ⟨((0,-732,549),(-915,0,0),(0,549,732)),0,5,0⟩
/-- Rotation entry 842 in the panel certificates modulo 61. -/
def e61_842 : Entry := ⟨((540,-645,-360),(-720,-360,-435),(165,540,-720)),0,0,5⟩
/-- Rotation entry 843 in the panel certificates modulo 61. -/
def e61_843 : Entry := ⟨((0,-900,165),(0,-165,-900),(915,0,0)),0,0,29⟩
/-- Rotation entry 844 in the panel certificates modulo 61. -/
def e61_844 : Entry := ⟨((540,300,675),(-300,-675,540),(675,-540,-300)),0,0,34⟩
/-- Rotation entry 845 in the panel certificates modulo 61. -/
def e61_845 : Entry := ⟨((315,-180,840),(-780,315,360),(-360,-840,-45)),0,0,42⟩
/-- Rotation entry 846 in the panel certificates modulo 61. -/
def e61_846 : Entry := ⟨((545,-610,-410),(-190,-610,655),(-710,-305,-490)),2,0,6⟩
/-- Rotation entry 847 in the panel certificates modulo 61. -/
def e61_847 : Entry := ⟨((785,290,370),(-230,865,-190),(410,-70,-815)),2,0,11⟩
/-- Rotation entry 848 in the panel certificates modulo 61. -/
def e61_848 : Entry := ⟨((335,-190,-830),(-710,430,-385),(-470,-785,-10)),2,0,48⟩
/-- Rotation entry 849 in the panel certificates modulo 61. -/
def e61_849 : Entry := ⟨((-175,-550,-710),(-850,335,-50),(-290,-650,575)),2,0,57⟩
/-- Rotation entry 850 in the panel certificates modulo 61. -/
def e61_850 : Entry := ⟨((-10,-95,-910),(-190,-890,95),(895,-190,10)),3,0,11⟩
/-- Rotation entry 851 in the panel certificates modulo 61. -/
def e61_851 : Entry := ⟨((-490,-770,65),(-670,385,-490),(385,-310,-770)),3,0,26⟩
/-- Rotation entry 852 in the panel certificates modulo 61. -/
def e61_852 : Entry := ⟨((815,-410,-70),(370,785,-290),(-190,-230,-865)),3,0,28⟩
/-- Rotation entry 853 in the panel certificates modulo 61. -/
def e61_853 : Entry := ⟨((910,-70,-65),(70,65,910),(65,910,-70)),3,0,48⟩
/-- Rotation entry 854 in the panel certificates modulo 61. -/
def e61_854 : Entry := ⟨((230,-410,785),(-190,-815,-370),(865,-70,-290)),3,0,57⟩
/-- Rotation entry 855 in the panel certificates modulo 61. -/
def e61_855 : Entry := ⟨((900,0,-165),(132,549,720),(99,-732,540)),0,4,6⟩
/-- Rotation entry 856 in the panel certificates modulo 61. -/
def e61_856 : Entry := ⟨((144,-792,435),(-840,45,360),(333,456,720)),0,4,40⟩
/-- Rotation entry 857 in the panel certificates modulo 61. -/
def e61_857 : Entry := ⟨((0,915,0),(0,0,915),(-915,0,0)),0,0,0⟩
/-- Rotation entry 858 in the panel certificates modulo 61. -/
def e61_858 : Entry := ⟨((0,0,915),(0,915,0),(-915,0,0)),0,0,0⟩
/-- Rotation entry 859 in the panel certificates modulo 61. -/
def e61_859 : Entry := ⟨((-610,305,-610),(305,-610,-610),(610,610,-305)),1,0,0⟩
/-- Rotation entry 860 in the panel certificates modulo 61. -/
def e61_860 : Entry := ⟨((-610,305,610),(610,610,305),(305,-610,610)),2,0,0⟩
/-- Rotation entry 861 in the panel certificates modulo 61. -/
def e61_861 : Entry := ⟨((-610,610,305),(610,305,610),(305,610,-610)),3,0,0⟩
/-- Rotation entry 862 in the panel certificates modulo 61. -/
def e61_862 : Entry := ⟨((-915,0,0),(0,-732,549),(0,-549,-732)),0,5,0⟩
/-- Rotation entry 863 in the panel certificates modulo 61. -/
def e61_863 : Entry := ⟨((-915,0,0),(0,549,-732),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 864 in the panel certificates modulo 61. -/
def e61_864 : Entry := ⟨((-122,-671,610),(-305,610,610),(-854,-122,-305)),1,1,0⟩
/-- Rotation entry 865 in the panel certificates modulo 61. -/
def e61_865 : Entry := ⟨((-122,610,-671),(-305,610,610),(-854,-305,-122)),1,2,0⟩
/-- Rotation entry 866 in the panel certificates modulo 61. -/
def e61_866 : Entry := ⟨((-305,610,-610),(854,122,-305),(-122,-671,-610)),2,1,0⟩
/-- Rotation entry 867 in the panel certificates modulo 61. -/
def e61_867 : Entry := ⟨((-305,-610,610),(854,-305,122),(-122,-610,-671)),3,2,0⟩
/-- Rotation entry 868 in the panel certificates modulo 61. -/
def e61_868 : Entry := ⟨((-165,-900,0),(0,0,915),(-900,165,0)),0,0,1⟩
/-- Rotation entry 869 in the panel certificates modulo 61. -/
def e61_869 : Entry := ⟨((-720,435,-360),(165,720,540),(540,360,-645)),0,0,2⟩
/-- Rotation entry 870 in the panel certificates modulo 61. -/
def e61_870 : Entry := ⟨((-165,-720,540),(720,-435,-360),(-540,-360,-645)),0,0,3⟩
/-- Rotation entry 871 in the panel certificates modulo 61. -/
def e61_871 : Entry := ⟨((-540,645,-360),(-165,-540,-720),(-720,-360,435)),0,0,4⟩
/-- Rotation entry 872 in the panel certificates modulo 61. -/
def e61_872 : Entry := ⟨((-720,-360,-435),(165,540,-720),(-540,645,360)),0,0,5⟩
/-- Rotation entry 873 in the panel certificates modulo 61. -/
def e61_873 : Entry := ⟨((-165,0,-900),(0,915,0),(-900,0,165)),0,0,6⟩
/-- Rotation entry 874 in the panel certificates modulo 61. -/
def e61_874 : Entry := ⟨((165,0,-900),(0,915,0),(-900,0,-165)),0,0,7⟩
/-- Rotation entry 875 in the panel certificates modulo 61. -/
def e61_875 : Entry := ⟨((-165,540,-720),(720,-360,-435),(-540,-645,-360)),0,0,8⟩
/-- Rotation entry 876 in the panel certificates modulo 61. -/
def e61_876 : Entry := ⟨((165,-540,-720),(540,645,-360),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 877 in the panel certificates modulo 61. -/
def e61_877 : Entry := ⟨((-720,-435,-360),(165,-720,540),(-540,360,645)),0,0,10⟩
/-- Rotation entry 878 in the panel certificates modulo 61. -/
def e61_878 : Entry := ⟨((165,-720,-540),(540,-360,645),(-720,-435,360)),0,0,11⟩
/-- Rotation entry 879 in the panel certificates modulo 61. -/
def e61_879 : Entry := ⟨((165,-900,0),(0,0,915),(-900,-165,0)),0,0,12⟩
/-- Rotation entry 880 in the panel certificates modulo 61. -/
def e61_880 : Entry := ⟨((-720,-165,-540),(360,540,-645),(435,-720,-360)),0,0,13⟩
/-- Rotation entry 881 in the panel certificates modulo 61. -/
def e61_881 : Entry := ⟨((-720,-165,540),(435,-720,360),(-360,-540,-645)),0,0,14⟩
/-- Rotation entry 882 in the panel certificates modulo 61. -/
def e61_882 : Entry := ⟨((-360,645,-540),(435,-360,-720),(-720,-540,-165)),0,0,15⟩
/-- Rotation entry 883 in the panel certificates modulo 61. -/
def e61_883 : Entry := ⟨((-435,360,-720),(720,540,-165),(-360,645,540)),0,0,16⟩
/-- Rotation entry 884 in the panel certificates modulo 61. -/
def e61_884 : Entry := ⟨((-720,540,-165),(435,360,-720),(-360,-645,-540)),0,0,17⟩
/-- Rotation entry 885 in the panel certificates modulo 61. -/
def e61_885 : Entry := ⟨((-435,-360,-720),(360,645,-540),(-720,540,165)),0,0,18⟩
/-- Rotation entry 886 in the panel certificates modulo 61. -/
def e61_886 : Entry := ⟨((-435,-720,360),(720,-165,540),(-360,540,645)),0,0,19⟩
/-- Rotation entry 887 in the panel certificates modulo 61. -/
def e61_887 : Entry := ⟨((-435,-720,-360),(360,-540,645),(-720,165,540)),0,0,20⟩
/-- Rotation entry 888 in the panel certificates modulo 61. -/
def e61_888 : Entry := ⟨((-645,540,-360),(360,720,435),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 889 in the panel certificates modulo 61. -/
def e61_889 : Entry := ⟨((-645,-360,540),(360,435,720),(-540,720,-165)),0,0,25⟩
/-- Rotation entry 890 in the panel certificates modulo 61. -/
def e61_890 : Entry := ⟨((-540,720,165),(-360,-435,720),(-645,-360,-540)),0,0,26⟩
/-- Rotation entry 891 in the panel certificates modulo 61. -/
def e61_891 : Entry := ⟨((-540,165,720),(-360,720,-435),(-645,-540,-360)),0,0,28⟩
/-- Rotation entry 892 in the panel certificates modulo 61. -/
def e61_892 : Entry := ⟨((0,-165,-900),(0,-900,165),(-915,0,0)),0,0,29⟩
/-- Rotation entry 893 in the panel certificates modulo 61. -/
def e61_893 : Entry := ⟨((0,165,-900),(0,-900,-165),(-915,0,0)),0,0,30⟩
/-- Rotation entry 894 in the panel certificates modulo 61. -/
def e61_894 : Entry := ⟨((-675,-540,-300),(300,-675,540),(-540,300,675)),0,0,31⟩
/-- Rotation entry 895 in the panel certificates modulo 61. -/
def e61_895 : Entry := ⟨((-540,-675,300),(-300,540,675),(675,-300,540)),0,0,33⟩
/-- Rotation entry 896 in the panel certificates modulo 61. -/
def e61_896 : Entry := ⟨((-300,-675,540),(675,-540,-300),(-540,-300,-675)),0,0,34⟩
/-- Rotation entry 897 in the panel certificates modulo 61. -/
def e61_897 : Entry := ⟨((-840,-180,315),(-45,840,360),(-360,315,-780)),0,0,35⟩
/-- Rotation entry 898 in the panel certificates modulo 61. -/
def e61_898 : Entry := ⟨((-45,360,-840),(840,-315,-180),(-360,-780,-315)),0,0,36⟩
/-- Rotation entry 899 in the panel certificates modulo 61. -/
def e61_899 : Entry := ⟨((-360,-315,780),(45,840,360),(-840,180,-315)),0,0,38⟩
/-- Rotation entry 900 in the panel certificates modulo 61. -/
def e61_900 : Entry := ⟨((-315,180,-840),(-780,315,360),(-360,-840,-45)),0,0,42⟩
/-- Rotation entry 901 in the panel certificates modulo 61. -/
def e61_901 : Entry := ⟨((-840,360,-45),(-180,-315,840),(315,780,360)),0,0,44⟩
/-- Rotation entry 902 in the panel certificates modulo 61. -/
def e61_902 : Entry := ⟨((-840,-45,-360),(-315,-360,780),(-180,840,315)),0,0,45⟩
/-- Rotation entry 903 in the panel certificates modulo 61. -/
def e61_903 : Entry := ⟨((-780,360,-315),(-360,-45,840),(-315,-840,-180)),0,0,46⟩
/-- Rotation entry 904 in the panel certificates modulo 61. -/
def e61_904 : Entry := ⟨((-675,-300,-540),(300,540,-675),(-540,675,300)),0,0,48⟩
/-- Rotation entry 905 in the panel certificates modulo 61. -/
def e61_905 : Entry := ⟨((-300,540,-675),(675,-300,-540),(-540,-675,-300)),0,0,49⟩
/-- Rotation entry 906 in the panel certificates modulo 61. -/
def e61_906 : Entry := ⟨((-540,300,-675),(-300,675,540),(675,540,-300)),0,0,50⟩
/-- Rotation entry 907 in the panel certificates modulo 61. -/
def e61_907 : Entry := ⟨((-840,-45,360),(-180,840,-315),(315,360,780)),0,0,51⟩
/-- Rotation entry 908 in the panel certificates modulo 61. -/
def e61_908 : Entry := ⟨((-315,-840,180),(-780,360,315),(-360,-45,-840)),0,0,52⟩
/-- Rotation entry 909 in the panel certificates modulo 61. -/
def e61_909 : Entry := ⟨((-780,-315,360),(-360,840,-45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 910 in the panel certificates modulo 61. -/
def e61_910 : Entry := ⟨((-840,-360,-45),(-315,780,-360),(-180,315,840)),0,0,55⟩
/-- Rotation entry 911 in the panel certificates modulo 61. -/
def e61_911 : Entry := ⟨((-360,780,-315),(45,360,840),(-840,-315,180)),0,0,59⟩
/-- Rotation entry 912 in the panel certificates modulo 61. -/
def e61_912 : Entry := ⟨((-45,-840,360),(840,-180,-315),(-360,-315,-780)),0,0,60⟩
/-- Rotation entry 913 in the panel certificates modulo 61. -/
def e61_913 : Entry := ⟨((-840,315,-180),(-45,360,840),(-360,-780,315)),0,0,62⟩
/-- Rotation entry 914 in the panel certificates modulo 61. -/
def e61_914 : Entry := ⟨((-815,-410,-70),(370,-785,290),(190,-230,-865)),2,0,21⟩
/-- Rotation entry 915 in the panel certificates modulo 61. -/
def e61_915 : Entry := ⟨((-850,290,175),(335,650,550),(50,575,-710)),2,0,24⟩
/-- Rotation entry 916 in the panel certificates modulo 61. -/
def e61_916 : Entry := ⟨((-470,-710,335),(10,385,830),(-785,430,-190)),2,0,37⟩
/-- Rotation entry 917 in the panel certificates modulo 61. -/
def e61_917 : Entry := ⟨((-710,550,-175),(-50,-335,-850),(-575,-650,290)),2,0,40⟩
/-- Rotation entry 918 in the panel certificates modulo 61. -/
def e61_918 : Entry := ⟨((-190,-430,-785),(335,710,-470),(830,-385,10)),2,0,41⟩
/-- Rotation entry 919 in the panel certificates modulo 61. -/
def e61_919 : Entry := ⟨((-190,-370,-815),(230,785,-410),(-865,290,70)),2,0,43⟩
/-- Rotation entry 920 in the panel certificates modulo 61. -/
def e61_920 : Entry := ⟨((-785,-470,-10),(190,-335,830),(430,-710,-385)),2,0,47⟩
/-- Rotation entry 921 in the panel certificates modulo 61. -/
def e61_921 : Entry := ⟨((-550,710,175),(650,575,-290),(-335,-50,-850)),2,0,61⟩
/-- Rotation entry 922 in the panel certificates modulo 61. -/
def e61_922 : Entry := ⟨((-815,-70,-410),(370,290,-785),(190,-865,-230)),3,0,23⟩
/-- Rotation entry 923 in the panel certificates modulo 61. -/
def e61_923 : Entry := ⟨((-850,175,290),(335,550,650),(50,-710,575)),3,0,27⟩
/-- Rotation entry 924 in the panel certificates modulo 61. -/
def e61_924 : Entry := ⟨((-785,-10,-470),(190,830,-335),(430,-385,-710)),3,0,32⟩
/-- Rotation entry 925 in the panel certificates modulo 61. -/
def e61_925 : Entry := ⟨((-550,175,710),(650,-290,575),(-335,-850,-50)),3,0,37⟩
/-- Rotation entry 926 in the panel certificates modulo 61. -/
def e61_926 : Entry := ⟨((-710,-175,550),(-50,-850,-335),(-575,290,-650)),3,0,54⟩
/-- Rotation entry 927 in the panel certificates modulo 61. -/
def e61_927 : Entry := ⟨((-190,-815,-370),(230,-410,785),(-865,70,290)),3,0,57⟩
/-- Rotation entry 928 in the panel certificates modulo 61. -/
def e61_928 : Entry := ⟨((-470,335,-710),(10,830,385),(-785,-190,430)),3,0,61⟩
/-- Rotation entry 929 in the panel certificates modulo 61. -/
def e61_929 : Entry := ⟨((-645,540,360),(36,-477,780),(-648,-564,-315)),0,1,21⟩
/-- Rotation entry 930 in the panel certificates modulo 61. -/
def e61_930 : Entry := ⟨((-732,549,0),(540,720,-165),(99,132,900)),0,1,24⟩
/-- Rotation entry 931 in the panel certificates modulo 61. -/
def e61_931 : Entry := ⟨((-360,45,-840),(813,-216,-360),(-216,-888,45)),0,1,39⟩
/-- Rotation entry 932 in the panel certificates modulo 61. -/
def e61_932 : Entry := ⟨((-180,-840,-315),(252,261,-840),(-861,252,-180)),0,1,40⟩
/-- Rotation entry 933 in the panel certificates modulo 61. -/
def e61_933 : Entry := ⟨((477,-564,-540),(-36,-648,645),(-780,-315,-360)),0,1,43⟩
/-- Rotation entry 934 in the panel certificates modulo 61. -/
def e61_934 : Entry := ⟨((-837,84,360),(216,-612,645),(300,675,540)),0,1,47⟩
/-- Rotation entry 935 in the panel certificates modulo 61. -/
def e61_935 : Entry := ⟨((315,-180,-840),(-408,756,-315),(-756,-483,-180)),0,1,56⟩
/-- Rotation entry 936 in the panel certificates modulo 61. -/
def e61_936 : Entry := ⟨((-645,360,540),(36,780,-477),(-648,-315,-564)),0,2,23⟩
/-- Rotation entry 937 in the panel certificates modulo 61. -/
def e61_937 : Entry := ⟨((-540,165,-720),(99,900,132),(-732,0,549)),0,2,27⟩
/-- Rotation entry 938 in the panel certificates modulo 61. -/
def e61_938 : Entry := ⟨((-837,360,84),(216,645,-612),(300,540,675)),0,2,32⟩
/-- Rotation entry 939 in the panel certificates modulo 61. -/
def e61_939 : Entry := ⟨((315,-840,-180),(-408,-315,756),(-756,-180,-483)),0,2,39⟩
/-- Rotation entry 940 in the panel certificates modulo 61. -/
def e61_940 : Entry := ⟨((-180,-315,-840),(252,-840,261),(-861,-180,252)),0,2,54⟩
/-- Rotation entry 941 in the panel certificates modulo 61. -/
def e61_941 : Entry := ⟨((-360,-840,45),(813,-360,-216),(-216,45,-888)),0,2,56⟩
/-- Rotation entry 942 in the panel certificates modulo 61. -/
def e61_942 : Entry := ⟨((477,-540,-564),(-36,645,-648),(-780,-360,-315)),0,2,57⟩
/-- Rotation entry 943 in the panel certificates modulo 61. -/
def e61_943 : Entry := ⟨((-610,305,610),(610,610,305),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 944 in the panel certificates modulo 61. -/
def e61_944 : Entry := ⟨((-610,-610,305),(305,-610,-610),(610,-305,610)),1,0,0⟩
/-- Rotation entry 945 in the panel certificates modulo 61. -/
def e61_945 : Entry := ⟨((-610,610,305),(610,305,610),(-305,-610,610)),3,0,0⟩
/-- Rotation entry 946 in the panel certificates modulo 61. -/
def e61_946 : Entry := ⟨((305,-610,-610),(-610,-610,305),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 947 in the panel certificates modulo 61. -/
def e61_947 : Entry := ⟨((-732,549,0),(-549,-732,0),(0,0,-915)),0,1,0⟩
/-- Rotation entry 948 in the panel certificates modulo 61. -/
def e61_948 : Entry := ⟨((-720,-360,435),(165,540,720),(540,-645,360)),0,0,4⟩
/-- Rotation entry 949 in the panel certificates modulo 61. -/
def e61_949 : Entry := ⟨((-720,-360,-435),(540,-645,-360),(-165,-540,720)),0,0,5⟩
/-- Rotation entry 950 in the panel certificates modulo 61. -/
def e61_950 : Entry := ⟨((-540,-720,-165),(-645,360,540),(360,-435,720)),0,0,23⟩
/-- Rotation entry 951 in the panel certificates modulo 61. -/
def e61_951 : Entry := ⟨((360,-435,-720),(645,-360,540),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 952 in the panel certificates modulo 61. -/
def e61_952 : Entry := ⟨((360,-720,-435),(645,540,-360),(-540,165,-720)),0,0,27⟩
/-- Rotation entry 953 in the panel certificates modulo 61. -/
def e61_953 : Entry := ⟨((-180,840,-315),(-840,-45,360),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 954 in the panel certificates modulo 61. -/
def e61_954 : Entry := ⟨((315,-180,-840),(780,-315,360),(-360,-840,45)),0,0,56⟩
/-- Rotation entry 955 in the panel certificates modulo 61. -/
def e61_955 : Entry := ⟨((180,840,-315),(-315,360,780),(-840,45,-360)),0,0,58⟩
/-- Rotation entry 956 in the panel certificates modulo 61. -/
def e61_956 : Entry := ⟨((-840,-180,-315),(45,-840,360),(-360,315,780)),0,0,61⟩
/-- Rotation entry 957 in the panel certificates modulo 61. -/
def e61_957 : Entry := ⟨((-865,230,190),(-70,410,-815),(-290,-785,-370)),2,0,19⟩
/-- Rotation entry 958 in the panel certificates modulo 61. -/
def e61_958 : Entry := ⟨((-710,-545,-190),(490,-410,-655),(-305,610,-610)),2,0,38⟩
/-- Rotation entry 959 in the panel certificates modulo 61. -/
def e61_959 : Entry := ⟨((-655,-490,-410),(-610,305,610),(190,-710,545)),2,0,39⟩
/-- Rotation entry 960 in the panel certificates modulo 61. -/
def e61_960 : Entry := ⟨((-710,550,-175),(-575,-650,290),(-50,-335,-850)),2,0,40⟩
/-- Rotation entry 961 in the panel certificates modulo 61. -/
def e61_961 : Entry := ⟨((50,-850,-335),(710,-175,550),(-575,-290,650)),2,0,55⟩
/-- Rotation entry 962 in the panel certificates modulo 61. -/
def e61_962 : Entry := ⟨((10,-830,-385),(785,-190,430),(470,335,-710)),2,0,60⟩
/-- Rotation entry 963 in the panel certificates modulo 61. -/
def e61_963 : Entry := ⟨((-575,710,-50),(-290,-175,850),(-650,-550,-335)),3,0,19⟩
/-- Rotation entry 964 in the panel certificates modulo 61. -/
def e61_964 : Entry := ⟨((-70,-290,-865),(815,370,-190),(410,-785,230)),3,0,38⟩
/-- Rotation entry 965 in the panel certificates modulo 61. -/
def e61_965 : Entry := ⟨((370,-190,-815),(-290,-865,70),(-785,230,-410)),3,0,41⟩
/-- Rotation entry 966 in the panel certificates modulo 61. -/
def e61_966 : Entry := ⟨((-575,290,-650),(-710,-175,550),(50,850,335)),3,0,54⟩
/-- Rotation entry 967 in the panel certificates modulo 61. -/
def e61_967 : Entry := ⟨((-545,-190,-710),(-610,610,305),(410,655,-490)),3,0,55⟩
/-- Rotation entry 968 in the panel certificates modulo 61. -/
def e61_968 : Entry := ⟨((-650,575,-290),(550,710,175),(-335,50,850)),3,0,60⟩
/-- Rotation entry 969 in the panel certificates modulo 61. -/
def e61_969 : Entry := ⟨((-540,-165,-720),(-99,900,-132),(-732,0,549)),0,2,21⟩
/-- Rotation entry 970 in the panel certificates modulo 61. -/
def e61_970 : Entry := ⟨((-645,-540,-360),(216,300,-837),(612,-675,-84)),0,2,28⟩
/-- Rotation entry 971 in the panel certificates modulo 61. -/
def e61_971 : Entry := ⟨((-180,-840,-315),(-483,-180,756),(-756,315,-408)),0,2,40⟩
/-- Rotation entry 972 in the panel certificates modulo 61. -/
def e61_972 : Entry := ⟨((-549,0,-732),(-732,0,549),(0,915,0)),0,2,0⟩
/-- Rotation entry 973 in the panel certificates modulo 61. -/
def e61_973 : Entry := ⟨((0,549,-732),(915,0,0),(0,732,549)),0,6,0⟩
/-- Rotation entry 974 in the panel certificates modulo 61. -/
def e61_974 : Entry := ⟨((-540,-360,-645),(720,-435,-360),(-165,-720,540)),0,0,3⟩
/-- Rotation entry 975 in the panel certificates modulo 61. -/
def e61_975 : Entry := ⟨((-540,675,300),(300,540,-675),(-675,-300,-540)),0,0,48⟩
/-- Rotation entry 976 in the panel certificates modulo 61. -/
def e61_976 : Entry := ⟨((-315,840,-180),(780,360,315),(360,-45,-840)),0,0,57⟩
/-- Rotation entry 977 in the panel certificates modulo 61. -/
def e61_977 : Entry := ⟨((-785,370,290),(230,-190,865),(-410,-815,-70)),2,0,4⟩
/-- Rotation entry 978 in the panel certificates modulo 61. -/
def e61_978 : Entry := ⟨((-545,-410,-610),(190,655,-610),(710,-490,-305)),2,0,12⟩
/-- Rotation entry 979 in the panel certificates modulo 61. -/
def e61_979 : Entry := ⟨((-335,-830,-190),(710,-385,430),(470,-10,-785)),2,0,34⟩
/-- Rotation entry 980 in the panel certificates modulo 61. -/
def e61_980 : Entry := ⟨((10,-910,-95),(190,95,-890),(-895,10,-190)),3,0,4⟩
/-- Rotation entry 981 in the panel certificates modulo 61. -/
def e61_981 : Entry := ⟨((490,65,-770),(670,-490,385),(-385,-770,-310)),3,0,21⟩
/-- Rotation entry 982 in the panel certificates modulo 61. -/
def e61_982 : Entry := ⟨((-815,-70,-410),(-370,-290,785),(190,-865,-230)),3,0,23⟩
/-- Rotation entry 983 in the panel certificates modulo 61. -/
def e61_983 : Entry := ⟨((-910,-65,-70),(-70,910,65),(-65,-70,910)),3,0,34⟩
/-- Rotation entry 984 in the panel certificates modulo 61. -/
def e61_984 : Entry := ⟨((-230,785,-410),(190,-370,-815),(-865,-290,-70)),3,0,42⟩
/-- Rotation entry 985 in the panel certificates modulo 61. -/
def e61_985 : Entry := ⟨((-900,-165,0),(-132,720,549),(-99,540,-732)),0,2,12⟩
/-- Rotation entry 986 in the panel certificates modulo 61. -/
def e61_986 : Entry := ⟨((-675,540,-300),(-252,165,864),(-564,-720,-27)),0,2,47⟩
/-- Rotation entry 987 in the panel certificates modulo 61. -/
def e61_987 : Entry := ⟨((-144,435,-792),(840,360,45),(-333,720,456)),0,2,55⟩
/-- Rotation entry 988 in the panel certificates modulo 61. -/
def e61_988 : Entry := ⟨((-540,-165,-720),(-645,540,360),(360,720,-435)),0,0,21⟩
/-- Rotation entry 989 in the panel certificates modulo 61. -/
def e61_989 : Entry := ⟨((-792,435,144),(456,720,333),(-45,-360,840)),0,2,37⟩
/-- Rotation entry 990 in the panel certificates modulo 61. -/
def e61_990 : Entry := ⟨((-813,-360,216),(-360,840,45),(216,45,888)),0,2,43⟩
/-- Rotation entry 991 in the panel certificates modulo 61. -/
def e61_991 : Entry := ⟨((-830,-335,-190),(-223,50,886),(-314,850,-127)),2,2,32⟩
/-- Rotation entry 992 in the panel certificates modulo 61. -/
def e61_992 : Entry := ⟨((-720,-435,-360),(540,-360,-645),(-165,720,-540)),0,0,10⟩
/-- Rotation entry 993 in the panel certificates modulo 61. -/
def e61_993 : Entry := ⟨((-360,-645,-540),(-720,540,-165),(-435,-360,720)),0,0,17⟩
/-- Rotation entry 994 in the panel certificates modulo 61. -/
def e61_994 : Entry := ⟨((0,-900,-165),(0,165,-900),(-915,0,0)),0,0,30⟩
/-- Rotation entry 995 in the panel certificates modulo 61. -/
def e61_995 : Entry := ⟨((-840,-315,-180),(45,360,-840),(-360,780,315)),0,0,37⟩
/-- Rotation entry 996 in the panel certificates modulo 61. -/
def e61_996 : Entry := ⟨((315,-840,-180),(780,360,-315),(-360,45,-840)),0,0,39⟩
/-- Rotation entry 997 in the panel certificates modulo 61. -/
def e61_997 : Entry := ⟨((180,-315,840),(-315,780,360),(-840,-360,45)),0,0,41⟩
/-- Rotation entry 998 in the panel certificates modulo 61. -/
def e61_998 : Entry := ⟨((-180,-315,840),(-840,360,-45),(-315,-780,-360)),0,0,44⟩
/-- Rotation entry 999 in the panel certificates modulo 61. -/
def e61_999 : Entry := ⟨((-575,-50,710),(-290,850,-175),(-650,-335,-550)),2,0,16⟩
/-- Rotation entry 1000 in the panel certificates modulo 61. -/
def e61_1000 : Entry := ⟨((-550,-175,-710),(-335,850,50),(-650,-290,575)),2,0,36⟩
/-- Rotation entry 1001 in the panel certificates modulo 61. -/
def e61_1001 : Entry := ⟨((-575,-650,290),(-710,550,-175),(50,335,850)),2,0,40⟩
/-- Rotation entry 1002 in the panel certificates modulo 61. -/
def e61_1002 : Entry := ⟨((-545,-710,-190),(-610,305,610),(410,-490,655)),2,0,45⟩
/-- Rotation entry 1003 in the panel certificates modulo 61. -/
def e61_1003 : Entry := ⟨((370,-815,-190),(-290,70,-865),(-785,-410,230)),2,0,58⟩
/-- Rotation entry 1004 in the panel certificates modulo 61. -/
def e61_1004 : Entry := ⟨((-70,-865,-290),(815,-190,370),(410,230,-785)),2,0,59⟩
/-- Rotation entry 1005 in the panel certificates modulo 61. -/
def e61_1005 : Entry := ⟨((-865,190,230),(-70,-815,410),(-290,-370,-785)),3,0,16⟩
/-- Rotation entry 1006 in the panel certificates modulo 61. -/
def e61_1006 : Entry := ⟨((10,-385,-830),(785,430,-190),(470,-710,335)),3,0,36⟩
/-- Rotation entry 1007 in the panel certificates modulo 61. -/
def e61_1007 : Entry := ⟨((50,-335,-850),(710,550,-175),(-575,650,-290)),3,0,45⟩
/-- Rotation entry 1008 in the panel certificates modulo 61. -/
def e61_1008 : Entry := ⟨((-710,-175,550),(-575,290,-650),(-50,-850,-335)),3,0,54⟩
/-- Rotation entry 1009 in the panel certificates modulo 61. -/
def e61_1009 : Entry := ⟨((-655,-410,-490),(-610,610,305),(190,545,-710)),3,0,56⟩
/-- Rotation entry 1010 in the panel certificates modulo 61. -/
def e61_1010 : Entry := ⟨((-710,-190,-545),(490,-655,-410),(-305,-610,610)),3,0,59⟩
/-- Rotation entry 1011 in the panel certificates modulo 61. -/
def e61_1011 : Entry := ⟨((-732,549,0),(540,720,165),(-99,-132,900)),0,1,23⟩
/-- Rotation entry 1012 in the panel certificates modulo 61. -/
def e61_1012 : Entry := ⟨((-645,-360,-540),(216,-837,300),(612,-84,-675)),0,1,26⟩
/-- Rotation entry 1013 in the panel certificates modulo 61. -/
def e61_1013 : Entry := ⟨((-675,-300,540),(-252,864,165),(-564,-27,-720)),0,1,32⟩
/-- Rotation entry 1014 in the panel certificates modulo 61. -/
def e61_1014 : Entry := ⟨((-180,-315,-840),(-483,756,-180),(-756,-408,315)),0,1,54⟩
/-- Rotation entry 1015 in the panel certificates modulo 61. -/
def e61_1015 : Entry := ⟨((-549,-732,0),(-732,549,0),(0,0,915)),0,1,0⟩
/-- Rotation entry 1016 in the panel certificates modulo 61. -/
def e61_1016 : Entry := ⟨((-830,-385,10),(-190,430,785),(-335,710,-470)),3,0,44⟩
/-- Rotation entry 1017 in the panel certificates modulo 61. -/
def e61_1017 : Entry := ⟨((-483,756,180),(180,315,-840),(-756,-408,-315)),0,1,44⟩
/-- Rotation entry 1018 in the panel certificates modulo 61. -/
def e61_1018 : Entry := ⟨((-813,216,-360),(-360,45,840),(216,888,45)),0,1,57⟩
/-- Rotation entry 1019 in the panel certificates modulo 61. -/
def e61_1019 : Entry := ⟨((-830,-190,-335),(-223,886,50),(-314,-127,850)),3,1,47⟩
/-- Rotation entry 1020 in the panel certificates modulo 61. -/
def e61_1020 : Entry := ⟨((0,-732,549),(915,0,0),(0,549,732)),0,5,0⟩
/-- Rotation entry 1021 in the panel certificates modulo 61. -/
def e61_1021 : Entry := ⟨((-540,-645,-360),(720,-360,-435),(-165,540,-720)),0,0,8⟩
/-- Rotation entry 1022 in the panel certificates modulo 61. -/
def e61_1022 : Entry := ⟨((0,-900,165),(0,-165,-900),(-915,0,0)),0,0,29⟩
/-- Rotation entry 1023 in the panel certificates modulo 61. -/
def e61_1023 : Entry := ⟨((-540,300,675),(300,-675,540),(-675,-540,-300)),0,0,31⟩
/-- Rotation entry 1024 in the panel certificates modulo 61. -/
def e61_1024 : Entry := ⟨((-315,-180,840),(780,315,360),(360,-840,-45)),0,0,43⟩
/-- Rotation entry 1025 in the panel certificates modulo 61. -/
def e61_1025 : Entry := ⟨((10,-95,-910),(190,-890,95),(-895,-190,10)),2,0,2⟩
/-- Rotation entry 1026 in the panel certificates modulo 61. -/
def e61_1026 : Entry := ⟨((-815,-410,-70),(-370,785,-290),(190,-230,-865)),2,0,21⟩
/-- Rotation entry 1027 in the panel certificates modulo 61. -/
def e61_1027 : Entry := ⟨((490,-770,65),(670,385,-490),(-385,-310,-770)),2,0,23⟩
/-- Rotation entry 1028 in the panel certificates modulo 61. -/
def e61_1028 : Entry := ⟨((-910,-70,-65),(-70,65,910),(-65,910,-70)),2,0,49⟩
/-- Rotation entry 1029 in the panel certificates modulo 61. -/
def e61_1029 : Entry := ⟨((-230,-410,785),(190,-815,-370),(-865,-70,-290)),2,0,52⟩
/-- Rotation entry 1030 in the panel certificates modulo 61. -/
def e61_1030 : Entry := ⟨((-785,290,370),(230,865,-190),(-410,-70,-815)),3,0,2⟩
/-- Rotation entry 1031 in the panel certificates modulo 61. -/
def e61_1031 : Entry := ⟨((-545,-610,-410),(190,-610,655),(710,-305,-490)),3,0,7⟩
/-- Rotation entry 1032 in the panel certificates modulo 61. -/
def e61_1032 : Entry := ⟨((-335,-190,-830),(710,430,-385),(470,-785,-10)),3,0,49⟩
/-- Rotation entry 1033 in the panel certificates modulo 61. -/
def e61_1033 : Entry := ⟨((-900,0,-165),(-132,549,720),(-99,-732,540)),0,1,7⟩
/-- Rotation entry 1034 in the panel certificates modulo 61. -/
def e61_1034 : Entry := ⟨((-144,-792,435),(840,45,360),(-333,456,720)),0,1,45⟩
/-- Rotation entry 1035 in the panel certificates modulo 61. -/
def e61_1035 : Entry := ⟨((549,732,0),(0,0,-915),(-732,549,0)),0,1,0⟩
/-- Rotation entry 1036 in the panel certificates modulo 61. -/
def e61_1036 : Entry := ⟨((549,0,732),(0,-915,0),(-732,0,549)),0,2,0⟩
/-- Rotation entry 1037 in the panel certificates modulo 61. -/
def e61_1037 : Entry := ⟨((-549,732,0),(0,0,-915),(732,549,0)),0,4,0⟩
/-- Rotation entry 1038 in the panel certificates modulo 61. -/
def e61_1038 : Entry := ⟨((610,610,-305),(671,-610,122),(122,305,854)),1,3,0⟩
/-- Rotation entry 1039 in the panel certificates modulo 61. -/
def e61_1039 : Entry := ⟨((671,610,122),(610,-610,-305),(122,-305,854)),3,3,0⟩
/-- Rotation entry 1040 in the panel certificates modulo 61. -/
def e61_1040 : Entry := ⟨((305,-122,854),(610,-610,-305),(610,671,-122)),3,5,0⟩
/-- Rotation entry 1041 in the panel certificates modulo 61. -/
def e61_1041 : Entry := ⟨((610,122,671),(305,-854,-122),(610,305,-610)),4,5,0⟩
/-- Rotation entry 1042 in the panel certificates modulo 61. -/
def e61_1042 : Entry := ⟨((0,0,915),(-165,-900,0),(-900,165,0)),0,0,1⟩
/-- Rotation entry 1043 in the panel certificates modulo 61. -/
def e61_1043 : Entry := ⟨((165,720,540),(-720,435,-360),(-540,-360,645)),0,0,2⟩
/-- Rotation entry 1044 in the panel certificates modulo 61. -/
def e61_1044 : Entry := ⟨((165,540,720),(-720,-360,435),(-540,645,-360)),0,0,4⟩
/-- Rotation entry 1045 in the panel certificates modulo 61. -/
def e61_1045 : Entry := ⟨((0,915,0),(-165,0,-900),(-900,0,165)),0,0,6⟩
/-- Rotation entry 1046 in the panel certificates modulo 61. -/
def e61_1046 : Entry := ⟨((0,915,0),(165,0,-900),(900,0,165)),0,0,7⟩
/-- Rotation entry 1047 in the panel certificates modulo 61. -/
def e61_1047 : Entry := ⟨((-165,540,720),(720,-360,435),(540,645,-360)),0,0,9⟩
/-- Rotation entry 1048 in the panel certificates modulo 61. -/
def e61_1048 : Entry := ⟨((540,-360,645),(165,-720,-540),(720,435,-360)),0,0,11⟩
/-- Rotation entry 1049 in the panel certificates modulo 61. -/
def e61_1049 : Entry := ⟨((0,0,915),(165,-900,0),(900,165,0)),0,0,12⟩
/-- Rotation entry 1050 in the panel certificates modulo 61. -/
def e61_1050 : Entry := ⟨((360,540,-645),(-720,-165,-540),(-435,720,360)),0,0,13⟩
/-- Rotation entry 1051 in the panel certificates modulo 61. -/
def e61_1051 : Entry := ⟨((-360,540,-645),(720,-165,-540),(435,720,360)),0,0,20⟩
/-- Rotation entry 1052 in the panel certificates modulo 61. -/
def e61_1052 : Entry := ⟨((360,720,435),(-645,540,-360),(540,165,-720)),0,0,22⟩
/-- Rotation entry 1053 in the panel certificates modulo 61. -/
def e61_1053 : Entry := ⟨((360,435,720),(-645,-360,540),(540,-720,165)),0,0,25⟩
/-- Rotation entry 1054 in the panel certificates modulo 61. -/
def e61_1054 : Entry := ⟨((645,360,540),(540,-720,-165),(360,435,-720)),0,0,26⟩
/-- Rotation entry 1055 in the panel certificates modulo 61. -/
def e61_1055 : Entry := ⟨((645,540,-360),(360,-720,-435),(540,-165,720)),0,0,27⟩
/-- Rotation entry 1056 in the panel certificates modulo 61. -/
def e61_1056 : Entry := ⟨((645,540,360),(540,-165,-720),(360,-720,435)),0,0,28⟩
/-- Rotation entry 1057 in the panel certificates modulo 61. -/
def e61_1057 : Entry := ⟨((300,540,675),(540,-675,300),(675,300,-540)),0,0,32⟩
/-- Rotation entry 1058 in the panel certificates modulo 61. -/
def e61_1058 : Entry := ⟨((675,-300,540),(300,-540,-675),(540,675,-300)),0,0,33⟩
/-- Rotation entry 1059 in the panel certificates modulo 61. -/
def e61_1059 : Entry := ⟨((-45,840,360),(360,-315,780),(-840,-180,315)),0,0,35⟩
/-- Rotation entry 1060 in the panel certificates modulo 61. -/
def e61_1060 : Entry := ⟨((-840,315,180),(-45,360,-840),(360,780,315)),0,0,36⟩
/-- Rotation entry 1061 in the panel certificates modulo 61. -/
def e61_1061 : Entry := ⟨((840,315,180),(45,360,-840),(-360,780,315)),0,0,37⟩
/-- Rotation entry 1062 in the panel certificates modulo 61. -/
def e61_1062 : Entry := ⟨((45,840,360),(-360,-315,780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 1063 in the panel certificates modulo 61. -/
def e61_1063 : Entry := ⟨((360,-45,840),(780,360,-315),(-315,840,180)),0,0,39⟩
/-- Rotation entry 1064 in the panel certificates modulo 61. -/
def e61_1064 : Entry := ⟨((315,-360,780),(840,-45,-360),(180,840,315)),0,0,40⟩
/-- Rotation entry 1065 in the panel certificates modulo 61. -/
def e61_1065 : Entry := ⟨((-315,780,360),(180,-315,840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 1066 in the panel certificates modulo 61. -/
def e61_1066 : Entry := ⟨((-780,315,360),(-315,180,-840),(360,840,45)),0,0,42⟩
/-- Rotation entry 1067 in the panel certificates modulo 61. -/
def e61_1067 : Entry := ⟨((780,315,360),(315,180,-840),(-360,840,45)),0,0,43⟩
/-- Rotation entry 1068 in the panel certificates modulo 61. -/
def e61_1068 : Entry := ⟨((315,780,360),(-180,-315,840),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 1069 in the panel certificates modulo 61. -/
def e61_1069 : Entry := ⟨((-360,-45,840),(-780,360,-315),(315,840,180)),0,0,46⟩
/-- Rotation entry 1070 in the panel certificates modulo 61. -/
def e61_1070 : Entry := ⟨((300,540,-675),(-540,675,300),(675,300,540)),0,0,48⟩
/-- Rotation entry 1071 in the panel certificates modulo 61. -/
def e61_1071 : Entry := ⟨((675,540,-300),(300,-675,-540),(540,-300,675)),0,0,50⟩
/-- Rotation entry 1072 in the panel certificates modulo 61. -/
def e61_1072 : Entry := ⟨((-360,840,-45),(-780,-315,360),(315,180,840)),0,0,53⟩
/-- Rotation entry 1073 in the panel certificates modulo 61. -/
def e61_1073 : Entry := ⟨((315,780,-360),(840,-360,-45),(180,315,840)),0,0,54⟩
/-- Rotation entry 1074 in the panel certificates modulo 61. -/
def e61_1074 : Entry := ⟨((-315,780,-360),(-840,-360,-45),(-180,315,840)),0,0,55⟩
/-- Rotation entry 1075 in the panel certificates modulo 61. -/
def e61_1075 : Entry := ⟨((780,-315,360),(315,-180,-840),(360,840,-45)),0,0,56⟩
/-- Rotation entry 1076 in the panel certificates modulo 61. -/
def e61_1076 : Entry := ⟨((780,360,315),(315,-840,180),(-360,45,840)),0,0,57⟩
/-- Rotation entry 1077 in the panel certificates modulo 61. -/
def e61_1077 : Entry := ⟨((-315,360,780),(180,840,-315),(840,-45,360)),0,0,58⟩
/-- Rotation entry 1078 in the panel certificates modulo 61. -/
def e61_1078 : Entry := ⟨((45,360,840),(-360,780,-315),(840,315,-180)),0,0,59⟩
/-- Rotation entry 1079 in the panel certificates modulo 61. -/
def e61_1079 : Entry := ⟨((840,180,315),(45,-840,360),(-360,315,780)),0,0,61⟩
/-- Rotation entry 1080 in the panel certificates modulo 61. -/
def e61_1080 : Entry := ⟨((-45,360,840),(-840,315,-180),(360,780,-315)),0,0,62⟩
/-- Rotation entry 1081 in the panel certificates modulo 61. -/
def e61_1081 : Entry := ⟨((-190,890,95),(-895,-190,-10),(-10,95,-910)),1,0,3⟩
/-- Rotation entry 1082 in the panel certificates modulo 61. -/
def e61_1082 : Entry := ⟨((-95,10,910),(-190,-895,-10),(-890,190,-95)),1,0,14⟩
/-- Rotation entry 1083 in the panel certificates modulo 61. -/
def e61_1083 : Entry := ⟨((650,335,-550),(-575,-50,-710),(-290,850,175)),1,0,15⟩
/-- Rotation entry 1084 in the panel certificates modulo 61. -/
def e61_1084 : Entry := ⟨((335,470,710),(830,-10,-385),(190,-785,430)),1,0,45⟩
/-- Rotation entry 1085 in the panel certificates modulo 61. -/
def e61_1085 : Entry := ⟨((470,-10,785),(710,-385,-430),(335,830,-190)),1,0,47⟩
/-- Rotation entry 1086 in the panel certificates modulo 61. -/
def e61_1086 : Entry := ⟨((-410,490,655),(-610,305,-610),(545,710,-190)),1,0,51⟩
/-- Rotation entry 1087 in the panel certificates modulo 61. -/
def e61_1087 : Entry := ⟨((710,575,-50),(-550,650,-335),(175,-290,-850)),2,0,3⟩
/-- Rotation entry 1088 in the panel certificates modulo 61. -/
def e61_1088 : Entry := ⟨((175,850,290),(-710,-50,575),(550,-335,650)),2,0,5⟩
/-- Rotation entry 1089 in the panel certificates modulo 61. -/
def e61_1089 : Entry := ⟨((-65,490,770),(-770,385,-310),(490,670,-385)),2,0,8⟩
/-- Rotation entry 1090 in the panel certificates modulo 61. -/
def e61_1090 : Entry := ⟨((290,-175,850),(-575,-710,50),(-650,550,335)),2,0,14⟩
/-- Rotation entry 1091 in the panel certificates modulo 61. -/
def e61_1091 : Entry := ⟨((385,670,-490),(-310,-385,-770),(-770,490,65)),2,0,15⟩
/-- Rotation entry 1092 in the panel certificates modulo 61. -/
def e61_1092 : Entry := ⟨((-370,785,-290),(-815,-410,-70),(-190,230,865)),2,0,21⟩
/-- Rotation entry 1093 in the panel certificates modulo 61. -/
def e61_1093 : Entry := ⟨((305,710,490),(-610,545,-410),(-610,-190,655)),2,0,29⟩
/-- Rotation entry 1094 in the panel certificates modulo 61. -/
def e61_1094 : Entry := ⟨((-305,490,710),(610,-410,545),(610,655,-190)),2,0,30⟩
/-- Rotation entry 1095 in the panel certificates modulo 61. -/
def e61_1095 : Entry := ⟨((190,-335,830),(-785,-470,-10),(-430,710,385)),2,0,47⟩
/-- Rotation entry 1096 in the panel certificates modulo 61. -/
def e61_1096 : Entry := ⟨((-190,785,430),(-830,10,-385),(335,470,-710)),2,0,51⟩
/-- Rotation entry 1097 in the panel certificates modulo 61. -/
def e61_1097 : Entry := ⟨((785,-290,370),(-230,-865,-190),(-410,-70,815)),4,0,3⟩
/-- Rotation entry 1098 in the panel certificates modulo 61. -/
def e61_1098 : Entry := ⟨((895,-10,-190),(190,95,890),(-10,910,-95)),4,0,5⟩
/-- Rotation entry 1099 in the panel certificates modulo 61. -/
def e61_1099 : Entry := ⟨((785,370,-290),(-230,-190,-865),(-410,815,-70)),4,0,8⟩
/-- Rotation entry 1100 in the panel certificates modulo 61. -/
def e61_1100 : Entry := ⟨((310,770,-385),(-770,65,-490),(385,-490,-670)),4,0,14⟩
/-- Rotation entry 1101 in the panel certificates modulo 61. -/
def e61_1101 : Entry := ⟨((-95,-190,890),(910,-10,95),(-10,895,190)),4,0,21⟩
/-- Rotation entry 1102 in the panel certificates modulo 61. -/
def e61_1102 : Entry := ⟨((190,335,830),(-430,-710,385),(-785,470,-10)),4,0,31⟩
/-- Rotation entry 1103 in the panel certificates modulo 61. -/
def e61_1103 : Entry := ⟨((-70,910,-65),(910,65,-70),(65,70,910)),4,0,47⟩
/-- Rotation entry 1104 in the panel certificates modulo 61. -/
def e61_1104 : Entry := ⟨((477,780,-36),(-564,315,-648),(540,-360,-645)),0,3,10⟩
/-- Rotation entry 1105 in the panel certificates modulo 61. -/
def e61_1105 : Entry := ⟨((549,720,-132),(732,-540,99),(0,-165,-900)),0,3,29⟩
/-- Rotation entry 1106 in the panel certificates modulo 61. -/
def e61_1106 : Entry := ⟨((0,-165,900),(549,-720,-132),(732,540,99)),0,3,30⟩
/-- Rotation entry 1107 in the panel certificates modulo 61. -/
def e61_1107 : Entry := ⟨((483,-180,756),(180,-840,-315),(-756,-315,408)),0,3,45⟩
/-- Rotation entry 1108 in the panel certificates modulo 61. -/
def e61_1108 : Entry := ⟨((-540,645,360),(-675,-612,84),(300,-216,837)),0,5,5⟩
/-- Rotation entry 1109 in the panel certificates modulo 61. -/
def e61_1109 : Entry := ⟨((540,645,360),(675,-612,84),(-300,-216,837)),0,5,8⟩
/-- Rotation entry 1110 in the panel certificates modulo 61. -/
def e61_1110 : Entry := ⟨((-165,720,-540),(900,132,-99),(0,549,732)),0,5,10⟩
/-- Rotation entry 1111 in the panel certificates modulo 61. -/
def e61_1111 : Entry := ⟨((-300,864,27),(-675,-252,564),(-540,-165,-720)),0,5,21⟩
/-- Rotation entry 1112 in the panel certificates modulo 61. -/
def e61_1112 : Entry := ⟨((915,0,0),(0,621,-672),(0,672,621)),0,5,29⟩
/-- Rotation entry 1113 in the panel certificates modulo 61. -/
def e61_1113 : Entry := ⟨((915,0,0),(0,819,-408),(0,408,819)),0,5,30⟩
/-- Rotation entry 1114 in the panel certificates modulo 61. -/
def e61_1114 : Entry := ⟨((840,45,360),(-360,216,813),(45,888,-216)),0,5,45⟩
/-- Rotation entry 1115 in the panel certificates modulo 61. -/
def e61_1115 : Entry := ⟨((865,-190,230),(-118,430,799),(274,785,-382)),4,3,15⟩
/-- Rotation entry 1116 in the panel certificates modulo 61. -/
def e61_1116 : Entry := ⟨((-549,0,732),(0,-915,0),(732,0,549)),0,3,0⟩
/-- Rotation entry 1117 in the panel certificates modulo 61. -/
def e61_1117 : Entry := ⟨((-305,-122,854),(-610,-610,-305),(-610,671,-122)),2,5,0⟩
/-- Rotation entry 1118 in the panel certificates modulo 61. -/
def e61_1118 : Entry := ⟨((305,854,-122),(610,-305,-610),(610,-122,671)),2,6,0⟩
/-- Rotation entry 1119 in the panel certificates modulo 61. -/
def e61_1119 : Entry := ⟨((-305,854,-122),(-610,-305,-610),(-610,-122,671)),3,6,0⟩
/-- Rotation entry 1120 in the panel certificates modulo 61. -/
def e61_1120 : Entry := ⟨((610,671,122),(305,-122,-854),(610,-610,305)),4,6,0⟩
/-- Rotation entry 1121 in the panel certificates modulo 61. -/
def e61_1121 : Entry := ⟨((300,-675,540),(-540,300,675),(675,540,300)),0,0,31⟩
/-- Rotation entry 1122 in the panel certificates modulo 61. -/
def e61_1122 : Entry := ⟨((-45,840,360),(-840,-180,315),(360,-315,780)),0,0,35⟩
/-- Rotation entry 1123 in the panel certificates modulo 61. -/
def e61_1123 : Entry := ⟨((-315,-360,780),(-840,-45,-360),(-180,840,315)),0,0,45⟩
/-- Rotation entry 1124 in the panel certificates modulo 61. -/
def e61_1124 : Entry := ⟨((300,675,540),(540,300,-675),(675,-540,300)),0,0,47⟩
/-- Rotation entry 1125 in the panel certificates modulo 61. -/
def e61_1125 : Entry := ⟨((-780,360,315),(-315,-840,180),(360,45,840)),0,0,52⟩
/-- Rotation entry 1126 in the panel certificates modulo 61. -/
def e61_1126 : Entry := ⟨((-840,180,315),(-45,-840,360),(360,315,780)),0,0,60⟩
/-- Rotation entry 1127 in the panel certificates modulo 61. -/
def e61_1127 : Entry := ⟨((-190,95,890),(-895,-10,-190),(-10,-910,95)),1,0,8⟩
/-- Rotation entry 1128 in the panel certificates modulo 61. -/
def e61_1128 : Entry := ⟨((290,-370,785),(-865,-190,230),(-70,815,410)),1,0,18⟩
/-- Rotation entry 1129 in the panel certificates modulo 61. -/
def e61_1129 : Entry := ⟨((290,785,-370),(-865,230,-190),(-70,410,815)),1,0,20⟩
/-- Rotation entry 1130 in the panel certificates modulo 61. -/
def e61_1130 : Entry := ⟨((-165,-540,720),(-900,99,-132),(0,732,549)),0,6,5⟩
/-- Rotation entry 1131 in the panel certificates modulo 61. -/
def e61_1131 : Entry := ⟨((-540,360,645),(675,-84,612),(300,837,-216)),0,6,10⟩
/-- Rotation entry 1132 in the panel certificates modulo 61. -/
def e61_1132 : Entry := ⟨((915,0,0),(0,-408,819),(0,819,408)),0,6,29⟩
/-- Rotation entry 1133 in the panel certificates modulo 61. -/
def e61_1133 : Entry := ⟨((915,0,0),(0,-672,621),(0,621,672)),0,6,30⟩
/-- Rotation entry 1134 in the panel certificates modulo 61. -/
def e61_1134 : Entry := ⟨((-650,577,286),(-335,-650,550),(550,286,673)),1,5,23⟩
/-- Rotation entry 1135 in the panel certificates modulo 61. -/
def e61_1135 : Entry := ⟨((-650,286,577),(-335,550,-650),(550,673,286)),1,6,21⟩
/-- Rotation entry 1136 in the panel certificates modulo 61. -/
def e61_1136 : Entry := ⟨((-610,305,610),(-545,-710,-190),(410,-490,655)),2,0,45⟩
/-- Rotation entry 1137 in the panel certificates modulo 61. -/
def e61_1137 : Entry := ⟨((-780,315,360),(315,-180,840),(360,840,45)),0,0,42⟩
/-- Rotation entry 1138 in the panel certificates modulo 61. -/
def e61_1138 : Entry := ⟨((645,-216,612),(540,-300,-675),(-360,-837,84)),0,5,31⟩
/-- Rotation entry 1139 in the panel certificates modulo 61. -/
def e61_1139 : Entry := ⟨((-645,540,360),(-540,-165,-720),(-360,-720,435)),0,0,21⟩
/-- Rotation entry 1140 in the panel certificates modulo 61. -/
def e61_1140 : Entry := ⟨((-645,360,540),(-540,-720,-165),(-360,435,-720)),0,0,23⟩
/-- Rotation entry 1141 in the panel certificates modulo 61. -/
def e61_1141 : Entry := ⟨((-410,655,490),(-610,-610,305),(545,-190,710)),1,0,44⟩
/-- Rotation entry 1142 in the panel certificates modulo 61. -/
def e61_1142 : Entry := ⟨((-540,300,675),(720,27,564),(165,864,-252)),0,6,31⟩
/-- Rotation entry 1143 in the panel certificates modulo 61. -/
def e61_1143 : Entry := ⟨((770,65,-490),(-310,770,-385),(385,490,670)),1,0,19⟩
/-- Rotation entry 1144 in the panel certificates modulo 61. -/
def e61_1144 : Entry := ⟨((-335,550,-650),(-850,-175,290),(50,710,575)),1,0,21⟩
/-- Rotation entry 1145 in the panel certificates modulo 61. -/
def e61_1145 : Entry := ⟨((65,770,490),(770,-310,385),(-490,-385,670)),2,0,10⟩
/-- Rotation entry 1146 in the panel certificates modulo 61. -/
def e61_1146 : Entry := ⟨((-865,230,190),(-70,410,-815),(290,785,370)),2,0,19⟩
/-- Rotation entry 1147 in the panel certificates modulo 61. -/
def e61_1147 : Entry := ⟨((70,910,65),(910,-65,-70),(-65,70,-910)),2,0,31⟩
/-- Rotation entry 1148 in the panel certificates modulo 61. -/
def e61_1148 : Entry := ⟨((483,180,756),(756,-315,-408),(-180,-840,315)),0,3,58⟩
/-- Rotation entry 1149 in the panel certificates modulo 61. -/
def e61_1149 : Entry := ⟨((360,540,645),(-315,-564,648),(780,-477,-36)),0,5,14⟩
/-- Rotation entry 1150 in the panel certificates modulo 61. -/
def e61_1150 : Entry := ⟨((-360,699,-468),(315,-360,-780),(780,468,99)),0,5,58⟩
/-- Rotation entry 1151 in the panel certificates modulo 61. -/
def e61_1151 : Entry := ⟨((610,305,-610),(610,122,671),(-305,854,122)),4,5,0⟩
/-- Rotation entry 1152 in the panel certificates modulo 61. -/
def e61_1152 : Entry := ⟨((645,-360,540),(360,-435,-720),(540,720,-165)),0,0,24⟩
/-- Rotation entry 1153 in the panel certificates modulo 61. -/
def e61_1153 : Entry := ⟨((45,360,840),(840,315,-180),(-360,780,-315)),0,0,59⟩
/-- Rotation entry 1154 in the panel certificates modulo 61. -/
def e61_1154 : Entry := ⟨((-785,370,-290),(230,-190,-865),(410,815,-70)),1,0,5⟩
/-- Rotation entry 1155 in the panel certificates modulo 61. -/
def e61_1155 : Entry := ⟨((710,545,-190),(305,-610,-610),(-490,410,-655)),1,0,60⟩
/-- Rotation entry 1156 in the panel certificates modulo 61. -/
def e61_1156 : Entry := ⟨((-230,865,-190),(-785,-290,-370),(-410,70,815)),2,0,11⟩
/-- Rotation entry 1157 in the panel certificates modulo 61. -/
def e61_1157 : Entry := ⟨((-335,550,650),(50,710,-575),(850,175,290)),2,0,22⟩
/-- Rotation entry 1158 in the panel certificates modulo 61. -/
def e61_1158 : Entry := ⟨((-610,305,610),(-545,-710,-190),(-410,490,-655)),2,0,45⟩
/-- Rotation entry 1159 in the panel certificates modulo 61. -/
def e61_1159 : Entry := ⟨((190,890,95),(895,-190,-10),(10,95,-910)),4,0,10⟩
/-- Rotation entry 1160 in the panel certificates modulo 61. -/
def e61_1160 : Entry := ⟨((-290,-370,785),(865,-190,230),(70,815,410)),4,0,15⟩
/-- Rotation entry 1161 in the panel certificates modulo 61. -/
def e61_1161 : Entry := ⟨((95,10,910),(190,-895,-10),(890,190,-95)),4,0,19⟩
/-- Rotation entry 1162 in the panel certificates modulo 61. -/
def e61_1162 : Entry := ⟨((490,65,770),(670,-490,-385),(385,770,-310)),4,0,22⟩
/-- Rotation entry 1163 in the panel certificates modulo 61. -/
def e61_1163 : Entry := ⟨((-785,410,230),(-370,-815,190),(290,70,865)),4,0,45⟩
/-- Rotation entry 1164 in the panel certificates modulo 61. -/
def e61_1164 : Entry := ⟨((-410,785,230),(-815,-370,-190),(70,290,-865)),4,0,60⟩
/-- Rotation entry 1165 in the panel certificates modulo 61. -/
def e61_1165 : Entry := ⟨((-720,435,360),(-531,-720,-192),(192,-360,819)),0,3,3⟩
/-- Rotation entry 1166 in the panel certificates modulo 61. -/
def e61_1166 : Entry := ⟨((192,360,819),(-720,-435,360),(-531,720,-192)),0,3,11⟩
/-- Rotation entry 1167 in the panel certificates modulo 61. -/
def e61_1167 : Entry := ⟨((-675,84,612),(-540,360,-645),(300,837,216)),0,5,11⟩
/-- Rotation entry 1168 in the panel certificates modulo 61. -/
def e61_1168 : Entry := ⟨((360,720,435),(-840,333,144),(-45,-456,792)),0,5,22⟩
/-- Rotation entry 1169 in the panel certificates modulo 61. -/
def e61_1169 : Entry := ⟨((-610,305,-610),(-610,122,671),(305,854,122)),1,5,0⟩
/-- Rotation entry 1170 in the panel certificates modulo 61. -/
def e61_1170 : Entry := ⟨((-671,610,122),(-610,-610,-305),(-122,-305,854)),2,2,0⟩
/-- Rotation entry 1171 in the panel certificates modulo 61. -/
def e61_1171 : Entry := ⟨((-610,610,-305),(-671,-610,122),(-122,305,854)),4,2,0⟩
/-- Rotation entry 1172 in the panel certificates modulo 61. -/
def e61_1172 : Entry := ⟨((720,540,-165),(360,-645,-540),(-435,360,-720)),0,0,16⟩
/-- Rotation entry 1173 in the panel certificates modulo 61. -/
def e61_1173 : Entry := ⟨((-300,540,675),(-540,-675,300),(-675,300,-540)),0,0,33⟩
/-- Rotation entry 1174 in the panel certificates modulo 61. -/
def e61_1174 : Entry := ⟨((360,840,-45),(780,-315,360),(-315,180,840)),0,0,56⟩
/-- Rotation entry 1175 in the panel certificates modulo 61. -/
def e61_1175 : Entry := ⟨((410,545,-610),(-655,-190,-610),(-490,710,305)),1,0,1⟩
/-- Rotation entry 1176 in the panel certificates modulo 61. -/
def e61_1176 : Entry := ⟨((670,385,490),(-385,-310,770),(-490,770,65)),1,0,24⟩
/-- Rotation entry 1177 in the panel certificates modulo 61. -/
def e61_1177 : Entry := ⟨((-385,710,-430),(10,-470,-785),(830,335,-190)),1,0,48⟩
/-- Rotation entry 1178 in the panel certificates modulo 61. -/
def e61_1178 : Entry := ⟨((335,650,550),(-50,-575,710),(-850,290,175)),2,0,24⟩
/-- Rotation entry 1179 in the panel certificates modulo 61. -/
def e61_1179 : Entry := ⟨((470,785,10),(-710,430,-385),(-335,190,830)),2,0,48⟩
/-- Rotation entry 1180 in the panel certificates modulo 61. -/
def e61_1180 : Entry := ⟨((-190,655,-610),(545,-410,-610),(710,490,305)),3,0,1⟩
/-- Rotation entry 1181 in the panel certificates modulo 61. -/
def e61_1181 : Entry := ⟨((230,865,-190),(785,-290,-370),(410,70,815)),3,0,2⟩
/-- Rotation entry 1182 in the panel certificates modulo 61. -/
def e61_1182 : Entry := ⟨((-65,770,490),(-770,-310,385),(490,-385,670)),3,0,3⟩
/-- Rotation entry 1183 in the panel certificates modulo 61. -/
def e61_1183 : Entry := ⟨((-490,670,-385),(-65,-490,-770),(770,385,-310)),3,0,5⟩
/-- Rotation entry 1184 in the panel certificates modulo 61. -/
def e61_1184 : Entry := ⟨((175,290,850),(-710,575,-50),(550,650,-335)),3,0,10⟩
/-- Rotation entry 1185 in the panel certificates modulo 61. -/
def e61_1185 : Entry := ⟨((865,230,190),(70,410,-815),(-290,785,370)),3,0,14⟩
/-- Rotation entry 1186 in the panel certificates modulo 61. -/
def e61_1186 : Entry := ⟨((95,910,-10),(-190,10,-895),(890,-95,-190)),3,0,15⟩
/-- Rotation entry 1187 in the panel certificates modulo 61. -/
def e61_1187 : Entry := ⟨((-290,-175,850),(575,-710,50),(650,550,335)),3,0,19⟩
/-- Rotation entry 1188 in the panel certificates modulo 61. -/
def e61_1188 : Entry := ⟨((-305,710,490),(610,-190,655),(610,545,-410)),3,0,29⟩
/-- Rotation entry 1189 in the panel certificates modulo 61. -/
def e61_1189 : Entry := ⟨((305,490,710),(-610,-410,545),(-610,655,-190)),3,0,30⟩
/-- Rotation entry 1190 in the panel certificates modulo 61. -/
def e61_1190 : Entry := ⟨((470,10,785),(-710,-385,430),(-335,830,190)),3,0,31⟩
/-- Rotation entry 1191 in the panel certificates modulo 61. -/
def e61_1191 : Entry := ⟨((430,-385,710),(-785,-10,470),(190,830,335)),4,0,48⟩
/-- Rotation entry 1192 in the panel certificates modulo 61. -/
def e61_1192 : Entry := ⟨((-192,360,819),(720,-435,360),(-531,-720,192)),0,2,2⟩
/-- Rotation entry 1193 in the panel certificates modulo 61. -/
def e61_1193 : Entry := ⟨((-165,540,-720),(864,300,27),(-252,675,564)),0,2,8⟩
/-- Rotation entry 1194 in the panel certificates modulo 61. -/
def e61_1194 : Entry := ⟨((720,435,360),(531,-720,-192),(-192,-360,819)),0,2,10⟩
/-- Rotation entry 1195 in the panel certificates modulo 61. -/
def e61_1195 : Entry := ⟨((-564,315,648),(-477,-780,-36),(540,-360,645)),0,2,11⟩
/-- Rotation entry 1196 in the panel certificates modulo 61. -/
def e61_1196 : Entry := ⟨((720,165,-540),(-549,0,-732),(-132,900,99)),0,2,14⟩
/-- Rotation entry 1197 in the panel certificates modulo 61. -/
def e61_1197 : Entry := ⟨((612,675,-84),(645,-540,360),(-216,300,837)),0,2,22⟩
/-- Rotation entry 1198 in the panel certificates modulo 61. -/
def e61_1198 : Entry := ⟨((819,360,192),(-192,720,-531),(-360,435,720)),0,2,24⟩
/-- Rotation entry 1199 in the panel certificates modulo 61. -/
def e61_1199 : Entry := ⟨((-549,720,-132),(-732,-540,99),(0,-165,-900)),0,2,29⟩
/-- Rotation entry 1200 in the panel certificates modulo 61. -/
def e61_1200 : Entry := ⟨((549,720,132),(732,-540,-99),(0,165,-900)),0,2,30⟩
/-- Rotation entry 1201 in the panel certificates modulo 61. -/
def e61_1201 : Entry := ⟨((675,540,300),(564,-720,27),(252,165,-864)),0,2,31⟩
/-- Rotation entry 1202 in the panel certificates modulo 61. -/
def e61_1202 : Entry := ⟨((132,720,549),(-900,165,0),(-99,-540,732)),0,3,1⟩
/-- Rotation entry 1203 in the panel certificates modulo 61. -/
def e61_1203 : Entry := ⟨((564,315,648),(477,-780,-36),(-540,-360,645)),0,3,2⟩
/-- Rotation entry 1204 in the panel certificates modulo 61. -/
def e61_1204 : Entry := ⟨((165,540,-720),(-864,300,27),(252,675,564)),0,3,5⟩
/-- Rotation entry 1205 in the panel certificates modulo 61. -/
def e61_1205 : Entry := ⟨((720,540,165),(27,-300,864),(-564,675,252)),0,3,15⟩
/-- Rotation entry 1206 in the panel certificates modulo 61. -/
def e61_1206 : Entry := ⟨((-99,900,132),(540,165,-720),(-732,0,-549)),0,3,22⟩
/-- Rotation entry 1207 in the panel certificates modulo 61. -/
def e61_1207 : Entry := ⟨((-549,720,132),(-732,-540,-99),(0,165,-900)),0,3,30⟩
/-- Rotation entry 1208 in the panel certificates modulo 61. -/
def e61_1208 : Entry := ⟨((720,-132,549),(540,-99,-732),(165,900,0)),0,5,1⟩
/-- Rotation entry 1209 in the panel certificates modulo 61. -/
def e61_1209 : Entry := ⟨((675,84,612),(540,360,-645),(-300,837,216)),0,5,2⟩
/-- Rotation entry 1210 in the panel certificates modulo 61. -/
def e61_1210 : Entry := ⟨((165,720,-540),(-900,132,-99),(0,549,732)),0,5,3⟩
/-- Rotation entry 1211 in the panel certificates modulo 61. -/
def e61_1211 : Entry := ⟨((-305,862,-34),(-610,-241,-638),(610,190,-655)),2,5,29⟩
/-- Rotation entry 1212 in the panel certificates modulo 61. -/
def e61_1212 : Entry := ⟨((720,-165,540),(360,-540,-645),(-435,-720,360)),0,0,19⟩
/-- Rotation entry 1213 in the panel certificates modulo 61. -/
def e61_1213 : Entry := ⟨((470,335,710),(-785,190,430),(10,-830,385)),1,0,38⟩
/-- Rotation entry 1214 in the panel certificates modulo 61. -/
def e61_1214 : Entry := ⟨((470,710,335),(-785,430,190),(10,385,-830)),1,0,59⟩
/-- Rotation entry 1215 in the panel certificates modulo 61. -/
def e61_1215 : Entry := ⟨((360,-645,540),(780,36,-477),(315,648,564)),0,5,15⟩
/-- Rotation entry 1216 in the panel certificates modulo 61. -/
def e61_1216 : Entry := ⟨((770,65,-490),(310,-770,385),(385,490,670)),1,0,19⟩
/-- Rotation entry 1217 in the panel certificates modulo 61. -/
def e61_1217 : Entry := ⟨((550,-335,650),(-710,-50,575),(175,850,290)),2,0,5⟩
/-- Rotation entry 1218 in the panel certificates modulo 61. -/
def e61_1218 : Entry := ⟨((-95,910,-10),(190,10,-895),(-890,-95,-190)),2,0,18⟩
/-- Rotation entry 1219 in the panel certificates modulo 61. -/
def e61_1219 : Entry := ⟨((-10,830,385),(470,335,-710),(-785,190,-430)),2,0,60⟩
/-- Rotation entry 1220 in the panel certificates modulo 61. -/
def e61_1220 : Entry := ⟨((-645,648,-36),(360,315,-780),(540,564,477)),0,5,38⟩
/-- Rotation entry 1221 in the panel certificates modulo 61. -/
def e61_1221 : Entry := ⟨((315,-408,756),(-840,-315,180),(-180,756,483)),0,5,59⟩
/-- Rotation entry 1222 in the panel certificates modulo 61. -/
def e61_1222 : Entry := ⟨((-610,122,671),(-305,-854,-122),(-610,305,-610)),1,5,0⟩
/-- Rotation entry 1223 in the panel certificates modulo 61. -/
def e61_1223 : Entry := ⟨((-165,720,540),(720,435,-360),(540,-360,645)),0,0,11⟩
/-- Rotation entry 1224 in the panel certificates modulo 61. -/
def e61_1224 : Entry := ⟨((-645,540,-360),(-360,-720,-435),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 1225 in the panel certificates modulo 61. -/
def e61_1225 : Entry := ⟨((-360,435,720),(645,-360,540),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 1226 in the panel certificates modulo 61. -/
def e61_1226 : Entry := ⟨((-645,-360,540),(-360,-435,-720),(-540,720,-165)),0,0,25⟩
/-- Rotation entry 1227 in the panel certificates modulo 61. -/
def e61_1227 : Entry := ⟨((-360,720,435),(645,540,-360),(-540,165,-720)),0,0,27⟩
/-- Rotation entry 1228 in the panel certificates modulo 61. -/
def e61_1228 : Entry := ⟨((-675,-300,540),(-300,-540,-675),(-540,675,-300)),0,0,32⟩
/-- Rotation entry 1229 in the panel certificates modulo 61. -/
def e61_1229 : Entry := ⟨((45,840,360),(840,-180,315),(-360,-315,780)),0,0,38⟩
/-- Rotation entry 1230 in the panel certificates modulo 61. -/
def e61_1230 : Entry := ⟨((-675,540,-300),(-300,-675,-540),(-540,-300,675)),0,0,47⟩
/-- Rotation entry 1231 in the panel certificates modulo 61. -/
def e61_1231 : Entry := ⟨((-300,675,540),(-540,300,-675),(-675,-540,300)),0,0,50⟩
/-- Rotation entry 1232 in the panel certificates modulo 61. -/
def e61_1232 : Entry := ⟨((-780,-315,360),(-315,-180,-840),(-360,840,-45)),0,0,53⟩
/-- Rotation entry 1233 in the panel certificates modulo 61. -/
def e61_1233 : Entry := ⟨((65,490,770),(770,385,-310),(-490,670,-385)),3,0,5⟩
/-- Rotation entry 1234 in the panel certificates modulo 61. -/
def e61_1234 : Entry := ⟨((-550,-335,650),(710,-50,575),(-175,850,290)),3,0,8⟩
/-- Rotation entry 1235 in the panel certificates modulo 61. -/
def e61_1235 : Entry := ⟨((-385,670,-490),(310,-385,-770),(770,490,65)),3,0,18⟩
/-- Rotation entry 1236 in the panel certificates modulo 61. -/
def e61_1236 : Entry := ⟨((-305,710,490),(610,545,-410),(610,-190,655)),3,0,29⟩
/-- Rotation entry 1237 in the panel certificates modulo 61. -/
def e61_1237 : Entry := ⟨((-70,910,65),(-910,-65,-70),(65,70,-910)),3,0,34⟩
/-- Rotation entry 1238 in the panel certificates modulo 61. -/
def e61_1238 : Entry := ⟨((610,305,610),(545,-710,-190),(410,490,-655)),3,0,40⟩
/-- Rotation entry 1239 in the panel certificates modulo 61. -/
def e61_1239 : Entry := ⟨((-470,785,10),(710,430,-385),(335,190,830)),3,0,49⟩
/-- Rotation entry 1240 in the panel certificates modulo 61. -/
def e61_1240 : Entry := ⟨((190,785,430),(830,10,-385),(-335,470,-710)),3,0,58⟩
/-- Rotation entry 1241 in the panel certificates modulo 61. -/
def e61_1241 : Entry := ⟨((10,830,385),(-470,335,-710),(785,190,-430)),3,0,61⟩
/-- Rotation entry 1242 in the panel certificates modulo 61. -/
def e61_1242 : Entry := ⟨((190,95,890),(895,-10,-190),(10,-910,95)),4,0,5⟩
/-- Rotation entry 1243 in the panel certificates modulo 61. -/
def e61_1243 : Entry := ⟨((-770,65,-490),(-310,-770,385),(-385,490,670)),4,0,14⟩
/-- Rotation entry 1244 in the panel certificates modulo 61. -/
def e61_1244 : Entry := ⟨((-650,335,-550),(575,-50,-710),(290,850,175)),4,0,18⟩
/-- Rotation entry 1245 in the panel certificates modulo 61. -/
def e61_1245 : Entry := ⟨((-470,335,710),(785,190,430),(-10,-830,385)),4,0,35⟩
/-- Rotation entry 1246 in the panel certificates modulo 61. -/
def e61_1246 : Entry := ⟨((-335,470,710),(-830,-10,-385),(-190,-785,430)),4,0,40⟩
/-- Rotation entry 1247 in the panel certificates modulo 61. -/
def e61_1247 : Entry := ⟨((385,710,-430),(-10,-470,-785),(-830,335,-190)),4,0,49⟩
/-- Rotation entry 1248 in the panel certificates modulo 61. -/
def e61_1248 : Entry := ⟨((410,490,655),(610,305,-610),(-545,710,-190)),4,0,58⟩
/-- Rotation entry 1249 in the panel certificates modulo 61. -/
def e61_1249 : Entry := ⟨((-710,545,-190),(-305,-610,-610),(490,410,-655)),4,0,61⟩
/-- Rotation entry 1250 in the panel certificates modulo 61. -/
def e61_1250 : Entry := ⟨((-915,0,0),(0,621,-672),(0,672,621)),0,5,29⟩
/-- Rotation entry 1251 in the panel certificates modulo 61. -/
def e61_1251 : Entry := ⟨((-915,0,0),(0,819,-408),(0,408,819)),0,5,30⟩
/-- Rotation entry 1252 in the panel certificates modulo 61. -/
def e61_1252 : Entry := ⟨((645,648,-36),(-360,315,-780),(-540,564,477)),0,5,35⟩
/-- Rotation entry 1253 in the panel certificates modulo 61. -/
def e61_1253 : Entry := ⟨((-315,-408,756),(840,-315,180),(180,756,483)),0,5,62⟩
/-- Rotation entry 1254 in the panel certificates modulo 61. -/
def e61_1254 : Entry := ⟨((-540,-360,645),(-165,-720,-540),(-720,435,-360)),0,0,2⟩
/-- Rotation entry 1255 in the panel certificates modulo 61. -/
def e61_1255 : Entry := ⟨((-720,-165,540),(-360,-540,-645),(435,-720,360)),0,0,14⟩
/-- Rotation entry 1256 in the panel certificates modulo 61. -/
def e61_1256 : Entry := ⟨((-720,540,-165),(-360,-645,-540),(435,360,-720)),0,0,17⟩
/-- Rotation entry 1257 in the panel certificates modulo 61. -/
def e61_1257 : Entry := ⟨((-290,785,-370),(865,230,-190),(70,410,815)),4,0,13⟩
/-- Rotation entry 1258 in the panel certificates modulo 61. -/
def e61_1258 : Entry := ⟨((-470,710,335),(785,430,190),(-10,385,-830)),4,0,62⟩
/-- Rotation entry 1259 in the panel certificates modulo 61. -/
def e61_1259 : Entry := ⟨((-360,-645,540),(-780,36,-477),(-315,648,564)),0,5,18⟩
/-- Rotation entry 1260 in the panel certificates modulo 61. -/
def e61_1260 : Entry := ⟨((-645,-216,612),(-540,-300,-675),(360,-837,84)),0,5,34⟩
/-- Rotation entry 1261 in the panel certificates modulo 61. -/
def e61_1261 : Entry := ⟨((-310,770,-385),(770,65,-490),(-385,-490,-670)),1,0,19⟩
/-- Rotation entry 1262 in the panel certificates modulo 61. -/
def e61_1262 : Entry := ⟨((-490,65,770),(-670,-490,-385),(-385,770,-310)),1,0,27⟩
/-- Rotation entry 1263 in the panel certificates modulo 61. -/
def e61_1263 : Entry := ⟨((-190,335,830),(430,-710,385),(785,470,-10)),1,0,34⟩
/-- Rotation entry 1264 in the panel certificates modulo 61. -/
def e61_1264 : Entry := ⟨((785,410,230),(370,-815,190),(-290,70,865)),1,0,40⟩
/-- Rotation entry 1265 in the panel certificates modulo 61. -/
def e61_1265 : Entry := ⟨((-430,-385,710),(785,-10,470),(-190,830,335)),1,0,49⟩
/-- Rotation entry 1266 in the panel certificates modulo 61. -/
def e61_1266 : Entry := ⟨((-175,290,850),(710,575,-50),(-550,650,-335)),2,0,3⟩
/-- Rotation entry 1267 in the panel certificates modulo 61. -/
def e61_1267 : Entry := ⟨((490,670,-385),(65,-490,-770),(-770,385,-310)),2,0,8⟩
/-- Rotation entry 1268 in the panel certificates modulo 61. -/
def e61_1268 : Entry := ⟨((190,655,-610),(-545,-410,-610),(-710,490,305)),2,0,12⟩
/-- Rotation entry 1269 in the panel certificates modulo 61. -/
def e61_1269 : Entry := ⟨((305,710,490),(-610,-190,655),(-610,545,-410)),2,0,29⟩
/-- Rotation entry 1270 in the panel certificates modulo 61. -/
def e61_1270 : Entry := ⟨((-470,10,785),(710,-385,430),(335,830,190)),2,0,34⟩
/-- Rotation entry 1271 in the panel certificates modulo 61. -/
def e61_1271 : Entry := ⟨((-175,850,290),(710,-50,575),(-550,-335,650)),3,0,8⟩
/-- Rotation entry 1272 in the panel certificates modulo 61. -/
def e61_1272 : Entry := ⟨((-335,650,550),(50,-575,710),(850,290,175)),3,0,25⟩
/-- Rotation entry 1273 in the panel certificates modulo 61. -/
def e61_1273 : Entry := ⟨((-410,545,-610),(655,-190,-610),(490,710,305)),4,0,12⟩
/-- Rotation entry 1274 in the panel certificates modulo 61. -/
def e61_1274 : Entry := ⟨((-670,385,490),(385,-310,770),(490,770,65)),4,0,25⟩
/-- Rotation entry 1275 in the panel certificates modulo 61. -/
def e61_1275 : Entry := ⟨((-132,720,549),(900,165,0),(99,-540,732)),0,2,12⟩
/-- Rotation entry 1276 in the panel certificates modulo 61. -/
def e61_1276 : Entry := ⟨((-720,540,165),(-27,-300,864),(564,675,252)),0,2,18⟩
/-- Rotation entry 1277 in the panel certificates modulo 61. -/
def e61_1277 : Entry := ⟨((99,900,132),(-540,165,-720),(732,0,-549)),0,2,27⟩
/-- Rotation entry 1278 in the panel certificates modulo 61. -/
def e61_1278 : Entry := ⟨((-720,165,-540),(549,0,-732),(132,900,99)),0,3,19⟩
/-- Rotation entry 1279 in the panel certificates modulo 61. -/
def e61_1279 : Entry := ⟨((-819,360,192),(192,720,-531),(360,435,720)),0,3,25⟩
/-- Rotation entry 1280 in the panel certificates modulo 61. -/
def e61_1280 : Entry := ⟨((-612,675,-84),(-645,-540,360),(216,300,837)),0,3,27⟩
/-- Rotation entry 1281 in the panel certificates modulo 61. -/
def e61_1281 : Entry := ⟨((-675,540,300),(-564,-720,27),(-252,165,-864)),0,3,34⟩
/-- Rotation entry 1282 in the panel certificates modulo 61. -/
def e61_1282 : Entry := ⟨((-720,-132,549),(-540,-99,-732),(-165,900,0)),0,5,12⟩
/-- Rotation entry 1283 in the panel certificates modulo 61. -/
def e61_1283 : Entry := ⟨((305,862,-34),(610,-241,-638),(-610,190,-655)),3,5,29⟩
/-- Rotation entry 1284 in the panel certificates modulo 61. -/
def e61_1284 : Entry := ⟨((-300,540,-675),(540,675,300),(-675,300,540)),0,0,49⟩
/-- Rotation entry 1285 in the panel certificates modulo 61. -/
def e61_1285 : Entry := ⟨((-895,-10,-190),(-190,95,890),(10,910,-95)),1,0,8⟩
/-- Rotation entry 1286 in the panel certificates modulo 61. -/
def e61_1286 : Entry := ⟨((410,785,230),(815,-370,-190),(-70,290,-865)),1,0,61⟩
/-- Rotation entry 1287 in the panel certificates modulo 61. -/
def e61_1287 : Entry := ⟨((-710,575,-50),(550,650,-335),(-175,-290,-850)),3,0,10⟩
/-- Rotation entry 1288 in the panel certificates modulo 61. -/
def e61_1288 : Entry := ⟨((335,550,650),(-50,710,-575),(-850,175,290)),3,0,27⟩
/-- Rotation entry 1289 in the panel certificates modulo 61. -/
def e61_1289 : Entry := ⟨((-770,65,-490),(310,770,-385),(-385,490,670)),4,0,14⟩
/-- Rotation entry 1290 in the panel certificates modulo 61. -/
def e61_1290 : Entry := ⟨((-360,720,435),(840,333,144),(45,-456,792)),0,5,27⟩
/-- Rotation entry 1291 in the panel certificates modulo 61. -/
def e61_1291 : Entry := ⟨((-45,360,840),(360,780,-315),(-840,315,-180)),0,0,62⟩
/-- Rotation entry 1292 in the panel certificates modulo 61. -/
def e61_1292 : Entry := ⟨((370,785,-290),(815,-410,-70),(190,230,865)),3,0,28⟩
/-- Rotation entry 1293 in the panel certificates modulo 61. -/
def e61_1293 : Entry := ⟨((-190,-335,830),(785,-470,-10),(430,710,385)),3,0,50⟩
/-- Rotation entry 1294 in the panel certificates modulo 61. -/
def e61_1294 : Entry := ⟨((335,550,-650),(850,-175,290),(-50,710,575)),4,0,28⟩
/-- Rotation entry 1295 in the panel certificates modulo 61. -/
def e61_1295 : Entry := ⟨((-470,-10,785),(-710,-385,-430),(-335,830,-190)),4,0,50⟩
/-- Rotation entry 1296 in the panel certificates modulo 61. -/
def e61_1296 : Entry := ⟨((-483,180,756),(-756,-315,-408),(180,-840,315)),0,2,51⟩
/-- Rotation entry 1297 in the panel certificates modulo 61. -/
def e61_1297 : Entry := ⟨((-360,540,645),(315,-564,648),(-780,-477,-36)),0,5,19⟩
/-- Rotation entry 1298 in the panel certificates modulo 61. -/
def e61_1298 : Entry := ⟨((-840,45,360),(360,216,813),(-45,888,-216)),0,5,40⟩
/-- Rotation entry 1299 in the panel certificates modulo 61. -/
def e61_1299 : Entry := ⟨((360,699,-468),(-315,-360,-780),(-780,468,99)),0,5,51⟩
/-- Rotation entry 1300 in the panel certificates modulo 61. -/
def e61_1300 : Entry := ⟨((-610,671,122),(-305,-122,-854),(-610,-610,305)),1,6,0⟩
/-- Rotation entry 1301 in the panel certificates modulo 61. -/
def e61_1301 : Entry := ⟨((315,360,780),(-180,840,-315),(-840,-45,360)),0,0,51⟩
/-- Rotation entry 1302 in the panel certificates modulo 61. -/
def e61_1302 : Entry := ⟨((-780,360,315),(315,840,-180),(360,45,840)),0,0,52⟩
/-- Rotation entry 1303 in the panel certificates modulo 61. -/
def e61_1303 : Entry := ⟨((410,655,490),(610,-610,305),(-545,-190,710)),4,0,41⟩
/-- Rotation entry 1304 in the panel certificates modulo 61. -/
def e61_1304 : Entry := ⟨((540,645,360),(-675,612,-84),(-300,-216,837)),0,5,8⟩
/-- Rotation entry 1305 in the panel certificates modulo 61. -/
def e61_1305 : Entry := ⟨((540,360,645),(675,84,-612),(-300,837,-216)),0,6,3⟩
/-- Rotation entry 1306 in the panel certificates modulo 61. -/
def e61_1306 : Entry := ⟨((165,-540,720),(900,99,-132),(0,732,549)),0,6,8⟩
/-- Rotation entry 1307 in the panel certificates modulo 61. -/
def e61_1307 : Entry := ⟨((-915,0,0),(0,-408,819),(0,819,408)),0,6,29⟩
/-- Rotation entry 1308 in the panel certificates modulo 61. -/
def e61_1308 : Entry := ⟨((-915,0,0),(0,-672,621),(0,621,672)),0,6,30⟩
/-- Rotation entry 1309 in the panel certificates modulo 61. -/
def e61_1309 : Entry := ⟨((540,300,675),(-720,27,564),(-165,864,-252)),0,6,34⟩
/-- Rotation entry 1310 in the panel certificates modulo 61. -/
def e61_1310 : Entry := ⟨((-300,-675,540),(540,300,675),(-675,540,300)),0,0,34⟩
/-- Rotation entry 1311 in the panel certificates modulo 61. -/
def e61_1311 : Entry := ⟨((610,305,610),(545,-710,-190),(-410,-490,655)),3,0,40⟩
/-- Rotation entry 1312 in the panel certificates modulo 61. -/
def e61_1312 : Entry := ⟨((650,577,286),(335,-650,550),(-550,286,673)),4,5,26⟩
/-- Rotation entry 1313 in the panel certificates modulo 61. -/
def e61_1313 : Entry := ⟨((650,286,577),(335,550,-650),(-550,673,286)),4,6,28⟩
/-- Rotation entry 1314 in the panel certificates modulo 61. -/
def e61_1314 : Entry := ⟨((-785,-290,370),(230,-865,-190),(410,-70,815)),1,0,10⟩
/-- Rotation entry 1315 in the panel certificates modulo 61. -/
def e61_1315 : Entry := ⟨((95,-190,890),(-910,-10,95),(10,895,190)),1,0,28⟩
/-- Rotation entry 1316 in the panel certificates modulo 61. -/
def e61_1316 : Entry := ⟨((70,910,-65),(-910,65,-70),(-65,70,910)),1,0,50⟩
/-- Rotation entry 1317 in the panel certificates modulo 61. -/
def e61_1317 : Entry := ⟨((-477,780,-36),(564,315,-648),(-540,-360,-645)),0,2,3⟩
/-- Rotation entry 1318 in the panel certificates modulo 61. -/
def e61_1318 : Entry := ⟨((0,-165,900),(-549,-720,-132),(-732,540,99)),0,2,30⟩
/-- Rotation entry 1319 in the panel certificates modulo 61. -/
def e61_1319 : Entry := ⟨((-483,-180,756),(-180,-840,-315),(756,-315,408)),0,2,40⟩
/-- Rotation entry 1320 in the panel certificates modulo 61. -/
def e61_1320 : Entry := ⟨((300,864,27),(675,-252,564),(540,-165,-720)),0,5,28⟩
/-- Rotation entry 1321 in the panel certificates modulo 61. -/
def e61_1321 : Entry := ⟨((-865,-190,230),(118,430,799),(-274,785,-382)),1,2,18⟩
/-- Rotation entry 1322 in the panel certificates modulo 61. -/
def e61_1322 : Entry := ⟨((610,305,610),(-610,610,305),(-305,-610,610)),3,0,0⟩
/-- Rotation entry 1323 in the panel certificates modulo 61. -/
def e61_1323 : Entry := ⟨((854,-305,122),(305,610,-610),(122,610,671)),3,2,0⟩
/-- Rotation entry 1324 in the panel certificates modulo 61. -/
def e61_1324 : Entry := ⟨((360,-435,720),(540,720,165),(-645,360,540)),0,0,23⟩
/-- Rotation entry 1325 in the panel certificates modulo 61. -/
def e61_1325 : Entry := ⟨((315,-360,780),(840,-45,-360),(-180,-840,-315)),0,0,40⟩
/-- Rotation entry 1326 in the panel certificates modulo 61. -/
def e61_1326 : Entry := ⟨((-315,-360,780),(-840,-45,-360),(180,-840,-315)),0,0,45⟩
/-- Rotation entry 1327 in the panel certificates modulo 61. -/
def e61_1327 : Entry := ⟨((-190,-610,655),(710,305,490),(545,-610,-410)),2,0,6⟩
/-- Rotation entry 1328 in the panel certificates modulo 61. -/
def e61_1328 : Entry := ⟨((385,-770,-310),(670,490,-385),(490,-65,770)),2,0,28⟩
/-- Rotation entry 1329 in the panel certificates modulo 61. -/
def e61_1329 : Entry := ⟨((710,-385,430),(-470,10,785),(-335,-830,-190)),2,0,34⟩
/-- Rotation entry 1330 in the panel certificates modulo 61. -/
def e61_1330 : Entry := ⟨((-490,-655,-410),(710,-190,-545),(305,-610,610)),2,0,62⟩
/-- Rotation entry 1331 in the panel certificates modulo 61. -/
def e61_1331 : Entry := ⟨((-165,-540,-720),(-252,-675,564),(864,-300,27)),0,2,4⟩
/-- Rotation entry 1332 in the panel certificates modulo 61. -/
def e61_1332 : Entry := ⟨((819,0,-408),(408,0,819),(0,-915,0)),0,2,7⟩
/-- Rotation entry 1333 in the panel certificates modulo 61. -/
def e61_1333 : Entry := ⟨((-477,-780,-36),(-564,315,648),(-540,360,-645)),0,2,11⟩
/-- Rotation entry 1334 in the panel certificates modulo 61. -/
def e61_1334 : Entry := ⟨((837,-300,216),(84,675,612),(360,540,-645)),0,2,13⟩
/-- Rotation entry 1335 in the panel certificates modulo 61. -/
def e61_1335 : Entry := ⟨((-27,-300,864),(-720,540,165),(-564,-675,-252)),0,2,18⟩
/-- Rotation entry 1336 in the panel certificates modulo 61. -/
def e61_1336 : Entry := ⟨((360,-645,540),(-720,-540,-165),(-435,360,720)),0,0,15⟩
/-- Rotation entry 1337 in the panel certificates modulo 61. -/
def e61_1337 : Entry := ⟨((-190,-895,10),(95,-10,910),(-890,190,95)),2,0,13⟩
/-- Rotation entry 1338 in the panel certificates modulo 61. -/
def e61_1338 : Entry := ⟨((-190,-10,895),(890,95,190),(95,-910,10)),2,0,18⟩
/-- Rotation entry 1339 in the panel certificates modulo 61. -/
def e61_1339 : Entry := ⟨((370,-785,290),(-815,-410,-70),(-190,230,865)),2,0,21⟩
/-- Rotation entry 1340 in the panel certificates modulo 61. -/
def e61_1340 : Entry := ⟨((-785,-410,230),(-290,70,-865),(370,-815,-190)),2,0,58⟩
/-- Rotation entry 1341 in the panel certificates modulo 61. -/
def e61_1341 : Entry := ⟨((180,-840,315),(-483,180,756),(756,315,408)),0,2,51⟩
/-- Rotation entry 1342 in the panel certificates modulo 61. -/
def e61_1342 : Entry := ⟨((-732,0,549),(-549,0,-732),(0,-915,0)),0,2,0⟩
/-- Rotation entry 1343 in the panel certificates modulo 61. -/
def e61_1343 : Entry := ⟨((305,-854,122),(-610,-122,671),(610,305,610)),3,6,0⟩
/-- Rotation entry 1344 in the panel certificates modulo 61. -/
def e61_1344 : Entry := ⟨((-360,-435,720),(-540,720,165),(645,360,540)),0,0,26⟩
/-- Rotation entry 1345 in the panel certificates modulo 61. -/
def e61_1345 : Entry := ⟨((-310,-385,-770),(385,670,-490),(770,-490,-65)),2,0,15⟩
/-- Rotation entry 1346 in the panel certificates modulo 61. -/
def e61_1346 : Entry := ⟨((-710,-545,-190),(490,-410,-655),(305,-610,610)),2,0,38⟩
/-- Rotation entry 1347 in the panel certificates modulo 61. -/
def e61_1347 : Entry := ⟨((65,-910,70),(-910,-70,-65),(-70,65,910)),2,0,49⟩
/-- Rotation entry 1348 in the panel certificates modulo 61. -/
def e61_1348 : Entry := ⟨((815,-190,370),(70,865,290),(-410,-230,785)),2,0,59⟩
/-- Rotation entry 1349 in the panel certificates modulo 61. -/
def e61_1349 : Entry := ⟨((550,-710,-175),(335,50,850),(650,575,-290)),2,0,61⟩
/-- Rotation entry 1350 in the panel certificates modulo 61. -/
def e61_1350 : Entry := ⟨((-540,-732,-99),(-720,549,-132),(165,0,-900)),0,6,7⟩
/-- Rotation entry 1351 in the panel certificates modulo 61. -/
def e61_1351 : Entry := ⟨((840,-333,144),(-45,-456,-792),(-360,-720,435)),0,6,21⟩
/-- Rotation entry 1352 in the panel certificates modulo 61. -/
def e61_1352 : Entry := ⟨((-45,-888,-216),(-360,216,-813),(-840,-45,360)),0,6,51⟩
/-- Rotation entry 1353 in the panel certificates modulo 61. -/
def e61_1353 : Entry := ⟨((655,-518,374),(-410,70,815),(490,751,182)),2,6,11⟩
/-- Rotation entry 1354 in the panel certificates modulo 61. -/
def e61_1354 : Entry := ⟨((-305,-854,-122),(-610,122,671),(610,-305,610)),1,5,0⟩
/-- Rotation entry 1355 in the panel certificates modulo 61. -/
def e61_1355 : Entry := ⟨((-610,-610,-305),(-305,-122,854),(610,-671,122)),2,5,0⟩
/-- Rotation entry 1356 in the panel certificates modulo 61. -/
def e61_1356 : Entry := ⟨((610,-610,-305),(305,-122,854),(-610,-671,122)),3,5,0⟩
/-- Rotation entry 1357 in the panel certificates modulo 61. -/
def e61_1357 : Entry := ⟨((305,-854,-122),(610,122,671),(-610,-305,610)),4,5,0⟩
/-- Rotation entry 1358 in the panel certificates modulo 61. -/
def e61_1358 : Entry := ⟨((-610,-610,-305),(-671,610,122),(122,305,-854)),2,2,0⟩
/-- Rotation entry 1359 in the panel certificates modulo 61. -/
def e61_1359 : Entry := ⟨((610,-610,-305),(671,610,122),(-122,305,-854)),3,3,0⟩
/-- Rotation entry 1360 in the panel certificates modulo 61. -/
def e61_1360 : Entry := ⟨((732,0,549),(549,0,-732),(0,-915,0)),0,3,0⟩
/-- Rotation entry 1361 in the panel certificates modulo 61. -/
def e61_1361 : Entry := ⟨((-305,-854,122),(610,-122,671),(-610,305,610)),2,6,0⟩
/-- Rotation entry 1362 in the panel certificates modulo 61. -/
def e61_1362 : Entry := ⟨((190,-610,655),(-710,305,490),(-545,-610,-410)),3,0,7⟩
/-- Rotation entry 1363 in the panel certificates modulo 61. -/
def e61_1363 : Entry := ⟨((190,-10,895),(-890,95,190),(-95,-910,10)),3,0,15⟩
/-- Rotation entry 1364 in the panel certificates modulo 61. -/
def e61_1364 : Entry := ⟨((310,-385,-770),(-385,670,-490),(-770,-490,-65)),3,0,18⟩
/-- Rotation entry 1365 in the panel certificates modulo 61. -/
def e61_1365 : Entry := ⟨((190,-895,10),(-95,-10,910),(890,190,95)),3,0,20⟩
/-- Rotation entry 1366 in the panel certificates modulo 61. -/
def e61_1366 : Entry := ⟨((-385,-770,-310),(-670,490,-385),(-490,-65,770)),3,0,21⟩
/-- Rotation entry 1367 in the panel certificates modulo 61. -/
def e61_1367 : Entry := ⟨((-65,-910,70),(910,-70,-65),(70,65,910)),3,0,48⟩
/-- Rotation entry 1368 in the panel certificates modulo 61. -/
def e61_1368 : Entry := ⟨((785,-410,230),(290,70,-865),(-370,-815,-190)),3,0,51⟩
/-- Rotation entry 1369 in the panel certificates modulo 61. -/
def e61_1369 : Entry := ⟨((490,-655,-410),(-710,-190,-545),(-305,-610,610)),3,0,59⟩
/-- Rotation entry 1370 in the panel certificates modulo 61. -/
def e61_1370 : Entry := ⟨((-550,-710,-175),(-335,50,850),(-650,575,-290)),3,0,60⟩
/-- Rotation entry 1371 in the panel certificates modulo 61. -/
def e61_1371 : Entry := ⟨((-815,-190,370),(-70,865,290),(410,-230,785)),3,0,62⟩
/-- Rotation entry 1372 in the panel certificates modulo 61. -/
def e61_1372 : Entry := ⟨((540,-732,-99),(720,549,-132),(-165,0,-900)),0,6,6⟩
/-- Rotation entry 1373 in the panel certificates modulo 61. -/
def e61_1373 : Entry := ⟨((-840,-333,144),(45,-456,-792),(360,-720,435)),0,6,28⟩
/-- Rotation entry 1374 in the panel certificates modulo 61. -/
def e61_1374 : Entry := ⟨((45,-888,-216),(360,216,-813),(840,-45,360)),0,6,58⟩
/-- Rotation entry 1375 in the panel certificates modulo 61. -/
def e61_1375 : Entry := ⟨((-655,-518,374),(410,70,815),(-490,751,182)),3,6,2⟩
/-- Rotation entry 1376 in the panel certificates modulo 61. -/
def e61_1376 : Entry := ⟨((-854,-305,122),(-305,610,-610),(-122,610,671)),2,3,0⟩
/-- Rotation entry 1377 in the panel certificates modulo 61. -/
def e61_1377 : Entry := ⟨((-360,-645,540),(720,-540,-165),(435,360,720)),0,0,18⟩
/-- Rotation entry 1378 in the panel certificates modulo 61. -/
def e61_1378 : Entry := ⟨((-370,-785,290),(815,-410,-70),(190,230,865)),3,0,28⟩
/-- Rotation entry 1379 in the panel certificates modulo 61. -/
def e61_1379 : Entry := ⟨((-710,-385,430),(470,10,785),(335,-830,-190)),3,0,31⟩
/-- Rotation entry 1380 in the panel certificates modulo 61. -/
def e61_1380 : Entry := ⟨((477,-780,-36),(564,315,648),(540,360,-645)),0,3,2⟩
/-- Rotation entry 1381 in the panel certificates modulo 61. -/
def e61_1381 : Entry := ⟨((-819,0,-408),(-408,0,819),(0,-915,0)),0,3,6⟩
/-- Rotation entry 1382 in the panel certificates modulo 61. -/
def e61_1382 : Entry := ⟨((-180,-840,315),(483,180,756),(-756,315,408)),0,3,58⟩
/-- Rotation entry 1383 in the panel certificates modulo 61. -/
def e61_1383 : Entry := ⟨((165,-540,-720),(252,-675,564),(-864,-300,27)),0,3,9⟩
/-- Rotation entry 1384 in the panel certificates modulo 61. -/
def e61_1384 : Entry := ⟨((27,-300,864),(720,540,165),(564,-675,-252)),0,3,15⟩
/-- Rotation entry 1385 in the panel certificates modulo 61. -/
def e61_1385 : Entry := ⟨((-837,-300,216),(-84,675,612),(-360,540,-645)),0,3,20⟩
/-- Rotation entry 1386 in the panel certificates modulo 61. -/
def e61_1386 : Entry := ⟨((650,-550,335),(-575,-710,-50),(-290,175,850)),1,0,13⟩
/-- Rotation entry 1387 in the panel certificates modulo 61. -/
def e61_1387 : Entry := ⟨((-165,720,-540),(-900,-132,99),(0,549,732)),0,5,10⟩
/-- Rotation entry 1388 in the panel certificates modulo 61. -/
def e61_1388 : Entry := ⟨((360,-540,645),(-435,-720,-360),(720,-165,-540)),0,0,20⟩
/-- Rotation entry 1389 in the panel certificates modulo 61. -/
def e61_1389 : Entry := ⟨((335,710,470),(830,-385,-10),(190,430,-785)),1,0,55⟩
/-- Rotation entry 1390 in the panel certificates modulo 61. -/
def e61_1390 : Entry := ⟨((710,-50,575),(-550,-335,650),(175,-850,-290)),3,0,8⟩
/-- Rotation entry 1391 in the panel certificates modulo 61. -/
def e61_1391 : Entry := ⟨((385,-490,670),(-310,-770,-385),(-770,65,490)),3,0,13⟩
/-- Rotation entry 1392 in the panel certificates modulo 61. -/
def e61_1392 : Entry := ⟨((-370,-290,785),(-815,-70,-410),(-190,865,230)),3,0,23⟩
/-- Rotation entry 1393 in the panel certificates modulo 61. -/
def e61_1393 : Entry := ⟨((305,490,710),(-610,655,-190),(-610,-410,545)),3,0,30⟩
/-- Rotation entry 1394 in the panel certificates modulo 61. -/
def e61_1394 : Entry := ⟨((-190,430,785),(-830,-385,10),(335,-710,470)),3,0,44⟩
/-- Rotation entry 1395 in the panel certificates modulo 61. -/
def e61_1395 : Entry := ⟨((-610,610,305),(-545,-190,-710),(410,655,-490)),3,0,55⟩
/-- Rotation entry 1396 in the panel certificates modulo 61. -/
def e61_1396 : Entry := ⟨((-540,360,645),(-675,84,-612),(300,837,-216)),0,6,10⟩
/-- Rotation entry 1397 in the panel certificates modulo 61. -/
def e61_1397 : Entry := ⟨((645,612,-216),(540,-675,-300),(-360,84,-837)),0,6,48⟩
/-- Rotation entry 1398 in the panel certificates modulo 61. -/
def e61_1398 : Entry := ⟨((610,-305,610),(671,122,-610),(122,854,305)),1,4,0⟩
/-- Rotation entry 1399 in the panel certificates modulo 61. -/
def e61_1399 : Entry := ⟨((671,122,610),(610,-305,-610),(122,854,-305)),2,4,0⟩
/-- Rotation entry 1400 in the panel certificates modulo 61. -/
def e61_1400 : Entry := ⟨((780,360,-315),(315,-840,-180),(360,-45,840)),0,0,39⟩
/-- Rotation entry 1401 in the panel certificates modulo 61. -/
def e61_1401 : Entry := ⟨((-95,910,10),(-190,-10,-895),(-890,-95,190)),1,0,17⟩
/-- Rotation entry 1402 in the panel certificates modulo 61. -/
def e61_1402 : Entry := ⟨((470,785,-10),(710,-430,-385),(335,-190,830)),1,0,32⟩
/-- Rotation entry 1403 in the panel certificates modulo 61. -/
def e61_1403 : Entry := ⟨((290,850,-175),(-575,50,-710),(-650,335,550)),3,0,17⟩
/-- Rotation entry 1404 in the panel certificates modulo 61. -/
def e61_1404 : Entry := ⟨((190,830,-335),(-785,-10,-470),(-430,385,710)),3,0,32⟩
/-- Rotation entry 1405 in the panel certificates modulo 61. -/
def e61_1405 : Entry := ⟨((895,-190,-10),(190,890,95),(-10,-95,910)),4,0,10⟩
/-- Rotation entry 1406 in the panel certificates modulo 61. -/
def e61_1406 : Entry := ⟨((310,-385,770),(-770,-490,65),(385,-670,-490)),4,0,17⟩
/-- Rotation entry 1407 in the panel certificates modulo 61. -/
def e61_1407 : Entry := ⟨((-95,890,-190),(910,95,-10),(-10,190,895)),4,0,23⟩
/-- Rotation entry 1408 in the panel certificates modulo 61. -/
def e61_1408 : Entry := ⟨((-70,-65,910),(910,-70,65),(65,910,70)),4,0,32⟩
/-- Rotation entry 1409 in the panel certificates modulo 61. -/
def e61_1409 : Entry := ⟨((477,-36,780),(-564,-648,315),(540,-645,-360)),0,4,5⟩
/-- Rotation entry 1410 in the panel certificates modulo 61. -/
def e61_1410 : Entry := ⟨((0,900,-165),(549,-132,-720),(732,99,540)),0,4,29⟩
/-- Rotation entry 1411 in the panel certificates modulo 61. -/
def e61_1411 : Entry := ⟨((549,-132,720),(732,99,-540),(0,-900,-165)),0,4,30⟩
/-- Rotation entry 1412 in the panel certificates modulo 61. -/
def e61_1412 : Entry := ⟨((483,756,-180),(180,-315,-840),(-756,408,-315)),0,4,55⟩
/-- Rotation entry 1413 in the panel certificates modulo 61. -/
def e61_1413 : Entry := ⟨((-300,27,864),(-675,564,-252),(-540,-720,-165)),0,6,23⟩
/-- Rotation entry 1414 in the panel certificates modulo 61. -/
def e61_1414 : Entry := ⟨((840,360,45),(-360,813,216),(45,-216,888)),0,6,55⟩
/-- Rotation entry 1415 in the panel certificates modulo 61. -/
def e61_1415 : Entry := ⟨((865,230,-190),(-118,799,430),(274,-382,785)),4,4,13⟩
/-- Rotation entry 1416 in the panel certificates modulo 61. -/
def e61_1416 : Entry := ⟨((360,540,-645),(780,-477,36),(315,564,648)),0,6,13⟩
/-- Rotation entry 1417 in the panel certificates modulo 61. -/
def e61_1417 : Entry := ⟨((165,864,-252),(720,27,564),(-540,300,675)),0,6,31⟩
/-- Rotation entry 1418 in the panel certificates modulo 61. -/
def e61_1418 : Entry := ⟨((770,-490,65),(310,385,-770),(385,670,490)),1,0,16⟩
/-- Rotation entry 1419 in the panel certificates modulo 61. -/
def e61_1419 : Entry := ⟨((-385,-430,710),(10,-785,-470),(830,-190,335)),1,0,31⟩
/-- Rotation entry 1420 in the panel certificates modulo 61. -/
def e61_1420 : Entry := ⟨((710,-190,545),(305,-610,-610),(-490,-655,410)),1,0,36⟩
/-- Rotation entry 1421 in the panel certificates modulo 61. -/
def e61_1421 : Entry := ⟨((-230,-190,865),(-785,-370,-290),(-410,815,70)),3,0,9⟩
/-- Rotation entry 1422 in the panel certificates modulo 61. -/
def e61_1422 : Entry := ⟨((550,650,-335),(-710,575,-50),(175,290,850)),3,0,10⟩
/-- Rotation entry 1423 in the panel certificates modulo 61. -/
def e61_1423 : Entry := ⟨((-865,190,230),(-70,-815,410),(290,370,785)),3,0,16⟩
/-- Rotation entry 1424 in the panel certificates modulo 61. -/
def e61_1424 : Entry := ⟨((-95,-10,910),(190,-895,10),(-890,-190,-95)),3,0,20⟩
/-- Rotation entry 1425 in the panel certificates modulo 61. -/
def e61_1425 : Entry := ⟨((-10,385,830),(470,-710,335),(-785,-430,190)),3,0,36⟩
/-- Rotation entry 1426 in the panel certificates modulo 61. -/
def e61_1426 : Entry := ⟨((70,65,910),(910,-70,-65),(-65,-910,70)),3,0,48⟩
/-- Rotation entry 1427 in the panel certificates modulo 61. -/
def e61_1427 : Entry := ⟨((-610,610,305),(-545,-190,-710),(-410,-655,490)),3,0,55⟩
/-- Rotation entry 1428 in the panel certificates modulo 61. -/
def e61_1428 : Entry := ⟨((-675,612,84),(-540,-645,360),(300,216,837)),0,6,9⟩
/-- Rotation entry 1429 in the panel certificates modulo 61. -/
def e61_1429 : Entry := ⟨((315,756,-408),(-840,180,-315),(-180,483,756)),0,6,38⟩
/-- Rotation entry 1430 in the panel certificates modulo 61. -/
def e61_1430 : Entry := ⟨((770,-490,65),(-310,-385,770),(385,670,490)),1,0,16⟩
/-- Rotation entry 1431 in the panel certificates modulo 61. -/
def e61_1431 : Entry := ⟨((-335,-650,550),(-850,290,-175),(50,575,710)),1,0,23⟩
/-- Rotation entry 1432 in the panel certificates modulo 61. -/
def e61_1432 : Entry := ⟨((360,645,540),(-315,648,-564),(780,-36,-477)),0,6,17⟩
/-- Rotation entry 1433 in the panel certificates modulo 61. -/
def e61_1433 : Entry := ⟨((-360,-468,699),(315,-780,-360),(780,99,468)),0,6,41⟩
/-- Rotation entry 1434 in the panel certificates modulo 61. -/
def e61_1434 : Entry := ⟨((95,910,10),(190,-10,-895),(890,-95,190)),4,0,16⟩
/-- Rotation entry 1435 in the panel certificates modulo 61. -/
def e61_1435 : Entry := ⟨((490,770,65),(670,-385,-490),(385,-310,770)),4,0,25⟩
/-- Rotation entry 1436 in the panel certificates modulo 61. -/
def e61_1436 : Entry := ⟨((-410,230,785),(-815,-190,-370),(70,-865,290)),4,0,36⟩
/-- Rotation entry 1437 in the panel certificates modulo 61. -/
def e61_1437 : Entry := ⟨((-785,230,410),(-370,190,-815),(290,865,70)),4,0,55⟩
/-- Rotation entry 1438 in the panel certificates modulo 61. -/
def e61_1438 : Entry := ⟨((-720,360,435),(-531,-192,-720),(192,819,-360)),0,4,8⟩
/-- Rotation entry 1439 in the panel certificates modulo 61. -/
def e61_1439 : Entry := ⟨((192,819,360),(-720,360,-435),(-531,-192,720)),0,4,9⟩
/-- Rotation entry 1440 in the panel certificates modulo 61. -/
def e61_1440 : Entry := ⟨((-549,132,720),(-732,-99,-540),(0,-900,165)),0,4,29⟩
/-- Rotation entry 1441 in the panel certificates modulo 61. -/
def e61_1441 : Entry := ⟨((360,435,720),(-840,144,333),(-45,792,-456)),0,6,25⟩
/-- Rotation entry 1442 in the panel certificates modulo 61. -/
def e61_1442 : Entry := ⟨((-610,-610,305),(-610,671,122),(305,122,854)),1,6,0⟩
/-- Rotation entry 1443 in the panel certificates modulo 61. -/
def e61_1443 : Entry := ⟨((-671,122,610),(-610,-305,-610),(-122,854,-305)),3,1,0⟩
/-- Rotation entry 1444 in the panel certificates modulo 61. -/
def e61_1444 : Entry := ⟨((-610,-305,610),(-671,122,-610),(-122,854,305)),4,1,0⟩
/-- Rotation entry 1445 in the panel certificates modulo 61. -/
def e61_1445 : Entry := ⟨((410,-610,545),(-655,-610,-190),(-490,305,710)),1,0,6⟩
/-- Rotation entry 1446 in the panel certificates modulo 61. -/
def e61_1446 : Entry := ⟨((230,-190,865),(785,-370,-290),(410,815,70)),2,0,4⟩
/-- Rotation entry 1447 in the panel certificates modulo 61. -/
def e61_1447 : Entry := ⟨((710,305,490),(-190,-610,655),(-545,610,410)),2,0,6⟩
/-- Rotation entry 1448 in the panel certificates modulo 61. -/
def e61_1448 : Entry := ⟨((-490,-385,670),(-65,-770,-490),(770,-310,385)),2,0,10⟩
/-- Rotation entry 1449 in the panel certificates modulo 61. -/
def e61_1449 : Entry := ⟨((95,-10,910),(-190,-895,10),(890,-190,-95)),2,0,13⟩
/-- Rotation entry 1450 in the panel certificates modulo 61. -/
def e61_1450 : Entry := ⟨((-290,850,-175),(575,50,-710),(650,335,550)),2,0,16⟩
/-- Rotation entry 1451 in the panel certificates modulo 61. -/
def e61_1451 : Entry := ⟨((865,190,230),(70,-815,410),(-290,370,785)),2,0,17⟩
/-- Rotation entry 1452 in the panel certificates modulo 61. -/
def e61_1452 : Entry := ⟨((-305,490,710),(610,655,-190),(610,-410,545)),2,0,30⟩
/-- Rotation entry 1453 in the panel certificates modulo 61. -/
def e61_1453 : Entry := ⟨((-710,-385,430),(335,-830,-190),(470,10,785)),3,0,31⟩
/-- Rotation entry 1454 in the panel certificates modulo 61. -/
def e61_1454 : Entry := ⟨((430,710,-385),(-785,470,-10),(190,335,830)),4,0,31⟩
/-- Rotation entry 1455 in the panel certificates modulo 61. -/
def e61_1455 : Entry := ⟨((-165,-720,540),(864,27,300),(-252,564,675)),0,1,3⟩
/-- Rotation entry 1456 in the panel certificates modulo 61. -/
def e61_1456 : Entry := ⟨((-192,819,360),(720,360,-435),(-531,192,-720)),0,1,4⟩
/-- Rotation entry 1457 in the panel certificates modulo 61. -/
def e61_1457 : Entry := ⟨((720,360,435),(531,-192,-720),(-192,819,-360)),0,1,5⟩
/-- Rotation entry 1458 in the panel certificates modulo 61. -/
def e61_1458 : Entry := ⟨((-564,648,315),(-477,-36,-780),(540,645,-360)),0,1,9⟩
/-- Rotation entry 1459 in the panel certificates modulo 61. -/
def e61_1459 : Entry := ⟨((720,-540,165),(-549,-732,0),(-132,99,900)),0,1,17⟩
/-- Rotation entry 1460 in the panel certificates modulo 61. -/
def e61_1460 : Entry := ⟨((612,-84,675),(645,360,-540),(-216,837,300)),0,1,25⟩
/-- Rotation entry 1461 in the panel certificates modulo 61. -/
def e61_1461 : Entry := ⟨((819,192,360),(-192,-531,720),(-360,720,435)),0,1,27⟩
/-- Rotation entry 1462 in the panel certificates modulo 61. -/
def e61_1462 : Entry := ⟨((549,132,720),(732,-99,-540),(0,-900,165)),0,1,29⟩
/-- Rotation entry 1463 in the panel certificates modulo 61. -/
def e61_1463 : Entry := ⟨((-549,-132,720),(-732,99,-540),(0,-900,-165)),0,1,30⟩
/-- Rotation entry 1464 in the panel certificates modulo 61. -/
def e61_1464 : Entry := ⟨((675,300,540),(564,27,-720),(252,-864,165)),0,1,48⟩
/-- Rotation entry 1465 in the panel certificates modulo 61. -/
def e61_1465 : Entry := ⟨((564,648,315),(477,-36,-780),(-540,645,-360)),0,4,4⟩
/-- Rotation entry 1466 in the panel certificates modulo 61. -/
def e61_1466 : Entry := ⟨((132,549,720),(-900,0,165),(-99,732,-540)),0,4,6⟩
/-- Rotation entry 1467 in the panel certificates modulo 61. -/
def e61_1467 : Entry := ⟨((165,-720,540),(-864,27,300),(252,564,675)),0,4,10⟩
/-- Rotation entry 1468 in the panel certificates modulo 61. -/
def e61_1468 : Entry := ⟨((720,165,540),(27,864,-300),(-564,252,675)),0,4,13⟩
/-- Rotation entry 1469 in the panel certificates modulo 61. -/
def e61_1469 : Entry := ⟨((-99,132,900),(540,-720,165),(-732,-549,0)),0,4,25⟩
/-- Rotation entry 1470 in the panel certificates modulo 61. -/
def e61_1470 : Entry := ⟨((675,612,84),(540,-645,360),(-300,216,837)),0,6,4⟩
/-- Rotation entry 1471 in the panel certificates modulo 61. -/
def e61_1471 : Entry := ⟨((720,549,-132),(540,-732,-99),(165,0,900)),0,6,6⟩
/-- Rotation entry 1472 in the panel certificates modulo 61. -/
def e61_1472 : Entry := ⟨((-305,-34,862),(-610,-638,-241),(610,-655,190)),3,6,30⟩
/-- Rotation entry 1473 in the panel certificates modulo 61. -/
def e61_1473 : Entry := ⟨((-360,540,-645),(-780,-477,36),(-315,564,648)),0,6,20⟩
/-- Rotation entry 1474 in the panel certificates modulo 61. -/
def e61_1474 : Entry := ⟨((-165,864,-252),(-720,27,564),(540,300,675)),0,6,34⟩
/-- Rotation entry 1475 in the panel certificates modulo 61. -/
def e61_1475 : Entry := ⟨((-550,650,-335),(710,575,-50),(-175,290,850)),2,0,3⟩
/-- Rotation entry 1476 in the panel certificates modulo 61. -/
def e61_1476 : Entry := ⟨((-385,-490,670),(310,-770,-385),(770,65,490)),2,0,20⟩
/-- Rotation entry 1477 in the panel certificates modulo 61. -/
def e61_1477 : Entry := ⟨((10,385,830),(-470,-710,335),(785,-430,190)),2,0,37⟩
/-- Rotation entry 1478 in the panel certificates modulo 61. -/
def e61_1478 : Entry := ⟨((190,430,785),(830,-385,10),(-335,-710,470)),2,0,41⟩
/-- Rotation entry 1479 in the panel certificates modulo 61. -/
def e61_1479 : Entry := ⟨((-70,65,910),(-910,-70,-65),(65,-910,70)),2,0,49⟩
/-- Rotation entry 1480 in the panel certificates modulo 61. -/
def e61_1480 : Entry := ⟨((610,610,305),(545,-190,-710),(410,-655,490)),2,0,54⟩
/-- Rotation entry 1481 in the panel certificates modulo 61. -/
def e61_1481 : Entry := ⟨((-770,-490,65),(-310,385,-770),(-385,670,490)),4,0,17⟩
/-- Rotation entry 1482 in the panel certificates modulo 61. -/
def e61_1482 : Entry := ⟨((-650,-550,335),(575,-710,-50),(290,175,850)),4,0,20⟩
/-- Rotation entry 1483 in the panel certificates modulo 61. -/
def e61_1483 : Entry := ⟨((385,-430,710),(-10,-785,-470),(-830,-190,335)),4,0,34⟩
/-- Rotation entry 1484 in the panel certificates modulo 61. -/
def e61_1484 : Entry := ⟨((-710,-190,545),(-305,-610,-610),(490,-655,410)),4,0,37⟩
/-- Rotation entry 1485 in the panel certificates modulo 61. -/
def e61_1485 : Entry := ⟨((-335,710,470),(-830,-385,-10),(-190,430,-785)),4,0,54⟩
/-- Rotation entry 1486 in the panel certificates modulo 61. -/
def e61_1486 : Entry := ⟨((-315,756,-408),(840,180,-315),(180,483,756)),0,6,35⟩
/-- Rotation entry 1487 in the panel certificates modulo 61. -/
def e61_1487 : Entry := ⟨((610,-610,305),(610,671,122),(-305,122,854)),4,6,0⟩
/-- Rotation entry 1488 in the panel certificates modulo 61. -/
def e61_1488 : Entry := ⟨((-360,-540,645),(435,-720,-360),(-720,-165,-540)),0,0,13⟩
/-- Rotation entry 1489 in the panel certificates modulo 61. -/
def e61_1489 : Entry := ⟨((-310,-385,770),(770,-490,65),(-385,-670,-490)),1,0,16⟩
/-- Rotation entry 1490 in the panel certificates modulo 61. -/
def e61_1490 : Entry := ⟨((-490,770,65),(-670,-385,-490),(-385,-310,770)),1,0,24⟩
/-- Rotation entry 1491 in the panel certificates modulo 61. -/
def e61_1491 : Entry := ⟨((-430,710,-385),(785,470,-10),(-190,335,830)),1,0,34⟩
/-- Rotation entry 1492 in the panel certificates modulo 61. -/
def e61_1492 : Entry := ⟨((785,230,410),(370,190,-815),(-290,865,70)),1,0,54⟩
/-- Rotation entry 1493 in the panel certificates modulo 61. -/
def e61_1493 : Entry := ⟨((710,-385,430),(-335,-830,-190),(-470,10,785)),2,0,34⟩
/-- Rotation entry 1494 in the panel certificates modulo 61. -/
def e61_1494 : Entry := ⟨((490,-385,670),(65,-770,-490),(-770,-310,385)),3,0,3⟩
/-- Rotation entry 1495 in the panel certificates modulo 61. -/
def e61_1495 : Entry := ⟨((-710,305,490),(190,-610,655),(545,610,410)),3,0,7⟩
/-- Rotation entry 1496 in the panel certificates modulo 61. -/
def e61_1496 : Entry := ⟨((-410,-610,545),(655,-610,-190),(490,305,710)),4,0,7⟩
/-- Rotation entry 1497 in the panel certificates modulo 61. -/
def e61_1497 : Entry := ⟨((-132,549,720),(900,0,165),(99,732,-540)),0,1,7⟩
/-- Rotation entry 1498 in the panel certificates modulo 61. -/
def e61_1498 : Entry := ⟨((-720,165,540),(-27,864,-300),(564,252,675)),0,1,20⟩
/-- Rotation entry 1499 in the panel certificates modulo 61. -/
def e61_1499 : Entry := ⟨((99,132,900),(-540,-720,165),(732,-549,0)),0,1,24⟩
/-- Rotation entry 1500 in the panel certificates modulo 61. -/
def e61_1500 : Entry := ⟨((-720,-540,165),(549,-732,0),(132,99,900)),0,4,16⟩
/-- Rotation entry 1501 in the panel certificates modulo 61. -/
def e61_1501 : Entry := ⟨((-819,192,360),(192,-531,720),(360,720,435)),0,4,22⟩
/-- Rotation entry 1502 in the panel certificates modulo 61. -/
def e61_1502 : Entry := ⟨((-612,-84,675),(-645,360,-540),(216,837,300)),0,4,24⟩
/-- Rotation entry 1503 in the panel certificates modulo 61. -/
def e61_1503 : Entry := ⟨((-675,300,540),(-564,27,-720),(-252,-864,165)),0,4,49⟩
/-- Rotation entry 1504 in the panel certificates modulo 61. -/
def e61_1504 : Entry := ⟨((-720,549,-132),(-540,-732,-99),(-165,0,900)),0,6,7⟩
/-- Rotation entry 1505 in the panel certificates modulo 61. -/
def e61_1505 : Entry := ⟨((305,-34,862),(610,-638,-241),(-610,-655,190)),2,6,30⟩
/-- Rotation entry 1506 in the panel certificates modulo 61. -/
def e61_1506 : Entry := ⟨((-895,-190,-10),(-190,890,95),(10,-95,910)),1,0,3⟩
/-- Rotation entry 1507 in the panel certificates modulo 61. -/
def e61_1507 : Entry := ⟨((410,230,785),(815,-190,-370),(-70,-865,290)),1,0,37⟩
/-- Rotation entry 1508 in the panel certificates modulo 61. -/
def e61_1508 : Entry := ⟨((-710,-50,575),(550,-335,650),(-175,-850,-290)),2,0,5⟩
/-- Rotation entry 1509 in the panel certificates modulo 61. -/
def e61_1509 : Entry := ⟨((-770,-490,65),(310,-385,770),(-385,670,490)),4,0,17⟩
/-- Rotation entry 1510 in the panel certificates modulo 61. -/
def e61_1510 : Entry := ⟨((-360,435,720),(840,144,333),(45,792,-456)),0,6,24⟩
/-- Rotation entry 1511 in the panel certificates modulo 61. -/
def e61_1511 : Entry := ⟨((-780,360,-315),(-315,-840,-180),(-360,-45,840)),0,0,46⟩
/-- Rotation entry 1512 in the panel certificates modulo 61. -/
def e61_1512 : Entry := ⟨((370,-290,785),(815,-70,-410),(190,865,230)),2,0,26⟩
/-- Rotation entry 1513 in the panel certificates modulo 61. -/
def e61_1513 : Entry := ⟨((-190,830,-335),(785,-10,-470),(430,385,710)),2,0,33⟩
/-- Rotation entry 1514 in the panel certificates modulo 61. -/
def e61_1514 : Entry := ⟨((335,-650,550),(850,290,-175),(-50,575,710)),4,0,26⟩
/-- Rotation entry 1515 in the panel certificates modulo 61. -/
def e61_1515 : Entry := ⟨((-470,785,-10),(-710,-430,-385),(-335,-190,830)),4,0,33⟩
/-- Rotation entry 1516 in the panel certificates modulo 61. -/
def e61_1516 : Entry := ⟨((-360,645,540),(315,648,-564),(-780,-36,-477)),0,6,16⟩
/-- Rotation entry 1517 in the panel certificates modulo 61. -/
def e61_1517 : Entry := ⟨((360,-468,699),(-315,-780,-360),(-780,99,468)),0,6,44⟩
/-- Rotation entry 1518 in the panel certificates modulo 61. -/
def e61_1518 : Entry := ⟨((-645,612,-216),(-540,-675,-300),(360,84,-837)),0,6,49⟩
/-- Rotation entry 1519 in the panel certificates modulo 61. -/
def e61_1519 : Entry := ⟨((165,720,-540),(900,-132,99),(0,549,732)),0,5,3⟩
/-- Rotation entry 1520 in the panel certificates modulo 61. -/
def e61_1520 : Entry := ⟨((610,610,305),(545,-190,-710),(-410,655,-490)),2,0,54⟩
/-- Rotation entry 1521 in the panel certificates modulo 61. -/
def e61_1521 : Entry := ⟨((95,890,-190),(-910,95,-10),(10,190,895)),1,0,26⟩
/-- Rotation entry 1522 in the panel certificates modulo 61. -/
def e61_1522 : Entry := ⟨((70,-65,910),(-910,-70,65),(-65,910,70)),1,0,33⟩
/-- Rotation entry 1523 in the panel certificates modulo 61. -/
def e61_1523 : Entry := ⟨((-477,-36,780),(564,-648,315),(-540,-645,-360)),0,1,8⟩
/-- Rotation entry 1524 in the panel certificates modulo 61. -/
def e61_1524 : Entry := ⟨((0,900,-165),(-549,-132,-720),(-732,99,540)),0,1,29⟩
/-- Rotation entry 1525 in the panel certificates modulo 61. -/
def e61_1525 : Entry := ⟨((-483,756,-180),(-180,-315,-840),(756,408,-315)),0,1,54⟩
/-- Rotation entry 1526 in the panel certificates modulo 61. -/
def e61_1526 : Entry := ⟨((300,27,864),(675,564,-252),(540,-720,-165)),0,6,26⟩
/-- Rotation entry 1527 in the panel certificates modulo 61. -/
def e61_1527 : Entry := ⟨((-840,360,45),(360,813,216),(-45,-216,888)),0,6,54⟩
/-- Rotation entry 1528 in the panel certificates modulo 61. -/
def e61_1528 : Entry := ⟨((-865,230,-190),(118,799,430),(-274,-382,785)),1,1,20⟩
/-- Rotation entry 1529 in the panel certificates modulo 61. -/
def e61_1529 : Entry := ⟨((610,610,305),(-610,305,610),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 1530 in the panel certificates modulo 61. -/
def e61_1530 : Entry := ⟨((854,122,-305),(305,-610,610),(122,671,610)),2,1,0⟩
/-- Rotation entry 1531 in the panel certificates modulo 61. -/
def e61_1531 : Entry := ⟨((-360,-540,-645),(-720,-165,540),(-435,720,-360)),0,0,14⟩
/-- Rotation entry 1532 in the panel certificates modulo 61. -/
def e61_1532 : Entry := ⟨((720,-540,-165),(-360,-645,540),(-435,-360,-720)),0,0,18⟩
/-- Rotation entry 1533 in the panel certificates modulo 61. -/
def e61_1533 : Entry := ⟨((360,-540,-645),(720,-165,540),(435,720,-360)),0,0,19⟩
/-- Rotation entry 1534 in the panel certificates modulo 61. -/
def e61_1534 : Entry := ⟨((315,780,-360),(840,-360,-45),(-180,-315,-840)),0,0,54⟩
/-- Rotation entry 1535 in the panel certificates modulo 61. -/
def e61_1535 : Entry := ⟨((-315,780,-360),(-840,-360,-45),(180,-315,-840)),0,0,55⟩
/-- Rotation entry 1536 in the panel certificates modulo 61. -/
def e61_1536 : Entry := ⟨((-190,655,-610),(710,490,305),(545,-410,-610)),3,0,1⟩
/-- Rotation entry 1537 in the panel certificates modulo 61. -/
def e61_1537 : Entry := ⟨((385,-310,-770),(670,-385,490),(490,770,-65)),3,0,26⟩
/-- Rotation entry 1538 in the panel certificates modulo 61. -/
def e61_1538 : Entry := ⟨((710,-545,-190),(-490,-410,-655),(305,610,-610)),3,0,35⟩
/-- Rotation entry 1539 in the panel certificates modulo 61. -/
def e61_1539 : Entry := ⟨((710,430,-385),(-470,785,10),(-335,-190,-830)),3,0,49⟩
/-- Rotation entry 1540 in the panel certificates modulo 61. -/
def e61_1540 : Entry := ⟨((-165,-720,-540),(-252,564,-675),(864,27,-300)),0,1,2⟩
/-- Rotation entry 1541 in the panel certificates modulo 61. -/
def e61_1541 : Entry := ⟨((-477,-36,-780),(-564,648,315),(-540,-645,360)),0,1,9⟩
/-- Rotation entry 1542 in the panel certificates modulo 61. -/
def e61_1542 : Entry := ⟨((819,-408,0),(408,819,0),(0,0,-915)),0,1,12⟩
/-- Rotation entry 1543 in the panel certificates modulo 61. -/
def e61_1543 : Entry := ⟨((837,216,-300),(84,612,675),(360,-645,540)),0,1,15⟩
/-- Rotation entry 1544 in the panel certificates modulo 61. -/
def e61_1544 : Entry := ⟨((-27,864,-300),(-720,165,540),(-564,-252,-675)),0,1,20⟩
/-- Rotation entry 1545 in the panel certificates modulo 61. -/
def e61_1545 : Entry := ⟨((-190,10,-895),(95,910,-10),(-890,95,190)),3,0,15⟩
/-- Rotation entry 1546 in the panel certificates modulo 61. -/
def e61_1546 : Entry := ⟨((-190,895,-10),(890,190,95),(95,10,-910)),3,0,20⟩
/-- Rotation entry 1547 in the panel certificates modulo 61. -/
def e61_1547 : Entry := ⟨((370,290,-785),(-815,-70,-410),(-190,865,230)),3,0,23⟩
/-- Rotation entry 1548 in the panel certificates modulo 61. -/
def e61_1548 : Entry := ⟨((-785,230,-410),(-290,-865,70),(370,-190,-815)),3,0,41⟩
/-- Rotation entry 1549 in the panel certificates modulo 61. -/
def e61_1549 : Entry := ⟨((180,315,-840),(-483,756,180),(756,408,315)),0,1,44⟩
/-- Rotation entry 1550 in the panel certificates modulo 61. -/
def e61_1550 : Entry := ⟨((305,122,-854),(-610,671,-122),(610,610,305)),2,5,0⟩
/-- Rotation entry 1551 in the panel certificates modulo 61. -/
def e61_1551 : Entry := ⟨((-310,-770,-385),(385,-490,670),(770,-65,-490)),3,0,13⟩
/-- Rotation entry 1552 in the panel certificates modulo 61. -/
def e61_1552 : Entry := ⟨((65,70,-910),(-910,-65,-70),(-70,910,65)),3,0,34⟩
/-- Rotation entry 1553 in the panel certificates modulo 61. -/
def e61_1553 : Entry := ⟨((-490,-410,-655),(710,-545,-190),(305,610,-610)),3,0,35⟩
/-- Rotation entry 1554 in the panel certificates modulo 61. -/
def e61_1554 : Entry := ⟨((815,370,-190),(70,290,865),(-410,785,-230)),3,0,38⟩
/-- Rotation entry 1555 in the panel certificates modulo 61. -/
def e61_1555 : Entry := ⟨((490,-655,-410),(-710,-190,-545),(305,610,-610)),3,0,59⟩
/-- Rotation entry 1556 in the panel certificates modulo 61. -/
def e61_1556 : Entry := ⟨((-540,-99,-732),(-720,-132,549),(165,-900,0)),0,5,12⟩
/-- Rotation entry 1557 in the panel certificates modulo 61. -/
def e61_1557 : Entry := ⟨((840,144,-333),(-45,-792,-456),(-360,435,-720)),0,5,23⟩
/-- Rotation entry 1558 in the panel certificates modulo 61. -/
def e61_1558 : Entry := ⟨((-45,-216,-888),(-360,-813,216),(-840,360,-45)),0,5,44⟩
/-- Rotation entry 1559 in the panel certificates modulo 61. -/
def e61_1559 : Entry := ⟨((655,374,-518),(-410,815,70),(490,182,751)),3,5,9⟩
/-- Rotation entry 1560 in the panel certificates modulo 61. -/
def e61_1560 : Entry := ⟨((610,-305,-610),(305,854,-122),(-610,122,-671)),2,6,0⟩
/-- Rotation entry 1561 in the panel certificates modulo 61. -/
def e61_1561 : Entry := ⟨((-610,-305,-610),(-671,122,610),(122,-854,305)),3,1,0⟩
/-- Rotation entry 1562 in the panel certificates modulo 61. -/
def e61_1562 : Entry := ⟨((-610,-305,-610),(-305,854,-122),(610,122,-671)),3,6,0⟩
/-- Rotation entry 1563 in the panel certificates modulo 61. -/
def e61_1563 : Entry := ⟨((-305,-122,-854),(-610,671,122),(610,610,-305)),1,6,0⟩
/-- Rotation entry 1564 in the panel certificates modulo 61. -/
def e61_1564 : Entry := ⟨((305,-122,-854),(610,671,122),(-610,610,-305)),4,6,0⟩
/-- Rotation entry 1565 in the panel certificates modulo 61. -/
def e61_1565 : Entry := ⟨((-305,122,-854),(610,671,-122),(-610,610,305)),3,5,0⟩
/-- Rotation entry 1566 in the panel certificates modulo 61. -/
def e61_1566 : Entry := ⟨((-720,-540,-165),(360,-645,540),(435,-360,-720)),0,0,15⟩
/-- Rotation entry 1567 in the panel certificates modulo 61. -/
def e61_1567 : Entry := ⟨((190,655,-610),(-710,490,305),(-545,-410,-610)),2,0,12⟩
/-- Rotation entry 1568 in the panel certificates modulo 61. -/
def e61_1568 : Entry := ⟨((190,895,-10),(-890,190,95),(-95,10,-910)),2,0,13⟩
/-- Rotation entry 1569 in the panel certificates modulo 61. -/
def e61_1569 : Entry := ⟨((190,10,-895),(-95,910,-10),(890,95,190)),2,0,18⟩
/-- Rotation entry 1570 in the panel certificates modulo 61. -/
def e61_1570 : Entry := ⟨((310,-770,-385),(-385,-490,670),(-770,-65,-490)),2,0,20⟩
/-- Rotation entry 1571 in the panel certificates modulo 61. -/
def e61_1571 : Entry := ⟨((-385,-310,-770),(-670,-385,490),(-490,770,-65)),2,0,23⟩
/-- Rotation entry 1572 in the panel certificates modulo 61. -/
def e61_1572 : Entry := ⟨((-65,70,-910),(910,-65,-70),(70,910,65)),2,0,31⟩
/-- Rotation entry 1573 in the panel certificates modulo 61. -/
def e61_1573 : Entry := ⟨((-815,370,-190),(-70,290,865),(410,785,-230)),2,0,35⟩
/-- Rotation entry 1574 in the panel certificates modulo 61. -/
def e61_1574 : Entry := ⟨((490,-410,-655),(-710,-545,-190),(-305,610,-610)),2,0,38⟩
/-- Rotation entry 1575 in the panel certificates modulo 61. -/
def e61_1575 : Entry := ⟨((785,230,-410),(290,-865,70),(-370,-190,-815)),2,0,44⟩
/-- Rotation entry 1576 in the panel certificates modulo 61. -/
def e61_1576 : Entry := ⟨((-490,-655,-410),(710,-190,-545),(-305,610,-610)),2,0,62⟩
/-- Rotation entry 1577 in the panel certificates modulo 61. -/
def e61_1577 : Entry := ⟨((540,-99,-732),(720,-132,549),(-165,-900,0)),0,5,1⟩
/-- Rotation entry 1578 in the panel certificates modulo 61. -/
def e61_1578 : Entry := ⟨((-840,144,-333),(45,-792,-456),(360,435,-720)),0,5,26⟩
/-- Rotation entry 1579 in the panel certificates modulo 61. -/
def e61_1579 : Entry := ⟨((45,-216,-888),(360,-813,216),(840,360,-45)),0,5,41⟩
/-- Rotation entry 1580 in the panel certificates modulo 61. -/
def e61_1580 : Entry := ⟨((-655,374,-518),(410,815,70),(-490,182,751)),2,5,4⟩
/-- Rotation entry 1581 in the panel certificates modulo 61. -/
def e61_1581 : Entry := ⟨((-854,122,-305),(-305,-610,610),(-122,671,610)),3,4,0⟩
/-- Rotation entry 1582 in the panel certificates modulo 61. -/
def e61_1582 : Entry := ⟨((-370,290,-785),(815,-70,-410),(190,865,230)),2,0,26⟩
/-- Rotation entry 1583 in the panel certificates modulo 61. -/
def e61_1583 : Entry := ⟨((-710,430,-385),(470,785,10),(335,-190,-830)),2,0,48⟩
/-- Rotation entry 1584 in the panel certificates modulo 61. -/
def e61_1584 : Entry := ⟨((-819,-408,0),(-408,819,0),(0,0,-915)),0,4,1⟩
/-- Rotation entry 1585 in the panel certificates modulo 61. -/
def e61_1585 : Entry := ⟨((477,-36,-780),(564,648,315),(540,-645,360)),0,4,4⟩
/-- Rotation entry 1586 in the panel certificates modulo 61. -/
def e61_1586 : Entry := ⟨((-180,315,-840),(483,756,180),(-756,408,315)),0,4,41⟩
/-- Rotation entry 1587 in the panel certificates modulo 61. -/
def e61_1587 : Entry := ⟨((165,-720,-540),(252,564,-675),(-864,27,-300)),0,4,11⟩
/-- Rotation entry 1588 in the panel certificates modulo 61. -/
def e61_1588 : Entry := ⟨((27,864,-300),(720,165,540),(564,-252,-675)),0,4,13⟩
/-- Rotation entry 1589 in the panel certificates modulo 61. -/
def e61_1589 : Entry := ⟨((-837,216,-300),(-84,612,675),(-360,-645,540)),0,4,18⟩
/-- Rotation entry 1590 in the panel certificates modulo 61. -/
def e61_1590 : Entry := ⟨((610,-305,-610),(671,122,610),(-122,-854,305)),2,4,0⟩
/-- Rotation entry 1591 in the panel certificates modulo 61. -/
def e61_1591 : Entry := ⟨((780,315,360),(-315,-180,840),(-360,840,45)),0,0,43⟩
/-- Rotation entry 1592 in the panel certificates modulo 61. -/
def e61_1592 : Entry := ⟨((780,360,315),(-315,840,-180),(-360,45,840)),0,0,57⟩
/-- Rotation entry 1593 in the panel certificates modulo 61. -/
def e61_1593 : Entry := ⟨((910,-70,65),(-70,-65,910),(-65,-910,-70)),4,0,32⟩
/-- Rotation entry 1594 in the panel certificates modulo 61. -/
def e61_1594 : Entry := ⟨((335,190,-830),(470,-785,10),(710,430,385)),4,0,33⟩
/-- Rotation entry 1595 in the panel certificates modulo 61. -/
def e61_1595 : Entry := ⟨((230,-410,-785),(-865,70,-290),(190,815,-370)),4,0,39⟩
/-- Rotation entry 1596 in the panel certificates modulo 61. -/
def e61_1596 : Entry := ⟨((610,-610,305),(190,545,710),(655,410,-490)),4,0,42⟩
/-- Rotation entry 1597 in the panel certificates modulo 61. -/
def e61_1597 : Entry := ⟨((575,-290,-650),(50,850,-335),(710,175,550)),4,0,44⟩
/-- Rotation entry 1598 in the panel certificates modulo 61. -/
def e61_1598 : Entry := ⟨((850,335,50),(-290,650,575),(175,-550,710)),4,0,46⟩
/-- Rotation entry 1599 in the panel certificates modulo 61. -/
def e61_1599 : Entry := ⟨((910,65,-70),(-70,910,-65),(-65,-70,-910)),4,0,47⟩
/-- Rotation entry 1600 in the panel certificates modulo 61. -/
def e61_1600 : Entry := ⟨((335,-830,190),(470,10,-785),(710,385,430)),4,0,50⟩
/-- Rotation entry 1601 in the panel certificates modulo 61. -/
def e61_1601 : Entry := ⟨((575,-650,-290),(50,-335,850),(710,550,175)),4,0,51⟩
/-- Rotation entry 1602 in the panel certificates modulo 61. -/
def e61_1602 : Entry := ⟨((610,305,-610),(190,710,545),(655,-490,410)),4,0,52⟩
/-- Rotation entry 1603 in the panel certificates modulo 61. -/
def e61_1603 : Entry := ⟨((850,50,335),(-290,575,650),(175,710,-550)),4,0,53⟩
/-- Rotation entry 1604 in the panel certificates modulo 61. -/
def e61_1604 : Entry := ⟨((230,-785,-410),(-865,-290,70),(190,-370,815)),4,0,56⟩
/-- Rotation entry 1605 in the panel certificates modulo 61. -/
def e61_1605 : Entry := ⟨((720,360,-435),(-192,819,360),(-531,192,-720)),0,1,4⟩
/-- Rotation entry 1606 in the panel certificates modulo 61. -/
def e61_1606 : Entry := ⟨((216,-837,300),(-645,-360,-540),(612,-84,-675)),0,1,26⟩
/-- Rotation entry 1607 in the panel certificates modulo 61. -/
def e61_1607 : Entry := ⟨((360,-720,435),(-819,-192,360),(-192,-531,-720)),0,1,28⟩
/-- Rotation entry 1608 in the panel certificates modulo 61. -/
def e61_1608 : Entry := ⟨((252,261,-840),(-180,-840,-315),(861,-252,180)),0,1,40⟩
/-- Rotation entry 1609 in the panel certificates modulo 61. -/
def e61_1609 : Entry := ⟨((840,45,360),(-144,-792,435),(333,-456,-720)),0,1,45⟩
/-- Rotation entry 1610 in the panel certificates modulo 61. -/
def e61_1610 : Entry := ⟨((315,-780,360),(-564,-477,-540),(648,-36,-645)),0,1,55⟩
/-- Rotation entry 1611 in the panel certificates modulo 61. -/
def e61_1611 : Entry := ⟨((840,-180,-315),(-252,-861,-180),(-261,252,-840)),0,1,60⟩
/-- Rotation entry 1612 in the panel certificates modulo 61. -/
def e61_1612 : Entry := ⟨((720,-435,360),(-192,360,819),(-531,-720,192)),0,2,2⟩
/-- Rotation entry 1613 in the panel certificates modulo 61. -/
def e61_1613 : Entry := ⟨((840,-315,-180),(-252,-180,-861),(-261,-840,252)),0,2,36⟩
/-- Rotation entry 1614 in the panel certificates modulo 61. -/
def e61_1614 : Entry := ⟨((610,-122,671),(-305,-854,122),(610,-305,-610)),2,6,0⟩
/-- Rotation entry 1615 in the panel certificates modulo 61. -/
def e61_1615 : Entry := ⟨((-95,-190,-890),(-910,10,95),(-10,895,-190)),3,0,22⟩
/-- Rotation entry 1616 in the panel certificates modulo 61. -/
def e61_1616 : Entry := ⟨((290,70,-865),(-370,-815,-190),(-785,410,-230)),3,0,51⟩
/-- Rotation entry 1617 in the panel certificates modulo 61. -/
def e61_1617 : Entry := ⟨((861,180,252),(-252,840,261),(-180,-315,840)),0,3,44⟩
/-- Rotation entry 1618 in the panel certificates modulo 61. -/
def e61_1618 : Entry := ⟨((540,-675,300),(-165,252,864),(720,564,-27)),0,6,32⟩
/-- Rotation entry 1619 in the panel certificates modulo 61. -/
def e61_1619 : Entry := ⟨((360,-315,-780),(-540,564,-477),(645,648,36)),0,6,61⟩
/-- Rotation entry 1620 in the panel certificates modulo 61. -/
def e61_1620 : Entry := ⟨((610,671,-122),(-305,122,-854),(610,-610,-305)),3,5,0⟩
/-- Rotation entry 1621 in the panel certificates modulo 61. -/
def e61_1621 : Entry := ⟨((-95,-890,-190),(-910,95,10),(-10,-190,895)),2,0,25⟩
/-- Rotation entry 1622 in the panel certificates modulo 61. -/
def e61_1622 : Entry := ⟨((290,-865,70),(-370,-190,-815),(-785,-230,410)),2,0,44⟩
/-- Rotation entry 1623 in the panel certificates modulo 61. -/
def e61_1623 : Entry := ⟨((861,252,180),(-252,261,840),(-180,840,-315)),0,4,51⟩
/-- Rotation entry 1624 in the panel certificates modulo 61. -/
def e61_1624 : Entry := ⟨((360,-780,-315),(-540,-477,564),(645,36,648)),0,5,37⟩
/-- Rotation entry 1625 in the panel certificates modulo 61. -/
def e61_1625 : Entry := ⟨((540,300,-675),(-165,864,252),(720,-27,564)),0,5,47⟩
/-- Rotation entry 1626 in the panel certificates modulo 61. -/
def e61_1626 : Entry := ⟨((-335,190,-830),(-470,-785,10),(-710,430,385)),1,0,32⟩
/-- Rotation entry 1627 in the panel certificates modulo 61. -/
def e61_1627 : Entry := ⟨((-910,-70,65),(70,-65,910),(65,-910,-70)),1,0,33⟩
/-- Rotation entry 1628 in the panel certificates modulo 61. -/
def e61_1628 : Entry := ⟨((-850,335,50),(290,650,575),(-175,-550,710)),1,0,39⟩
/-- Rotation entry 1629 in the panel certificates modulo 61. -/
def e61_1629 : Entry := ⟨((-575,-290,-650),(-50,850,-335),(-710,175,550)),1,0,41⟩
/-- Rotation entry 1630 in the panel certificates modulo 61. -/
def e61_1630 : Entry := ⟨((-610,-610,305),(-190,545,710),(-655,410,-490)),1,0,43⟩
/-- Rotation entry 1631 in the panel certificates modulo 61. -/
def e61_1631 : Entry := ⟨((-230,-410,-785),(865,70,-290),(-190,815,-370)),1,0,46⟩
/-- Rotation entry 1632 in the panel certificates modulo 61. -/
def e61_1632 : Entry := ⟨((-335,-830,190),(-470,10,-785),(-710,385,430)),1,0,47⟩
/-- Rotation entry 1633 in the panel certificates modulo 61. -/
def e61_1633 : Entry := ⟨((-910,65,-70),(70,910,-65),(65,-70,-910)),1,0,50⟩
/-- Rotation entry 1634 in the panel certificates modulo 61. -/
def e61_1634 : Entry := ⟨((-230,-785,-410),(865,-290,70),(-190,-370,815)),1,0,53⟩
/-- Rotation entry 1635 in the panel certificates modulo 61. -/
def e61_1635 : Entry := ⟨((-850,50,335),(290,575,650),(-175,710,-550)),1,0,56⟩
/-- Rotation entry 1636 in the panel certificates modulo 61. -/
def e61_1636 : Entry := ⟨((-610,305,-610),(-190,710,545),(-655,-490,410)),1,0,57⟩
/-- Rotation entry 1637 in the panel certificates modulo 61. -/
def e61_1637 : Entry := ⟨((-575,-650,-290),(-50,-335,850),(-710,550,175)),1,0,58⟩
/-- Rotation entry 1638 in the panel certificates modulo 61. -/
def e61_1638 : Entry := ⟨((-720,-435,360),(192,360,819),(-531,720,-192)),0,3,11⟩
/-- Rotation entry 1639 in the panel certificates modulo 61. -/
def e61_1639 : Entry := ⟨((-216,300,-837),(645,-540,-360),(-612,-675,-84)),0,3,21⟩
/-- Rotation entry 1640 in the panel certificates modulo 61. -/
def e61_1640 : Entry := ⟨((-360,435,-720),(819,360,-192),(192,-720,-531)),0,3,23⟩
/-- Rotation entry 1641 in the panel certificates modulo 61. -/
def e61_1641 : Entry := ⟨((-840,-315,-180),(252,-180,-861),(261,-840,252)),0,3,37⟩
/-- Rotation entry 1642 in the panel certificates modulo 61. -/
def e61_1642 : Entry := ⟨((-315,360,-780),(564,-540,-477),(-648,-645,-36)),0,3,40⟩
/-- Rotation entry 1643 in the panel certificates modulo 61. -/
def e61_1643 : Entry := ⟨((-840,360,45),(144,435,-792),(-333,-720,-456)),0,3,54⟩
/-- Rotation entry 1644 in the panel certificates modulo 61. -/
def e61_1644 : Entry := ⟨((-252,-840,261),(180,-315,-840),(-861,180,-252)),0,3,55⟩
/-- Rotation entry 1645 in the panel certificates modulo 61. -/
def e61_1645 : Entry := ⟨((-720,360,-435),(192,819,360),(-531,-192,720)),0,4,9⟩
/-- Rotation entry 1646 in the panel certificates modulo 61. -/
def e61_1646 : Entry := ⟨((-252,261,-840),(180,-840,-315),(-861,-252,180)),0,4,45⟩
/-- Rotation entry 1647 in the panel certificates modulo 61. -/
def e61_1647 : Entry := ⟨((-610,-122,671),(305,-854,122),(-610,-305,-610)),3,6,0⟩
/-- Rotation entry 1648 in the panel certificates modulo 61. -/
def e61_1648 : Entry := ⟨((95,-190,-890),(910,10,95),(10,895,-190)),2,0,27⟩
/-- Rotation entry 1649 in the panel certificates modulo 61. -/
def e61_1649 : Entry := ⟨((-290,70,-865),(370,-815,-190),(785,410,-230)),2,0,58⟩
/-- Rotation entry 1650 in the panel certificates modulo 61. -/
def e61_1650 : Entry := ⟨((-861,180,252),(252,840,261),(180,-315,840)),0,2,41⟩
/-- Rotation entry 1651 in the panel certificates modulo 61. -/
def e61_1651 : Entry := ⟨((-540,-675,300),(165,252,864),(-720,564,-27)),0,6,33⟩
/-- Rotation entry 1652 in the panel certificates modulo 61. -/
def e61_1652 : Entry := ⟨((-360,-315,-780),(540,564,-477),(-645,648,36)),0,6,60⟩
/-- Rotation entry 1653 in the panel certificates modulo 61. -/
def e61_1653 : Entry := ⟨((-610,671,-122),(305,122,-854),(-610,-610,-305)),2,5,0⟩
/-- Rotation entry 1654 in the panel certificates modulo 61. -/
def e61_1654 : Entry := ⟨((95,-890,-190),(910,95,10),(10,-190,895)),3,0,24⟩
/-- Rotation entry 1655 in the panel certificates modulo 61. -/
def e61_1655 : Entry := ⟨((-290,-865,70),(370,-190,-815),(785,-230,410)),3,0,41⟩
/-- Rotation entry 1656 in the panel certificates modulo 61. -/
def e61_1656 : Entry := ⟨((-861,252,180),(252,261,840),(180,840,-315)),0,1,58⟩
/-- Rotation entry 1657 in the panel certificates modulo 61. -/
def e61_1657 : Entry := ⟨((-360,-780,-315),(540,-477,564),(-645,36,648)),0,5,36⟩
/-- Rotation entry 1658 in the panel certificates modulo 61. -/
def e61_1658 : Entry := ⟨((-540,300,-675),(165,864,252),(-720,-27,564)),0,5,50⟩
/-- Rotation entry 1659 in the panel certificates modulo 61. -/
def e61_1659 : Entry := ⟨((-385,830,-10),(-710,-335,-470),(430,190,-785)),1,0,42⟩
/-- Rotation entry 1660 in the panel certificates modulo 61. -/
def e61_1660 : Entry := ⟨((830,-10,-385),(-190,785,-430),(335,470,710)),1,0,45⟩
/-- Rotation entry 1661 in the panel certificates modulo 61. -/
def e61_1661 : Entry := ⟨((890,95,190),(-190,-10,895),(-95,910,-10)),2,0,18⟩
/-- Rotation entry 1662 in the panel certificates modulo 61. -/
def e61_1662 : Entry := ⟨((670,385,-490),(490,-770,65),(385,310,770)),2,0,23⟩
/-- Rotation entry 1663 in the panel certificates modulo 61. -/
def e61_1663 : Entry := ⟨((-175,710,550),(-290,-575,650),(850,-50,335)),2,0,42⟩
/-- Rotation entry 1664 in the panel certificates modulo 61. -/
def e61_1664 : Entry := ⟨((-84,675,612),(-837,-300,216),(360,-540,645)),0,3,20⟩
/-- Rotation entry 1665 in the panel certificates modulo 61. -/
def e61_1665 : Entry := ⟨((300,540,675),(-864,165,252),(-27,720,-564)),0,3,32⟩
/-- Rotation entry 1666 in the panel certificates modulo 61. -/
def e61_1666 : Entry := ⟨((-252,840,261),(180,315,-840),(861,180,252)),0,3,44⟩
/-- Rotation entry 1667 in the panel certificates modulo 61. -/
def e61_1667 : Entry := ⟨((36,645,-648),(780,-360,-315),(477,540,564)),0,3,52⟩
/-- Rotation entry 1668 in the panel certificates modulo 61. -/
def e61_1668 : Entry := ⟨((-180,252,861),(840,-261,252),(315,840,-180)),0,5,52⟩
/-- Rotation entry 1669 in the panel certificates modulo 61. -/
def e61_1669 : Entry := ⟨((0,0,915),(-165,-900,0),(900,-165,0)),0,0,1⟩
/-- Rotation entry 1670 in the panel certificates modulo 61. -/
def e61_1670 : Entry := ⟨((-70,410,-815),(-865,230,190),(290,785,370)),2,0,19⟩
/-- Rotation entry 1671 in the panel certificates modulo 61. -/
def e61_1671 : Entry := ⟨((483,180,756),(-180,-840,315),(756,-315,-408)),0,3,58⟩
/-- Rotation entry 1672 in the panel certificates modulo 61. -/
def e61_1672 : Entry := ⟨((-216,360,813),(888,45,216),(45,840,-360)),0,3,60⟩
/-- Rotation entry 1673 in the panel certificates modulo 61. -/
def e61_1673 : Entry := ⟨((-165,864,252),(540,300,-675),(-720,27,-564)),0,5,47⟩
/-- Rotation entry 1674 in the panel certificates modulo 61. -/
def e61_1674 : Entry := ⟨((-180,756,483),(-840,-315,180),(315,-408,756)),0,5,59⟩
/-- Rotation entry 1675 in the panel certificates modulo 61. -/
def e61_1675 : Entry := ⟨((-192,360,819),(720,-435,360),(531,720,-192)),0,2,2⟩
/-- Rotation entry 1676 in the panel certificates modulo 61. -/
def e61_1676 : Entry := ⟨((0,0,915),(165,-900,0),(-900,-165,0)),0,0,12⟩
/-- Rotation entry 1677 in the panel certificates modulo 61. -/
def e61_1677 : Entry := ⟨((70,410,-815),(865,230,190),(-290,785,370)),3,0,14⟩
/-- Rotation entry 1678 in the panel certificates modulo 61. -/
def e61_1678 : Entry := ⟨((-483,180,756),(180,-840,315),(-756,-315,-408)),0,2,51⟩
/-- Rotation entry 1679 in the panel certificates modulo 61. -/
def e61_1679 : Entry := ⟨((216,360,813),(-888,45,216),(-45,840,-360)),0,2,61⟩
/-- Rotation entry 1680 in the panel certificates modulo 61. -/
def e61_1680 : Entry := ⟨((165,864,252),(-540,300,-675),(720,27,-564)),0,5,50⟩
/-- Rotation entry 1681 in the panel certificates modulo 61. -/
def e61_1681 : Entry := ⟨((180,756,483),(840,-315,180),(-315,-408,756)),0,5,62⟩
/-- Rotation entry 1682 in the panel certificates modulo 61. -/
def e61_1682 : Entry := ⟨((-890,95,190),(190,-10,895),(95,910,-10)),3,0,15⟩
/-- Rotation entry 1683 in the panel certificates modulo 61. -/
def e61_1683 : Entry := ⟨((-670,385,-490),(-490,-770,65),(-385,310,770)),3,0,26⟩
/-- Rotation entry 1684 in the panel certificates modulo 61. -/
def e61_1684 : Entry := ⟨((175,710,550),(290,-575,650),(-850,-50,335)),3,0,43⟩
/-- Rotation entry 1685 in the panel certificates modulo 61. -/
def e61_1685 : Entry := ⟨((-830,-10,-385),(190,785,-430),(-335,470,710)),4,0,40⟩
/-- Rotation entry 1686 in the panel certificates modulo 61. -/
def e61_1686 : Entry := ⟨((385,830,-10),(710,-335,-470),(-430,190,-785)),4,0,43⟩
/-- Rotation entry 1687 in the panel certificates modulo 61. -/
def e61_1687 : Entry := ⟨((84,675,612),(837,-300,216),(-360,-540,645)),0,2,13⟩
/-- Rotation entry 1688 in the panel certificates modulo 61. -/
def e61_1688 : Entry := ⟨((-300,540,675),(864,165,252),(27,720,-564)),0,2,33⟩
/-- Rotation entry 1689 in the panel certificates modulo 61. -/
def e61_1689 : Entry := ⟨((252,840,261),(-180,315,-840),(-861,180,252)),0,2,41⟩
/-- Rotation entry 1690 in the panel certificates modulo 61. -/
def e61_1690 : Entry := ⟨((-36,645,-648),(-780,-360,-315),(-477,540,564)),0,2,57⟩
/-- Rotation entry 1691 in the panel certificates modulo 61. -/
def e61_1691 : Entry := ⟨((180,252,861),(-840,-261,252),(-315,840,-180)),0,5,57⟩
/-- Rotation entry 1692 in the panel certificates modulo 61. -/
def e61_1692 : Entry := ⟨((854,122,-305),(-305,610,-610),(122,671,610)),2,1,0⟩
/-- Rotation entry 1693 in the panel certificates modulo 61. -/
def e61_1693 : Entry := ⟨((671,-122,-610),(-122,854,-305),(610,305,610)),3,1,0⟩
/-- Rotation entry 1694 in the panel certificates modulo 61. -/
def e61_1694 : Entry := ⟨((-854,122,-305),(305,610,-610),(-122,671,610)),3,4,0⟩
/-- Rotation entry 1695 in the panel certificates modulo 61. -/
def e61_1695 : Entry := ⟨((-385,-10,830),(-710,-470,-335),(430,-785,190)),1,0,52⟩
/-- Rotation entry 1696 in the panel certificates modulo 61. -/
def e61_1696 : Entry := ⟨((830,-385,-10),(-190,-430,785),(335,710,470)),1,0,55⟩
/-- Rotation entry 1697 in the panel certificates modulo 61. -/
def e61_1697 : Entry := ⟨((890,190,95),(-190,895,-10),(-95,-10,910)),3,0,20⟩
/-- Rotation entry 1698 in the panel certificates modulo 61. -/
def e61_1698 : Entry := ⟨((670,-490,385),(490,65,-770),(385,770,310)),3,0,21⟩
/-- Rotation entry 1699 in the panel certificates modulo 61. -/
def e61_1699 : Entry := ⟨((-175,550,710),(-290,650,-575),(850,335,-50)),3,0,52⟩
/-- Rotation entry 1700 in the panel certificates modulo 61. -/
def e61_1700 : Entry := ⟨((-84,612,675),(-837,216,-300),(360,645,-540)),0,4,18⟩
/-- Rotation entry 1701 in the panel certificates modulo 61. -/
def e61_1701 : Entry := ⟨((36,-648,645),(780,-315,-360),(477,564,540)),0,4,42⟩
/-- Rotation entry 1702 in the panel certificates modulo 61. -/
def e61_1702 : Entry := ⟨((300,675,540),(-864,252,165),(-27,-564,720)),0,4,47⟩
/-- Rotation entry 1703 in the panel certificates modulo 61. -/
def e61_1703 : Entry := ⟨((-252,261,840),(180,-840,315),(861,252,180)),0,4,51⟩
/-- Rotation entry 1704 in the panel certificates modulo 61. -/
def e61_1704 : Entry := ⟨((360,840,45),(435,-144,-792),(720,-333,456)),0,5,42⟩
/-- Rotation entry 1705 in the panel certificates modulo 61. -/
def e61_1705 : Entry := ⟨((0,915,0),(-165,0,-900),(900,0,-165)),0,0,6⟩
/-- Rotation entry 1706 in the panel certificates modulo 61. -/
def e61_1706 : Entry := ⟨((-70,-815,410),(-865,190,230),(290,370,785)),3,0,16⟩
/-- Rotation entry 1707 in the panel certificates modulo 61. -/
def e61_1707 : Entry := ⟨((-216,813,360),(888,216,45),(45,-360,840)),0,4,36⟩
/-- Rotation entry 1708 in the panel certificates modulo 61. -/
def e61_1708 : Entry := ⟨((-165,252,864),(540,-675,300),(-720,-564,27)),0,6,32⟩
/-- Rotation entry 1709 in the panel certificates modulo 61. -/
def e61_1709 : Entry := ⟨((-180,483,756),(-840,180,-315),(315,756,-408)),0,6,38⟩
/-- Rotation entry 1710 in the panel certificates modulo 61. -/
def e61_1710 : Entry := ⟨((-192,819,360),(720,360,-435),(531,-192,720)),0,1,4⟩
/-- Rotation entry 1711 in the panel certificates modulo 61. -/
def e61_1711 : Entry := ⟨((0,915,0),(165,0,-900),(-900,0,-165)),0,0,7⟩
/-- Rotation entry 1712 in the panel certificates modulo 61. -/
def e61_1712 : Entry := ⟨((70,-815,410),(865,190,230),(-290,370,785)),2,0,17⟩
/-- Rotation entry 1713 in the panel certificates modulo 61. -/
def e61_1713 : Entry := ⟨((216,813,360),(-888,216,45),(-45,-360,840)),0,1,37⟩
/-- Rotation entry 1714 in the panel certificates modulo 61. -/
def e61_1714 : Entry := ⟨((165,252,864),(-540,-675,300),(720,-564,27)),0,6,33⟩
/-- Rotation entry 1715 in the panel certificates modulo 61. -/
def e61_1715 : Entry := ⟨((180,483,756),(840,180,-315),(-315,756,-408)),0,6,35⟩
/-- Rotation entry 1716 in the panel certificates modulo 61. -/
def e61_1716 : Entry := ⟨((-890,190,95),(190,895,-10),(95,-10,910)),2,0,13⟩
/-- Rotation entry 1717 in the panel certificates modulo 61. -/
def e61_1717 : Entry := ⟨((-670,-490,385),(-490,65,-770),(-385,770,310)),2,0,28⟩
/-- Rotation entry 1718 in the panel certificates modulo 61. -/
def e61_1718 : Entry := ⟨((175,550,710),(290,650,-575),(-850,335,-50)),2,0,57⟩
/-- Rotation entry 1719 in the panel certificates modulo 61. -/
def e61_1719 : Entry := ⟨((-830,-385,-10),(190,-430,785),(-335,710,470)),4,0,54⟩
/-- Rotation entry 1720 in the panel certificates modulo 61. -/
def e61_1720 : Entry := ⟨((385,-10,830),(710,-470,-335),(-430,-785,190)),4,0,57⟩
/-- Rotation entry 1721 in the panel certificates modulo 61. -/
def e61_1721 : Entry := ⟨((84,612,675),(837,216,-300),(-360,645,-540)),0,1,15⟩
/-- Rotation entry 1722 in the panel certificates modulo 61. -/
def e61_1722 : Entry := ⟨((-36,-648,645),(-780,-315,-360),(-477,564,540)),0,1,43⟩
/-- Rotation entry 1723 in the panel certificates modulo 61. -/
def e61_1723 : Entry := ⟨((-300,675,540),(864,252,165),(27,-564,720)),0,1,50⟩
/-- Rotation entry 1724 in the panel certificates modulo 61. -/
def e61_1724 : Entry := ⟨((252,261,840),(-180,-840,315),(-861,252,180)),0,1,58⟩
/-- Rotation entry 1725 in the panel certificates modulo 61. -/
def e61_1725 : Entry := ⟨((-360,840,45),(-435,-144,-792),(-720,-333,456)),0,5,43⟩
/-- Rotation entry 1726 in the panel certificates modulo 61. -/
def e61_1726 : Entry := ⟨((854,-305,122),(-305,-610,610),(122,610,671)),3,2,0⟩
/-- Rotation entry 1727 in the panel certificates modulo 61. -/
def e61_1727 : Entry := ⟨((-854,-305,122),(305,-610,610),(-122,610,671)),2,3,0⟩
/-- Rotation entry 1728 in the panel certificates modulo 61. -/
def e61_1728 : Entry := ⟨((-671,-610,-122),(122,-305,854),(-610,610,305)),3,3,0⟩
/-- Rotation entry 1729 in the panel certificates modulo 61. -/
def e61_1729 : Entry := ⟨((915,0,0),(0,0,-915),(0,-915,0)),0,0,0⟩
/-- Rotation entry 1730 in the panel certificates modulo 61. -/
def e61_1730 : Entry := ⟨((610,610,-305),(305,-610,-610),(610,-305,610)),1,0,0⟩
/-- Rotation entry 1731 in the panel certificates modulo 61. -/
def e61_1731 : Entry := ⟨((305,-610,610),(-610,305,610),(610,610,305)),2,0,0⟩
/-- Rotation entry 1732 in the panel certificates modulo 61. -/
def e61_1732 : Entry := ⟨((732,-549,0),(0,0,915),(-549,-732,0)),0,1,0⟩
/-- Rotation entry 1733 in the panel certificates modulo 61. -/
def e61_1733 : Entry := ⟨((549,0,732),(0,915,0),(732,0,-549)),0,2,0⟩
/-- Rotation entry 1734 in the panel certificates modulo 61. -/
def e61_1734 : Entry := ⟨((732,0,549),(-549,0,732),(0,-915,0)),0,3,0⟩
/-- Rotation entry 1735 in the panel certificates modulo 61. -/
def e61_1735 : Entry := ⟨((549,-732,0),(-732,-549,0),(0,0,915)),0,4,0⟩
/-- Rotation entry 1736 in the panel certificates modulo 61. -/
def e61_1736 : Entry := ⟨((0,-549,-732),(0,732,-549),(915,0,0)),0,5,0⟩
/-- Rotation entry 1737 in the panel certificates modulo 61. -/
def e61_1737 : Entry := ⟨((610,-610,305),(-305,122,854),(610,671,122)),4,6,0⟩
/-- Rotation entry 1738 in the panel certificates modulo 61. -/
def e61_1738 : Entry := ⟨((900,-165,0),(165,900,0),(0,0,915)),0,0,1⟩
/-- Rotation entry 1739 in the panel certificates modulo 61. -/
def e61_1739 : Entry := ⟨((165,540,-720),(-540,645,360),(720,360,435)),0,0,5⟩
/-- Rotation entry 1740 in the panel certificates modulo 61. -/
def e61_1740 : Entry := ⟨((540,645,360),(-720,360,435),(-165,540,-720)),0,0,8⟩
/-- Rotation entry 1741 in the panel certificates modulo 61. -/
def e61_1741 : Entry := ⟨((165,-540,-720),(540,645,-360),(720,-360,435)),0,0,9⟩
/-- Rotation entry 1742 in the panel certificates modulo 61. -/
def e61_1742 : Entry := ⟨((720,435,-360),(-540,360,-645),(-165,720,540)),0,0,11⟩
/-- Rotation entry 1743 in the panel certificates modulo 61. -/
def e61_1743 : Entry := ⟨((900,165,0),(-165,900,0),(0,0,915)),0,0,12⟩
/-- Rotation entry 1744 in the panel certificates modulo 61. -/
def e61_1744 : Entry := ⟨((720,165,540),(-360,-540,645),(435,-720,-360)),0,0,13⟩
/-- Rotation entry 1745 in the panel certificates modulo 61. -/
def e61_1745 : Entry := ⟨((435,-720,360),(-720,-165,540),(-360,-540,-645)),0,0,14⟩
/-- Rotation entry 1746 in the panel certificates modulo 61. -/
def e61_1746 : Entry := ⟨((435,-360,-720),(-360,645,-540),(-720,-540,-165)),0,0,15⟩
/-- Rotation entry 1747 in the panel certificates modulo 61. -/
def e61_1747 : Entry := ⟨((360,-645,-540),(-720,-540,165),(435,-360,720)),0,0,16⟩
/-- Rotation entry 1748 in the panel certificates modulo 61. -/
def e61_1748 : Entry := ⟨((360,645,-540),(435,360,720),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 1749 in the panel certificates modulo 61. -/
def e61_1749 : Entry := ⟨((360,-540,-645),(-435,-720,360),(-720,165,-540)),0,0,19⟩
/-- Rotation entry 1750 in the panel certificates modulo 61. -/
def e61_1750 : Entry := ⟨((435,720,360),(360,-540,645),(720,-165,-540)),0,0,20⟩
/-- Rotation entry 1751 in the panel certificates modulo 61. -/
def e61_1751 : Entry := ⟨((540,165,-720),(-360,-720,-435),(645,-540,360)),0,0,22⟩
/-- Rotation entry 1752 in the panel certificates modulo 61. -/
def e61_1752 : Entry := ⟨((360,-435,720),(-540,-720,-165),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 1753 in the panel certificates modulo 61. -/
def e61_1753 : Entry := ⟨((540,720,-165),(-645,360,-540),(-360,435,720)),0,0,24⟩
/-- Rotation entry 1754 in the panel certificates modulo 61. -/
def e61_1754 : Entry := ⟨((540,-720,165),(-645,-360,540),(360,435,720)),0,0,25⟩
/-- Rotation entry 1755 in the panel certificates modulo 61. -/
def e61_1755 : Entry := ⟨((645,360,540),(-360,-435,720),(-540,720,165)),0,0,26⟩
/-- Rotation entry 1756 in the panel certificates modulo 61. -/
def e61_1756 : Entry := ⟨((645,540,360),(-540,165,720),(360,-720,435)),0,0,28⟩
/-- Rotation entry 1757 in the panel certificates modulo 61. -/
def e61_1757 : Entry := ⟨((915,0,0),(0,165,900),(0,900,-165)),0,0,29⟩
/-- Rotation entry 1758 in the panel certificates modulo 61. -/
def e61_1758 : Entry := ⟨((915,0,0),(0,-165,900),(0,900,165)),0,0,30⟩
/-- Rotation entry 1759 in the panel certificates modulo 61. -/
def e61_1759 : Entry := ⟨((540,-300,-675),(-675,-540,-300),(300,-675,540)),0,0,31⟩
/-- Rotation entry 1760 in the panel certificates modulo 61. -/
def e61_1760 : Entry := ⟨((675,-300,540),(-540,-675,300),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 1761 in the panel certificates modulo 61. -/
def e61_1761 : Entry := ⟨((675,-540,-300),(-300,-675,540),(-540,-300,-675)),0,0,34⟩
/-- Rotation entry 1762 in the panel certificates modulo 61. -/
def e61_1762 : Entry := ⟨((840,180,-315),(-360,315,-780),(-45,840,360)),0,0,35⟩
/-- Rotation entry 1763 in the panel certificates modulo 61. -/
def e61_1763 : Entry := ⟨((360,-780,-315),(45,360,-840),(840,315,180)),0,0,37⟩
/-- Rotation entry 1764 in the panel certificates modulo 61. -/
def e61_1764 : Entry := ⟨((840,-180,315),(-45,-840,-360),(-360,-315,780)),0,0,38⟩
/-- Rotation entry 1765 in the panel certificates modulo 61. -/
def e61_1765 : Entry := ⟨((315,-840,-180),(-360,45,-840),(780,360,-315)),0,0,39⟩
/-- Rotation entry 1766 in the panel certificates modulo 61. -/
def e61_1766 : Entry := ⟨((840,-45,-360),(-315,360,-780),(-180,-840,-315)),0,0,40⟩
/-- Rotation entry 1767 in the panel certificates modulo 61. -/
def e61_1767 : Entry := ⟨((315,-780,-360),(180,-315,840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 1768 in the panel certificates modulo 61. -/
def e61_1768 : Entry := ⟨((360,840,45),(-315,180,-840),(780,-315,-360)),0,0,42⟩
/-- Rotation entry 1769 in the panel certificates modulo 61. -/
def e61_1769 : Entry := ⟨((780,315,360),(-360,840,45),(315,180,-840)),0,0,43⟩
/-- Rotation entry 1770 in the panel certificates modulo 61. -/
def e61_1770 : Entry := ⟨((360,45,-840),(-780,360,-315),(315,840,180)),0,0,46⟩
/-- Rotation entry 1771 in the panel certificates modulo 61. -/
def e61_1771 : Entry := ⟨((540,675,300),(-675,300,540),(-300,540,-675)),0,0,49⟩
/-- Rotation entry 1772 in the panel certificates modulo 61. -/
def e61_1772 : Entry := ⟨((675,540,-300),(-540,300,-675),(-300,675,540)),0,0,50⟩
/-- Rotation entry 1773 in the panel certificates modulo 61. -/
def e61_1773 : Entry := ⟨((840,45,-360),(-180,840,-315),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 1774 in the panel certificates modulo 61. -/
def e61_1774 : Entry := ⟨((780,315,-360),(-315,-180,-840),(360,-840,45)),0,0,53⟩
/-- Rotation entry 1775 in the panel certificates modulo 61. -/
def e61_1775 : Entry := ⟨((315,780,-360),(-180,-315,-840),(840,-360,-45)),0,0,54⟩
/-- Rotation entry 1776 in the panel certificates modulo 61. -/
def e61_1776 : Entry := ⟨((840,360,45),(-315,780,-360),(180,-315,-840)),0,0,55⟩
/-- Rotation entry 1777 in the panel certificates modulo 61. -/
def e61_1777 : Entry := ⟨((780,-315,360),(-360,-840,45),(-315,180,840)),0,0,56⟩
/-- Rotation entry 1778 in the panel certificates modulo 61. -/
def e61_1778 : Entry := ⟨((315,-840,180),(-780,-360,-315),(360,-45,-840)),0,0,57⟩
/-- Rotation entry 1779 in the panel certificates modulo 61. -/
def e61_1779 : Entry := ⟨((315,-360,-780),(-840,45,-360),(180,840,-315)),0,0,58⟩
/-- Rotation entry 1780 in the panel certificates modulo 61. -/
def e61_1780 : Entry := ⟨((840,-180,-315),(-360,-315,-780),(45,840,-360)),0,0,60⟩
/-- Rotation entry 1781 in the panel certificates modulo 61. -/
def e61_1781 : Entry := ⟨((410,70,815),(230,865,-190),(785,-290,-370)),3,0,2⟩
/-- Rotation entry 1782 in the panel certificates modulo 61. -/
def e61_1782 : Entry := ⟨((490,305,-710),(-410,-610,-545),(655,-610,190)),3,0,6⟩
/-- Rotation entry 1783 in the panel certificates modulo 61. -/
def e61_1783 : Entry := ⟨((710,-305,-490),(190,-610,655),(-545,-610,-410)),3,0,7⟩
/-- Rotation entry 1784 in the panel certificates modulo 61. -/
def e61_1784 : Entry := ⟨((710,-575,50),(-175,-290,-850),(-550,-650,335)),3,0,10⟩
/-- Rotation entry 1785 in the panel certificates modulo 61. -/
def e61_1785 : Entry := ⟨((650,-335,-550),(290,850,-175),(-575,50,-710)),3,0,17⟩
/-- Rotation entry 1786 in the panel certificates modulo 61. -/
def e61_1786 : Entry := ⟨((670,-490,385),(-490,-65,770),(385,770,310)),3,0,21⟩
/-- Rotation entry 1787 in the panel certificates modulo 61. -/
def e61_1787 : Entry := ⟨((850,-175,-290),(-50,710,-575),(-335,-550,-650)),3,0,27⟩
/-- Rotation entry 1788 in the panel certificates modulo 61. -/
def e61_1788 : Entry := ⟨((785,10,470),(190,830,-335),(430,-385,-710)),3,0,32⟩
/-- Rotation entry 1789 in the panel certificates modulo 61. -/
def e61_1789 : Entry := ⟨((910,-70,-65),(-65,-910,70),(70,65,910)),3,0,48⟩
/-- Rotation entry 1790 in the panel certificates modulo 61. -/
def e61_1790 : Entry := ⟨((175,-550,-710),(-290,650,-575),(850,335,-50)),3,0,52⟩
/-- Rotation entry 1791 in the panel certificates modulo 61. -/
def e61_1791 : Entry := ⟨((710,190,545),(-305,-610,610),(490,-655,-410)),3,0,59⟩
/-- Rotation entry 1792 in the panel certificates modulo 61. -/
def e61_1792 : Entry := ⟨((470,-335,710),(-785,-190,430),(-10,-830,-385)),3,0,61⟩
/-- Rotation entry 1793 in the panel certificates modulo 61. -/
def e61_1793 : Entry := ⟨((815,190,-370),(-70,865,290),(410,-230,785)),3,0,62⟩
/-- Rotation entry 1794 in the panel certificates modulo 61. -/
def e61_1794 : Entry := ⟨((675,84,-612),(-300,837,-216),(-540,-360,-645)),0,6,3⟩
/-- Rotation entry 1795 in the panel certificates modulo 61. -/
def e61_1795 : Entry := ⟨((675,612,84),(-540,645,-360),(300,-216,-837)),0,6,4⟩
/-- Rotation entry 1796 in the panel certificates modulo 61. -/
def e61_1796 : Entry := ⟨((840,-315,-180),(-180,-756,483),(-315,-408,-756)),0,6,36⟩
/-- Rotation entry 1797 in the panel certificates modulo 61. -/
def e61_1797 : Entry := ⟨((360,-468,699),(-315,-780,-360),(780,-99,-468)),0,6,44⟩
/-- Rotation entry 1798 in the panel certificates modulo 61. -/
def e61_1798 : Entry := ⟨((315,360,-780),(360,699,468),(780,-468,99)),0,6,45⟩
/-- Rotation entry 1799 in the panel certificates modulo 61. -/
def e61_1799 : Entry := ⟨((0,-915,0),(-915,0,0),(0,0,-915)),0,0,0⟩
/-- Rotation entry 1800 in the panel certificates modulo 61. -/
def e61_1800 : Entry := ⟨((610,610,-305),(-305,610,610),(610,-305,610)),1,0,0⟩
/-- Rotation entry 1801 in the panel certificates modulo 61. -/
def e61_1801 : Entry := ⟨((305,854,-122),(-610,305,610),(610,-122,671)),2,6,0⟩
/-- Rotation entry 1802 in the panel certificates modulo 61. -/
def e61_1802 : Entry := ⟨((610,122,-671),(305,-854,122),(-610,-305,-610)),3,6,0⟩
/-- Rotation entry 1803 in the panel certificates modulo 61. -/
def e61_1803 : Entry := ⟨((0,549,-732),(-915,0,0),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 1804 in the panel certificates modulo 61. -/
def e61_1804 : Entry := ⟨((-165,-720,-540),(-720,435,-360),(540,360,-645)),0,0,2⟩
/-- Rotation entry 1805 in the panel certificates modulo 61. -/
def e61_1805 : Entry := ⟨((900,0,165),(0,-915,0),(165,0,-900)),0,0,7⟩
/-- Rotation entry 1806 in the panel certificates modulo 61. -/
def e61_1806 : Entry := ⟨((720,-360,-435),(165,-540,720),(-540,-645,-360)),0,0,8⟩
/-- Rotation entry 1807 in the panel certificates modulo 61. -/
def e61_1807 : Entry := ⟨((645,-540,-360),(540,165,720),(-360,-720,435)),0,0,21⟩
/-- Rotation entry 1808 in the panel certificates modulo 61. -/
def e61_1808 : Entry := ⟨((675,300,-540),(300,540,675),(-540,675,-300)),0,0,32⟩
/-- Rotation entry 1809 in the panel certificates modulo 61. -/
def e61_1809 : Entry := ⟨((-315,-780,-360),(-180,-315,840),(840,-360,45)),0,0,44⟩
/-- Rotation entry 1810 in the panel certificates modulo 61. -/
def e61_1810 : Entry := ⟨((540,675,300),(300,-540,675),(675,-300,-540)),0,0,49⟩
/-- Rotation entry 1811 in the panel certificates modulo 61. -/
def e61_1811 : Entry := ⟨((180,-315,-840),(-840,-360,-45),(-315,780,-360)),0,0,55⟩
/-- Rotation entry 1812 in the panel certificates modulo 61. -/
def e61_1812 : Entry := ⟨((-45,-360,-840),(360,-780,315),(840,315,-180)),0,0,59⟩
/-- Rotation entry 1813 in the panel certificates modulo 61. -/
def e61_1813 : Entry := ⟨((-360,-315,-780),(-45,-840,360),(840,-180,-315)),0,0,60⟩
/-- Rotation entry 1814 in the panel certificates modulo 61. -/
def e61_1814 : Entry := ⟨((360,780,-315),(-840,315,-180),(45,-360,-840)),0,0,62⟩
/-- Rotation entry 1815 in the panel certificates modulo 61. -/
def e61_1815 : Entry := ⟨((50,-335,-850),(710,550,-175),(575,-650,290)),3,0,45⟩
/-- Rotation entry 1816 in the panel certificates modulo 61. -/
def e61_1816 : Entry := ⟨((915,0,0),(0,-732,-549),(0,549,-732)),0,6,0⟩
/-- Rotation entry 1817 in the panel certificates modulo 61. -/
def e61_1817 : Entry := ⟨((122,-610,-671),(-854,-305,122),(305,-610,610)),2,3,0⟩
/-- Rotation entry 1818 in the panel certificates modulo 61. -/
def e61_1818 : Entry := ⟨((671,610,122),(122,-305,854),(-610,610,305)),3,3,0⟩
/-- Rotation entry 1819 in the panel certificates modulo 61. -/
def e61_1819 : Entry := ⟨((720,360,-435),(540,-645,360),(165,540,720)),0,0,4⟩
/-- Rotation entry 1820 in the panel certificates modulo 61. -/
def e61_1820 : Entry := ⟨((900,0,-165),(0,-915,0),(-165,0,-900)),0,0,6⟩
/-- Rotation entry 1821 in the panel certificates modulo 61. -/
def e61_1821 : Entry := ⟨((540,645,-360),(-165,540,720),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 1822 in the panel certificates modulo 61. -/
def e61_1822 : Entry := ⟨((360,435,-720),(645,360,540),(540,-720,-165)),0,0,26⟩
/-- Rotation entry 1823 in the panel certificates modulo 61. -/
def e61_1823 : Entry := ⟨((-45,-840,-360),(840,-180,315),(360,315,-780)),0,0,38⟩
/-- Rotation entry 1824 in the panel certificates modulo 61. -/
def e61_1824 : Entry := ⟨((180,840,315),(315,-360,780),(840,-45,-360)),0,0,40⟩
/-- Rotation entry 1825 in the panel certificates modulo 61. -/
def e61_1825 : Entry := ⟨((675,540,-300),(540,-300,675),(-300,675,540)),0,0,50⟩
/-- Rotation entry 1826 in the panel certificates modulo 61. -/
def e61_1826 : Entry := ⟨((785,-290,370),(230,865,190),(410,70,-815)),4,0,3⟩
/-- Rotation entry 1827 in the panel certificates modulo 61. -/
def e61_1827 : Entry := ⟨((770,490,-65),(-385,670,490),(-310,385,-770)),4,0,17⟩
/-- Rotation entry 1828 in the panel certificates modulo 61. -/
def e61_1828 : Entry := ⟨((910,95,-10),(-95,890,-190),(-10,190,895)),4,0,23⟩
/-- Rotation entry 1829 in the panel certificates modulo 61. -/
def e61_1829 : Entry := ⟨((815,-410,70),(-190,-230,865),(-370,-785,-290)),4,0,27⟩
/-- Rotation entry 1830 in the panel certificates modulo 61. -/
def e61_1830 : Entry := ⟨((335,550,-650),(50,-710,-575),(850,-175,290)),4,0,28⟩
/-- Rotation entry 1831 in the panel certificates modulo 61. -/
def e61_1831 : Entry := ⟨((410,-230,-785),(-70,865,-290),(815,190,370)),4,0,36⟩
/-- Rotation entry 1832 in the panel certificates modulo 61. -/
def e61_1832 : Entry := ⟨((575,-290,-650),(50,850,-335),(-710,-175,-550)),4,0,44⟩
/-- Rotation entry 1833 in the panel certificates modulo 61. -/
def e61_1833 : Entry := ⟨((785,-410,-230),(-370,-815,190),(290,70,865)),4,0,45⟩
/-- Rotation entry 1834 in the panel certificates modulo 61. -/
def e61_1834 : Entry := ⟨((290,-575,-650),(-175,-710,550),(-850,-50,-335)),4,0,53⟩
/-- Rotation entry 1835 in the panel certificates modulo 61. -/
def e61_1835 : Entry := ⟨((230,-785,-410),(190,-370,815),(865,290,-70)),4,0,56⟩
/-- Rotation entry 1836 in the panel certificates modulo 61. -/
def e61_1836 : Entry := ⟨((490,410,-655),(-305,-610,-610),(-710,545,-190)),4,0,61⟩
/-- Rotation entry 1837 in the panel certificates modulo 61. -/
def e61_1837 : Entry := ⟨((540,-360,-645),(-564,315,-648),(-477,-780,36)),0,3,10⟩
/-- Rotation entry 1838 in the panel certificates modulo 61. -/
def e61_1838 : Entry := ⟨((837,-300,-216),(360,540,645),(-84,-675,612)),0,3,14⟩
/-- Rotation entry 1839 in the panel certificates modulo 61. -/
def e61_1839 : Entry := ⟨((675,-540,300),(-84,360,837),(612,645,-216)),0,3,47⟩
/-- Rotation entry 1840 in the panel certificates modulo 61. -/
def e61_1840 : Entry := ⟨((300,540,-675),(216,645,612),(837,-360,84)),0,3,48⟩
/-- Rotation entry 1841 in the panel certificates modulo 61. -/
def e61_1841 : Entry := ⟨((602,670,-161),(-655,490,-410),(-214,385,802)),4,3,52⟩
/-- Rotation entry 1842 in the panel certificates modulo 61. -/
def e61_1842 : Entry := ⟨((610,-305,-610),(610,610,305),(305,-610,610)),2,0,0⟩
/-- Rotation entry 1843 in the panel certificates modulo 61. -/
def e61_1843 : Entry := ⟨((-732,0,-549),(0,-915,0),(549,0,-732)),0,3,0⟩
/-- Rotation entry 1844 in the panel certificates modulo 61. -/
def e61_1844 : Entry := ⟨((305,610,-610),(610,-610,-305),(610,305,610)),3,0,0⟩
/-- Rotation entry 1845 in the panel certificates modulo 61. -/
def e61_1845 : Entry := ⟨((732,-549,0),(0,0,915),(549,732,0)),0,1,0⟩
/-- Rotation entry 1846 in the panel certificates modulo 61. -/
def e61_1846 : Entry := ⟨((0,915,0),(-732,0,549),(549,0,732)),0,2,0⟩
/-- Rotation entry 1847 in the panel certificates modulo 61. -/
def e61_1847 : Entry := ⟨((0,0,-915),(-549,732,0),(732,549,0)),0,4,0⟩
/-- Rotation entry 1848 in the panel certificates modulo 61. -/
def e61_1848 : Entry := ⟨((610,-122,-671),(-610,305,-610),(305,854,122)),1,5,0⟩
/-- Rotation entry 1849 in the panel certificates modulo 61. -/
def e61_1849 : Entry := ⟨((610,610,305),(-610,671,-122),(305,122,-854)),2,5,0⟩
/-- Rotation entry 1850 in the panel certificates modulo 61. -/
def e61_1850 : Entry := ⟨((610,305,-610),(-610,-122,-671),(-305,854,122)),4,5,0⟩
/-- Rotation entry 1851 in the panel certificates modulo 61. -/
def e61_1851 : Entry := ⟨((305,610,610),(-122,-610,671),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 1852 in the panel certificates modulo 61. -/
def e61_1852 : Entry := ⟨((0,0,-915),(-900,165,0),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 1853 in the panel certificates modulo 61. -/
def e61_1853 : Entry := ⟨((165,720,-540),(-540,-360,-645),(-720,435,360)),0,0,3⟩
/-- Rotation entry 1854 in the panel certificates modulo 61. -/
def e61_1854 : Entry := ⟨((720,360,-435),(540,-645,360),(-165,-540,-720)),0,0,4⟩
/-- Rotation entry 1855 in the panel certificates modulo 61. -/
def e61_1855 : Entry := ⟨((720,540,165),(360,-645,540),(435,-360,-720)),0,0,15⟩
/-- Rotation entry 1856 in the panel certificates modulo 61. -/
def e61_1856 : Entry := ⟨((540,720,165),(360,-435,720),(-645,360,540)),0,0,23⟩
/-- Rotation entry 1857 in the panel certificates modulo 61. -/
def e61_1857 : Entry := ⟨((-540,165,-720),(-360,720,435),(645,540,-360)),0,0,27⟩
/-- Rotation entry 1858 in the panel certificates modulo 61. -/
def e61_1858 : Entry := ⟨((-45,840,360),(-360,315,-780),(840,180,-315)),0,0,35⟩
/-- Rotation entry 1859 in the panel certificates modulo 61. -/
def e61_1859 : Entry := ⟨((360,780,315),(-840,315,180),(-45,360,-840)),0,0,36⟩
/-- Rotation entry 1860 in the panel certificates modulo 61. -/
def e61_1860 : Entry := ⟨((-360,840,-45),(315,180,840),(780,315,-360)),0,0,53⟩
/-- Rotation entry 1861 in the panel certificates modulo 61. -/
def e61_1861 : Entry := ⟨((360,-45,-840),(315,-840,180),(780,360,315)),0,0,57⟩
/-- Rotation entry 1862 in the panel certificates modulo 61. -/
def e61_1862 : Entry := ⟨((10,-95,-910),(-895,-190,10),(190,-890,95)),2,0,2⟩
/-- Rotation entry 1863 in the panel certificates modulo 61. -/
def e61_1863 : Entry := ⟨((65,770,490),(-770,310,-385),(490,385,-670)),2,0,10⟩
/-- Rotation entry 1864 in the panel certificates modulo 61. -/
def e61_1864 : Entry := ⟨((815,410,70),(370,-785,290),(190,-230,-865)),2,0,21⟩
/-- Rotation entry 1865 in the panel certificates modulo 61. -/
def e61_1865 : Entry := ⟨((-370,290,-785),(-190,-865,-230),(815,-70,-410)),2,0,26⟩
/-- Rotation entry 1866 in the panel certificates modulo 61. -/
def e61_1866 : Entry := ⟨((490,-410,-655),(305,-610,610),(710,545,190)),2,0,38⟩
/-- Rotation entry 1867 in the panel certificates modulo 61. -/
def e61_1867 : Entry := ⟨((610,-305,-610),(-545,-710,-190),(-410,490,-655)),2,0,45⟩
/-- Rotation entry 1868 in the panel certificates modulo 61. -/
def e61_1868 : Entry := ⟨((785,470,10),(-430,710,385),(-190,335,-830)),2,0,47⟩
/-- Rotation entry 1869 in the panel certificates modulo 61. -/
def e61_1869 : Entry := ⟨((230,410,-785),(-190,815,370),(-865,-70,-290)),2,0,52⟩
/-- Rotation entry 1870 in the panel certificates modulo 61. -/
def e61_1870 : Entry := ⟨((-385,830,10),(-430,-190,-785),(710,335,-470)),2,0,56⟩
/-- Rotation entry 1871 in the panel certificates modulo 61. -/
def e61_1871 : Entry := ⟨((720,-540,165),(27,300,864),(564,675,-252)),0,3,17⟩
/-- Rotation entry 1872 in the panel certificates modulo 61. -/
def e61_1872 : Entry := ⟨((837,360,84),(-300,540,675),(216,-645,612)),0,3,33⟩
/-- Rotation entry 1873 in the panel certificates modulo 61. -/
def e61_1873 : Entry := ⟨((840,315,180),(-261,840,-252),(-252,180,861)),0,3,37⟩
/-- Rotation entry 1874 in the panel certificates modulo 61. -/
def e61_1874 : Entry := ⟨((861,180,252),(-180,-315,840),(252,-840,-261)),0,3,44⟩
/-- Rotation entry 1875 in the panel certificates modulo 61. -/
def e61_1875 : Entry := ⟨((648,-645,36),(315,360,780),(564,540,-477)),0,3,51⟩
/-- Rotation entry 1876 in the panel certificates modulo 61. -/
def e61_1876 : Entry := ⟨((699,-360,468),(-360,315,780),(468,780,-99)),0,3,61⟩
/-- Rotation entry 1877 in the panel certificates modulo 61. -/
def e61_1877 : Entry := ⟨((122,610,-671),(305,610,610),(-854,305,122)),4,3,0⟩
/-- Rotation entry 1878 in the panel certificates modulo 61. -/
def e61_1878 : Entry := ⟨((671,-610,-122),(-610,-610,-305),(122,305,-854)),2,2,0⟩
/-- Rotation entry 1879 in the panel certificates modulo 61. -/
def e61_1879 : Entry := ⟨((671,610,-122),(-122,305,854),(-610,610,-305)),4,2,0⟩
/-- Rotation entry 1880 in the panel certificates modulo 61. -/
def e61_1880 : Entry := ⟨((165,900,0),(900,-165,0),(0,0,-915)),0,0,1⟩
/-- Rotation entry 1881 in the panel certificates modulo 61. -/
def e61_1881 : Entry := ⟨((-165,720,-540),(-540,360,645),(-720,-435,-360)),0,0,10⟩
/-- Rotation entry 1882 in the panel certificates modulo 61. -/
def e61_1882 : Entry := ⟨((-540,720,-165),(360,435,720),(645,360,-540)),0,0,25⟩
/-- Rotation entry 1883 in the panel certificates modulo 61. -/
def e61_1883 : Entry := ⟨((815,-70,-410),(190,865,230),(370,-290,785)),2,0,26⟩
/-- Rotation entry 1884 in the panel certificates modulo 61. -/
def e61_1884 : Entry := ⟨((410,785,-230),(-815,370,-190),(70,-290,-865)),2,0,35⟩
/-- Rotation entry 1885 in the panel certificates modulo 61. -/
def e61_1885 : Entry := ⟨((785,470,10),(430,-710,-385),(-190,335,-830)),2,0,47⟩
/-- Rotation entry 1886 in the panel certificates modulo 61. -/
def e61_1886 : Entry := ⟨((335,-190,-830),(710,-430,385),(-470,-785,-10)),2,0,48⟩
/-- Rotation entry 1887 in the panel certificates modulo 61. -/
def e61_1887 : Entry := ⟨((865,230,190),(-290,785,370),(70,410,-815)),3,0,14⟩
/-- Rotation entry 1888 in the panel certificates modulo 61. -/
def e61_1888 : Entry := ⟨((10,470,-785),(-385,-710,-430),(830,-335,-190)),3,0,33⟩
/-- Rotation entry 1889 in the panel certificates modulo 61. -/
def e61_1889 : Entry := ⟨((305,610,-610),(-710,545,190),(-490,-410,-655)),3,0,35⟩
/-- Rotation entry 1890 in the panel certificates modulo 61. -/
def e61_1890 : Entry := ⟨((550,-175,-710),(650,-290,575),(335,850,50)),3,0,37⟩
/-- Rotation entry 1891 in the panel certificates modulo 61. -/
def e61_1891 : Entry := ⟨((815,370,-190),(410,-785,230),(-70,-290,-865)),3,0,38⟩
/-- Rotation entry 1892 in the panel certificates modulo 61. -/
def e61_1892 : Entry := ⟨((710,550,-175),(575,-650,290),(-50,335,850)),3,0,45⟩
/-- Rotation entry 1893 in the panel certificates modulo 61. -/
def e61_1893 : Entry := ⟨((190,545,-710),(655,410,490),(610,-610,-305)),3,0,56⟩
/-- Rotation entry 1894 in the panel certificates modulo 61. -/
def e61_1894 : Entry := ⟨((-540,-165,-720),(99,-900,132),(732,0,-549)),0,2,21⟩
/-- Rotation entry 1895 in the panel certificates modulo 61. -/
def e61_1895 : Entry := ⟨((360,435,-720),(192,720,531),(-819,360,-192)),0,2,26⟩
/-- Rotation entry 1896 in the panel certificates modulo 61. -/
def e61_1896 : Entry := ⟨((840,-360,45),(144,435,792),(333,720,-456)),0,2,44⟩
/-- Rotation entry 1897 in the panel certificates modulo 61. -/
def e61_1897 : Entry := ⟨((252,-165,-864),(-675,540,-300),(564,720,27)),0,2,47⟩
/-- Rotation entry 1898 in the panel certificates modulo 61. -/
def e61_1898 : Entry := ⟨((483,-180,-756),(180,-840,315),(756,315,408)),0,2,51⟩
/-- Rotation entry 1899 in the panel certificates modulo 61. -/
def e61_1899 : Entry := ⟨((-45,840,-360),(216,360,813),(888,-45,-216)),0,2,61⟩
/-- Rotation entry 1900 in the panel certificates modulo 61. -/
def e61_1900 : Entry := ⟨((-27,-300,-864),(-564,-675,252),(-720,540,-165)),0,3,17⟩
/-- Rotation entry 1901 in the panel certificates modulo 61. -/
def e61_1901 : Entry := ⟨((-385,-310,-770),(-794,385,242),(242,770,-431)),2,3,23⟩
/-- Rotation entry 1902 in the panel certificates modulo 61. -/
def e61_1902 : Entry := ⟨((577,650,286),(-650,335,550),(-286,550,-673)),3,2,17⟩
/-- Rotation entry 1903 in the panel certificates modulo 61. -/
def e61_1903 : Entry := ⟨((190,890,95),(-895,190,10),(10,95,-910)),4,0,10⟩
/-- Rotation entry 1904 in the panel certificates modulo 61. -/
def e61_1904 : Entry := ⟨((490,770,65),(-670,385,490),(385,-310,770)),4,0,25⟩
/-- Rotation entry 1905 in the panel certificates modulo 61. -/
def e61_1905 : Entry := ⟨((575,-650,-290),(-710,-550,-175),(-50,335,-850)),4,0,51⟩
/-- Rotation entry 1906 in the panel certificates modulo 61. -/
def e61_1906 : Entry := ⟨((175,710,-550),(290,-575,-650),(850,50,335)),4,0,53⟩
/-- Rotation entry 1907 in the panel certificates modulo 61. -/
def e61_1907 : Entry := ⟨((-216,300,-837),(612,675,84),(645,-540,-360)),0,3,21⟩
/-- Rotation entry 1908 in the panel certificates modulo 61. -/
def e61_1908 : Entry := ⟨((550,710,-175),(-319,430,742),(658,-385,506)),4,3,38⟩
/-- Rotation entry 1909 in the panel certificates modulo 61. -/
def e61_1909 : Entry := ⟨((0,0,-915),(915,0,0),(0,915,0)),0,0,0⟩
/-- Rotation entry 1910 in the panel certificates modulo 61. -/
def e61_1910 : Entry := ⟨((0,732,-549),(0,549,732),(-915,0,0)),0,5,0⟩
/-- Rotation entry 1911 in the panel certificates modulo 61. -/
def e61_1911 : Entry := ⟨((-720,435,-360),(-165,-720,-540),(540,360,-645)),0,0,2⟩
/-- Rotation entry 1912 in the panel certificates modulo 61. -/
def e61_1912 : Entry := ⟨((-360,645,-540),(435,-360,-720),(720,540,165)),0,0,15⟩
/-- Rotation entry 1913 in the panel certificates modulo 61. -/
def e61_1913 : Entry := ⟨((435,360,-720),(720,-540,165),(-360,-645,-540)),0,0,17⟩
/-- Rotation entry 1914 in the panel certificates modulo 61. -/
def e61_1914 : Entry := ⟨((-645,540,-360),(360,720,435),(540,165,-720)),0,0,22⟩
/-- Rotation entry 1915 in the panel certificates modulo 61. -/
def e61_1915 : Entry := ⟨((-300,675,-540),(-675,-540,-300),(-540,300,675)),0,0,31⟩
/-- Rotation entry 1916 in the panel certificates modulo 61. -/
def e61_1916 : Entry := ⟨((45,360,-840),(360,-780,-315),(-840,-315,-180)),0,0,37⟩
/-- Rotation entry 1917 in the panel certificates modulo 61. -/
def e61_1917 : Entry := ⟨((-180,840,315),(-840,-45,-360),(315,360,-780)),0,0,45⟩
/-- Rotation entry 1918 in the panel certificates modulo 61. -/
def e61_1918 : Entry := ⟨((360,45,-840),(780,-360,315),(315,840,180)),0,0,46⟩
/-- Rotation entry 1919 in the panel certificates modulo 61. -/
def e61_1919 : Entry := ⟨((540,300,-675),(675,-540,300),(-300,-675,-540)),0,0,47⟩
/-- Rotation entry 1920 in the panel certificates modulo 61. -/
def e61_1920 : Entry := ⟨((360,-315,-780),(840,180,315),(-45,840,-360)),0,0,61⟩
/-- Rotation entry 1921 in the panel certificates modulo 61. -/
def e61_1921 : Entry := ⟨((650,335,550),(290,-850,175),(575,50,-710)),2,0,16⟩
/-- Rotation entry 1922 in the panel certificates modulo 61. -/
def e61_1922 : Entry := ⟨((360,540,645),(-837,300,216),(84,675,-612)),0,3,14⟩
/-- Rotation entry 1923 in the panel certificates modulo 61. -/
def e61_1923 : Entry := ⟨((610,671,-122),(-610,610,305),(-305,122,-854)),3,5,0⟩
/-- Rotation entry 1924 in the panel certificates modulo 61. -/
def e61_1924 : Entry := ⟨((0,0,-915),(-900,-165,0),(165,-900,0)),0,0,12⟩
/-- Rotation entry 1925 in the panel certificates modulo 61. -/
def e61_1925 : Entry := ⟨((540,165,720),(645,-540,-360),(360,720,-435)),0,0,21⟩
/-- Rotation entry 1926 in the panel certificates modulo 61. -/
def e61_1926 : Entry := ⟨((-540,675,-300),(300,540,675),(675,300,-540)),0,0,32⟩
/-- Rotation entry 1927 in the panel certificates modulo 61. -/
def e61_1927 : Entry := ⟨((840,315,180),(360,-780,-315),(-45,-360,840)),0,0,37⟩
/-- Rotation entry 1928 in the panel certificates modulo 61. -/
def e61_1928 : Entry := ⟨((-95,910,-10),(890,95,190),(190,10,-895)),2,0,18⟩
/-- Rotation entry 1929 in the panel certificates modulo 61. -/
def e61_1929 : Entry := ⟨((-70,410,-815),(290,785,370),(865,-230,-190)),2,0,19⟩
/-- Rotation entry 1930 in the panel certificates modulo 61. -/
def e61_1930 : Entry := ⟨((470,785,10),(710,-430,385),(-335,190,830)),2,0,48⟩
/-- Rotation entry 1931 in the panel certificates modulo 61. -/
def e61_1931 : Entry := ⟨((-915,0,0),(0,-915,0),(0,0,915)),0,0,0⟩
/-- Rotation entry 1932 in the panel certificates modulo 61. -/
def e61_1932 : Entry := ⟨((305,-610,-610),(610,610,-305),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 1933 in the panel certificates modulo 61. -/
def e61_1933 : Entry := ⟨((-610,305,610),(305,-610,610),(-610,-610,-305)),2,0,0⟩
/-- Rotation entry 1934 in the panel certificates modulo 61. -/
def e61_1934 : Entry := ⟨((-610,610,-305),(-610,-305,610),(-305,-610,-610)),4,0,0⟩
/-- Rotation entry 1935 in the panel certificates modulo 61. -/
def e61_1935 : Entry := ⟨((-732,0,549),(0,915,0),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 1936 in the panel certificates modulo 61. -/
def e61_1936 : Entry := ⟨((-549,732,0),(0,0,-915),(-732,-549,0)),0,4,0⟩
/-- Rotation entry 1937 in the panel certificates modulo 61. -/
def e61_1937 : Entry := ⟨((-915,0,0),(0,549,-732),(0,732,549)),0,6,0⟩
/-- Rotation entry 1938 in the panel certificates modulo 61. -/
def e61_1938 : Entry := ⟨((-122,305,-854),(610,-610,-305),(-671,-610,-122)),3,3,0⟩
/-- Rotation entry 1939 in the panel certificates modulo 61. -/
def e61_1939 : Entry := ⟨((-900,165,0),(0,0,-915),(165,900,0)),0,0,1⟩
/-- Rotation entry 1940 in the panel certificates modulo 61. -/
def e61_1940 : Entry := ⟨((-540,-360,-645),(165,720,-540),(720,-435,-360)),0,0,3⟩
/-- Rotation entry 1941 in the panel certificates modulo 61. -/
def e61_1941 : Entry := ⟨((-540,645,360),(165,540,-720),(-720,-360,-435)),0,0,5⟩
/-- Rotation entry 1942 in the panel certificates modulo 61. -/
def e61_1942 : Entry := ⟨((0,-915,0),(900,0,-165),(165,0,900)),0,0,6⟩
/-- Rotation entry 1943 in the panel certificates modulo 61. -/
def e61_1943 : Entry := ⟨((0,-915,0),(900,0,165),(-165,0,900)),0,0,7⟩
/-- Rotation entry 1944 in the panel certificates modulo 61. -/
def e61_1944 : Entry := ⟨((-720,360,435),(540,645,360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 1945 in the panel certificates modulo 61. -/
def e61_1945 : Entry := ⟨((-540,360,-645),(720,435,-360),(165,-720,-540)),0,0,11⟩
/-- Rotation entry 1946 in the panel certificates modulo 61. -/
def e61_1946 : Entry := ⟨((-720,-165,-540),(-435,720,360),(-360,-540,645)),0,0,13⟩
/-- Rotation entry 1947 in the panel certificates modulo 61. -/
def e61_1947 : Entry := ⟨((-720,-165,540),(435,-720,360),(360,540,645)),0,0,14⟩
/-- Rotation entry 1948 in the panel certificates modulo 61. -/
def e61_1948 : Entry := ⟨((-720,-540,165),(360,-645,-540),(-435,360,-720)),0,0,16⟩
/-- Rotation entry 1949 in the panel certificates modulo 61. -/
def e61_1949 : Entry := ⟨((-360,-645,-540),(-435,-360,720),(720,-540,165)),0,0,17⟩
/-- Rotation entry 1950 in the panel certificates modulo 61. -/
def e61_1950 : Entry := ⟨((-435,-360,-720),(720,-540,-165),(360,645,-540)),0,0,18⟩
/-- Rotation entry 1951 in the panel certificates modulo 61. -/
def e61_1951 : Entry := ⟨((-360,-720,435),(540,165,720),(645,-540,-360)),0,0,21⟩
/-- Rotation entry 1952 in the panel certificates modulo 61. -/
def e61_1952 : Entry := ⟨((-540,-720,-165),(360,-435,720),(-645,360,540)),0,0,23⟩
/-- Rotation entry 1953 in the panel certificates modulo 61. -/
def e61_1953 : Entry := ⟨((-645,360,-540),(540,720,-165),(360,-435,-720)),0,0,24⟩
/-- Rotation entry 1954 in the panel certificates modulo 61. -/
def e61_1954 : Entry := ⟨((-645,-360,540),(540,-720,165),(-360,-435,-720)),0,0,25⟩
/-- Rotation entry 1955 in the panel certificates modulo 61. -/
def e61_1955 : Entry := ⟨((-645,-540,360),(-360,720,435),(540,-165,720)),0,0,27⟩
/-- Rotation entry 1956 in the panel certificates modulo 61. -/
def e61_1956 : Entry := ⟨((-915,0,0),(0,900,-165),(0,-165,-900)),0,0,29⟩
/-- Rotation entry 1957 in the panel certificates modulo 61. -/
def e61_1957 : Entry := ⟨((-915,0,0),(0,900,165),(0,165,-900)),0,0,30⟩
/-- Rotation entry 1958 in the panel certificates modulo 61. -/
def e61_1958 : Entry := ⟨((-675,-540,-300),(-300,675,-540),(540,-300,-675)),0,0,31⟩
/-- Rotation entry 1959 in the panel certificates modulo 61. -/
def e61_1959 : Entry := ⟨((-540,-675,300),(675,-300,540),(-300,540,675)),0,0,33⟩
/-- Rotation entry 1960 in the panel certificates modulo 61. -/
def e61_1960 : Entry := ⟨((-300,-675,540),(540,300,675),(675,-540,-300)),0,0,34⟩
/-- Rotation entry 1961 in the panel certificates modulo 61. -/
def e61_1961 : Entry := ⟨((-360,315,-780),(-45,840,360),(-840,-180,315)),0,0,35⟩
/-- Rotation entry 1962 in the panel certificates modulo 61. -/
def e61_1962 : Entry := ⟨((-840,315,180),(45,-360,840),(360,780,315)),0,0,36⟩
/-- Rotation entry 1963 in the panel certificates modulo 61. -/
def e61_1963 : Entry := ⟨((-360,45,-840),(315,-840,-180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 1964 in the panel certificates modulo 61. -/
def e61_1964 : Entry := ⟨((-840,-360,45),(315,-780,-360),(180,-315,840)),0,0,41⟩
/-- Rotation entry 1965 in the panel certificates modulo 61. -/
def e61_1965 : Entry := ⟨((-315,180,-840),(360,840,45),(-780,315,360)),0,0,42⟩
/-- Rotation entry 1966 in the panel certificates modulo 61. -/
def e61_1966 : Entry := ⟨((-315,-180,840),(-360,840,45),(-780,-315,-360)),0,0,43⟩
/-- Rotation entry 1967 in the panel certificates modulo 61. -/
def e61_1967 : Entry := ⟨((-315,-360,780),(-180,840,315),(-840,-45,-360)),0,0,45⟩
/-- Rotation entry 1968 in the panel certificates modulo 61. -/
def e61_1968 : Entry := ⟨((-780,360,-315),(360,45,-840),(-315,-840,-180)),0,0,46⟩
/-- Rotation entry 1969 in the panel certificates modulo 61. -/
def e61_1969 : Entry := ⟨((-675,-300,-540),(-540,675,300),(300,540,-675)),0,0,48⟩
/-- Rotation entry 1970 in the panel certificates modulo 61. -/
def e61_1970 : Entry := ⟨((-675,300,540),(540,675,300),(300,-540,675)),0,0,49⟩
/-- Rotation entry 1971 in the panel certificates modulo 61. -/
def e61_1971 : Entry := ⟨((-540,300,-675),(675,540,-300),(300,-675,-540)),0,0,50⟩
/-- Rotation entry 1972 in the panel certificates modulo 61. -/
def e61_1972 : Entry := ⟨((-315,-360,-780),(180,-840,315),(-840,-45,360)),0,0,51⟩
/-- Rotation entry 1973 in the panel certificates modulo 61. -/
def e61_1973 : Entry := ⟨((-315,-840,180),(360,45,840),(780,-360,-315)),0,0,52⟩
/-- Rotation entry 1974 in the panel certificates modulo 61. -/
def e61_1974 : Entry := ⟨((-315,-180,-840),(780,315,-360),(-360,840,-45)),0,0,53⟩
/-- Rotation entry 1975 in the panel certificates modulo 61. -/
def e61_1975 : Entry := ⟨((-180,-315,-840),(315,780,-360),(-840,360,45)),0,0,54⟩
/-- Rotation entry 1976 in the panel certificates modulo 61. -/
def e61_1976 : Entry := ⟨((-360,-840,45),(-315,180,840),(-780,315,-360)),0,0,56⟩
/-- Rotation entry 1977 in the panel certificates modulo 61. -/
def e61_1977 : Entry := ⟨((315,-840,180),(360,-45,-840),(-780,-360,-315)),0,0,57⟩
/-- Rotation entry 1978 in the panel certificates modulo 61. -/
def e61_1978 : Entry := ⟨((-840,45,-360),(315,-360,-780),(-180,-840,315)),0,0,58⟩
/-- Rotation entry 1979 in the panel certificates modulo 61. -/
def e61_1979 : Entry := ⟨((-360,-315,-780),(840,-180,-315),(-45,-840,360)),0,0,60⟩
/-- Rotation entry 1980 in the panel certificates modulo 61. -/
def e61_1980 : Entry := ⟨((45,-840,360),(-360,315,780),(-840,-180,-315)),0,0,61⟩
/-- Rotation entry 1981 in the panel certificates modulo 61. -/
def e61_1981 : Entry := ⟨((-840,315,-180),(360,780,-315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 1982 in the panel certificates modulo 61. -/
def e61_1982 : Entry := ⟨((-895,10,-190),(-190,-95,890),(-10,910,95)),3,0,4⟩
/-- Rotation entry 1983 in the panel certificates modulo 61. -/
def e61_1983 : Entry := ⟨((-230,-190,865),(-410,815,70),(-785,-370,-290)),3,0,9⟩
/-- Rotation entry 1984 in the panel certificates modulo 61. -/
def e61_1984 : Entry := ⟨((-650,-550,-335),(575,-710,50),(-290,-175,850)),3,0,19⟩
/-- Rotation entry 1985 in the panel certificates modulo 61. -/
def e61_1985 : Entry := ⟨((-890,-190,-95),(-95,-10,910),(190,-895,10)),3,0,20⟩
/-- Rotation entry 1986 in the panel certificates modulo 61. -/
def e61_1986 : Entry := ⟨((-490,-770,65),(-385,310,770),(-670,385,-490)),3,0,26⟩
/-- Rotation entry 1987 in the panel certificates modulo 61. -/
def e61_1987 : Entry := ⟨((-370,-785,290),(-190,-230,-865),(-815,410,70)),3,0,28⟩
/-- Rotation entry 1988 in the panel certificates modulo 61. -/
def e61_1988 : Entry := ⟨((-430,385,710),(190,830,-335),(-785,-10,-470)),3,0,32⟩
/-- Rotation entry 1989 in the panel certificates modulo 61. -/
def e61_1989 : Entry := ⟨((-545,710,190),(-410,-490,655),(-610,-305,-610)),3,0,40⟩
/-- Rotation entry 1990 in the panel certificates modulo 61. -/
def e61_1990 : Entry := ⟨((-410,-655,490),(610,-610,-305),(-545,-190,-710)),3,0,55⟩
/-- Rotation entry 1991 in the panel certificates modulo 61. -/
def e61_1991 : Entry := ⟨((-305,-610,610),(710,190,545),(-490,655,410)),3,0,59⟩
/-- Rotation entry 1992 in the panel certificates modulo 61. -/
def e61_1992 : Entry := ⟨((-864,-27,300),(252,-564,675),(165,720,540)),0,1,2⟩
/-- Rotation entry 1993 in the panel certificates modulo 61. -/
def e61_1993 : Entry := ⟨((-819,408,0),(0,0,915),(-408,-819,0)),0,1,12⟩
/-- Rotation entry 1994 in the panel certificates modulo 61. -/
def e61_1994 : Entry := ⟨((-720,-132,549),(540,99,732),(-165,900,0)),0,5,12⟩
/-- Rotation entry 1995 in the panel certificates modulo 61. -/
def e61_1995 : Entry := ⟨((165,-864,-252),(540,300,-675),(-720,27,-564)),0,5,47⟩
/-- Rotation entry 1996 in the panel certificates modulo 61. -/
def e61_1996 : Entry := ⟨((-549,0,732),(732,0,549),(0,915,0)),0,3,0⟩
/-- Rotation entry 1997 in the panel certificates modulo 61. -/
def e61_1997 : Entry := ⟨((-122,-671,610),(854,122,305),(-305,610,610)),1,1,0⟩
/-- Rotation entry 1998 in the panel certificates modulo 61. -/
def e61_1998 : Entry := ⟨((-305,-854,-122),(610,-305,610),(610,-122,-671)),1,5,0⟩
/-- Rotation entry 1999 in the panel certificates modulo 61. -/
def e61_1999 : Entry := ⟨((122,-854,305),(610,305,610),(-671,122,610)),3,1,0⟩
/-- Rotation entry 2000 in the panel certificates modulo 61. -/
def e61_2000 : Entry := ⟨((-610,610,305),(610,671,-122),(305,-122,854)),3,5,0⟩
/-- Rotation entry 2001 in the panel certificates modulo 61. -/
def e61_2001 : Entry := ⟨((-165,-720,-540),(-720,435,-360),(-540,-360,645)),0,0,2⟩
/-- Rotation entry 2002 in the panel certificates modulo 61. -/
def e61_2002 : Entry := ⟨((-900,-165,0),(0,0,-915),(-165,900,0)),0,0,12⟩
/-- Rotation entry 2003 in the panel certificates modulo 61. -/
def e61_2003 : Entry := ⟨((-435,-720,360),(-360,540,645),(720,-165,540)),0,0,19⟩
/-- Rotation entry 2004 in the panel certificates modulo 61. -/
def e61_2004 : Entry := ⟨((-360,-435,720),(645,360,540),(540,-720,-165)),0,0,26⟩
/-- Rotation entry 2005 in the panel certificates modulo 61. -/
def e61_2005 : Entry := ⟨((-540,165,720),(645,540,360),(-360,720,-435)),0,0,28⟩
/-- Rotation entry 2006 in the panel certificates modulo 61. -/
def e61_2006 : Entry := ⟨((-300,-675,540),(675,-540,-300),(540,300,675)),0,0,34⟩
/-- Rotation entry 2007 in the panel certificates modulo 61. -/
def e61_2007 : Entry := ⟨((-840,-360,-45),(180,-315,-840),(315,-780,360)),0,0,55⟩
/-- Rotation entry 2008 in the panel certificates modulo 61. -/
def e61_2008 : Entry := ⟨((-45,-840,360),(-360,-315,-780),(-840,180,315)),0,0,60⟩
/-- Rotation entry 2009 in the panel certificates modulo 61. -/
def e61_2009 : Entry := ⟨((-490,-670,-385),(65,-490,770),(770,-385,-310)),1,0,9⟩
/-- Rotation entry 2010 in the panel certificates modulo 61. -/
def e61_2010 : Entry := ⟨((-575,-50,-710),(650,335,-550),(-290,850,175)),1,0,15⟩
/-- Rotation entry 2011 in the panel certificates modulo 61. -/
def e61_2011 : Entry := ⟨((-890,-95,190),(190,10,895),(-95,910,10)),1,0,17⟩
/-- Rotation entry 2012 in the panel certificates modulo 61. -/
def e61_2012 : Entry := ⟨((-710,430,385),(470,785,-10),(-335,190,-830)),1,0,32⟩
/-- Rotation entry 2013 in the panel certificates modulo 61. -/
def e61_2013 : Entry := ⟨((-290,70,865),(370,-815,190),(-785,-410,-230)),1,0,40⟩
/-- Rotation entry 2014 in the panel certificates modulo 61. -/
def e61_2014 : Entry := ⟨((-710,385,430),(-470,10,-785),(-335,-830,190)),1,0,47⟩
/-- Rotation entry 2015 in the panel certificates modulo 61. -/
def e61_2015 : Entry := ⟨((-470,-710,-335),(785,-430,-190),(10,385,-830)),1,0,59⟩
/-- Rotation entry 2016 in the panel certificates modulo 61. -/
def e61_2016 : Entry := ⟨((-650,335,550),(-575,50,-710),(-290,-850,175)),3,0,17⟩
/-- Rotation entry 2017 in the panel certificates modulo 61. -/
def e61_2017 : Entry := ⟨((192,-819,-360),(-531,192,-720),(-720,-360,435)),0,1,4⟩
/-- Rotation entry 2018 in the panel certificates modulo 61. -/
def e61_2018 : Entry := ⟨((-315,-648,-564),(780,36,-477),(360,-645,540)),0,5,15⟩
/-- Rotation entry 2019 in the panel certificates modulo 61. -/
def e61_2019 : Entry := ⟨((-720,435,-360),(-165,-720,-540),(-540,-360,645)),0,0,2⟩
/-- Rotation entry 2020 in the panel certificates modulo 61. -/
def e61_2020 : Entry := ⟨((-900,0,165),(165,0,900),(0,-915,0)),0,0,6⟩
/-- Rotation entry 2021 in the panel certificates modulo 61. -/
def e61_2021 : Entry := ⟨((-900,0,-165),(-165,0,900),(0,-915,0)),0,0,7⟩
/-- Rotation entry 2022 in the panel certificates modulo 61. -/
def e61_2022 : Entry := ⟨((-435,-360,720),(-360,-645,-540),(-720,540,-165)),0,0,17⟩
/-- Rotation entry 2023 in the panel certificates modulo 61. -/
def e61_2023 : Entry := ⟨((-540,165,720),(645,540,360),(360,-720,435)),0,0,28⟩
/-- Rotation entry 2024 in the panel certificates modulo 61. -/
def e61_2024 : Entry := ⟨((-675,300,-540),(300,-540,-675),(540,675,-300)),0,0,33⟩
/-- Rotation entry 2025 in the panel certificates modulo 61. -/
def e61_2025 : Entry := ⟨((-540,-300,675),(-300,-675,-540),(-675,540,-300)),0,0,47⟩
/-- Rotation entry 2026 in the panel certificates modulo 61. -/
def e61_2026 : Entry := ⟨((-65,490,-770),(770,-385,-310),(-490,-670,-385)),1,0,9⟩
/-- Rotation entry 2027 in the panel certificates modulo 61. -/
def e61_2027 : Entry := ⟨((-385,-490,-670),(310,-770,385),(-770,-65,490)),1,0,19⟩
/-- Rotation entry 2028 in the panel certificates modulo 61. -/
def e61_2028 : Entry := ⟨((-10,-190,-895),(95,890,-190),(-910,95,-10)),1,0,26⟩
/-- Rotation entry 2029 in the panel certificates modulo 61. -/
def e61_2029 : Entry := ⟨((-470,-785,10),(-335,190,-830),(-710,430,385)),1,0,32⟩
/-- Rotation entry 2030 in the panel certificates modulo 61. -/
def e61_2030 : Entry := ⟨((-385,310,770),(670,-385,490),(-490,-770,65)),3,0,26⟩
/-- Rotation entry 2031 in the panel certificates modulo 61. -/
def e61_2031 : Entry := ⟨((-830,-385,10),(335,-710,470),(190,-430,-785)),3,0,44⟩
/-- Rotation entry 2032 in the panel certificates modulo 61. -/
def e61_2032 : Entry := ⟨((-720,-360,435),(531,-192,720),(-192,819,360)),0,1,4⟩
/-- Rotation entry 2033 in the panel certificates modulo 61. -/
def e61_2033 : Entry := ⟨((-720,165,540),(-27,864,-300),(-564,-252,-675)),0,1,20⟩
/-- Rotation entry 2034 in the panel certificates modulo 61. -/
def e61_2034 : Entry := ⟨((180,-315,840),(315,-780,-360),(-840,-360,45)),0,0,41⟩
/-- Rotation entry 2035 in the panel certificates modulo 61. -/
def e61_2035 : Entry := ⟨((-180,-315,840),(-315,-780,-360),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 2036 in the panel certificates modulo 61. -/
def e61_2036 : Entry := ⟨((360,-780,315),(45,360,840),(-840,-315,180)),0,0,59⟩
/-- Rotation entry 2037 in the panel certificates modulo 61. -/
def e61_2037 : Entry := ⟨((0,-549,-732),(165,-720,540),(-900,-132,99)),0,5,10⟩
/-- Rotation entry 2038 in the panel certificates modulo 61. -/
def e61_2038 : Entry := ⟨((-671,610,-122),(-122,-305,-854),(-610,-610,305)),1,3,0⟩
/-- Rotation entry 2039 in the panel certificates modulo 61. -/
def e61_2039 : Entry := ⟨((-671,122,-610),(610,305,-610),(-122,854,305)),4,1,0⟩
/-- Rotation entry 2040 in the panel certificates modulo 61. -/
def e61_2040 : Entry := ⟨((-122,-610,671),(305,610,610),(-854,305,122)),4,3,0⟩
/-- Rotation entry 2041 in the panel certificates modulo 61. -/
def e61_2041 : Entry := ⟨((-610,-122,-671),(610,305,-610),(305,-854,-122)),4,5,0⟩
/-- Rotation entry 2042 in the panel certificates modulo 61. -/
def e61_2042 : Entry := ⟨((-360,-720,-435),(540,165,-720),(-645,540,-360)),0,0,22⟩
/-- Rotation entry 2043 in the panel certificates modulo 61. -/
def e61_2043 : Entry := ⟨((-840,315,180),(360,780,315),(45,-360,840)),0,0,36⟩
/-- Rotation entry 2044 in the panel certificates modulo 61. -/
def e61_2044 : Entry := ⟨((-70,-815,410),(-290,-370,-785),(-865,190,230)),3,0,16⟩
/-- Rotation entry 2045 in the panel certificates modulo 61. -/
def e61_2045 : Entry := ⟨((-190,-230,-865),(815,-410,-70),(-370,-785,290)),3,0,28⟩
/-- Rotation entry 2046 in the panel certificates modulo 61. -/
def e61_2046 : Entry := ⟨((-610,-305,-610),(410,490,-655),(545,-710,-190)),3,0,40⟩
/-- Rotation entry 2047 in the panel certificates modulo 61. -/
def e61_2047 : Entry := ⟨((-290,-865,70),(785,-230,410),(370,-190,-815)),3,0,41⟩
/-- Rotation entry 2048 in the panel certificates modulo 61. -/
def e61_2048 : Entry := ⟨((-435,-720,-360),(360,192,-819),(-720,531,-192)),0,5,20⟩
/-- Rotation entry 2049 in the panel certificates modulo 61. -/
def e61_2049 : Entry := ⟨((610,-610,-305),(305,610,-610),(-610,-305,-610)),3,0,0⟩
/-- Rotation entry 2050 in the panel certificates modulo 61. -/
def e61_2050 : Entry := ⟨((-305,-610,-610),(122,-671,610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 2051 in the panel certificates modulo 61. -/
def e61_2051 : Entry := ⟨((-165,-252,864),(720,-564,-27),(-540,-675,-300)),0,5,49⟩
/-- Rotation entry 2052 in the panel certificates modulo 61. -/
def e61_2052 : Entry := ⟨((-70,-161,-898),(-865,298,14),(-290,-850,175)),3,5,17⟩
/-- Rotation entry 2053 in the panel certificates modulo 61. -/
def e61_2053 : Entry := ⟨((-315,360,-780),(840,-45,-360),(180,840,315)),0,0,40⟩
/-- Rotation entry 2054 in the panel certificates modulo 61. -/
def e61_2054 : Entry := ⟨((-300,-675,-540),(-540,-300,675),(675,-540,300)),0,0,47⟩
/-- Rotation entry 2055 in the panel certificates modulo 61. -/
def e61_2055 : Entry := ⟨((-470,785,10),(335,190,830),(-710,-430,385)),3,0,49⟩
/-- Rotation entry 2056 in the panel certificates modulo 61. -/
def e61_2056 : Entry := ⟨((-610,-305,610),(-610,610,-305),(305,610,610)),4,0,0⟩
/-- Rotation entry 2057 in the panel certificates modulo 61. -/
def e61_2057 : Entry := ⟨((0,0,915),(732,-549,0),(-549,-732,0)),0,1,0⟩
/-- Rotation entry 2058 in the panel certificates modulo 61. -/
def e61_2058 : Entry := ⟨((122,-854,305),(610,305,610),(671,-122,-610)),3,1,0⟩
/-- Rotation entry 2059 in the panel certificates modulo 61. -/
def e61_2059 : Entry := ⟨((305,-122,854),(-610,610,305),(-610,-671,122)),3,5,0⟩
/-- Rotation entry 2060 in the panel certificates modulo 61. -/
def e61_2060 : Entry := ⟨((-720,-540,165),(-435,360,-720),(360,-645,-540)),0,0,16⟩
/-- Rotation entry 2061 in the panel certificates modulo 61. -/
def e61_2061 : Entry := ⟨((-675,-300,-540),(-540,675,300),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 2062 in the panel certificates modulo 61. -/
def e61_2062 : Entry := ⟨((-895,10,-190),(-10,910,95),(-190,-95,890)),3,0,4⟩
/-- Rotation entry 2063 in the panel certificates modulo 61. -/
def e61_2063 : Entry := ⟨((-895,190,-10),(-10,-95,-910),(190,890,-95)),3,0,11⟩
/-- Rotation entry 2064 in the panel certificates modulo 61. -/
def e61_2064 : Entry := ⟨((-430,190,785),(385,830,10),(-710,335,-470)),3,0,53⟩
/-- Rotation entry 2065 in the panel certificates modulo 61. -/
def e61_2065 : Entry := ⟨((-540,-720,165),(-300,27,-864),(675,-564,-252)),0,5,24⟩
/-- Rotation entry 2066 in the panel certificates modulo 61. -/
def e61_2066 : Entry := ⟨((-435,144,792),(360,840,45),(-720,333,-456)),0,5,42⟩
/-- Rotation entry 2067 in the panel certificates modulo 61. -/
def e61_2067 : Entry := ⟨((-840,360,-45),(-45,-216,-888),(-360,-813,216)),0,5,44⟩
/-- Rotation entry 2068 in the panel certificates modulo 61. -/
def e61_2068 : Entry := ⟨((-720,-27,564),(165,864,252),(-540,300,-675)),0,5,50⟩
/-- Rotation entry 2069 in the panel certificates modulo 61. -/
def e61_2069 : Entry := ⟨((-305,610,610),(610,610,-305),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 2070 in the panel certificates modulo 61. -/
def e61_2070 : Entry := ⟨((-610,-305,-610),(-305,-610,610),(-610,610,305)),3,0,0⟩
/-- Rotation entry 2071 in the panel certificates modulo 61. -/
def e61_2071 : Entry := ⟨((-610,-305,610),(-305,-610,-610),(610,-610,305)),4,0,0⟩
/-- Rotation entry 2072 in the panel certificates modulo 61. -/
def e61_2072 : Entry := ⟨((-610,305,-610),(610,-122,-671),(-305,-854,-122)),1,5,0⟩
/-- Rotation entry 2073 in the panel certificates modulo 61. -/
def e61_2073 : Entry := ⟨((-732,-549,0),(549,-732,0),(0,0,-915)),0,4,0⟩
/-- Rotation entry 2074 in the panel certificates modulo 61. -/
def e61_2074 : Entry := ⟨((-540,-360,-645),(-720,435,360),(-165,-720,540)),0,0,3⟩
/-- Rotation entry 2075 in the panel certificates modulo 61. -/
def e61_2075 : Entry := ⟨((165,-540,720),(720,-360,-435),(540,645,360)),0,0,8⟩
/-- Rotation entry 2076 in the panel certificates modulo 61. -/
def e61_2076 : Entry := ⟨((-540,360,645),(-165,720,-540),(720,435,360)),0,0,10⟩
/-- Rotation entry 2077 in the panel certificates modulo 61. -/
def e61_2077 : Entry := ⟨((-165,720,540),(540,-360,645),(-720,-435,360)),0,0,11⟩
/-- Rotation entry 2078 in the panel certificates modulo 61. -/
def e61_2078 : Entry := ⟨((360,-645,540),(720,540,165),(-435,360,720)),0,0,15⟩
/-- Rotation entry 2079 in the panel certificates modulo 61. -/
def e61_2079 : Entry := ⟨((-435,-720,360),(360,-540,-645),(720,-165,540)),0,0,19⟩
/-- Rotation entry 2080 in the panel certificates modulo 61. -/
def e61_2080 : Entry := ⟨((360,-540,645),(435,720,360),(-720,165,540)),0,0,20⟩
/-- Rotation entry 2081 in the panel certificates modulo 61. -/
def e61_2081 : Entry := ⟨((-540,-720,165),(-645,360,-540),(-360,435,720)),0,0,24⟩
/-- Rotation entry 2082 in the panel certificates modulo 61. -/
def e61_2082 : Entry := ⟨((-360,720,435),(-540,165,-720),(-645,-540,360)),0,0,27⟩
/-- Rotation entry 2083 in the panel certificates modulo 61. -/
def e61_2083 : Entry := ⟨((360,-45,840),(315,-840,-180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 2084 in the panel certificates modulo 61. -/
def e61_2084 : Entry := ⟨((315,-360,780),(180,840,315),(-840,45,360)),0,0,40⟩
/-- Rotation entry 2085 in the panel certificates modulo 61. -/
def e61_2085 : Entry := ⟨((315,180,840),(-360,840,-45),(-780,-315,360)),0,0,53⟩
/-- Rotation entry 2086 in the panel certificates modulo 61. -/
def e61_2086 : Entry := ⟨((-360,-840,45),(780,-315,360),(315,-180,-840)),0,0,56⟩
/-- Rotation entry 2087 in the panel certificates modulo 61. -/
def e61_2087 : Entry := ⟨((65,-490,770),(-490,-670,-385),(-770,385,310)),1,0,9⟩
/-- Rotation entry 2088 in the panel certificates modulo 61. -/
def e61_2088 : Entry := ⟨((-650,-575,-290),(550,-710,175),(335,50,-850)),1,0,35⟩
/-- Rotation entry 2089 in the panel certificates modulo 61. -/
def e61_2089 : Entry := ⟨((-815,190,370),(-410,-230,-785),(70,865,-290)),1,0,37⟩
/-- Rotation entry 2090 in the panel certificates modulo 61. -/
def e61_2090 : Entry := ⟨((10,-830,385),(785,-190,-430),(-470,-335,-710)),1,0,38⟩
/-- Rotation entry 2091 in the panel certificates modulo 61. -/
def e61_2091 : Entry := ⟨((-545,-710,190),(410,-490,-655),(610,-305,610)),1,0,51⟩
/-- Rotation entry 2092 in the panel certificates modulo 61. -/
def e61_2092 : Entry := ⟨((-370,-190,815),(785,230,410),(290,-865,-70)),1,0,54⟩
/-- Rotation entry 2093 in the panel certificates modulo 61. -/
def e61_2093 : Entry := ⟨((-315,648,564),(-780,36,-477),(-360,-645,540)),0,5,18⟩
/-- Rotation entry 2094 in the panel certificates modulo 61. -/
def e61_2094 : Entry := ⟨((-545,-242,694),(190,-881,-158),(710,50,575)),1,5,4⟩
/-- Rotation entry 2095 in the panel certificates modulo 61. -/
def e61_2095 : Entry := ⟨((610,610,305),(610,-305,-610),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 2096 in the panel certificates modulo 61. -/
def e61_2096 : Entry := ⟨((0,0,915),(732,-549,0),(549,732,0)),0,1,0⟩
/-- Rotation entry 2097 in the panel certificates modulo 61. -/
def e61_2097 : Entry := ⟨((0,549,732),(0,732,-549),(915,0,0)),0,5,0⟩
/-- Rotation entry 2098 in the panel certificates modulo 61. -/
def e61_2098 : Entry := ⟨((720,360,435),(165,540,-720),(540,-645,-360)),0,0,5⟩
/-- Rotation entry 2099 in the panel certificates modulo 61. -/
def e61_2099 : Entry := ⟨((165,0,900),(-900,0,165),(0,915,0)),0,0,6⟩
/-- Rotation entry 2100 in the panel certificates modulo 61. -/
def e61_2100 : Entry := ⟨((-165,0,900),(-900,0,-165),(0,915,0)),0,0,7⟩
/-- Rotation entry 2101 in the panel certificates modulo 61. -/
def e61_2101 : Entry := ⟨((540,645,-360),(165,-540,-720),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 2102 in the panel certificates modulo 61. -/
def e61_2102 : Entry := ⟨((-435,720,360),(-720,-165,-540),(360,540,-645)),0,0,13⟩
/-- Rotation entry 2103 in the panel certificates modulo 61. -/
def e61_2103 : Entry := ⟨((720,-540,165),(435,360,-720),(360,645,540)),0,0,17⟩
/-- Rotation entry 2104 in the panel certificates modulo 61. -/
def e61_2104 : Entry := ⟨((-360,540,645),(-435,-720,360),(-720,165,-540)),0,0,19⟩
/-- Rotation entry 2105 in the panel certificates modulo 61. -/
def e61_2105 : Entry := ⟨((360,720,435),(-645,540,-360),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 2106 in the panel certificates modulo 61. -/
def e61_2106 : Entry := ⟨((360,435,720),(-540,720,-165),(-645,-360,540)),0,0,25⟩
/-- Rotation entry 2107 in the panel certificates modulo 61. -/
def e61_2107 : Entry := ⟨((-360,720,435),(-645,-540,360),(-540,165,-720)),0,0,27⟩
/-- Rotation entry 2108 in the panel certificates modulo 61. -/
def e61_2108 : Entry := ⟨((0,900,-165),(-915,0,0),(0,165,900)),0,0,29⟩
/-- Rotation entry 2109 in the panel certificates modulo 61. -/
def e61_2109 : Entry := ⟨((300,540,675),(-540,675,-300),(-675,-300,540)),0,0,32⟩
/-- Rotation entry 2110 in the panel certificates modulo 61. -/
def e61_2110 : Entry := ⟨((540,300,675),(-300,-675,540),(-675,540,300)),0,0,34⟩
/-- Rotation entry 2111 in the panel certificates modulo 61. -/
def e61_2111 : Entry := ⟨((-360,840,45),(-315,-180,840),(780,315,360)),0,0,43⟩
/-- Rotation entry 2112 in the panel certificates modulo 61. -/
def e61_2112 : Entry := ⟨((840,-360,45),(180,315,-840),(315,780,360)),0,0,44⟩
/-- Rotation entry 2113 in the panel certificates modulo 61. -/
def e61_2113 : Entry := ⟨((-180,840,315),(-315,-360,780),(840,45,360)),0,0,45⟩
/-- Rotation entry 2114 in the panel certificates modulo 61. -/
def e61_2114 : Entry := ⟨((675,-540,300),(540,300,-675),(300,675,540)),0,0,47⟩
/-- Rotation entry 2115 in the panel certificates modulo 61. -/
def e61_2115 : Entry := ⟨((-540,675,300),(-675,-300,-540),(300,540,-675)),0,0,48⟩
/-- Rotation entry 2116 in the panel certificates modulo 61. -/
def e61_2116 : Entry := ⟨((-180,840,-315),(840,45,-360),(315,360,780)),0,0,51⟩
/-- Rotation entry 2117 in the panel certificates modulo 61. -/
def e61_2117 : Entry := ⟨((360,45,840),(-315,-840,180),(-780,360,315)),0,0,52⟩
/-- Rotation entry 2118 in the panel certificates modulo 61. -/
def e61_2118 : Entry := ⟨((-315,180,840),(-360,-840,45),(780,-315,360)),0,0,56⟩
/-- Rotation entry 2119 in the panel certificates modulo 61. -/
def e61_2119 : Entry := ⟨((180,840,-315),(-840,45,-360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 2120 in the panel certificates modulo 61. -/
def e61_2120 : Entry := ⟨((45,360,840),(360,-780,315),(840,315,-180)),0,0,59⟩
/-- Rotation entry 2121 in the panel certificates modulo 61. -/
def e61_2121 : Entry := ⟨((-360,315,780),(45,-840,360),(840,180,315)),0,0,61⟩
/-- Rotation entry 2122 in the panel certificates modulo 61. -/
def e61_2122 : Entry := ⟨((770,310,385),(65,-770,490),(-490,385,670)),4,0,2⟩
/-- Rotation entry 2123 in the panel certificates modulo 61. -/
def e61_2123 : Entry := ⟨((310,770,-385),(385,-490,-670),(-770,65,-490)),4,0,14⟩
/-- Rotation entry 2124 in the panel certificates modulo 61. -/
def e61_2124 : Entry := ⟨((-50,575,710),(335,-650,550),(-850,-290,175)),4,0,26⟩
/-- Rotation entry 2125 in the panel certificates modulo 61. -/
def e61_2125 : Entry := ⟨((190,335,830),(-785,470,-10),(430,710,-385)),4,0,31⟩
/-- Rotation entry 2126 in the panel certificates modulo 61. -/
def e61_2126 : Entry := ⟨((-335,-190,830),(470,-785,10),(710,430,385)),4,0,33⟩
/-- Rotation entry 2127 in the panel certificates modulo 61. -/
def e61_2127 : Entry := ⟨((190,785,-430),(335,-470,-710),(830,10,385)),4,0,40⟩
/-- Rotation entry 2128 in the panel certificates modulo 61. -/
def e61_2128 : Entry := ⟨((410,655,490),(545,190,-710),(-610,610,-305)),4,0,41⟩
/-- Rotation entry 2129 in the panel certificates modulo 61. -/
def e61_2129 : Entry := ⟨((850,335,50),(290,-650,-575),(175,-550,710)),4,0,46⟩
/-- Rotation entry 2130 in the panel certificates modulo 61. -/
def e61_2130 : Entry := ⟨((430,785,-190),(-710,470,335),(385,-10,830)),4,0,57⟩
/-- Rotation entry 2131 in the panel certificates modulo 61. -/
def e61_2131 : Entry := ⟨((785,430,190),(470,-710,-335),(-10,385,-830)),4,0,62⟩
/-- Rotation entry 2132 in the panel certificates modulo 61. -/
def e61_2132 : Entry := ⟨((333,-144,840),(-456,-792,45),(-720,435,360)),0,4,3⟩
/-- Rotation entry 2133 in the panel certificates modulo 61. -/
def e61_2133 : Entry := ⟨((621,672,0),(-672,621,0),(0,0,-915)),0,4,12⟩
/-- Rotation entry 2134 in the panel certificates modulo 61. -/
def e61_2134 : Entry := ⟨((720,540,-165),(549,-732,0),(132,99,900)),0,4,16⟩
/-- Rotation entry 2135 in the panel certificates modulo 61. -/
def e61_2135 : Entry := ⟨((-84,612,675),(-360,-645,540),(837,-216,300)),0,4,18⟩
/-- Rotation entry 2136 in the panel certificates modulo 61. -/
def e61_2136 : Entry := ⟨((-180,315,840),(-483,-756,180),(756,-408,315)),0,4,55⟩
/-- Rotation entry 2137 in the panel certificates modulo 61. -/
def e61_2137 : Entry := ⟨((792,144,435),(-45,-840,360),(456,-333,-720)),0,4,60⟩
/-- Rotation entry 2138 in the panel certificates modulo 61. -/
def e61_2138 : Entry := ⟨((650,550,-335),(-577,286,-650),(-286,673,550)),4,4,20⟩
/-- Rotation entry 2139 in the panel certificates modulo 61. -/
def e61_2139 : Entry := ⟨((850,-175,290),(241,-238,-850),(238,866,-175)),4,4,28⟩
/-- Rotation entry 2140 in the panel certificates modulo 61. -/
def e61_2140 : Entry := ⟨((122,854,-305),(-671,-122,-610),(-610,305,610)),2,4,0⟩
/-- Rotation entry 2141 in the panel certificates modulo 61. -/
def e61_2141 : Entry := ⟨((545,-410,610),(-190,655,610),(710,490,-305)),4,0,1⟩
/-- Rotation entry 2142 in the panel certificates modulo 61. -/
def e61_2142 : Entry := ⟨((895,-190,-10),(10,95,-910),(190,890,95)),4,0,10⟩
/-- Rotation entry 2143 in the panel certificates modulo 61. -/
def e61_2143 : Entry := ⟨((770,490,-65),(385,-670,-490),(-310,385,-770)),4,0,17⟩
/-- Rotation entry 2144 in the panel certificates modulo 61. -/
def e61_2144 : Entry := ⟨((95,10,910),(-890,-190,95),(-190,895,10)),4,0,19⟩
/-- Rotation entry 2145 in the panel certificates modulo 61. -/
def e61_2145 : Entry := ⟨((865,-70,290),(-190,-815,370),(-230,410,785)),4,0,39⟩
/-- Rotation entry 2146 in the panel certificates modulo 61. -/
def e61_2146 : Entry := ⟨((655,-490,410),(-610,-305,610),(190,710,545)),4,0,52⟩
/-- Rotation entry 2147 in the panel certificates modulo 61. -/
def e61_2147 : Entry := ⟨((-549,732,0),(132,99,900),(720,540,-165)),0,4,16⟩
/-- Rotation entry 2148 in the panel certificates modulo 61. -/
def e61_2148 : Entry := ⟨((252,864,165),(-564,27,720),(675,-300,540)),0,4,33⟩
/-- Rotation entry 2149 in the panel certificates modulo 61. -/
def e61_2149 : Entry := ⟨((-180,315,-840),(756,-408,-315),(483,756,180)),0,4,41⟩
/-- Rotation entry 2150 in the panel certificates modulo 61. -/
def e61_2150 : Entry := ⟨((756,-408,315),(-180,315,840),(483,756,-180)),0,4,55⟩
/-- Rotation entry 2151 in the panel certificates modulo 61. -/
def e61_2151 : Entry := ⟨((477,564,-540),(36,-648,-645),(780,-315,360)),0,4,56⟩
/-- Rotation entry 2152 in the panel certificates modulo 61. -/
def e61_2152 : Entry := ⟨((-689,602,-10),(70,65,-910),(598,686,95)),4,4,32⟩
/-- Rotation entry 2153 in the panel certificates modulo 61. -/
def e61_2153 : Entry := ⟨((-70,910,-65),(-767,-94,-490),(494,-17,-770)),4,4,47⟩
/-- Rotation entry 2154 in the panel certificates modulo 61. -/
def e61_2154 : Entry := ⟨((435,720,360),(720,-165,-540),(360,-540,645)),0,0,20⟩
/-- Rotation entry 2155 in the panel certificates modulo 61. -/
def e61_2155 : Entry := ⟨((-610,610,-305),(545,190,-710),(410,655,490)),4,0,41⟩
/-- Rotation entry 2156 in the panel certificates modulo 61. -/
def e61_2156 : Entry := ⟨((-122,610,671),(305,-610,610),(854,305,-122)),2,3,0⟩
/-- Rotation entry 2157 in the panel certificates modulo 61. -/
def e61_2157 : Entry := ⟨((-650,575,290),(-335,50,-850),(550,710,-175)),4,0,38⟩
/-- Rotation entry 2158 in the panel certificates modulo 61. -/
def e61_2158 : Entry := ⟨((190,710,545),(-610,-305,610),(655,-490,410)),4,0,52⟩
/-- Rotation entry 2159 in the panel certificates modulo 61. -/
def e61_2159 : Entry := ⟨((682,-1,-610),(-274,-818,-305),(-545,410,-610)),4,4,1⟩
/-- Rotation entry 2160 in the panel certificates modulo 61. -/
def e61_2160 : Entry := ⟨((0,732,-549),(0,-549,-732),(-915,0,0)),0,5,0⟩
/-- Rotation entry 2161 in the panel certificates modulo 61. -/
def e61_2161 : Entry := ⟨((-780,360,315),(360,45,840),(315,840,-180)),0,0,52⟩
/-- Rotation entry 2162 in the panel certificates modulo 61. -/
def e61_2162 : Entry := ⟨((655,-190,-610),(34,-862,305),(638,241,610)),4,4,12⟩
/-- Rotation entry 2163 in the panel certificates modulo 61. -/
def e61_2163 : Entry := ⟨((430,785,-190),(-710,470,335),(-385,10,-830)),4,0,57⟩
/-- Rotation entry 2164 in the panel certificates modulo 61. -/
def e61_2164 : Entry := ⟨((-335,470,710),(830,10,385),(190,785,-430)),4,0,40⟩
/-- Rotation entry 2165 in the panel certificates modulo 61. -/
def e61_2165 : Entry := ⟨((645,360,540),(360,435,-720),(-540,720,165)),0,0,26⟩
/-- Rotation entry 2166 in the panel certificates modulo 61. -/
def e61_2166 : Entry := ⟨((-410,815,-70),(-230,-190,-865),(-785,-370,290)),4,0,8⟩
/-- Rotation entry 2167 in the panel certificates modulo 61. -/
def e61_2167 : Entry := ⟨((910,95,-10),(-10,190,895),(-95,890,-190)),4,0,23⟩
/-- Rotation entry 2168 in the panel certificates modulo 61. -/
def e61_2168 : Entry := ⟨((850,335,50),(175,-550,710),(290,-650,-575)),4,0,46⟩
/-- Rotation entry 2169 in the panel certificates modulo 61. -/
def e61_2169 : Entry := ⟨((-99,132,900),(540,-720,165),(732,549,0)),0,4,25⟩
/-- Rotation entry 2170 in the panel certificates modulo 61. -/
def e61_2170 : Entry := ⟨((612,-216,645),(675,300,-540),(-84,837,360)),0,4,32⟩
/-- Rotation entry 2171 in the panel certificates modulo 61. -/
def e61_2171 : Entry := ⟨((780,360,315),(-99,-468,780),(-468,699,360)),0,4,57⟩
/-- Rotation entry 2172 in the panel certificates modulo 61. -/
def e61_2172 : Entry := ⟨((-470,785,-10),(158,106,895),(769,458,-190)),4,4,33⟩
/-- Rotation entry 2173 in the panel certificates modulo 61. -/
def e61_2173 : Entry := ⟨((-190,655,610),(545,-410,610),(-710,-490,305)),4,0,1⟩
/-- Rotation entry 2174 in the panel certificates modulo 61. -/
def e61_2174 : Entry := ⟨((370,290,785),(190,-865,230),(815,70,-410)),4,0,24⟩
/-- Rotation entry 2175 in the panel certificates modulo 61. -/
def e61_2175 : Entry := ⟨((50,850,-335),(575,-290,-650),(710,175,550)),4,0,44⟩
/-- Rotation entry 2176 in the panel certificates modulo 61. -/
def e61_2176 : Entry := ⟨((360,720,435),(819,-192,-360),(192,-531,720)),0,4,22⟩
/-- Rotation entry 2177 in the panel certificates modulo 61. -/
def e61_2177 : Entry := ⟨((454,578,545),(122,-671,610),(-785,230,410)),4,4,55⟩
/-- Rotation entry 2178 in the panel certificates modulo 61. -/
def e61_2178 : Entry := ⟨((165,540,-720),(720,360,435),(-540,645,360)),0,0,5⟩
/-- Rotation entry 2179 in the panel certificates modulo 61. -/
def e61_2179 : Entry := ⟨((-435,360,-720),(-720,-540,165),(-360,645,540)),0,0,16⟩
/-- Rotation entry 2180 in the panel certificates modulo 61. -/
def e61_2180 : Entry := ⟨((645,540,360),(-540,165,720),(-360,720,-435)),0,0,28⟩
/-- Rotation entry 2181 in the panel certificates modulo 61. -/
def e61_2181 : Entry := ⟨((-840,180,-315),(-360,-315,780),(45,840,360)),0,0,38⟩
/-- Rotation entry 2182 in the panel certificates modulo 61. -/
def e61_2182 : Entry := ⟨((-410,545,-610),(-490,-710,-305),(655,-190,-610)),4,0,12⟩
/-- Rotation entry 2183 in the panel certificates modulo 61. -/
def e61_2183 : Entry := ⟨((-230,410,785),(865,-70,290),(190,815,-370)),4,0,39⟩
/-- Rotation entry 2184 in the panel certificates modulo 61. -/
def e61_2184 : Entry := ⟨((435,360,720),(360,-819,192),(-720,-192,531)),0,6,18⟩
/-- Rotation entry 2185 in the panel certificates modulo 61. -/
def e61_2185 : Entry := ⟨((-45,792,-456),(-360,-435,-720),(-840,144,333)),0,6,25⟩
/-- Rotation entry 2186 in the panel certificates modulo 61. -/
def e61_2186 : Entry := ⟨((-165,252,864),(540,-675,300),(720,564,-27)),0,6,32⟩
/-- Rotation entry 2187 in the panel certificates modulo 61. -/
def e61_2187 : Entry := ⟨((-360,813,216),(-840,-360,-45),(-45,216,-888)),0,6,55⟩
/-- Rotation entry 2188 in the panel certificates modulo 61. -/
def e61_2188 : Entry := ⟨((360,315,780),(-540,-564,477),(-645,648,36)),0,6,60⟩
/-- Rotation entry 2189 in the panel certificates modulo 61. -/
def e61_2189 : Entry := ⟨((-830,353,-154),(-385,-770,310),(-10,346,847)),4,6,22⟩
/-- Rotation entry 2190 in the panel certificates modulo 61. -/
def e61_2190 : Entry := ⟨((910,65,-70),(95,-686,598),(10,602,689)),4,6,47⟩
/-- Rotation entry 2191 in the panel certificates modulo 61. -/
def e61_2191 : Entry := ⟨((865,290,-70),(-70,406,817),(-290,767,-406)),4,6,56⟩
/-- Rotation entry 2192 in the panel certificates modulo 61. -/
def e61_2192 : Entry := ⟨((-610,610,-305),(-122,305,854),(671,610,-122)),4,2,0⟩
/-- Rotation entry 2193 in the panel certificates modulo 61. -/
def e61_2193 : Entry := ⟨((300,540,675),(675,300,-540),(540,-675,300)),0,0,32⟩
/-- Rotation entry 2194 in the panel certificates modulo 61. -/
def e61_2194 : Entry := ⟨((-780,315,360),(-360,-840,-45),(315,-180,840)),0,0,42⟩
/-- Rotation entry 2195 in the panel certificates modulo 61. -/
def e61_2195 : Entry := ⟨((-315,780,-360),(840,360,45),(-180,315,840)),0,0,55⟩
/-- Rotation entry 2196 in the panel certificates modulo 61. -/
def e61_2196 : Entry := ⟨((-840,315,-180),(-360,-780,315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 2197 in the panel certificates modulo 61. -/
def e61_2197 : Entry := ⟨((-490,385,670),(770,310,385),(-65,770,-490)),4,0,2⟩
/-- Rotation entry 2198 in the panel certificates modulo 61. -/
def e61_2198 : Entry := ⟨((-10,910,-95),(895,-10,-190),(190,95,890)),4,0,5⟩
/-- Rotation entry 2199 in the panel certificates modulo 61. -/
def e61_2199 : Entry := ⟨((95,910,10),(890,-95,190),(190,-10,-895)),4,0,16⟩
/-- Rotation entry 2200 in the panel certificates modulo 61. -/
def e61_2200 : Entry := ⟨((720,132,549),(165,-900,0),(540,99,-732)),0,6,12⟩
/-- Rotation entry 2201 in the panel certificates modulo 61. -/
def e61_2201 : Entry := ⟨((-360,720,-435),(-840,-333,144),(45,-456,-792)),0,6,28⟩
/-- Rotation entry 2202 in the panel certificates modulo 61. -/
def e61_2202 : Entry := ⟨((540,675,-300),(720,-564,27),(165,252,864)),0,6,33⟩
/-- Rotation entry 2203 in the panel certificates modulo 61. -/
def e61_2203 : Entry := ⟨((645,216,612),(360,-837,-84),(-540,-300,675)),0,6,47⟩
/-- Rotation entry 2204 in the panel certificates modulo 61. -/
def e61_2204 : Entry := ⟨((385,-310,770),(-490,-770,-65),(-670,385,490)),4,0,25⟩
/-- Rotation entry 2205 in the panel certificates modulo 61. -/
def e61_2205 : Entry := ⟨((-655,622,-146),(-190,10,895),(610,671,122)),4,6,16⟩
/-- Rotation entry 2206 in the panel certificates modulo 61. -/
def e61_2206 : Entry := ⟨((-165,900,0),(900,165,0),(0,0,-915)),0,0,12⟩
/-- Rotation entry 2207 in the panel certificates modulo 61. -/
def e61_2207 : Entry := ⟨((435,360,720),(360,645,-540),(-720,540,165)),0,0,18⟩
/-- Rotation entry 2208 in the panel certificates modulo 61. -/
def e61_2208 : Entry := ⟨((95,910,10),(890,-95,190),(-190,10,895)),4,0,16⟩
/-- Rotation entry 2209 in the panel certificates modulo 61. -/
def e61_2209 : Entry := ⟨((-575,290,650),(-710,-175,-550),(-50,-850,335)),4,0,44⟩
/-- Rotation entry 2210 in the panel certificates modulo 61. -/
def e61_2210 : Entry := ⟨((300,864,27),(540,-165,-720),(675,-252,564)),0,5,28⟩
/-- Rotation entry 2211 in the panel certificates modulo 61. -/
def e61_2211 : Entry := ⟨((-315,840,-180),(-840,-261,252),(180,252,861)),0,5,57⟩
/-- Rotation entry 2212 in the panel certificates modulo 61. -/
def e61_2212 : Entry := ⟨((-840,180,315),(-180,483,-756),(315,756,408)),0,5,60⟩
/-- Rotation entry 2213 in the panel certificates modulo 61. -/
def e61_2213 : Entry := ⟨((-540,-165,720),(-675,-252,-564),(-300,864,-27)),0,6,22⟩
/-- Rotation entry 2214 in the panel certificates modulo 61. -/
def e61_2214 : Entry := ⟨((490,65,770),(305,-854,-122),(-710,-322,479)),4,5,22⟩
/-- Rotation entry 2215 in the panel certificates modulo 61. -/
def e61_2215 : Entry := ⟨((-550,673,286),(-650,-286,-577),(335,550,-650)),4,6,28⟩
/-- Rotation entry 2216 in the panel certificates modulo 61. -/
def e61_2216 : Entry := ⟨((0,915,0),(549,0,732),(-732,0,549)),0,2,0⟩
/-- Rotation entry 2217 in the panel certificates modulo 61. -/
def e61_2217 : Entry := ⟨((-645,540,-360),(612,675,-84),(-216,300,837)),0,2,22⟩
/-- Rotation entry 2218 in the panel certificates modulo 61. -/
def e61_2218 : Entry := ⟨((645,360,-540),(648,-315,564),(-36,780,477)),0,2,25⟩
/-- Rotation entry 2219 in the panel certificates modulo 61. -/
def e61_2219 : Entry := ⟨((-780,360,-315),(477,540,-564),(36,645,648)),0,2,46⟩
/-- Rotation entry 2220 in the panel certificates modulo 61. -/
def e61_2220 : Entry := ⟨((-675,540,-300),(252,-165,-864),(564,720,27)),0,2,47⟩
/-- Rotation entry 2221 in the panel certificates modulo 61. -/
def e61_2221 : Entry := ⟨((360,315,780),(699,360,-468),(-468,780,-99)),0,2,60⟩
/-- Rotation entry 2222 in the panel certificates modulo 61. -/
def e61_2222 : Entry := ⟨((-305,-610,610),(-610,-305,-610),(610,-610,-305)),3,0,0⟩
/-- Rotation entry 2223 in the panel certificates modulo 61. -/
def e61_2223 : Entry := ⟨((0,-732,-549),(915,0,0),(0,-549,732)),0,6,0⟩
/-- Rotation entry 2224 in the panel certificates modulo 61. -/
def e61_2224 : Entry := ⟨((540,-645,360),(720,360,-435),(-165,-540,-720)),0,0,4⟩
/-- Rotation entry 2225 in the panel certificates modulo 61. -/
def e61_2225 : Entry := ⟨((-720,-435,-360),(-540,360,645),(-165,720,-540)),0,0,10⟩
/-- Rotation entry 2226 in the panel certificates modulo 61. -/
def e61_2226 : Entry := ⟨((720,-540,-165),(-435,-360,-720),(-360,-645,540)),0,0,18⟩
/-- Rotation entry 2227 in the panel certificates modulo 61. -/
def e61_2227 : Entry := ⟨((360,-435,720),(540,720,165),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 2228 in the panel certificates modulo 61. -/
def e61_2228 : Entry := ⟨((0,-165,900),(915,0,0),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 2229 in the panel certificates modulo 61. -/
def e61_2229 : Entry := ⟨((300,-540,-675),(-675,300,-540),(-540,-675,300)),0,0,33⟩
/-- Rotation entry 2230 in the panel certificates modulo 61. -/
def e61_2230 : Entry := ⟨((45,-360,840),(-840,315,180),(-360,-780,-315)),0,0,36⟩
/-- Rotation entry 2231 in the panel certificates modulo 61. -/
def e61_2231 : Entry := ⟨((-360,-840,-45),(-780,315,360),(-315,180,-840)),0,0,42⟩
/-- Rotation entry 2232 in the panel certificates modulo 61. -/
def e61_2232 : Entry := ⟨((780,-360,315),(360,45,-840),(-315,-840,-180)),0,0,46⟩
/-- Rotation entry 2233 in the panel certificates modulo 61. -/
def e61_2233 : Entry := ⟨((300,-540,675),(540,675,300),(-675,300,540)),0,0,49⟩
/-- Rotation entry 2234 in the panel certificates modulo 61. -/
def e61_2234 : Entry := ⟨((540,-300,675),(675,540,-300),(300,-675,-540)),0,0,50⟩
/-- Rotation entry 2235 in the panel certificates modulo 61. -/
def e61_2235 : Entry := ⟨((-360,-780,315),(-840,315,-180),(45,-360,-840)),0,0,62⟩
/-- Rotation entry 2236 in the panel certificates modulo 61. -/
def e61_2236 : Entry := ⟨((10,-910,95),(895,-10,-190),(190,95,890)),4,0,5⟩
/-- Rotation entry 2237 in the panel certificates modulo 61. -/
def e61_2237 : Entry := ⟨((-175,-290,850),(550,650,335),(710,-575,-50)),4,0,11⟩
/-- Rotation entry 2238 in the panel certificates modulo 61. -/
def e61_2238 : Entry := ⟨((385,-670,-490),(770,490,-65),(310,-385,770)),4,0,17⟩
/-- Rotation entry 2239 in the panel certificates modulo 61. -/
def e61_2239 : Entry := ⟨((50,-710,-575),(335,550,-650),(-850,175,-290)),4,0,28⟩
/-- Rotation entry 2240 in the panel certificates modulo 61. -/
def e61_2240 : Entry := ⟨((610,-655,-190),(610,410,545),(-305,-490,710)),4,0,29⟩
/-- Rotation entry 2241 in the panel certificates modulo 61. -/
def e61_2241 : Entry := ⟨((-65,-910,-70),(70,65,-910),(910,-70,65)),4,0,32⟩
/-- Rotation entry 2242 in the panel certificates modulo 61. -/
def e61_2242 : Entry := ⟨((-10,-830,385),(785,190,430),(470,-335,-710)),4,0,35⟩
/-- Rotation entry 2243 in the panel certificates modulo 61. -/
def e61_2243 : Entry := ⟨((335,-470,-710),(190,785,-430),(-830,-10,-385)),4,0,40⟩
/-- Rotation entry 2244 in the panel certificates modulo 61. -/
def e61_2244 : Entry := ⟨((290,-575,-650),(175,710,-550),(-850,-50,-335)),4,0,53⟩
/-- Rotation entry 2245 in the panel certificates modulo 61. -/
def e61_2245 : Entry := ⟨((648,-315,564),(645,360,-540),(36,-780,-477)),0,2,25⟩
/-- Rotation entry 2246 in the panel certificates modulo 61. -/
def e61_2246 : Entry := ⟨((-813,-360,216),(-216,-45,-888),(360,-840,-45)),0,2,43⟩
/-- Rotation entry 2247 in the panel certificates modulo 61. -/
def e61_2247 : Entry := ⟨((-315,-360,780),(564,540,477),(648,-645,-36)),0,2,45⟩
/-- Rotation entry 2248 in the panel certificates modulo 61. -/
def e61_2248 : Entry := ⟨((252,-165,-864),(-675,540,-300),(-564,-720,-27)),0,2,47⟩
/-- Rotation entry 2249 in the panel certificates modulo 61. -/
def e61_2249 : Entry := ⟨((-756,-315,-408),(-180,840,-315),(483,-180,-756)),0,2,51⟩
/-- Rotation entry 2250 in the panel certificates modulo 61. -/
def e61_2250 : Entry := ⟨((-732,-549,0),(-540,720,-165),(-99,132,900)),0,4,25⟩
/-- Rotation entry 2251 in the panel certificates modulo 61. -/
def e61_2251 : Entry := ⟨((756,-483,180),(408,756,315),(-315,-180,840)),0,4,43⟩
/-- Rotation entry 2252 in the panel certificates modulo 61. -/
def e61_2252 : Entry := ⟨((-861,-252,180),(-252,261,-840),(180,-840,-315)),0,4,45⟩
/-- Rotation entry 2253 in the panel certificates modulo 61. -/
def e61_2253 : Entry := ⟨((252,-261,-840),(-861,-252,-180),(180,-840,315)),0,4,51⟩
/-- Rotation entry 2254 in the panel certificates modulo 61. -/
def e61_2254 : Entry := ⟨((-734,-538,95),(-545,710,-190),(-38,209,890)),4,4,58⟩
/-- Rotation entry 2255 in the panel certificates modulo 61. -/
def e61_2255 : Entry := ⟨((-305,-610,-610),(-610,-305,610),(-610,610,-305)),4,0,0⟩
/-- Rotation entry 2256 in the panel certificates modulo 61. -/
def e61_2256 : Entry := ⟨((305,-610,610),(-122,610,671),(-854,-305,122)),2,3,0⟩
/-- Rotation entry 2257 in the panel certificates modulo 61. -/
def e61_2257 : Entry := ⟨((-671,-122,-610),(122,854,-305),(610,-305,-610)),2,4,0⟩
/-- Rotation entry 2258 in the panel certificates modulo 61. -/
def e61_2258 : Entry := ⟨((-360,315,-780),(840,180,-315),(45,-840,-360)),0,0,35⟩
/-- Rotation entry 2259 in the panel certificates modulo 61. -/
def e61_2259 : Entry := ⟨((315,-840,-180),(360,-45,840),(780,360,-315)),0,0,39⟩
/-- Rotation entry 2260 in the panel certificates modulo 61. -/
def e61_2260 : Entry := ⟨((-840,-45,-360),(-180,840,315),(-315,-360,780)),0,0,45⟩
/-- Rotation entry 2261 in the panel certificates modulo 61. -/
def e61_2261 : Entry := ⟨((290,-370,-785),(865,190,230),(70,-815,410)),2,0,17⟩
/-- Rotation entry 2262 in the panel certificates modulo 61. -/
def e61_2262 : Entry := ⟨((-770,-65,-490),(385,490,-670),(310,-770,-385)),2,0,20⟩
/-- Rotation entry 2263 in the panel certificates modulo 61. -/
def e61_2263 : Entry := ⟨((385,-710,-430),(10,-470,785),(-830,-335,-190)),2,0,32⟩
/-- Rotation entry 2264 in the panel certificates modulo 61. -/
def e61_2264 : Entry := ⟨((-50,-335,-850),(575,650,-290),(-710,550,-175)),2,0,40⟩
/-- Rotation entry 2265 in the panel certificates modulo 61. -/
def e61_2265 : Entry := ⟨((430,-710,-385),(785,470,10),(190,-335,830)),2,0,47⟩
/-- Rotation entry 2266 in the panel certificates modulo 61. -/
def e61_2266 : Entry := ⟨((-290,-850,-175),(-575,50,710),(-650,335,-550)),4,0,18⟩
/-- Rotation entry 2267 in the panel certificates modulo 61. -/
def e61_2267 : Entry := ⟨((-290,-865,-70),(-785,230,410),(370,-190,815)),4,0,55⟩
/-- Rotation entry 2268 in the panel certificates modulo 61. -/
def e61_2268 : Entry := ⟨((720,-540,-165),(-27,-300,864),(-564,-675,-252)),0,2,18⟩
/-- Rotation entry 2269 in the panel certificates modulo 61. -/
def e61_2269 : Entry := ⟨((-132,-900,99),(549,0,732),(720,-165,-540)),0,2,20⟩
/-- Rotation entry 2270 in the panel certificates modulo 61. -/
def e61_2270 : Entry := ⟨((-645,-540,-360),(-216,-300,837),(612,-675,-84)),0,2,28⟩
/-- Rotation entry 2271 in the panel certificates modulo 61. -/
def e61_2271 : Entry := ⟨((-300,-540,-675),(216,645,-612),(-837,360,84)),0,2,32⟩
/-- Rotation entry 2272 in the panel certificates modulo 61. -/
def e61_2272 : Entry := ⟨((-435,-720,-360),(-144,-333,840),(-792,456,45)),0,4,20⟩
/-- Rotation entry 2273 in the panel certificates modulo 61. -/
def e61_2273 : Entry := ⟨((84,-837,-360),(612,-216,645),(675,300,-540)),0,4,32⟩
/-- Rotation entry 2274 in the panel certificates modulo 61. -/
def e61_2274 : Entry := ⟨((-315,-180,840),(756,-483,180),(-408,-756,-315)),0,4,43⟩
/-- Rotation entry 2275 in the panel certificates modulo 61. -/
def e61_2275 : Entry := ⟨((-252,-864,165),(675,-300,-540),(564,-27,720)),0,4,49⟩
/-- Rotation entry 2276 in the panel certificates modulo 61. -/
def e61_2276 : Entry := ⟨((-861,-252,-180),(-252,261,840),(-180,840,-315)),0,4,51⟩
/-- Rotation entry 2277 in the panel certificates modulo 61. -/
def e61_2277 : Entry := ⟨((286,-650,-577),(550,-335,650),(673,550,-286)),2,2,5⟩
/-- Rotation entry 2278 in the panel certificates modulo 61. -/
def e61_2278 : Entry := ⟨((598,-650,239),(-575,-290,650),(-386,-575,-598)),2,2,55⟩
/-- Rotation entry 2279 in the panel certificates modulo 61. -/
def e61_2279 : Entry := ⟨((70,-290,-865),(410,785,-230),(815,-370,190)),2,0,35⟩
/-- Rotation entry 2280 in the panel certificates modulo 61. -/
def e61_2280 : Entry := ⟨((10,-785,470),(385,430,710),(-830,190,335)),2,0,50⟩
/-- Rotation entry 2281 in the panel certificates modulo 61. -/
def e61_2281 : Entry := ⟨((655,-410,-490),(-190,545,-710),(-610,-610,-305)),2,0,53⟩
/-- Rotation entry 2282 in the panel certificates modulo 61. -/
def e61_2282 : Entry := ⟨((132,-720,-549),(-99,540,-732),(900,165,0)),0,2,12⟩
/-- Rotation entry 2283 in the panel certificates modulo 61. -/
def e61_2283 : Entry := ⟨((550,-335,650),(-286,650,577),(-673,-550,286)),2,2,5⟩
/-- Rotation entry 2284 in the panel certificates modulo 61. -/
def e61_2284 : Entry := ⟨((-874,-190,193),(-230,865,-190),(143,230,874)),2,2,11⟩
/-- Rotation entry 2285 in the panel certificates modulo 61. -/
def e61_2285 : Entry := ⟨((-550,-650,-335),(-175,-290,850),(-710,575,50)),4,0,11⟩
/-- Rotation entry 2286 in the panel certificates modulo 61. -/
def e61_2286 : Entry := ⟨((-290,-175,-850),(-650,-550,335),(575,-710,-50)),4,0,20⟩
/-- Rotation entry 2287 in the panel certificates modulo 61. -/
def e61_2287 : Entry := ⟨((-710,-385,-430),(-335,830,-190),(-470,-10,785)),4,0,50⟩
/-- Rotation entry 2288 in the panel certificates modulo 61. -/
def e61_2288 : Entry := ⟨((-837,-360,84),(-300,540,-675),(-216,645,612)),0,2,49⟩
/-- Rotation entry 2289 in the panel certificates modulo 61. -/
def e61_2289 : Entry := ⟨((-290,-850,-175),(575,-50,-710),(-650,335,-550)),4,0,18⟩
/-- Rotation entry 2290 in the panel certificates modulo 61. -/
def e61_2290 : Entry := ⟨((286,-673,-550),(577,-286,650),(650,550,-335)),4,4,20⟩
/-- Rotation entry 2291 in the panel certificates modulo 61. -/
def e61_2291 : Entry := ⟨((-490,-710,-305),(-410,545,-610),(-655,190,610)),4,0,12⟩
/-- Rotation entry 2292 in the panel certificates modulo 61. -/
def e61_2292 : Entry := ⟨((-710,-175,-550),(-575,290,650),(50,850,-335)),4,0,44⟩
/-- Rotation entry 2293 in the panel certificates modulo 61. -/
def e61_2293 : Entry := ⟨((756,-408,-315),(-180,315,-840),(-483,-756,-180)),0,4,41⟩
/-- Rotation entry 2294 in the panel certificates modulo 61. -/
def e61_2294 : Entry := ⟨((-577,286,-650),(650,550,-335),(286,-673,-550)),4,4,20⟩
/-- Rotation entry 2295 in the panel certificates modulo 61. -/
def e61_2295 : Entry := ⟨((360,-780,-315),(840,315,180),(45,360,-840)),0,0,37⟩
/-- Rotation entry 2296 in the panel certificates modulo 61. -/
def e61_2296 : Entry := ⟨((-850,175,-290),(50,-710,-575),(-335,-550,650)),4,0,28⟩
/-- Rotation entry 2297 in the panel certificates modulo 61. -/
def e61_2297 : Entry := ⟨((-910,-65,70),(65,70,910),(-70,910,-65)),4,0,47⟩
/-- Rotation entry 2298 in the panel certificates modulo 61. -/
def e61_2298 : Entry := ⟨((-477,-564,-540),(780,-315,-360),(-36,648,-645)),0,4,42⟩
/-- Rotation entry 2299 in the panel certificates modulo 61. -/
def e61_2299 : Entry := ⟨((-490,-710,-305),(410,-545,610),(-655,190,610)),4,0,12⟩
/-- Rotation entry 2300 in the panel certificates modulo 61. -/
def e61_2300 : Entry := ⟨((-385,-830,10),(710,-335,-470),(430,-190,785)),4,0,43⟩
/-- Rotation entry 2301 in the panel certificates modulo 61. -/
def e61_2301 : Entry := ⟨((144,333,-840),(-792,456,45),(-435,-720,-360)),0,4,20⟩
/-- Rotation entry 2302 in the panel certificates modulo 61. -/
def e61_2302 : Entry := ⟨((-710,-490,305),(-545,410,-610),(190,-655,-610)),4,0,1⟩
/-- Rotation entry 2303 in the panel certificates modulo 61. -/
def e61_2303 : Entry := ⟨((490,-670,-385),(770,385,310),(-65,-490,770)),4,0,4⟩
/-- Rotation entry 2304 in the panel certificates modulo 61. -/
def e61_2304 : Entry := ⟨((175,-850,290),(-710,50,575),(-550,-335,-650)),4,0,9⟩
/-- Rotation entry 2305 in the panel certificates modulo 61. -/
def e61_2305 : Entry := ⟨((-290,-865,-70),(-370,190,-815),(785,-230,-410)),4,0,55⟩
/-- Rotation entry 2306 in the panel certificates modulo 61. -/
def e61_2306 : Entry := ⟨((470,-710,-335),(785,430,190),(10,-385,830)),4,0,62⟩
/-- Rotation entry 2307 in the panel certificates modulo 61. -/
def e61_2307 : Entry := ⟨((-531,-192,-720),(192,819,-360),(-720,360,435)),0,4,8⟩
/-- Rotation entry 2308 in the panel certificates modulo 61. -/
def e61_2308 : Entry := ⟨((165,-720,-540),(864,-27,300),(-252,-564,675)),0,4,11⟩
/-- Rotation entry 2309 in the panel certificates modulo 61. -/
def e61_2309 : Entry := ⟨((-756,408,315),(-180,315,-840),(-483,-756,-180)),0,4,41⟩
/-- Rotation entry 2310 in the panel certificates modulo 61. -/
def e61_2310 : Entry := ⟨((-648,-36,645),(315,780,360),(564,-477,540)),0,4,44⟩
/-- Rotation entry 2311 in the panel certificates modulo 61. -/
def e61_2311 : Entry := ⟨((-890,95,-190),(-38,734,545),(-209,-538,710)),4,4,16⟩
/-- Rotation entry 2312 in the panel certificates modulo 61. -/
def e61_2312 : Entry := ⟨((0,-915,0),(-732,0,-549),(-549,0,732)),0,3,0⟩
/-- Rotation entry 2313 in the panel certificates modulo 61. -/
def e61_2313 : Entry := ⟨((-540,360,645),(-720,-435,-360),(165,-720,540)),0,0,10⟩
/-- Rotation entry 2314 in the panel certificates modulo 61. -/
def e61_2314 : Entry := ⟨((0,165,900),(915,0,0),(0,-900,165)),0,0,29⟩
/-- Rotation entry 2315 in the panel certificates modulo 61. -/
def e61_2315 : Entry := ⟨((-360,-315,780),(-840,180,-315),(-45,-840,-360)),0,0,38⟩
/-- Rotation entry 2316 in the panel certificates modulo 61. -/
def e61_2316 : Entry := ⟨((180,-840,315),(-315,-360,-780),(840,45,-360)),0,0,51⟩
/-- Rotation entry 2317 in the panel certificates modulo 61. -/
def e61_2317 : Entry := ⟨((360,45,840),(-780,360,315),(-315,-840,180)),0,0,52⟩
/-- Rotation entry 2318 in the panel certificates modulo 61. -/
def e61_2318 : Entry := ⟨((655,190,610),(490,-710,-305),(-410,-545,610)),1,0,1⟩
/-- Rotation entry 2319 in the panel certificates modulo 61. -/
def e61_2319 : Entry := ⟨((-410,-815,70),(-785,370,-290),(-230,190,865)),1,0,5⟩
/-- Rotation entry 2320 in the panel certificates modulo 61. -/
def e61_2320 : Entry := ⟨((-65,-770,490),(490,385,670),(-770,310,385)),1,0,11⟩
/-- Rotation entry 2321 in the panel certificates modulo 61. -/
def e61_2321 : Entry := ⟨((-190,-655,-610),(-710,490,-305),(-545,-410,610)),1,0,12⟩
/-- Rotation entry 2322 in the panel certificates modulo 61. -/
def e61_2322 : Entry := ⟨((-190,-895,-10),(-890,190,-95),(-95,10,910)),1,0,14⟩
/-- Rotation entry 2323 in the panel certificates modulo 61. -/
def e61_2323 : Entry := ⟨((370,-785,-290),(-190,230,-865),(-815,-410,70)),1,0,22⟩
/-- Rotation entry 2324 in the panel certificates modulo 61. -/
def e61_2324 : Entry := ⟨((830,-190,335),(-10,785,470),(-385,-430,710)),1,0,31⟩
/-- Rotation entry 2325 in the panel certificates modulo 61. -/
def e61_2325 : Entry := ⟨((70,-65,910),(-65,910,70),(910,70,-65)),1,0,33⟩
/-- Rotation entry 2326 in the panel certificates modulo 61. -/
def e61_2326 : Entry := ⟨((-335,-50,850),(-650,-575,-290),(550,-710,175)),1,0,35⟩
/-- Rotation entry 2327 in the panel certificates modulo 61. -/
def e61_2327 : Entry := ⟨((290,-865,-70),(370,190,-815),(785,230,410)),1,0,54⟩
/-- Rotation entry 2328 in the panel certificates modulo 61. -/
def e61_2328 : Entry := ⟨((-575,-650,-290),(50,335,-850),(710,-550,-175)),1,0,58⟩
/-- Rotation entry 2329 in the panel certificates modulo 61. -/
def e61_2329 : Entry := ⟨((70,-290,865),(-815,370,190),(410,785,230)),1,0,61⟩
/-- Rotation entry 2330 in the panel certificates modulo 61. -/
def e61_2330 : Entry := ⟨((-410,-545,-610),(-490,710,-305),(-655,-190,610)),2,0,1⟩
/-- Rotation entry 2331 in the panel certificates modulo 61. -/
def e61_2331 : Entry := ⟨((-10,-910,-95),(-190,95,-890),(-895,-10,190)),2,0,9⟩
/-- Rotation entry 2332 in the panel certificates modulo 61. -/
def e61_2332 : Entry := ⟨((-410,70,815),(785,290,370),(230,-865,190)),2,0,11⟩
/-- Rotation entry 2333 in the panel certificates modulo 61. -/
def e61_2333 : Entry := ⟨((545,410,610),(710,-490,-305),(-190,-655,610)),2,0,12⟩
/-- Rotation entry 2334 in the panel certificates modulo 61. -/
def e61_2334 : Entry := ⟨((-335,550,650),(850,175,290),(-50,-710,575)),2,0,22⟩
/-- Rotation entry 2335 in the panel certificates modulo 61. -/
def e61_2335 : Entry := ⟨((-910,65,70),(-65,70,-910),(-70,-910,-65)),2,0,31⟩
/-- Rotation entry 2336 in the panel certificates modulo 61. -/
def e61_2336 : Entry := ⟨((10,-470,785),(385,-710,-430),(830,335,190)),2,0,32⟩
/-- Rotation entry 2337 in the panel certificates modulo 61. -/
def e61_2337 : Entry := ⟨((190,-830,335),(430,385,710),(785,-10,-470)),2,0,33⟩
/-- Rotation entry 2338 in the panel certificates modulo 61. -/
def e61_2338 : Entry := ⟨((10,385,830),(-785,430,-190),(-470,-710,335)),2,0,37⟩
/-- Rotation entry 2339 in the panel certificates modulo 61. -/
def e61_2339 : Entry := ⟨((-545,190,710),(610,610,305),(-410,655,-490)),2,0,54⟩
/-- Rotation entry 2340 in the panel certificates modulo 61. -/
def e61_2340 : Entry := ⟨((290,-70,865),(785,410,-230),(-370,815,190)),2,0,58⟩
/-- Rotation entry 2341 in the panel certificates modulo 61. -/
def e61_2341 : Entry := ⟨((300,-216,837),(675,612,-84),(-540,645,360)),0,5,5⟩
/-- Rotation entry 2342 in the panel certificates modulo 61. -/
def e61_2342 : Entry := ⟨((360,-315,780),(645,648,-36),(-540,564,477)),0,5,35⟩
/-- Rotation entry 2343 in the panel certificates modulo 61. -/
def e61_2343 : Entry := ⟨((-540,-477,564),(-645,-36,-648),(360,-780,-315)),0,5,37⟩
/-- Rotation entry 2344 in the panel certificates modulo 61. -/
def e61_2344 : Entry := ⟨((315,-756,-408),(840,180,315),(-180,-483,756)),0,5,61⟩
/-- Rotation entry 2345 in the panel certificates modulo 61. -/
def e61_2345 : Entry := ⟨((-410,-161,802),(490,670,385),(655,-602,214)),1,5,9⟩
/-- Rotation entry 2346 in the panel certificates modulo 61. -/
def e61_2346 : Entry := ⟨((-850,-238,241),(-290,175,-850),(175,-866,-238)),2,5,14⟩
/-- Rotation entry 2347 in the panel certificates modulo 61. -/
def e61_2347 : Entry := ⟨((-180,-315,-840),(840,-360,-45),(-315,-780,360)),0,0,54⟩
/-- Rotation entry 2348 in the panel certificates modulo 61. -/
def e61_2348 : Entry := ⟨((-95,-890,-190),(10,190,-895),(910,-95,-10)),2,0,25⟩
/-- Rotation entry 2349 in the panel certificates modulo 61. -/
def e61_2349 : Entry := ⟨((-785,-230,410),(370,190,815),(-290,865,-70)),2,0,44⟩
/-- Rotation entry 2350 in the panel certificates modulo 61. -/
def e61_2350 : Entry := ⟨((540,-645,-360),(-477,36,-780),(-564,-648,315)),0,4,5⟩
/-- Rotation entry 2351 in the panel certificates modulo 61. -/
def e61_2351 : Entry := ⟨((-840,-180,315),(-261,-252,-840),(252,-861,180)),0,4,35⟩
/-- Rotation entry 2352 in the panel certificates modulo 61. -/
def e61_2352 : Entry := ⟨((610,-305,610),(-671,-122,610),(-122,-854,-305)),1,4,0⟩
/-- Rotation entry 2353 in the panel certificates modulo 61. -/
def e61_2353 : Entry := ⟨((610,-671,122),(-305,-122,854),(-610,-610,-305)),2,5,0⟩
/-- Rotation entry 2354 in the panel certificates modulo 61. -/
def e61_2354 : Entry := ⟨((-360,-540,-645),(-720,-165,540),(435,-720,360)),0,0,14⟩
/-- Rotation entry 2355 in the panel certificates modulo 61. -/
def e61_2355 : Entry := ⟨((-490,-385,670),(-770,310,-385),(-65,-770,-490)),2,0,10⟩
/-- Rotation entry 2356 in the panel certificates modulo 61. -/
def e61_2356 : Entry := ⟨((-650,-575,290),(335,50,850),(-550,710,175)),2,0,61⟩
/-- Rotation entry 2357 in the panel certificates modulo 61. -/
def e61_2357 : Entry := ⟨((-710,-490,-305),(-190,655,-610),(-545,410,610)),3,0,1⟩
/-- Rotation entry 2358 in the panel certificates modulo 61. -/
def e61_2358 : Entry := ⟨((50,-575,710),(335,-650,-550),(850,290,175)),3,0,25⟩
/-- Rotation entry 2359 in the panel certificates modulo 61. -/
def e61_2359 : Entry := ⟨((-305,-610,610),(490,410,655),(-710,545,190)),3,0,35⟩
/-- Rotation entry 2360 in the panel certificates modulo 61. -/
def e61_2360 : Entry := ⟨((385,-430,-710),(830,190,335),(-10,-785,470)),3,0,47⟩
/-- Rotation entry 2361 in the panel certificates modulo 61. -/
def e61_2361 : Entry := ⟨((-785,-190,430),(-470,335,-710),(10,830,385)),3,0,61⟩
/-- Rotation entry 2362 in the panel certificates modulo 61. -/
def e61_2362 : Entry := ⟨((612,-216,645),(84,-837,-360),(-675,-300,540)),0,4,32⟩
/-- Rotation entry 2363 in the panel certificates modulo 61. -/
def e61_2363 : Entry := ⟨((190,10,895),(-890,-95,190),(95,-910,-10)),1,0,17⟩
/-- Rotation entry 2364 in the panel certificates modulo 61. -/
def e61_2364 : Entry := ⟨((550,-710,175),(-650,-575,-290),(-335,-50,850)),1,0,35⟩
/-- Rotation entry 2365 in the panel certificates modulo 61. -/
def e61_2365 : Entry := ⟨((408,-819,0),(0,0,-915),(819,408,0)),0,4,1⟩
/-- Rotation entry 2366 in the panel certificates modulo 61. -/
def e61_2366 : Entry := ⟨((-531,-192,720),(-720,360,-435),(192,819,360)),0,4,9⟩
/-- Rotation entry 2367 in the panel certificates modulo 61. -/
def e61_2367 : Entry := ⟨((-886,223,50),(-127,-314,-850),(-190,-830,335)),3,4,32⟩
/-- Rotation entry 2368 in the panel certificates modulo 61. -/
def e61_2368 : Entry := ⟨((-854,122,-305),(305,610,-610),(122,-671,-610)),3,4,0⟩
/-- Rotation entry 2369 in the panel certificates modulo 61. -/
def e61_2369 : Entry := ⟨((-175,-550,710),(850,-335,-50),(-290,-650,-575)),1,0,39⟩
/-- Rotation entry 2370 in the panel certificates modulo 61. -/
def e61_2370 : Entry := ⟨((-230,-785,-410),(190,370,-815),(865,-290,70)),1,0,53⟩
/-- Rotation entry 2371 in the panel certificates modulo 61. -/
def e61_2371 : Entry := ⟨((300,-675,-540),(837,84,360),(-216,-612,645)),0,4,50⟩
/-- Rotation entry 2372 in the panel certificates modulo 61. -/
def e61_2372 : Entry := ⟨((-799,-118,-430),(-382,-274,785),(230,-865,-190)),1,4,10⟩
/-- Rotation entry 2373 in the panel certificates modulo 61. -/
def e61_2373 : Entry := ⟨((-671,-122,610),(610,-305,610),(122,854,305)),1,4,0⟩
/-- Rotation entry 2374 in the panel certificates modulo 61. -/
def e61_2374 : Entry := ⟨((410,-655,-490),(610,610,-305),(545,-190,710)),1,0,44⟩
/-- Rotation entry 2375 in the panel certificates modulo 61. -/
def e61_2375 : Entry := ⟨((-865,290,-70),(-190,-370,815),(-230,-785,-410)),1,0,53⟩
/-- Rotation entry 2376 in the panel certificates modulo 61. -/
def e61_2376 : Entry := ⟨((-826,-82,-385),(-95,910,10),(-382,-49,830)),1,4,17⟩
/-- Rotation entry 2377 in the panel certificates modulo 61. -/
def e61_2377 : Entry := ⟨((-550,-175,710),(335,-850,50),(-650,-290,-575)),1,0,62⟩
/-- Rotation entry 2378 in the panel certificates modulo 61. -/
def e61_2378 : Entry := ⟨((-305,-610,610),(122,-671,-610),(-854,122,-305)),3,4,0⟩
/-- Rotation entry 2379 in the panel certificates modulo 61. -/
def e61_2379 : Entry := ⟨((540,-645,360),(720,360,-435),(165,540,720)),0,0,4⟩
/-- Rotation entry 2380 in the panel certificates modulo 61. -/
def e61_2380 : Entry := ⟨((0,900,165),(-915,0,0),(0,-165,900)),0,0,30⟩
/-- Rotation entry 2381 in the panel certificates modulo 61. -/
def e61_2381 : Entry := ⟨((410,70,815),(785,-290,-370),(230,865,-190)),3,0,2⟩
/-- Rotation entry 2382 in the panel certificates modulo 61. -/
def e61_2382 : Entry := ⟨((-410,815,70),(-230,-190,865),(785,370,290)),3,0,9⟩
/-- Rotation entry 2383 in the panel certificates modulo 61. -/
def e61_2383 : Entry := ⟨((190,-10,895),(-95,-910,10),(-890,95,190)),3,0,15⟩
/-- Rotation entry 2384 in the panel certificates modulo 61. -/
def e61_2384 : Entry := ⟨((470,10,785),(335,-830,-190),(710,385,-430)),3,0,31⟩
/-- Rotation entry 2385 in the panel certificates modulo 61. -/
def e61_2385 : Entry := ⟨((-410,-490,655),(-545,710,190),(610,305,610)),3,0,40⟩
/-- Rotation entry 2386 in the panel certificates modulo 61. -/
def e61_2386 : Entry := ⟨((710,-335,470),(-430,190,785),(385,830,10)),3,0,53⟩
/-- Rotation entry 2387 in the panel certificates modulo 61. -/
def e61_2387 : Entry := ⟨((545,190,710),(410,655,-490),(-610,610,305)),3,0,55⟩
/-- Rotation entry 2388 in the panel certificates modulo 61. -/
def e61_2388 : Entry := ⟨((190,815,370),(865,-70,-290),(-230,410,-785)),3,0,57⟩
/-- Rotation entry 2389 in the panel certificates modulo 61. -/
def e61_2389 : Entry := ⟨((-490,655,410),(305,610,-610),(710,190,545)),3,0,59⟩
/-- Rotation entry 2390 in the panel certificates modulo 61. -/
def e61_2390 : Entry := ⟨((-70,865,290),(-410,230,-785),(815,190,-370)),3,0,62⟩
/-- Rotation entry 2391 in the panel certificates modulo 61. -/
def e61_2391 : Entry := ⟨((531,720,192),(720,-435,-360),(-192,360,-819)),0,3,3⟩
/-- Rotation entry 2392 in the panel certificates modulo 61. -/
def e61_2392 : Entry := ⟨((732,0,549),(540,-165,-720),(99,900,-132)),0,3,28⟩
/-- Rotation entry 2393 in the panel certificates modulo 61. -/
def e61_2393 : Entry := ⟨((-300,540,675),(-216,645,-612),(837,360,84)),0,3,33⟩
/-- Rotation entry 2394 in the panel certificates modulo 61. -/
def e61_2394 : Entry := ⟨((315,840,180),(-756,180,483),(408,-315,756)),0,3,46⟩
/-- Rotation entry 2395 in the panel certificates modulo 61. -/
def e61_2395 : Entry := ⟨((864,165,-252),(300,-540,675),(27,720,564)),0,3,49⟩
/-- Rotation entry 2396 in the panel certificates modulo 61. -/
def e61_2396 : Entry := ⟨((333,720,456),(-840,360,45),(144,435,-792)),0,3,54⟩
/-- Rotation entry 2397 in the panel certificates modulo 61. -/
def e61_2397 : Entry := ⟨((180,840,-315),(-756,315,408),(483,180,756)),0,3,58⟩
/-- Rotation entry 2398 in the panel certificates modulo 61. -/
def e61_2398 : Entry := ⟨((45,840,-360),(-888,-45,-216),(-216,360,813)),0,3,60⟩
/-- Rotation entry 2399 in the panel certificates modulo 61. -/
def e61_2399 : Entry := ⟨((-408,819,0),(819,408,0),(0,0,915)),0,4,1⟩
/-- Rotation entry 2400 in the panel certificates modulo 61. -/
def e61_2400 : Entry := ⟨((132,99,900),(-549,732,0),(-720,-540,165)),0,4,16⟩
/-- Rotation entry 2401 in the panel certificates modulo 61. -/
def e61_2401 : Entry := ⟨((-648,564,315),(-645,-540,-360),(-36,-477,780)),0,4,28⟩
/-- Rotation entry 2402 in the panel certificates modulo 61. -/
def e61_2402 : Entry := ⟨((-564,27,720),(-252,-864,-165),(-675,300,-540)),0,4,33⟩
/-- Rotation entry 2403 in the panel certificates modulo 61. -/
def e61_2403 : Entry := ⟨((-360,-45,840),(-813,-216,-360),(216,-888,45)),0,4,46⟩
/-- Rotation entry 2404 in the panel certificates modulo 61. -/
def e61_2404 : Entry := ⟨((252,864,-165),(675,-300,-540),(564,-27,720)),0,4,49⟩
/-- Rotation entry 2405 in the panel certificates modulo 61. -/
def e61_2405 : Entry := ⟨((648,36,645),(-315,-780,360),(564,-477,-540)),0,4,54⟩
/-- Rotation entry 2406 in the panel certificates modulo 61. -/
def e61_2406 : Entry := ⟨((-144,792,435),(333,456,-720),(-840,45,-360)),0,4,58⟩
/-- Rotation entry 2407 in the panel certificates modulo 61. -/
def e61_2407 : Entry := ⟨((165,900,0),(720,-132,-549),(540,-99,732)),0,6,1⟩
/-- Rotation entry 2408 in the panel certificates modulo 61. -/
def e61_2408 : Entry := ⟨((-300,837,-216),(675,84,-612),(540,360,645)),0,6,3⟩
/-- Rotation entry 2409 in the panel certificates modulo 61. -/
def e61_2409 : Entry := ⟨((-360,-84,837),(-540,-675,-300),(-645,612,-216)),0,6,49⟩
/-- Rotation entry 2410 in the panel certificates modulo 61. -/
def e61_2410 : Entry := ⟨((-45,-216,888),(-360,-813,-216),(840,-360,-45)),0,6,54⟩
/-- Rotation entry 2411 in the panel certificates modulo 61. -/
def e61_2411 : Entry := ⟨((840,-45,360),(360,216,-813),(-45,888,216)),0,6,58⟩
/-- Rotation entry 2412 in the panel certificates modulo 61. -/
def e61_2412 : Entry := ⟨((-545,410,610),(454,785,-122),(578,-230,671)),3,3,1⟩
/-- Rotation entry 2413 in the panel certificates modulo 61. -/
def e61_2413 : Entry := ⟨((190,-193,874),(865,-190,-230),(-230,-874,-143)),3,6,16⟩
/-- Rotation entry 2414 in the panel certificates modulo 61. -/
def e61_2414 : Entry := ⟨((-70,-287,866),(-410,-766,-287),(815,-410,-70)),3,6,28⟩
/-- Rotation entry 2415 in the panel certificates modulo 61. -/
def e61_2415 : Entry := ⟨((-305,854,-122),(-610,-305,-610),(610,122,-671)),3,6,0⟩
/-- Rotation entry 2416 in the panel certificates modulo 61. -/
def e61_2416 : Entry := ⟨((-720,435,360),(-540,-360,-645),(165,720,-540)),0,0,3⟩
/-- Rotation entry 2417 in the panel certificates modulo 61. -/
def e61_2417 : Entry := ⟨((-410,815,70),(785,370,290),(-230,-190,865)),3,0,9⟩
/-- Rotation entry 2418 in the panel certificates modulo 61. -/
def e61_2418 : Entry := ⟨((190,890,-95),(-10,-95,-910),(-895,190,-10)),3,0,11⟩
/-- Rotation entry 2419 in the panel certificates modulo 61. -/
def e61_2419 : Entry := ⟨((-10,385,830),(-785,-430,190),(470,-710,335)),3,0,36⟩
/-- Rotation entry 2420 in the panel certificates modulo 61. -/
def e61_2420 : Entry := ⟨((-70,865,290),(815,190,-370),(-410,230,-785)),3,0,62⟩
/-- Rotation entry 2421 in the panel certificates modulo 61. -/
def e61_2421 : Entry := ⟨((-216,-45,888),(360,-840,45),(813,360,216)),0,3,53⟩
/-- Rotation entry 2422 in the panel certificates modulo 61. -/
def e61_2422 : Entry := ⟨((-36,-477,780),(648,-564,-315),(-645,-540,-360)),0,4,28⟩
/-- Rotation entry 2423 in the panel certificates modulo 61. -/
def e61_2423 : Entry := ⟨((792,144,435),(456,-333,-720),(-45,-840,360)),0,4,60⟩
/-- Rotation entry 2424 in the panel certificates modulo 61. -/
def e61_2424 : Entry := ⟨((-435,-144,792),(-720,-333,-456),(360,-840,45)),0,6,53⟩
/-- Rotation entry 2425 in the panel certificates modulo 61. -/
def e61_2425 : Entry := ⟨((-287,410,766),(70,815,-410),(-866,-70,-287)),3,3,16⟩
/-- Rotation entry 2426 in the panel certificates modulo 61. -/
def e61_2426 : Entry := ⟨((-70,-287,866),(815,-410,-70),(-410,-766,-287)),3,6,28⟩
/-- Rotation entry 2427 in the panel certificates modulo 61. -/
def e61_2427 : Entry := ⟨((-410,818,1),(-545,-274,682),(610,305,610)),3,6,46⟩
/-- Rotation entry 2428 in the panel certificates modulo 61. -/
def e61_2428 : Entry := ⟨((-165,540,720),(540,645,-360),(720,-360,435)),0,0,9⟩
/-- Rotation entry 2429 in the panel certificates modulo 61. -/
def e61_2429 : Entry := ⟨((-540,675,300),(-675,-300,-540),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 2430 in the panel certificates modulo 61. -/
def e61_2430 : Entry := ⟨((175,710,550),(-850,-50,335),(290,-575,650)),3,0,43⟩
/-- Rotation entry 2431 in the panel certificates modulo 61. -/
def e61_2431 : Entry := ⟨((-190,-710,545),(-655,490,410),(610,305,610)),3,0,46⟩
/-- Rotation entry 2432 in the panel certificates modulo 61. -/
def e61_2432 : Entry := ⟨((-190,-335,830),(-430,-710,-385),(785,-470,-10)),3,0,50⟩
/-- Rotation entry 2433 in the panel certificates modulo 61. -/
def e61_2433 : Entry := ⟨((-549,0,732),(-720,165,-540),(-132,-900,-99)),0,3,19⟩
/-- Rotation entry 2434 in the panel certificates modulo 61. -/
def e61_2434 : Entry := ⟨((864,-27,300),(165,-720,-540),(-252,-564,675)),0,4,11⟩
/-- Rotation entry 2435 in the panel certificates modulo 61. -/
def e61_2435 : Entry := ⟨((840,-45,360),(333,456,-720),(144,-792,-435)),0,4,58⟩
/-- Rotation entry 2436 in the panel certificates modulo 61. -/
def e61_2436 : Entry := ⟨((-165,720,540),(-900,-132,-99),(0,-549,732)),0,6,11⟩
/-- Rotation entry 2437 in the panel certificates modulo 61. -/
def e61_2437 : Entry := ⟨((-720,531,192),(435,720,-360),(360,192,819)),0,6,19⟩
/-- Rotation entry 2438 in the panel certificates modulo 61. -/
def e61_2438 : Entry := ⟨((-360,-84,837),(-645,612,-216),(-540,-675,-300)),0,6,49⟩
/-- Rotation entry 2439 in the panel certificates modulo 61. -/
def e61_2439 : Entry := ⟨((694,410,433),(470,-785,-10),(-367,-230,806)),3,3,49⟩
/-- Rotation entry 2440 in the panel certificates modulo 61. -/
def e61_2440 : Entry := ⟨((122,-305,854),(-550,-710,-175),(-721,490,278)),3,3,60⟩
/-- Rotation entry 2441 in the panel certificates modulo 61. -/
def e61_2441 : Entry := ⟨((734,463,290),(-337,766,-370),(430,-190,-785)),3,4,53⟩
/-- Rotation entry 2442 in the panel certificates modulo 61. -/
def e61_2442 : Entry := ⟨((-610,671,122),(-610,-610,305),(305,122,854)),1,6,0⟩
/-- Rotation entry 2443 in the panel certificates modulo 61. -/
def e61_2443 : Entry := ⟨((895,190,10),(190,-890,-95),(10,-95,910)),1,0,3⟩
/-- Rotation entry 2444 in the panel certificates modulo 61. -/
def e61_2444 : Entry := ⟨((575,710,50),(650,-550,335),(-290,175,850)),1,0,13⟩
/-- Rotation entry 2445 in the panel certificates modulo 61. -/
def e61_2445 : Entry := ⟨((385,670,490),(-770,490,-65),(310,385,-770)),1,0,16⟩
/-- Rotation entry 2446 in the panel certificates modulo 61. -/
def e61_2446 : Entry := ⟨((-410,490,655),(-545,-710,190),(-610,305,-610)),1,0,51⟩
/-- Rotation entry 2447 in the panel certificates modulo 61. -/
def e61_2447 : Entry := ⟨((335,710,470),(190,430,-785),(830,-385,-10)),1,0,55⟩
/-- Rotation entry 2448 in the panel certificates modulo 61. -/
def e61_2448 : Entry := ⟨((-655,-490,410),(190,-710,-545),(610,-305,610)),1,0,57⟩
/-- Rotation entry 2449 in the panel certificates modulo 61. -/
def e61_2449 : Entry := ⟨((-305,610,610),(-710,-545,190),(490,-410,655)),1,0,60⟩
/-- Rotation entry 2450 in the panel certificates modulo 61. -/
def e61_2450 : Entry := ⟨((-550,-175,710),(-650,-290,-575),(335,-850,50)),1,0,62⟩
/-- Rotation entry 2451 in the panel certificates modulo 61. -/
def e61_2451 : Entry := ⟨((-540,-360,645),(477,-780,-36),(564,315,648)),0,3,2⟩
/-- Rotation entry 2452 in the panel certificates modulo 61. -/
def e61_2452 : Entry := ⟨((675,540,300),(612,-645,-216),(-84,-360,837)),0,3,31⟩
/-- Rotation entry 2453 in the panel certificates modulo 61. -/
def e61_2453 : Entry := ⟨((-456,-720,333),(-792,435,-144),(45,360,840)),0,3,59⟩
/-- Rotation entry 2454 in the panel certificates modulo 61. -/
def e61_2454 : Entry := ⟨((431,770,242),(-242,385,-794),(770,-310,-385)),1,3,11⟩
/-- Rotation entry 2455 in the panel certificates modulo 61. -/
def e61_2455 : Entry := ⟨((360,-780,315),(-45,-360,-840),(-840,-315,180)),0,0,59⟩
/-- Rotation entry 2456 in the panel certificates modulo 61. -/
def e61_2456 : Entry := ⟨((670,385,490),(385,310,-770),(490,-770,-65)),1,0,24⟩
/-- Rotation entry 2457 in the panel certificates modulo 61. -/
def e61_2457 : Entry := ⟨((-610,410,545),(-305,490,-710),(-610,-655,-190)),1,0,29⟩
/-- Rotation entry 2458 in the panel certificates modulo 61. -/
def e61_2458 : Entry := ⟨((-10,785,470),(830,-190,335),(-385,-430,710)),1,0,31⟩
/-- Rotation entry 2459 in the panel certificates modulo 61. -/
def e61_2459 : Entry := ⟨((-655,-490,410),(-190,710,545),(610,-305,610)),1,0,57⟩
/-- Rotation entry 2460 in the panel certificates modulo 61. -/
def e61_2460 : Entry := ⟨((315,360,780),(648,-645,36),(564,540,-477)),0,3,51⟩
/-- Rotation entry 2461 in the panel certificates modulo 61. -/
def e61_2461 : Entry := ⟨((483,180,756),(-756,315,408),(180,840,-315)),0,3,58⟩
/-- Rotation entry 2462 in the panel certificates modulo 61. -/
def e61_2462 : Entry := ⟨((-360,840,45),(780,315,360),(-315,-180,840)),0,0,43⟩
/-- Rotation entry 2463 in the panel certificates modulo 61. -/
def e61_2463 : Entry := ⟨((-770,-310,385),(-490,385,-670),(-65,770,490)),3,0,3⟩
/-- Rotation entry 2464 in the panel certificates modulo 61. -/
def e61_2464 : Entry := ⟨((335,-470,710),(830,10,-385),(-190,-785,-430)),3,0,58⟩
/-- Rotation entry 2465 in the panel certificates modulo 61. -/
def e61_2465 : Entry := ⟨((-99,-540,732),(-132,-720,-549),(-900,165,0)),0,3,1⟩
/-- Rotation entry 2466 in the panel certificates modulo 61. -/
def e61_2466 : Entry := ⟨((819,0,408),(0,-915,0),(-408,0,819)),0,3,6⟩
/-- Rotation entry 2467 in the panel certificates modulo 61. -/
def e61_2467 : Entry := ⟨((-531,720,-192),(720,435,-360),(192,360,819)),0,3,11⟩
/-- Rotation entry 2468 in the panel certificates modulo 61. -/
def e61_2468 : Entry := ⟨((-900,0,165),(99,-732,540),(132,549,720)),0,4,6⟩
/-- Rotation entry 2469 in the panel certificates modulo 61. -/
def e61_2469 : Entry := ⟨((410,610,545),(785,-122,-454),(230,-671,578)),3,6,6⟩
/-- Rotation entry 2470 in the panel certificates modulo 61. -/
def e61_2470 : Entry := ⟨((-854,-122,305),(-305,610,-610),(122,671,610)),2,1,0⟩
/-- Rotation entry 2471 in the panel certificates modulo 61. -/
def e61_2471 : Entry := ⟨((610,-122,671),(610,-305,-610),(-305,-854,122)),2,6,0⟩
/-- Rotation entry 2472 in the panel certificates modulo 61. -/
def e61_2472 : Entry := ⟨((840,180,315),(360,-315,-780),(45,-840,360)),0,0,61⟩
/-- Rotation entry 2473 in the panel certificates modulo 61. -/
def e61_2473 : Entry := ⟨((305,-490,710),(610,655,190),(610,-410,-545)),1,0,29⟩
/-- Rotation entry 2474 in the panel certificates modulo 61. -/
def e61_2474 : Entry := ⟨((-290,70,865),(785,410,230),(-370,815,-190)),1,0,40⟩
/-- Rotation entry 2475 in the panel certificates modulo 61. -/
def e61_2475 : Entry := ⟨((430,-785,190),(385,10,-830),(710,470,335)),1,0,52⟩
/-- Rotation entry 2476 in the panel certificates modulo 61. -/
def e61_2476 : Entry := ⟨((335,-850,50),(-550,-175,710),(650,290,575)),1,0,62⟩
/-- Rotation entry 2477 in the panel certificates modulo 61. -/
def e61_2477 : Entry := ⟨((165,720,540),(-252,564,-675),(864,27,-300)),0,1,2⟩
/-- Rotation entry 2478 in the panel certificates modulo 61. -/
def e61_2478 : Entry := ⟨((-720,-435,360),(-333,-144,-840),(456,-792,-45)),0,1,11⟩
/-- Rotation entry 2479 in the panel certificates modulo 61. -/
def e61_2479 : Entry := ⟨((-792,-456,-45),(435,-720,-360),(144,-333,840)),0,1,13⟩
/-- Rotation entry 2480 in the panel certificates modulo 61. -/
def e61_2480 : Entry := ⟨((180,315,840),(756,408,-315),(483,-756,180)),0,1,54⟩
/-- Rotation entry 2481 in the panel certificates modulo 61. -/
def e61_2481 : Entry := ⟨((-180,-840,315),(861,-252,-180),(252,261,840)),0,1,58⟩
/-- Rotation entry 2482 in the panel certificates modulo 61. -/
def e61_2482 : Entry := ⟨((165,720,540),(-900,132,99),(0,-549,732)),0,6,2⟩
/-- Rotation entry 2483 in the panel certificates modulo 61. -/
def e61_2483 : Entry := ⟨((175,-866,238),(290,-175,-850),(850,238,241)),1,6,13⟩
/-- Rotation entry 2484 in the panel certificates modulo 61. -/
def e61_2484 : Entry := ⟨((540,-360,645),(-165,720,540),(720,435,-360)),0,0,11⟩
/-- Rotation entry 2485 in the panel certificates modulo 61. -/
def e61_2485 : Entry := ⟨((650,-550,335),(575,710,50),(290,-175,-850)),1,0,13⟩
/-- Rotation entry 2486 in the panel certificates modulo 61. -/
def e61_2486 : Entry := ⟨((-830,-335,190),(-385,710,-430),(-10,470,785)),1,0,48⟩
/-- Rotation entry 2487 in the panel certificates modulo 61. -/
def e61_2487 : Entry := ⟨((-84,-612,675),(-360,645,540),(-837,-216,-300)),0,1,16⟩
/-- Rotation entry 2488 in the panel certificates modulo 61. -/
def e61_2488 : Entry := ⟨((-720,-165,540),(-360,-540,-645),(-435,720,-360)),0,0,14⟩
/-- Rotation entry 2489 in the panel certificates modulo 61. -/
def e61_2489 : Entry := ⟨((610,190,655),(610,-545,-410),(305,710,-490)),1,0,30⟩
/-- Rotation entry 2490 in the panel certificates modulo 61. -/
def e61_2490 : Entry := ⟨((-190,-430,785),(335,710,470),(-830,385,10)),1,0,55⟩
/-- Rotation entry 2491 in the panel certificates modulo 61. -/
def e61_2491 : Entry := ⟨((-710,-575,50),(-550,650,-335),(-175,290,850)),2,0,3⟩
/-- Rotation entry 2492 in the panel certificates modulo 61. -/
def e61_2492 : Entry := ⟨((890,-190,-95),(-190,-895,10),(95,-10,910)),2,0,13⟩
/-- Rotation entry 2493 in the panel certificates modulo 61. -/
def e61_2493 : Entry := ⟨((290,-850,175),(-650,-335,-550),(-575,-50,710)),2,0,16⟩
/-- Rotation entry 2494 in the panel certificates modulo 61. -/
def e61_2494 : Entry := ⟨((-305,490,710),(-610,410,-545),(-610,-655,190)),2,0,30⟩
/-- Rotation entry 2495 in the panel certificates modulo 61. -/
def e61_2495 : Entry := ⟨((-610,305,610),(-190,710,-545),(655,490,410)),2,0,39⟩
/-- Rotation entry 2496 in the panel certificates modulo 61. -/
def e61_2496 : Entry := ⟨((710,-430,385),(335,-190,-830),(470,785,10)),2,0,48⟩
/-- Rotation entry 2497 in the panel certificates modulo 61. -/
def e61_2497 : Entry := ⟨((610,610,305),(-545,190,710),(410,-655,490)),2,0,54⟩
/-- Rotation entry 2498 in the panel certificates modulo 61. -/
def e61_2498 : Entry := ⟨((252,-564,675),(-864,-27,300),(-165,-720,-540)),0,1,2⟩
/-- Rotation entry 2499 in the panel certificates modulo 61. -/
def e61_2499 : Entry := ⟨((675,-300,540),(-84,-837,-360),(-612,-216,645)),0,1,33⟩
/-- Rotation entry 2500 in the panel certificates modulo 61. -/
def e61_2500 : Entry := ⟨((-648,36,645),(-315,780,-360),(-564,-477,-540)),0,1,55⟩
/-- Rotation entry 2501 in the panel certificates modulo 61. -/
def e61_2501 : Entry := ⟨((-494,-17,770),(70,910,65),(-767,94,-490)),2,1,31⟩
/-- Rotation entry 2502 in the panel certificates modulo 61. -/
def e61_2502 : Entry := ⟨((-610,305,610),(305,854,-122),(-610,122,-671)),2,6,0⟩
/-- Rotation entry 2503 in the panel certificates modulo 61. -/
def e61_2503 : Entry := ⟨((-122,-671,610),(854,122,305),(305,-610,-610)),1,1,0⟩
/-- Rotation entry 2504 in the panel certificates modulo 61. -/
def e61_2504 : Entry := ⟨((610,-305,610),(-305,-854,-122),(-610,122,671)),1,5,0⟩
/-- Rotation entry 2505 in the panel certificates modulo 61. -/
def e61_2505 : Entry := ⟨((-895,-190,10),(10,-95,-910),(190,-890,95)),2,0,2⟩
/-- Rotation entry 2506 in the panel certificates modulo 61. -/
def e61_2506 : Entry := ⟨((370,-785,290),(815,410,70),(-190,230,865)),2,0,21⟩
/-- Rotation entry 2507 in the panel certificates modulo 61. -/
def e61_2507 : Entry := ⟨((-190,-865,-230),(-370,290,-785),(-815,70,410)),2,0,26⟩
/-- Rotation entry 2508 in the panel certificates modulo 61. -/
def e61_2508 : Entry := ⟨((-70,-910,-65),(-65,70,-910),(-910,65,70)),2,0,31⟩
/-- Rotation entry 2509 in the panel certificates modulo 61. -/
def e61_2509 : Entry := ⟨((-165,-900,0),(720,-132,549),(-540,99,732)),0,5,1⟩
/-- Rotation entry 2510 in the panel certificates modulo 61. -/
def e61_2510 : Entry := ⟨((-540,-675,300),(-645,612,216),(360,84,837)),0,5,33⟩
/-- Rotation entry 2511 in the panel certificates modulo 61. -/
def e61_2511 : Entry := ⟨((190,529,722),(95,722,-554),(-890,190,95)),2,5,13⟩
/-- Rotation entry 2512 in the panel certificates modulo 61. -/
def e61_2512 : Entry := ⟨((-190,-895,10),(890,-190,-95),(-95,10,-910)),2,0,13⟩
/-- Rotation entry 2513 in the panel certificates modulo 61. -/
def e61_2513 : Entry := ⟨((-360,-540,645),(720,165,540),(-435,720,360)),0,0,13⟩
/-- Rotation entry 2514 in the panel certificates modulo 61. -/
def e61_2514 : Entry := ⟨((370,190,815),(-785,-230,410),(290,-865,70)),2,0,44⟩
/-- Rotation entry 2515 in the panel certificates modulo 61. -/
def e61_2515 : Entry := ⟨((-290,-575,650),(-850,50,-335),(175,-710,-550)),2,0,42⟩
/-- Rotation entry 2516 in the panel certificates modulo 61. -/
def e61_2516 : Entry := ⟨((470,-367,694),(785,230,-410),(-10,806,433)),2,5,44⟩
/-- Rotation entry 2517 in the panel certificates modulo 61. -/
def e61_2517 : Entry := ⟨((-645,360,-540),(-540,-720,165),(360,-435,-720)),0,0,24⟩
/-- Rotation entry 2518 in the panel certificates modulo 61. -/
def e61_2518 : Entry := ⟨((840,-360,-45),(-180,-315,-840),(315,780,-360)),0,0,54⟩
/-- Rotation entry 2519 in the panel certificates modulo 61. -/
def e61_2519 : Entry := ⟨((785,290,370),(-410,70,815),(-230,865,-190)),2,0,11⟩
/-- Rotation entry 2520 in the panel certificates modulo 61. -/
def e61_2520 : Entry := ⟨((-95,10,-910),(-890,190,95),(190,895,-10)),2,0,13⟩
/-- Rotation entry 2521 in the panel certificates modulo 61. -/
def e61_2521 : Entry := ⟨((610,-305,-610),(-655,-490,-410),(-190,710,-545)),2,0,39⟩
/-- Rotation entry 2522 in the panel certificates modulo 61. -/
def e61_2522 : Entry := ⟨((-671,122,-610),(-122,854,305),(610,305,-610)),4,1,0⟩
/-- Rotation entry 2523 in the panel certificates modulo 61. -/
def e61_2523 : Entry := ⟨((315,-780,-360),(-840,-360,45),(-180,315,-840)),0,0,41⟩
/-- Rotation entry 2524 in the panel certificates modulo 61. -/
def e61_2524 : Entry := ⟨((180,315,-840),(840,-360,45),(-315,-780,-360)),0,0,44⟩
/-- Rotation entry 2525 in the panel certificates modulo 61. -/
def e61_2525 : Entry := ⟨((-10,-95,-910),(-895,190,-10),(-190,-890,95)),3,0,11⟩
/-- Rotation entry 2526 in the panel certificates modulo 61. -/
def e61_2526 : Entry := ⟨((385,-10,-830),(-430,-785,-190),(-710,470,-335)),3,0,39⟩
/-- Rotation entry 2527 in the panel certificates modulo 61. -/
def e61_2527 : Entry := ⟨((865,290,70),(190,-370,-815),(-230,785,-410)),3,0,42⟩
/-- Rotation entry 2528 in the panel certificates modulo 61. -/
def e61_2528 : Entry := ⟨((-785,410,-230),(370,815,190),(290,70,-865)),3,0,51⟩
/-- Rotation entry 2529 in the panel certificates modulo 61. -/
def e61_2529 : Entry := ⟨((315,-180,-840),(-756,-483,-180),(-408,756,-315)),0,1,56⟩
/-- Rotation entry 2530 in the panel certificates modulo 61. -/
def e61_2530 : Entry := ⟨((-385,490,-670),(-770,65,490),(-310,-770,-385)),3,0,13⟩
/-- Rotation entry 2531 in the panel certificates modulo 61. -/
def e61_2531 : Entry := ⟨((-575,50,-710),(-650,335,550),(290,850,-175)),3,0,17⟩
/-- Rotation entry 2532 in the panel certificates modulo 61. -/
def e61_2532 : Entry := ⟨((-470,335,-710),(-785,-190,430),(-10,-830,-385)),3,0,61⟩
/-- Rotation entry 2533 in the panel certificates modulo 61. -/
def e61_2533 : Entry := ⟨((910,95,10),(10,-190,895),(-95,890,190)),3,0,24⟩
/-- Rotation entry 2534 in the panel certificates modulo 61. -/
def e61_2534 : Entry := ⟨((335,-650,-550),(50,-575,710),(-850,-290,-175)),3,0,25⟩
/-- Rotation entry 2535 in the panel certificates modulo 61. -/
def e61_2535 : Entry := ⟨((290,70,-865),(370,815,190),(-785,410,-230)),3,0,51⟩
/-- Rotation entry 2536 in the panel certificates modulo 61. -/
def e61_2536 : Entry := ⟨((385,830,10),(-430,190,785),(710,-335,470)),3,0,53⟩
/-- Rotation entry 2537 in the panel certificates modulo 61. -/
def e61_2537 : Entry := ⟨((-144,-435,-792),(-333,-720,456),(-840,360,-45)),0,2,44⟩
/-- Rotation entry 2538 in the panel certificates modulo 61. -/
def e61_2538 : Entry := ⟨((815,-410,-70),(-190,-230,-865),(370,785,-290)),3,0,28⟩
/-- Rotation entry 2539 in the panel certificates modulo 61. -/
def e61_2539 : Entry := ⟨((-122,-610,-671),(-854,305,-122),(-305,-610,610)),3,2,0⟩
/-- Rotation entry 2540 in the panel certificates modulo 61. -/
def e61_2540 : Entry := ⟨((-815,-70,-410),(190,-865,-230),(370,290,-785)),3,0,23⟩
/-- Rotation entry 2541 in the panel certificates modulo 61. -/
def e61_2541 : Entry := ⟨((410,490,-655),(-610,-305,-610),(-545,710,190)),3,0,40⟩
/-- Rotation entry 2542 in the panel certificates modulo 61. -/
def e61_2542 : Entry := ⟨((190,710,-545),(-610,-305,-610),(-655,490,410)),3,0,46⟩
/-- Rotation entry 2543 in the panel certificates modulo 61. -/
def e61_2543 : Entry := ⟨((-305,610,-610),(-854,-122,305),(-122,-671,-610)),2,1,0⟩
/-- Rotation entry 2544 in the panel certificates modulo 61. -/
def e61_2544 : Entry := ⟨((-290,650,-575),(175,-550,-710),(850,335,-50)),3,0,52⟩
/-- Rotation entry 2545 in the panel certificates modulo 61. -/
def e61_2545 : Entry := ⟨((483,-756,-180),(756,408,315),(180,315,-840)),0,1,44⟩
/-- Rotation entry 2546 in the panel certificates modulo 61. -/
def e61_2546 : Entry := ⟨((-305,610,-610),(-122,-671,-610),(-854,-122,305)),2,1,0⟩
/-- Rotation entry 2547 in the panel certificates modulo 61. -/
def e61_2547 : Entry := ⟨((720,-165,-540),(435,720,360),(-360,540,-645)),0,0,20⟩
/-- Rotation entry 2548 in the panel certificates modulo 61. -/
def e61_2548 : Entry := ⟨((-490,385,-670),(-770,-310,385),(65,-770,-490)),3,0,3⟩
/-- Rotation entry 2549 in the panel certificates modulo 61. -/
def e61_2549 : Entry := ⟨((710,175,-550),(-50,-850,-335),(-575,290,-650)),3,0,54⟩
/-- Rotation entry 2550 in the panel certificates modulo 61. -/
def e61_2550 : Entry := ⟨((-861,252,-180),(-180,-840,-315),(252,261,-840)),0,1,40⟩
/-- Rotation entry 2551 in the panel certificates modulo 61. -/
def e61_2551 : Entry := ⟨((780,-360,-315),(99,-468,780),(-468,-699,-360)),0,1,52⟩
/-- Rotation entry 2552 in the panel certificates modulo 61. -/
def e61_2552 : Entry := ⟨((694,575,-158),(242,-50,881),(-545,710,190)),3,2,40⟩
/-- Rotation entry 2553 in the panel certificates modulo 61. -/
def e61_2553 : Entry := ⟨((190,-430,-785),(830,385,-10),(335,-710,470)),3,0,44⟩
/-- Rotation entry 2554 in the panel certificates modulo 61. -/
def e61_2554 : Entry := ⟨((-335,-190,-830),(-710,-430,385),(-470,785,10)),3,0,49⟩
/-- Rotation entry 2555 in the panel certificates modulo 61. -/
def e61_2555 : Entry := ⟨((122,854,-305),(671,122,610),(-610,305,610)),2,4,0⟩
/-- Rotation entry 2556 in the panel certificates modulo 61. -/
def e61_2556 : Entry := ⟨((-675,-540,-300),(540,-300,-675),(-300,675,-540)),0,0,31⟩
/-- Rotation entry 2557 in the panel certificates modulo 61. -/
def e61_2557 : Entry := ⟨((-840,45,-360),(180,840,-315),(-315,360,780)),0,0,58⟩
/-- Rotation entry 2558 in the panel certificates modulo 61. -/
def e61_2558 : Entry := ⟨((-385,490,-670),(770,-65,-490),(-310,-770,-385)),3,0,13⟩
/-- Rotation entry 2559 in the panel certificates modulo 61. -/
def e61_2559 : Entry := ⟨((-490,-65,770),(670,-490,385),(-385,-770,-310)),3,0,21⟩
/-- Rotation entry 2560 in the panel certificates modulo 61. -/
def e61_2560 : Entry := ⟨((-850,175,290),(-50,710,-575),(-335,-550,-650)),3,0,27⟩
/-- Rotation entry 2561 in the panel certificates modulo 61. -/
def e61_2561 : Entry := ⟨((65,70,-910),(-70,910,65),(-910,-65,-70)),3,0,34⟩
/-- Rotation entry 2562 in the panel certificates modulo 61. -/
def e61_2562 : Entry := ⟨((-410,785,-230),(70,290,865),(-815,-370,190)),3,0,38⟩
/-- Rotation entry 2563 in the panel certificates modulo 61. -/
def e61_2563 : Entry := ⟨((-850,-50,335),(175,710,550),(-290,575,-650)),3,0,43⟩
/-- Rotation entry 2564 in the panel certificates modulo 61. -/
def e61_2564 : Entry := ⟨((-190,-815,-370),(865,-70,-290),(-230,410,-785)),3,0,57⟩
/-- Rotation entry 2565 in the panel certificates modulo 61. -/
def e61_2565 : Entry := ⟨((-785,-190,430),(470,-335,710),(10,830,385)),3,0,61⟩
/-- Rotation entry 2566 in the panel certificates modulo 61. -/
def e61_2566 : Entry := ⟨((-621,672,0),(0,0,915),(-672,-621,0)),0,1,1⟩
/-- Rotation entry 2567 in the panel certificates modulo 61. -/
def e61_2567 : Entry := ⟨((-720,540,-165),(132,-99,-900),(-549,-732,0)),0,1,17⟩
/-- Rotation entry 2568 in the panel certificates modulo 61. -/
def e61_2568 : Entry := ⟨((-549,-132,-720),(732,-99,-540),(0,-900,165)),0,1,29⟩
/-- Rotation entry 2569 in the panel certificates modulo 61. -/
def e61_2569 : Entry := ⟨((-837,84,360),(300,675,540),(216,-612,645)),0,1,47⟩
/-- Rotation entry 2570 in the panel certificates modulo 61. -/
def e61_2570 : Entry := ⟨((-45,-360,-840),(-216,-813,360),(-888,216,-45)),0,1,59⟩
/-- Rotation entry 2571 in the panel certificates modulo 61. -/
def e61_2571 : Entry := ⟨((0,-549,-732),(-165,-720,540),(-900,132,-99)),0,5,3⟩
/-- Rotation entry 2572 in the panel certificates modulo 61. -/
def e61_2572 : Entry := ⟨((-720,-549,-132),(165,0,-900),(540,-732,99)),0,5,7⟩
/-- Rotation entry 2573 in the panel certificates modulo 61. -/
def e61_2573 : Entry := ⟨((165,-540,-720),(0,732,-549),(-900,-99,-132)),0,5,9⟩
/-- Rotation entry 2574 in the panel certificates modulo 61. -/
def e61_2574 : Entry := ⟨((-720,-564,-27),(540,-675,-300),(-165,252,-864)),0,5,48⟩
/-- Rotation entry 2575 in the panel certificates modulo 61. -/
def e61_2575 : Entry := ⟨((-721,-278,-490),(122,-854,305),(550,-175,-710)),3,1,37⟩
/-- Rotation entry 2576 in the panel certificates modulo 61. -/
def e61_2576 : Entry := ⟨((-335,-778,346),(-470,479,622),(-710,50,-575)),3,5,8⟩
/-- Rotation entry 2577 in the panel certificates modulo 61. -/
def e61_2577 : Entry := ⟨((175,-850,-290),(550,335,-650),(-710,50,-575)),3,0,8⟩
/-- Rotation entry 2578 in the panel certificates modulo 61. -/
def e61_2578 : Entry := ⟨((-675,-300,540),(564,27,720),(252,-864,-165)),0,1,32⟩
/-- Rotation entry 2579 in the panel certificates modulo 61. -/
def e61_2579 : Entry := ⟨((-675,300,540),(84,837,-360),(-612,-216,-645)),0,1,49⟩
/-- Rotation entry 2580 in the panel certificates modulo 61. -/
def e61_2580 : Entry := ⟨((-192,531,-720),(-360,-720,-435),(-819,192,360)),0,4,22⟩
/-- Rotation entry 2581 in the panel certificates modulo 61. -/
def e61_2581 : Entry := ⟨((-710,50,575),(175,-850,290),(550,335,650)),4,0,9⟩
/-- Rotation entry 2582 in the panel certificates modulo 61. -/
def e61_2582 : Entry := ⟨((410,490,655),(-610,-305,610),(545,-710,190)),4,0,58⟩
/-- Rotation entry 2583 in the panel certificates modulo 61. -/
def e61_2583 : Entry := ⟨((-549,732,0),(-132,-99,900),(720,540,165)),0,4,15⟩
/-- Rotation entry 2584 in the panel certificates modulo 61. -/
def e61_2584 : Entry := ⟨((-165,900,0),(720,132,-549),(540,99,732)),0,5,12⟩
/-- Rotation entry 2585 in the panel certificates modulo 61. -/
def e61_2585 : Entry := ⟨((-780,477,36),(315,564,-648),(360,540,645)),0,5,14⟩
/-- Rotation entry 2586 in the panel certificates modulo 61. -/
def e61_2586 : Entry := ⟨((45,792,456),(-360,435,-720),(840,144,-333)),0,5,23⟩
/-- Rotation entry 2587 in the panel certificates modulo 61. -/
def e61_2587 : Entry := ⟨((360,837,-84),(-645,216,-612),(540,-300,-675)),0,5,31⟩
/-- Rotation entry 2588 in the panel certificates modulo 61. -/
def e61_2588 : Entry := ⟨((180,861,-252),(-315,-180,-840),(-840,252,261)),0,5,53⟩
/-- Rotation entry 2589 in the panel certificates modulo 61. -/
def e61_2589 : Entry := ⟨((-435,720,-360),(360,-192,-819),(720,531,192)),0,6,14⟩
/-- Rotation entry 2590 in the panel certificates modulo 61. -/
def e61_2590 : Entry := ⟨((360,819,-192),(720,-192,531),(-435,360,720)),0,6,15⟩
/-- Rotation entry 2591 in the panel certificates modulo 61. -/
def e61_2591 : Entry := ⟨((540,720,165),(675,-564,252),(300,-27,-864)),0,6,23⟩
/-- Rotation entry 2592 in the panel certificates modulo 61. -/
def e61_2592 : Entry := ⟨((-540,300,675),(-165,-864,252),(720,27,564)),0,6,31⟩
/-- Rotation entry 2593 in the panel certificates modulo 61. -/
def e61_2593 : Entry := ⟨((-95,554,722),(-190,-722,529),(-890,95,-190)),4,5,16⟩
/-- Rotation entry 2594 in the panel certificates modulo 61. -/
def e61_2594 : Entry := ⟨((-122,854,305),(-671,122,-610),(-610,-305,610)),4,1,0⟩
/-- Rotation entry 2595 in the panel certificates modulo 61. -/
def e61_2595 : Entry := ⟨((252,-675,-564),(-165,540,-720),(864,300,27)),0,2,8⟩
/-- Rotation entry 2596 in the panel certificates modulo 61. -/
def e61_2596 : Entry := ⟨((-216,-837,300),(-645,360,540),(612,84,675)),0,4,23⟩
/-- Rotation entry 2597 in the panel certificates modulo 61. -/
def e61_2597 : Entry := ⟨((-122,-671,-610),(-305,610,-610),(854,122,-305)),2,1,0⟩
/-- Rotation entry 2598 in the panel certificates modulo 61. -/
def e61_2598 : Entry := ⟨((-410,-815,-70),(-785,370,290),(230,-190,865)),2,0,4⟩
/-- Rotation entry 2599 in the panel certificates modulo 61. -/
def e61_2599 : Entry := ⟨((335,-850,-50),(650,290,-575),(-550,-175,-710)),2,0,36⟩
/-- Rotation entry 2600 in the panel certificates modulo 61. -/
def e61_2600 : Entry := ⟨((-335,-710,470),(830,-385,10),(-190,-430,-785)),2,0,41⟩
/-- Rotation entry 2601 in the panel certificates modulo 61. -/
def e61_2601 : Entry := ⟨((-385,-830,10),(710,-335,-470),(-430,190,-785)),4,0,43⟩
/-- Rotation entry 2602 in the panel certificates modulo 61. -/
def e61_2602 : Entry := ⟨((-531,-720,192),(-192,360,819),(720,-435,360)),0,2,2⟩
/-- Rotation entry 2603 in the panel certificates modulo 61. -/
def e61_2603 : Entry := ⟨((-612,-675,84),(-216,300,837),(-645,540,-360)),0,2,22⟩
/-- Rotation entry 2604 in the panel certificates modulo 61. -/
def e61_2604 : Entry := ⟨((360,-840,-45),(813,360,-216),(-216,-45,-888)),0,2,43⟩
/-- Rotation entry 2605 in the panel certificates modulo 61. -/
def e61_2605 : Entry := ⟨((-165,-540,720),(-864,300,27),(-252,-675,-564)),0,3,5⟩
/-- Rotation entry 2606 in the panel certificates modulo 61. -/
def e61_2606 : Entry := ⟨((99,-540,-732),(900,165,0),(-132,720,-549)),0,3,12⟩
/-- Rotation entry 2607 in the panel certificates modulo 61. -/
def e61_2607 : Entry := ⟨((144,-435,-792),(840,360,-45),(333,-720,456)),0,3,41⟩
/-- Rotation entry 2608 in the panel certificates modulo 61. -/
def e61_2608 : Entry := ⟨((-27,-720,-564),(864,165,-252),(300,-540,675)),0,3,49⟩
/-- Rotation entry 2609 in the panel certificates modulo 61. -/
def e61_2609 : Entry := ⟨((180,-315,-840),(-861,180,-252),(-252,-840,261)),0,3,55⟩
/-- Rotation entry 2610 in the panel certificates modulo 61. -/
def e61_2610 : Entry := ⟨((-641,-650,62),(370,-290,785),(538,-575,-466)),2,2,26⟩
/-- Rotation entry 2611 in the panel certificates modulo 61. -/
def e61_2611 : Entry := ⟨((-161,-70,-898),(850,290,-175),(298,-865,14)),4,2,26⟩
/-- Rotation entry 2612 in the panel certificates modulo 61. -/
def e61_2612 : Entry := ⟨((-430,-710,385),(742,-175,506),(319,-550,-658)),4,2,31⟩
/-- Rotation entry 2613 in the panel certificates modulo 61. -/
def e61_2613 : Entry := ⟨((-655,-490,-410),(610,-305,-610),(190,-710,545)),2,0,39⟩
/-- Rotation entry 2614 in the panel certificates modulo 61. -/
def e61_2614 : Entry := ⟨((305,-610,610),(710,-190,-545),(-490,-655,-410)),2,0,62⟩
/-- Rotation entry 2615 in the panel certificates modulo 61. -/
def e61_2615 : Entry := ⟨((-645,-540,-360),(-648,564,315),(36,477,-780)),0,4,28⟩
/-- Rotation entry 2616 in the panel certificates modulo 61. -/
def e61_2616 : Entry := ⟨((0,-900,165),(549,-132,-720),(-732,-99,-540)),0,4,29⟩
/-- Rotation entry 2617 in the panel certificates modulo 61. -/
def e61_2617 : Entry := ⟨((-10,-910,95),(895,10,190),(-190,95,890)),1,0,8⟩
/-- Rotation entry 2618 in the panel certificates modulo 61. -/
def e61_2618 : Entry := ⟨((720,-360,435),(192,819,360),(-531,-192,720)),0,4,9⟩
/-- Rotation entry 2619 in the panel certificates modulo 61. -/
def e61_2619 : Entry := ⟨((165,-720,540),(0,549,732),(900,132,-99)),0,5,10⟩
/-- Rotation entry 2620 in the panel certificates modulo 61. -/
def e61_2620 : Entry := ⟨((-815,70,-410),(190,865,-230),(-370,290,785)),1,0,25⟩
/-- Rotation entry 2621 in the panel certificates modulo 61. -/
def e61_2621 : Entry := ⟨((-545,-710,190),(-410,490,655),(610,-305,610)),1,0,51⟩
/-- Rotation entry 2622 in the panel certificates modulo 61. -/
def e61_2622 : Entry := ⟨((-132,-720,-549),(99,540,-732),(900,-165,0)),0,3,1⟩
/-- Rotation entry 2623 in the panel certificates modulo 61. -/
def e61_2623 : Entry := ⟨((-864,-300,27),(-252,675,-564),(-165,540,720)),0,3,9⟩
/-- Rotation entry 2624 in the panel certificates modulo 61. -/
def e61_2624 : Entry := ⟨((144,-840,333),(792,-45,-456),(435,360,720)),0,3,18⟩
/-- Rotation entry 2625 in the panel certificates modulo 61. -/
def e61_2625 : Entry := ⟨((-819,-360,192),(-360,435,-720),(192,-720,-531)),0,3,23⟩
/-- Rotation entry 2626 in the panel certificates modulo 61. -/
def e61_2626 : Entry := ⟨((-888,45,-216),(-216,-360,813),(45,-840,-360)),0,3,35⟩
/-- Rotation entry 2627 in the panel certificates modulo 61. -/
def e61_2627 : Entry := ⟨((-813,360,-216),(-216,45,888),(-360,-840,-45)),0,3,42⟩
/-- Rotation entry 2628 in the panel certificates modulo 61. -/
def e61_2628 : Entry := ⟨((-180,-315,840),(861,180,252),(-252,840,261)),0,3,44⟩
/-- Rotation entry 2629 in the panel certificates modulo 61. -/
def e61_2629 : Entry := ⟨((564,-720,-27),(-252,-165,-864),(-675,-540,300)),0,3,50⟩
/-- Rotation entry 2630 in the panel certificates modulo 61. -/
def e61_2630 : Entry := ⟨((-190,-895,-10),(-95,10,910),(-890,190,-95)),1,0,14⟩
/-- Rotation entry 2631 in the panel certificates modulo 61. -/
def e61_2631 : Entry := ⟨((-650,-335,550),(-575,-50,-710),(290,-850,-175)),1,0,15⟩
/-- Rotation entry 2632 in the panel certificates modulo 61. -/
def e61_2632 : Entry := ⟨((-850,290,-175),(335,650,-550),(-50,-575,-710)),1,0,23⟩
/-- Rotation entry 2633 in the panel certificates modulo 61. -/
def e61_2633 : Entry := ⟨((-410,-230,-785),(-815,190,370),(-70,-865,290)),1,0,37⟩
/-- Rotation entry 2634 in the panel certificates modulo 61. -/
def e61_2634 : Entry := ⟨((-370,290,785),(190,865,-230),(-815,70,-410)),1,0,25⟩
/-- Rotation entry 2635 in the panel certificates modulo 61. -/
def e61_2635 : Entry := ⟨((-865,-70,290),(-190,815,-370),(230,410,785)),1,0,46⟩
/-- Rotation entry 2636 in the panel certificates modulo 61. -/
def e61_2636 : Entry := ⟨((95,-910,10),(190,10,-895),(-890,-95,-190)),2,0,18⟩
/-- Rotation entry 2637 in the panel certificates modulo 61. -/
def e61_2637 : Entry := ⟨((305,-610,610),(490,-410,-655),(-710,-545,-190)),2,0,38⟩
/-- Rotation entry 2638 in the panel certificates modulo 61. -/
def e61_2638 : Entry := ⟨((-290,-575,650),(850,-50,335),(175,-710,-550)),2,0,42⟩
/-- Rotation entry 2639 in the panel certificates modulo 61. -/
def e61_2639 : Entry := ⟨((-230,-410,785),(-190,815,370),(-865,-70,-290)),2,0,52⟩
/-- Rotation entry 2640 in the panel certificates modulo 61. -/
def e61_2640 : Entry := ⟨((-27,-864,-300),(720,165,-540),(-564,252,-675)),0,4,14⟩
/-- Rotation entry 2641 in the panel certificates modulo 61. -/
def e61_2641 : Entry := ⟨((-360,-645,540),(-84,612,675),(-837,216,-300)),0,4,18⟩
/-- Rotation entry 2642 in the panel certificates modulo 61. -/
def e61_2642 : Entry := ⟨((-564,27,720),(252,864,165),(-675,300,-540)),0,4,33⟩
/-- Rotation entry 2643 in the panel certificates modulo 61. -/
def e61_2643 : Entry := ⟨((-477,-564,-540),(780,-315,-360),(36,-648,645)),0,4,42⟩
/-- Rotation entry 2644 in the panel certificates modulo 61. -/
def e61_2644 : Entry := ⟨((216,-888,-45),(-360,-45,-840),(-813,-216,360)),0,4,52⟩
/-- Rotation entry 2645 in the panel certificates modulo 61. -/
def e61_2645 : Entry := ⟨((-45,360,840),(888,216,-45),(216,-813,360)),0,4,62⟩
/-- Rotation entry 2646 in the panel certificates modulo 61. -/
def e61_2646 : Entry := ⟨((-315,-360,-780),(-780,468,99),(-360,-699,468)),0,5,51⟩
/-- Rotation entry 2647 in the panel certificates modulo 61. -/
def e61_2647 : Entry := ⟨((-490,-751,182),(655,-518,-374),(410,-70,815)),1,5,10⟩
/-- Rotation entry 2648 in the panel certificates modulo 61. -/
def e61_2648 : Entry := ⟨((-346,-847,10),(353,-154,-830),(770,-310,385)),2,4,10⟩
/-- Rotation entry 2649 in the panel certificates modulo 61. -/
def e61_2649 : Entry := ⟨((734,-337,430),(290,-370,-785),(-463,-766,190)),2,4,17⟩
/-- Rotation entry 2650 in the panel certificates modulo 61. -/
def e61_2650 : Entry := ⟨((122,854,305),(-610,305,-610),(671,122,-610)),1,4,0⟩
/-- Rotation entry 2651 in the panel certificates modulo 61. -/
def e61_2651 : Entry := ⟨((-310,385,770),(-385,670,-490),(770,490,65)),3,0,18⟩
/-- Rotation entry 2652 in the panel certificates modulo 61. -/
def e61_2652 : Entry := ⟨((-370,-290,785),(190,-865,-230),(815,70,410)),3,0,23⟩
/-- Rotation entry 2653 in the panel certificates modulo 61. -/
def e61_2653 : Entry := ⟨((-70,910,65),(65,70,-910),(-910,-65,-70)),3,0,34⟩
/-- Rotation entry 2654 in the panel certificates modulo 61. -/
def e61_2654 : Entry := ⟨((830,190,335),(385,-430,-710),(10,785,-470)),3,0,47⟩
/-- Rotation entry 2655 in the panel certificates modulo 61. -/
def e61_2655 : Entry := ⟨((-360,-315,780),(-699,-360,-468),(-468,780,99)),0,3,38⟩
/-- Rotation entry 2656 in the panel certificates modulo 61. -/
def e61_2656 : Entry := ⟨((648,645,36),(-315,360,-780),(-564,540,477)),0,3,40⟩
/-- Rotation entry 2657 in the panel certificates modulo 61. -/
def e61_2657 : Entry := ⟨((-840,45,360),(-144,792,-435),(333,456,720)),0,4,40⟩
/-- Rotation entry 2658 in the panel certificates modulo 61. -/
def e61_2658 : Entry := ⟨((300,216,837),(675,-612,-84),(540,645,-360)),0,6,9⟩
/-- Rotation entry 2659 in the panel certificates modulo 61. -/
def e61_2659 : Entry := ⟨((850,290,175),(161,70,-898),(-298,865,14)),3,3,25⟩
/-- Rotation entry 2660 in the panel certificates modulo 61. -/
def e61_2660 : Entry := ⟨((734,463,290),(430,-190,-785),(-337,766,-370)),3,4,53⟩
/-- Rotation entry 2661 in the panel certificates modulo 61. -/
def e61_2661 : Entry := ⟨((-315,840,-180),(756,180,-483),(408,315,756)),0,3,57⟩
/-- Rotation entry 2662 in the panel certificates modulo 61. -/
def e61_2662 : Entry := ⟨((780,360,315),(468,-699,-360),(99,468,-780)),0,4,57⟩
/-- Rotation entry 2663 in the panel certificates modulo 61. -/
def e61_2663 : Entry := ⟨((180,861,252),(315,180,-840),(-840,252,-261)),0,6,43⟩
/-- Rotation entry 2664 in the panel certificates modulo 61. -/
def e61_2664 : Entry := ⟨((314,223,830),(127,-886,190),(-850,-50,335)),3,4,43⟩
/-- Rotation entry 2665 in the panel certificates modulo 61. -/
def e61_2665 : Entry := ⟨((-252,-261,840),(-180,-840,-315),(861,-252,180)),0,1,40⟩
/-- Rotation entry 2666 in the panel certificates modulo 61. -/
def e61_2666 : Entry := ⟨((-549,0,732),(-720,-165,-540),(132,-900,99)),0,3,13⟩
/-- Rotation entry 2667 in the panel certificates modulo 61. -/
def e61_2667 : Entry := ⟨((315,-360,780),(564,-540,-477),(-648,-645,-36)),0,3,40⟩
/-- Rotation entry 2668 in the panel certificates modulo 61. -/
def e61_2668 : Entry := ⟨((854,122,305),(65,770,-490),(-322,479,710)),1,1,11⟩
/-- Rotation entry 2669 in the panel certificates modulo 61. -/
def e61_2669 : Entry := ⟨((286,673,550),(577,286,-650),(-650,550,-335)),1,1,13⟩
/-- Rotation entry 2670 in the panel certificates modulo 61. -/
def e61_2670 : Entry := ⟨((540,360,645),(-300,837,-216),(-675,-84,612)),0,6,3⟩
/-- Rotation entry 2671 in the panel certificates modulo 61. -/
def e61_2671 : Entry := ⟨((0,-672,621),(-915,0,0),(0,621,672)),0,6,30⟩
/-- Rotation entry 2672 in the panel certificates modulo 61. -/
def e61_2672 : Entry := ⟨((335,-550,650),(850,175,-290),(50,710,575)),1,0,21⟩
/-- Rotation entry 2673 in the panel certificates modulo 61. -/
def e61_2673 : Entry := ⟨((910,-95,10),(95,890,-190),(10,190,895)),1,0,26⟩
/-- Rotation entry 2674 in the panel certificates modulo 61. -/
def e61_2674 : Entry := ⟨((290,650,575),(-850,335,50),(-175,-550,710)),1,0,39⟩
/-- Rotation entry 2675 in the panel certificates modulo 61. -/
def e61_2675 : Entry := ⟨((-430,-190,785),(-710,-335,-470),(385,-830,10)),1,0,42⟩
/-- Rotation entry 2676 in the panel certificates modulo 61. -/
def e61_2676 : Entry := ⟨((0,0,915),(-819,408,0),(-408,-819,0)),0,1,12⟩
/-- Rotation entry 2677 in the panel certificates modulo 61. -/
def e61_2677 : Entry := ⟨((-190,335,830),(-430,710,-385),(-785,-470,10)),1,0,34⟩
/-- Rotation entry 2678 in the panel certificates modulo 61. -/
def e61_2678 : Entry := ⟨((435,-720,-360),(-792,-456,-45),(144,-333,840)),0,1,13⟩
/-- Rotation entry 2679 in the panel certificates modulo 61. -/
def e61_2679 : Entry := ⟨((45,-840,-360),(-792,144,-435),(-456,-333,720)),0,1,35⟩
/-- Rotation entry 2680 in the panel certificates modulo 61. -/
def e61_2680 : Entry := ⟨((888,-216,-45),(216,813,360),(-45,-360,840)),0,1,37⟩
/-- Rotation entry 2681 in the panel certificates modulo 61. -/
def e61_2681 : Entry := ⟨((-540,-360,645),(-300,837,216),(675,84,612)),0,5,2⟩
/-- Rotation entry 2682 in the panel certificates modulo 61. -/
def e61_2682 : Entry := ⟨((360,-837,84),(645,216,-612),(-540,-300,-675)),0,5,34⟩
/-- Rotation entry 2683 in the panel certificates modulo 61. -/
def e61_2683 : Entry := ⟨((-190,-230,-865),(-370,-785,290),(815,-410,-70)),3,0,28⟩
/-- Rotation entry 2684 in the panel certificates modulo 61. -/
def e61_2684 : Entry := ⟨((756,483,-180),(315,-180,840),(-408,756,315)),0,1,42⟩
/-- Rotation entry 2685 in the panel certificates modulo 61. -/
def e61_2685 : Entry := ⟨((190,-370,-815),(865,290,70),(230,-785,410)),3,0,42⟩
/-- Rotation entry 2686 in the panel certificates modulo 61. -/
def e61_2686 : Entry := ⟨((549,132,-720),(0,-900,-165),(732,-99,540)),0,1,30⟩
/-- Rotation entry 2687 in the panel certificates modulo 61. -/
def e61_2687 : Entry := ⟨((780,315,-360),(477,-564,540),(-36,-648,-645)),0,1,53⟩
/-- Rotation entry 2688 in the panel certificates modulo 61. -/
def e61_2688 : Entry := ⟨((756,408,-315),(180,315,840),(-483,756,-180)),0,1,54⟩
/-- Rotation entry 2689 in the panel certificates modulo 61. -/
def e61_2689 : Entry := ⟨((840,-315,-180),(261,840,-252),(-252,-180,-861)),0,2,36⟩
/-- Rotation entry 2690 in the panel certificates modulo 61. -/
def e61_2690 : Entry := ⟨((1,818,-410),(610,305,610),(682,-274,-545)),3,1,40⟩
/-- Rotation entry 2691 in the panel certificates modulo 61. -/
def e61_2691 : Entry := ⟨((915,0,0),(0,-915,0),(0,0,-915)),0,0,0⟩
/-- Rotation entry 2692 in the panel certificates modulo 61. -/
def e61_2692 : Entry := ⟨((610,-305,610),(305,-610,-610),(610,610,-305)),1,0,0⟩
/-- Rotation entry 2693 in the panel certificates modulo 61. -/
def e61_2693 : Entry := ⟨((305,610,-610),(-610,610,305),(610,305,610)),3,0,0⟩
/-- Rotation entry 2694 in the panel certificates modulo 61. -/
def e61_2694 : Entry := ⟨((549,732,0),(0,0,915),(732,-549,0)),0,1,0⟩
/-- Rotation entry 2695 in the panel certificates modulo 61. -/
def e61_2695 : Entry := ⟨((549,0,-732),(-732,0,-549),(0,915,0)),0,3,0⟩
/-- Rotation entry 2696 in the panel certificates modulo 61. -/
def e61_2696 : Entry := ⟨((610,305,-610),(-305,854,122),(610,122,671)),4,5,0⟩
/-- Rotation entry 2697 in the panel certificates modulo 61. -/
def e61_2697 : Entry := ⟨((610,-122,671),(-610,305,610),(-305,-854,122)),2,6,0⟩
/-- Rotation entry 2698 in the panel certificates modulo 61. -/
def e61_2698 : Entry := ⟨((610,305,610),(-610,-122,671),(305,-854,122)),3,6,0⟩
/-- Rotation entry 2699 in the panel certificates modulo 61. -/
def e61_2699 : Entry := ⟨((305,-854,-122),(-610,-122,-671),(-610,-305,610)),4,5,0⟩
/-- Rotation entry 2700 in the panel certificates modulo 61. -/
def e61_2700 : Entry := ⟨((305,-122,-854),(-610,-671,-122),(-610,610,-305)),4,6,0⟩
/-- Rotation entry 2701 in the panel certificates modulo 61. -/
def e61_2701 : Entry := ⟨((0,-915,0),(-900,0,165),(-165,0,-900)),0,0,6⟩
/-- Rotation entry 2702 in the panel certificates modulo 61. -/
def e61_2702 : Entry := ⟨((0,-915,0),(-900,0,-165),(165,0,-900)),0,0,7⟩
/-- Rotation entry 2703 in the panel certificates modulo 61. -/
def e61_2703 : Entry := ⟨((540,645,-360),(-165,540,720),(720,-360,435)),0,0,9⟩
/-- Rotation entry 2704 in the panel certificates modulo 61. -/
def e61_2704 : Entry := ⟨((720,435,360),(165,-720,540),(540,-360,-645)),0,0,10⟩
/-- Rotation entry 2705 in the panel certificates modulo 61. -/
def e61_2705 : Entry := ⟨((435,-720,-360),(-360,-540,645),(-720,-165,-540)),0,0,13⟩
/-- Rotation entry 2706 in the panel certificates modulo 61. -/
def e61_2706 : Entry := ⟨((-360,-540,-645),(-435,720,-360),(720,165,-540)),0,0,14⟩
/-- Rotation entry 2707 in the panel certificates modulo 61. -/
def e61_2707 : Entry := ⟨((720,-540,-165),(435,360,720),(-360,-645,540)),0,0,18⟩
/-- Rotation entry 2708 in the panel certificates modulo 61. -/
def e61_2708 : Entry := ⟨((360,-540,-645),(-720,165,-540),(435,720,-360)),0,0,19⟩
/-- Rotation entry 2709 in the panel certificates modulo 61. -/
def e61_2709 : Entry := ⟨((360,720,-435),(540,165,720),(645,-540,-360)),0,0,21⟩
/-- Rotation entry 2710 in the panel certificates modulo 61. -/
def e61_2710 : Entry := ⟨((540,165,-720),(-645,540,-360),(360,720,435)),0,0,22⟩
/-- Rotation entry 2711 in the panel certificates modulo 61. -/
def e61_2711 : Entry := ⟨((540,675,-300),(675,-300,540),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 2712 in the panel certificates modulo 61. -/
def e61_2712 : Entry := ⟨((-360,-780,-315),(-45,360,-840),(840,-315,-180)),0,0,36⟩
/-- Rotation entry 2713 in the panel certificates modulo 61. -/
def e61_2713 : Entry := ⟨((-45,-840,-360),(360,315,-780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 2714 in the panel certificates modulo 61. -/
def e61_2714 : Entry := ⟨((315,-360,780),(-180,-840,-315),(840,-45,-360)),0,0,40⟩
/-- Rotation entry 2715 in the panel certificates modulo 61. -/
def e61_2715 : Entry := ⟨((-315,180,-840),(360,840,45),(780,-315,-360)),0,0,42⟩
/-- Rotation entry 2716 in the panel certificates modulo 61. -/
def e61_2716 : Entry := ⟨((840,45,360),(-315,-360,780),(180,-840,-315)),0,0,45⟩
/-- Rotation entry 2717 in the panel certificates modulo 61. -/
def e61_2717 : Entry := ⟨((780,-360,315),(-315,-840,-180),(360,45,-840)),0,0,46⟩
/-- Rotation entry 2718 in the panel certificates modulo 61. -/
def e61_2718 : Entry := ⟨((675,-540,300),(300,675,540),(-540,-300,675)),0,0,47⟩
/-- Rotation entry 2719 in the panel certificates modulo 61. -/
def e61_2719 : Entry := ⟨((540,-675,-300),(-675,-300,-540),(300,540,-675)),0,0,48⟩
/-- Rotation entry 2720 in the panel certificates modulo 61. -/
def e61_2720 : Entry := ⟨((300,-675,-540),(-675,-540,300),(-540,300,-675)),0,0,50⟩
/-- Rotation entry 2721 in the panel certificates modulo 61. -/
def e61_2721 : Entry := ⟨((-315,-360,-780),(-180,840,-315),(840,45,-360)),0,0,51⟩
/-- Rotation entry 2722 in the panel certificates modulo 61. -/
def e61_2722 : Entry := ⟨((315,-180,-840),(360,840,-45),(780,-315,360)),0,0,56⟩
/-- Rotation entry 2723 in the panel certificates modulo 61. -/
def e61_2723 : Entry := ⟨((780,360,315),(-360,45,840),(315,-840,180)),0,0,57⟩
/-- Rotation entry 2724 in the panel certificates modulo 61. -/
def e61_2724 : Entry := ⟨((315,-360,-780),(180,840,-315),(840,-45,360)),0,0,58⟩
/-- Rotation entry 2725 in the panel certificates modulo 61. -/
def e61_2725 : Entry := ⟨((-175,290,-850),(-710,-575,-50),(550,-650,-335)),1,0,2⟩
/-- Rotation entry 2726 in the panel certificates modulo 61. -/
def e61_2726 : Entry := ⟨((-175,-850,290),(-710,-50,-575),(550,-335,-650)),1,0,4⟩
/-- Rotation entry 2727 in the panel certificates modulo 61. -/
def e61_2727 : Entry := ⟨((670,490,385),(385,-770,310),(490,-65,-770)),1,0,27⟩
/-- Rotation entry 2728 in the panel certificates modulo 61. -/
def e61_2728 : Entry := ⟨((430,-710,385),(-190,335,830),(785,470,-10)),1,0,34⟩
/-- Rotation entry 2729 in the panel certificates modulo 61. -/
def e61_2729 : Entry := ⟨((335,50,-850),(-550,710,-175),(650,575,290)),1,0,35⟩
/-- Rotation entry 2730 in the panel certificates modulo 61. -/
def e61_2730 : Entry := ⟨((430,385,-710),(-190,830,335),(785,-10,470)),1,0,49⟩
/-- Rotation entry 2731 in the panel certificates modulo 61. -/
def e61_2731 : Entry := ⟨((900,-132,99),(165,720,-540),(0,549,732)),0,5,3⟩
/-- Rotation entry 2732 in the panel certificates modulo 61. -/
def e61_2732 : Entry := ⟨((675,-612,84),(-300,-216,837),(540,645,360)),0,5,8⟩
/-- Rotation entry 2733 in the panel certificates modulo 61. -/
def e61_2733 : Entry := ⟨((540,-165,-720),(300,864,27),(-675,252,-564)),0,5,28⟩
/-- Rotation entry 2734 in the panel certificates modulo 61. -/
def e61_2734 : Entry := ⟨((645,36,648),(-360,780,315),(540,477,-564)),0,5,37⟩
/-- Rotation entry 2735 in the panel certificates modulo 61. -/
def e61_2735 : Entry := ⟨((315,-756,-408),(-840,-180,-315),(180,483,-756)),0,5,61⟩
/-- Rotation entry 2736 in the panel certificates modulo 61. -/
def e61_2736 : Entry := ⟨((900,99,-132),(165,-540,720),(0,732,549)),0,6,8⟩
/-- Rotation entry 2737 in the panel certificates modulo 61. -/
def e61_2737 : Entry := ⟨((540,-720,-165),(300,27,864),(-675,-564,252)),0,6,26⟩
/-- Rotation entry 2738 in the panel certificates modulo 61. -/
def e61_2738 : Entry := ⟨((315,-408,-756),(-840,-315,-180),(180,-756,483)),0,6,37⟩
/-- Rotation entry 2739 in the panel certificates modulo 61. -/
def e61_2739 : Entry := ⟨((645,648,36),(-360,315,780),(540,-564,477)),0,6,61⟩
/-- Rotation entry 2740 in the panel certificates modulo 61. -/
def e61_2740 : Entry := ⟨((610,-305,-610),(305,-610,610),(-610,-610,-305)),2,0,0⟩
/-- Rotation entry 2741 in the panel certificates modulo 61. -/
def e61_2741 : Entry := ⟨((0,-732,549),(-915,0,0),(0,-549,-732)),0,5,0⟩
/-- Rotation entry 2742 in the panel certificates modulo 61. -/
def e61_2742 : Entry := ⟨((-610,610,305),(305,610,-610),(-610,-305,-610)),3,0,0⟩
/-- Rotation entry 2743 in the panel certificates modulo 61. -/
def e61_2743 : Entry := ⟨((0,0,915),(549,732,0),(-732,549,0)),0,1,0⟩
/-- Rotation entry 2744 in the panel certificates modulo 61. -/
def e61_2744 : Entry := ⟨((-915,0,0),(0,-732,549),(0,549,732)),0,5,0⟩
/-- Rotation entry 2745 in the panel certificates modulo 61. -/
def e61_2745 : Entry := ⟨((-610,-610,305),(122,305,854),(-671,610,-122)),1,3,0⟩
/-- Rotation entry 2746 in the panel certificates modulo 61. -/
def e61_2746 : Entry := ⟨((-610,305,-610),(122,854,305),(-671,-122,610)),1,4,0⟩
/-- Rotation entry 2747 in the panel certificates modulo 61. -/
def e61_2747 : Entry := ⟨((-720,-360,435),(-165,-540,-720),(540,-645,360)),0,0,4⟩
/-- Rotation entry 2748 in the panel certificates modulo 61. -/
def e61_2748 : Entry := ⟨((-900,0,165),(0,-915,0),(165,0,900)),0,0,6⟩
/-- Rotation entry 2749 in the panel certificates modulo 61. -/
def e61_2749 : Entry := ⟨((-720,360,435),(-540,-645,-360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 2750 in the panel certificates modulo 61. -/
def e61_2750 : Entry := ⟨((-165,720,540),(540,-360,645),(720,435,-360)),0,0,11⟩
/-- Rotation entry 2751 in the panel certificates modulo 61. -/
def e61_2751 : Entry := ⟨((-165,900,0),(-900,-165,0),(0,0,915)),0,0,12⟩
/-- Rotation entry 2752 in the panel certificates modulo 61. -/
def e61_2752 : Entry := ⟨((-435,720,-360),(-360,-540,-645),(-720,-165,540)),0,0,14⟩
/-- Rotation entry 2753 in the panel certificates modulo 61. -/
def e61_2753 : Entry := ⟨((-435,360,720),(-720,-540,-165),(360,-645,540)),0,0,15⟩
/-- Rotation entry 2754 in the panel certificates modulo 61. -/
def e61_2754 : Entry := ⟨((540,165,720),(-360,-720,435),(-645,540,360)),0,0,21⟩
/-- Rotation entry 2755 in the panel certificates modulo 61. -/
def e61_2755 : Entry := ⟨((-645,540,-360),(540,165,-720),(-360,-720,-435)),0,0,22⟩
/-- Rotation entry 2756 in the panel certificates modulo 61. -/
def e61_2756 : Entry := ⟨((540,720,165),(-360,435,-720),(-645,360,540)),0,0,23⟩
/-- Rotation entry 2757 in the panel certificates modulo 61. -/
def e61_2757 : Entry := ⟨((-540,165,-720),(-645,-540,360),(-360,720,435)),0,0,27⟩
/-- Rotation entry 2758 in the panel certificates modulo 61. -/
def e61_2758 : Entry := ⟨((645,540,360),(-360,720,-435),(-540,165,720)),0,0,28⟩
/-- Rotation entry 2759 in the panel certificates modulo 61. -/
def e61_2759 : Entry := ⟨((-540,300,675),(-675,-540,-300),(300,-675,540)),0,0,31⟩
/-- Rotation entry 2760 in the panel certificates modulo 61. -/
def e61_2760 : Entry := ⟨((-540,675,-300),(-300,-540,-675),(-675,-300,540)),0,0,32⟩
/-- Rotation entry 2761 in the panel certificates modulo 61. -/
def e61_2761 : Entry := ⟨((-675,540,300),(540,300,675),(300,675,-540)),0,0,34⟩
/-- Rotation entry 2762 in the panel certificates modulo 61. -/
def e61_2762 : Entry := ⟨((-840,-360,45),(180,-315,840),(-315,780,360)),0,0,41⟩
/-- Rotation entry 2763 in the panel certificates modulo 61. -/
def e61_2763 : Entry := ⟨((360,840,45),(-315,180,-840),(-780,315,360)),0,0,42⟩
/-- Rotation entry 2764 in the panel certificates modulo 61. -/
def e61_2764 : Entry := ⟨((-315,-360,780),(840,45,360),(-180,840,315)),0,0,45⟩
/-- Rotation entry 2765 in the panel certificates modulo 61. -/
def e61_2765 : Entry := ⟨((300,675,540),(675,-540,300),(540,300,-675)),0,0,47⟩
/-- Rotation entry 2766 in the panel certificates modulo 61. -/
def e61_2766 : Entry := ⟨((-180,840,-315),(-315,-360,-780),(-840,-45,360)),0,0,51⟩
/-- Rotation entry 2767 in the panel certificates modulo 61. -/
def e61_2767 : Entry := ⟨((360,840,-45),(315,-180,-840),(-780,315,-360)),0,0,56⟩
/-- Rotation entry 2768 in the panel certificates modulo 61. -/
def e61_2768 : Entry := ⟨((-360,45,840),(780,360,315),(-315,840,-180)),0,0,57⟩
/-- Rotation entry 2769 in the panel certificates modulo 61. -/
def e61_2769 : Entry := ⟨((-45,360,840),(-360,-780,315),(840,-315,180)),0,0,62⟩
/-- Rotation entry 2770 in the panel certificates modulo 61. -/
def e61_2770 : Entry := ⟨((-10,-95,910),(895,-190,-10),(190,890,95)),4,0,10⟩
/-- Rotation entry 2771 in the panel certificates modulo 61. -/
def e61_2771 : Entry := ⟨((95,910,10),(-890,95,-190),(-190,10,895)),4,0,16⟩
/-- Rotation entry 2772 in the panel certificates modulo 61. -/
def e61_2772 : Entry := ⟨((-650,335,-550),(-290,-850,-175),(-575,50,710)),4,0,18⟩
/-- Rotation entry 2773 in the panel certificates modulo 61. -/
def e61_2773 : Entry := ⟨((-650,-550,335),(-290,-175,-850),(-575,710,50)),4,0,20⟩
/-- Rotation entry 2774 in the panel certificates modulo 61. -/
def e61_2774 : Entry := ⟨((190,785,-430),(-830,-10,-385),(-335,470,710)),4,0,40⟩
/-- Rotation entry 2775 in the panel certificates modulo 61. -/
def e61_2775 : Entry := ⟨((190,-430,785),(-830,-385,-10),(-335,710,470)),4,0,54⟩
/-- Rotation entry 2776 in the panel certificates modulo 61. -/
def e61_2776 : Entry := ⟨((-650,290,575),(-335,-850,50),(550,-175,710)),4,0,59⟩
/-- Rotation entry 2777 in the panel certificates modulo 61. -/
def e61_2777 : Entry := ⟨((-792,-435,-144),(-45,360,-840),(-456,720,333)),0,3,36⟩
/-- Rotation entry 2778 in the panel certificates modulo 61. -/
def e61_2778 : Entry := ⟨((-261,840,-252),(252,-180,-861),(840,315,180)),0,3,37⟩
/-- Rotation entry 2779 in the panel certificates modulo 61. -/
def e61_2779 : Entry := ⟨((-564,720,27),(-252,-165,-864),(-675,-540,300)),0,3,50⟩
/-- Rotation entry 2780 in the panel certificates modulo 61. -/
def e61_2780 : Entry := ⟨((-360,315,780),(699,-360,468),(-468,-780,99)),0,3,61⟩
/-- Rotation entry 2781 in the panel certificates modulo 61. -/
def e61_2781 : Entry := ⟨((468,-99,780),(-699,-468,360),(-360,780,315)),0,4,37⟩
/-- Rotation entry 2782 in the panel certificates modulo 61. -/
def e61_2782 : Entry := ⟨((-300,675,540),(-216,-612,645),(837,84,360)),0,4,50⟩
/-- Rotation entry 2783 in the panel certificates modulo 61. -/
def e61_2783 : Entry := ⟨((-792,-144,-435),(-45,-840,360),(-456,333,720)),0,4,60⟩
/-- Rotation entry 2784 in the panel certificates modulo 61. -/
def e61_2784 : Entry := ⟨((-261,-252,840),(252,-861,-180),(840,180,315)),0,4,61⟩
/-- Rotation entry 2785 in the panel certificates modulo 61. -/
def e61_2785 : Entry := ⟨((-850,-335,-50),(127,-190,-886),(-314,830,-223)),4,3,46⟩
/-- Rotation entry 2786 in the panel certificates modulo 61. -/
def e61_2786 : Entry := ⟨((-175,-710,550),(-278,-490,-721),(-854,305,122)),4,3,53⟩
/-- Rotation entry 2787 in the panel certificates modulo 61. -/
def e61_2787 : Entry := ⟨((-175,550,-710),(-278,-721,-490),(-854,122,305)),4,4,46⟩
/-- Rotation entry 2788 in the panel certificates modulo 61. -/
def e61_2788 : Entry := ⟨((-850,-50,-335),(127,-886,-190),(-314,-223,830)),4,4,53⟩
/-- Rotation entry 2789 in the panel certificates modulo 61. -/
def e61_2789 : Entry := ⟨((-900,165,0),(165,900,0),(0,0,-915)),0,0,1⟩
/-- Rotation entry 2790 in the panel certificates modulo 61. -/
def e61_2790 : Entry := ⟨((-720,435,360),(540,360,645),(165,720,-540)),0,0,3⟩
/-- Rotation entry 2791 in the panel certificates modulo 61. -/
def e61_2791 : Entry := ⟨((-540,645,360),(-165,-540,720),(720,360,435)),0,0,5⟩
/-- Rotation entry 2792 in the panel certificates modulo 61. -/
def e61_2792 : Entry := ⟨((-900,0,-165),(0,-915,0),(-165,0,900)),0,0,7⟩
/-- Rotation entry 2793 in the panel certificates modulo 61. -/
def e61_2793 : Entry := ⟨((-720,165,-540),(360,-540,-645),(-435,-720,360)),0,0,19⟩
/-- Rotation entry 2794 in the panel certificates modulo 61. -/
def e61_2794 : Entry := ⟨((-540,720,165),(645,360,540),(360,435,-720)),0,0,26⟩
/-- Rotation entry 2795 in the panel certificates modulo 61. -/
def e61_2795 : Entry := ⟨((-675,-540,300),(300,-675,-540),(540,-300,675)),0,0,50⟩
/-- Rotation entry 2796 in the panel certificates modulo 61. -/
def e61_2796 : Entry := ⟨((-315,-840,180),(360,45,840),(-780,360,315)),0,0,52⟩
/-- Rotation entry 2797 in the panel certificates modulo 61. -/
def e61_2797 : Entry := ⟨((-360,780,315),(699,468,-360),(-468,99,-780)),0,4,37⟩
/-- Rotation entry 2798 in the panel certificates modulo 61. -/
def e61_2798 : Entry := ⟨((-850,-335,-50),(-127,190,886),(-314,830,-223)),4,3,46⟩
/-- Rotation entry 2799 in the panel certificates modulo 61. -/
def e61_2799 : Entry := ⟨((-175,-710,550),(278,490,721),(-854,305,122)),4,3,53⟩
/-- Rotation entry 2800 in the panel certificates modulo 61. -/
def e61_2800 : Entry := ⟨((-360,645,540),(-435,360,-720),(-720,-540,165)),0,0,16⟩
/-- Rotation entry 2801 in the panel certificates modulo 61. -/
def e61_2801 : Entry := ⟨((0,900,165),(915,0,0),(0,165,-900)),0,0,30⟩
/-- Rotation entry 2802 in the panel certificates modulo 61. -/
def e61_2802 : Entry := ⟨((-840,-180,315),(360,-315,780),(-45,840,360)),0,0,35⟩
/-- Rotation entry 2803 in the panel certificates modulo 61. -/
def e61_2803 : Entry := ⟨((-815,-190,-370),(410,-230,-785),(70,-865,290)),4,0,36⟩
/-- Rotation entry 2804 in the panel certificates modulo 61. -/
def e61_2804 : Entry := ⟨((-815,-370,-190),(410,-785,-230),(70,290,-865)),4,0,60⟩
/-- Rotation entry 2805 in the panel certificates modulo 61. -/
def e61_2805 : Entry := ⟨((-36,645,648),(780,360,-315),(477,-540,564)),0,3,39⟩
/-- Rotation entry 2806 in the panel certificates modulo 61. -/
def e61_2806 : Entry := ⟨((-315,360,-780),(-648,-645,-36),(-564,540,477)),0,3,40⟩
/-- Rotation entry 2807 in the panel certificates modulo 61. -/
def e61_2807 : Entry := ⟨((-813,-360,-216),(216,45,-888),(360,-840,45)),0,3,53⟩
/-- Rotation entry 2808 in the panel certificates modulo 61. -/
def e61_2808 : Entry := ⟨((-780,315,-360),(-99,-780,-468),(468,360,-699)),0,3,56⟩
/-- Rotation entry 2809 in the panel certificates modulo 61. -/
def e61_2809 : Entry := ⟨((-780,-360,315),(-99,-468,-780),(468,-699,360)),0,4,39⟩
/-- Rotation entry 2810 in the panel certificates modulo 61. -/
def e61_2810 : Entry := ⟨((-813,-216,-360),(360,45,-840),(216,-888,45)),0,4,46⟩
/-- Rotation entry 2811 in the panel certificates modulo 61. -/
def e61_2811 : Entry := ⟨((-315,-780,360),(-648,-36,-645),(-564,477,540)),0,4,54⟩
/-- Rotation entry 2812 in the panel certificates modulo 61. -/
def e61_2812 : Entry := ⟨((-36,648,645),(780,-315,360),(477,564,-540)),0,4,56⟩
/-- Rotation entry 2813 in the panel certificates modulo 61. -/
def e61_2813 : Entry := ⟨((122,610,-671),(-305,-610,-610),(-854,305,122)),4,3,0⟩
/-- Rotation entry 2814 in the panel certificates modulo 61. -/
def e61_2814 : Entry := ⟨((190,815,-370),(230,-410,-785),(-865,70,-290)),4,0,39⟩
/-- Rotation entry 2815 in the panel certificates modulo 61. -/
def e61_2815 : Entry := ⟨((122,-671,610),(-305,-610,-610),(-854,122,305)),4,4,0⟩
/-- Rotation entry 2816 in the panel certificates modulo 61. -/
def e61_2816 : Entry := ⟨((190,-370,815),(230,-785,-410),(-865,-290,70)),4,0,56⟩
/-- Rotation entry 2817 in the panel certificates modulo 61. -/
def e61_2817 : Entry := ⟨((-610,610,-305),(-610,-305,610),(305,610,610)),4,0,0⟩
/-- Rotation entry 2818 in the panel certificates modulo 61. -/
def e61_2818 : Entry := ⟨((-815,-70,410),(-370,-290,-785),(-190,865,-230)),4,0,24⟩
/-- Rotation entry 2819 in the panel certificates modulo 61. -/
def e61_2819 : Entry := ⟨((-335,830,-190),(-710,-385,-430),(470,10,-785)),4,0,50⟩
/-- Rotation entry 2820 in the panel certificates modulo 61. -/
def e61_2820 : Entry := ⟨((-410,785,230),(-70,-290,865),(815,370,190)),4,0,60⟩
/-- Rotation entry 2821 in the panel certificates modulo 61. -/
def e61_2821 : Entry := ⟨((-45,360,-840),(-360,-780,-315),(-840,315,180)),0,0,36⟩
/-- Rotation entry 2822 in the panel certificates modulo 61. -/
def e61_2822 : Entry := ⟨((-710,-385,-430),(335,-830,190),(-470,-10,785)),4,0,50⟩
/-- Rotation entry 2823 in the panel certificates modulo 61. -/
def e61_2823 : Entry := ⟨((165,-720,540),(720,435,360),(-540,360,645)),0,0,10⟩
/-- Rotation entry 2824 in the panel certificates modulo 61. -/
def e61_2824 : Entry := ⟨((-815,410,-70),(-370,-785,-290),(-190,-230,865)),4,0,27⟩
/-- Rotation entry 2825 in the panel certificates modulo 61. -/
def e61_2825 : Entry := ⟨((-335,-190,830),(-710,-430,-385),(470,-785,10)),4,0,33⟩
/-- Rotation entry 2826 in the panel certificates modulo 61. -/
def e61_2826 : Entry := ⟨((-410,230,785),(-70,865,-290),(815,190,370)),4,0,36⟩
/-- Rotation entry 2827 in the panel certificates modulo 61. -/
def e61_2827 : Entry := ⟨((-710,-430,-385),(335,190,-830),(-470,785,-10)),4,0,33⟩
/-- Rotation entry 2828 in the panel certificates modulo 61. -/
def e61_2828 : Entry := ⟨((-315,-780,360),(840,-360,-45),(180,315,840)),0,0,54⟩
/-- Rotation entry 2829 in the panel certificates modulo 61. -/
def e61_2829 : Entry := ⟨((-732,0,-549),(549,0,-732),(0,-915,0)),0,3,0⟩
/-- Rotation entry 2830 in the panel certificates modulo 61. -/
def e61_2830 : Entry := ⟨((-610,671,122),(-305,-122,-854),(610,610,-305)),1,6,0⟩
/-- Rotation entry 2831 in the panel certificates modulo 61. -/
def e61_2831 : Entry := ⟨((-305,122,854),(610,-610,305),(-610,-671,-122)),4,6,0⟩
/-- Rotation entry 2832 in the panel certificates modulo 61. -/
def e61_2832 : Entry := ⟨((-610,122,671),(-305,-854,-122),(610,-305,610)),1,5,0⟩
/-- Rotation entry 2833 in the panel certificates modulo 61. -/
def e61_2833 : Entry := ⟨((-305,854,122),(610,305,-610),(-610,-122,-671)),4,5,0⟩
/-- Rotation entry 2834 in the panel certificates modulo 61. -/
def e61_2834 : Entry := ⟨((0,900,-165),(915,0,0),(0,-165,-900)),0,0,29⟩
/-- Rotation entry 2835 in the panel certificates modulo 61. -/
def e61_2835 : Entry := ⟨((70,410,815),(-290,785,-370),(-865,-230,190)),4,0,13⟩
/-- Rotation entry 2836 in the panel certificates modulo 61. -/
def e61_2836 : Entry := ⟨((-785,-10,470),(-430,385,-710),(190,830,335)),4,0,48⟩
/-- Rotation entry 2837 in the panel certificates modulo 61. -/
def e61_2837 : Entry := ⟨((-840,-180,-315),(261,252,-840),(-252,861,180)),0,4,61⟩
/-- Rotation entry 2838 in the panel certificates modulo 61. -/
def e61_2838 : Entry := ⟨((-490,670,385),(577,14,710),(-514,-623,430)),4,4,4⟩
/-- Rotation entry 2839 in the panel certificates modulo 61. -/
def e61_2839 : Entry := ⟨((-854,122,-305),(122,-671,-610),(-305,-610,610)),3,4,0⟩
/-- Rotation entry 2840 in the panel certificates modulo 61. -/
def e61_2840 : Entry := ⟨((-165,540,720),(540,645,-360),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 2841 in the panel certificates modulo 61. -/
def e61_2841 : Entry := ⟨((-675,-300,-540),(540,-675,-300),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 2842 in the panel certificates modulo 61. -/
def e61_2842 : Entry := ⟨((-840,180,315),(360,315,780),(45,840,-360)),0,0,60⟩
/-- Rotation entry 2843 in the panel certificates modulo 61. -/
def e61_2843 : Entry := ⟨((-10,895,190),(910,-10,95),(95,190,-890)),4,0,21⟩
/-- Rotation entry 2844 in the panel certificates modulo 61. -/
def e61_2844 : Entry := ⟨((-610,-305,610),(655,-490,410),(190,710,545)),4,0,52⟩
/-- Rotation entry 2845 in the panel certificates modulo 61. -/
def e61_2845 : Entry := ⟨((-470,710,335),(-10,385,-830),(785,430,190)),4,0,62⟩
/-- Rotation entry 2846 in the panel certificates modulo 61. -/
def e61_2846 : Entry := ⟨((-645,360,540),(-216,-837,300),(-612,-84,-675)),0,4,23⟩
/-- Rotation entry 2847 in the panel certificates modulo 61. -/
def e61_2847 : Entry := ⟨((45,840,360),(456,-333,720),(-792,-144,435)),0,4,38⟩
/-- Rotation entry 2848 in the panel certificates modulo 61. -/
def e61_2848 : Entry := ⟨((-689,-598,-70),(10,95,-910),(-602,686,65)),4,4,10⟩
/-- Rotation entry 2849 in the panel certificates modulo 61. -/
def e61_2849 : Entry := ⟨((-274,382,-785),(865,230,-190),(-118,799,430)),4,4,13⟩
/-- Rotation entry 2850 in the panel certificates modulo 61. -/
def e61_2850 : Entry := ⟨((-610,305,-610),(-122,-854,-305),(-671,-122,610)),1,4,0⟩
/-- Rotation entry 2851 in the panel certificates modulo 61. -/
def e61_2851 : Entry := ⟨((-360,720,-435),(645,540,360),(540,-165,-720)),0,0,28⟩
/-- Rotation entry 2852 in the panel certificates modulo 61. -/
def e61_2852 : Entry := ⟨((-785,-10,470),(190,830,335),(-430,385,-710)),4,0,48⟩
/-- Rotation entry 2853 in the panel certificates modulo 61. -/
def e61_2853 : Entry := ⟨((27,864,-300),(564,-252,-675),(720,165,540)),0,4,13⟩
/-- Rotation entry 2854 in the panel certificates modulo 61. -/
def e61_2854 : Entry := ⟨((-732,-549,0),(-99,132,900),(-540,720,-165)),0,4,25⟩
/-- Rotation entry 2855 in the panel certificates modulo 61. -/
def e61_2855 : Entry := ⟨((-813,-216,-360),(216,-888,45),(360,45,-840)),0,4,46⟩
/-- Rotation entry 2856 in the panel certificates modulo 61. -/
def e61_2856 : Entry := ⟨((315,780,-360),(564,-477,-540),(-648,-36,-645)),0,4,54⟩
/-- Rotation entry 2857 in the panel certificates modulo 61. -/
def e61_2857 : Entry := ⟨((-315,-180,-840),(-408,-756,315),(-756,483,180)),0,4,53⟩
/-- Rotation entry 2858 in the panel certificates modulo 61. -/
def e61_2858 : Entry := ⟨((-84,837,-360),(612,-216,-645),(675,300,540)),0,4,48⟩
/-- Rotation entry 2859 in the panel certificates modulo 61. -/
def e61_2859 : Entry := ⟨((70,815,410),(-290,-370,785),(-865,190,-230)),4,0,15⟩
/-- Rotation entry 2860 in the panel certificates modulo 61. -/
def e61_2860 : Entry := ⟨((-785,470,-10),(-430,-710,385),(190,335,830)),4,0,31⟩
/-- Rotation entry 2861 in the panel certificates modulo 61. -/
def e61_2861 : Entry := ⟨((-840,-315,-180),(261,-840,252),(-252,180,861)),0,3,37⟩
/-- Rotation entry 2862 in the panel certificates modulo 61. -/
def e61_2862 : Entry := ⟨((-490,385,670),(577,710,14),(-514,430,-623)),4,3,2⟩
/-- Rotation entry 2863 in the panel certificates modulo 61. -/
def e61_2863 : Entry := ⟨((-854,-305,122),(122,-610,-671),(-305,610,-610)),2,3,0⟩
/-- Rotation entry 2864 in the panel certificates modulo 61. -/
def e61_2864 : Entry := ⟨((-900,-165,0),(-165,900,0),(0,0,-915)),0,0,12⟩
/-- Rotation entry 2865 in the panel certificates modulo 61. -/
def e61_2865 : Entry := ⟨((-360,-540,645),(435,-720,-360),(720,165,540)),0,0,13⟩
/-- Rotation entry 2866 in the panel certificates modulo 61. -/
def e61_2866 : Entry := ⟨((-360,435,720),(-645,360,-540),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 2867 in the panel certificates modulo 61. -/
def e61_2867 : Entry := ⟨((-315,-840,-180),(780,-360,315),(-360,-45,840)),0,0,46⟩
/-- Rotation entry 2868 in the panel certificates modulo 61. -/
def e61_2868 : Entry := ⟨((-10,190,895),(910,95,-10),(95,-890,190)),4,0,23⟩
/-- Rotation entry 2869 in the panel certificates modulo 61. -/
def e61_2869 : Entry := ⟨((-470,335,710),(-10,-830,385),(785,190,430)),4,0,35⟩
/-- Rotation entry 2870 in the panel certificates modulo 61. -/
def e61_2870 : Entry := ⟨((-610,610,-305),(655,410,-490),(190,545,710)),4,0,42⟩
/-- Rotation entry 2871 in the panel certificates modulo 61. -/
def e61_2871 : Entry := ⟨((-645,540,360),(-216,300,-837),(-612,-675,-84)),0,3,21⟩
/-- Rotation entry 2872 in the panel certificates modulo 61. -/
def e61_2872 : Entry := ⟨((45,360,840),(456,720,-333),(-792,435,-144)),0,3,59⟩
/-- Rotation entry 2873 in the panel certificates modulo 61. -/
def e61_2873 : Entry := ⟨((-689,-70,-598),(10,-910,95),(-602,65,686)),4,3,5⟩
/-- Rotation entry 2874 in the panel certificates modulo 61. -/
def e61_2874 : Entry := ⟨((-274,-785,382),(865,-190,230),(-118,430,799)),4,3,15⟩
/-- Rotation entry 2875 in the panel certificates modulo 61. -/
def e61_2875 : Entry := ⟨((-315,-840,-180),(-408,315,-756),(-756,180,483)),0,3,46⟩
/-- Rotation entry 2876 in the panel certificates modulo 61. -/
def e61_2876 : Entry := ⟨((-84,-360,837),(612,-645,-216),(675,540,300)),0,3,31⟩
/-- Rotation entry 2877 in the panel certificates modulo 61. -/
def e61_2877 : Entry := ⟨((-610,-610,305),(-122,-305,-854),(-671,610,-122)),1,3,0⟩
/-- Rotation entry 2878 in the panel certificates modulo 61. -/
def e61_2878 : Entry := ⟨((540,165,720),(360,720,-435),(-645,540,360)),0,0,21⟩
/-- Rotation entry 2879 in the panel certificates modulo 61. -/
def e61_2879 : Entry := ⟨((-645,-540,360),(-540,165,-720),(360,-720,-435)),0,0,27⟩
/-- Rotation entry 2880 in the panel certificates modulo 61. -/
def e61_2880 : Entry := ⟨((-785,470,-10),(190,335,830),(-430,-710,385)),4,0,31⟩
/-- Rotation entry 2881 in the panel certificates modulo 61. -/
def e61_2881 : Entry := ⟨((27,-300,864),(564,-675,-252),(720,540,165)),0,3,15⟩
/-- Rotation entry 2882 in the panel certificates modulo 61. -/
def e61_2882 : Entry := ⟨((-540,-165,720),(-732,0,-549),(99,-900,-132)),0,3,22⟩
/-- Rotation entry 2883 in the panel certificates modulo 61. -/
def e61_2883 : Entry := ⟨((-671,-610,122),(610,-610,305),(-122,305,854)),4,2,0⟩
/-- Rotation entry 2884 in the panel certificates modulo 61. -/
def e61_2884 : Entry := ⟨((-165,-540,720),(-540,645,360),(-720,-360,-435)),0,0,5⟩
/-- Rotation entry 2885 in the panel certificates modulo 61. -/
def e61_2885 : Entry := ⟨((-435,-720,-360),(720,-165,-540),(360,-540,645)),0,0,20⟩
/-- Rotation entry 2886 in the panel certificates modulo 61. -/
def e61_2886 : Entry := ⟨((-360,45,-840),(780,360,-315),(315,-840,-180)),0,0,39⟩
/-- Rotation entry 2887 in the panel certificates modulo 61. -/
def e61_2887 : Entry := ⟨((-180,-840,-315),(315,-360,780),(-840,45,360)),0,0,40⟩
/-- Rotation entry 2888 in the panel certificates modulo 61. -/
def e61_2888 : Entry := ⟨((-575,-710,-50),(650,-550,335),(-290,175,850)),1,0,13⟩
/-- Rotation entry 2889 in the panel certificates modulo 61. -/
def e61_2889 : Entry := ⟨((-50,-710,-575),(-335,550,-650),(-850,-175,290)),1,0,21⟩
/-- Rotation entry 2890 in the panel certificates modulo 61. -/
def e61_2890 : Entry := ⟨((-50,-575,-710),(-335,-650,550),(-850,290,-175)),1,0,23⟩
/-- Rotation entry 2891 in the panel certificates modulo 61. -/
def e61_2891 : Entry := ⟨((-610,-655,-190),(305,-490,710),(-610,410,545)),1,0,29⟩
/-- Rotation entry 2892 in the panel certificates modulo 61. -/
def e61_2892 : Entry := ⟨((-610,-190,-655),(305,710,-490),(-610,545,410)),1,0,30⟩
/-- Rotation entry 2893 in the panel certificates modulo 61. -/
def e61_2893 : Entry := ⟨((-815,190,370),(70,865,-290),(-410,-230,-785)),1,0,37⟩
/-- Rotation entry 2894 in the panel certificates modulo 61. -/
def e61_2894 : Entry := ⟨((-470,-335,-710),(785,-190,-430),(10,-830,385)),1,0,38⟩
/-- Rotation entry 2895 in the panel certificates modulo 61. -/
def e61_2895 : Entry := ⟨((-610,-305,610),(-610,610,-305),(-305,-610,-610)),4,0,0⟩
/-- Rotation entry 2896 in the panel certificates modulo 61. -/
def e61_2896 : Entry := ⟨((-360,435,-720),(540,720,165),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 2897 in the panel certificates modulo 61. -/
def e61_2897 : Entry := ⟨((-645,360,-540),(-360,435,720),(540,720,-165)),0,0,24⟩
/-- Rotation entry 2898 in the panel certificates modulo 61. -/
def e61_2898 : Entry := ⟨((-840,-360,-45),(-180,315,840),(-315,780,-360)),0,0,55⟩
/-- Rotation entry 2899 in the panel certificates modulo 61. -/
def e61_2899 : Entry := ⟨((-490,-385,-670),(65,770,-490),(770,-310,-385)),1,0,11⟩
/-- Rotation entry 2900 in the panel certificates modulo 61. -/
def e61_2900 : Entry := ⟨((-655,410,-490),(-190,545,710),(610,610,-305)),1,0,43⟩
/-- Rotation entry 2901 in the panel certificates modulo 61. -/
def e61_2901 : Entry := ⟨((10,385,-830),(785,-430,-190),(-470,-710,-335)),1,0,59⟩
/-- Rotation entry 2902 in the panel certificates modulo 61. -/
def e61_2902 : Entry := ⟨((-815,370,190),(70,-290,865),(-410,-785,-230)),1,0,61⟩
/-- Rotation entry 2903 in the panel certificates modulo 61. -/
def e61_2903 : Entry := ⟨((-252,564,-675),(165,720,540),(-864,-27,300)),0,1,2⟩
/-- Rotation entry 2904 in the panel certificates modulo 61. -/
def e61_2904 : Entry := ⟨((-531,192,-720),(-192,819,360),(720,360,-435)),0,1,4⟩
/-- Rotation entry 2905 in the panel certificates modulo 61. -/
def e61_2905 : Entry := ⟨((180,315,-840),(483,-756,-180),(-756,-408,-315)),0,1,44⟩
/-- Rotation entry 2906 in the panel certificates modulo 61. -/
def e61_2906 : Entry := ⟨((-252,-675,564),(165,540,720),(-864,300,-27)),0,2,4⟩
/-- Rotation entry 2907 in the panel certificates modulo 61. -/
def e61_2907 : Entry := ⟨((180,-840,315),(483,-180,-756),(-756,-315,-408)),0,2,51⟩
/-- Rotation entry 2908 in the panel certificates modulo 61. -/
def e61_2908 : Entry := ⟨((-165,-540,-720),(-720,-360,435),(-540,645,-360)),0,0,4⟩
/-- Rotation entry 2909 in the panel certificates modulo 61. -/
def e61_2909 : Entry := ⟨((-190,-655,-610),(710,-490,305),(-545,-410,610)),1,0,12⟩
/-- Rotation entry 2910 in the panel certificates modulo 61. -/
def e61_2910 : Entry := ⟨((-830,10,385),(-190,785,-430),(335,470,710)),1,0,45⟩
/-- Rotation entry 2911 in the panel certificates modulo 61. -/
def e61_2911 : Entry := ⟨((-214,-385,-802),(-602,670,-161),(-655,-490,410)),1,2,57⟩
/-- Rotation entry 2912 in the panel certificates modulo 61. -/
def e61_2912 : Entry := ⟨((-190,-610,-655),(710,305,-490),(-545,610,-410)),1,0,7⟩
/-- Rotation entry 2913 in the panel certificates modulo 61. -/
def e61_2913 : Entry := ⟨((-830,385,10),(-190,-430,785),(335,710,470)),1,0,55⟩
/-- Rotation entry 2914 in the panel certificates modulo 61. -/
def e61_2914 : Entry := ⟨((-360,840,45),(-216,-45,-888),(-813,-360,216)),0,2,43⟩
/-- Rotation entry 2915 in the panel certificates modulo 61. -/
def e61_2915 : Entry := ⟨((-214,-802,-385),(-602,-161,670),(-655,410,-490)),1,1,43⟩
/-- Rotation entry 2916 in the panel certificates modulo 61. -/
def e61_2916 : Entry := ⟨((305,-610,-610),(610,-305,610),(-610,-610,305)),1,0,0⟩
/-- Rotation entry 2917 in the panel certificates modulo 61. -/
def e61_2917 : Entry := ⟨((-720,-540,-165),(-435,360,720),(-360,645,-540)),0,0,15⟩
/-- Rotation entry 2918 in the panel certificates modulo 61. -/
def e61_2918 : Entry := ⟨((315,180,-840),(360,-840,-45),(-780,-315,-360)),0,0,43⟩
/-- Rotation entry 2919 in the panel certificates modulo 61. -/
def e61_2919 : Entry := ⟨((-545,190,-710),(-410,655,490),(610,610,-305)),1,0,44⟩
/-- Rotation entry 2920 in the panel certificates modulo 61. -/
def e61_2920 : Entry := ⟨((-720,-360,-435),(-192,819,-360),(531,-192,-720)),0,1,5⟩
/-- Rotation entry 2921 in the panel certificates modulo 61. -/
def e61_2921 : Entry := ⟨((-333,840,-144),(-456,-45,792),(-720,-360,-435)),0,2,5⟩
/-- Rotation entry 2922 in the panel certificates modulo 61. -/
def e61_2922 : Entry := ⟨((-898,-70,161),(175,-290,850),(14,-865,-298)),1,2,2⟩
/-- Rotation entry 2923 in the panel certificates modulo 61. -/
def e61_2923 : Entry := ⟨((-45,-360,-840),(840,315,-180),(360,-780,315)),0,0,59⟩
/-- Rotation entry 2924 in the panel certificates modulo 61. -/
def e61_2924 : Entry := ⟨((-10,-895,-190),(95,-190,890),(-910,-10,95)),1,0,28⟩
/-- Rotation entry 2925 in the panel certificates modulo 61. -/
def e61_2925 : Entry := ⟨((-531,192,-720),(192,-819,-360),(720,360,-435)),0,1,4⟩
/-- Rotation entry 2926 in the panel certificates modulo 61. -/
def e61_2926 : Entry := ⟨((192,531,-720),(360,-720,-435),(-819,-192,-360)),0,1,27⟩
/-- Rotation entry 2927 in the panel certificates modulo 61. -/
def e61_2927 : Entry := ⟨((-540,165,-720),(-99,-900,-132),(732,0,-549)),0,2,27⟩
/-- Rotation entry 2928 in the panel certificates modulo 61. -/
def e61_2928 : Entry := ⟨((-333,-144,840),(-456,792,-45),(-720,-435,-360)),0,1,10⟩
/-- Rotation entry 2929 in the panel certificates modulo 61. -/
def e61_2929 : Entry := ⟨((-720,-435,-360),(-192,-360,819),(531,-720,-192)),0,2,10⟩
/-- Rotation entry 2930 in the panel certificates modulo 61. -/
def e61_2930 : Entry := ⟨((-898,161,-70),(175,850,-290),(14,-298,-865)),1,1,4⟩
/-- Rotation entry 2931 in the panel certificates modulo 61. -/
def e61_2931 : Entry := ⟨((0,-915,0),(915,0,0),(0,0,915)),0,0,0⟩
/-- Rotation entry 2932 in the panel certificates modulo 61. -/
def e61_2932 : Entry := ⟨((-540,-720,165),(-99,-132,-900),(732,-549,0)),0,1,24⟩
/-- Rotation entry 2933 in the panel certificates modulo 61. -/
def e61_2933 : Entry := ⟨((-531,-720,192),(192,-360,-819),(720,-435,360)),0,2,2⟩
/-- Rotation entry 2934 in the panel certificates modulo 61. -/
def e61_2934 : Entry := ⟨((192,-720,531),(360,-435,-720),(-819,-360,-192)),0,2,24⟩
/-- Rotation entry 2935 in the panel certificates modulo 61. -/
def e61_2935 : Entry := ⟨((0,0,-915),(-732,-549,0),(-549,732,0)),0,4,0⟩
/-- Rotation entry 2936 in the panel certificates modulo 61. -/
def e61_2936 : Entry := ⟨((0,732,549),(0,-549,732),(915,0,0)),0,6,0⟩
/-- Rotation entry 2937 in the panel certificates modulo 61. -/
def e61_2937 : Entry := ⟨((-305,610,610),(854,122,305),(122,671,-610)),1,1,0⟩
/-- Rotation entry 2938 in the panel certificates modulo 61. -/
def e61_2938 : Entry := ⟨((-675,-540,-300),(-540,300,675),(-300,675,-540)),0,0,31⟩
/-- Rotation entry 2939 in the panel certificates modulo 61. -/
def e61_2939 : Entry := ⟨((180,840,-315),(315,-360,-780),(-840,45,-360)),0,0,58⟩
/-- Rotation entry 2940 in the panel certificates modulo 61. -/
def e61_2940 : Entry := ⟨((-710,-50,-575),(-175,-850,290),(-550,335,650)),1,0,4⟩
/-- Rotation entry 2941 in the panel certificates modulo 61. -/
def e61_2941 : Entry := ⟨((-410,70,-815),(-785,-290,370),(-230,865,190)),1,0,10⟩
/-- Rotation entry 2942 in the panel certificates modulo 61. -/
def e61_2942 : Entry := ⟨((-70,815,410),(290,-370,785),(-865,-190,230)),1,0,18⟩
/-- Rotation entry 2943 in the panel certificates modulo 61. -/
def e61_2943 : Entry := ⟨((-70,410,815),(290,785,-370),(-865,230,-190)),1,0,20⟩
/-- Rotation entry 2944 in the panel certificates modulo 61. -/
def e61_2944 : Entry := ⟨((-335,550,-650),(-50,-710,-575),(850,175,-290)),1,0,21⟩
/-- Rotation entry 2945 in the panel certificates modulo 61. -/
def e61_2945 : Entry := ⟨((-410,655,490),(610,610,-305),(545,-190,710)),1,0,44⟩
/-- Rotation entry 2946 in the panel certificates modulo 61. -/
def e61_2946 : Entry := ⟨((-910,65,-70),(-70,-910,65),(65,-70,-910)),1,0,50⟩
/-- Rotation entry 2947 in the panel certificates modulo 61. -/
def e61_2947 : Entry := ⟨((-385,-10,830),(430,-785,190),(-710,-470,-335)),1,0,52⟩
/-- Rotation entry 2948 in the panel certificates modulo 61. -/
def e61_2948 : Entry := ⟨((-815,370,190),(-410,-785,-230),(70,-290,865)),1,0,61⟩
/-- Rotation entry 2949 in the panel certificates modulo 61. -/
def e61_2949 : Entry := ⟨((-290,785,-370),(70,410,815),(865,230,-190)),4,0,13⟩
/-- Rotation entry 2950 in the panel certificates modulo 61. -/
def e61_2950 : Entry := ⟨((-335,50,-850),(650,-575,-290),(-550,-710,175)),4,0,38⟩
/-- Rotation entry 2951 in the panel certificates modulo 61. -/
def e61_2951 : Entry := ⟨((-540,99,-732),(720,-132,-549),(-165,-900,0)),0,6,1⟩
/-- Rotation entry 2952 in the panel certificates modulo 61. -/
def e61_2952 : Entry := ⟨((-540,645,-360),(675,612,84),(-300,216,837)),0,6,4⟩
/-- Rotation entry 2953 in the panel certificates modulo 61. -/
def e61_2953 : Entry := ⟨((-675,84,-612),(-300,-837,216),(540,-360,-645)),0,6,10⟩
/-- Rotation entry 2954 in the panel certificates modulo 61. -/
def e61_2954 : Entry := ⟨((315,564,648),(-360,-540,645),(-780,477,-36)),0,6,13⟩
/-- Rotation entry 2955 in the panel certificates modulo 61. -/
def e61_2955 : Entry := ⟨((-840,-315,-180),(315,-408,-756),(-180,756,-483)),0,6,37⟩
/-- Rotation entry 2956 in the panel certificates modulo 61. -/
def e61_2956 : Entry := ⟨((-840,180,-315),(-315,-756,408),(-180,483,756)),0,6,38⟩
/-- Rotation entry 2957 in the panel certificates modulo 61. -/
def e61_2957 : Entry := ⟨((-315,840,180),(-180,-252,861),(-840,-261,-252)),0,6,39⟩
/-- Rotation entry 2958 in the panel certificates modulo 61. -/
def e61_2958 : Entry := ⟨((-360,-699,-468),(315,360,-780),(-780,468,-99)),0,6,45⟩
/-- Rotation entry 2959 in the panel certificates modulo 61. -/
def e61_2959 : Entry := ⟨((315,840,180),(180,-252,861),(-840,261,252)),0,6,46⟩
/-- Rotation entry 2960 in the panel certificates modulo 61. -/
def e61_2960 : Entry := ⟨((-360,-45,-840),(-720,-456,333),(-435,792,144)),0,6,52⟩
/-- Rotation entry 2961 in the panel certificates modulo 61. -/
def e61_2961 : Entry := ⟨((-360,315,780),(645,648,36),(-540,564,-477)),0,6,61⟩
/-- Rotation entry 2962 in the panel certificates modulo 61. -/
def e61_2962 : Entry := ⟨((360,315,-780),(-45,-840,-360),(-840,180,-315)),0,0,38⟩
/-- Rotation entry 2963 in the panel certificates modulo 61. -/
def e61_2963 : Entry := ⟨((-290,-175,-850),(575,-710,-50),(-650,-550,335)),4,0,20⟩
/-- Rotation entry 2964 in the panel certificates modulo 61. -/
def e61_2964 : Entry := ⟨((95,190,-890),(-10,895,190),(-910,10,-95)),4,0,21⟩
/-- Rotation entry 2965 in the panel certificates modulo 61. -/
def e61_2965 : Entry := ⟨((-175,710,-550),(290,575,650),(-850,50,335)),1,0,56⟩
/-- Rotation entry 2966 in the panel certificates modulo 61. -/
def e61_2966 : Entry := ⟨((-305,-122,-854),(610,610,-305),(610,-671,-122)),1,6,0⟩
/-- Rotation entry 2967 in the panel certificates modulo 61. -/
def e61_2967 : Entry := ⟨((-720,-360,-435),(-192,819,-360),(-531,192,720)),0,1,5⟩
/-- Rotation entry 2968 in the panel certificates modulo 61. -/
def e61_2968 : Entry := ⟨((-305,610,610),(854,305,122),(122,-610,671)),1,2,0⟩
/-- Rotation entry 2969 in the panel certificates modulo 61. -/
def e61_2969 : Entry := ⟨((-710,-575,-50),(-175,290,-850),(-550,650,335)),1,0,2⟩
/-- Rotation entry 2970 in the panel certificates modulo 61. -/
def e61_2970 : Entry := ⟨((-335,-650,550),(-50,-575,-710),(850,-290,175)),1,0,23⟩
/-- Rotation entry 2971 in the panel certificates modulo 61. -/
def e61_2971 : Entry := ⟨((-910,-70,65),(-70,65,-910),(65,-910,-70)),1,0,33⟩
/-- Rotation entry 2972 in the panel certificates modulo 61. -/
def e61_2972 : Entry := ⟨((-550,710,-175),(335,50,-850),(-650,-575,-290)),1,0,35⟩
/-- Rotation entry 2973 in the panel certificates modulo 61. -/
def e61_2973 : Entry := ⟨((-385,830,-10),(430,190,-785),(-710,-335,-470)),1,0,42⟩
/-- Rotation entry 2974 in the panel certificates modulo 61. -/
def e61_2974 : Entry := ⟨((-410,490,655),(610,-305,610),(545,710,-190)),1,0,51⟩
/-- Rotation entry 2975 in the panel certificates modulo 61. -/
def e61_2975 : Entry := ⟨((-190,610,655),(545,610,-410),(-710,305,-490)),4,0,6⟩
/-- Rotation entry 2976 in the panel certificates modulo 61. -/
def e61_2976 : Entry := ⟨((-290,-370,785),(70,815,410),(865,-190,230)),4,0,15⟩
/-- Rotation entry 2977 in the panel certificates modulo 61. -/
def e61_2977 : Entry := ⟨((50,-335,850),(575,-650,-290),(710,550,175)),4,0,51⟩
/-- Rotation entry 2978 in the panel certificates modulo 61. -/
def e61_2978 : Entry := ⟨((-335,-850,50),(650,-290,-575),(-550,175,-710)),4,0,59⟩
/-- Rotation entry 2979 in the panel certificates modulo 61. -/
def e61_2979 : Entry := ⟨((-540,-360,645),(675,84,612),(-300,837,216)),0,5,2⟩
/-- Rotation entry 2980 in the panel certificates modulo 61. -/
def e61_2980 : Entry := ⟨((-675,-612,84),(-300,216,-837),(540,-645,-360)),0,5,5⟩
/-- Rotation entry 2981 in the panel certificates modulo 61. -/
def e61_2981 : Entry := ⟨((-540,-732,99),(720,-549,-132),(-165,0,-900)),0,5,6⟩
/-- Rotation entry 2982 in the panel certificates modulo 61. -/
def e61_2982 : Entry := ⟨((315,648,564),(-360,645,-540),(-780,-36,477)),0,5,15⟩
/-- Rotation entry 2983 in the panel certificates modulo 61. -/
def e61_2983 : Entry := ⟨((-540,564,477),(645,648,-36),(-360,315,-780)),0,5,35⟩
/-- Rotation entry 2984 in the panel certificates modulo 61. -/
def e61_2984 : Entry := ⟨((-360,780,315),(645,36,648),(-540,-477,564)),0,5,37⟩
/-- Rotation entry 2985 in the panel certificates modulo 61. -/
def e61_2985 : Entry := ⟨((-360,-840,-45),(-720,333,-456),(-435,144,792)),0,5,42⟩
/-- Rotation entry 2986 in the panel certificates modulo 61. -/
def e61_2986 : Entry := ⟨((315,180,840),(180,861,-252),(-840,252,261)),0,5,53⟩
/-- Rotation entry 2987 in the panel certificates modulo 61. -/
def e61_2987 : Entry := ⟨((-360,-468,-699),(315,-780,360),(-780,-99,468)),0,5,55⟩
/-- Rotation entry 2988 in the panel certificates modulo 61. -/
def e61_2988 : Entry := ⟨((-315,180,840),(-180,861,-252),(-840,-252,-261)),0,5,56⟩
/-- Rotation entry 2989 in the panel certificates modulo 61. -/
def e61_2989 : Entry := ⟨((-840,-315,180),(-315,408,-756),(-180,756,483)),0,5,59⟩
/-- Rotation entry 2990 in the panel certificates modulo 61. -/
def e61_2990 : Entry := ⟨((-840,-180,-315),(315,-756,-408),(-180,-483,756)),0,5,61⟩
/-- Rotation entry 2991 in the panel certificates modulo 61. -/
def e61_2991 : Entry := ⟨((95,-890,190),(-10,190,895),(-910,-95,10)),4,0,23⟩
/-- Rotation entry 2992 in the panel certificates modulo 61. -/
def e61_2992 : Entry := ⟨((-645,-36,-648),(540,477,-564),(360,-780,-315)),0,5,37⟩
/-- Rotation entry 2993 in the panel certificates modulo 61. -/
def e61_2993 : Entry := ⟨((-710,-305,490),(-190,-610,-655),(545,-610,410)),1,0,7⟩
/-- Rotation entry 2994 in the panel certificates modulo 61. -/
def e61_2994 : Entry := ⟨((-720,-435,-360),(-192,-360,819),(-531,720,192)),0,2,10⟩
/-- Rotation entry 2995 in the panel certificates modulo 61. -/
def e61_2995 : Entry := ⟨((0,915,0),(732,0,-549),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 2996 in the panel certificates modulo 61. -/
def e61_2996 : Entry := ⟨((165,900,0),(-900,165,0),(0,0,915)),0,0,1⟩
/-- Rotation entry 2997 in the panel certificates modulo 61. -/
def e61_2997 : Entry := ⟨((435,360,720),(720,-540,-165),(360,645,-540)),0,0,18⟩
/-- Rotation entry 2998 in the panel certificates modulo 61. -/
def e61_2998 : Entry := ⟨((840,315,180),(360,-780,-315),(45,360,-840)),0,0,37⟩
/-- Rotation entry 2999 in the panel certificates modulo 61. -/
def e61_2999 : Entry := ⟨((780,360,-315),(-360,45,-840),(-315,840,180)),0,0,39⟩
/-- Rotation entry 3000 in the panel certificates modulo 61. -/
def e61_3000 : Entry := ⟨((-180,-315,840),(840,-360,45),(315,780,360)),0,0,44⟩
/-- Rotation entry 3001 in the panel certificates modulo 61. -/
def e61_3001 : Entry := ⟨((-180,315,840),(-840,-360,-45),(315,-780,360)),0,0,55⟩
/-- Rotation entry 3002 in the panel certificates modulo 61. -/
def e61_3002 : Entry := ⟨((840,315,-180),(-45,-360,-840),(-360,780,-315)),0,0,59⟩
/-- Rotation entry 3003 in the panel certificates modulo 61. -/
def e61_3003 : Entry := ⟨((360,315,780),(-840,180,315),(-45,-840,360)),0,0,60⟩
/-- Rotation entry 3004 in the panel certificates modulo 61. -/
def e61_3004 : Entry := ⟨((-290,370,785),(865,190,230),(-70,815,-410)),2,0,17⟩
/-- Rotation entry 3005 in the panel certificates modulo 61. -/
def e61_3005 : Entry := ⟨((95,890,190),(-910,95,10),(-10,-190,895)),2,0,25⟩
/-- Rotation entry 3006 in the panel certificates modulo 61. -/
def e61_3006 : Entry := ⟨((910,-65,-70),(-65,70,-910),(70,910,65)),2,0,31⟩
/-- Rotation entry 3007 in the panel certificates modulo 61. -/
def e61_3007 : Entry := ⟨((-490,410,655),(305,-610,610),(710,545,190)),2,0,38⟩
/-- Rotation entry 3008 in the panel certificates modulo 61. -/
def e61_3008 : Entry := ⟨((335,710,-470),(830,-385,10),(-190,-430,-785)),2,0,41⟩
/-- Rotation entry 3009 in the panel certificates modulo 61. -/
def e61_3009 : Entry := ⟨((-70,65,910),(65,-910,70),(910,70,65)),2,0,49⟩
/-- Rotation entry 3010 in the panel certificates modulo 61. -/
def e61_3010 : Entry := ⟨((540,360,-645),(477,-780,-36),(564,315,648)),0,3,2⟩
/-- Rotation entry 3011 in the panel certificates modulo 61. -/
def e61_3011 : Entry := ⟨((333,840,-144),(-456,45,-792),(-720,360,435)),0,3,8⟩
/-- Rotation entry 3012 in the panel certificates modulo 61. -/
def e61_3012 : Entry := ⟨((-252,675,-564),(-864,-300,27),(165,-540,-720)),0,3,9⟩
/-- Rotation entry 3013 in the panel certificates modulo 61. -/
def e61_3013 : Entry := ⟨((645,-360,540),(-648,-315,564),(36,780,477)),0,3,24⟩
/-- Rotation entry 3014 in the panel certificates modulo 61. -/
def e61_3014 : Entry := ⟨((192,819,-360),(-531,-192,-720),(720,-360,-435)),0,4,8⟩
/-- Rotation entry 3015 in the panel certificates modulo 61. -/
def e61_3015 : Entry := ⟨((216,837,300),(-612,-84,675),(-645,360,-540)),0,4,24⟩
/-- Rotation entry 3016 in the panel certificates modulo 61. -/
def e61_3016 : Entry := ⟨((-315,-180,840),(756,-483,180),(408,756,315)),0,4,43⟩
/-- Rotation entry 3017 in the panel certificates modulo 61. -/
def e61_3017 : Entry := ⟨((-300,837,216),(-540,-360,645),(-675,-84,-612)),0,5,2⟩
/-- Rotation entry 3018 in the panel certificates modulo 61. -/
def e61_3018 : Entry := ⟨((-300,-216,837),(675,-612,84),(540,645,360)),0,5,8⟩
/-- Rotation entry 3019 in the panel certificates modulo 61. -/
def e61_3019 : Entry := ⟨((900,99,132),(0,-732,549),(165,-540,-720)),0,5,9⟩
/-- Rotation entry 3020 in the panel certificates modulo 61. -/
def e61_3020 : Entry := ⟨((540,720,-165),(300,-27,864),(675,-564,-252)),0,5,24⟩
/-- Rotation entry 3021 in the panel certificates modulo 61. -/
def e61_3021 : Entry := ⟨((720,-435,360),(540,360,-645),(165,720,540)),0,0,2⟩
/-- Rotation entry 3022 in the panel certificates modulo 61. -/
def e61_3022 : Entry := ⟨((430,385,710),(785,-10,-470),(-190,830,-335)),2,0,33⟩
/-- Rotation entry 3023 in the panel certificates modulo 61. -/
def e61_3023 : Entry := ⟨((710,470,-335),(430,-785,-190),(385,10,830)),2,0,46⟩
/-- Rotation entry 3024 in the panel certificates modulo 61. -/
def e61_3024 : Entry := ⟨((-190,545,-710),(655,-410,-490),(610,610,305)),2,0,53⟩
/-- Rotation entry 3025 in the panel certificates modulo 61. -/
def e61_3025 : Entry := ⟨((540,645,360),(-477,-36,780),(564,-648,315)),0,1,8⟩
/-- Rotation entry 3026 in the panel certificates modulo 61. -/
def e61_3026 : Entry := ⟨((477,36,780),(564,-648,-315),(-540,-645,360)),0,1,9⟩
/-- Rotation entry 3027 in the panel certificates modulo 61. -/
def e61_3027 : Entry := ⟨((819,192,-360),(360,-720,435),(192,531,720)),0,1,28⟩
/-- Rotation entry 3028 in the panel certificates modulo 61. -/
def e61_3028 : Entry := ⟨((-477,564,540),(-780,-315,-360),(36,648,-645)),0,1,43⟩
/-- Rotation entry 3029 in the panel certificates modulo 61. -/
def e61_3029 : Entry := ⟨((813,-216,360),(360,-45,-840),(216,888,45)),0,1,57⟩
/-- Rotation entry 3030 in the panel certificates modulo 61. -/
def e61_3030 : Entry := ⟨((864,300,-27),(165,-540,-720),(-252,675,-564)),0,3,9⟩
/-- Rotation entry 3031 in the panel certificates modulo 61. -/
def e61_3031 : Entry := ⟨((99,900,-132),(-732,0,-549),(540,-165,-720)),0,3,28⟩
/-- Rotation entry 3032 in the panel certificates modulo 61. -/
def e61_3032 : Entry := ⟨((840,360,-45),(333,-720,456),(144,-435,-792)),0,3,41⟩
/-- Rotation entry 3033 in the panel certificates modulo 61. -/
def e61_3033 : Entry := ⟨((-468,360,699),(99,-780,468),(-780,-315,-360)),0,3,43⟩
/-- Rotation entry 3034 in the panel certificates modulo 61. -/
def e61_3034 : Entry := ⟨((0,732,-549),(165,-540,-720),(900,99,132)),0,5,9⟩
/-- Rotation entry 3035 in the panel certificates modulo 61. -/
def e61_3035 : Entry := ⟨((540,720,-165),(-300,27,-864),(675,-564,-252)),0,5,24⟩
/-- Rotation entry 3036 in the panel certificates modulo 61. -/
def e61_3036 : Entry := ⟨((675,-252,564),(540,-165,-720),(300,864,27)),0,5,28⟩
/-- Rotation entry 3037 in the panel certificates modulo 61. -/
def e61_3037 : Entry := ⟨((840,261,-252),(180,252,861),(-315,840,-180)),0,5,57⟩
/-- Rotation entry 3038 in the panel certificates modulo 61. -/
def e61_3038 : Entry := ⟨((-242,694,545),(-50,-575,710),(-881,-158,-190)),2,1,24⟩
/-- Rotation entry 3039 in the panel certificates modulo 61. -/
def e61_3039 : Entry := ⟨((-623,514,-430),(670,490,-385),(-14,577,710)),2,4,28⟩
/-- Rotation entry 3040 in the panel certificates modulo 61. -/
def e61_3040 : Entry := ⟨((650,113,634),(-550,566,463),(335,710,-470)),2,5,41⟩
/-- Rotation entry 3041 in the panel certificates modulo 61. -/
def e61_3041 : Entry := ⟨((840,180,315),(360,-315,-780),(-45,840,-360)),0,0,61⟩
/-- Rotation entry 3042 in the panel certificates modulo 61. -/
def e61_3042 : Entry := ⟨((-10,470,-785),(-830,-335,-190),(-385,710,430)),2,0,32⟩
/-- Rotation entry 3043 in the panel certificates modulo 61. -/
def e61_3043 : Entry := ⟨((650,290,-575),(335,-850,-50),(550,175,710)),2,0,36⟩
/-- Rotation entry 3044 in the panel certificates modulo 61. -/
def e61_3044 : Entry := ⟨((370,190,815),(290,-865,70),(785,230,-410)),2,0,44⟩
/-- Rotation entry 3045 in the panel certificates modulo 61. -/
def e61_3045 : Entry := ⟨((-65,910,-70),(-70,65,910),(-910,-70,-65)),2,0,49⟩
/-- Rotation entry 3046 in the panel certificates modulo 61. -/
def e61_3046 : Entry := ⟨((230,410,-785),(-865,-70,-290),(-190,815,370)),2,0,52⟩
/-- Rotation entry 3047 in the panel certificates modulo 61. -/
def e61_3047 : Entry := ⟨((710,-175,550),(575,290,-650),(-50,850,335)),2,0,55⟩
/-- Rotation entry 3048 in the panel certificates modulo 61. -/
def e61_3048 : Entry := ⟨((-10,830,385),(-470,-335,710),(785,-190,430)),2,0,60⟩
/-- Rotation entry 3049 in the panel certificates modulo 61. -/
def e61_3049 : Entry := ⟨((-720,192,531),(435,-360,720),(360,819,192)),0,5,16⟩
/-- Rotation entry 3050 in the panel certificates modulo 61. -/
def e61_3050 : Entry := ⟨((720,333,-456),(-435,-144,-792),(360,-840,-45)),0,5,43⟩
/-- Rotation entry 3051 in the panel certificates modulo 61. -/
def e61_3051 : Entry := ⟨((-529,722,190),(-722,-554,95),(-190,95,-890)),2,4,9⟩
/-- Rotation entry 3052 in the panel certificates modulo 61. -/
def e61_3052 : Entry := ⟨((671,122,610),(-230,-785,410),(-578,454,545)),2,4,43⟩
/-- Rotation entry 3053 in the panel certificates modulo 61. -/
def e61_3053 : Entry := ⟨((-720,540,-165),(-360,-645,-540),(-435,-360,720)),0,0,17⟩
/-- Rotation entry 3054 in the panel certificates modulo 61. -/
def e61_3054 : Entry := ⟨((780,315,-360),(360,-840,45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 3055 in the panel certificates modulo 61. -/
def e61_3055 : Entry := ⟨((-770,385,-310),(-490,-670,385),(-65,490,770)),2,0,8⟩
/-- Rotation entry 3056 in the panel certificates modulo 61. -/
def e61_3056 : Entry := ⟨((99,468,-780),(-468,699,360),(780,360,315)),0,4,57⟩
/-- Rotation entry 3057 in the panel certificates modulo 61. -/
def e61_3057 : Entry := ⟨((36,477,-780),(-645,-540,-360),(-648,564,315)),0,4,28⟩
/-- Rotation entry 3058 in the panel certificates modulo 61. -/
def e61_3058 : Entry := ⟨((305,-610,610),(610,-305,-610),(610,610,305)),2,0,0⟩
/-- Rotation entry 3059 in the panel certificates modulo 61. -/
def e61_3059 : Entry := ⟨((675,-300,540),(540,675,-300),(-300,540,675)),0,0,33⟩
/-- Rotation entry 3060 in the panel certificates modulo 61. -/
def e61_3060 : Entry := ⟨((540,675,300),(-300,540,-675),(-675,300,540)),0,0,49⟩
/-- Rotation entry 3061 in the panel certificates modulo 61. -/
def e61_3061 : Entry := ⟨((575,710,-50),(650,-550,-335),(290,-175,850)),2,0,14⟩
/-- Rotation entry 3062 in the panel certificates modulo 61. -/
def e61_3062 : Entry := ⟨((575,650,-290),(-50,-335,-850),(710,-550,175)),2,0,40⟩
/-- Rotation entry 3063 in the panel certificates modulo 61. -/
def e61_3063 : Entry := ⟨((830,-385,10),(-335,-710,470),(190,430,785)),2,0,41⟩
/-- Rotation entry 3064 in the panel certificates modulo 61. -/
def e61_3064 : Entry := ⟨((549,732,0),(132,-99,-900),(-720,540,-165)),0,1,17⟩
/-- Rotation entry 3065 in the panel certificates modulo 61. -/
def e61_3065 : Entry := ⟨((27,300,864),(720,-540,165),(-564,-675,252)),0,3,17⟩
/-- Rotation entry 3066 in the panel certificates modulo 61. -/
def e61_3066 : Entry := ⟨((-837,216,300),(-84,612,-675),(360,645,540)),0,4,17⟩
/-- Rotation entry 3067 in the panel certificates modulo 61. -/
def e61_3067 : Entry := ⟨((720,192,531),(360,-819,-192),(-435,-360,720)),0,5,17⟩
/-- Rotation entry 3068 in the panel certificates modulo 61. -/
def e61_3068 : Entry := ⟨((-70,-406,817),(-865,290,70),(290,767,406)),2,5,43⟩
/-- Rotation entry 3069 in the panel certificates modulo 61. -/
def e61_3069 : Entry := ⟨((305,710,490),(610,-545,410),(-610,-190,655)),2,0,29⟩
/-- Rotation entry 3070 in the panel certificates modulo 61. -/
def e61_3070 : Entry := ⟨((780,315,360),(-99,780,-468),(-468,360,699)),0,3,43⟩
/-- Rotation entry 3071 in the panel certificates modulo 61. -/
def e61_3071 : Entry := ⟨((671,122,610),(122,854,-305),(-610,305,610)),2,4,0⟩
/-- Rotation entry 3072 in the panel certificates modulo 61. -/
def e61_3072 : Entry := ⟨((-305,-122,854),(-610,-610,-305),(610,-671,122)),2,5,0⟩
/-- Rotation entry 3073 in the panel certificates modulo 61. -/
def e61_3073 : Entry := ⟨((-430,785,190),(710,470,-335),(-385,-10,-830)),2,0,46⟩
/-- Rotation entry 3074 in the panel certificates modulo 61. -/
def e61_3074 : Entry := ⟨((-99,900,132),(-732,0,-549),(540,165,-720)),0,3,22⟩
/-- Rotation entry 3075 in the panel certificates modulo 61. -/
def e61_3075 : Entry := ⟨((-550,566,463),(650,113,634),(335,710,-470)),2,5,41⟩
/-- Rotation entry 3076 in the panel certificates modulo 61. -/
def e61_3076 : Entry := ⟨((792,435,144),(456,-720,-333),(-45,360,-840)),0,3,36⟩
/-- Rotation entry 3077 in the panel certificates modulo 61. -/
def e61_3077 : Entry := ⟨((-645,36,648),(-360,-780,-315),(-540,477,-564)),0,5,36⟩
/-- Rotation entry 3078 in the panel certificates modulo 61. -/
def e61_3078 : Entry := ⟨((374,815,-182),(518,-70,751),(-655,410,490)),2,3,53⟩
/-- Rotation entry 3079 in the panel certificates modulo 61. -/
def e61_3079 : Entry := ⟨((122,305,854),(-610,-610,305),(671,-610,122)),1,3,0⟩
/-- Rotation entry 3080 in the panel certificates modulo 61. -/
def e61_3080 : Entry := ⟨((655,610,190),(490,-305,-710),(-410,610,-545)),1,0,6⟩
/-- Rotation entry 3081 in the panel certificates modulo 61. -/
def e61_3081 : Entry := ⟨((-710,175,550),(50,-850,335),(575,290,650)),1,0,41⟩
/-- Rotation entry 3082 in the panel certificates modulo 61. -/
def e61_3082 : Entry := ⟨((-190,815,-370),(-865,-70,290),(-230,-410,-785)),1,0,46⟩
/-- Rotation entry 3083 in the panel certificates modulo 61. -/
def e61_3083 : Entry := ⟨((-865,290,-70),(-190,-370,815),(230,785,410)),1,0,53⟩
/-- Rotation entry 3084 in the panel certificates modulo 61. -/
def e61_3084 : Entry := ⟨((720,360,-435),(-456,-45,-792),(-333,840,144)),0,3,4⟩
/-- Rotation entry 3085 in the panel certificates modulo 61. -/
def e61_3085 : Entry := ⟨((-435,360,-720),(792,45,-456),(144,840,333)),0,3,16⟩
/-- Rotation entry 3086 in the panel certificates modulo 61. -/
def e61_3086 : Entry := ⟨((360,435,720),(819,-360,-192),(192,720,-531)),0,3,25⟩
/-- Rotation entry 3087 in the panel certificates modulo 61. -/
def e61_3087 : Entry := ⟨((-99,780,-468),(780,315,360),(468,-360,-699)),0,3,43⟩
/-- Rotation entry 3088 in the panel certificates modulo 61. -/
def e61_3088 : Entry := ⟨((-780,360,315),(-477,-540,-564),(36,645,-648)),0,3,52⟩
/-- Rotation entry 3089 in the panel certificates modulo 61. -/
def e61_3089 : Entry := ⟨((-785,190,430),(-274,-865,-118),(-382,230,-799)),1,3,38⟩
/-- Rotation entry 3090 in the panel certificates modulo 61. -/
def e61_3090 : Entry := ⟨((-1,410,818),(-610,-610,305),(-682,545,-274)),1,3,44⟩
/-- Rotation entry 3091 in the panel certificates modulo 61. -/
def e61_3091 : Entry := ⟨((-190,545,710),(610,610,-305),(655,-410,490)),1,0,43⟩
/-- Rotation entry 3092 in the panel certificates modulo 61. -/
def e61_3092 : Entry := ⟨((-410,655,490),(-545,190,-710),(-610,-610,305)),1,0,44⟩
/-- Rotation entry 3093 in the panel certificates modulo 61. -/
def e61_3093 : Entry := ⟨((-310,-385,770),(770,-490,65),(385,670,490)),1,0,16⟩
/-- Rotation entry 3094 in the panel certificates modulo 61. -/
def e61_3094 : Entry := ⟨((290,650,575),(-175,-550,710),(850,-335,-50)),1,0,39⟩
/-- Rotation entry 3095 in the panel certificates modulo 61. -/
def e61_3095 : Entry := ⟨((-290,865,70),(370,190,-815),(-785,-230,-410)),1,0,54⟩
/-- Rotation entry 3096 in the panel certificates modulo 61. -/
def e61_3096 : Entry := ⟨((-190,815,-370),(-865,-70,290),(230,410,785)),1,0,46⟩
/-- Rotation entry 3097 in the panel certificates modulo 61. -/
def e61_3097 : Entry := ⟨((-385,710,-430),(-830,-335,190),(10,-470,-785)),1,0,48⟩
/-- Rotation entry 3098 in the panel certificates modulo 61. -/
def e61_3098 : Entry := ⟨((-819,360,192),(360,435,720),(-192,-720,531)),0,3,25⟩
/-- Rotation entry 3099 in the panel certificates modulo 61. -/
def e61_3099 : Entry := ⟨((-180,840,315),(756,315,-408),(-483,180,-756)),0,3,45⟩
/-- Rotation entry 3100 in the panel certificates modulo 61. -/
def e61_3100 : Entry := ⟨((578,545,-454),(-230,-410,-785),(-671,610,-122)),1,3,46⟩
/-- Rotation entry 3101 in the panel certificates modulo 61. -/
def e61_3101 : Entry := ⟨((305,610,610),(122,-671,610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 3102 in the panel certificates modulo 61. -/
def e61_3102 : Entry := ⟨((785,230,410),(-370,-190,815),(-290,865,70)),1,0,54⟩
/-- Rotation entry 3103 in the panel certificates modulo 61. -/
def e61_3103 : Entry := ⟨((-564,315,-648),(540,-360,-645),(477,780,-36)),0,3,10⟩
/-- Rotation entry 3104 in the panel certificates modulo 61. -/
def e61_3104 : Entry := ⟨((732,0,-549),(0,915,0),(549,0,732)),0,2,0⟩
/-- Rotation entry 3105 in the panel certificates modulo 61. -/
def e61_3105 : Entry := ⟨((915,0,0),(0,900,-165),(0,165,900)),0,0,29⟩
/-- Rotation entry 3106 in the panel certificates modulo 61. -/
def e61_3106 : Entry := ⟨((575,-50,710),(650,-335,-550),(290,850,-175)),3,0,17⟩
/-- Rotation entry 3107 in the panel certificates modulo 61. -/
def e61_3107 : Entry := ⟨((95,190,890),(-910,10,95),(-10,895,-190)),3,0,22⟩
/-- Rotation entry 3108 in the panel certificates modulo 61. -/
def e61_3108 : Entry := ⟨((710,-335,470),(430,-190,-785),(385,830,10)),3,0,53⟩
/-- Rotation entry 3109 in the panel certificates modulo 61. -/
def e61_3109 : Entry := ⟨((575,-290,650),(-50,-850,-335),(710,175,-550)),3,0,54⟩
/-- Rotation entry 3110 in the panel certificates modulo 61. -/
def e61_3110 : Entry := ⟨((830,10,-385),(-335,470,-710),(190,785,430)),3,0,58⟩
/-- Rotation entry 3111 in the panel certificates modulo 61. -/
def e61_3111 : Entry := ⟨((540,360,645),(-477,780,-36),(564,315,-648)),0,2,3⟩
/-- Rotation entry 3112 in the panel certificates modulo 61. -/
def e61_3112 : Entry := ⟨((477,780,36),(564,-315,-648),(-540,360,-645)),0,2,11⟩
/-- Rotation entry 3113 in the panel certificates modulo 61. -/
def e61_3113 : Entry := ⟨((549,0,732),(132,-900,-99),(-720,-165,540)),0,2,14⟩
/-- Rotation entry 3114 in the panel certificates modulo 61. -/
def e61_3114 : Entry := ⟨((819,-360,192),(360,435,-720),(192,720,531)),0,2,26⟩
/-- Rotation entry 3115 in the panel certificates modulo 61. -/
def e61_3115 : Entry := ⟨((192,-360,819),(-531,-720,-192),(720,-435,-360)),0,3,3⟩
/-- Rotation entry 3116 in the panel certificates modulo 61. -/
def e61_3116 : Entry := ⟨((-531,720,-192),(-720,-435,360),(192,360,819)),0,3,11⟩
/-- Rotation entry 3117 in the panel certificates modulo 61. -/
def e61_3117 : Entry := ⟨((-837,300,216),(-84,-675,612),(360,540,645)),0,3,14⟩
/-- Rotation entry 3118 in the panel certificates modulo 61. -/
def e61_3118 : Entry := ⟨((333,-144,840),(720,-435,-360),(456,792,-45)),0,4,3⟩
/-- Rotation entry 3119 in the panel certificates modulo 61. -/
def e61_3119 : Entry := ⟨((27,864,300),(720,165,-540),(-564,252,-675)),0,4,14⟩
/-- Rotation entry 3120 in the panel certificates modulo 61. -/
def e61_3120 : Entry := ⟨((99,-132,900),(-732,-549,0),(540,-720,-165)),0,4,26⟩
/-- Rotation entry 3121 in the panel certificates modulo 61. -/
def e61_3121 : Entry := ⟨((0,-549,732),(165,-720,-540),(900,132,99)),0,6,11⟩
/-- Rotation entry 3122 in the panel certificates modulo 61. -/
def e61_3122 : Entry := ⟨((720,531,192),(360,-192,-819),(-435,720,-360)),0,6,14⟩
/-- Rotation entry 3123 in the panel certificates modulo 61. -/
def e61_3123 : Entry := ⟨((675,564,-252),(540,-720,-165),(300,27,864)),0,6,26⟩
/-- Rotation entry 3124 in the panel certificates modulo 61. -/
def e61_3124 : Entry := ⟨((305,490,710),(610,-655,190),(-610,-410,545)),3,0,30⟩
/-- Rotation entry 3125 in the panel certificates modulo 61. -/
def e61_3125 : Entry := ⟨((-190,-710,545),(655,-490,-410),(610,305,610)),3,0,46⟩
/-- Rotation entry 3126 in the panel certificates modulo 61. -/
def e61_3126 : Entry := ⟨((-468,699,360),(99,468,-780),(-780,-360,-315)),0,4,57⟩
/-- Rotation entry 3127 in the panel certificates modulo 61. -/
def e61_3127 : Entry := ⟨((-70,817,-406),(-865,70,290),(290,406,767)),3,6,57⟩
/-- Rotation entry 3128 in the panel certificates modulo 61. -/
def e61_3128 : Entry := ⟨((915,0,0),(0,900,165),(0,-165,900)),0,0,30⟩
/-- Rotation entry 3129 in the panel certificates modulo 61. -/
def e61_3129 : Entry := ⟨((-290,785,370),(865,230,190),(-70,-410,815)),3,0,14⟩
/-- Rotation entry 3130 in the panel certificates modulo 61. -/
def e61_3130 : Entry := ⟨((-477,540,564),(-780,-360,-315),(36,-645,648)),0,2,57⟩
/-- Rotation entry 3131 in the panel certificates modulo 61. -/
def e61_3131 : Entry := ⟨((-623,-430,514),(670,-385,490),(-14,710,577)),3,3,26⟩
/-- Rotation entry 3132 in the panel certificates modulo 61. -/
def e61_3132 : Entry := ⟨((-99,132,900),(-732,-549,0),(540,-720,165)),0,4,25⟩
/-- Rotation entry 3133 in the panel certificates modulo 61. -/
def e61_3133 : Entry := ⟨((518,751,-70),(374,-182,815),(-655,490,410)),3,4,46⟩
/-- Rotation entry 3134 in the panel certificates modulo 61. -/
def e61_3134 : Entry := ⟨((122,-305,854),(671,610,122),(-610,610,305)),3,3,0⟩
/-- Rotation entry 3135 in the panel certificates modulo 61. -/
def e61_3135 : Entry := ⟨((430,710,385),(785,-470,-10),(-190,-335,830)),3,0,50⟩
/-- Rotation entry 3136 in the panel certificates modulo 61. -/
def e61_3136 : Entry := ⟨((-645,648,36),(-360,-315,-780),(-540,-564,477)),0,6,60⟩
/-- Rotation entry 3137 in the panel certificates modulo 61. -/
def e61_3137 : Entry := ⟨((-70,910,65),(65,70,-910),(910,65,70)),3,0,34⟩
/-- Rotation entry 3138 in the panel certificates modulo 61. -/
def e61_3138 : Entry := ⟨((813,360,-216),(360,-840,-45),(216,45,888)),0,2,43⟩
/-- Rotation entry 3139 in the panel certificates modulo 61. -/
def e61_3139 : Entry := ⟨((-612,675,-84),(645,540,-360),(216,300,837)),0,3,27⟩
/-- Rotation entry 3140 in the panel certificates modulo 61. -/
def e61_3140 : Entry := ⟨((645,540,-360),(-648,564,-315),(36,477,780)),0,4,27⟩
/-- Rotation entry 3141 in the panel certificates modulo 61. -/
def e61_3141 : Entry := ⟨((540,-165,720),(-300,-864,27),(675,-252,-564)),0,6,27⟩
/-- Rotation entry 3142 in the panel certificates modulo 61. -/
def e61_3142 : Entry := ⟨((840,-252,261),(180,861,252),(-315,-180,840)),0,6,43⟩
/-- Rotation entry 3143 in the panel certificates modulo 61. -/
def e61_3143 : Entry := ⟨((-242,545,694),(-50,710,-575),(-881,-190,-158)),3,2,27⟩
/-- Rotation entry 3144 in the panel certificates modulo 61. -/
def e61_3144 : Entry := ⟨((645,360,540),(-540,720,165),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 3145 in the panel certificates modulo 61. -/
def e61_3145 : Entry := ⟨((360,-840,45),(780,315,-360),(315,180,840)),0,0,53⟩
/-- Rotation entry 3146 in the panel certificates modulo 61. -/
def e61_3146 : Entry := ⟨((540,-645,360),(477,-36,-780),(564,648,315)),0,4,4⟩
/-- Rotation entry 3147 in the panel certificates modulo 61. -/
def e61_3147 : Entry := ⟨((-300,216,837),(-540,645,-360),(-675,-612,-84)),0,6,4⟩
/-- Rotation entry 3148 in the panel certificates modulo 61. -/
def e61_3148 : Entry := ⟨((540,-165,720),(300,864,-27),(675,-252,-564)),0,6,27⟩
/-- Rotation entry 3149 in the panel certificates modulo 61. -/
def e61_3149 : Entry := ⟨((-65,-70,910),(-70,910,65),(-910,-65,-70)),3,0,34⟩
/-- Rotation entry 3150 in the panel certificates modulo 61. -/
def e61_3150 : Entry := ⟨((-10,385,830),(-470,710,-335),(785,430,-190)),3,0,36⟩
/-- Rotation entry 3151 in the panel certificates modulo 61. -/
def e61_3151 : Entry := ⟨((230,-785,410),(-865,-290,-70),(-190,370,815)),3,0,42⟩
/-- Rotation entry 3152 in the panel certificates modulo 61. -/
def e61_3152 : Entry := ⟨((-10,-785,470),(-830,-190,-335),(-385,430,710)),3,0,47⟩
/-- Rotation entry 3153 in the panel certificates modulo 61. -/
def e61_3153 : Entry := ⟨((370,815,190),(290,70,-865),(785,-410,230)),3,0,51⟩
/-- Rotation entry 3154 in the panel certificates modulo 61. -/
def e61_3154 : Entry := ⟨((650,-575,290),(335,-50,-850),(550,710,175)),3,0,60⟩
/-- Rotation entry 3155 in the panel certificates modulo 61. -/
def e61_3155 : Entry := ⟨((720,-165,540),(549,0,-732),(132,900,99)),0,3,19⟩
/-- Rotation entry 3156 in the panel certificates modulo 61. -/
def e61_3156 : Entry := ⟨((216,300,837),(-612,675,-84),(-645,-540,360)),0,3,27⟩
/-- Rotation entry 3157 in the panel certificates modulo 61. -/
def e61_3157 : Entry := ⟨((720,-456,333),(-435,-792,-144),(360,-45,-840)),0,6,57⟩
/-- Rotation entry 3158 in the panel certificates modulo 61. -/
def e61_3158 : Entry := ⟨((-529,190,722),(-722,95,-554),(-190,-890,95)),3,3,11⟩
/-- Rotation entry 3159 in the panel certificates modulo 61. -/
def e61_3159 : Entry := ⟨((671,610,122),(-230,410,-785),(578,-545,-454)),3,3,57⟩
/-- Rotation entry 3160 in the panel certificates modulo 61. -/
def e61_3160 : Entry := ⟨((36,-780,477),(-645,-360,-540),(-648,315,564)),0,3,26⟩
/-- Rotation entry 3161 in the panel certificates modulo 61. -/
def e61_3161 : Entry := ⟨((99,-780,468),(-468,360,699),(780,315,360)),0,3,43⟩
/-- Rotation entry 3162 in the panel certificates modulo 61. -/
def e61_3162 : Entry := ⟨((-815,-410,70),(190,-230,865),(-370,785,290)),1,0,22⟩
/-- Rotation entry 3163 in the panel certificates modulo 61. -/
def e61_3163 : Entry := ⟨((-190,-370,815),(-865,290,-70),(-230,-785,-410)),1,0,53⟩
/-- Rotation entry 3164 in the panel certificates modulo 61. -/
def e61_3164 : Entry := ⟨((-190,710,545),(610,-305,610),(655,490,-410)),1,0,57⟩
/-- Rotation entry 3165 in the panel certificates modulo 61. -/
def e61_3165 : Entry := ⟨((-435,-720,360),(792,-456,45),(144,333,840)),0,4,19⟩
/-- Rotation entry 3166 in the panel certificates modulo 61. -/
def e61_3166 : Entry := ⟨((575,50,710),(650,335,-550),(-290,850,175)),1,0,15⟩
/-- Rotation entry 3167 in the panel certificates modulo 61. -/
def e61_3167 : Entry := ⟨((-710,550,175),(50,335,-850),(575,650,290)),1,0,58⟩
/-- Rotation entry 3168 in the panel certificates modulo 61. -/
def e61_3168 : Entry := ⟨((720,-435,360),(-456,-792,-45),(-333,144,840)),0,4,2⟩
/-- Rotation entry 3169 in the panel certificates modulo 61. -/
def e61_3169 : Entry := ⟨((-780,315,360),(-477,-564,-540),(36,-648,645)),0,4,42⟩
/-- Rotation entry 3170 in the panel certificates modulo 61. -/
def e61_3170 : Entry := ⟨((-99,-468,780),(780,360,315),(468,-699,-360)),0,4,57⟩
/-- Rotation entry 3171 in the panel certificates modulo 61. -/
def e61_3171 : Entry := ⟨((-1,818,410),(-610,305,-610),(-682,-274,545)),1,4,51⟩
/-- Rotation entry 3172 in the panel certificates modulo 61. -/
def e61_3172 : Entry := ⟨((-463,734,290),(190,430,-785),(-766,-337,-370)),1,4,55⟩
/-- Rotation entry 3173 in the panel certificates modulo 61. -/
def e61_3173 : Entry := ⟨((785,410,230),(-370,815,-190),(-290,70,865)),1,0,40⟩
/-- Rotation entry 3174 in the panel certificates modulo 61. -/
def e61_3174 : Entry := ⟨((290,575,650),(-175,710,-550),(850,-50,-335)),1,0,56⟩
/-- Rotation entry 3175 in the panel certificates modulo 61. -/
def e61_3175 : Entry := ⟨((-564,-648,315),(540,-645,-360),(477,-36,780)),0,4,5⟩
/-- Rotation entry 3176 in the panel certificates modulo 61. -/
def e61_3176 : Entry := ⟨((-360,780,-315),(-699,-468,-360),(-468,99,780)),0,4,59⟩
/-- Rotation entry 3177 in the panel certificates modulo 61. -/
def e61_3177 : Entry := ⟨((-310,770,-385),(770,65,-490),(385,490,670)),1,0,19⟩
/-- Rotation entry 3178 in the panel certificates modulo 61. -/
def e61_3178 : Entry := ⟨((-865,-70,290),(-190,815,-370),(-230,-410,-785)),1,0,46⟩
/-- Rotation entry 3179 in the panel certificates modulo 61. -/
def e61_3179 : Entry := ⟨((-190,-370,815),(-865,290,-70),(230,785,410)),1,0,53⟩
/-- Rotation entry 3180 in the panel certificates modulo 61. -/
def e61_3180 : Entry := ⟨((-385,-430,710),(-830,190,-335),(10,-785,-470)),1,0,31⟩
/-- Rotation entry 3181 in the panel certificates modulo 61. -/
def e61_3181 : Entry := ⟨((-819,192,360),(360,720,435),(-192,531,-720)),0,4,22⟩
/-- Rotation entry 3182 in the panel certificates modulo 61. -/
def e61_3182 : Entry := ⟨((-180,315,840),(756,-408,315),(-483,-756,180)),0,4,55⟩
/-- Rotation entry 3183 in the panel certificates modulo 61. -/
def e61_3183 : Entry := ⟨((578,-454,545),(230,785,410),(-671,-122,610)),1,4,53⟩
/-- Rotation entry 3184 in the panel certificates modulo 61. -/
def e61_3184 : Entry := ⟨((305,610,610),(122,610,-671),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 3185 in the panel certificates modulo 61. -/
def e61_3185 : Entry := ⟨((-305,-610,-610),(122,610,-671),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 3186 in the panel certificates modulo 61. -/
def e61_3186 : Entry := ⟨((360,45,840),(-315,-840,180),(780,-360,-315)),0,0,52⟩
/-- Rotation entry 3187 in the panel certificates modulo 61. -/
def e61_3187 : Entry := ⟨((-840,360,45),(-144,-435,792),(333,720,456)),0,3,54⟩
/-- Rotation entry 3188 in the panel certificates modulo 61. -/
def e61_3188 : Entry := ⟨((-490,-670,-385),(770,-385,-310),(65,-490,770)),1,0,9⟩
/-- Rotation entry 3189 in the panel certificates modulo 61. -/
def e61_3189 : Entry := ⟨((-490,-385,-670),(770,-310,-385),(65,770,-490)),1,0,11⟩
/-- Rotation entry 3190 in the panel certificates modulo 61. -/
def e61_3190 : Entry := ⟨((-192,-531,720),(360,-720,-435),(-819,-192,-360)),0,1,27⟩
/-- Rotation entry 3191 in the panel certificates modulo 61. -/
def e61_3191 : Entry := ⟨((-360,45,840),(-216,-888,-45),(-813,216,-360)),0,1,57⟩
/-- Rotation entry 3192 in the panel certificates modulo 61. -/
def e61_3192 : Entry := ⟨((-192,720,-531),(360,-435,-720),(-819,-360,-192)),0,2,24⟩
/-- Rotation entry 3193 in the panel certificates modulo 61. -/
def e61_3193 : Entry := ⟨((-694,158,575),(545,-190,710),(242,881,50)),1,1,44⟩
/-- Rotation entry 3194 in the panel certificates modulo 61. -/
def e61_3194 : Entry := ⟨((-300,540,-675),(540,675,300),(675,-300,-540)),0,0,49⟩
/-- Rotation entry 3195 in the panel certificates modulo 61. -/
def e61_3195 : Entry := ⟨((-890,-95,190),(95,-910,-10),(-190,-10,-895)),1,0,17⟩
/-- Rotation entry 3196 in the panel certificates modulo 61. -/
def e61_3196 : Entry := ⟨((144,-333,-840),(435,-720,360),(-792,-456,45)),0,1,14⟩
/-- Rotation entry 3197 in the panel certificates modulo 61. -/
def e61_3197 : Entry := ⟨((-675,-540,300),(612,-645,216),(-84,-360,-837)),0,2,50⟩
/-- Rotation entry 3198 in the panel certificates modulo 61. -/
def e61_3198 : Entry := ⟨((-694,575,158),(545,710,-190),(242,50,881)),1,2,51⟩
/-- Rotation entry 3199 in the panel certificates modulo 61. -/
def e61_3199 : Entry := ⟨((-890,190,-95),(95,-10,-910),(-190,-895,-10)),1,0,14⟩
/-- Rotation entry 3200 in the panel certificates modulo 61. -/
def e61_3200 : Entry := ⟨((-675,300,-540),(612,216,-645),(-84,-837,-360)),0,1,33⟩
/-- Rotation entry 3201 in the panel certificates modulo 61. -/
def e61_3201 : Entry := ⟨((144,-840,-333),(435,360,-720),(-792,45,-456)),0,2,17⟩
/-- Rotation entry 3202 in the panel certificates modulo 61. -/
def e61_3202 : Entry := ⟨((-610,-122,671),(610,305,610),(-305,854,-122)),3,6,0⟩
/-- Rotation entry 3203 in the panel certificates modulo 61. -/
def e61_3203 : Entry := ⟨((-710,490,-305),(-190,-655,-610),(545,410,-610)),1,0,12⟩
/-- Rotation entry 3204 in the panel certificates modulo 61. -/
def e61_3204 : Entry := ⟨((-710,550,175),(-50,-335,850),(575,650,290)),1,0,58⟩
/-- Rotation entry 3205 in the panel certificates modulo 61. -/
def e61_3205 : Entry := ⟨((-333,456,720),(144,792,-435),(-840,-45,-360)),0,1,45⟩
/-- Rotation entry 3206 in the panel certificates modulo 61. -/
def e61_3206 : Entry := ⟨((-564,-540,-477),(648,-645,-36),(-315,-360,780)),0,2,45⟩
/-- Rotation entry 3207 in the panel certificates modulo 61. -/
def e61_3207 : Entry := ⟨((-477,-540,564),(36,645,648),(-780,360,-315)),0,2,46⟩
/-- Rotation entry 3208 in the panel certificates modulo 61. -/
def e61_3208 : Entry := ⟨((0,732,549),(165,540,-720),(-900,99,-132)),0,6,5⟩
/-- Rotation entry 3209 in the panel certificates modulo 61. -/
def e61_3209 : Entry := ⟨((-360,-720,435),(45,456,792),(-840,333,-144)),0,6,21⟩
/-- Rotation entry 3210 in the panel certificates modulo 61. -/
def e61_3210 : Entry := ⟨((-238,866,-175),(-241,-238,-850),(-850,-175,290)),1,1,21⟩
/-- Rotation entry 3211 in the panel certificates modulo 61. -/
def e61_3211 : Entry := ⟨((-830,-302,-239),(190,-815,370),(-335,286,802)),1,6,46⟩
/-- Rotation entry 3212 in the panel certificates modulo 61. -/
def e61_3212 : Entry := ⟨((-610,671,-122),(610,610,305),(-305,-122,854)),2,5,0⟩
/-- Rotation entry 3213 in the panel certificates modulo 61. -/
def e61_3213 : Entry := ⟨((-710,175,550),(-50,850,-335),(575,290,650)),1,0,41⟩
/-- Rotation entry 3214 in the panel certificates modulo 61. -/
def e61_3214 : Entry := ⟨((-477,564,-540),(36,648,645),(-780,-315,360)),0,1,53⟩
/-- Rotation entry 3215 in the panel certificates modulo 61. -/
def e61_3215 : Entry := ⟨((-564,-477,-540),(648,-36,-645),(-315,780,-360)),0,1,55⟩
/-- Rotation entry 3216 in the panel certificates modulo 61. -/
def e61_3216 : Entry := ⟨((-333,720,456),(144,-435,792),(-840,-360,-45)),0,2,55⟩
/-- Rotation entry 3217 in the panel certificates modulo 61. -/
def e61_3217 : Entry := ⟨((0,549,732),(165,-720,540),(-900,-132,99)),0,5,10⟩
/-- Rotation entry 3218 in the panel certificates modulo 61. -/
def e61_3218 : Entry := ⟨((-360,435,-720),(45,792,456),(-840,-144,333)),0,5,23⟩
/-- Rotation entry 3219 in the panel certificates modulo 61. -/
def e61_3219 : Entry := ⟨((-238,-175,866),(-241,-850,-238),(-850,290,-175)),1,2,23⟩
/-- Rotation entry 3220 in the panel certificates modulo 61. -/
def e61_3220 : Entry := ⟨((-830,-239,-302),(190,370,-815),(-335,802,286)),1,5,53⟩
/-- Rotation entry 3221 in the panel certificates modulo 61. -/
def e61_3221 : Entry := ⟨((670,385,-490),(-490,770,-65),(385,310,770)),2,0,23⟩
/-- Rotation entry 3222 in the panel certificates modulo 61. -/
def e61_3222 : Entry := ⟨((-564,648,315),(-540,-645,360),(477,36,780)),0,1,9⟩
/-- Rotation entry 3223 in the panel certificates modulo 61. -/
def e61_3223 : Entry := ⟨((-360,645,540),(-837,-216,-300),(84,612,-675)),0,1,16⟩
/-- Rotation entry 3224 in the panel certificates modulo 61. -/
def e61_3224 : Entry := ⟨((435,-360,720),(-720,192,531),(360,819,192)),0,5,16⟩
/-- Rotation entry 3225 in the panel certificates modulo 61. -/
def e61_3225 : Entry := ⟨((766,337,-370),(-190,-430,-785),(463,-734,290)),2,4,41⟩
/-- Rotation entry 3226 in the panel certificates modulo 61. -/
def e61_3226 : Entry := ⟨((780,99,-468),(315,-780,360),(360,468,699)),0,5,55⟩
/-- Rotation entry 3227 in the panel certificates modulo 61. -/
def e61_3227 : Entry := ⟨((-850,290,175),(-335,-650,-550),(50,575,-710)),2,0,24⟩
/-- Rotation entry 3228 in the panel certificates modulo 61. -/
def e61_3228 : Entry := ⟨((-70,290,865),(-410,-785,230),(815,-370,190)),2,0,35⟩
/-- Rotation entry 3229 in the panel certificates modulo 61. -/
def e61_3229 : Entry := ⟨((564,-27,720),(675,-300,-540),(252,864,-165)),0,4,49⟩
/-- Rotation entry 3230 in the panel certificates modulo 61. -/
def e61_3230 : Entry := ⟨((602,686,-65),(-689,598,-70),(-10,95,910)),2,1,2⟩
/-- Rotation entry 3231 in the panel certificates modulo 61. -/
def e61_3231 : Entry := ⟨((-305,610,-610),(122,-610,-671),(-854,-305,122)),2,3,0⟩
/-- Rotation entry 3232 in the panel certificates modulo 61. -/
def e61_3232 : Entry := ⟨((-10,830,385),(470,335,-710),(785,-190,430)),2,0,60⟩
/-- Rotation entry 3233 in the panel certificates modulo 61. -/
def e61_3233 : Entry := ⟨((-699,468,-360),(-468,-99,780),(360,780,315)),0,1,36⟩
/-- Rotation entry 3234 in the panel certificates modulo 61. -/
def e61_3234 : Entry := ⟨((564,648,315),(-477,36,780),(-540,645,-360)),0,4,4⟩
/-- Rotation entry 3235 in the panel certificates modulo 61. -/
def e61_3235 : Entry := ⟨((-612,-84,675),(645,-360,540),(216,837,300)),0,4,24⟩
/-- Rotation entry 3236 in the panel certificates modulo 61. -/
def e61_3236 : Entry := ⟨((610,-610,305),(-671,-610,122),(122,-305,-854)),4,2,0⟩
/-- Rotation entry 3237 in the panel certificates modulo 61. -/
def e61_3237 : Entry := ⟨((-540,-645,-360),(-720,360,435),(-165,540,-720)),0,0,8⟩
/-- Rotation entry 3238 in the panel certificates modulo 61. -/
def e61_3238 : Entry := ⟨((-300,-540,-675),(-540,675,-300),(675,300,-540)),0,0,32⟩
/-- Rotation entry 3239 in the panel certificates modulo 61. -/
def e61_3239 : Entry := ⟨((360,-315,-780),(840,180,315),(45,-840,360)),0,0,61⟩
/-- Rotation entry 3240 in the panel certificates modulo 61. -/
def e61_3240 : Entry := ⟨((895,-10,-190),(-10,910,-95),(-190,-95,-890)),4,0,5⟩
/-- Rotation entry 3241 in the panel certificates modulo 61. -/
def e61_3241 : Entry := ⟨((895,-190,-10),(-10,-95,910),(-190,-890,-95)),4,0,10⟩
/-- Rotation entry 3242 in the panel certificates modulo 61. -/
def e61_3242 : Entry := ⟨((-490,-65,-770),(385,770,-310),(670,-490,-385)),4,0,22⟩
/-- Rotation entry 3243 in the panel certificates modulo 61. -/
def e61_3243 : Entry := ⟨((-370,-290,-785),(-815,-70,410),(190,-865,230)),4,0,24⟩
/-- Rotation entry 3244 in the panel certificates modulo 61. -/
def e61_3244 : Entry := ⟨((-490,-770,-65),(385,-310,770),(670,-385,-490)),4,0,25⟩
/-- Rotation entry 3245 in the panel certificates modulo 61. -/
def e61_3245 : Entry := ⟨((305,-710,490),(610,545,410),(610,-190,-655)),4,0,30⟩
/-- Rotation entry 3246 in the panel certificates modulo 61. -/
def e61_3246 : Entry := ⟨((-430,-710,385),(-785,470,-10),(-190,-335,-830)),4,0,31⟩
/-- Rotation entry 3247 in the panel certificates modulo 61. -/
def e61_3247 : Entry := ⟨((-335,50,-850),(-650,575,290),(-550,-710,175)),4,0,38⟩
/-- Rotation entry 3248 in the panel certificates modulo 61. -/
def e61_3248 : Entry := ⟨((290,-650,-575),(850,335,50),(-175,550,-710)),4,0,46⟩
/-- Rotation entry 3249 in the panel certificates modulo 61. -/
def e61_3249 : Entry := ⟨((-10,385,-830),(785,430,190),(470,-710,-335)),4,0,62⟩
/-- Rotation entry 3250 in the panel certificates modulo 61. -/
def e61_3250 : Entry := ⟨((720,-360,435),(-531,-192,720),(-192,-819,-360)),0,4,9⟩
/-- Rotation entry 3251 in the panel certificates modulo 61. -/
def e61_3251 : Entry := ⟨((165,-720,-540),(864,-27,300),(252,564,-675)),0,4,11⟩
/-- Rotation entry 3252 in the panel certificates modulo 61. -/
def e61_3252 : Entry := ⟨((564,-252,-675),(27,864,-300),(-720,-165,-540)),0,4,13⟩
/-- Rotation entry 3253 in the panel certificates modulo 61. -/
def e61_3253 : Entry := ⟨((549,-732,0),(720,540,-165),(-132,-99,-900)),0,4,16⟩
/-- Rotation entry 3254 in the panel certificates modulo 61. -/
def e61_3254 : Entry := ⟨((-252,-864,-165),(-564,27,720),(675,-300,540)),0,4,33⟩
/-- Rotation entry 3255 in the panel certificates modulo 61. -/
def e61_3255 : Entry := ⟨((216,-813,-360),(45,-360,840),(-888,-216,-45)),0,4,36⟩
/-- Rotation entry 3256 in the panel certificates modulo 61. -/
def e61_3256 : Entry := ⟨((756,-483,180),(-315,-180,840),(-408,-756,-315)),0,4,43⟩
/-- Rotation entry 3257 in the panel certificates modulo 61. -/
def e61_3257 : Entry := ⟨((180,-840,-315),(-861,-252,180),(252,-261,840)),0,4,45⟩
/-- Rotation entry 3258 in the panel certificates modulo 61. -/
def e61_3258 : Entry := ⟨((612,-216,-645),(675,300,540),(84,-837,360)),0,4,48⟩
/-- Rotation entry 3259 in the panel certificates modulo 61. -/
def e61_3259 : Entry := ⟨((675,-300,-540),(564,-27,720),(-252,-864,165)),0,4,49⟩
/-- Rotation entry 3260 in the panel certificates modulo 61. -/
def e61_3260 : Entry := ⟨((-45,-840,360),(-792,-144,-435),(456,-333,-720)),0,4,60⟩
/-- Rotation entry 3261 in the panel certificates modulo 61. -/
def e61_3261 : Entry := ⟨((540,-720,-165),(675,564,-252),(-300,-27,-864)),0,6,26⟩
/-- Rotation entry 3262 in the panel certificates modulo 61. -/
def e61_3262 : Entry := ⟨((-435,-792,-144),(-720,456,-333),(-360,45,840)),0,6,57⟩
/-- Rotation entry 3263 in the panel certificates modulo 61. -/
def e61_3263 : Entry := ⟨((610,-655,-190),(122,-146,895),(-671,-622,-10)),4,4,29⟩
/-- Rotation entry 3264 in the panel certificates modulo 61. -/
def e61_3264 : Entry := ⟨((-699,-360,468),(-468,780,-99),(360,315,780)),0,2,60⟩
/-- Rotation entry 3265 in the panel certificates modulo 61. -/
def e61_3265 : Entry := ⟨((-550,463,566),(650,634,113),(335,-470,710)),3,6,58⟩
/-- Rotation entry 3266 in the panel certificates modulo 61. -/
def e61_3266 : Entry := ⟨((-490,-65,770),(-385,-770,-310),(670,-490,385)),3,0,21⟩
/-- Rotation entry 3267 in the panel certificates modulo 61. -/
def e61_3267 : Entry := ⟨((-564,315,648),(-540,360,-645),(477,780,36)),0,2,11⟩
/-- Rotation entry 3268 in the panel certificates modulo 61. -/
def e61_3268 : Entry := ⟨((-360,540,645),(-837,-300,-216),(84,-675,612)),0,2,19⟩
/-- Rotation entry 3269 in the panel certificates modulo 61. -/
def e61_3269 : Entry := ⟨((435,720,-360),(-720,531,192),(360,192,819)),0,6,19⟩
/-- Rotation entry 3270 in the panel certificates modulo 61. -/
def e61_3270 : Entry := ⟨((766,-370,337),(-190,-785,-430),(463,290,-734)),3,3,58⟩
/-- Rotation entry 3271 in the panel certificates modulo 61. -/
def e61_3271 : Entry := ⟨((780,-468,99),(315,360,-780),(360,699,468)),0,6,45⟩
/-- Rotation entry 3272 in the panel certificates modulo 61. -/
def e61_3272 : Entry := ⟨((602,-65,686),(-689,-70,598),(-10,910,95)),3,2,4⟩
/-- Rotation entry 3273 in the panel certificates modulo 61. -/
def e61_3273 : Entry := ⟨((-10,385,830),(470,-710,335),(785,430,-190)),3,0,36⟩
/-- Rotation entry 3274 in the panel certificates modulo 61. -/
def e61_3274 : Entry := ⟨((165,540,720),(-252,-675,564),(864,-300,27)),0,2,4⟩
/-- Rotation entry 3275 in the panel certificates modulo 61. -/
def e61_3275 : Entry := ⟨((-335,650,550),(850,290,175),(-50,575,-710)),3,0,25⟩
/-- Rotation entry 3276 in the panel certificates modulo 61. -/
def e61_3276 : Entry := ⟨((-850,175,290),(-335,-550,-650),(50,-710,575)),3,0,27⟩
/-- Rotation entry 3277 in the panel certificates modulo 61. -/
def e61_3277 : Entry := ⟨((252,-165,864),(675,-540,-300),(564,720,-27)),0,3,34⟩
/-- Rotation entry 3278 in the panel certificates modulo 61. -/
def e61_3278 : Entry := ⟨((671,610,122),(-230,410,-785),(-578,545,454)),3,3,57⟩
/-- Rotation entry 3279 in the panel certificates modulo 61. -/
def e61_3279 : Entry := ⟨((564,315,648),(-477,780,36),(-540,-360,645)),0,3,2⟩
/-- Rotation entry 3280 in the panel certificates modulo 61. -/
def e61_3280 : Entry := ⟨((252,675,564),(864,-300,-27),(165,540,-720)),0,3,5⟩
/-- Rotation entry 3281 in the panel certificates modulo 61. -/
def e61_3281 : Entry := ⟨((132,900,99),(720,-165,540),(-549,0,732)),0,3,19⟩
/-- Rotation entry 3282 in the panel certificates modulo 61. -/
def e61_3282 : Entry := ⟨((610,305,-610),(-671,122,-610),(122,-854,-305)),4,1,0⟩
/-- Rotation entry 3283 in the panel certificates modulo 61. -/
def e61_3283 : Entry := ⟨((50,-575,-710),(335,-650,550),(-850,-290,175)),4,0,26⟩
/-- Rotation entry 3284 in the panel certificates modulo 61. -/
def e61_3284 : Entry := ⟨((-370,-785,-290),(-815,410,-70),(190,230,-865)),4,0,27⟩
/-- Rotation entry 3285 in the panel certificates modulo 61. -/
def e61_3285 : Entry := ⟨((305,490,-710),(610,410,545),(610,-655,-190)),4,0,29⟩
/-- Rotation entry 3286 in the panel certificates modulo 61. -/
def e61_3286 : Entry := ⟨((-290,-70,-865),(-785,410,230),(370,815,-190)),4,0,45⟩
/-- Rotation entry 3287 in the panel certificates modulo 61. -/
def e61_3287 : Entry := ⟨((290,-650,-575),(175,-550,710),(-850,-335,-50)),4,0,46⟩
/-- Rotation entry 3288 in the panel certificates modulo 61. -/
def e61_3288 : Entry := ⟨((-430,385,-710),(-785,-10,470),(-190,-830,-335)),4,0,48⟩
/-- Rotation entry 3289 in the panel certificates modulo 61. -/
def e61_3289 : Entry := ⟨((290,-575,-650),(850,50,335),(-175,-710,550)),4,0,53⟩
/-- Rotation entry 3290 in the panel certificates modulo 61. -/
def e61_3290 : Entry := ⟨((-335,-850,50),(-650,290,575),(-550,175,-710)),4,0,59⟩
/-- Rotation entry 3291 in the panel certificates modulo 61. -/
def e61_3291 : Entry := ⟨((165,-540,-720),(864,300,-27),(252,-675,564)),0,3,9⟩
/-- Rotation entry 3292 in the panel certificates modulo 61. -/
def e61_3292 : Entry := ⟨((720,435,-360),(-531,720,-192),(-192,-360,-819)),0,3,11⟩
/-- Rotation entry 3293 in the panel certificates modulo 61. -/
def e61_3293 : Entry := ⟨((564,-675,-252),(27,-300,864),(-720,-540,-165)),0,3,15⟩
/-- Rotation entry 3294 in the panel certificates modulo 61. -/
def e61_3294 : Entry := ⟨((549,0,-732),(720,-165,540),(-132,-900,-99)),0,3,19⟩
/-- Rotation entry 3295 in the panel certificates modulo 61. -/
def e61_3295 : Entry := ⟨((612,-645,-216),(675,540,300),(84,360,-837)),0,3,31⟩
/-- Rotation entry 3296 in the panel certificates modulo 61. -/
def e61_3296 : Entry := ⟨((675,-540,-300),(252,-165,864),(-564,-720,27)),0,3,34⟩
/-- Rotation entry 3297 in the panel certificates modulo 61. -/
def e61_3297 : Entry := ⟨((-45,360,-840),(-792,-435,-144),(456,-720,-333)),0,3,36⟩
/-- Rotation entry 3298 in the panel certificates modulo 61. -/
def e61_3298 : Entry := ⟨((-252,-165,-864),(-564,720,27),(675,540,-300)),0,3,50⟩
/-- Rotation entry 3299 in the panel certificates modulo 61. -/
def e61_3299 : Entry := ⟨((180,-315,-840),(-861,180,-252),(252,840,-261)),0,3,55⟩
/-- Rotation entry 3300 in the panel certificates modulo 61. -/
def e61_3300 : Entry := ⟨((756,180,-483),(-315,840,-180),(-408,-315,-756)),0,3,57⟩
/-- Rotation entry 3301 in the panel certificates modulo 61. -/
def e61_3301 : Entry := ⟨((216,-360,-813),(45,840,-360),(-888,-45,-216)),0,3,60⟩
/-- Rotation entry 3302 in the panel certificates modulo 61. -/
def e61_3302 : Entry := ⟨((540,-165,-720),(675,-252,564),(-300,-864,-27)),0,5,28⟩
/-- Rotation entry 3303 in the panel certificates modulo 61. -/
def e61_3303 : Entry := ⟨((-435,-144,-792),(-720,-333,456),(-360,840,45)),0,5,43⟩
/-- Rotation entry 3304 in the panel certificates modulo 61. -/
def e61_3304 : Entry := ⟨((610,-190,-655),(122,895,-146),(-671,-10,-622)),4,3,30⟩
/-- Rotation entry 3305 in the panel certificates modulo 61. -/
def e61_3305 : Entry := ⟨((915,0,0),(0,0,915),(0,915,0)),0,0,0⟩
/-- Rotation entry 3306 in the panel certificates modulo 61. -/
def e61_3306 : Entry := ⟨((549,732,0),(-732,549,0),(0,0,-915)),0,1,0⟩
/-- Rotation entry 3307 in the panel certificates modulo 61. -/
def e61_3307 : Entry := ⟨((732,549,0),(0,0,-915),(549,-732,0)),0,4,0⟩
/-- Rotation entry 3308 in the panel certificates modulo 61. -/
def e61_3308 : Entry := ⟨((0,-549,732),(-915,0,0),(0,732,549)),0,6,0⟩
/-- Rotation entry 3309 in the panel certificates modulo 61. -/
def e61_3309 : Entry := ⟨((-122,305,854),(-610,610,-305),(671,610,-122)),4,2,0⟩
/-- Rotation entry 3310 in the panel certificates modulo 61. -/
def e61_3310 : Entry := ⟨((540,-645,360),(-165,-540,-720),(-720,-360,435)),0,0,4⟩
/-- Rotation entry 3311 in the panel certificates modulo 61. -/
def e61_3311 : Entry := ⟨((720,165,540),(435,-720,-360),(-360,-540,645)),0,0,13⟩
/-- Rotation entry 3312 in the panel certificates modulo 61. -/
def e61_3312 : Entry := ⟨((720,540,165),(-435,360,720),(-360,645,-540)),0,0,15⟩
/-- Rotation entry 3313 in the panel certificates modulo 61. -/
def e61_3313 : Entry := ⟨((-360,645,540),(-435,360,-720),(720,540,-165)),0,0,16⟩
/-- Rotation entry 3314 in the panel certificates modulo 61. -/
def e61_3314 : Entry := ⟨((360,645,540),(-720,540,-165),(435,360,-720)),0,0,17⟩
/-- Rotation entry 3315 in the panel certificates modulo 61. -/
def e61_3315 : Entry := ⟨((435,360,720),(-360,-645,540),(-720,540,165)),0,0,18⟩
/-- Rotation entry 3316 in the panel certificates modulo 61. -/
def e61_3316 : Entry := ⟨((915,0,0),(0,-165,-900),(0,-900,165)),0,0,29⟩
/-- Rotation entry 3317 in the panel certificates modulo 61. -/
def e61_3317 : Entry := ⟨((915,0,0),(0,165,-900),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 3318 in the panel certificates modulo 61. -/
def e61_3318 : Entry := ⟨((300,540,675),(-675,-300,540),(-540,675,-300)),0,0,32⟩
/-- Rotation entry 3319 in the panel certificates modulo 61. -/
def e61_3319 : Entry := ⟨((540,300,675),(-675,540,300),(300,675,-540)),0,0,34⟩
/-- Rotation entry 3320 in the panel certificates modulo 61. -/
def e61_3320 : Entry := ⟨((-315,780,360),(-180,315,-840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 3321 in the panel certificates modulo 61. -/
def e61_3321 : Entry := ⟨((315,780,360),(180,315,-840),(840,-360,45)),0,0,44⟩
/-- Rotation entry 3322 in the panel certificates modulo 61. -/
def e61_3322 : Entry := ⟨((315,840,180),(360,45,-840),(780,-360,315)),0,0,46⟩
/-- Rotation entry 3323 in the panel certificates modulo 61. -/
def e61_3323 : Entry := ⟨((-300,675,540),(-540,300,-675),(675,540,-300)),0,0,50⟩
/-- Rotation entry 3324 in the panel certificates modulo 61. -/
def e61_3324 : Entry := ⟨((315,-780,360),(-180,315,840),(840,360,45)),0,0,55⟩
/-- Rotation entry 3325 in the panel certificates modulo 61. -/
def e61_3325 : Entry := ⟨((840,-45,360),(-180,-840,315),(-315,360,780)),0,0,58⟩
/-- Rotation entry 3326 in the panel certificates modulo 61. -/
def e61_3326 : Entry := ⟨((360,-780,315),(-840,-315,180),(45,360,840)),0,0,59⟩
/-- Rotation entry 3327 in the panel certificates modulo 61. -/
def e61_3327 : Entry := ⟨((-360,315,780),(-45,840,-360),(840,180,315)),0,0,61⟩
/-- Rotation entry 3328 in the panel certificates modulo 61. -/
def e61_3328 : Entry := ⟨((-45,360,840),(360,780,-315),(840,-315,180)),0,0,62⟩
/-- Rotation entry 3329 in the panel certificates modulo 61. -/
def e61_3329 : Entry := ⟨((-490,305,710),(410,-610,545),(655,610,190)),1,0,6⟩
/-- Rotation entry 3330 in the panel certificates modulo 61. -/
def e61_3330 : Entry := ⟨((710,305,-490),(-545,610,-410),(190,610,655)),1,0,7⟩
/-- Rotation entry 3331 in the panel certificates modulo 61. -/
def e61_3331 : Entry := ⟨((785,290,-370),(230,-865,-190),(410,-70,815)),1,0,10⟩
/-- Rotation entry 3332 in the panel certificates modulo 61. -/
def e61_3332 : Entry := ⟨((95,-190,890),(-10,-895,-190),(-910,-10,95)),1,0,28⟩
/-- Rotation entry 3333 in the panel certificates modulo 61. -/
def e61_3333 : Entry := ⟨((335,470,710),(190,-785,430),(-830,10,385)),1,0,45⟩
/-- Rotation entry 3334 in the panel certificates modulo 61. -/
def e61_3334 : Entry := ⟨((865,-290,70),(-230,-785,-410),(190,370,-815)),1,0,53⟩
/-- Rotation entry 3335 in the panel certificates modulo 61. -/
def e61_3335 : Entry := ⟨((564,315,-648),(-477,780,-36),(540,360,645)),0,2,3⟩
/-- Rotation entry 3336 in the panel certificates modulo 61. -/
def e61_3336 : Entry := ⟨((333,840,144),(-720,360,-435),(456,-45,-792)),0,2,9⟩
/-- Rotation entry 3337 in the panel certificates modulo 61. -/
def e61_3337 : Entry := ⟨((720,165,-540),(132,-900,-99),(549,0,732)),0,2,14⟩
/-- Rotation entry 3338 in the panel certificates modulo 61. -/
def e61_3338 : Entry := ⟨((540,165,720),(-732,0,549),(99,-900,132)),0,2,21⟩
/-- Rotation entry 3339 in the panel certificates modulo 61. -/
def e61_3339 : Entry := ⟨((645,-540,360),(-612,-675,84),(-216,300,837)),0,2,22⟩
/-- Rotation entry 3340 in the panel certificates modulo 61. -/
def e61_3340 : Entry := ⟨((-645,360,540),(36,780,-477),(648,315,564)),0,2,23⟩
/-- Rotation entry 3341 in the panel certificates modulo 61. -/
def e61_3341 : Entry := ⟨((-408,-315,756),(315,-840,-180),(756,180,483)),0,2,39⟩
/-- Rotation entry 3342 in the panel certificates modulo 61. -/
def e61_3342 : Entry := ⟨((-252,165,864),(564,720,27),(675,-540,300)),0,2,47⟩
/-- Rotation entry 3343 in the panel certificates modulo 61. -/
def e61_3343 : Entry := ⟨((315,840,-180),(-408,315,756),(756,-180,483)),0,2,52⟩
/-- Rotation entry 3344 in the panel certificates modulo 61. -/
def e61_3344 : Entry := ⟨((360,45,840),(315,840,-180),(780,-360,-315)),0,0,52⟩
/-- Rotation entry 3345 in the panel certificates modulo 61. -/
def e61_3345 : Entry := ⟨((770,-490,65),(-385,-670,-490),(-310,-385,770)),1,0,16⟩
/-- Rotation entry 3346 in the panel certificates modulo 61. -/
def e61_3346 : Entry := ⟨((335,-550,650),(50,710,575),(850,175,-290)),1,0,21⟩
/-- Rotation entry 3347 in the panel certificates modulo 61. -/
def e61_3347 : Entry := ⟨((335,650,-550),(-50,-575,-710),(850,-290,175)),1,0,23⟩
/-- Rotation entry 3348 in the panel certificates modulo 61. -/
def e61_3348 : Entry := ⟨((910,-95,10),(-10,-190,-895),(-95,-890,190)),1,0,26⟩
/-- Rotation entry 3349 in the panel certificates modulo 61. -/
def e61_3349 : Entry := ⟨((10,895,190),(-910,-10,95),(95,-190,890)),1,0,28⟩
/-- Rotation entry 3350 in the panel certificates modulo 61. -/
def e61_3350 : Entry := ⟨((785,410,230),(-370,815,-190),(290,-70,-865)),1,0,40⟩
/-- Rotation entry 3351 in the panel certificates modulo 61. -/
def e61_3351 : Entry := ⟨((575,290,650),(-710,175,550),(50,-850,335)),1,0,41⟩
/-- Rotation entry 3352 in the panel certificates modulo 61. -/
def e61_3352 : Entry := ⟨((385,-710,430),(-830,-335,190),(10,-470,-785)),1,0,48⟩
/-- Rotation entry 3353 in the panel certificates modulo 61. -/
def e61_3353 : Entry := ⟨((456,45,-792),(-333,840,-144),(720,360,435)),0,2,5⟩
/-- Rotation entry 3354 in the panel certificates modulo 61. -/
def e61_3354 : Entry := ⟨((0,915,0),(621,0,-672),(672,0,621)),0,2,6⟩
/-- Rotation entry 3355 in the panel certificates modulo 61. -/
def e61_3355 : Entry := ⟨((564,720,27),(252,-165,-864),(-675,540,-300)),0,2,47⟩
/-- Rotation entry 3356 in the panel certificates modulo 61. -/
def e61_3356 : Entry := ⟨((675,540,-300),(-84,-360,-837),(612,-645,216)),0,2,50⟩
/-- Rotation entry 3357 in the panel certificates modulo 61. -/
def e61_3357 : Entry := ⟨((720,-360,435),(540,645,-360),(165,-540,-720)),0,0,9⟩
/-- Rotation entry 3358 in the panel certificates modulo 61. -/
def e61_3358 : Entry := ⟨((675,-540,300),(540,300,-675),(-300,-675,-540)),0,0,47⟩
/-- Rotation entry 3359 in the panel certificates modulo 61. -/
def e61_3359 : Entry := ⟨((99,-900,132),(-732,0,549),(540,165,720)),0,2,21⟩
/-- Rotation entry 3360 in the panel certificates modulo 61. -/
def e61_3360 : Entry := ⟨((699,360,-468),(-360,-315,-780),(468,-780,99)),0,2,60⟩
/-- Rotation entry 3361 in the panel certificates modulo 61. -/
def e61_3361 : Entry := ⟨((241,850,238),(-850,290,-175),(-238,-175,866)),1,2,23⟩
/-- Rotation entry 3362 in the panel certificates modulo 61. -/
def e61_3362 : Entry := ⟨((549,0,-732),(0,-915,0),(732,0,549)),0,3,0⟩
/-- Rotation entry 3363 in the panel certificates modulo 61. -/
def e61_3363 : Entry := ⟨((122,-854,-305),(-610,-305,610),(671,-122,610)),4,1,0⟩
/-- Rotation entry 3364 in the panel certificates modulo 61. -/
def e61_3364 : Entry := ⟨((540,360,-645),(-165,-720,-540),(720,-435,360)),0,0,2⟩
/-- Rotation entry 3365 in the panel certificates modulo 61. -/
def e61_3365 : Entry := ⟨((-165,-720,540),(-540,-360,-645),(-720,435,360)),0,0,3⟩
/-- Rotation entry 3366 in the panel certificates modulo 61. -/
def e61_3366 : Entry := ⟨((540,-645,-360),(-720,-360,-435),(-165,-540,720)),0,0,5⟩
/-- Rotation entry 3367 in the panel certificates modulo 61. -/
def e61_3367 : Entry := ⟨((-360,-645,540),(435,360,720),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 3368 in the panel certificates modulo 61. -/
def e61_3368 : Entry := ⟨((645,-540,-360),(-540,-165,-720),(-360,-720,435)),0,0,21⟩
/-- Rotation entry 3369 in the panel certificates modulo 61. -/
def e61_3369 : Entry := ⟨((645,-360,-540),(-360,435,-720),(-540,-720,-165)),0,0,23⟩
/-- Rotation entry 3370 in the panel certificates modulo 61. -/
def e61_3370 : Entry := ⟨((540,-720,-165),(360,435,-720),(-645,-360,-540)),0,0,26⟩
/-- Rotation entry 3371 in the panel certificates modulo 61. -/
def e61_3371 : Entry := ⟨((360,-45,840),(780,360,-315),(315,-840,-180)),0,0,39⟩
/-- Rotation entry 3372 in the panel certificates modulo 61. -/
def e61_3372 : Entry := ⟨((-180,-840,-315),(-840,45,360),(315,-360,780)),0,0,40⟩
/-- Rotation entry 3373 in the panel certificates modulo 61. -/
def e61_3373 : Entry := ⟨((540,-675,-300),(-675,-300,-540),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 3374 in the panel certificates modulo 61. -/
def e61_3374 : Entry := ⟨((780,315,-360),(-360,840,-45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 3375 in the panel certificates modulo 61. -/
def e61_3375 : Entry := ⟨((410,-610,545),(-490,305,710),(-655,-610,-190)),1,0,6⟩
/-- Rotation entry 3376 in the panel certificates modulo 61. -/
def e61_3376 : Entry := ⟨((-65,-770,490),(770,-310,-385),(490,385,670)),1,0,11⟩
/-- Rotation entry 3377 in the panel certificates modulo 61. -/
def e61_3377 : Entry := ⟨((-10,-895,-190),(95,-190,890),(910,10,-95)),1,0,28⟩
/-- Rotation entry 3378 in the panel certificates modulo 61. -/
def e61_3378 : Entry := ⟨((335,-190,830),(-710,430,385),(470,785,-10)),1,0,32⟩
/-- Rotation entry 3379 in the panel certificates modulo 61. -/
def e61_3379 : Entry := ⟨((710,-305,490),(-190,610,655),(545,610,-410)),4,0,6⟩
/-- Rotation entry 3380 in the panel certificates modulo 61. -/
def e61_3380 : Entry := ⟨((655,-610,-190),(-410,-610,545),(-490,-305,-710)),4,0,7⟩
/-- Rotation entry 3381 in the panel certificates modulo 61. -/
def e61_3381 : Entry := ⟨((-175,-290,850),(-710,575,50),(550,650,335)),4,0,11⟩
/-- Rotation entry 3382 in the panel certificates modulo 61. -/
def e61_3382 : Entry := ⟨((770,-65,490),(-310,-770,385),(-385,490,670)),4,0,14⟩
/-- Rotation entry 3383 in the panel certificates modulo 61. -/
def e61_3383 : Entry := ⟨((490,65,770),(385,770,-310),(670,-490,-385)),4,0,22⟩
/-- Rotation entry 3384 in the panel certificates modulo 61. -/
def e61_3384 : Entry := ⟨((-335,-550,650),(-50,710,575),(850,-175,290)),4,0,28⟩
/-- Rotation entry 3385 in the panel certificates modulo 61. -/
def e61_3385 : Entry := ⟨((785,190,430),(470,-335,-710),(10,830,-385)),4,0,35⟩
/-- Rotation entry 3386 in the panel certificates modulo 61. -/
def e61_3386 : Entry := ⟨((435,-720,-360),(792,456,45),(144,-333,840)),0,1,13⟩
/-- Rotation entry 3387 in the panel certificates modulo 61. -/
def e61_3387 : Entry := ⟨((645,-540,360),(36,-477,-780),(648,564,-315)),0,1,22⟩
/-- Rotation entry 3388 in the panel certificates modulo 61. -/
def e61_3388 : Entry := ⟨((456,333,-720),(45,-840,-360),(792,-144,435)),0,1,35⟩
/-- Rotation entry 3389 in the panel certificates modulo 61. -/
def e61_3389 : Entry := ⟨((27,-564,720),(-864,-252,-165),(-300,675,540)),0,1,50⟩
/-- Rotation entry 3390 in the panel certificates modulo 61. -/
def e61_3390 : Entry := ⟨((837,-300,216),(-84,-675,-612),(360,540,-645)),0,2,13⟩
/-- Rotation entry 3391 in the panel certificates modulo 61. -/
def e61_3391 : Entry := ⟨((360,-315,780),(-468,-780,-99),(699,-360,-468)),0,2,35⟩
/-- Rotation entry 3392 in the panel certificates modulo 61. -/
def e61_3392 : Entry := ⟨((360,-192,819),(-435,720,360),(720,531,-192)),0,5,13⟩
/-- Rotation entry 3393 in the panel certificates modulo 61. -/
def e61_3393 : Entry := ⟨((780,-477,-36),(315,564,-648),(-360,-540,-645)),0,5,14⟩
/-- Rotation entry 3394 in the panel certificates modulo 61. -/
def e61_3394 : Entry := ⟨((840,-333,-144),(45,456,-792),(-360,-720,-435)),0,5,22⟩
/-- Rotation entry 3395 in the panel certificates modulo 61. -/
def e61_3395 : Entry := ⟨((540,-300,675),(165,864,252),(720,27,-564)),0,5,50⟩
/-- Rotation entry 3396 in the panel certificates modulo 61. -/
def e61_3396 : Entry := ⟨((840,45,360),(-315,-360,780),(-180,840,315)),0,0,45⟩
/-- Rotation entry 3397 in the panel certificates modulo 61. -/
def e61_3397 : Entry := ⟨((305,-610,-610),(710,545,-190),(490,-410,655)),1,0,60⟩
/-- Rotation entry 3398 in the panel certificates modulo 61. -/
def e61_3398 : Entry := ⟨((-70,-290,865),(-815,-370,-190),(410,-785,-230)),4,0,60⟩
/-- Rotation entry 3399 in the panel certificates modulo 61. -/
def e61_3399 : Entry := ⟨((813,-216,-360),(-360,45,-840),(216,888,-45)),0,1,39⟩
/-- Rotation entry 3400 in the panel certificates modulo 61. -/
def e61_3400 : Entry := ⟨((675,-252,564),(300,864,27),(-540,165,720)),0,5,28⟩
/-- Rotation entry 3401 in the panel certificates modulo 61. -/
def e61_3401 : Entry := ⟨((645,612,216),(-540,675,-300),(-360,84,837)),0,5,32⟩
/-- Rotation entry 3402 in the panel certificates modulo 61. -/
def e61_3402 : Entry := ⟨((720,-456,-333),(-435,-792,144),(-360,45,-840)),0,5,39⟩
/-- Rotation entry 3403 in the panel certificates modulo 61. -/
def e61_3403 : Entry := ⟨((-290,175,850),(-650,550,-335),(575,710,50)),1,0,13⟩
/-- Rotation entry 3404 in the panel certificates modulo 61. -/
def e61_3404 : Entry := ⟨((865,230,-190),(290,-785,370),(70,410,815)),4,0,13⟩
/-- Rotation entry 3405 in the panel certificates modulo 61. -/
def e61_3405 : Entry := ⟨((890,-95,190),(190,-10,-895),(95,910,10)),4,0,16⟩
/-- Rotation entry 3406 in the panel certificates modulo 61. -/
def e61_3406 : Entry := ⟨((95,-890,190),(-10,190,895),(910,95,-10)),4,0,23⟩
/-- Rotation entry 3407 in the panel certificates modulo 61. -/
def e61_3407 : Entry := ⟨((850,290,-175),(50,-575,-710),(335,-650,550)),4,0,26⟩
/-- Rotation entry 3408 in the panel certificates modulo 61. -/
def e61_3408 : Entry := ⟨((370,815,-190),(-290,-70,-865),(785,-410,-230)),4,0,45⟩
/-- Rotation entry 3409 in the panel certificates modulo 61. -/
def e61_3409 : Entry := ⟨((165,0,900),(-720,549,132),(540,732,-99)),0,5,6⟩
/-- Rotation entry 3410 in the panel certificates modulo 61. -/
def e61_3410 : Entry := ⟨((-165,0,900),(-540,732,-99),(-720,-549,-132)),0,5,7⟩
/-- Rotation entry 3411 in the panel certificates modulo 61. -/
def e61_3411 : Entry := ⟨((435,792,-144),(-360,45,-840),(720,-456,-333)),0,5,39⟩
/-- Rotation entry 3412 in the panel certificates modulo 61. -/
def e61_3412 : Entry := ⟨((180,-483,756),(-315,-756,-408),(-840,180,315)),0,5,60⟩
/-- Rotation entry 3413 in the panel certificates modulo 61. -/
def e61_3413 : Entry := ⟨((720,549,132),(-540,732,-99),(165,0,-900)),0,5,7⟩
/-- Rotation entry 3414 in the panel certificates modulo 61. -/
def e61_3414 : Entry := ⟨((82,385,826),(49,-830,382),(910,10,-95)),1,2,28⟩
/-- Rotation entry 3415 in the panel certificates modulo 61. -/
def e61_3415 : Entry := ⟨((-65,70,910),(770,494,17),(490,-767,94)),1,5,50⟩
/-- Rotation entry 3416 in the panel certificates modulo 61. -/
def e61_3416 : Entry := ⟨((-305,610,610),(122,671,-610),(854,122,305)),1,1,0⟩
/-- Rotation entry 3417 in the panel certificates modulo 61. -/
def e61_3417 : Entry := ⟨((-610,-305,610),(122,-854,-305),(671,-122,610)),4,1,0⟩
/-- Rotation entry 3418 in the panel certificates modulo 61. -/
def e61_3418 : Entry := ⟨((840,-45,-360),(45,-888,216),(360,216,813)),0,5,40⟩
/-- Rotation entry 3419 in the panel certificates modulo 61. -/
def e61_3419 : Entry := ⟨((305,-610,610),(610,610,305),(610,-305,-610)),2,0,0⟩
/-- Rotation entry 3420 in the panel certificates modulo 61. -/
def e61_3420 : Entry := ⟨((-435,-720,-360),(-720,165,540),(360,-540,645)),0,0,20⟩
/-- Rotation entry 3421 in the panel certificates modulo 61. -/
def e61_3421 : Entry := ⟨((540,-165,720),(-360,720,435),(645,540,-360)),0,0,27⟩
/-- Rotation entry 3422 in the panel certificates modulo 61. -/
def e61_3422 : Entry := ⟨((840,180,-315),(-45,840,360),(-360,315,-780)),0,0,35⟩
/-- Rotation entry 3423 in the panel certificates modulo 61. -/
def e61_3423 : Entry := ⟨((-45,-840,-360),(-360,-315,780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 3424 in the panel certificates modulo 61. -/
def e61_3424 : Entry := ⟨((360,-840,-45),(-315,-180,840),(780,315,360)),0,0,43⟩
/-- Rotation entry 3425 in the panel certificates modulo 61. -/
def e61_3425 : Entry := ⟨((180,-840,315),(-840,-45,360),(315,360,780)),0,0,51⟩
/-- Rotation entry 3426 in the panel certificates modulo 61. -/
def e61_3426 : Entry := ⟨((770,-310,-385),(65,770,-490),(-490,-385,-670)),1,0,11⟩
/-- Rotation entry 3427 in the panel certificates modulo 61. -/
def e61_3427 : Entry := ⟨((545,410,-610),(-190,-655,-610),(710,-490,305)),1,0,12⟩
/-- Rotation entry 3428 in the panel certificates modulo 61. -/
def e61_3428 : Entry := ⟨((-190,-895,-10),(-890,190,-95),(95,-10,-910)),1,0,14⟩
/-- Rotation entry 3429 in the panel certificates modulo 61. -/
def e61_3429 : Entry := ⟨((865,70,-290),(-190,815,-370),(-230,-410,-785)),1,0,46⟩
/-- Rotation entry 3430 in the panel certificates modulo 61. -/
def e61_3430 : Entry := ⟨((650,290,575),(-335,850,-50),(550,175,-710)),1,0,62⟩
/-- Rotation entry 3431 in the panel certificates modulo 61. -/
def e61_3431 : Entry := ⟨((819,0,-408),(0,915,0),(-408,0,-819)),0,2,7⟩
/-- Rotation entry 3432 in the panel certificates modulo 61. -/
def e61_3432 : Entry := ⟨((792,-45,456),(-435,-360,720),(-144,840,333)),0,2,17⟩
/-- Rotation entry 3433 in the panel certificates modulo 61. -/
def e61_3433 : Entry := ⟨((-27,-720,564),(-864,-165,-252),(-300,540,675)),0,2,33⟩
/-- Rotation entry 3434 in the panel certificates modulo 61. -/
def e61_3434 : Entry := ⟨((360,-819,-192),(-720,-192,-531),(435,360,-720)),0,5,17⟩
/-- Rotation entry 3435 in the panel certificates modulo 61. -/
def e61_3435 : Entry := ⟨((300,-27,864),(-675,564,252),(540,720,-165)),0,5,24⟩
/-- Rotation entry 3436 in the panel certificates modulo 61. -/
def e61_3436 : Entry := ⟨((95,-598,686),(-10,689,602),(-910,-70,65)),1,5,33⟩
/-- Rotation entry 3437 in the panel certificates modulo 61. -/
def e61_3437 : Entry := ⟨((305,-610,-610),(122,-610,671),(854,305,122)),1,2,0⟩
/-- Rotation entry 3438 in the panel certificates modulo 61. -/
def e61_3438 : Entry := ⟨((610,610,-305),(-305,-122,-854),(610,-671,-122)),1,6,0⟩
/-- Rotation entry 3439 in the panel certificates modulo 61. -/
def e61_3439 : Entry := ⟨((540,720,-165),(-645,360,-540),(360,-435,-720)),0,0,24⟩
/-- Rotation entry 3440 in the panel certificates modulo 61. -/
def e61_3440 : Entry := ⟨((675,-300,540),(300,-540,-675),(-540,-675,300)),0,0,33⟩
/-- Rotation entry 3441 in the panel certificates modulo 61. -/
def e61_3441 : Entry := ⟨((175,-710,550),(290,575,650),(850,-50,-335)),1,0,56⟩
/-- Rotation entry 3442 in the panel certificates modulo 61. -/
def e61_3442 : Entry := ⟨((410,655,490),(-545,-190,710),(610,-610,305)),4,0,41⟩
/-- Rotation entry 3443 in the panel certificates modulo 61. -/
def e61_3443 : Entry := ⟨((865,290,-70),(230,-785,-410),(-190,370,-815)),4,0,56⟩
/-- Rotation entry 3444 in the panel certificates modulo 61. -/
def e61_3444 : Entry := ⟨((305,610,610),(-710,545,-190),(490,410,-655)),4,0,61⟩
/-- Rotation entry 3445 in the panel certificates modulo 61. -/
def e61_3445 : Entry := ⟨((165,0,900),(-540,732,99),(-720,-549,132)),0,6,6⟩
/-- Rotation entry 3446 in the panel certificates modulo 61. -/
def e61_3446 : Entry := ⟨((315,-360,780),(-360,699,468),(780,468,-99)),0,6,40⟩
/-- Rotation entry 3447 in the panel certificates modulo 61. -/
def e61_3447 : Entry := ⟨((862,305,-34),(-241,610,-638),(190,-610,-655)),4,2,6⟩
/-- Rotation entry 3448 in the panel certificates modulo 61. -/
def e61_3448 : Entry := ⟨((602,10,-689),(65,910,70),(686,-95,598)),4,2,32⟩
/-- Rotation entry 3449 in the panel certificates modulo 61. -/
def e61_3449 : Entry := ⟨((578,-545,454),(-671,-610,122),(230,-410,-785)),4,2,39⟩
/-- Rotation entry 3450 in the panel certificates modulo 61. -/
def e61_3450 : Entry := ⟨((190,-874,-193),(-865,-230,190),(230,-143,874)),4,6,13⟩
/-- Rotation entry 3451 in the panel certificates modulo 61. -/
def e61_3451 : Entry := ⟨((830,-302,-239),(-335,-286,-802),(-190,-815,370)),4,6,39⟩
/-- Rotation entry 3452 in the panel certificates modulo 61. -/
def e61_3452 : Entry := ⟨((190,-865,230),(-815,-70,410),(370,290,785)),4,0,24⟩
/-- Rotation entry 3453 in the panel certificates modulo 61. -/
def e61_3453 : Entry := ⟨((-408,-315,756),(-315,840,180),(756,180,483)),0,2,39⟩
/-- Rotation entry 3454 in the panel certificates modulo 61. -/
def e61_3454 : Entry := ⟨((890,95,-190),(95,-910,-10),(190,10,895)),1,0,17⟩
/-- Rotation entry 3455 in the panel certificates modulo 61. -/
def e61_3455 : Entry := ⟨((385,-670,-490),(-770,-490,65),(310,-385,770)),4,0,17⟩
/-- Rotation entry 3456 in the panel certificates modulo 61. -/
def e61_3456 : Entry := ⟨((-335,-190,830),(-470,785,-10),(710,430,385)),4,0,33⟩
/-- Rotation entry 3457 in the panel certificates modulo 61. -/
def e61_3457 : Entry := ⟨((769,-158,-470),(190,895,10),(-458,106,-785)),1,1,14⟩
/-- Rotation entry 3458 in the panel certificates modulo 61. -/
def e61_3458 : Entry := ⟨((0,0,915),(915,0,0),(0,-915,0)),0,0,0⟩
/-- Rotation entry 3459 in the panel certificates modulo 61. -/
def e61_3459 : Entry := ⟨((-610,-305,-610),(305,610,-610),(-610,610,305)),3,0,0⟩
/-- Rotation entry 3460 in the panel certificates modulo 61. -/
def e61_3460 : Entry := ⟨((305,610,610),(610,-610,305),(-610,-305,610)),4,0,0⟩
/-- Rotation entry 3461 in the panel certificates modulo 61. -/
def e61_3461 : Entry := ⟨((-915,0,0),(0,-549,732),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 3462 in the panel certificates modulo 61. -/
def e61_3462 : Entry := ⟨((-671,-122,610),(610,-305,610),(-122,-854,-305)),1,4,0⟩
/-- Rotation entry 3463 in the panel certificates modulo 61. -/
def e61_3463 : Entry := ⟨((-900,165,0),(0,0,915),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 3464 in the panel certificates modulo 61. -/
def e61_3464 : Entry := ⟨((0,0,915),(-900,-165,0),(-165,900,0)),0,0,12⟩
/-- Rotation entry 3465 in the panel certificates modulo 61. -/
def e61_3465 : Entry := ⟨((-435,720,-360),(-360,-540,-645),(720,165,-540)),0,0,14⟩
/-- Rotation entry 3466 in the panel certificates modulo 61. -/
def e61_3466 : Entry := ⟨((-435,360,720),(720,540,165),(360,-645,540)),0,0,15⟩
/-- Rotation entry 3467 in the panel certificates modulo 61. -/
def e61_3467 : Entry := ⟨((-720,165,540),(-435,-720,-360),(-360,540,-645)),0,0,20⟩
/-- Rotation entry 3468 in the panel certificates modulo 61. -/
def e61_3468 : Entry := ⟨((-360,435,-720),(645,-360,-540),(540,720,165)),0,0,23⟩
/-- Rotation entry 3469 in the panel certificates modulo 61. -/
def e61_3469 : Entry := ⟨((-645,360,-540),(540,720,-165),(-360,435,720)),0,0,24⟩
/-- Rotation entry 3470 in the panel certificates modulo 61. -/
def e61_3470 : Entry := ⟨((-360,720,-435),(540,-165,-720),(645,540,360)),0,0,28⟩
/-- Rotation entry 3471 in the panel certificates modulo 61. -/
def e61_3471 : Entry := ⟨((-675,540,300),(540,300,675),(-300,-675,540)),0,0,34⟩
/-- Rotation entry 3472 in the panel certificates modulo 61. -/
def e61_3472 : Entry := ⟨((-45,840,360),(840,180,-315),(360,-315,780)),0,0,35⟩
/-- Rotation entry 3473 in the panel certificates modulo 61. -/
def e61_3473 : Entry := ⟨((-840,-315,-180),(360,-780,-315),(45,360,-840)),0,0,37⟩
/-- Rotation entry 3474 in the panel certificates modulo 61. -/
def e61_3474 : Entry := ⟨((-840,45,360),(-180,-840,-315),(-315,360,-780)),0,0,40⟩
/-- Rotation entry 3475 in the panel certificates modulo 61. -/
def e61_3475 : Entry := ⟨((-315,-180,840),(360,-840,-45),(-780,-315,-360)),0,0,43⟩
/-- Rotation entry 3476 in the panel certificates modulo 61. -/
def e61_3476 : Entry := ⟨((-675,300,540),(-540,-675,-300),(-300,540,-675)),0,0,49⟩
/-- Rotation entry 3477 in the panel certificates modulo 61. -/
def e61_3477 : Entry := ⟨((-840,-45,360),(180,-840,315),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 3478 in the panel certificates modulo 61. -/
def e61_3478 : Entry := ⟨((315,840,-180),(360,45,840),(-780,360,315)),0,0,52⟩
/-- Rotation entry 3479 in the panel certificates modulo 61. -/
def e61_3479 : Entry := ⟨((-360,840,-45),(780,315,-360),(315,180,840)),0,0,53⟩
/-- Rotation entry 3480 in the panel certificates modulo 61. -/
def e61_3480 : Entry := ⟨((-315,180,840),(780,-315,360),(-360,-840,45)),0,0,56⟩
/-- Rotation entry 3481 in the panel certificates modulo 61. -/
def e61_3481 : Entry := ⟨((-315,840,-180),(360,-45,-840),(780,360,315)),0,0,57⟩
/-- Rotation entry 3482 in the panel certificates modulo 61. -/
def e61_3482 : Entry := ⟨((-895,-190,-10),(190,-890,-95),(-10,95,-910)),1,0,3⟩
/-- Rotation entry 3483 in the panel certificates modulo 61. -/
def e61_3483 : Entry := ⟨((65,770,-490),(770,-310,-385),(490,385,670)),1,0,11⟩
/-- Rotation entry 3484 in the panel certificates modulo 61. -/
def e61_3484 : Entry := ⟨((-650,550,-335),(290,-175,-850),(-575,-710,-50)),1,0,13⟩
/-- Rotation entry 3485 in the panel certificates modulo 61. -/
def e61_3485 : Entry := ⟨((-610,410,545),(305,-490,710),(-610,-655,-190)),1,0,29⟩
/-- Rotation entry 3486 in the panel certificates modulo 61. -/
def e61_3486 : Entry := ⟨((290,650,575),(850,-335,-50),(175,550,-710)),1,0,39⟩
/-- Rotation entry 3487 in the panel certificates modulo 61. -/
def e61_3487 : Entry := ⟨((-333,840,-144),(456,45,-792),(-720,-360,-435)),0,2,5⟩
/-- Rotation entry 3488 in the panel certificates modulo 61. -/
def e61_3488 : Entry := ⟨((-27,300,864),(564,-675,252),(720,540,-165)),0,2,16⟩
/-- Rotation entry 3489 in the panel certificates modulo 61. -/
def e61_3489 : Entry := ⟨((-819,360,-192),(-192,-720,-531),(360,435,-720)),0,2,26⟩
/-- Rotation entry 3490 in the panel certificates modulo 61. -/
def e61_3490 : Entry := ⟨((-840,315,180),(-252,-180,-861),(-261,-840,252)),0,2,36⟩
/-- Rotation entry 3491 in the panel certificates modulo 61. -/
def e61_3491 : Entry := ⟨((180,315,840),(-861,-180,252),(-252,840,-261)),0,2,54⟩
/-- Rotation entry 3492 in the panel certificates modulo 61. -/
def e61_3492 : Entry := ⟨((-300,837,216),(-675,-84,-612),(540,360,-645)),0,5,2⟩
/-- Rotation entry 3493 in the panel certificates modulo 61. -/
def e61_3493 : Entry := ⟨((-435,360,-720),(-360,-819,-192),(-720,192,531)),0,5,16⟩
/-- Rotation entry 3494 in the panel certificates modulo 61. -/
def e61_3494 : Entry := ⟨((-360,-435,720),(45,-792,-456),(-840,144,-333)),0,5,26⟩
/-- Rotation entry 3495 in the panel certificates modulo 61. -/
def e61_3495 : Entry := ⟨((0,819,-408),(915,0,0),(0,-408,-819)),0,5,30⟩
/-- Rotation entry 3496 in the panel certificates modulo 61. -/
def e61_3496 : Entry := ⟨((-540,-675,300),(-360,-84,-837),(-645,612,216)),0,5,33⟩
/-- Rotation entry 3497 in the panel certificates modulo 61. -/
def e61_3497 : Entry := ⟨((165,864,252),(540,-300,675),(-720,-27,564)),0,5,50⟩
/-- Rotation entry 3498 in the panel certificates modulo 61. -/
def e61_3498 : Entry := ⟨((315,780,-360),(780,-99,468),(-360,468,699)),0,5,54⟩
/-- Rotation entry 3499 in the panel certificates modulo 61. -/
def e61_3499 : Entry := ⟨((-689,10,-602),(-70,-910,65),(-598,95,686)),1,2,50⟩
/-- Rotation entry 3500 in the panel certificates modulo 61. -/
def e61_3500 : Entry := ⟨((-122,671,-610),(854,-122,-305),(305,610,610)),4,4,0⟩
/-- Rotation entry 3501 in the panel certificates modulo 61. -/
def e61_3501 : Entry := ⟨((-305,854,122),(610,305,-610),(610,122,671)),4,5,0⟩
/-- Rotation entry 3502 in the panel certificates modulo 61. -/
def e61_3502 : Entry := ⟨((-165,720,540),(-720,-435,360),(-540,360,-645)),0,0,11⟩
/-- Rotation entry 3503 in the panel certificates modulo 61. -/
def e61_3503 : Entry := ⟨((-900,-165,0),(0,0,915),(165,-900,0)),0,0,12⟩
/-- Rotation entry 3504 in the panel certificates modulo 61. -/
def e61_3504 : Entry := ⟨((-675,-300,-540),(540,-675,-300),(300,540,-675)),0,0,48⟩
/-- Rotation entry 3505 in the panel certificates modulo 61. -/
def e61_3505 : Entry := ⟨((-180,315,840),(315,-780,360),(-840,-360,-45)),0,0,55⟩
/-- Rotation entry 3506 in the panel certificates modulo 61. -/
def e61_3506 : Entry := ⟨((-45,840,-360),(-360,315,780),(-840,-180,-315)),0,0,61⟩
/-- Rotation entry 3507 in the panel certificates modulo 61. -/
def e61_3507 : Entry := ⟨((50,710,575),(335,-550,650),(-850,-175,290)),1,0,21⟩
/-- Rotation entry 3508 in the panel certificates modulo 61. -/
def e61_3508 : Entry := ⟨((-490,385,670),(770,310,385),(65,-770,490)),4,0,2⟩
/-- Rotation entry 3509 in the panel certificates modulo 61. -/
def e61_3509 : Entry := ⟨((-290,785,-370),(-70,-410,-815),(-865,-230,190)),4,0,13⟩
/-- Rotation entry 3510 in the panel certificates modulo 61. -/
def e61_3510 : Entry := ⟨((-610,190,655),(305,-710,490),(-610,-545,-410)),4,0,30⟩
/-- Rotation entry 3511 in the panel certificates modulo 61. -/
def e61_3511 : Entry := ⟨((-865,70,-290),(-190,-815,370),(230,-410,-785)),4,0,39⟩
/-- Rotation entry 3512 in the panel certificates modulo 61. -/
def e61_3512 : Entry := ⟨((50,850,-335),(575,-290,-650),(-710,-175,-550)),4,0,44⟩
/-- Rotation entry 3513 in the panel certificates modulo 61. -/
def e61_3513 : Entry := ⟨((-545,710,-190),(-410,-490,-655),(610,305,-610)),4,0,58⟩
/-- Rotation entry 3514 in the panel certificates modulo 61. -/
def e61_3514 : Entry := ⟨((-837,-300,-216),(360,-540,-645),(84,-675,612)),0,2,19⟩
/-- Rotation entry 3515 in the panel certificates modulo 61. -/
def e61_3515 : Entry := ⟨((-732,0,549),(99,-900,132),(-540,-165,-720)),0,2,21⟩
/-- Rotation entry 3516 in the panel certificates modulo 61. -/
def e61_3516 : Entry := ⟨((-732,-540,99),(549,-720,132),(0,-165,-900)),0,2,29⟩
/-- Rotation entry 3517 in the panel certificates modulo 61. -/
def e61_3517 : Entry := ⟨((-837,360,84),(-216,-645,612),(300,540,675)),0,2,32⟩
/-- Rotation entry 3518 in the panel certificates modulo 61. -/
def e61_3518 : Entry := ⟨((-864,-165,-252),(-27,-720,564),(300,-540,-675)),0,2,33⟩
/-- Rotation entry 3519 in the panel certificates modulo 61. -/
def e61_3519 : Entry := ⟨((-315,840,180),(-408,-315,756),(-756,-180,-483)),0,2,39⟩
/-- Rotation entry 3520 in the panel certificates modulo 61. -/
def e61_3520 : Entry := ⟨((-861,-180,252),(180,315,840),(252,-840,261)),0,2,54⟩
/-- Rotation entry 3521 in the panel certificates modulo 61. -/
def e61_3521 : Entry := ⟨((0,819,-408),(0,408,819),(-915,0,0)),0,5,30⟩
/-- Rotation entry 3522 in the panel certificates modulo 61. -/
def e61_3522 : Entry := ⟨((-360,45,-840),(435,792,-144),(-720,456,333)),0,5,39⟩
/-- Rotation entry 3523 in the panel certificates modulo 61. -/
def e61_3523 : Entry := ⟨((-847,-10,-346),(-310,-385,770),(154,-830,-353)),1,2,16⟩
/-- Rotation entry 3524 in the panel certificates modulo 61. -/
def e61_3524 : Entry := ⟨((-710,-575,-50),(-335,346,778),(-470,622,-479)),1,5,2⟩
/-- Rotation entry 3525 in the panel certificates modulo 61. -/
def e61_3525 : Entry := ⟨((-850,-298,161),(290,-865,-70),(-175,14,-898)),1,5,54⟩
/-- Rotation entry 3526 in the panel certificates modulo 61. -/
def e61_3526 : Entry := ⟨((95,910,10),(-598,70,-689),(-686,65,602)),4,2,16⟩
/-- Rotation entry 3527 in the panel certificates modulo 61. -/
def e61_3527 : Entry := ⟨((305,854,122),(-610,122,671),(-610,305,-610)),1,5,0⟩
/-- Rotation entry 3528 in the panel certificates modulo 61. -/
def e61_3528 : Entry := ⟨((-732,549,0),(549,732,0),(0,0,915)),0,1,0⟩
/-- Rotation entry 3529 in the panel certificates modulo 61. -/
def e61_3529 : Entry := ⟨((0,0,-915),(732,549,0),(-549,732,0)),0,4,0⟩
/-- Rotation entry 3530 in the panel certificates modulo 61. -/
def e61_3530 : Entry := ⟨((-165,-720,-540),(540,360,-645),(-720,435,-360)),0,0,2⟩
/-- Rotation entry 3531 in the panel certificates modulo 61. -/
def e61_3531 : Entry := ⟨((-540,-360,-645),(-165,-720,540),(720,-435,-360)),0,0,3⟩
/-- Rotation entry 3532 in the panel certificates modulo 61. -/
def e61_3532 : Entry := ⟨((-165,-540,-720),(540,-645,360),(720,360,-435)),0,0,4⟩
/-- Rotation entry 3533 in the panel certificates modulo 61. -/
def e61_3533 : Entry := ⟨((-900,0,-165),(165,0,-900),(0,915,0)),0,0,7⟩
/-- Rotation entry 3534 in the panel certificates modulo 61. -/
def e61_3534 : Entry := ⟨((-360,-540,-645),(-435,720,-360),(-720,-165,540)),0,0,14⟩
/-- Rotation entry 3535 in the panel certificates modulo 61. -/
def e61_3535 : Entry := ⟨((-435,360,-720),(-360,645,540),(-720,-540,165)),0,0,16⟩
/-- Rotation entry 3536 in the panel certificates modulo 61. -/
def e61_3536 : Entry := ⟨((-540,-165,-720),(645,-540,-360),(360,720,-435)),0,0,21⟩
/-- Rotation entry 3537 in the panel certificates modulo 61. -/
def e61_3537 : Entry := ⟨((0,-165,-900),(915,0,0),(0,900,-165)),0,0,29⟩
/-- Rotation entry 3538 in the panel certificates modulo 61. -/
def e61_3538 : Entry := ⟨((-675,-300,540),(300,540,675),(540,-675,300)),0,0,32⟩
/-- Rotation entry 3539 in the panel certificates modulo 61. -/
def e61_3539 : Entry := ⟨((-180,315,-840),(-315,780,360),(-840,-360,45)),0,0,41⟩
/-- Rotation entry 3540 in the panel certificates modulo 61. -/
def e61_3540 : Entry := ⟨((-540,-675,-300),(-675,300,540),(300,-540,675)),0,0,49⟩
/-- Rotation entry 3541 in the panel certificates modulo 61. -/
def e61_3541 : Entry := ⟨((-315,-780,360),(840,-360,-45),(-180,-315,-840)),0,0,54⟩
/-- Rotation entry 3542 in the panel certificates modulo 61. -/
def e61_3542 : Entry := ⟨((360,-45,-840),(-315,840,-180),(-780,-360,-315)),0,0,57⟩
/-- Rotation entry 3543 in the panel certificates modulo 61. -/
def e61_3543 : Entry := ⟨((-180,-840,315),(840,-45,360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 3544 in the panel certificates modulo 61. -/
def e61_3544 : Entry := ⟨((-840,-315,180),(360,-780,315),(-45,-360,-840)),0,0,59⟩
/-- Rotation entry 3545 in the panel certificates modulo 61. -/
def e61_3545 : Entry := ⟨((70,-815,-410),(-290,370,-785),(-865,-190,230)),1,0,18⟩
/-- Rotation entry 3546 in the panel certificates modulo 61. -/
def e61_3546 : Entry := ⟨((-50,-575,-710),(335,650,-550),(-850,290,-175)),1,0,23⟩
/-- Rotation entry 3547 in the panel certificates modulo 61. -/
def e61_3547 : Entry := ⟨((-910,95,-10),(95,890,-190),(-10,-190,-895)),1,0,26⟩
/-- Rotation entry 3548 in the panel certificates modulo 61. -/
def e61_3548 : Entry := ⟨((-410,-230,-785),(-70,-865,290),(815,-190,-370)),1,0,37⟩
/-- Rotation entry 3549 in the panel certificates modulo 61. -/
def e61_3549 : Entry := ⟨((-710,385,430),(-335,-830,190),(-470,10,-785)),1,0,47⟩
/-- Rotation entry 3550 in the panel certificates modulo 61. -/
def e61_3550 : Entry := ⟨((-895,-10,190),(-10,-910,-95),(-190,95,-890)),2,0,9⟩
/-- Rotation entry 3551 in the panel certificates modulo 61. -/
def e61_3551 : Entry := ⟨((190,10,-895),(-95,910,-10),(-890,-95,-190)),2,0,18⟩
/-- Rotation entry 3552 in the panel certificates modulo 61. -/
def e61_3552 : Entry := ⟨((-385,-310,-770),(670,385,-490),(-490,770,-65)),2,0,23⟩
/-- Rotation entry 3553 in the panel certificates modulo 61. -/
def e61_3553 : Entry := ⟨((-815,70,410),(190,865,230),(370,-290,785)),2,0,26⟩
/-- Rotation entry 3554 in the panel certificates modulo 61. -/
def e61_3554 : Entry := ⟨((-910,-10,-95),(-10,-895,190),(-95,190,890)),2,0,27⟩
/-- Rotation entry 3555 in the panel certificates modulo 61. -/
def e61_3555 : Entry := ⟨((-710,-470,335),(385,10,830),(430,-785,-190)),2,0,46⟩
/-- Rotation entry 3556 in the panel certificates modulo 61. -/
def e61_3556 : Entry := ⟨((-575,-290,650),(710,-175,550),(50,-850,-335)),2,0,55⟩
/-- Rotation entry 3557 in the panel certificates modulo 61. -/
def e61_3557 : Entry := ⟨((-490,-655,-410),(305,-610,610),(710,-190,-545)),2,0,62⟩
/-- Rotation entry 3558 in the panel certificates modulo 61. -/
def e61_3558 : Entry := ⟨((-720,360,-435),(333,840,144),(-456,45,792)),0,2,9⟩
/-- Rotation entry 3559 in the panel certificates modulo 61. -/
def e61_3559 : Entry := ⟨((-612,-675,84),(645,-540,360),(216,-300,-837)),0,2,22⟩
/-- Rotation entry 3560 in the panel certificates modulo 61. -/
def e61_3560 : Entry := ⟨((-732,0,549),(-99,-900,-132),(-540,165,-720)),0,2,27⟩
/-- Rotation entry 3561 in the panel certificates modulo 61. -/
def e61_3561 : Entry := ⟨((-756,315,-408),(483,180,-756),(180,840,315)),0,2,40⟩
/-- Rotation entry 3562 in the panel certificates modulo 61. -/
def e61_3562 : Entry := ⟨((-36,-645,-648),(780,-360,315),(477,540,-564)),0,2,46⟩
/-- Rotation entry 3563 in the panel certificates modulo 61. -/
def e61_3563 : Entry := ⟨((45,-360,-840),(792,435,-144),(456,-720,333)),0,2,62⟩
/-- Rotation entry 3564 in the panel certificates modulo 61. -/
def e61_3564 : Entry := ⟨((-900,-99,-132),(0,-732,549),(-165,540,720)),0,5,9⟩
/-- Rotation entry 3565 in the panel certificates modulo 61. -/
def e61_3565 : Entry := ⟨((-840,333,144),(360,720,435),(45,456,-792)),0,5,22⟩
/-- Rotation entry 3566 in the panel certificates modulo 61. -/
def e61_3566 : Entry := ⟨((-435,-792,144),(720,-456,-333),(360,-45,840)),0,5,39⟩
/-- Rotation entry 3567 in the panel certificates modulo 61. -/
def e61_3567 : Entry := ⟨((45,-888,216),(840,-45,-360),(-360,-216,-813)),0,5,40⟩
/-- Rotation entry 3568 in the panel certificates modulo 61. -/
def e61_3568 : Entry := ⟨((435,-792,144),(-360,-45,840),(-720,-456,-333)),0,5,46⟩
/-- Rotation entry 3569 in the panel certificates modulo 61. -/
def e61_3569 : Entry := ⟨((-360,-468,-699),(780,99,-468),(315,-780,360)),0,5,55⟩
/-- Rotation entry 3570 in the panel certificates modulo 61. -/
def e61_3570 : Entry := ⟨((-840,315,-180),(-315,-408,756),(-180,-756,-483)),0,5,62⟩
/-- Rotation entry 3571 in the panel certificates modulo 61. -/
def e61_3571 : Entry := ⟨((180,315,-840),(315,780,360),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 3572 in the panel certificates modulo 61. -/
def e61_3572 : Entry := ⟨((-830,385,10),(190,430,-785),(335,710,470)),1,0,55⟩
/-- Rotation entry 3573 in the panel certificates modulo 61. -/
def e61_3573 : Entry := ⟨((-360,-315,-780),(699,360,-468),(-468,780,-99)),0,2,60⟩
/-- Rotation entry 3574 in the panel certificates modulo 61. -/
def e61_3574 : Entry := ⟨((-720,-435,360),(-165,720,540),(540,-360,645)),0,0,11⟩
/-- Rotation entry 3575 in the panel certificates modulo 61. -/
def e61_3575 : Entry := ⟨((-610,305,-610),(655,490,-410),(-190,710,545)),1,0,57⟩
/-- Rotation entry 3576 in the panel certificates modulo 61. -/
def e61_3576 : Entry := ⟨((-335,850,-50),(650,290,575),(-550,-175,710)),1,0,62⟩
/-- Rotation entry 3577 in the panel certificates modulo 61. -/
def e61_3577 : Entry := ⟨((-36,-645,-648),(780,-360,315),(-477,-540,564)),0,2,46⟩
/-- Rotation entry 3578 in the panel certificates modulo 61. -/
def e61_3578 : Entry := ⟨((-720,549,132),(165,0,900),(-540,-732,99)),0,5,6⟩
/-- Rotation entry 3579 in the panel certificates modulo 61. -/
def e61_3579 : Entry := ⟨((-165,540,720),(0,-732,549),(-900,-99,-132)),0,5,9⟩
/-- Rotation entry 3580 in the panel certificates modulo 61. -/
def e61_3580 : Entry := ⟨((-34,305,-862),(655,610,190),(-638,610,241)),1,2,6⟩
/-- Rotation entry 3581 in the panel certificates modulo 61. -/
def e61_3581 : Entry := ⟨((0,165,-900),(915,0,0),(0,900,165)),0,0,30⟩
/-- Rotation entry 3582 in the panel certificates modulo 61. -/
def e61_3582 : Entry := ⟨((360,45,-840),(315,840,180),(-780,360,-315)),0,0,46⟩
/-- Rotation entry 3583 in the panel certificates modulo 61. -/
def e61_3583 : Entry := ⟨((70,-815,-410),(290,-370,785),(-865,-190,230)),1,0,18⟩
/-- Rotation entry 3584 in the panel certificates modulo 61. -/
def e61_3584 : Entry := ⟨((-360,-84,-837),(540,675,-300),(645,-612,-216)),0,5,33⟩
/-- Rotation entry 3585 in the panel certificates modulo 61. -/
def e61_3585 : Entry := ⟨((0,-549,-732),(0,-732,549),(915,0,0)),0,5,0⟩
/-- Rotation entry 3586 in the panel certificates modulo 61. -/
def e61_3586 : Entry := ⟨((671,-610,-122),(122,305,-854),(-610,-610,-305)),2,2,0⟩
/-- Rotation entry 3587 in the panel certificates modulo 61. -/
def e61_3587 : Entry := ⟨((-720,-360,-435),(540,-645,-360),(165,540,-720)),0,0,5⟩
/-- Rotation entry 3588 in the panel certificates modulo 61. -/
def e61_3588 : Entry := ⟨((540,-165,-720),(-360,720,-435),(-645,-540,-360)),0,0,28⟩
/-- Rotation entry 3589 in the panel certificates modulo 61. -/
def e61_3589 : Entry := ⟨((300,-540,-675),(675,-300,540),(540,675,-300)),0,0,33⟩
/-- Rotation entry 3590 in the panel certificates modulo 61. -/
def e61_3590 : Entry := ⟨((-360,-840,-45),(780,-315,-360),(-315,180,-840)),0,0,42⟩
/-- Rotation entry 3591 in the panel certificates modulo 61. -/
def e61_3591 : Entry := ⟨((-840,-360,-45),(-315,780,-360),(180,-315,-840)),0,0,55⟩
/-- Rotation entry 3592 in the panel certificates modulo 61. -/
def e61_3592 : Entry := ⟨((610,-545,-410),(305,710,-490),(-610,-190,-655)),1,0,30⟩
/-- Rotation entry 3593 in the panel certificates modulo 61. -/
def e61_3593 : Entry := ⟨((-610,-610,305),(545,-190,710),(410,-655,-490)),1,0,44⟩
/-- Rotation entry 3594 in the panel certificates modulo 61. -/
def e61_3594 : Entry := ⟨((-792,435,144),(-45,-360,840),(-456,-720,-333)),0,2,37⟩
/-- Rotation entry 3595 in the panel certificates modulo 61. -/
def e61_3595 : Entry := ⟨((-888,45,216),(-45,840,-360),(-216,-360,-813)),0,2,61⟩
/-- Rotation entry 3596 in the panel certificates modulo 61. -/
def e61_3596 : Entry := ⟨((360,-720,-435),(840,333,144),(45,-456,792)),0,5,27⟩
/-- Rotation entry 3597 in the panel certificates modulo 61. -/
def e61_3597 : Entry := ⟨((-645,-36,-648),(-360,780,315),(540,477,-564)),0,5,37⟩
/-- Rotation entry 3598 in the panel certificates modulo 61. -/
def e61_3598 : Entry := ⟨((-840,-180,-315),(-180,-483,756),(315,-756,-408)),0,5,61⟩
/-- Rotation entry 3599 in the panel certificates modulo 61. -/
def e61_3599 : Entry := ⟨((161,410,-802),(602,-655,-214),(-670,-490,-385)),1,2,27⟩
/-- Rotation entry 3600 in the panel certificates modulo 61. -/
def e61_3600 : Entry := ⟨((-854,305,-122),(122,610,671),(-305,-610,610)),3,2,0⟩
/-- Rotation entry 3601 in the panel certificates modulo 61. -/
def e61_3601 : Entry := ⟨((-610,-671,122),(610,-610,-305),(-305,122,-854)),3,5,0⟩
/-- Rotation entry 3602 in the panel certificates modulo 61. -/
def e61_3602 : Entry := ⟨((-720,165,-540),(-360,540,645),(-435,-720,360)),0,0,19⟩
/-- Rotation entry 3603 in the panel certificates modulo 61. -/
def e61_3603 : Entry := ⟨((-490,305,-710),(655,610,-190),(410,-610,-545)),2,0,7⟩
/-- Rotation entry 3604 in the panel certificates modulo 61. -/
def e61_3604 : Entry := ⟨((-490,65,-770),(670,490,-385),(-385,770,310)),2,0,28⟩
/-- Rotation entry 3605 in the panel certificates modulo 61. -/
def e61_3605 : Entry := ⟨((-385,710,430),(10,-470,785),(-830,-335,-190)),2,0,32⟩
/-- Rotation entry 3606 in the panel certificates modulo 61. -/
def e61_3606 : Entry := ⟨((-710,-545,-190),(305,-610,610),(490,-410,-655)),2,0,38⟩
/-- Rotation entry 3607 in the panel certificates modulo 61. -/
def e61_3607 : Entry := ⟨((-865,290,70),(230,785,-410),(190,370,815)),2,0,43⟩
/-- Rotation entry 3608 in the panel certificates modulo 61. -/
def e61_3608 : Entry := ⟨((-430,-190,-785),(710,335,-470),(-385,830,10)),2,0,56⟩
/-- Rotation entry 3609 in the panel certificates modulo 61. -/
def e61_3609 : Entry := ⟨((-549,0,-732),(720,165,-540),(132,-900,-99)),0,2,14⟩
/-- Rotation entry 3610 in the panel certificates modulo 61. -/
def e61_3610 : Entry := ⟨((-840,-360,-45),(333,-720,-456),(-144,435,-792)),0,2,55⟩
/-- Rotation entry 3611 in the panel certificates modulo 61. -/
def e61_3611 : Entry := ⟨((315,-360,-780),(648,645,-36),(-564,540,-477)),0,2,58⟩
/-- Rotation entry 3612 in the panel certificates modulo 61. -/
def e61_3612 : Entry := ⟨((-370,290,-785),(538,-575,-466),(-641,-650,62)),2,2,26⟩
/-- Rotation entry 3613 in the panel certificates modulo 61. -/
def e61_3613 : Entry := ⟨((-319,-550,658),(-430,710,385),(-742,-175,-506)),2,2,47⟩
/-- Rotation entry 3614 in the panel certificates modulo 61. -/
def e61_3614 : Entry := ⟨((0,915,0),(-732,0,549),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 3615 in the panel certificates modulo 61. -/
def e61_3615 : Entry := ⟨((-785,190,-430),(-470,-335,710),(10,-830,-385)),2,0,60⟩
/-- Rotation entry 3616 in the panel certificates modulo 61. -/
def e61_3616 : Entry := ⟨((-300,-540,-675),(-216,-645,612),(837,-360,-84)),0,2,32⟩
/-- Rotation entry 3617 in the panel certificates modulo 61. -/
def e61_3617 : Entry := ⟨((-612,-645,-216),(675,-540,-300),(84,-360,837)),0,2,34⟩
/-- Rotation entry 3618 in the panel certificates modulo 61. -/
def e61_3618 : Entry := ⟨((0,-732,549),(0,-549,-732),(-915,0,0)),0,5,0⟩
/-- Rotation entry 3619 in the panel certificates modulo 61. -/
def e61_3619 : Entry := ⟨((-900,0,165),(-165,0,-900),(0,915,0)),0,0,6⟩
/-- Rotation entry 3620 in the panel certificates modulo 61. -/
def e61_3620 : Entry := ⟨((-360,-720,-435),(-645,540,-360),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 3621 in the panel certificates modulo 61. -/
def e61_3621 : Entry := ⟨((-315,-360,780),(840,45,360),(180,-840,-315)),0,0,45⟩
/-- Rotation entry 3622 in the panel certificates modulo 61. -/
def e61_3622 : Entry := ⟨((-540,300,-675),(-300,675,540),(-675,-540,300)),0,0,50⟩
/-- Rotation entry 3623 in the panel certificates modulo 61. -/
def e61_3623 : Entry := ⟨((-190,95,-890),(-10,-910,-95),(-895,-10,190)),2,0,9⟩
/-- Rotation entry 3624 in the panel certificates modulo 61. -/
def e61_3624 : Entry := ⟨((-65,-770,-490),(-490,-385,670),(-770,310,-385)),2,0,10⟩
/-- Rotation entry 3625 in the panel certificates modulo 61. -/
def e61_3625 : Entry := ⟨((-910,-10,-95),(95,-190,-890),(10,895,-190)),2,0,27⟩
/-- Rotation entry 3626 in the panel certificates modulo 61. -/
def e61_3626 : Entry := ⟨((-650,-290,575),(550,175,710),(-335,850,50)),2,0,36⟩
/-- Rotation entry 3627 in the panel certificates modulo 61. -/
def e61_3627 : Entry := ⟨((-655,-490,-410),(-610,305,610),(-190,710,-545)),2,0,39⟩
/-- Rotation entry 3628 in the panel certificates modulo 61. -/
def e61_3628 : Entry := ⟨((-290,-650,575),(175,550,710),(850,-335,50)),2,0,57⟩
/-- Rotation entry 3629 in the panel certificates modulo 61. -/
def e61_3629 : Entry := ⟨((-549,132,-720),(0,900,165),(732,99,-540)),0,4,30⟩
/-- Rotation entry 3630 in the panel certificates modulo 61. -/
def e61_3630 : Entry := ⟨((-165,0,-900),(-900,0,165),(0,-915,0)),0,0,6⟩
/-- Rotation entry 3631 in the panel certificates modulo 61. -/
def e61_3631 : Entry := ⟨((-720,-435,-360),(-540,360,645),(165,-720,540)),0,0,10⟩
/-- Rotation entry 3632 in the panel certificates modulo 61. -/
def e61_3632 : Entry := ⟨((305,-490,-710),(610,655,-190),(-610,410,-545)),2,0,30⟩
/-- Rotation entry 3633 in the panel certificates modulo 61. -/
def e61_3633 : Entry := ⟨((-564,477,-540),(-648,-36,645),(-315,-780,-360)),0,4,44⟩
/-- Rotation entry 3634 in the panel certificates modulo 61. -/
def e61_3634 : Entry := ⟨((-785,-230,410),(454,-578,545),(122,671,610)),2,1,44⟩
/-- Rotation entry 3635 in the panel certificates modulo 61. -/
def e61_3635 : Entry := ⟨((-732,0,549),(0,915,0),(549,0,732)),0,2,0⟩
/-- Rotation entry 3636 in the panel certificates modulo 61. -/
def e61_3636 : Entry := ⟨((-655,-490,-410),(-190,710,-545),(-610,305,610)),2,0,39⟩
/-- Rotation entry 3637 in the panel certificates modulo 61. -/
def e61_3637 : Entry := ⟨((-132,-549,-720),(900,0,-165),(-99,732,-540)),0,4,6⟩
/-- Rotation entry 3638 in the panel certificates modulo 61. -/
def e61_3638 : Entry := ⟨((-864,252,165),(300,675,540),(27,564,-720)),0,4,47⟩
/-- Rotation entry 3639 in the panel certificates modulo 61. -/
def e61_3639 : Entry := ⟨((252,-861,-180),(840,180,315),(-261,-252,840)),0,4,61⟩
/-- Rotation entry 3640 in the panel certificates modulo 61. -/
def e61_3640 : Entry := ⟨((-305,610,-610),(122,671,610),(-854,-122,305)),2,1,0⟩
/-- Rotation entry 3641 in the panel certificates modulo 61. -/
def e61_3641 : Entry := ⟨((-50,-710,575),(850,175,290),(335,-550,-650)),2,0,22⟩
/-- Rotation entry 3642 in the panel certificates modulo 61. -/
def e61_3642 : Entry := ⟨((165,-540,720),(720,-360,-435),(-540,-645,-360)),0,0,8⟩
/-- Rotation entry 3643 in the panel certificates modulo 61. -/
def e61_3643 : Entry := ⟨((-410,-815,-70),(785,-370,-290),(-230,190,-865)),2,0,4⟩
/-- Rotation entry 3644 in the panel certificates modulo 61. -/
def e61_3644 : Entry := ⟨((-770,310,-385),(-490,-385,670),(-65,-770,-490)),2,0,10⟩
/-- Rotation entry 3645 in the panel certificates modulo 61. -/
def e61_3645 : Entry := ⟨((-70,-910,-65),(65,-70,910),(910,-65,-70)),2,0,31⟩
/-- Rotation entry 3646 in the panel certificates modulo 61. -/
def e61_3646 : Entry := ⟨((-410,-230,785),(-70,-865,-290),(-815,190,-370)),2,0,59⟩
/-- Rotation entry 3647 in the panel certificates modulo 61. -/
def e61_3647 : Entry := ⟨((550,-710,-175),(-335,-50,-850),(-650,-575,290)),2,0,61⟩
/-- Rotation entry 3648 in the panel certificates modulo 61. -/
def e61_3648 : Entry := ⟨((-549,-132,-720),(0,900,-165),(732,-99,-540)),0,1,29⟩
/-- Rotation entry 3649 in the panel certificates modulo 61. -/
def e61_3649 : Entry := ⟨((-468,-699,-360),(780,-360,-315),(99,-468,780)),0,1,52⟩
/-- Rotation entry 3650 in the panel certificates modulo 61. -/
def e61_3650 : Entry := ⟨((-531,-192,720),(192,819,360),(720,-360,435)),0,4,9⟩
/-- Rotation entry 3651 in the panel certificates modulo 61. -/
def e61_3651 : Entry := ⟨((540,-300,-675),(-300,675,-540),(-675,-540,-300)),0,0,31⟩
/-- Rotation entry 3652 in the panel certificates modulo 61. -/
def e61_3652 : Entry := ⟨((-360,-45,-840),(-216,888,45),(-813,-216,360)),0,4,52⟩
/-- Rotation entry 3653 in the panel certificates modulo 61. -/
def e61_3653 : Entry := ⟨((-610,305,-610),(-610,-610,305),(305,-610,-610)),1,0,0⟩
/-- Rotation entry 3654 in the panel certificates modulo 61. -/
def e61_3654 : Entry := ⟨((305,610,610),(122,610,-671),(-854,305,122)),4,3,0⟩
/-- Rotation entry 3655 in the panel certificates modulo 61. -/
def e61_3655 : Entry := ⟨((65,490,-770),(-770,-385,-310),(-490,670,385)),4,0,4⟩
/-- Rotation entry 3656 in the panel certificates modulo 61. -/
def e61_3656 : Entry := ⟨((-815,-70,410),(190,-865,230),(-370,-290,-785)),4,0,24⟩
/-- Rotation entry 3657 in the panel certificates modulo 61. -/
def e61_3657 : Entry := ⟨((-470,785,-10),(-335,-190,830),(-710,-430,-385)),4,0,33⟩
/-- Rotation entry 3658 in the panel certificates modulo 61. -/
def e61_3658 : Entry := ⟨((-650,575,290),(335,-50,850),(550,710,-175)),4,0,38⟩
/-- Rotation entry 3659 in the panel certificates modulo 61. -/
def e61_3659 : Entry := ⟨((-370,190,-815),(785,-230,-410),(290,865,70)),4,0,55⟩
/-- Rotation entry 3660 in the panel certificates modulo 61. -/
def e61_3660 : Entry := ⟨((-252,675,-564),(165,-540,-720),(864,300,-27)),0,3,9⟩
/-- Rotation entry 3661 in the panel certificates modulo 61. -/
def e61_3661 : Entry := ⟨((144,840,333),(435,-360,720),(-792,-45,456)),0,3,16⟩
/-- Rotation entry 3662 in the panel certificates modulo 61. -/
def e61_3662 : Entry := ⟨((-435,-360,-720),(-792,45,456),(-144,840,-333)),0,3,18⟩
/-- Rotation entry 3663 in the panel certificates modulo 61. -/
def e61_3663 : Entry := ⟨((-549,0,732),(132,900,99),(-720,165,-540)),0,3,19⟩
/-- Rotation entry 3664 in the panel certificates modulo 61. -/
def e61_3664 : Entry := ⟨((-648,315,564),(36,-780,477),(645,360,540)),0,3,26⟩
/-- Rotation entry 3665 in the panel certificates modulo 61. -/
def e61_3665 : Entry := ⟨((-300,-540,-675),(27,-720,564),(-864,165,252)),0,3,32⟩
/-- Rotation entry 3666 in the panel certificates modulo 61. -/
def e61_3666 : Entry := ⟨((-780,315,-360),(-468,-360,699),(-99,-780,-468)),0,3,56⟩
/-- Rotation entry 3667 in the panel certificates modulo 61. -/
def e61_3667 : Entry := ⟨((-360,-315,780),(-45,-840,-360),(-840,180,-315)),0,0,38⟩
/-- Rotation entry 3668 in the panel certificates modulo 61. -/
def e61_3668 : Entry := ⟨((-175,850,-290),(-550,-335,-650),(-710,50,575)),4,0,9⟩
/-- Rotation entry 3669 in the panel certificates modulo 61. -/
def e61_3669 : Entry := ⟨((-575,50,710),(650,-335,550),(-290,-850,-175)),4,0,18⟩
/-- Rotation entry 3670 in the panel certificates modulo 61. -/
def e61_3670 : Entry := ⟨((-610,-410,-545),(610,-655,-190),(-305,-490,710)),4,0,29⟩
/-- Rotation entry 3671 in the panel certificates modulo 61. -/
def e61_3671 : Entry := ⟨((-815,-190,-370),(-410,230,785),(-70,865,-290)),4,0,36⟩
/-- Rotation entry 3672 in the panel certificates modulo 61. -/
def e61_3672 : Entry := ⟨((-865,-290,70),(-190,370,-815),(-230,785,410)),4,0,56⟩
/-- Rotation entry 3673 in the panel certificates modulo 61. -/
def e61_3673 : Entry := ⟨((-780,-315,-360),(468,-360,-699),(-99,780,-468)),0,3,43⟩
/-- Rotation entry 3674 in the panel certificates modulo 61. -/
def e61_3674 : Entry := ⟨((-305,-610,-610),(854,-305,-122),(122,610,-671)),4,3,0⟩
/-- Rotation entry 3675 in the panel certificates modulo 61. -/
def e61_3675 : Entry := ⟨((-720,540,-165),(360,645,540),(-435,-360,720)),0,0,17⟩
/-- Rotation entry 3676 in the panel certificates modulo 61. -/
def e61_3676 : Entry := ⟨((360,780,-315),(-45,360,840),(-840,315,-180)),0,0,62⟩
/-- Rotation entry 3677 in the panel certificates modulo 61. -/
def e61_3677 : Entry := ⟨((65,490,-770),(-490,670,385),(-770,-385,-310)),4,0,4⟩
/-- Rotation entry 3678 in the panel certificates modulo 61. -/
def e61_3678 : Entry := ⟨((-890,95,-190),(95,910,10),(-190,10,895)),4,0,16⟩
/-- Rotation entry 3679 in the panel certificates modulo 61. -/
def e61_3679 : Entry := ⟨((385,770,-310),(490,65,770),(-670,490,385)),4,0,22⟩
/-- Rotation entry 3680 in the panel certificates modulo 61. -/
def e61_3680 : Entry := ⟨((50,-575,-710),(850,290,-175),(-335,650,-550)),4,0,26⟩
/-- Rotation entry 3681 in the panel certificates modulo 61. -/
def e61_3681 : Entry := ⟨((360,645,-540),(315,-648,-564),(-780,36,-477)),0,5,18⟩
/-- Rotation entry 3682 in the panel certificates modulo 61. -/
def e61_3682 : Entry := ⟨((-540,675,-300),(645,612,216),(360,-84,-837)),0,5,32⟩
/-- Rotation entry 3683 in the panel certificates modulo 61. -/
def e61_3683 : Entry := ⟨((-710,305,-490),(545,610,-410),(190,-610,-655)),4,0,6⟩
/-- Rotation entry 3684 in the panel certificates modulo 61. -/
def e61_3684 : Entry := ⟨((-910,-65,70),(-70,910,-65),(65,70,910)),4,0,47⟩
/-- Rotation entry 3685 in the panel certificates modulo 61. -/
def e61_3685 : Entry := ⟨((45,456,-792),(840,-333,-144),(360,720,435)),0,5,22⟩
/-- Rotation entry 3686 in the panel certificates modulo 61. -/
def e61_3686 : Entry := ⟨((-360,840,45),(-720,-333,456),(-435,-144,-792)),0,5,43⟩
/-- Rotation entry 3687 in the panel certificates modulo 61. -/
def e61_3687 : Entry := ⟨((180,-252,-861),(840,-261,252),(315,840,-180)),0,5,52⟩
/-- Rotation entry 3688 in the panel certificates modulo 61. -/
def e61_3688 : Entry := ⟨((315,-180,-840),(840,252,261),(-180,861,-252)),0,5,56⟩
/-- Rotation entry 3689 in the panel certificates modulo 61. -/
def e61_3689 : Entry := ⟨((-70,910,-65),(-910,-65,70),(-65,-70,-910)),4,0,47⟩
/-- Rotation entry 3690 in the panel certificates modulo 61. -/
def e61_3690 : Entry := ⟨((-830,239,302),(190,-370,815),(-335,-802,-286)),4,5,56⟩
/-- Rotation entry 3691 in the panel certificates modulo 61. -/
def e61_3691 : Entry := ⟨((-540,720,-165),(-645,-360,540),(-360,-435,-720)),0,0,25⟩
/-- Rotation entry 3692 in the panel certificates modulo 61. -/
def e61_3692 : Entry := ⟨((-435,720,360),(360,-192,819),(-720,-531,192)),0,5,13⟩
/-- Rotation entry 3693 in the panel certificates modulo 61. -/
def e61_3693 : Entry := ⟨((-122,-305,-854),(671,-610,122),(610,610,-305)),1,3,0⟩
/-- Rotation entry 3694 in the panel certificates modulo 61. -/
def e61_3694 : Entry := ⟨((-710,575,50),(-175,-290,850),(-550,-650,-335)),4,0,11⟩
/-- Rotation entry 3695 in the panel certificates modulo 61. -/
def e61_3695 : Entry := ⟨((-780,-468,-99),(-315,360,780),(360,-699,468)),0,5,58⟩
/-- Rotation entry 3696 in the panel certificates modulo 61. -/
def e61_3696 : Entry := ⟨((-780,-477,-36),(315,-564,648),(360,-540,-645)),0,5,19⟩
/-- Rotation entry 3697 in the panel certificates modulo 61. -/
def e61_3697 : Entry := ⟨((-710,-385,-430),(-175,-506,742),(-550,658,319)),4,5,50⟩
/-- Rotation entry 3698 in the panel certificates modulo 61. -/
def e61_3698 : Entry := ⟨((-645,540,-360),(-360,-720,-435),(540,165,-720)),0,0,22⟩
/-- Rotation entry 3699 in the panel certificates modulo 61. -/
def e61_3699 : Entry := ⟨((-290,370,-785),(70,-815,-410),(865,190,-230)),1,0,18⟩
/-- Rotation entry 3700 in the panel certificates modulo 61. -/
def e61_3700 : Entry := ⟨((-865,-70,290),(-230,-410,-785),(190,-815,370)),1,0,46⟩
/-- Rotation entry 3701 in the panel certificates modulo 61. -/
def e61_3701 : Entry := ⟨((-175,550,-710),(850,335,50),(-290,650,575)),4,0,46⟩
/-- Rotation entry 3702 in the panel certificates modulo 61. -/
def e61_3702 : Entry := ⟨((-910,-65,70),(-65,-70,-910),(70,-910,65)),4,0,47⟩
/-- Rotation entry 3703 in the panel certificates modulo 61. -/
def e61_3703 : Entry := ⟨((-216,645,-612),(837,360,84),(300,-540,-675)),0,3,33⟩
/-- Rotation entry 3704 in the panel certificates modulo 61. -/
def e61_3704 : Entry := ⟨((-477,540,-564),(-36,645,648),(780,360,-315)),0,3,39⟩
/-- Rotation entry 3705 in the panel certificates modulo 61. -/
def e61_3705 : Entry := ⟨((-333,-720,-456),(144,435,-792),(-840,360,45)),0,3,54⟩
/-- Rotation entry 3706 in the panel certificates modulo 61. -/
def e61_3706 : Entry := ⟨((-99,-780,-468),(-468,-360,699),(-780,315,-360)),0,3,56⟩
/-- Rotation entry 3707 in the panel certificates modulo 61. -/
def e61_3707 : Entry := ⟨((180,840,-315),(483,180,756),(-756,315,408)),0,3,58⟩
/-- Rotation entry 3708 in the panel certificates modulo 61. -/
def e61_3708 : Entry := ⟨((-360,-435,720),(-45,792,456),(-840,144,-333)),0,5,26⟩
/-- Rotation entry 3709 in the panel certificates modulo 61. -/
def e61_3709 : Entry := ⟨((-610,610,-305),(-122,305,854),(-671,-610,122)),4,2,0⟩
/-- Rotation entry 3710 in the panel certificates modulo 61. -/
def e61_3710 : Entry := ⟨((-610,-610,305),(655,-410,490),(190,-545,-710)),1,0,43⟩
/-- Rotation entry 3711 in the panel certificates modulo 61. -/
def e61_3711 : Entry := ⟨((-710,-470,-335),(-385,-10,830),(-430,785,-190)),1,0,52⟩
/-- Rotation entry 3712 in the panel certificates modulo 61. -/
def e61_3712 : Entry := ⟨((-335,850,-50),(650,290,575),(550,175,-710)),1,0,62⟩
/-- Rotation entry 3713 in the panel certificates modulo 61. -/
def e61_3713 : Entry := ⟨((-864,300,-27),(165,540,720),(252,675,-564)),0,2,4⟩
/-- Rotation entry 3714 in the panel certificates modulo 61. -/
def e61_3714 : Entry := ⟨((-720,-360,435),(333,-840,-144),(456,45,792)),0,3,4⟩
/-- Rotation entry 3715 in the panel certificates modulo 61. -/
def e61_3715 : Entry := ⟨((-408,0,819),(0,-915,0),(-819,0,-408)),0,3,6⟩
/-- Rotation entry 3716 in the panel certificates modulo 61. -/
def e61_3716 : Entry := ⟨((-435,-360,-720),(144,-840,333),(792,-45,-456)),0,3,18⟩
/-- Rotation entry 3717 in the panel certificates modulo 61. -/
def e61_3717 : Entry := ⟨((-99,900,132),(-540,-165,720),(-732,0,-549)),0,3,22⟩
/-- Rotation entry 3718 in the panel certificates modulo 61. -/
def e61_3718 : Entry := ⟨((-756,180,483),(408,-315,756),(315,840,180)),0,3,46⟩
/-- Rotation entry 3719 in the panel certificates modulo 61. -/
def e61_3719 : Entry := ⟨((-900,99,132),(0,-732,549),(165,540,720)),0,5,4⟩
/-- Rotation entry 3720 in the panel certificates modulo 61. -/
def e61_3720 : Entry := ⟨((-554,-95,-722),(722,-190,-529),(-95,-890,190)),1,2,26⟩
/-- Rotation entry 3721 in the panel certificates modulo 61. -/
def e61_3721 : Entry := ⟨((-622,-655,146),(10,190,895),(-671,610,-122)),1,3,26⟩
/-- Rotation entry 3722 in the panel certificates modulo 61. -/
def e61_3722 : Entry := ⟨((-910,17,-94),(70,-494,-767),(-65,-770,490)),1,5,11⟩
/-- Rotation entry 3723 in the panel certificates modulo 61. -/
def e61_3723 : Entry := ⟨((-190,-193,-874),(865,190,-230),(230,-874,143)),1,5,18⟩
/-- Rotation entry 3724 in the panel certificates modulo 61. -/
def e61_3724 : Entry := ⟨((-910,65,-70),(70,910,-65),(-65,70,910)),1,0,50⟩
/-- Rotation entry 3725 in the panel certificates modulo 61. -/
def e61_3725 : Entry := ⟨((-190,785,-430),(830,-10,-385),(-335,-470,-710)),1,0,45⟩
/-- Rotation entry 3726 in the panel certificates modulo 61. -/
def e61_3726 : Entry := ⟨((-190,815,-370),(865,70,-290),(230,410,785)),1,0,46⟩
/-- Rotation entry 3727 in the panel certificates modulo 61. -/
def e61_3727 : Entry := ⟨((-540,360,-645),(-300,-837,-216),(-675,84,612)),0,5,11⟩
/-- Rotation entry 3728 in the panel certificates modulo 61. -/
def e61_3728 : Entry := ⟨((610,610,305),(305,-610,610),(-610,305,610)),2,0,0⟩
/-- Rotation entry 3729 in the panel certificates modulo 61. -/
def e61_3729 : Entry := ⟨((540,645,-360),(720,-360,435),(-165,540,720)),0,0,9⟩
/-- Rotation entry 3730 in the panel certificates modulo 61. -/
def e61_3730 : Entry := ⟨((-540,360,645),(-720,-435,-360),(-165,720,-540)),0,0,10⟩
/-- Rotation entry 3731 in the panel certificates modulo 61. -/
def e61_3731 : Entry := ⟨((-360,540,645),(-720,165,-540),(435,720,-360)),0,0,19⟩
/-- Rotation entry 3732 in the panel certificates modulo 61. -/
def e61_3732 : Entry := ⟨((-300,675,-540),(540,-300,-675),(675,540,300)),0,0,31⟩
/-- Rotation entry 3733 in the panel certificates modulo 61. -/
def e61_3733 : Entry := ⟨((360,780,315),(840,-315,-180),(45,-360,840)),0,0,36⟩
/-- Rotation entry 3734 in the panel certificates modulo 61. -/
def e61_3734 : Entry := ⟨((540,300,-675),(675,-540,300),(300,675,540)),0,0,47⟩
/-- Rotation entry 3735 in the panel certificates modulo 61. -/
def e61_3735 : Entry := ⟨((360,315,780),(840,-180,-315),(-45,-840,360)),0,0,60⟩
/-- Rotation entry 3736 in the panel certificates modulo 61. -/
def e61_3736 : Entry := ⟨((895,10,190),(-10,-910,95),(-190,95,890)),1,0,8⟩
/-- Rotation entry 3737 in the panel certificates modulo 61. -/
def e61_3737 : Entry := ⟨((305,-490,710),(-610,410,545),(610,655,190)),1,0,29⟩
/-- Rotation entry 3738 in the panel certificates modulo 61. -/
def e61_3738 : Entry := ⟨((305,710,-490),(610,-545,-410),(610,190,655)),1,0,30⟩
/-- Rotation entry 3739 in the panel certificates modulo 61. -/
def e61_3739 : Entry := ⟨((545,710,-190),(-610,305,-610),(410,-490,-655)),1,0,51⟩
/-- Rotation entry 3740 in the panel certificates modulo 61. -/
def e61_3740 : Entry := ⟨((165,540,720),(0,-732,549),(-900,99,132)),0,5,4⟩
/-- Rotation entry 3741 in the panel certificates modulo 61. -/
def e61_3741 : Entry := ⟨((675,612,-84),(-300,216,-837),(540,-645,-360)),0,5,5⟩
/-- Rotation entry 3742 in the panel certificates modulo 61. -/
def e61_3742 : Entry := ⟨((315,564,-648),(780,-477,-36),(360,540,645)),0,5,14⟩
/-- Rotation entry 3743 in the panel certificates modulo 61. -/
def e61_3743 : Entry := ⟨((840,333,144),(360,-720,-435),(-45,456,-792)),0,5,27⟩
/-- Rotation entry 3744 in the panel certificates modulo 61. -/
def e61_3744 : Entry := ⟨((165,-252,864),(720,564,27),(-540,675,300)),0,5,48⟩
/-- Rotation entry 3745 in the panel certificates modulo 61. -/
def e61_3745 : Entry := ⟨((840,315,-180),(315,-408,756),(-180,756,483)),0,5,59⟩
/-- Rotation entry 3746 in the panel certificates modulo 61. -/
def e61_3746 : Entry := ⟨((-315,-408,756),(-840,315,-180),(180,756,483)),0,5,62⟩
/-- Rotation entry 3747 in the panel certificates modulo 61. -/
def e61_3747 : Entry := ⟨((-550,335,650),(710,50,575),(175,850,-290)),1,0,4⟩
/-- Rotation entry 3748 in the panel certificates modulo 61. -/
def e61_3748 : Entry := ⟨((-490,770,65),(385,310,-770),(670,385,490)),1,0,24⟩
/-- Rotation entry 3749 in the panel certificates modulo 61. -/
def e61_3749 : Entry := ⟨((-10,830,-385),(785,-190,-430),(470,335,710)),1,0,38⟩
/-- Rotation entry 3750 in the panel certificates modulo 61. -/
def e61_3750 : Entry := ⟨((290,575,650),(175,-710,550),(-850,50,335)),1,0,56⟩
/-- Rotation entry 3751 in the panel certificates modulo 61. -/
def e61_3751 : Entry := ⟨((165,720,-540),(0,-549,-732),(900,-132,99)),0,5,3⟩
/-- Rotation entry 3752 in the panel certificates modulo 61. -/
def e61_3752 : Entry := ⟨((540,675,-300),(-360,-84,-837),(-645,612,216)),0,5,33⟩
/-- Rotation entry 3753 in the panel certificates modulo 61. -/
def e61_3753 : Entry := ⟨((720,564,27),(-165,252,-864),(540,-675,-300)),0,5,48⟩
/-- Rotation entry 3754 in the panel certificates modulo 61. -/
def e61_3754 : Entry := ⟨((-785,430,190),(-470,-710,-335),(-10,-385,830)),1,0,59⟩
/-- Rotation entry 3755 in the panel certificates modulo 61. -/
def e61_3755 : Entry := ⟨((850,241,238),(290,-850,-175),(-175,-238,866)),1,5,15⟩
/-- Rotation entry 3756 in the panel certificates modulo 61. -/
def e61_3756 : Entry := ⟨((175,-290,850),(550,-650,-335),(710,575,50)),1,0,2⟩
/-- Rotation entry 3757 in the panel certificates modulo 61. -/
def e61_3757 : Entry := ⟨((230,865,-190),(-785,290,370),(410,70,815)),3,0,2⟩
/-- Rotation entry 3758 in the panel certificates modulo 61. -/
def e61_3758 : Entry := ⟨((-95,890,190),(-10,190,-895),(910,95,10)),3,0,24⟩
/-- Rotation entry 3759 in the panel certificates modulo 61. -/
def e61_3759 : Entry := ⟨((-830,335,190),(10,470,-785),(385,710,430)),3,0,33⟩
/-- Rotation entry 3760 in the panel certificates modulo 61. -/
def e61_3760 : Entry := ⟨((815,370,-190),(-70,-290,-865),(-410,785,-230)),3,0,38⟩
/-- Rotation entry 3761 in the panel certificates modulo 61. -/
def e61_3761 : Entry := ⟨((-290,-70,865),(-370,-815,-190),(-785,410,-230)),3,0,51⟩
/-- Rotation entry 3762 in the panel certificates modulo 61. -/
def e61_3762 : Entry := ⟨((144,840,-333),(-792,-45,-456),(435,-360,-720)),0,2,15⟩
/-- Rotation entry 3763 in the panel certificates modulo 61. -/
def e61_3763 : Entry := ⟨((0,165,900),(549,-720,132),(732,540,-99)),0,2,29⟩
/-- Rotation entry 3764 in the panel certificates modulo 61. -/
def e61_3764 : Entry := ⟨((-45,840,-360),(-888,45,216),(216,360,813)),0,2,61⟩
/-- Rotation entry 3765 in the panel certificates modulo 61. -/
def e61_3765 : Entry := ⟨((792,435,-144),(45,-360,-840),(-456,720,-333)),0,2,62⟩
/-- Rotation entry 3766 in the panel certificates modulo 61. -/
def e61_3766 : Entry := ⟨((-360,720,435),(540,-165,720),(-645,-540,360)),0,0,27⟩
/-- Rotation entry 3767 in the panel certificates modulo 61. -/
def e61_3767 : Entry := ⟨((70,-65,910),(494,770,17),(-767,490,94)),1,2,33⟩
/-- Rotation entry 3768 in the panel certificates modulo 61. -/
def e61_3768 : Entry := ⟨((-610,305,-610),(545,710,-190),(-410,490,655)),1,0,51⟩
/-- Rotation entry 3769 in the panel certificates modulo 61. -/
def e61_3769 : Entry := ⟨((190,785,430),(-335,470,-710),(830,10,-385)),3,0,58⟩
/-- Rotation entry 3770 in the panel certificates modulo 61. -/
def e61_3770 : Entry := ⟨((-252,675,564),(864,300,27),(165,-540,720)),0,2,8⟩
/-- Rotation entry 3771 in the panel certificates modulo 61. -/
def e61_3771 : Entry := ⟨((648,645,-36),(315,-360,-780),(564,-540,477)),0,2,58⟩
/-- Rotation entry 3772 in the panel certificates modulo 61. -/
def e61_3772 : Entry := ⟨((-315,360,780),(-780,-468,-99),(-360,699,-468)),0,5,58⟩
/-- Rotation entry 3773 in the panel certificates modulo 61. -/
def e61_3773 : Entry := ⟨((385,82,826),(-830,49,382),(10,910,-95)),1,5,8⟩
/-- Rotation entry 3774 in the panel certificates modulo 61. -/
def e61_3774 : Entry := ⟨((-305,-610,610),(-854,122,-305),(-122,671,610)),3,4,0⟩
/-- Rotation entry 3775 in the panel certificates modulo 61. -/
def e61_3775 : Entry := ⟨((-888,-45,216),(-216,360,-813),(45,840,360)),0,2,38⟩
/-- Rotation entry 3776 in the panel certificates modulo 61. -/
def e61_3776 : Entry := ⟨((-610,655,-190),(-610,-410,545),(-305,-490,-710)),3,0,30⟩
/-- Rotation entry 3777 in the panel certificates modulo 61. -/
def e61_3777 : Entry := ⟨((612,645,216),(675,-540,-300),(84,-360,837)),0,2,34⟩
/-- Rotation entry 3778 in the panel certificates modulo 61. -/
def e61_3778 : Entry := ⟨((-333,144,840),(-456,-792,-45),(720,-435,360)),0,4,2⟩
/-- Rotation entry 3779 in the panel certificates modulo 61. -/
def e61_3779 : Entry := ⟨((-540,645,360),(-477,36,-780),(564,648,-315)),0,4,5⟩
/-- Rotation entry 3780 in the panel certificates modulo 61. -/
def e61_3780 : Entry := ⟨((-720,360,435),(-192,-819,360),(-531,-192,-720)),0,4,8⟩
/-- Rotation entry 3781 in the panel certificates modulo 61. -/
def e61_3781 : Entry := ⟨((-675,300,-540),(564,-27,-720),(252,864,165)),0,4,33⟩
/-- Rotation entry 3782 in the panel certificates modulo 61. -/
def e61_3782 : Entry := ⟨((333,456,-720),(-840,45,-360),(-144,792,435)),0,4,58⟩
/-- Rotation entry 3783 in the panel certificates modulo 61. -/
def e61_3783 : Entry := ⟨((-216,813,-360),(45,-360,-840),(888,216,-45)),0,4,62⟩
/-- Rotation entry 3784 in the panel certificates modulo 61. -/
def e61_3784 : Entry := ⟨((-770,-65,490),(-310,770,-385),(385,490,670)),1,0,19⟩
/-- Rotation entry 3785 in the panel certificates modulo 61. -/
def e61_3785 : Entry := ⟨((610,610,-305),(-122,-305,-854),(-671,610,-122)),1,3,0⟩
/-- Rotation entry 3786 in the panel certificates modulo 61. -/
def e61_3786 : Entry := ⟨((0,0,915),(-900,165,0),(165,900,0)),0,0,1⟩
/-- Rotation entry 3787 in the panel certificates modulo 61. -/
def e61_3787 : Entry := ⟨((575,290,650),(50,-850,335),(-710,175,550)),1,0,41⟩
/-- Rotation entry 3788 in the panel certificates modulo 61. -/
def e61_3788 : Entry := ⟨((290,865,-70),(-785,230,-410),(370,-190,-815)),3,0,41⟩
/-- Rotation entry 3789 in the panel certificates modulo 61. -/
def e61_3789 : Entry := ⟨((655,410,490),(-190,-545,710),(-610,610,305)),3,0,56⟩
/-- Rotation entry 3790 in the panel certificates modulo 61. -/
def e61_3790 : Entry := ⟨((-360,315,780),(699,-360,468),(468,780,-99)),0,3,61⟩
/-- Rotation entry 3791 in the panel certificates modulo 61. -/
def e61_3791 : Entry := ⟨((-874,190,-193),(-230,-865,190),(-143,230,874)),3,3,2⟩
/-- Rotation entry 3792 in the panel certificates modulo 61. -/
def e61_3792 : Entry := ⟨((-302,830,-239),(-815,-190,370),(-286,-335,-802)),3,3,62⟩
/-- Rotation entry 3793 in the panel certificates modulo 61. -/
def e61_3793 : Entry := ⟨((10,602,-689),(910,65,70),(-95,686,598)),3,5,34⟩
/-- Rotation entry 3794 in the panel certificates modulo 61. -/
def e61_3794 : Entry := ⟨((290,463,734),(785,190,-430),(370,-766,337)),3,5,61⟩
/-- Rotation entry 3795 in the panel certificates modulo 61. -/
def e61_3795 : Entry := ⟨((132,99,900),(-720,-540,165),(-549,732,0)),0,4,16⟩
/-- Rotation entry 3796 in the panel certificates modulo 61. -/
def e61_3796 : Entry := ⟨((-180,-483,756),(-840,-180,-315),(-315,756,408)),0,5,61⟩
/-- Rotation entry 3797 in the panel certificates modulo 61. -/
def e61_3797 : Entry := ⟨((10,95,910),(-895,190,-10),(190,890,-95)),3,0,11⟩
/-- Rotation entry 3798 in the panel certificates modulo 61. -/
def e61_3798 : Entry := ⟨((-385,310,770),(-490,-770,65),(-670,385,-490)),3,0,26⟩
/-- Rotation entry 3799 in the panel certificates modulo 61. -/
def e61_3799 : Entry := ⟨((-158,769,-470),(895,190,10),(106,-458,-785)),1,4,3⟩
/-- Rotation entry 3800 in the panel certificates modulo 61. -/
def e61_3800 : Entry := ⟨((70,865,-290),(815,-190,-370),(-410,-230,-785)),1,0,37⟩
/-- Rotation entry 3801 in the panel certificates modulo 61. -/
def e61_3801 : Entry := ⟨((-290,865,70),(-785,-230,-410),(370,190,-815)),1,0,54⟩
/-- Rotation entry 3802 in the panel certificates modulo 61. -/
def e61_3802 : Entry := ⟨((-45,792,456),(-360,-435,720),(840,-144,333)),0,5,26⟩
/-- Rotation entry 3803 in the panel certificates modulo 61. -/
def e61_3803 : Entry := ⟨((360,-780,-315),(-840,-315,-180),(-45,-360,840)),0,0,37⟩
/-- Rotation entry 3804 in the panel certificates modulo 61. -/
def e61_3804 : Entry := ⟨((550,-650,-335),(-175,290,-850),(-710,-575,-50)),1,0,2⟩
/-- Rotation entry 3805 in the panel certificates modulo 61. -/
def e61_3805 : Entry := ⟨((-650,-575,-290),(-335,-50,850),(550,-710,175)),1,0,35⟩
/-- Rotation entry 3806 in the panel certificates modulo 61. -/
def e61_3806 : Entry := ⟨((655,-410,490),(-610,-610,305),(-190,545,710)),1,0,43⟩
/-- Rotation entry 3807 in the panel certificates modulo 61. -/
def e61_3807 : Entry := ⟨((-435,-360,720),(-792,45,-456),(144,-840,-333)),0,2,17⟩
/-- Rotation entry 3808 in the panel certificates modulo 61. -/
def e61_3808 : Entry := ⟨((360,-435,-720),(-819,-360,-192),(192,-720,531)),0,2,24⟩
/-- Rotation entry 3809 in the panel certificates modulo 61. -/
def e61_3809 : Entry := ⟨((-675,-540,300),(-84,-360,-837),(612,-645,216)),0,2,50⟩
/-- Rotation entry 3810 in the panel certificates modulo 61. -/
def e61_3810 : Entry := ⟨((780,315,-360),(-99,780,468),(468,-360,699)),0,2,53⟩
/-- Rotation entry 3811 in the panel certificates modulo 61. -/
def e61_3811 : Entry := ⟨((315,180,840),(-180,-861,252),(840,-252,-261)),0,5,53⟩
/-- Rotation entry 3812 in the panel certificates modulo 61. -/
def e61_3812 : Entry := ⟨((315,-840,180),(-180,-252,-861),(-840,-261,252)),0,5,57⟩
/-- Rotation entry 3813 in the panel certificates modulo 61. -/
def e61_3813 : Entry := ⟨((854,305,122),(122,-610,671),(305,-610,-610)),1,2,0⟩
/-- Rotation entry 3814 in the panel certificates modulo 61. -/
def e61_3814 : Entry := ⟨((840,-45,-360),(315,-360,780),(-180,-840,-315)),0,0,40⟩
/-- Rotation entry 3815 in the panel certificates modulo 61. -/
def e61_3815 : Entry := ⟨((780,-315,360),(-315,180,840),(360,840,-45)),0,0,56⟩
/-- Rotation entry 3816 in the panel certificates modulo 61. -/
def e61_3816 : Entry := ⟨((710,50,575),(-550,335,650),(-175,-850,290)),1,0,4⟩
/-- Rotation entry 3817 in the panel certificates modulo 61. -/
def e61_3817 : Entry := ⟨((190,-335,-830),(-785,-470,10),(430,-710,385)),1,0,34⟩
/-- Rotation entry 3818 in the panel certificates modulo 61. -/
def e61_3818 : Entry := ⟨((785,-290,-370),(-410,-70,-815),(-230,-865,190)),3,0,2⟩
/-- Rotation entry 3819 in the panel certificates modulo 61. -/
def e61_3819 : Entry := ⟨((385,-490,670),(310,770,385),(-770,65,490)),3,0,13⟩
/-- Rotation entry 3820 in the panel certificates modulo 61. -/
def e61_3820 : Entry := ⟨((850,50,-335),(-290,575,-650),(-175,-710,-550)),3,0,43⟩
/-- Rotation entry 3821 in the panel certificates modulo 61. -/
def e61_3821 : Entry := ⟨((-385,-830,-10),(-430,190,785),(710,-335,470)),3,0,53⟩
/-- Rotation entry 3822 in the panel certificates modulo 61. -/
def e61_3822 : Entry := ⟨((0,-732,549),(165,540,720),(900,-99,-132)),0,5,4⟩
/-- Rotation entry 3823 in the panel certificates modulo 61. -/
def e61_3823 : Entry := ⟨((-540,-732,99),(-720,549,132),(-165,0,-900)),0,5,6⟩
/-- Rotation entry 3824 in the panel certificates modulo 61. -/
def e61_3824 : Entry := ⟨((-300,-837,-216),(-540,360,-645),(-675,84,612)),0,5,11⟩
/-- Rotation entry 3825 in the panel certificates modulo 61. -/
def e61_3825 : Entry := ⟨((360,-837,84),(-645,-216,612),(540,300,675)),0,5,34⟩
/-- Rotation entry 3826 in the panel certificates modulo 61. -/
def e61_3826 : Entry := ⟨((-165,-864,-252),(-720,-27,564),(-540,300,-675)),0,5,50⟩
/-- Rotation entry 3827 in the panel certificates modulo 61. -/
def e61_3827 : Entry := ⟨((-180,-861,252),(315,180,840),(-840,252,261)),0,5,53⟩
/-- Rotation entry 3828 in the panel certificates modulo 61. -/
def e61_3828 : Entry := ⟨((840,-315,180),(-315,-408,756),(-180,-756,-483)),0,5,62⟩
/-- Rotation entry 3829 in the panel certificates modulo 61. -/
def e61_3829 : Entry := ⟨((-575,-710,-50),(346,-335,778),(622,-470,-479)),1,2,13⟩
/-- Rotation entry 3830 in the panel certificates modulo 61. -/
def e61_3830 : Entry := ⟨((-298,-850,161),(-865,290,-70),(14,-175,-898)),1,2,53⟩
/-- Rotation entry 3831 in the panel certificates modulo 61. -/
def e61_3831 : Entry := ⟨((-385,-310,770),(10,847,346),(830,-154,353)),1,5,24⟩
/-- Rotation entry 3832 in the panel certificates modulo 61. -/
def e61_3832 : Entry := ⟨((65,-686,602),(-70,598,689),(-910,-95,-10)),3,5,24⟩
/-- Rotation entry 3833 in the panel certificates modulo 61. -/
def e61_3833 : Entry := ⟨((610,305,610),(610,122,-671),(305,-854,122)),3,6,0⟩
/-- Rotation entry 3834 in the panel certificates modulo 61. -/
def e61_3834 : Entry := ⟨((435,-720,-360),(720,165,540),(360,540,-645)),0,0,13⟩
/-- Rotation entry 3835 in the panel certificates modulo 61. -/
def e61_3835 : Entry := ⟨((-70,-815,410),(-865,190,230),(-290,-370,-785)),3,0,16⟩
/-- Rotation entry 3836 in the panel certificates modulo 61. -/
def e61_3836 : Entry := ⟨((490,65,-770),(-385,-770,-310),(670,-490,385)),3,0,21⟩
/-- Rotation entry 3837 in the panel certificates modulo 61. -/
def e61_3837 : Entry := ⟨((830,385,-10),(-335,710,-470),(190,-430,-785)),3,0,44⟩
/-- Rotation entry 3838 in the panel certificates modulo 61. -/
def e61_3838 : Entry := ⟨((575,-650,290),(-50,335,850),(710,550,-175)),3,0,45⟩
/-- Rotation entry 3839 in the panel certificates modulo 61. -/
def e61_3839 : Entry := ⟨((0,-549,732),(900,132,99),(165,-720,-540)),0,6,11⟩
/-- Rotation entry 3840 in the panel certificates modulo 61. -/
def e61_3840 : Entry := ⟨((315,-648,564),(-780,36,477),(360,645,540)),0,6,17⟩
/-- Rotation entry 3841 in the panel certificates modulo 61. -/
def e61_3841 : Entry := ⟨((840,144,333),(-360,435,720),(-45,-792,456)),0,6,24⟩
/-- Rotation entry 3842 in the panel certificates modulo 61. -/
def e61_3842 : Entry := ⟨((-360,-435,-720),(45,-792,456),(840,-144,-333)),0,6,25⟩
/-- Rotation entry 3843 in the panel certificates modulo 61. -/
def e61_3843 : Entry := ⟨((675,-252,-564),(-540,165,-720),(300,864,-27)),0,6,27⟩
/-- Rotation entry 3844 in the panel certificates modulo 61. -/
def e61_3844 : Entry := ⟨((-540,-300,-675),(-720,27,564),(165,-864,252)),0,6,34⟩
/-- Rotation entry 3845 in the panel certificates modulo 61. -/
def e61_3845 : Entry := ⟨((315,-780,-360),(-360,-468,699),(-780,-99,-468)),0,6,41⟩
/-- Rotation entry 3846 in the panel certificates modulo 61. -/
def e61_3846 : Entry := ⟨((165,0,-900),(-900,0,-165),(0,-915,0)),0,0,7⟩
/-- Rotation entry 3847 in the panel certificates modulo 61. -/
def e61_3847 : Entry := ⟨((-410,-610,-545),(-655,610,-190),(-490,-305,710)),3,0,6⟩
/-- Rotation entry 3848 in the panel certificates modulo 61. -/
def e61_3848 : Entry := ⟨((50,-575,710),(-335,650,550),(-850,-290,-175)),3,0,25⟩
/-- Rotation entry 3849 in the panel certificates modulo 61. -/
def e61_3849 : Entry := ⟨((850,-175,-290),(-335,-550,-650),(50,-710,575)),3,0,27⟩
/-- Rotation entry 3850 in the panel certificates modulo 61. -/
def e61_3850 : Entry := ⟨((-190,-815,-370),(230,-410,785),(865,-70,-290)),3,0,57⟩
/-- Rotation entry 3851 in the panel certificates modulo 61. -/
def e61_3851 : Entry := ⟨((435,-720,360),(-720,-531,-192),(-360,192,819)),0,6,14⟩
/-- Rotation entry 3852 in the panel certificates modulo 61. -/
def e61_3852 : Entry := ⟨((-315,-780,-360),(-360,468,-699),(780,-99,-468)),0,6,44⟩
/-- Rotation entry 3853 in the panel certificates modulo 61. -/
def e61_3853 : Entry := ⟨((-575,50,-710),(290,850,-175),(650,-335,-550)),3,0,17⟩
/-- Rotation entry 3854 in the panel certificates modulo 61. -/
def e61_3854 : Entry := ⟨((645,360,-540),(-648,315,-564),(36,-780,-477)),0,2,25⟩
/-- Rotation entry 3855 in the panel certificates modulo 61. -/
def e61_3855 : Entry := ⟨((-99,-900,-132),(-732,0,549),(540,-165,720)),0,2,27⟩
/-- Rotation entry 3856 in the panel certificates modulo 61. -/
def e61_3856 : Entry := ⟨((675,-540,-300),(612,645,216),(-84,360,-837)),0,2,34⟩
/-- Rotation entry 3857 in the panel certificates modulo 61. -/
def e61_3857 : Entry := ⟨((27,-720,-564),(-864,165,-252),(300,540,-675)),0,2,48⟩
/-- Rotation entry 3858 in the panel certificates modulo 61. -/
def e61_3858 : Entry := ⟨((-385,-710,-430),(-506,-175,742),(658,-550,319)),3,2,33⟩
/-- Rotation entry 3859 in the panel certificates modulo 61. -/
def e61_3859 : Entry := ⟨((770,385,-310),(65,490,770),(490,-670,385)),3,0,5⟩
/-- Rotation entry 3860 in the panel certificates modulo 61. -/
def e61_3860 : Entry := ⟨((840,-315,-180),(360,780,315),(-45,360,-840)),0,0,36⟩
/-- Rotation entry 3861 in the panel certificates modulo 61. -/
def e61_3861 : Entry := ⟨((910,-70,-65),(-65,-910,70),(-70,-65,-910)),3,0,48⟩
/-- Rotation entry 3862 in the panel certificates modulo 61. -/
def e61_3862 : Entry := ⟨((305,-710,-490),(610,545,-410),(-610,190,-655)),3,0,29⟩
/-- Rotation entry 3863 in the panel certificates modulo 61. -/
def e61_3863 : Entry := ⟨((333,-840,144),(720,360,435),(456,45,-792)),0,2,5⟩
/-- Rotation entry 3864 in the panel certificates modulo 61. -/
def e61_3864 : Entry := ⟨((-468,-780,-99),(360,-315,780),(-699,360,468)),0,2,35⟩
/-- Rotation entry 3865 in the panel certificates modulo 61. -/
def e61_3865 : Entry := ⟨((-180,315,-840),(252,840,261),(861,-180,-252)),0,2,41⟩
/-- Rotation entry 3866 in the panel certificates modulo 61. -/
def e61_3866 : Entry := ⟨((840,-360,45),(-333,-720,456),(-144,-435,-792)),0,2,44⟩
/-- Rotation entry 3867 in the panel certificates modulo 61. -/
def e61_3867 : Entry := ⟨((239,-830,302),(-370,190,815),(-802,-335,-286)),3,2,41⟩
/-- Rotation entry 3868 in the panel certificates modulo 61. -/
def e61_3868 : Entry := ⟨((610,-610,305),(305,610,610),(610,305,-610)),4,0,0⟩
/-- Rotation entry 3869 in the panel certificates modulo 61. -/
def e61_3869 : Entry := ⟨((-531,-720,192),(720,-435,360),(192,-360,-819)),0,2,2⟩
/-- Rotation entry 3870 in the panel certificates modulo 61. -/
def e61_3870 : Entry := ⟨((575,-710,50),(-290,-175,850),(-650,-550,-335)),3,0,19⟩
/-- Rotation entry 3871 in the panel certificates modulo 61. -/
def e61_3871 : Entry := ⟨((710,-470,335),(430,785,190),(385,-10,-830)),3,0,39⟩
/-- Rotation entry 3872 in the panel certificates modulo 61. -/
def e61_3872 : Entry := ⟨((-65,-910,70),(-70,-65,-910),(-910,70,65)),3,0,48⟩
/-- Rotation entry 3873 in the panel certificates modulo 61. -/
def e61_3873 : Entry := ⟨((840,180,-315),(180,483,756),(315,-756,408)),0,6,35⟩
/-- Rotation entry 3874 in the panel certificates modulo 61. -/
def e61_3874 : Entry := ⟨((370,-290,-785),(-815,70,-410),(190,865,-230)),1,0,25⟩
/-- Rotation entry 3875 in the panel certificates modulo 61. -/
def e61_3875 : Entry := ⟨((815,-190,-370),(70,865,-290),(410,230,785)),1,0,37⟩
/-- Rotation entry 3876 in the panel certificates modulo 61. -/
def e61_3876 : Entry := ⟨((50,-850,335),(575,290,650),(710,-175,-550)),1,0,41⟩
/-- Rotation entry 3877 in the panel certificates modulo 61. -/
def e61_3877 : Entry := ⟨((-435,-360,720),(792,-45,456),(144,-840,-333)),0,2,17⟩
/-- Rotation entry 3878 in the panel certificates modulo 61. -/
def e61_3878 : Entry := ⟨((-780,-99,-468),(-360,-468,699),(315,-780,-360)),0,6,41⟩
/-- Rotation entry 3879 in the panel certificates modulo 61. -/
def e61_3879 : Entry := ⟨((645,-216,-612),(360,837,84),(-540,300,-675)),0,6,50⟩
/-- Rotation entry 3880 in the panel certificates modulo 61. -/
def e61_3880 : Entry := ⟨((-720,-333,-456),(435,144,-792),(360,-840,45)),0,6,53⟩
/-- Rotation entry 3881 in the panel certificates modulo 61. -/
def e61_3881 : Entry := ⟨((540,-477,-564),(645,-36,648),(360,780,-315)),0,6,62⟩
/-- Rotation entry 3882 in the panel certificates modulo 61. -/
def e61_3882 : Entry := ⟨((65,-910,-70),(910,70,-65),(70,-65,910)),1,0,33⟩
/-- Rotation entry 3883 in the panel certificates modulo 61. -/
def e61_3883 : Entry := ⟨((385,-830,10),(430,190,-785),(710,335,470)),1,0,42⟩
/-- Rotation entry 3884 in the panel certificates modulo 61. -/
def e61_3884 : Entry := ⟨((850,-335,-50),(290,650,575),(175,550,-710)),1,0,39⟩
/-- Rotation entry 3885 in the panel certificates modulo 61. -/
def e61_3885 : Entry := ⟨((-470,-710,-335),(-785,430,190),(10,385,-830)),1,0,59⟩
/-- Rotation entry 3886 in the panel certificates modulo 61. -/
def e61_3886 : Entry := ⟨((549,-720,132),(0,165,900),(-732,-540,99)),0,2,29⟩
/-- Rotation entry 3887 in the panel certificates modulo 61. -/
def e61_3887 : Entry := ⟨((-84,-360,-837),(675,540,-300),(-612,645,-216)),0,2,50⟩
/-- Rotation entry 3888 in the panel certificates modulo 61. -/
def e61_3888 : Entry := ⟨((-675,-612,84),(-540,645,360),(-300,216,-837)),0,5,5⟩
/-- Rotation entry 3889 in the panel certificates modulo 61. -/
def e61_3889 : Entry := ⟨((300,-864,-27),(-675,-252,564),(-540,-165,-720)),0,5,21⟩
/-- Rotation entry 3890 in the panel certificates modulo 61. -/
def e61_3890 : Entry := ⟨((540,-720,165),(-300,-27,864),(675,564,252)),0,5,25⟩
/-- Rotation entry 3891 in the panel certificates modulo 61. -/
def e61_3891 : Entry := ⟨((-315,-180,-840),(-840,252,261),(-180,-861,252)),0,5,53⟩
/-- Rotation entry 3892 in the panel certificates modulo 61. -/
def e61_3892 : Entry := ⟨((900,-99,132),(165,540,-720),(0,-732,-549)),0,6,5⟩
/-- Rotation entry 3893 in the panel certificates modulo 61. -/
def e61_3893 : Entry := ⟨((-435,-720,360),(360,192,819),(720,-531,-192)),0,6,19⟩
/-- Rotation entry 3894 in the panel certificates modulo 61. -/
def e61_3894 : Entry := ⟨((-360,-720,435),(-840,333,-144),(45,456,792)),0,6,21⟩
/-- Rotation entry 3895 in the panel certificates modulo 61. -/
def e61_3895 : Entry := ⟨((-360,-435,-720),(-840,144,333),(-45,792,-456)),0,6,25⟩
/-- Rotation entry 3896 in the panel certificates modulo 61. -/
def e61_3896 : Entry := ⟨((0,-408,819),(-915,0,0),(0,-819,-408)),0,6,29⟩
/-- Rotation entry 3897 in the panel certificates modulo 61. -/
def e61_3897 : Entry := ⟨((180,-756,483),(-315,408,756),(840,315,180)),0,6,37⟩
/-- Rotation entry 3898 in the panel certificates modulo 61. -/
def e61_3898 : Entry := ⟨((17,-910,-94),(-494,70,-767),(-770,-65,490)),1,2,19⟩
/-- Rotation entry 3899 in the panel certificates modulo 61. -/
def e61_3899 : Entry := ⟨((-193,-190,-874),(190,865,-230),(-874,230,143)),1,2,25⟩
/-- Rotation entry 3900 in the panel certificates modulo 61. -/
def e61_3900 : Entry := ⟨((-95,-554,-722),(-190,722,-529),(-890,-95,190)),1,5,17⟩
/-- Rotation entry 3901 in the panel certificates modulo 61. -/
def e61_3901 : Entry := ⟨((305,-34,-862),(610,655,190),(610,-638,241)),1,5,29⟩
/-- Rotation entry 3902 in the panel certificates modulo 61. -/
def e61_3902 : Entry := ⟨((-655,-622,146),(190,10,895),(610,-671,-122)),1,6,17⟩
/-- Rotation entry 3903 in the panel certificates modulo 61. -/
def e61_3903 : Entry := ⟨((785,-190,-430),(-10,830,-385),(-470,-335,-710)),1,0,38⟩
/-- Rotation entry 3904 in the panel certificates modulo 61. -/
def e61_3904 : Entry := ⟨((95,-910,-10),(890,95,-190),(-190,-10,-895)),1,0,17⟩
/-- Rotation entry 3905 in the panel certificates modulo 61. -/
def e61_3905 : Entry := ⟨((360,-540,-645),(-837,-300,-216),(84,-675,612)),0,2,19⟩
/-- Rotation entry 3906 in the panel certificates modulo 61. -/
def e61_3906 : Entry := ⟨((-610,-610,305),(-610,305,-610),(-305,610,610)),1,0,0⟩
/-- Rotation entry 3907 in the panel certificates modulo 61. -/
def e61_3907 : Entry := ⟨((-815,70,-410),(370,-290,-785),(-190,-865,230)),1,0,25⟩
/-- Rotation entry 3908 in the panel certificates modulo 61. -/
def e61_3908 : Entry := ⟨((305,-610,-610),(490,655,-410),(710,-190,545)),1,0,36⟩
/-- Rotation entry 3909 in the panel certificates modulo 61. -/
def e61_3909 : Entry := ⟨((850,-335,-50),(290,650,575),(-175,-550,710)),1,0,39⟩
/-- Rotation entry 3910 in the panel certificates modulo 61. -/
def e61_3910 : Entry := ⟨((-645,-36,-648),(-360,780,315),(-540,-477,564)),0,5,37⟩
/-- Rotation entry 3911 in the panel certificates modulo 61. -/
def e61_3911 : Entry := ⟨((-815,70,-410),(-370,290,785),(-190,-865,230)),1,0,25⟩
/-- Rotation entry 3912 in the panel certificates modulo 61. -/
def e61_3912 : Entry := ⟨((-315,-360,-780),(360,699,-468),(780,-468,-99)),0,5,51⟩
/-- Rotation entry 3913 in the panel certificates modulo 61. -/
def e61_3913 : Entry := ⟨((-575,-50,-710),(650,335,-550),(290,-850,-175)),1,0,15⟩
/-- Rotation entry 3914 in the panel certificates modulo 61. -/
def e61_3914 : Entry := ⟨((0,-732,549),(-165,540,720),(900,99,132)),0,5,9⟩
/-- Rotation entry 3915 in the panel certificates modulo 61. -/
def e61_3915 : Entry := ⟨((315,-756,-408),(180,483,-756),(840,180,315)),0,5,61⟩
/-- Rotation entry 3916 in the panel certificates modulo 61. -/
def e61_3916 : Entry := ⟨((-230,-410,-785),(-865,-70,290),(-190,815,-370)),1,0,46⟩
/-- Rotation entry 3917 in the panel certificates modulo 61. -/
def e61_3917 : Entry := ⟨((-10,-910,-95),(-895,-10,190),(190,-95,890)),2,0,9⟩
/-- Rotation entry 3918 in the panel certificates modulo 61. -/
def e61_3918 : Entry := ⟨((10,190,-895),(910,-95,-10),(-95,-890,-190)),2,0,25⟩
/-- Rotation entry 3919 in the panel certificates modulo 61. -/
def e61_3919 : Entry := ⟨((95,-190,-890),(-910,-10,-95),(-10,-895,190)),2,0,27⟩
/-- Rotation entry 3920 in the panel certificates modulo 61. -/
def e61_3920 : Entry := ⟨((-290,-575,650),(-175,710,550),(-850,50,-335)),2,0,42⟩
/-- Rotation entry 3921 in the panel certificates modulo 61. -/
def e61_3921 : Entry := ⟨((-710,-470,335),(-385,-10,-830),(430,-785,-190)),2,0,46⟩
/-- Rotation entry 3922 in the panel certificates modulo 61. -/
def e61_3922 : Entry := ⟨((-468,-360,-699),(99,780,-468),(-780,315,360)),0,2,42⟩
/-- Rotation entry 3923 in the panel certificates modulo 61. -/
def e61_3923 : Entry := ⟨((45,-840,360),(216,360,813),(888,-45,-216)),0,2,61⟩
/-- Rotation entry 3924 in the panel certificates modulo 61. -/
def e61_3924 : Entry := ⟨((-671,-610,122),(-610,610,-305),(122,-305,-854)),4,2,0⟩
/-- Rotation entry 3925 in the panel certificates modulo 61. -/
def e61_3925 : Entry := ⟨((65,-490,-770),(490,670,-385),(770,-385,310)),2,0,8⟩
/-- Rotation entry 3926 in the panel certificates modulo 61. -/
def e61_3926 : Entry := ⟨((290,-865,70),(785,230,-410),(370,190,815)),2,0,44⟩
/-- Rotation entry 3927 in the panel certificates modulo 61. -/
def e61_3927 : Entry := ⟨((-545,-710,-190),(-610,305,610),(-410,490,-655)),2,0,45⟩
/-- Rotation entry 3928 in the panel certificates modulo 61. -/
def e61_3928 : Entry := ⟨((0,-549,-732),(165,720,-540),(-900,132,-99)),0,5,3⟩
/-- Rotation entry 3929 in the panel certificates modulo 61. -/
def e61_3929 : Entry := ⟨((-360,315,-780),(645,648,-36),(540,-564,-477)),0,5,35⟩
/-- Rotation entry 3930 in the panel certificates modulo 61. -/
def e61_3930 : Entry := ⟨((-360,-840,-45),(-720,333,-456),(435,-144,-792)),0,5,42⟩
/-- Rotation entry 3931 in the panel certificates modulo 61. -/
def e61_3931 : Entry := ⟨((290,-370,-785),(-575,538,-466),(-650,-641,62)),2,5,17⟩
/-- Rotation entry 3932 in the panel certificates modulo 61. -/
def e61_3932 : Entry := ⟨((-550,-319,658),(710,-430,385),(-175,-742,-506)),2,5,48⟩
/-- Rotation entry 3933 in the panel certificates modulo 61. -/
def e61_3933 : Entry := ⟨((-850,50,-335),(-175,710,550),(-290,-575,650)),2,0,42⟩
/-- Rotation entry 3934 in the panel certificates modulo 61. -/
def e61_3934 : Entry := ⟨((-645,-612,-216),(-540,675,-300),(-360,84,837)),0,5,32⟩
/-- Rotation entry 3935 in the panel certificates modulo 61. -/
def e61_3935 : Entry := ⟨((-540,-300,-675),(-645,-216,612),(-360,837,-84)),0,5,34⟩
/-- Rotation entry 3936 in the panel certificates modulo 61. -/
def e61_3936 : Entry := ⟨((-545,610,-410),(710,305,-490),(-190,-610,-655)),1,0,7⟩
/-- Rotation entry 3937 in the panel certificates modulo 61. -/
def e61_3937 : Entry := ⟨((410,161,-802),(-655,602,-214),(-490,-670,-385)),1,5,9⟩
/-- Rotation entry 3938 in the panel certificates modulo 61. -/
def e61_3938 : Entry := ⟨((-770,-65,-490),(-385,-490,670),(310,-770,-385)),2,0,20⟩
/-- Rotation entry 3939 in the panel certificates modulo 61. -/
def e61_3939 : Entry := ⟨((132,-549,-720),(900,0,165),(99,732,-540)),0,1,7⟩
/-- Rotation entry 3940 in the panel certificates modulo 61. -/
def e61_3940 : Entry := ⟨((-132,-549,720),(99,-732,-540),(-900,0,-165)),0,4,7⟩
/-- Rotation entry 3941 in the panel certificates modulo 61. -/
def e61_3941 : Entry := ⟨((-861,252,-180),(180,840,315),(-252,-261,840)),0,1,40⟩
/-- Rotation entry 3942 in the panel certificates modulo 61. -/
def e61_3942 : Entry := ⟨((252,-864,165),(675,300,540),(564,27,-720)),0,1,48⟩
/-- Rotation entry 3943 in the panel certificates modulo 61. -/
def e61_3943 : Entry := ⟨((-710,-50,575),(175,850,290),(-550,335,-650)),2,0,5⟩
/-- Rotation entry 3944 in the panel certificates modulo 61. -/
def e61_3944 : Entry := ⟨((386,-598,-575),(-598,239,-650),(-575,-650,290)),2,4,40⟩
/-- Rotation entry 3945 in the panel certificates modulo 61. -/
def e61_3945 : Entry := ⟨((-230,-410,785),(-865,-70,-290),(190,-815,-370)),2,0,52⟩
/-- Rotation entry 3946 in the panel certificates modulo 61. -/
def e61_3946 : Entry := ⟨((132,-549,720),(-99,-732,-540),(-900,0,165)),0,1,6⟩
/-- Rotation entry 3947 in the panel certificates modulo 61. -/
def e61_3947 : Entry := ⟨((-192,-531,720),(819,192,360),(-360,720,435)),0,1,27⟩
/-- Rotation entry 3948 in the panel certificates modulo 61. -/
def e61_3948 : Entry := ⟨((-699,-468,-360),(-360,780,-315),(-468,99,780)),0,4,59⟩
/-- Rotation entry 3949 in the panel certificates modulo 61. -/
def e61_3949 : Entry := ⟨((-645,-360,540),(-540,720,-165),(360,435,720)),0,0,25⟩
/-- Rotation entry 3950 in the panel certificates modulo 61. -/
def e61_3950 : Entry := ⟨((-10,470,785),(-385,710,-430),(830,335,-190)),1,0,48⟩
/-- Rotation entry 3951 in the panel certificates modulo 61. -/
def e61_3951 : Entry := ⟨((785,-10,470),(-430,-385,710),(190,-830,-335)),1,0,49⟩
/-- Rotation entry 3952 in the panel certificates modulo 61. -/
def e61_3952 : Entry := ⟨((-190,230,865),(-370,785,-290),(815,410,70)),2,0,21⟩
/-- Rotation entry 3953 in the panel certificates modulo 61. -/
def e61_3953 : Entry := ⟨((850,175,290),(-50,-710,575),(-335,550,650)),2,0,22⟩
/-- Rotation entry 3954 in the panel certificates modulo 61. -/
def e61_3954 : Entry := ⟨((65,-70,910),(-70,-910,-65),(-910,65,70)),2,0,31⟩
/-- Rotation entry 3955 in the panel certificates modulo 61. -/
def e61_3955 : Entry := ⟨((785,470,10),(430,-710,-385),(190,-335,830)),2,0,47⟩
/-- Rotation entry 3956 in the panel certificates modulo 61. -/
def e61_3956 : Entry := ⟨((-65,910,-70),(910,70,65),(-70,65,910)),2,0,49⟩
/-- Rotation entry 3957 in the panel certificates modulo 61. -/
def e61_3957 : Entry := ⟨((165,540,720),(-864,300,-27),(-252,-675,564)),0,2,4⟩
/-- Rotation entry 3958 in the panel certificates modulo 61. -/
def e61_3958 : Entry := ⟨((720,360,435),(333,-840,144),(-456,-45,792)),0,2,5⟩
/-- Rotation entry 3959 in the panel certificates modulo 61. -/
def e61_3959 : Entry := ⟨((645,540,360),(612,-675,-84),(-216,-300,837)),0,2,28⟩
/-- Rotation entry 3960 in the panel certificates modulo 61. -/
def e61_3960 : Entry := ⟨((-675,-252,564),(300,-864,-27),(540,165,720)),0,5,21⟩
/-- Rotation entry 3961 in the panel certificates modulo 61. -/
def e61_3961 : Entry := ⟨((479,710,322),(770,-490,-65),(122,305,-854)),2,2,15⟩
/-- Rotation entry 3962 in the panel certificates modulo 61. -/
def e61_3962 : Entry := ⟨((710,479,322),(-490,770,-65),(305,122,-854)),2,5,23⟩
/-- Rotation entry 3963 in the panel certificates modulo 61. -/
def e61_3963 : Entry := ⟨((305,610,-610),(-610,-305,-610),(610,-610,-305)),3,0,0⟩
/-- Rotation entry 3964 in the panel certificates modulo 61. -/
def e61_3964 : Entry := ⟨((720,-360,-435),(165,-540,720),(540,645,360)),0,0,8⟩
/-- Rotation entry 3965 in the panel certificates modulo 61. -/
def e61_3965 : Entry := ⟨((840,-180,-315),(360,315,780),(45,840,-360)),0,0,60⟩
/-- Rotation entry 3966 in the panel certificates modulo 61. -/
def e61_3966 : Entry := ⟨((490,-710,305),(-655,-190,610),(-410,-545,-610)),2,0,1⟩
/-- Rotation entry 3967 in the panel certificates modulo 61. -/
def e61_3967 : Entry := ⟨((-290,-785,-370),(865,-230,-190),(-70,410,-815)),2,0,19⟩
/-- Rotation entry 3968 in the panel certificates modulo 61. -/
def e61_3968 : Entry := ⟨((10,190,-895),(910,-95,-10),(95,890,190)),2,0,25⟩
/-- Rotation entry 3969 in the panel certificates modulo 61. -/
def e61_3969 : Entry := ⟨((0,549,-732),(900,-132,-99),(-165,-720,-540)),0,6,2⟩
/-- Rotation entry 3970 in the panel certificates modulo 61. -/
def e61_3970 : Entry := ⟨((165,-252,-864),(720,564,-27),(540,-675,300)),0,6,32⟩
/-- Rotation entry 3971 in the panel certificates modulo 61. -/
def e61_3971 : Entry := ⟨((-310,-385,-770),(-385,-670,490),(770,-490,-65)),2,0,15⟩
/-- Rotation entry 3972 in the panel certificates modulo 61. -/
def e61_3972 : Entry := ⟨((335,470,-710),(830,-10,385),(-190,785,430)),2,0,51⟩
/-- Rotation entry 3973 in the panel certificates modulo 61. -/
def e61_3973 : Entry := ⟨((-70,-865,-290),(-410,-230,785),(815,-190,370)),2,0,59⟩
/-- Rotation entry 3974 in the panel certificates modulo 61. -/
def e61_3974 : Entry := ⟨((-550,-335,-650),(-175,850,-290),(710,-50,-575)),4,0,9⟩
/-- Rotation entry 3975 in the panel certificates modulo 61. -/
def e61_3975 : Entry := ⟨((895,-190,-10),(190,890,95),(10,95,-910)),4,0,10⟩
/-- Rotation entry 3976 in the panel certificates modulo 61. -/
def e61_3976 : Entry := ⟨((655,-190,-610),(490,710,305),(-410,545,-610)),4,0,12⟩
/-- Rotation entry 3977 in the panel certificates modulo 61. -/
def e61_3977 : Entry := ⟨((670,-385,-490),(385,-310,770),(490,770,65)),4,0,25⟩
/-- Rotation entry 3978 in the panel certificates modulo 61. -/
def e61_3978 : Entry := ⟨((815,-410,70),(-370,-785,-290),(190,230,-865)),4,0,27⟩
/-- Rotation entry 3979 in the panel certificates modulo 61. -/
def e61_3979 : Entry := ⟨((-190,-335,-830),(430,710,-385),(-785,470,-10)),4,0,31⟩
/-- Rotation entry 3980 in the panel certificates modulo 61. -/
def e61_3980 : Entry := ⟨((-385,430,-710),(830,190,-335),(-10,-785,-470)),4,0,34⟩
/-- Rotation entry 3981 in the panel certificates modulo 61. -/
def e61_3981 : Entry := ⟨((-290,-70,-865),(370,815,-190),(-785,410,230)),4,0,45⟩
/-- Rotation entry 3982 in the panel certificates modulo 61. -/
def e61_3982 : Entry := ⟨((-710,-550,-175),(50,-335,850),(575,-650,-290)),4,0,51⟩
/-- Rotation entry 3983 in the panel certificates modulo 61. -/
def e61_3983 : Entry := ⟨((-305,-610,-610),(-490,-410,655),(-710,545,-190)),4,0,61⟩
/-- Rotation entry 3984 in the panel certificates modulo 61. -/
def e61_3984 : Entry := ⟨((-540,99,-732),(165,900,0),(-720,132,549)),0,6,1⟩
/-- Rotation entry 3985 in the panel certificates modulo 61. -/
def e61_3985 : Entry := ⟨((435,-360,-720),(360,819,-192),(-720,192,-531)),0,6,15⟩
/-- Rotation entry 3986 in the panel certificates modulo 61. -/
def e61_3986 : Entry := ⟨((675,-564,252),(540,720,165),(300,-27,-864)),0,6,23⟩
/-- Rotation entry 3987 in the panel certificates modulo 61. -/
def e61_3987 : Entry := ⟨((435,-792,-144),(360,45,840),(-720,-456,333)),0,6,52⟩
/-- Rotation entry 3988 in the panel certificates modulo 61. -/
def e61_3988 : Entry := ⟨((190,-895,-10),(95,10,910),(-890,-190,95)),4,0,19⟩
/-- Rotation entry 3989 in the panel certificates modulo 61. -/
def e61_3989 : Entry := ⟨((-370,-815,190),(-785,410,230),(-290,-70,-865)),4,0,45⟩
/-- Rotation entry 3990 in the panel certificates modulo 61. -/
def e61_3990 : Entry := ⟨((360,-780,315),(-645,-36,648),(-540,-477,-564)),0,6,59⟩
/-- Rotation entry 3991 in the panel certificates modulo 61. -/
def e61_3991 : Entry := ⟨((50,-913,34),(335,50,850),(850,34,-337)),2,6,61⟩
/-- Rotation entry 3992 in the panel certificates modulo 61. -/
def e61_3992 : Entry := ⟨((-610,-671,-122),(-305,122,854),(610,-610,305)),4,6,0⟩
/-- Rotation entry 3993 in the panel certificates modulo 61. -/
def e61_3993 : Entry := ⟨((900,-99,132),(-165,-540,720),(0,-732,-549)),0,6,5⟩
/-- Rotation entry 3994 in the panel certificates modulo 61. -/
def e61_3994 : Entry := ⟨((545,-190,-710),(610,610,305),(410,-655,490)),2,0,54⟩
/-- Rotation entry 3995 in the panel certificates modulo 61. -/
def e61_3995 : Entry := ⟨((710,335,-470),(385,-830,-10),(-430,-190,-785)),2,0,56⟩
/-- Rotation entry 3996 in the panel certificates modulo 61. -/
def e61_3996 : Entry := ⟨((0,408,-819),(-915,0,0),(0,-819,-408)),0,6,29⟩
/-- Rotation entry 3997 in the panel certificates modulo 61. -/
def e61_3997 : Entry := ⟨((540,-675,-300),(645,612,-216),(360,-84,837)),0,6,48⟩
/-- Rotation entry 3998 in the panel certificates modulo 61. -/
def e61_3998 : Entry := ⟨((-10,-895,190),(-910,-10,-95),(95,-190,-890)),2,0,27⟩
/-- Rotation entry 3999 in the panel certificates modulo 61. -/
def e61_3999 : Entry := ⟨((190,193,-874),(865,190,230),(-230,874,143)),2,6,17⟩
/-- Rotation entry 4000 in the panel certificates modulo 61. -/
def e61_4000 : Entry := ⟨((-305,-854,122),(-610,305,610),(610,-122,671)),2,6,0⟩
/-- Rotation entry 4001 in the panel certificates modulo 61. -/
def e61_4001 : Entry := ⟨((360,435,-720),(540,-720,-165),(645,360,540)),0,0,26⟩
/-- Rotation entry 4002 in the panel certificates modulo 61. -/
def e61_4002 : Entry := ⟨((-360,720,-435),(-540,165,720),(645,540,360)),0,0,28⟩
/-- Rotation entry 4003 in the panel certificates modulo 61. -/
def e61_4003 : Entry := ⟨((-785,-290,-370),(-230,865,-190),(410,-70,-815)),2,0,11⟩
/-- Rotation entry 4004 in the panel certificates modulo 61. -/
def e61_4004 : Entry := ⟨((-710,490,305),(-190,-655,610),(-545,-410,-610)),2,0,12⟩
/-- Rotation entry 4005 in the panel certificates modulo 61. -/
def e61_4005 : Entry := ⟨((549,0,-732),(-132,900,-99),(-720,-165,-540)),0,3,13⟩
/-- Rotation entry 4006 in the panel certificates modulo 61. -/
def e61_4006 : Entry := ⟨((-675,540,300),(564,720,-27),(-252,165,-864)),0,3,34⟩
/-- Rotation entry 4007 in the panel certificates modulo 61. -/
def e61_4007 : Entry := ⟨((-410,-545,-610),(655,190,-610),(-490,710,-305)),2,0,1⟩
/-- Rotation entry 4008 in the panel certificates modulo 61. -/
def e61_4008 : Entry := ⟨((-865,-70,-290),(-230,-410,785),(-190,815,370)),2,0,52⟩
/-- Rotation entry 4009 in the panel certificates modulo 61. -/
def e61_4009 : Entry := ⟨((545,-410,-610),(710,490,305),(-190,655,-610)),3,0,1⟩
/-- Rotation entry 4010 in the panel certificates modulo 61. -/
def e61_4010 : Entry := ⟨((-410,815,70),(-785,-370,-290),(230,190,-865)),3,0,9⟩
/-- Rotation entry 4011 in the panel certificates modulo 61. -/
def e61_4011 : Entry := ⟨((-385,670,-490),(-310,385,770),(770,490,65)),3,0,18⟩
/-- Rotation entry 4012 in the panel certificates modulo 61. -/
def e61_4012 : Entry := ⟨((-335,-550,-650),(850,-175,-290),(-50,710,-575)),3,0,27⟩
/-- Rotation entry 4013 in the panel certificates modulo 61. -/
def e61_4013 : Entry := ⟨((-610,-305,-610),(-410,-490,655),(545,-710,-190)),3,0,40⟩
/-- Rotation entry 4014 in the panel certificates modulo 61. -/
def e61_4014 : Entry := ⟨((305,610,-610),(710,190,545),(-490,655,410)),3,0,59⟩
/-- Rotation entry 4015 in the panel certificates modulo 61. -/
def e61_4015 : Entry := ⟨((99,-540,-732),(900,165,0),(132,-720,549)),0,3,12⟩
/-- Rotation entry 4016 in the panel certificates modulo 61. -/
def e61_4016 : Entry := ⟨((-564,675,252),(720,540,165),(-27,300,-864)),0,3,15⟩
/-- Rotation entry 4017 in the panel certificates modulo 61. -/
def e61_4017 : Entry := ⟨((-315,360,-780),(564,-540,-477),(648,645,36)),0,3,40⟩
/-- Rotation entry 4018 in the panel certificates modulo 61. -/
def e61_4018 : Entry := ⟨((-792,435,-144),(45,360,840),(-456,-720,333)),0,3,59⟩
/-- Rotation entry 4019 in the panel certificates modulo 61. -/
def e61_4019 : Entry := ⟨((-815,-370,190),(410,-785,230),(-70,-290,-865)),3,0,38⟩
/-- Rotation entry 4020 in the panel certificates modulo 61. -/
def e61_4020 : Entry := ⟨((-913,50,34),(50,335,850),(34,850,-337)),2,3,40⟩
/-- Rotation entry 4021 in the panel certificates modulo 61. -/
def e61_4021 : Entry := ⟨((-895,190,-10),(10,95,910),(-190,-890,95)),3,0,11⟩
/-- Rotation entry 4022 in the panel certificates modulo 61. -/
def e61_4022 : Entry := ⟨((430,-385,-710),(190,830,-335),(-785,-10,-470)),3,0,32⟩
/-- Rotation entry 4023 in the panel certificates modulo 61. -/
def e61_4023 : Entry := ⟨((410,-70,-815),(230,-865,190),(785,290,370)),2,0,11⟩
/-- Rotation entry 4024 in the panel certificates modulo 61. -/
def e61_4024 : Entry := ⟨((335,710,-470),(-830,385,-10),(-190,-430,-785)),2,0,41⟩
/-- Rotation entry 4025 in the panel certificates modulo 61. -/
def e61_4025 : Entry := ⟨((-190,545,-710),(610,610,305),(-655,410,490)),2,0,53⟩
/-- Rotation entry 4026 in the panel certificates modulo 61. -/
def e61_4026 : Entry := ⟨((408,0,-819),(0,-915,0),(-819,0,-408)),0,3,6⟩
/-- Rotation entry 4027 in the panel certificates modulo 61. -/
def e61_4027 : Entry := ⟨((-675,540,-300),(612,645,-216),(-84,360,837)),0,3,47⟩
/-- Rotation entry 4028 in the panel certificates modulo 61. -/
def e61_4028 : Entry := ⟨((430,-710,-385),(785,470,10),(-190,335,-830)),2,0,47⟩
/-- Rotation entry 4029 in the panel certificates modulo 61. -/
def e61_4029 : Entry := ⟨((193,190,-874),(190,865,230),(874,-230,143)),2,3,26⟩
/-- Rotation entry 4030 in the panel certificates modulo 61. -/
def e61_4030 : Entry := ⟨((-70,815,-410),(-290,370,785),(-865,-190,-230)),2,0,17⟩
/-- Rotation entry 4031 in the panel certificates modulo 61. -/
def e61_4031 : Entry := ⟨((165,-900,0),(720,132,549),(540,99,-732)),0,6,12⟩
/-- Rotation entry 4032 in the panel certificates modulo 61. -/
def e61_4032 : Entry := ⟨((-540,165,-720),(-675,252,564),(-300,-864,27)),0,6,27⟩
/-- Rotation entry 4033 in the panel certificates modulo 61. -/
def e61_4033 : Entry := ⟨((430,623,-514),(-710,14,-577),(385,-670,-490)),4,6,17⟩
/-- Rotation entry 4034 in the panel certificates modulo 61. -/
def e61_4034 : Entry := ⟨((99,540,-732),(132,720,549),(-900,165,0)),0,3,1⟩
/-- Rotation entry 4035 in the panel certificates modulo 61. -/
def e61_4035 : Entry := ⟨((-252,165,-864),(564,720,-27),(-675,540,300)),0,3,34⟩
/-- Rotation entry 4036 in the panel certificates modulo 61. -/
def e61_4036 : Entry := ⟨((-686,65,-602),(-95,-910,10),(-598,70,689)),3,3,15⟩
/-- Rotation entry 4037 in the panel certificates modulo 61. -/
def e61_4037 : Entry := ⟨((-50,-335,850),(-575,-650,-290),(710,-550,-175)),1,0,58⟩
/-- Rotation entry 4038 in the panel certificates modulo 61. -/
def e61_4038 : Entry := ⟨((190,-890,-95),(-895,-190,-10),(10,-95,910)),1,0,3⟩
/-- Rotation entry 4039 in the panel certificates modulo 61. -/
def e61_4039 : Entry := ⟨((575,50,710),(-290,850,175),(650,335,-550)),1,0,15⟩
/-- Rotation entry 4040 in the panel certificates modulo 61. -/
def e61_4040 : Entry := ⟨((290,-370,785),(70,-815,-410),(865,190,-230)),1,0,18⟩
/-- Rotation entry 4041 in the panel certificates modulo 61. -/
def e61_4041 : Entry := ⟨((650,-335,550),(-575,50,710),(290,850,175)),4,0,18⟩
/-- Rotation entry 4042 in the panel certificates modulo 61. -/
def e61_4042 : Entry := ⟨((335,-50,850),(-650,575,290),(-550,-710,175)),4,0,38⟩
/-- Rotation entry 4043 in the panel certificates modulo 61. -/
def e61_4043 : Entry := ⟨((900,0,165),(132,-549,-720),(-99,-732,540)),0,1,7⟩
/-- Rotation entry 4044 in the panel certificates modulo 61. -/
def e61_4044 : Entry := ⟨((-99,-132,900),(-540,-720,-165),(732,-549,0)),0,1,23⟩
/-- Rotation entry 4045 in the panel certificates modulo 61. -/
def e61_4045 : Entry := ⟨((-144,-840,333),(-792,-45,-456),(435,-360,-720)),0,2,15⟩
/-- Rotation entry 4046 in the panel certificates modulo 61. -/
def e61_4046 : Entry := ⟨((564,540,477),(315,360,-780),(648,-645,-36)),0,2,45⟩
/-- Rotation entry 4047 in the panel certificates modulo 61. -/
def e61_4047 : Entry := ⟨((671,-610,122),(-122,-305,-854),(-610,-610,305)),1,3,0⟩
/-- Rotation entry 4048 in the panel certificates modulo 61. -/
def e61_4048 : Entry := ⟨((190,-785,430),(335,470,710),(830,-10,-385)),1,0,45⟩
/-- Rotation entry 4049 in the panel certificates modulo 61. -/
def e61_4049 : Entry := ⟨((545,-410,610),(-710,-490,305),(190,-655,-610)),4,0,1⟩
/-- Rotation entry 4050 in the panel certificates modulo 61. -/
def e61_4050 : Entry := ⟨((-310,-770,385),(-770,65,-490),(385,-490,-670)),4,0,14⟩
/-- Rotation entry 4051 in the panel certificates modulo 61. -/
def e61_4051 : Entry := ⟨((785,190,430),(10,830,-385),(470,-335,-710)),4,0,35⟩
/-- Rotation entry 4052 in the panel certificates modulo 61. -/
def e61_4052 : Entry := ⟨((610,-610,305),(-410,-655,-490),(-545,-190,710)),4,0,41⟩
/-- Rotation entry 4053 in the panel certificates modulo 61. -/
def e61_4053 : Entry := ⟨((850,335,50),(-175,550,-710),(290,-650,-575)),4,0,46⟩
/-- Rotation entry 4054 in the panel certificates modulo 61. -/
def e61_4054 : Entry := ⟨((290,-575,-650),(-175,-710,550),(850,50,335)),4,0,53⟩
/-- Rotation entry 4055 in the panel certificates modulo 61. -/
def e61_4055 : Entry := ⟨((785,430,190),(-470,710,335),(10,-385,830)),4,0,62⟩
/-- Rotation entry 4056 in the panel certificates modulo 61. -/
def e61_4056 : Entry := ⟨((621,-672,0),(-672,-621,0),(0,0,915)),0,1,1⟩
/-- Rotation entry 4057 in the panel certificates modulo 61. -/
def e61_4057 : Entry := ⟨((900,0,165),(-132,549,720),(-99,-732,540)),0,1,7⟩
/-- Rotation entry 4058 in the panel certificates modulo 61. -/
def e61_4058 : Entry := ⟨((549,732,0),(-132,99,900),(720,-540,165)),0,1,17⟩
/-- Rotation entry 4059 in the panel certificates modulo 61. -/
def e61_4059 : Entry := ⟨((720,-540,-165),(549,732,0),(-132,99,-900)),0,1,18⟩
/-- Rotation entry 4060 in the panel certificates modulo 61. -/
def e61_4060 : Entry := ⟨((216,-612,645),(-837,84,360),(-300,-675,-540)),0,1,47⟩
/-- Rotation entry 4061 in the panel certificates modulo 61. -/
def e61_4061 : Entry := ⟨((300,-675,-540),(-27,564,-720),(864,252,165)),0,1,50⟩
/-- Rotation entry 4062 in the panel certificates modulo 61. -/
def e61_4062 : Entry := ⟨((477,-564,540),(36,648,645),(780,315,-360)),0,1,53⟩
/-- Rotation entry 4063 in the panel certificates modulo 61. -/
def e61_4063 : Entry := ⟨((900,-165,0),(99,540,732),(132,720,-549)),0,2,1⟩
/-- Rotation entry 4064 in the panel certificates modulo 61. -/
def e61_4064 : Entry := ⟨((540,-360,645),(477,780,36),(564,-315,-648)),0,2,11⟩
/-- Rotation entry 4065 in the panel certificates modulo 61. -/
def e61_4065 : Entry := ⟨((864,165,252),(-300,540,675),(-27,-720,564)),0,2,33⟩
/-- Rotation entry 4066 in the panel certificates modulo 61. -/
def e61_4066 : Entry := ⟨((192,360,819),(-720,-435,360),(531,-720,192)),0,3,11⟩
/-- Rotation entry 4067 in the panel certificates modulo 61. -/
def e61_4067 : Entry := ⟨((483,-180,756),(-180,840,315),(-756,-315,408)),0,3,45⟩
/-- Rotation entry 4068 in the panel certificates modulo 61. -/
def e61_4068 : Entry := ⟨((540,99,732),(-165,900,0),(-720,-132,549)),0,5,12⟩
/-- Rotation entry 4069 in the panel certificates modulo 61. -/
def e61_4069 : Entry := ⟨((315,-648,-564),(360,645,-540),(780,-36,477)),0,5,18⟩
/-- Rotation entry 4070 in the panel certificates modulo 61. -/
def e61_4070 : Entry := ⟨((315,-564,648),(-780,-477,-36),(-360,540,645)),0,5,19⟩
/-- Rotation entry 4071 in the panel certificates modulo 61. -/
def e61_4071 : Entry := ⟨((-360,-813,216),(-45,-216,-888),(840,-360,45)),0,5,44⟩
/-- Rotation entry 4072 in the panel certificates modulo 61. -/
def e61_4072 : Entry := ⟨((-45,-888,216),(360,-216,-813),(840,45,360)),0,5,45⟩
/-- Rotation entry 4073 in the panel certificates modulo 61. -/
def e61_4073 : Entry := ⟨((165,-864,-252),(-720,27,-564),(-540,-300,675)),0,5,47⟩
/-- Rotation entry 4074 in the panel certificates modulo 61. -/
def e61_4074 : Entry := ⟨((900,132,99),(0,549,-732),(-165,720,540)),0,6,11⟩
/-- Rotation entry 4075 in the panel certificates modulo 61. -/
def e61_4075 : Entry := ⟨((-360,-540,645),(-315,-564,-648),(780,-477,36)),0,6,13⟩
/-- Rotation entry 4076 in the panel certificates modulo 61. -/
def e61_4076 : Entry := ⟨((720,-531,-192),(-360,-192,-819),(435,720,-360)),0,6,19⟩
/-- Rotation entry 4077 in the panel certificates modulo 61. -/
def e61_4077 : Entry := ⟨((360,-837,-84),(-540,-300,675),(645,216,612)),0,6,47⟩
/-- Rotation entry 4078 in the panel certificates modulo 61. -/
def e61_4078 : Entry := ⟨((-38,-545,-734),(209,710,-538),(890,-190,95)),1,2,14⟩
/-- Rotation entry 4079 in the panel certificates modulo 61. -/
def e61_4079 : Entry := ⟨((734,95,-538),(-38,-890,-209),(545,-190,710)),1,2,44⟩
/-- Rotation entry 4080 in the panel certificates modulo 61. -/
def e61_4080 : Entry := ⟨((10,-689,-602),(-910,-70,65),(95,-598,686)),1,5,33⟩
/-- Rotation entry 4081 in the panel certificates modulo 61. -/
def e61_4081 : Entry := ⟨((734,430,337),(-290,785,-370),(463,-190,-766)),4,2,13⟩
/-- Rotation entry 4082 in the panel certificates modulo 61. -/
def e61_4082 : Entry := ⟨((910,65,-70),(-94,490,-767),(-17,770,494)),4,2,47⟩
/-- Rotation entry 4083 in the panel certificates modulo 61. -/
def e61_4083 : Entry := ⟨((770,-122,-479),(-490,-305,-710),(65,-854,322)),4,6,7⟩
/-- Rotation entry 4084 in the panel certificates modulo 61. -/
def e61_4084 : Entry := ⟨((144,-333,840),(-792,-456,-45),(-435,720,360)),0,1,13⟩
/-- Rotation entry 4085 in the panel certificates modulo 61. -/
def e61_4085 : Entry := ⟨((854,-305,-122),(-305,-610,-610),(-122,-610,671)),4,3,0⟩
/-- Rotation entry 4086 in the panel certificates modulo 61. -/
def e61_4086 : Entry := ⟨((910,70,-65),(65,-910,-70),(70,-65,910)),1,0,33⟩
/-- Rotation entry 4087 in the panel certificates modulo 61. -/
def e61_4087 : Entry := ⟨((-216,-645,612),(-837,360,84),(-300,-540,-675)),0,2,32⟩
/-- Rotation entry 4088 in the panel certificates modulo 61. -/
def e61_4088 : Entry := ⟨((-890,190,-95),(95,-10,-910),(190,895,10)),1,0,14⟩
/-- Rotation entry 4089 in the panel certificates modulo 61. -/
def e61_4089 : Entry := ⟨((-610,-190,-655),(610,-545,-410),(-305,-710,490)),1,0,30⟩
/-- Rotation entry 4090 in the panel certificates modulo 61. -/
def e61_4090 : Entry := ⟨((-335,-50,850),(-650,-575,-290),(-550,710,-175)),1,0,35⟩
/-- Rotation entry 4091 in the panel certificates modulo 61. -/
def e61_4091 : Entry := ⟨((-710,175,550),(575,290,650),(-50,850,-335)),1,0,41⟩
/-- Rotation entry 4092 in the panel certificates modulo 61. -/
def e61_4092 : Entry := ⟨((-710,575,50),(550,650,335),(175,290,-850)),4,0,11⟩
/-- Rotation entry 4093 in the panel certificates modulo 61. -/
def e61_4093 : Entry := ⟨((-10,190,895),(95,-890,190),(-910,-95,10)),4,0,23⟩
/-- Rotation entry 4094 in the panel certificates modulo 61. -/
def e61_4094 : Entry := ⟨((10,830,-385),(785,190,430),(-470,335,710)),4,0,35⟩
/-- Rotation entry 4095 in the panel certificates modulo 61. -/
def e61_4095 : Entry := ⟨((-545,-190,710),(410,655,490),(-610,610,-305)),4,0,41⟩
/-- Rotation entry 4096 in the panel certificates modulo 61. -/
def e61_4096 : Entry := ⟨((-837,-84,-360),(300,-675,-540),(216,612,-645)),0,4,50⟩
/-- Rotation entry 4097 in the panel certificates modulo 61. -/
def e61_4097 : Entry := ⟨((-815,-374,-182),(410,-655,-490),(70,-518,751)),1,5,44⟩
/-- Rotation entry 4098 in the panel certificates modulo 61. -/
def e61_4098 : Entry := ⟨((-545,-410,610),(710,-490,305),(190,655,610)),1,0,12⟩
/-- Rotation entry 4099 in the panel certificates modulo 61. -/
def e61_4099 : Entry := ⟨((-830,-335,190),(385,-710,430),(-10,470,785)),1,0,48⟩
/-- Rotation entry 4100 in the panel certificates modulo 61. -/
def e61_4100 : Entry := ⟨((-813,-360,216),(-216,-45,-888),(-360,840,45)),0,2,43⟩
/-- Rotation entry 4101 in the panel certificates modulo 61. -/
def e61_4101 : Entry := ⟨((-165,900,0),(540,99,732),(720,132,-549)),0,5,12⟩
/-- Rotation entry 4102 in the panel certificates modulo 61. -/
def e61_4102 : Entry := ⟨((0,-915,0),(549,0,-732),(-732,0,-549)),0,3,0⟩
/-- Rotation entry 4103 in the panel certificates modulo 61. -/
def e61_4103 : Entry := ⟨((-710,-470,-335),(430,-785,190),(385,10,-830)),1,0,52⟩
/-- Rotation entry 4104 in the panel certificates modulo 61. -/
def e61_4104 : Entry := ⟨((-815,370,190),(410,785,230),(70,-290,865)),1,0,61⟩
/-- Rotation entry 4105 in the panel certificates modulo 61. -/
def e61_4105 : Entry := ⟨((-648,645,36),(564,540,477),(315,360,-780)),0,2,45⟩
/-- Rotation entry 4106 in the panel certificates modulo 61. -/
def e61_4106 : Entry := ⟨((-360,-780,-315),(645,-36,-648),(-540,477,-564)),0,5,36⟩
/-- Rotation entry 4107 in the panel certificates modulo 61. -/
def e61_4107 : Entry := ⟨((65,-910,-70),(910,70,-65),(-70,65,-910)),1,0,33⟩
/-- Rotation entry 4108 in the panel certificates modulo 61. -/
def e61_4108 : Entry := ⟨((-410,-815,70),(230,-190,-865),(-785,370,-290)),1,0,5⟩
/-- Rotation entry 4109 in the panel certificates modulo 61. -/
def e61_4109 : Entry := ⟨((-910,-10,95),(10,895,190),(-95,190,-890)),1,0,28⟩
/-- Rotation entry 4110 in the panel certificates modulo 61. -/
def e61_4110 : Entry := ⟨((-888,-45,216),(-216,360,-813),(-45,-840,-360)),0,2,38⟩
/-- Rotation entry 4111 in the panel certificates modulo 61. -/
def e61_4111 : Entry := ⟨((158,-895,-106),(-769,-190,458),(-470,10,-785)),1,2,47⟩
/-- Rotation entry 4112 in the panel certificates modulo 61. -/
def e61_4112 : Entry := ⟨((-710,430,385),(335,-190,830),(-470,-785,10)),1,0,32⟩
/-- Rotation entry 4113 in the panel certificates modulo 61. -/
def e61_4113 : Entry := ⟨((-785,-470,-10),(-190,335,-830),(430,-710,-385)),2,0,47⟩
/-- Rotation entry 4114 in the panel certificates modulo 61. -/
def e61_4114 : Entry := ⟨((-864,-252,165),(-300,675,-540),(27,-564,-720)),0,1,31⟩
/-- Rotation entry 4115 in the panel certificates modulo 61. -/
def e61_4115 : Entry := ⟨((-792,144,435),(456,333,720),(-45,840,-360)),0,1,61⟩
/-- Rotation entry 4116 in the panel certificates modulo 61. -/
def e61_4116 : Entry := ⟨((-864,27,300),(252,564,675),(-165,720,-540)),0,4,10⟩
/-- Rotation entry 4117 in the panel certificates modulo 61. -/
def e61_4117 : Entry := ⟨((-720,360,-435),(192,819,360),(531,192,-720)),0,4,9⟩
/-- Rotation entry 4118 in the panel certificates modulo 61. -/
def e61_4118 : Entry := ⟨((-333,-720,456),(840,-360,45),(144,435,792)),0,2,44⟩
/-- Rotation entry 4119 in the panel certificates modulo 61. -/
def e61_4119 : Entry := ⟨((-45,-360,-840),(888,-216,45),(-216,-813,360)),0,1,59⟩
/-- Rotation entry 4120 in the panel certificates modulo 61. -/
def e61_4120 : Entry := ⟨((-650,550,-335),(-290,175,850),(-575,-710,-50)),1,0,13⟩
/-- Rotation entry 4121 in the panel certificates modulo 61. -/
def e61_4121 : Entry := ⟨((-385,-670,-490),(770,-490,65),(310,385,-770)),1,0,16⟩
/-- Rotation entry 4122 in the panel certificates modulo 61. -/
def e61_4122 : Entry := ⟨((-10,-190,-895),(910,-95,10),(95,890,-190)),1,0,26⟩
/-- Rotation entry 4123 in the panel certificates modulo 61. -/
def e61_4123 : Entry := ⟨((-785,190,430),(470,335,710),(-10,830,-385)),1,0,38⟩
/-- Rotation entry 4124 in the panel certificates modulo 61. -/
def e61_4124 : Entry := ⟨((-564,-315,-648),(-540,-360,645),(-477,780,36)),0,3,2⟩
/-- Rotation entry 4125 in the panel certificates modulo 61. -/
def e61_4125 : Entry := ⟨((144,-435,-792),(840,360,-45),(-333,720,-456)),0,3,41⟩
/-- Rotation entry 4126 in the panel certificates modulo 61. -/
def e61_4126 : Entry := ⟨((-360,540,645),(780,477,36),(-315,564,-648)),0,5,19⟩
/-- Rotation entry 4127 in the panel certificates modulo 61. -/
def e61_4127 : Entry := ⟨((-850,-290,175),(238,-175,866),(-241,850,238)),4,3,26⟩
/-- Rotation entry 4128 in the panel certificates modulo 61. -/
def e61_4128 : Entry := ⟨((-890,95,-190),(95,-554,-722),(-190,-722,529)),4,5,16⟩
/-- Rotation entry 4129 in the panel certificates modulo 61. -/
def e61_4129 : Entry := ⟨((-456,720,333),(792,435,144),(-45,360,-840)),0,3,36⟩
/-- Rotation entry 4130 in the panel certificates modulo 61. -/
def e61_4130 : Entry := ⟨((-780,-360,315),(477,-540,564),(36,-645,-648)),0,3,39⟩
/-- Rotation entry 4131 in the panel certificates modulo 61. -/
def e61_4131 : Entry := ⟨((-780,-99,468),(-360,-468,-699),(-315,780,-360)),0,5,55⟩
/-- Rotation entry 4132 in the panel certificates modulo 61. -/
def e61_4132 : Entry := ⟨((-238,175,-866),(-241,850,238),(-850,-290,175)),4,3,26⟩
/-- Rotation entry 4133 in the panel certificates modulo 61. -/
def e61_4133 : Entry := ⟨((-470,710,335),(785,430,190),(10,-385,830)),4,0,62⟩
/-- Rotation entry 4134 in the panel certificates modulo 61. -/
def e61_4134 : Entry := ⟨((-300,540,675),(216,-645,612),(-837,-360,-84)),0,3,33⟩
/-- Rotation entry 4135 in the panel certificates modulo 61. -/
def e61_4135 : Entry := ⟨((-540,720,165),(732,549,0),(-99,132,-900)),0,4,26⟩
/-- Rotation entry 4136 in the panel certificates modulo 61. -/
def e61_4136 : Entry := ⟨((-477,-564,540),(36,-648,-645),(-780,315,-360)),0,4,56⟩
/-- Rotation entry 4137 in the panel certificates modulo 61. -/
def e61_4137 : Entry := ⟨((-840,45,-360),(333,456,-720),(144,-792,-435)),0,4,58⟩
/-- Rotation entry 4138 in the panel certificates modulo 61. -/
def e61_4138 : Entry := ⟨((-865,-290,70),(298,-850,161),(14,175,898)),4,3,56⟩
/-- Rotation entry 4139 in the panel certificates modulo 61. -/
def e61_4139 : Entry := ⟨((540,360,645),(-564,-315,648),(-477,780,-36)),0,2,3⟩
/-- Rotation entry 4140 in the panel certificates modulo 61. -/
def e61_4140 : Entry := ⟨((612,675,-84),(216,-300,-837),(-645,540,-360)),0,2,22⟩
/-- Rotation entry 4141 in the panel certificates modulo 61. -/
def e61_4141 : Entry := ⟨((300,540,-675),(864,-165,252),(-27,720,564)),0,2,48⟩
/-- Rotation entry 4142 in the panel certificates modulo 61. -/
def e61_4142 : Entry := ⟨((-261,840,252),(-252,180,-861),(-840,-315,180)),0,2,59⟩
/-- Rotation entry 4143 in the panel certificates modulo 61. -/
def e61_4143 : Entry := ⟨((50,575,710),(850,-290,175),(335,650,-550)),1,0,23⟩
/-- Rotation entry 4144 in the panel certificates modulo 61. -/
def e61_4144 : Entry := ⟨((-370,290,785),(-815,70,-410),(190,865,-230)),1,0,25⟩
/-- Rotation entry 4145 in the panel certificates modulo 61. -/
def e61_4145 : Entry := ⟨((-50,335,850),(575,-650,290),(-710,-550,175)),3,0,45⟩
/-- Rotation entry 4146 in the panel certificates modulo 61. -/
def e61_4146 : Entry := ⟨((-132,-99,900),(-720,-540,-165),(-549,732,0)),0,4,15⟩
/-- Rotation entry 4147 in the panel certificates modulo 61. -/
def e61_4147 : Entry := ⟨((0,900,165),(549,-132,720),(-732,-99,540)),0,4,30⟩
/-- Rotation entry 4148 in the panel certificates modulo 61. -/
def e61_4148 : Entry := ⟨((-840,-144,333),(-45,-792,-456),(-360,435,-720)),0,5,23⟩
/-- Rotation entry 4149 in the panel certificates modulo 61. -/
def e61_4149 : Entry := ⟨((286,650,577),(550,335,-650),(673,-550,286)),3,3,8⟩
/-- Rotation entry 4150 in the panel certificates modulo 61. -/
def e61_4150 : Entry := ⟨((-122,770,-479),(-305,-490,-710),(-854,65,322)),3,3,30⟩
/-- Rotation entry 4151 in the panel certificates modulo 61. -/
def e61_4151 : Entry := ⟨((216,360,813),(45,-840,360),(-888,45,216)),0,2,61⟩
/-- Rotation entry 4152 in the panel certificates modulo 61. -/
def e61_4152 : Entry := ⟨((-456,720,-333),(-792,-435,144),(45,-360,-840)),0,2,62⟩
/-- Rotation entry 4153 in the panel certificates modulo 61. -/
def e61_4153 : Entry := ⟨((732,549,0),(99,-132,900),(-540,720,165)),0,4,26⟩
/-- Rotation entry 4154 in the panel certificates modulo 61. -/
def e61_4154 : Entry := ⟨((-770,-310,385),(65,-770,-490),(-490,385,-670)),3,0,3⟩
/-- Rotation entry 4155 in the panel certificates modulo 61. -/
def e61_4155 : Entry := ⟨((-410,545,610),(-490,-710,305),(-655,190,-610)),3,0,12⟩
/-- Rotation entry 4156 in the panel certificates modulo 61. -/
def e61_4156 : Entry := ⟨((335,850,50),(550,-175,-710),(-650,290,-575)),3,0,37⟩
/-- Rotation entry 4157 in the panel certificates modulo 61. -/
def e61_4157 : Entry := ⟨((430,785,190),(710,-470,335),(-385,10,830)),3,0,39⟩
/-- Rotation entry 4158 in the panel certificates modulo 61. -/
def e61_4158 : Entry := ⟨((-290,575,-650),(850,50,-335),(175,710,550)),3,0,43⟩
/-- Rotation entry 4159 in the panel certificates modulo 61. -/
def e61_4159 : Entry := ⟨((-610,610,305),(-655,-410,-490),(-190,-545,710)),3,0,56⟩
/-- Rotation entry 4160 in the panel certificates modulo 61. -/
def e61_4160 : Entry := ⟨((99,540,732),(900,-165,0),(-132,-720,549)),0,2,1⟩
/-- Rotation entry 4161 in the panel certificates modulo 61. -/
def e61_4161 : Entry := ⟨((477,780,36),(540,-360,645),(-564,315,648)),0,2,11⟩
/-- Rotation entry 4162 in the panel certificates modulo 61. -/
def e61_4162 : Entry := ⟨((-648,315,-564),(645,360,-540),(-36,780,477)),0,2,25⟩
/-- Rotation entry 4163 in the panel certificates modulo 61. -/
def e61_4163 : Entry := ⟨((-864,165,-252),(27,-720,-564),(-300,-540,675)),0,2,48⟩
/-- Rotation entry 4164 in the panel certificates modulo 61. -/
def e61_4164 : Entry := ⟨((-540,-360,645),(-564,-315,-648),(-477,780,36)),0,3,2⟩
/-- Rotation entry 4165 in the panel certificates modulo 61. -/
def e61_4165 : Entry := ⟨((-531,720,-192),(-192,-360,-819),(720,435,-360)),0,3,11⟩
/-- Rotation entry 4166 in the panel certificates modulo 61. -/
def e61_4166 : Entry := ⟨((132,900,99),(549,0,-732),(720,-165,540)),0,3,19⟩
/-- Rotation entry 4167 in the panel certificates modulo 61. -/
def e61_4167 : Entry := ⟨((-837,360,-84),(-300,-540,675),(216,645,612)),0,3,48⟩
/-- Rotation entry 4168 in the panel certificates modulo 61. -/
def e61_4168 : Entry := ⟨((252,165,864),(675,540,-300),(-564,720,27)),0,3,50⟩
/-- Rotation entry 4169 in the panel certificates modulo 61. -/
def e61_4169 : Entry := ⟨((-672,621,0),(-621,-672,0),(0,0,915)),0,4,12⟩
/-- Rotation entry 4170 in the panel certificates modulo 61. -/
def e61_4170 : Entry := ⟨((-540,720,-165),(732,549,0),(99,-132,-900)),0,4,25⟩
/-- Rotation entry 4171 in the panel certificates modulo 61. -/
def e61_4171 : Entry := ⟨((-612,216,645),(84,-837,360),(-675,-300,-540)),0,4,48⟩
/-- Rotation entry 4172 in the panel certificates modulo 61. -/
def e61_4172 : Entry := ⟨((-564,477,540),(648,36,645),(-315,-780,360)),0,4,54⟩
/-- Rotation entry 4173 in the panel certificates modulo 61. -/
def e61_4173 : Entry := ⟨((540,564,477),(360,315,-780),(-645,648,-36)),0,5,38⟩
/-- Rotation entry 4174 in the panel certificates modulo 61. -/
def e61_4174 : Entry := ⟨((360,192,819),(-435,-720,360),(-720,531,192)),0,6,19⟩
/-- Rotation entry 4175 in the panel certificates modulo 61. -/
def e61_4175 : Entry := ⟨((-180,483,756),(840,-180,315),(-315,-756,408)),0,6,38⟩
/-- Rotation entry 4176 in the panel certificates modulo 61. -/
def e61_4176 : Entry := ⟨((-545,-38,-734),(710,209,-538),(-190,890,95)),1,5,3⟩
/-- Rotation entry 4177 in the panel certificates modulo 61. -/
def e61_4177 : Entry := ⟨((95,734,-538),(-890,-38,-209),(-190,545,710)),1,5,43⟩
/-- Rotation entry 4178 in the panel certificates modulo 61. -/
def e61_4178 : Entry := ⟨((430,734,337),(785,-290,-370),(-190,463,-766)),3,5,2⟩
/-- Rotation entry 4179 in the panel certificates modulo 61. -/
def e61_4179 : Entry := ⟨((65,910,-70),(490,-94,-767),(770,-17,494)),3,5,48⟩
/-- Rotation entry 4180 in the panel certificates modulo 61. -/
def e61_4180 : Entry := ⟨((-645,-216,612),(360,-837,84),(-540,-300,-675)),0,5,34⟩
/-- Rotation entry 4181 in the panel certificates modulo 61. -/
def e61_4181 : Entry := ⟨((-785,-470,10),(190,-335,-830),(-430,710,-385)),1,0,34⟩
/-- Rotation entry 4182 in the panel certificates modulo 61. -/
def e61_4182 : Entry := ⟨((-410,-545,610),(-490,710,305),(655,190,610)),1,0,1⟩
/-- Rotation entry 4183 in the panel certificates modulo 61. -/
def e61_4183 : Entry := ⟨((-335,-830,190),(-710,385,430),(470,-10,785)),1,0,47⟩
/-- Rotation entry 4184 in the panel certificates modulo 61. -/
def e61_4184 : Entry := ⟨((-374,-815,-182),(-655,410,-490),(-518,70,751)),1,2,43⟩
/-- Rotation entry 4185 in the panel certificates modulo 61. -/
def e61_4185 : Entry := ⟨((-190,-610,-655),(-545,610,-410),(-710,-305,490)),1,0,7⟩
/-- Rotation entry 4186 in the panel certificates modulo 61. -/
def e61_4186 : Entry := ⟨((65,-770,-490),(-770,-310,385),(490,-385,670)),3,0,3⟩
/-- Rotation entry 4187 in the panel certificates modulo 61. -/
def e61_4187 : Entry := ⟨((575,-710,50),(650,550,335),(290,175,-850)),3,0,19⟩
/-- Rotation entry 4188 in the panel certificates modulo 61. -/
def e61_4188 : Entry := ⟨((-190,-545,710),(655,410,490),(610,-610,-305)),3,0,56⟩
/-- Rotation entry 4189 in the panel certificates modulo 61. -/
def e61_4189 : Entry := ⟨((830,10,-385),(190,785,430),(335,-470,710)),3,0,58⟩
/-- Rotation entry 4190 in the panel certificates modulo 61. -/
def e61_4190 : Entry := ⟨((-792,-456,45),(-144,333,840),(435,-720,360)),0,1,14⟩
/-- Rotation entry 4191 in the panel certificates modulo 61. -/
def e61_4191 : Entry := ⟨((720,-540,165),(549,732,0),(132,-99,-900)),0,1,17⟩
/-- Rotation entry 4192 in the panel certificates modulo 61. -/
def e61_4192 : Entry := ⟨((-540,-720,165),(-732,549,0),(99,132,900)),0,1,24⟩
/-- Rotation entry 4193 in the panel certificates modulo 61. -/
def e61_4193 : Entry := ⟨((-192,-531,-720),(-819,-192,360),(360,-720,435)),0,1,28⟩
/-- Rotation entry 4194 in the panel certificates modulo 61. -/
def e61_4194 : Entry := ⟨((-84,-837,-360),(-675,300,-540),(612,216,-645)),0,1,33⟩
/-- Rotation entry 4195 in the panel certificates modulo 61. -/
def e61_4195 : Entry := ⟨((385,-670,490),(-310,385,770),(770,490,65)),3,0,18⟩
/-- Rotation entry 4196 in the panel certificates modulo 61. -/
def e61_4196 : Entry := ⟨((-315,-564,-648),(-360,-540,645),(780,-477,36)),0,6,13⟩
/-- Rotation entry 4197 in the panel certificates modulo 61. -/
def e61_4197 : Entry := ⟨((-435,144,-792),(360,840,-45),(720,-333,-456)),0,6,56⟩
/-- Rotation entry 4198 in the panel certificates modulo 61. -/
def e61_4198 : Entry := ⟨((95,-890,-190),(-554,95,-722),(-722,-190,529)),3,2,24⟩
/-- Rotation entry 4199 in the panel certificates modulo 61. -/
def e61_4199 : Entry := ⟨((550,-650,-335),(175,-290,850),(-710,-575,-50)),1,0,2⟩
/-- Rotation entry 4200 in the panel certificates modulo 61. -/
def e61_4200 : Entry := ⟨((-10,-910,95),(895,10,190),(190,-95,-890)),1,0,8⟩
/-- Rotation entry 4201 in the panel certificates modulo 61. -/
def e61_4201 : Entry := ⟨((-190,-10,-895),(-95,910,10),(890,95,-190)),1,0,17⟩
/-- Rotation entry 4202 in the panel certificates modulo 61. -/
def e61_4202 : Entry := ⟨((385,310,-770),(-490,770,65),(-670,-385,-490)),1,0,24⟩
/-- Rotation entry 4203 in the panel certificates modulo 61. -/
def e61_4203 : Entry := ⟨((430,-710,385),(-190,335,830),(-785,-470,10)),1,0,34⟩
/-- Rotation entry 4204 in the panel certificates modulo 61. -/
def e61_4204 : Entry := ⟨((435,360,-720),(-720,-192,-531),(360,-819,-192)),0,5,17⟩
/-- Rotation entry 4205 in the panel certificates modulo 61. -/
def e61_4205 : Entry := ⟨((-780,-360,-315),(-477,540,564),(36,-645,648)),0,2,57⟩
/-- Rotation entry 4206 in the panel certificates modulo 61. -/
def e61_4206 : Entry := ⟨((-99,-780,468),(-468,-360,-699),(780,-315,-360)),0,2,42⟩
/-- Rotation entry 4207 in the panel certificates modulo 61. -/
def e61_4207 : Entry := ⟨((-458,-785,106),(-769,470,158),(-190,-10,-895)),1,2,17⟩
/-- Rotation entry 4208 in the panel certificates modulo 61. -/
def e61_4208 : Entry := ⟨((-577,-650,-286),(-650,335,550),(-286,550,-673)),3,2,17⟩
/-- Rotation entry 4209 in the panel certificates modulo 61. -/
def e61_4209 : Entry := ⟨((710,-470,335),(430,785,190),(-385,10,830)),3,0,39⟩
/-- Rotation entry 4210 in the panel certificates modulo 61. -/
def e61_4210 : Entry := ⟨((531,-192,-720),(720,360,435),(192,-819,360)),0,1,5⟩
/-- Rotation entry 4211 in the panel certificates modulo 61. -/
def e61_4211 : Entry := ⟨((360,-720,-435),(819,192,360),(192,531,-720)),0,1,27⟩
/-- Rotation entry 4212 in the panel certificates modulo 61. -/
def e61_4212 : Entry := ⟨((45,-840,-360),(456,333,-720),(-792,144,-435)),0,1,35⟩
/-- Rotation entry 4213 in the panel certificates modulo 61. -/
def e61_4213 : Entry := ⟨((-564,-477,540),(-648,36,-645),(315,-780,-360)),0,1,41⟩
/-- Rotation entry 4214 in the panel certificates modulo 61. -/
def e61_4214 : Entry := ⟨((720,-456,333),(435,792,144),(360,-45,-840)),0,6,57⟩
/-- Rotation entry 4215 in the panel certificates modulo 61. -/
def e61_4215 : Entry := ⟨((370,-815,190),(785,410,230),(-290,70,865)),1,0,40⟩
/-- Rotation entry 4216 in the panel certificates modulo 61. -/
def e61_4216 : Entry := ⟨((-785,-230,-410),(-290,865,70),(-370,-190,815)),1,0,54⟩
/-- Rotation entry 4217 in the panel certificates modulo 61. -/
def e61_4217 : Entry := ⟨((-564,-315,648),(540,360,645),(477,-780,36)),0,2,3⟩
/-- Rotation entry 4218 in the panel certificates modulo 61. -/
def e61_4218 : Entry := ⟨((483,-180,-756),(-756,-315,-408),(180,-840,315)),0,2,51⟩
/-- Rotation entry 4219 in the panel certificates modulo 61. -/
def e61_4219 : Entry := ⟨((-756,-315,-408),(-483,180,756),(-180,840,-315)),0,2,51⟩
/-- Rotation entry 4220 in the panel certificates modulo 61. -/
def e61_4220 : Entry := ⟨((0,-732,549),(-900,-99,-132),(165,-540,-720)),0,5,9⟩
/-- Rotation entry 4221 in the panel certificates modulo 61. -/
def e61_4221 : Entry := ⟨((-815,-410,70),(-190,230,-865),(370,-785,-290)),1,0,22⟩
/-- Rotation entry 4222 in the panel certificates modulo 61. -/
def e61_4222 : Entry := ⟨((-45,-888,216),(360,-216,-813),(-840,-45,-360)),0,5,45⟩
/-- Rotation entry 4223 in the panel certificates modulo 61. -/
def e61_4223 : Entry := ⟨((-886,50,-223),(-190,335,830),(-127,-850,314)),1,2,34⟩
/-- Rotation entry 4224 in the panel certificates modulo 61. -/
def e61_4224 : Entry := ⟨((-470,-785,-10),(335,-190,-830),(-710,430,-385)),2,0,48⟩
/-- Rotation entry 4225 in the panel certificates modulo 61. -/
def e61_4225 : Entry := ⟨((27,-864,300),(564,252,675),(720,-165,-540)),0,1,20⟩
/-- Rotation entry 4226 in the panel certificates modulo 61. -/
def e61_4226 : Entry := ⟨((-84,-837,360),(612,216,645),(675,-300,-540)),0,1,49⟩
/-- Rotation entry 4227 in the panel certificates modulo 61. -/
def e61_4227 : Entry := ⟨((564,-648,-315),(-477,-36,-780),(-540,-645,360)),0,1,9⟩
/-- Rotation entry 4228 in the panel certificates modulo 61. -/
def e61_4228 : Entry := ⟨((840,-360,-45),(-315,-780,360),(180,315,840)),0,0,54⟩
/-- Rotation entry 4229 in the panel certificates modulo 61. -/
def e61_4229 : Entry := ⟨((-10,-385,830),(-470,-710,-335),(-785,430,190)),1,0,59⟩
/-- Rotation entry 4230 in the panel certificates modulo 61. -/
def e61_4230 : Entry := ⟨((655,610,-190),(-490,305,-710),(-410,610,545)),2,0,7⟩
/-- Rotation entry 4231 in the panel certificates modulo 61. -/
def e61_4231 : Entry := ⟨((610,655,-190),(305,-490,-710),(610,-410,545)),2,0,30⟩
/-- Rotation entry 4232 in the panel certificates modulo 61. -/
def e61_4232 : Entry := ⟨((710,-175,550),(-575,-290,650),(-50,850,335)),2,0,55⟩
/-- Rotation entry 4233 in the panel certificates modulo 61. -/
def e61_4233 : Entry := ⟨((333,840,144),(456,-45,-792),(-720,360,-435)),0,2,9⟩
/-- Rotation entry 4234 in the panel certificates modulo 61. -/
def e61_4234 : Entry := ⟨((-333,720,456),(144,-435,792),(840,360,45)),0,2,55⟩
/-- Rotation entry 4235 in the panel certificates modulo 61. -/
def e61_4235 : Entry := ⟨((840,333,144),(-45,456,-792),(360,-720,-435)),0,5,27⟩
/-- Rotation entry 4236 in the panel certificates modulo 61. -/
def e61_4236 : Entry := ⟨((720,-333,456),(-435,144,792),(360,840,45)),0,5,42⟩
/-- Rotation entry 4237 in the panel certificates modulo 61. -/
def e61_4237 : Entry := ⟨((-242,385,794),(-770,310,-385),(-431,-770,242)),2,2,10⟩
/-- Rotation entry 4238 in the panel certificates modulo 61. -/
def e61_4238 : Entry := ⟨((463,-290,734),(766,370,-337),(-190,785,430)),2,2,51⟩
/-- Rotation entry 4239 in the panel certificates modulo 61. -/
def e61_4239 : Entry := ⟨((385,-242,794),(310,-770,-385),(-770,-431,242)),2,5,20⟩
/-- Rotation entry 4240 in the panel certificates modulo 61. -/
def e61_4240 : Entry := ⟨((490,670,385),(770,-385,-310),(65,-490,770)),1,0,9⟩
/-- Rotation entry 4241 in the panel certificates modulo 61. -/
def e61_4241 : Entry := ⟨((670,490,385),(-385,770,-310),(-490,65,770)),1,0,27⟩
/-- Rotation entry 4242 in the panel certificates modulo 61. -/
def e61_4242 : Entry := ⟨((-10,785,470),(-385,-430,710),(-830,190,-335)),1,0,31⟩
/-- Rotation entry 4243 in the panel certificates modulo 61. -/
def e61_4243 : Entry := ⟨((122,671,610),(-305,610,-610),(854,122,-305)),2,1,0⟩
end Sun273568.Panels
