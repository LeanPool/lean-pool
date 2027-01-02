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
noncomputable def e61x0 : Entry := ⟨((915,0,0),(0,0,-915),(0,915,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 61. -/
noncomputable def e61x1 : Entry := ⟨((0,0,-915),(-915,0,0),(0,-915,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 61. -/
noncomputable def e61x2 : Entry := ⟨((610,-305,610),(-305,610,610),(610,610,-305)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 61. -/
noncomputable def e61x3 : Entry := ⟨((610,-610,-305),(305,610,-610),(610,305,610)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 61. -/
noncomputable def e61x4 : Entry := ⟨((305,610,610),(-610,-305,610),(610,-610,305)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 61. -/
noncomputable def e61x5 : Entry := ⟨((549,732,0),(-732,549,0),(0,0,915)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 61. -/
noncomputable def e61x6 : Entry := ⟨((549,0,732),(0,-915,0),(732,0,-549)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 61. -/
noncomputable def e61x7 : Entry := ⟨((732,549,0),(-549,732,0),(0,0,-915)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 61. -/
noncomputable def e61x8 : Entry := ⟨((915,0,0),(0,-549,-732),(0,-732,549)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 61. -/
noncomputable def e61x9 : Entry := ⟨((305,-610,610),(122,-610,-671),(854,305,-122)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 61. -/
noncomputable def e61x10 : Entry := ⟨((305,854,-122),(-610,305,610),(-610,122,-671)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 61. -/
noncomputable def e61x11 : Entry := ⟨((610,-610,-305),(610,305,610),(305,610,-610)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 61. -/
noncomputable def e61x12 : Entry := ⟨((0,-732,-549),(0,-549,732),(915,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 61. -/
noncomputable def e61x13 : Entry := ⟨((122,610,-671),(-854,305,122),(305,610,610)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 61. -/
noncomputable def e61x14 : Entry := ⟨((-305,610,-610),(-610,-610,-305),(610,-305,-610)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 61. -/
noncomputable def e61x15 : Entry := ⟨((610,-610,305),(-610,-671,-122),(305,-122,-854)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 61. -/
noncomputable def e61x16 : Entry := ⟨((-915,0,0),(0,0,-915),(0,915,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 61. -/
noncomputable def e61x17 : Entry := ⟨((0,0,-915),(915,0,0),(0,-915,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 61. -/
noncomputable def e61x18 : Entry := ⟨((-305,610,610),(610,-305,610),(-610,-610,305)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 61. -/
noncomputable def e61x19 : Entry := ⟨((-610,-610,-305),(-305,610,-610),(-610,305,610)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 61. -/
noncomputable def e61x20 : Entry := ⟨((-610,-305,610),(305,610,610),(-610,610,-305)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 61. -/
noncomputable def e61x21 : Entry := ⟨((-732,549,0),(549,732,0),(0,0,-915)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 61. -/
noncomputable def e61x22 : Entry := ⟨((-549,0,732),(0,-915,0),(-732,0,-549)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 61. -/
noncomputable def e61x23 : Entry := ⟨((-549,732,0),(732,549,0),(0,0,915)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 61. -/
noncomputable def e61x24 : Entry := ⟨((-915,0,0),(0,-549,-732),(0,-732,549)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 61. -/
noncomputable def e61x25 : Entry := ⟨((-305,-610,610),(-122,-610,-671),(-854,305,-122)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 61. -/
noncomputable def e61x26 : Entry := ⟨((-305,854,-122),(610,305,610),(610,122,-671)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 61. -/
noncomputable def e61x27 : Entry := ⟨((-610,-610,-305),(-610,305,610),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 61. -/
noncomputable def e61x28 : Entry := ⟨((0,-732,-549),(0,-549,732),(-915,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 61. -/
noncomputable def e61x29 : Entry := ⟨((-122,610,-671),(854,305,122),(-305,610,610)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 61. -/
noncomputable def e61x30 : Entry := ⟨((305,610,-610),(610,-610,-305),(-610,-305,-610)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 61. -/
noncomputable def e61x31 : Entry := ⟨((-610,-610,305),(610,-671,-122),(-305,-122,-854)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 61. -/
noncomputable def e61x32 : Entry := ⟨((610,610,-305),(305,-610,-610),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 61. -/
noncomputable def e61x33 : Entry := ⟨((-610,610,-305),(-305,-610,-610),(610,305,-610)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 61. -/
noncomputable def e61x34 : Entry := ⟨((305,-610,-610),(610,610,-305),(610,-305,610)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 61. -/
noncomputable def e61x35 : Entry := ⟨((-305,-610,-610),(-610,610,-305),(-610,-305,610)),4,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 61. -/
noncomputable def e61x36 : Entry := ⟨((732,0,-549),(0,915,0),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 37 in the panel certificates modulo 61. -/
noncomputable def e61x37 : Entry := ⟨((0,-915,0),(-549,0,732),(732,0,549)),0,3,0⟩
/-- Rotation entry 38 in the panel certificates modulo 61. -/
noncomputable def e61x38 : Entry := ⟨((732,549,0),(0,0,915),(549,-732,0)),0,4,0⟩
/-- Rotation entry 39 in the panel certificates modulo 61. -/
noncomputable def e61x39 : Entry := ⟨((0,-549,732),(0,-732,-549),(915,0,0)),0,6,0⟩
/-- Rotation entry 40 in the panel certificates modulo 61. -/
noncomputable def e61x40 : Entry := ⟨((900,-165,0),(0,0,-915),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 41 in the panel certificates modulo 61. -/
noncomputable def e61x41 : Entry := ⟨((720,-435,360),(540,360,-645),(-165,-720,-540)),0,0,2⟩
/-- Rotation entry 42 in the panel certificates modulo 61. -/
noncomputable def e61x42 : Entry := ⟨((720,-435,-360),(165,720,-540),(-540,-360,-645)),0,0,3⟩
/-- Rotation entry 43 in the panel certificates modulo 61. -/
noncomputable def e61x43 : Entry := ⟨((-165,-540,-720),(-720,-360,435),(540,-645,360)),0,0,4⟩
/-- Rotation entry 44 in the panel certificates modulo 61. -/
noncomputable def e61x44 : Entry := ⟨((165,0,900),(-900,0,165),(0,-915,0)),0,0,6⟩
/-- Rotation entry 45 in the panel certificates modulo 61. -/
noncomputable def e61x45 : Entry := ⟨((-165,0,900),(-900,0,-165),(0,-915,0)),0,0,7⟩
/-- Rotation entry 46 in the panel certificates modulo 61. -/
noncomputable def e61x46 : Entry := ⟨((165,-540,720),(-540,-645,-360),(-720,360,435)),0,0,8⟩
/-- Rotation entry 47 in the panel certificates modulo 61. -/
noncomputable def e61x47 : Entry := ⟨((720,-360,435),(-540,-645,360),(-165,540,720)),0,0,9⟩
/-- Rotation entry 48 in the panel certificates modulo 61. -/
noncomputable def e61x48 : Entry := ⟨((165,-720,540),(-540,360,645),(720,435,360)),0,0,10⟩
/-- Rotation entry 49 in the panel certificates modulo 61. -/
noncomputable def e61x49 : Entry := ⟨((900,165,0),(0,0,-915),(165,-900,0)),0,0,12⟩
/-- Rotation entry 50 in the panel certificates modulo 61. -/
noncomputable def e61x50 : Entry := ⟨((720,165,540),(360,540,-645),(435,-720,-360)),0,0,13⟩
/-- Rotation entry 51 in the panel certificates modulo 61. -/
noncomputable def e61x51 : Entry := ⟨((435,-720,360),(720,165,-540),(360,540,645)),0,0,14⟩
/-- Rotation entry 52 in the panel certificates modulo 61. -/
noncomputable def e61x52 : Entry := ⟨((360,-645,-540),(-435,360,-720),(-720,-540,165)),0,0,16⟩
/-- Rotation entry 53 in the panel certificates modulo 61. -/
noncomputable def e61x53 : Entry := ⟨((-360,-645,-540),(435,360,-720),(720,-540,165)),0,0,17⟩
/-- Rotation entry 54 in the panel certificates modulo 61. -/
noncomputable def e61x54 : Entry := ⟨((435,360,720),(360,645,-540),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 55 in the panel certificates modulo 61. -/
noncomputable def e61x55 : Entry := ⟨((-435,-720,360),(-720,165,-540),(-360,540,645)),0,0,19⟩
/-- Rotation entry 56 in the panel certificates modulo 61. -/
noncomputable def e61x56 : Entry := ⟨((360,-540,645),(435,720,360),(720,-165,-540)),0,0,20⟩
/-- Rotation entry 57 in the panel certificates modulo 61. -/
noncomputable def e61x57 : Entry := ⟨((-360,-720,435),(-645,540,360),(-540,-165,-720)),0,0,21⟩
/-- Rotation entry 58 in the panel certificates modulo 61. -/
noncomputable def e61x58 : Entry := ⟨((645,-540,360),(-540,-165,720),(-360,-720,-435)),0,0,22⟩
/-- Rotation entry 59 in the panel certificates modulo 61. -/
noncomputable def e61x59 : Entry := ⟨((645,-360,-540),(540,720,165),(-360,435,-720)),0,0,23⟩
/-- Rotation entry 60 in the panel certificates modulo 61. -/
noncomputable def e61x60 : Entry := ⟨((645,-360,540),(-360,435,720),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 61 in the panel certificates modulo 61. -/
noncomputable def e61x61 : Entry := ⟨((-645,-360,540),(360,435,720),(540,-720,165)),0,0,25⟩
/-- Rotation entry 62 in the panel certificates modulo 61. -/
noncomputable def e61x62 : Entry := ⟨((-645,-540,360),(540,-165,720),(360,-720,-435)),0,0,27⟩
/-- Rotation entry 63 in the panel certificates modulo 61. -/
noncomputable def e61x63 : Entry := ⟨((540,-165,-720),(-360,720,-435),(645,540,360)),0,0,28⟩
/-- Rotation entry 64 in the panel certificates modulo 61. -/
noncomputable def e61x64 : Entry := ⟨((915,0,0),(0,165,900),(0,-900,165)),0,0,29⟩
/-- Rotation entry 65 in the panel certificates modulo 61. -/
noncomputable def e61x65 : Entry := ⟨((915,0,0),(0,-165,900),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 66 in the panel certificates modulo 61. -/
noncomputable def e61x66 : Entry := ⟨((-675,-540,-300),(-540,300,675),(300,-675,540)),0,0,31⟩
/-- Rotation entry 67 in the panel certificates modulo 61. -/
noncomputable def e61x67 : Entry := ⟨((540,-675,300),(-675,-300,540),(-300,-540,-675)),0,0,32⟩
/-- Rotation entry 68 in the panel certificates modulo 61. -/
noncomputable def e61x68 : Entry := ⟨((675,-300,540),(-540,-675,300),(-300,540,675)),0,0,33⟩
/-- Rotation entry 69 in the panel certificates modulo 61. -/
noncomputable def e61x69 : Entry := ⟨((675,-540,-300),(540,300,675),(-300,-675,540)),0,0,34⟩
/-- Rotation entry 70 in the panel certificates modulo 61. -/
noncomputable def e61x70 : Entry := ⟨((840,-315,-180),(-360,-780,-315),(45,-360,840)),0,0,36⟩
/-- Rotation entry 71 in the panel certificates modulo 61. -/
noncomputable def e61x71 : Entry := ⟨((360,-780,-315),(-840,-315,-180),(45,360,-840)),0,0,37⟩
/-- Rotation entry 72 in the panel certificates modulo 61. -/
noncomputable def e61x72 : Entry := ⟨((840,-180,315),(360,315,-780),(45,840,360)),0,0,38⟩
/-- Rotation entry 73 in the panel certificates modulo 61. -/
noncomputable def e61x73 : Entry := ⟨((360,-45,840),(-315,840,180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 74 in the panel certificates modulo 61. -/
noncomputable def e61x74 : Entry := ⟨((840,-45,-360),(-180,-840,-315),(315,-360,780)),0,0,40⟩
/-- Rotation entry 75 in the panel certificates modulo 61. -/
noncomputable def e61x75 : Entry := ⟨((315,-780,-360),(-180,315,-840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 76 in the panel certificates modulo 61. -/
noncomputable def e61x76 : Entry := ⟨((780,-315,-360),(-315,180,-840),(360,840,45)),0,0,42⟩
/-- Rotation entry 77 in the panel certificates modulo 61. -/
noncomputable def e61x77 : Entry := ⟨((315,180,-840),(-780,-315,-360),(360,-840,-45)),0,0,43⟩
/-- Rotation entry 78 in the panel certificates modulo 61. -/
noncomputable def e61x78 : Entry := ⟨((180,-840,-315),(-840,-45,-360),(315,360,-780)),0,0,45⟩
/-- Rotation entry 79 in the panel certificates modulo 61. -/
noncomputable def e61x79 : Entry := ⟨((360,45,-840),(315,840,180),(780,-360,315)),0,0,46⟩
/-- Rotation entry 80 in the panel certificates modulo 61. -/
noncomputable def e61x80 : Entry := ⟨((-540,-300,675),(300,675,540),(675,-540,300)),0,0,47⟩
/-- Rotation entry 81 in the panel certificates modulo 61. -/
noncomputable def e61x81 : Entry := ⟨((675,-300,-540),(-300,540,-675),(-540,-675,-300)),0,0,49⟩
/-- Rotation entry 82 in the panel certificates modulo 61. -/
noncomputable def e61x82 : Entry := ⟨((540,-300,675),(-300,675,540),(-675,-540,300)),0,0,50⟩
/-- Rotation entry 83 in the panel certificates modulo 61. -/
noncomputable def e61x83 : Entry := ⟨((-315,-360,-780),(840,45,-360),(180,-840,315)),0,0,51⟩
/-- Rotation entry 84 in the panel certificates modulo 61. -/
noncomputable def e61x84 : Entry := ⟨((360,-840,45),(-315,-180,-840),(780,315,-360)),0,0,53⟩
/-- Rotation entry 85 in the panel certificates modulo 61. -/
noncomputable def e61x85 : Entry := ⟨((315,-180,-840),(-360,-840,45),(780,-315,360)),0,0,56⟩
/-- Rotation entry 86 in the panel certificates modulo 61. -/
noncomputable def e61x86 : Entry := ⟨((360,-45,-840),(780,360,315),(315,-840,180)),0,0,57⟩
/-- Rotation entry 87 in the panel certificates modulo 61. -/
noncomputable def e61x87 : Entry := ⟨((315,-360,-780),(-840,45,-360),(-180,-840,315)),0,0,58⟩
/-- Rotation entry 88 in the panel certificates modulo 61. -/
noncomputable def e61x88 : Entry := ⟨((360,-780,315),(-840,-315,180),(-45,-360,-840)),0,0,59⟩
/-- Rotation entry 89 in the panel certificates modulo 61. -/
noncomputable def e61x89 : Entry := ⟨((-45,-840,360),(-360,-315,-780),(840,-180,-315)),0,0,60⟩
/-- Rotation entry 90 in the panel certificates modulo 61. -/
noncomputable def e61x90 : Entry := ⟨((840,180,315),(-45,840,-360),(-360,315,780)),0,0,61⟩
/-- Rotation entry 91 in the panel certificates modulo 61. -/
noncomputable def e61x91 : Entry := ⟨((840,-315,180),(360,780,-315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 92 in the panel certificates modulo 61. -/
noncomputable def e61x92 : Entry := ⟨((230,-865,190),(785,290,370),(-410,70,815)),2,0,11⟩
/-- Rotation entry 93 in the panel certificates modulo 61. -/
noncomputable def e61x93 : Entry := ⟨((815,-70,-410),(-190,-865,-230),(370,-290,785)),2,0,26⟩
/-- Rotation entry 94 in the panel certificates modulo 61. -/
noncomputable def e61x94 : Entry := ⟨((815,-370,190),(-70,290,865),(410,785,-230)),2,0,35⟩
/-- Rotation entry 95 in the panel certificates modulo 61. -/
noncomputable def e61x95 : Entry := ⟨((865,70,290),(-190,815,370),(-230,-410,785)),2,0,52⟩
/-- Rotation entry 96 in the panel certificates modulo 61. -/
noncomputable def e61x96 : Entry := ⟨((410,-655,490),(-610,-610,-305),(-545,190,710)),2,0,54⟩
/-- Rotation entry 97 in the panel certificates modulo 61. -/
noncomputable def e61x97 : Entry := ⟨((50,-850,-335),(575,290,-650),(710,-175,550)),2,0,55⟩
/-- Rotation entry 98 in the panel certificates modulo 61. -/
noncomputable def e61x98 : Entry := ⟨((531,-192,-720),(-192,819,-360),(-720,-360,-435)),0,1,5⟩
/-- Rotation entry 99 in the panel certificates modulo 61. -/
noncomputable def e61x99 : Entry := ⟨((360,-645,540),(837,216,-300),(-84,-612,-675)),0,1,15⟩
/-- Rotation entry 100 in the panel certificates modulo 61. -/
noncomputable def e61x100 : Entry := ⟨((756,408,315),(-180,-315,840),(483,-756,-180)),0,1,44⟩
/-- Rotation entry 101 in the panel certificates modulo 61. -/
noncomputable def e61x101 : Entry := ⟨((-165,-720,540),(540,360,645),(-720,435,360)),0,0,3⟩
/-- Rotation entry 102 in the panel certificates modulo 61. -/
noncomputable def e61x102 : Entry := ⟨((-165,0,900),(900,0,165),(0,-915,0)),0,0,7⟩
/-- Rotation entry 103 in the panel certificates modulo 61. -/
noncomputable def e61x103 : Entry := ⟨((-720,-435,360),(-540,360,-645),(165,-720,-540)),0,0,11⟩
/-- Rotation entry 104 in the panel certificates modulo 61. -/
noncomputable def e61x104 : Entry := ⟨((-315,-780,-360),(180,315,-840),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 105 in the panel certificates modulo 61. -/
noncomputable def e61x105 : Entry := ⟨((180,315,840),(315,780,-360),(840,-360,-45)),0,0,54⟩
/-- Rotation entry 106 in the panel certificates modulo 61. -/
noncomputable def e61x106 : Entry := ⟨((45,-840,360),(360,-315,-780),(-840,-180,-315)),0,0,61⟩
/-- Rotation entry 107 in the panel certificates modulo 61. -/
noncomputable def e61x107 : Entry := ⟨((456,45,-792),(720,360,435),(333,-840,144)),0,2,5⟩
/-- Rotation entry 108 in the panel certificates modulo 61. -/
noncomputable def e61x108 : Entry := ⟨((435,-360,-720),(-792,-45,-456),(-144,-840,333)),0,2,15⟩
/-- Rotation entry 109 in the panel certificates modulo 61. -/
noncomputable def e61x109 : Entry := ⟨((-540,-645,-360),(165,-540,720),(720,-360,-435)),0,0,8⟩
/-- Rotation entry 110 in the panel certificates modulo 61. -/
noncomputable def e61x110 : Entry := ⟨((-540,-675,300),(-675,300,-540),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 111 in the panel certificates modulo 61. -/
noncomputable def e61x111 : Entry := ⟨((190,-710,545),(655,490,410),(610,-305,-610)),2,0,39⟩
/-- Rotation entry 112 in the panel certificates modulo 61. -/
noncomputable def e61x112 : Entry := ⟨((-650,-575,290),(-335,-50,-850),(550,-710,-175)),2,0,61⟩
/-- Rotation entry 113 in the panel certificates modulo 61. -/
noncomputable def e61x113 : Entry := ⟨((-99,-732,540),(132,-549,-720),(900,0,165)),0,1,7⟩
/-- Rotation entry 114 in the panel certificates modulo 61. -/
noncomputable def e61x114 : Entry := ⟨((699,-468,360),(360,780,315),(468,99,-780)),0,1,36⟩
/-- Rotation entry 115 in the panel certificates modulo 61. -/
noncomputable def e61x115 : Entry := ⟨((0,-915,0),(549,0,732),(-732,0,549)),0,2,0⟩
/-- Rotation entry 116 in the panel certificates modulo 61. -/
noncomputable def e61x116 : Entry := ⟨((-540,-645,360),(720,-360,435),(165,-540,-720)),0,0,9⟩
/-- Rotation entry 117 in the panel certificates modulo 61. -/
noncomputable def e61x117 : Entry := ⟨((0,-732,-549),(165,540,-720),(-900,99,-132)),0,6,5⟩
/-- Rotation entry 118 in the panel certificates modulo 61. -/
noncomputable def e61x118 : Entry := ⟨((720,-192,531),(-435,360,720),(360,819,-192)),0,6,15⟩
/-- Rotation entry 119 in the panel certificates modulo 61. -/
noncomputable def e61x119 : Entry := ⟨((-315,-408,-756),(-840,315,180),(-180,-756,483)),0,6,36⟩
/-- Rotation entry 120 in the panel certificates modulo 61. -/
noncomputable def e61x120 : Entry := ⟨((360,-720,435),(645,540,360),(540,-165,-720)),0,0,28⟩
/-- Rotation entry 121 in the panel certificates modulo 61. -/
noncomputable def e61x121 : Entry := ⟨((865,-290,-70),(190,370,815),(230,785,-410)),2,0,43⟩
/-- Rotation entry 122 in the panel certificates modulo 61. -/
noncomputable def e61x122 : Entry := ⟨((385,10,830),(-430,785,190),(710,470,-335)),2,0,46⟩
/-- Rotation entry 123 in the panel certificates modulo 61. -/
noncomputable def e61x123 : Entry := ⟨((385,-830,-10),(-430,-190,-785),(-710,-335,470)),2,0,56⟩
/-- Rotation entry 124 in the panel certificates modulo 61. -/
noncomputable def e61x124 : Entry := ⟨((477,36,780),(540,645,-360),(564,-648,-315)),0,1,9⟩
/-- Rotation entry 125 in the panel certificates modulo 61. -/
noncomputable def e61x125 : Entry := ⟨((-333,-840,-144),(-456,45,792),(-720,360,-435)),0,2,9⟩
/-- Rotation entry 126 in the panel certificates modulo 61. -/
noncomputable def e61x126 : Entry := ⟨((300,216,837),(-540,-645,360),(675,-612,-84)),0,6,9⟩
/-- Rotation entry 127 in the panel certificates modulo 61. -/
noncomputable def e61x127 : Entry := ⟨((-175,-850,-290),(14,-298,865),(898,-161,-70)),2,1,5⟩
/-- Rotation entry 128 in the panel certificates modulo 61. -/
noncomputable def e61x128 : Entry := ⟨((-610,-305,610),(-122,854,305),(671,-122,610)),4,1,0⟩
/-- Rotation entry 129 in the panel certificates modulo 61. -/
noncomputable def e61x129 : Entry := ⟨((-671,-610,122),(-122,305,854),(610,-610,305)),4,2,0⟩
/-- Rotation entry 130 in the panel certificates modulo 61. -/
noncomputable def e61x130 : Entry := ⟨((-360,-45,840),(315,840,180),(780,-360,315)),0,0,46⟩
/-- Rotation entry 131 in the panel certificates modulo 61. -/
noncomputable def e61x131 : Entry := ⟨((50,-575,-710),(-850,-290,175),(335,-650,550)),4,0,26⟩
/-- Rotation entry 132 in the panel certificates modulo 61. -/
noncomputable def e61x132 : Entry := ⟨((785,190,430),(470,-335,-710),(-10,-830,385)),4,0,35⟩
/-- Rotation entry 133 in the panel certificates modulo 61. -/
noncomputable def e61x133 : Entry := ⟨((-385,-830,10),(-430,190,-785),(710,-335,-470)),4,0,43⟩
/-- Rotation entry 134 in the panel certificates modulo 61. -/
noncomputable def e61x134 : Entry := ⟨((430,-385,710),(190,830,335),(-785,-10,470)),4,0,48⟩
/-- Rotation entry 135 in the panel certificates modulo 61. -/
noncomputable def e61x135 : Entry := ⟨((655,-490,410),(190,710,545),(610,305,-610)),4,0,52⟩
/-- Rotation entry 136 in the panel certificates modulo 61. -/
noncomputable def e61x136 : Entry := ⟨((830,385,10),(-335,710,470),(190,-430,785)),4,0,54⟩
/-- Rotation entry 137 in the panel certificates modulo 61. -/
noncomputable def e61x137 : Entry := ⟨((-564,-27,720),(675,300,540),(252,-864,165)),0,1,48⟩
/-- Rotation entry 138 in the panel certificates modulo 61. -/
noncomputable def e61x138 : Entry := ⟨((-333,-840,-144),(-720,360,-435),(-456,45,792)),0,2,9⟩
/-- Rotation entry 139 in the panel certificates modulo 61. -/
noncomputable def e61x139 : Entry := ⟨((477,-36,780),(564,648,-315),(-540,645,360)),0,4,5⟩
/-- Rotation entry 140 in the panel certificates modulo 61. -/
noncomputable def e61x140 : Entry := ⟨((-192,-819,-360),(-720,360,-435),(531,192,-720)),0,4,9⟩
/-- Rotation entry 141 in the panel certificates modulo 61. -/
noncomputable def e61x141 : Entry := ⟨((-720,-540,-165),(132,99,-900),(549,-732,0)),0,4,15⟩
/-- Rotation entry 142 in the panel certificates modulo 61. -/
noncomputable def e61x142 : Entry := ⟨((756,-408,315),(483,756,-180),(-180,315,840)),0,4,55⟩
/-- Rotation entry 143 in the panel certificates modulo 61. -/
noncomputable def e61x143 : Entry := ⟨((840,360,45),(-45,216,-888),(360,-813,-216)),0,6,55⟩
/-- Rotation entry 144 in the panel certificates modulo 61. -/
noncomputable def e61x144 : Entry := ⟨((-122,-854,305),(610,-305,-610),(-671,-122,-610)),2,4,0⟩
/-- Rotation entry 145 in the panel certificates modulo 61. -/
noncomputable def e61x145 : Entry := ⟨((720,-360,435),(165,-540,-720),(540,645,-360)),0,0,9⟩
/-- Rotation entry 146 in the panel certificates modulo 61. -/
noncomputable def e61x146 : Entry := ⟨((-540,-165,720),(360,720,435),(645,-540,360)),0,0,22⟩
/-- Rotation entry 147 in the panel certificates modulo 61. -/
noncomputable def e61x147 : Entry := ⟨((780,315,360),(-360,840,45),(-315,-180,840)),0,0,43⟩
/-- Rotation entry 148 in the panel certificates modulo 61. -/
noncomputable def e61x148 : Entry := ⟨((-300,-540,675),(-675,-300,-540),(-540,675,300)),0,0,48⟩
/-- Rotation entry 149 in the panel certificates modulo 61. -/
noncomputable def e61x149 : Entry := ⟨((360,45,840),(315,840,-180),(-780,360,315)),0,0,52⟩
/-- Rotation entry 150 in the panel certificates modulo 61. -/
noncomputable def e61x150 : Entry := ⟨((190,-785,-430),(335,470,-710),(830,-10,385)),2,0,51⟩
/-- Rotation entry 151 in the panel certificates modulo 61. -/
noncomputable def e61x151 : Entry := ⟨((575,-650,-290),(-50,335,-850),(710,550,175)),4,0,51⟩
/-- Rotation entry 152 in the panel certificates modulo 61. -/
noncomputable def e61x152 : Entry := ⟨((-477,-564,540),(-780,315,-360),(36,-648,-645)),0,4,56⟩
/-- Rotation entry 153 in the panel certificates modulo 61. -/
noncomputable def e61x153 : Entry := ⟨((720,-333,-456),(-435,144,-792),(360,840,-45)),0,6,56⟩
/-- Rotation entry 154 in the panel certificates modulo 61. -/
noncomputable def e61x154 : Entry := ⟨((-494,-767,-70),(-770,490,65),(17,-94,910)),2,1,15⟩
/-- Rotation entry 155 in the panel certificates modulo 61. -/
noncomputable def e61x155 : Entry := ⟨((0,0,915),(-732,549,0),(549,732,0)),0,1,0⟩
/-- Rotation entry 156 in the panel certificates modulo 61. -/
noncomputable def e61x156 : Entry := ⟨((540,-675,300),(675,300,-540),(-300,-540,-675)),0,0,32⟩
/-- Rotation entry 157 in the panel certificates modulo 61. -/
noncomputable def e61x157 : Entry := ⟨((-360,-840,45),(315,-180,-840),(-780,315,-360)),0,0,56⟩
/-- Rotation entry 158 in the panel certificates modulo 61. -/
noncomputable def e61x158 : Entry := ⟨((10,-910,95),(895,-10,-190),(-190,-95,-890)),4,0,5⟩
/-- Rotation entry 159 in the panel certificates modulo 61. -/
noncomputable def e61x159 : Entry := ⟨((645,-360,-540),(648,315,564),(-36,-780,477)),0,2,23⟩
/-- Rotation entry 160 in the panel certificates modulo 61. -/
noncomputable def e61x160 : Entry := ⟨((216,45,888),(-813,-360,216),(360,-840,-45)),0,2,43⟩
/-- Rotation entry 161 in the panel certificates modulo 61. -/
noncomputable def e61x161 : Entry := ⟨((-315,-180,840),(-840,252,-261),(-180,-861,-252)),0,6,43⟩
/-- Rotation entry 162 in the panel certificates modulo 61. -/
noncomputable def e61x162 : Entry := ⟨((477,-564,-540),(36,648,-645),(780,315,360)),0,1,43⟩
/-- Rotation entry 163 in the panel certificates modulo 61. -/
noncomputable def e61x163 : Entry := ⟨((-192,-819,-360),(531,192,-720),(-720,360,-435)),0,4,9⟩
/-- Rotation entry 164 in the panel certificates modulo 61. -/
noncomputable def e61x164 : Entry := ⟨((720,-360,-435),(540,645,360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 165 in the panel certificates modulo 61. -/
noncomputable def e61x165 : Entry := ⟨((165,-540,-720),(720,-360,435),(-540,-645,360)),0,0,9⟩
/-- Rotation entry 166 in the panel certificates modulo 61. -/
noncomputable def e61x166 : Entry := ⟨((-180,-840,-315),(840,-45,-360),(315,-360,780)),0,0,40⟩
/-- Rotation entry 167 in the panel certificates modulo 61. -/
noncomputable def e61x167 : Entry := ⟨((-190,-865,-230),(815,-70,-410),(-370,290,-785)),2,0,26⟩
/-- Rotation entry 168 in the panel certificates modulo 61. -/
noncomputable def e61x168 : Entry := ⟨((-610,-610,-305),(545,-190,-710),(410,-655,490)),2,0,54⟩
/-- Rotation entry 169 in the panel certificates modulo 61. -/
noncomputable def e61x169 : Entry := ⟨((-531,192,720),(-720,-360,-435),(192,-819,360)),0,1,5⟩
/-- Rotation entry 170 in the panel certificates modulo 61. -/
noncomputable def e61x170 : Entry := ⟨((-837,-216,300),(-84,-612,-675),(360,-645,540)),0,1,15⟩
/-- Rotation entry 171 in the panel certificates modulo 61. -/
noncomputable def e61x171 : Entry := ⟨((720,-540,-165),(549,732,0),(132,-99,900)),0,1,18⟩
/-- Rotation entry 172 in the panel certificates modulo 61. -/
noncomputable def e61x172 : Entry := ⟨((-540,-720,-165),(-732,549,0),(99,132,-900)),0,1,23⟩
/-- Rotation entry 173 in the panel certificates modulo 61. -/
noncomputable def e61x173 : Entry := ⟨((-27,-300,864),(564,675,252),(-720,540,165)),0,2,18⟩
/-- Rotation entry 174 in the panel certificates modulo 61. -/
noncomputable def e61x174 : Entry := ⟨((-720,-540,-165),(-549,732,0),(-132,-99,900)),0,4,15⟩
/-- Rotation entry 175 in the panel certificates modulo 61. -/
noncomputable def e61x175 : Entry := ⟨((837,-216,300),(84,-612,-675),(-360,-645,540)),0,4,18⟩
/-- Rotation entry 176 in the panel certificates modulo 61. -/
noncomputable def e61x176 : Entry := ⟨((-216,-837,300),(612,84,675),(-645,360,540)),0,4,23⟩
/-- Rotation entry 177 in the panel certificates modulo 61. -/
noncomputable def e61x177 : Entry := ⟨((435,360,720),(-720,-192,531),(360,-819,192)),0,6,18⟩
/-- Rotation entry 178 in the panel certificates modulo 61. -/
noncomputable def e61x178 : Entry := ⟨((175,-710,-550),(290,575,-650),(850,-50,335)),2,0,42⟩
/-- Rotation entry 179 in the panel certificates modulo 61. -/
noncomputable def e61x179 : Entry := ⟨((850,-335,50),(290,650,-575),(175,550,710)),2,0,57⟩
/-- Rotation entry 180 in the panel certificates modulo 61. -/
noncomputable def e61x180 : Entry := ⟨((540,-720,-165),(-300,-27,-864),(675,564,-252)),0,6,26⟩
/-- Rotation entry 181 in the panel certificates modulo 61. -/
noncomputable def e61x181 : Entry := ⟨((-315,-180,840),(-840,252,-261),(180,861,252)),0,6,43⟩
/-- Rotation entry 182 in the panel certificates modulo 61. -/
noncomputable def e61x182 : Entry := ⟨((-673,-550,286),(-286,650,577),(-550,335,-650)),2,2,5⟩
/-- Rotation entry 183 in the panel certificates modulo 61. -/
noncomputable def e61x183 : Entry := ⟨((890,95,190),(-95,910,-10),(190,10,-895)),2,0,18⟩
/-- Rotation entry 184 in the panel certificates modulo 61. -/
noncomputable def e61x184 : Entry := ⟨((-564,-648,315),(477,-36,780),(540,-645,-360)),0,4,5⟩
/-- Rotation entry 185 in the panel certificates modulo 61. -/
noncomputable def e61x185 : Entry := ⟨((815,-190,370),(410,230,-785),(-70,-865,-290)),2,0,59⟩
/-- Rotation entry 186 in the panel certificates modulo 61. -/
noncomputable def e61x186 : Entry := ⟨((756,-483,180),(315,180,-840),(408,756,315)),0,4,43⟩
/-- Rotation entry 187 in the panel certificates modulo 61. -/
noncomputable def e61x187 : Entry := ⟨((-610,305,610),(-610,-610,-305),(305,-610,610)),2,0,0⟩
/-- Rotation entry 188 in the panel certificates modulo 61. -/
noncomputable def e61x188 : Entry := ⟨((610,305,610),(610,-610,-305),(-305,-610,610)),3,0,0⟩
/-- Rotation entry 189 in the panel certificates modulo 61. -/
noncomputable def e61x189 : Entry := ⟨((0,0,915),(732,549,0),(-549,732,0)),0,4,0⟩
/-- Rotation entry 190 in the panel certificates modulo 61. -/
noncomputable def e61x190 : Entry := ⟨((0,-549,732),(0,-732,-549),(-915,0,0)),0,6,0⟩
/-- Rotation entry 191 in the panel certificates modulo 61. -/
noncomputable def e61x191 : Entry := ⟨((540,-165,720),(-360,720,435),(-645,-540,360)),0,0,27⟩
/-- Rotation entry 192 in the panel certificates modulo 61. -/
noncomputable def e61x192 : Entry := ⟨((0,-165,900),(-915,0,0),(0,900,165)),0,0,30⟩
/-- Rotation entry 193 in the panel certificates modulo 61. -/
noncomputable def e61x193 : Entry := ⟨((-315,-780,-360),(840,-360,45),(-180,-315,840)),0,0,44⟩
/-- Rotation entry 194 in the panel certificates modulo 61. -/
noncomputable def e61x194 : Entry := ⟨((300,-540,675),(675,-300,-540),(540,675,300)),0,0,49⟩
/-- Rotation entry 195 in the panel certificates modulo 61. -/
noncomputable def e61x195 : Entry := ⟨((180,-840,315),(840,45,-360),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 196 in the panel certificates modulo 61. -/
noncomputable def e61x196 : Entry := ⟨((-180,-840,315),(-840,45,-360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 197 in the panel certificates modulo 61. -/
noncomputable def e61x197 : Entry := ⟨((385,310,770),(-490,770,-65),(-670,-385,490)),2,0,23⟩
/-- Rotation entry 198 in the panel certificates modulo 61. -/
noncomputable def e61x198 : Entry := ⟨((-470,-710,335),(-10,-385,-830),(785,-430,190)),2,0,37⟩
/-- Rotation entry 199 in the panel certificates modulo 61. -/
noncomputable def e61x199 : Entry := ⟨((190,370,815),(865,-290,-70),(-230,-785,410)),2,0,43⟩
/-- Rotation entry 200 in the panel certificates modulo 61. -/
noncomputable def e61x200 : Entry := ⟨((-190,-545,-710),(655,410,-490),(610,-610,305)),4,0,42⟩
/-- Rotation entry 201 in the panel certificates modulo 61. -/
noncomputable def e61x201 : Entry := ⟨((710,-470,-335),(-385,10,-830),(-430,-785,190)),4,0,57⟩
/-- Rotation entry 202 in the panel certificates modulo 61. -/
noncomputable def e61x202 : Entry := ⟨((360,-315,780),(-699,360,468),(468,780,99)),0,2,35⟩
/-- Rotation entry 203 in the panel certificates modulo 61. -/
noncomputable def e61x203 : Entry := ⟨((360,-780,-315),(-468,99,-780),(-699,-468,360)),0,4,37⟩
/-- Rotation entry 204 in the panel certificates modulo 61. -/
noncomputable def e61x204 : Entry := ⟨((0,-732,-549),(165,540,-720),(900,-99,132)),0,6,5⟩
/-- Rotation entry 205 in the panel certificates modulo 61. -/
noncomputable def e61x205 : Entry := ⟨((315,-408,-756),(840,315,180),(180,-756,483)),0,6,37⟩
/-- Rotation entry 206 in the panel certificates modulo 61. -/
noncomputable def e61x206 : Entry := ⟨((-641,-650,62),(538,-575,-466),(370,-290,785)),2,2,26⟩
/-- Rotation entry 207 in the panel certificates modulo 61. -/
noncomputable def e61x207 : Entry := ⟨((70,-598,689),(910,95,-10),(-65,686,602)),4,6,23⟩
/-- Rotation entry 208 in the panel certificates modulo 61. -/
noncomputable def e61x208 : Entry := ⟨((0,-165,900),(915,0,0),(0,900,165)),0,0,30⟩
/-- Rotation entry 209 in the panel certificates modulo 61. -/
noncomputable def e61x209 : Entry := ⟨((-360,45,840),(-315,840,-180),(780,360,315)),0,0,57⟩
/-- Rotation entry 210 in the panel certificates modulo 61. -/
noncomputable def e61x210 : Entry := ⟨((-10,190,895),(-95,890,-190),(-910,-95,10)),4,0,23⟩
/-- Rotation entry 211 in the panel certificates modulo 61. -/
noncomputable def e61x211 : Entry := ⟨((490,-655,410),(-305,-610,-610),(-710,-190,545)),4,0,37⟩
/-- Rotation entry 212 in the panel certificates modulo 61. -/
noncomputable def e61x212 : Entry := ⟨((540,-645,360),(-300,216,837),(675,612,84)),0,6,4⟩
/-- Rotation entry 213 in the panel certificates modulo 61. -/
noncomputable def e61x213 : Entry := ⟨((720,-192,531),(360,819,-192),(-435,360,720)),0,6,15⟩
/-- Rotation entry 214 in the panel certificates modulo 61. -/
noncomputable def e61x214 : Entry := ⟨((305,-610,610),(-854,-305,122),(-122,610,671)),2,3,0⟩
/-- Rotation entry 215 in the panel certificates modulo 61. -/
noncomputable def e61x215 : Entry := ⟨((-720,-360,-435),(-540,645,360),(-165,-540,720)),0,0,5⟩
/-- Rotation entry 216 in the panel certificates modulo 61. -/
noncomputable def e61x216 : Entry := ⟨((-10,-910,-95),(895,10,-190),(190,-95,890)),2,0,9⟩
/-- Rotation entry 217 in the panel certificates modulo 61. -/
noncomputable def e61x217 : Entry := ⟨((95,-910,10),(890,95,190),(-190,-10,895)),2,0,18⟩
/-- Rotation entry 218 in the panel certificates modulo 61. -/
noncomputable def e61x218 : Entry := ⟨((180,-840,-315),(-840,-45,-360),(-315,-360,780)),0,0,45⟩
/-- Rotation entry 219 in the panel certificates modulo 61. -/
noncomputable def e61x219 : Entry := ⟨((-180,315,840),(-315,780,-360),(-840,-360,-45)),0,0,55⟩
/-- Rotation entry 220 in the panel certificates modulo 61. -/
noncomputable def e61x220 : Entry := ⟨((-840,-315,180),(-360,780,-315),(45,360,840)),0,0,59⟩
/-- Rotation entry 221 in the panel certificates modulo 61. -/
noncomputable def e61x221 : Entry := ⟨((175,-850,290),(710,-50,-575),(550,335,650)),4,0,9⟩
/-- Rotation entry 222 in the panel certificates modulo 61. -/
noncomputable def e61x222 : Entry := ⟨((410,-545,610),(-655,190,610),(490,710,305)),4,0,12⟩
/-- Rotation entry 223 in the panel certificates modulo 61. -/
noncomputable def e61x223 : Entry := ⟨((-305,-490,710),(-610,655,190),(610,410,545)),4,0,29⟩
/-- Rotation entry 224 in the panel certificates modulo 61. -/
noncomputable def e61x224 : Entry := ⟨((333,-840,-144),(720,360,-435),(456,45,792)),0,3,4⟩
/-- Rotation entry 225 in the panel certificates modulo 61. -/
noncomputable def e61x225 : Entry := ⟨((27,-300,864),(-564,675,252),(720,540,165)),0,3,15⟩
/-- Rotation entry 226 in the panel certificates modulo 61. -/
noncomputable def e61x226 : Entry := ⟨((-564,-675,252),(-27,-300,-864),(-720,540,-165)),0,3,17⟩
/-- Rotation entry 227 in the panel certificates modulo 61. -/
noncomputable def e61x227 : Entry := ⟨((645,360,540),(-648,315,564),(36,-780,477)),0,3,26⟩
/-- Rotation entry 228 in the panel certificates modulo 61. -/
noncomputable def e61x228 : Entry := ⟨((-360,-645,-540),(-780,36,477),(315,-648,564)),0,6,17⟩
/-- Rotation entry 229 in the panel certificates modulo 61. -/
noncomputable def e61x229 : Entry := ⟨((315,-180,840),(840,252,-261),(-180,861,252)),0,6,42⟩
/-- Rotation entry 230 in the panel certificates modulo 61. -/
noncomputable def e61x230 : Entry := ⟨((671,-610,122),(122,305,854),(-610,-610,305)),1,3,0⟩
/-- Rotation entry 231 in the panel certificates modulo 61. -/
noncomputable def e61x231 : Entry := ⟨((-900,-165,0),(0,0,-915),(165,-900,0)),0,0,12⟩
/-- Rotation entry 232 in the panel certificates modulo 61. -/
noncomputable def e61x232 : Entry := ⟨((-360,-540,645),(-435,720,360),(-720,-165,-540)),0,0,13⟩
/-- Rotation entry 233 in the panel certificates modulo 61. -/
noncomputable def e61x233 : Entry := ⟨((-435,360,720),(-360,645,-540),(-720,-540,-165)),0,0,15⟩
/-- Rotation entry 234 in the panel certificates modulo 61. -/
noncomputable def e61x234 : Entry := ⟨((-720,165,540),(-360,540,-645),(-435,-720,-360)),0,0,20⟩
/-- Rotation entry 235 in the panel certificates modulo 61. -/
noncomputable def e61x235 : Entry := ⟨((-840,-180,315),(-360,315,-780),(-45,840,360)),0,0,35⟩
/-- Rotation entry 236 in the panel certificates modulo 61. -/
noncomputable def e61x236 : Entry := ⟨((-840,-315,-180),(360,-780,-315),(-45,-360,840)),0,0,37⟩
/-- Rotation entry 237 in the panel certificates modulo 61. -/
noncomputable def e61x237 : Entry := ⟨((315,-780,-360),(-840,-360,45),(180,-315,840)),0,0,41⟩
/-- Rotation entry 238 in the panel certificates modulo 61. -/
noncomputable def e61x238 : Entry := ⟨((-410,-545,610),(655,190,610),(-490,710,305)),1,0,1⟩
/-- Rotation entry 239 in the panel certificates modulo 61. -/
noncomputable def e61x239 : Entry := ⟨((-175,-850,290),(-710,-50,-575),(-550,335,650)),1,0,4⟩
/-- Rotation entry 240 in the panel certificates modulo 61. -/
noncomputable def e61x240 : Entry := ⟨((-10,-910,95),(-895,-10,-190),(190,-95,-890)),1,0,8⟩
/-- Rotation entry 241 in the panel certificates modulo 61. -/
noncomputable def e61x241 : Entry := ⟨((10,190,895),(95,890,-190),(910,-95,10)),1,0,26⟩
/-- Rotation entry 242 in the panel certificates modulo 61. -/
noncomputable def e61x242 : Entry := ⟨((305,-490,710),(610,655,190),(-610,410,545)),1,0,29⟩
/-- Rotation entry 243 in the panel certificates modulo 61. -/
noncomputable def e61x243 : Entry := ⟨((-490,-655,410),(305,-610,-610),(710,-190,545)),1,0,36⟩
/-- Rotation entry 244 in the panel certificates modulo 61. -/
noncomputable def e61x244 : Entry := ⟨((-785,190,430),(-470,-335,-710),(10,-830,385)),1,0,38⟩
/-- Rotation entry 245 in the panel certificates modulo 61. -/
noncomputable def e61x245 : Entry := ⟨((385,-830,10),(430,190,-785),(-710,-335,-470)),1,0,42⟩
/-- Rotation entry 246 in the panel certificates modulo 61. -/
noncomputable def e61x246 : Entry := ⟨((564,-675,252),(27,-300,-864),(720,540,-165)),0,2,16⟩
/-- Rotation entry 247 in the panel certificates modulo 61. -/
noncomputable def e61x247 : Entry := ⟨((-645,360,540),(648,315,564),(-36,-780,477)),0,2,23⟩
/-- Rotation entry 248 in the panel certificates modulo 61. -/
noncomputable def e61x248 : Entry := ⟨((360,-645,-540),(780,36,477),(-315,-648,564)),0,6,16⟩
/-- Rotation entry 249 in the panel certificates modulo 61. -/
noncomputable def e61x249 : Entry := ⟨((-720,-192,531),(-360,819,-192),(435,360,720)),0,6,18⟩
/-- Rotation entry 250 in the panel certificates modulo 61. -/
noncomputable def e61x250 : Entry := ⟨((-540,-720,-165),(300,-27,-864),(-675,564,-252)),0,6,23⟩
/-- Rotation entry 251 in the panel certificates modulo 61. -/
noncomputable def e61x251 : Entry := ⟨((-305,-610,610),(854,-305,122),(122,610,671)),3,2,0⟩
/-- Rotation entry 252 in the panel certificates modulo 61. -/
noncomputable def e61x252 : Entry := ⟨((-900,165,0),(0,0,-915),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 253 in the panel certificates modulo 61. -/
noncomputable def e61x253 : Entry := ⟨((-915,0,0),(0,165,900),(0,-900,165)),0,0,29⟩
/-- Rotation entry 254 in the panel certificates modulo 61. -/
noncomputable def e61x254 : Entry := ⟨((10,-910,-95),(-895,10,-190),(-190,-95,890)),3,0,4⟩
/-- Rotation entry 255 in the panel certificates modulo 61. -/
noncomputable def e61x255 : Entry := ⟨((-95,-910,10),(-890,95,190),(190,-10,895)),3,0,15⟩
/-- Rotation entry 256 in the panel certificates modulo 61. -/
noncomputable def e61x256 : Entry := ⟨((190,-865,-230),(-815,-70,-410),(370,290,-785)),3,0,23⟩
/-- Rotation entry 257 in the panel certificates modulo 61. -/
noncomputable def e61x257 : Entry := ⟨((-385,310,770),(490,770,-65),(670,-385,490)),3,0,26⟩
/-- Rotation entry 258 in the panel certificates modulo 61. -/
noncomputable def e61x258 : Entry := ⟨((470,-710,335),(10,-385,-830),(-785,-430,190)),3,0,36⟩
/-- Rotation entry 259 in the panel certificates modulo 61. -/
noncomputable def e61x259 : Entry := ⟨((-190,370,815),(-865,-290,-70),(230,-785,410)),3,0,42⟩
/-- Rotation entry 260 in the panel certificates modulo 61. -/
noncomputable def e61x260 : Entry := ⟨((-175,-710,-550),(-290,575,-650),(-850,-50,335)),3,0,43⟩
/-- Rotation entry 261 in the panel certificates modulo 61. -/
noncomputable def e61x261 : Entry := ⟨((-50,-850,-335),(-575,290,-650),(-710,-175,550)),3,0,54⟩
/-- Rotation entry 262 in the panel certificates modulo 61. -/
noncomputable def e61x262 : Entry := ⟨((-815,-190,370),(-410,230,-785),(70,-865,-290)),3,0,62⟩
/-- Rotation entry 263 in the panel certificates modulo 61. -/
noncomputable def e61x263 : Entry := ⟨((-435,-360,-720),(792,-45,-456),(144,-840,333)),0,3,18⟩
/-- Rotation entry 264 in the panel certificates modulo 61. -/
noncomputable def e61x264 : Entry := ⟨((-720,-360,435),(-165,-540,-720),(-540,645,-360)),0,0,4⟩
/-- Rotation entry 265 in the panel certificates modulo 61. -/
noncomputable def e61x265 : Entry := ⟨((-360,-780,315),(840,-315,180),(45,-360,-840)),0,0,62⟩
/-- Rotation entry 266 in the panel certificates modulo 61. -/
noncomputable def e61x266 : Entry := ⟨((-50,-575,-710),(850,-290,175),(-335,-650,550)),1,0,23⟩
/-- Rotation entry 267 in the panel certificates modulo 61. -/
noncomputable def e61x267 : Entry := ⟨((190,-545,-710),(-655,410,-490),(-610,-610,305)),1,0,43⟩
/-- Rotation entry 268 in the panel certificates modulo 61. -/
noncomputable def e61x268 : Entry := ⟨((-540,-645,360),(300,216,837),(-675,612,84)),0,6,9⟩
/-- Rotation entry 269 in the panel certificates modulo 61. -/
noncomputable def e61x269 : Entry := ⟨((122,-854,305),(-610,-305,-610),(671,-122,-610)),3,1,0⟩
/-- Rotation entry 270 in the panel certificates modulo 61. -/
noncomputable def e61x270 : Entry := ⟨((-165,-540,720),(540,-645,-360),(720,360,435)),0,0,5⟩
/-- Rotation entry 271 in the panel certificates modulo 61. -/
noncomputable def e61x271 : Entry := ⟨((-710,-470,-335),(385,10,-830),(430,-785,190)),1,0,52⟩
/-- Rotation entry 272 in the panel certificates modulo 61. -/
noncomputable def e61x272 : Entry := ⟨((-850,-335,50),(-290,650,-575),(-175,550,710)),3,0,52⟩
/-- Rotation entry 273 in the panel certificates modulo 61. -/
noncomputable def e61x273 : Entry := ⟨((720,-540,-165),(-132,99,-900),(-549,-732,0)),0,1,18⟩
/-- Rotation entry 274 in the panel certificates modulo 61. -/
noncomputable def e61x274 : Entry := ⟨((-360,-780,-315),(468,99,-780),(699,-468,360)),0,1,36⟩
/-- Rotation entry 275 in the panel certificates modulo 61. -/
noncomputable def e61x275 : Entry := ⟨((-756,-408,315),(-483,756,-180),(180,315,840)),0,1,54⟩
/-- Rotation entry 276 in the panel certificates modulo 61. -/
noncomputable def e61x276 : Entry := ⟨((-360,-315,780),(699,360,468),(-468,780,99)),0,3,38⟩
/-- Rotation entry 277 in the panel certificates modulo 61. -/
noncomputable def e61x277 : Entry := ⟨((0,-732,-549),(-165,540,-720),(-900,-99,132)),0,6,8⟩
/-- Rotation entry 278 in the panel certificates modulo 61. -/
noncomputable def e61x278 : Entry := ⟨((-720,-192,531),(435,360,720),(-360,819,-192)),0,6,18⟩
/-- Rotation entry 279 in the panel certificates modulo 61. -/
noncomputable def e61x279 : Entry := ⟨((-70,-598,689),(-910,95,-10),(65,686,602)),1,6,26⟩
/-- Rotation entry 280 in the panel certificates modulo 61. -/
noncomputable def e61x280 : Entry := ⟨((641,-650,62),(-538,-575,-466),(-370,-290,785)),3,3,23⟩
/-- Rotation entry 281 in the panel certificates modulo 61. -/
noncomputable def e61x281 : Entry := ⟨((-645,-360,-540),(-540,720,165),(360,435,-720)),0,0,26⟩
/-- Rotation entry 282 in the panel certificates modulo 61. -/
noncomputable def e61x282 : Entry := ⟨((-915,0,0),(0,-165,900),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 283 in the panel certificates modulo 61. -/
noncomputable def e61x283 : Entry := ⟨((-360,-780,-315),(840,-315,-180),(-45,360,-840)),0,0,36⟩
/-- Rotation entry 284 in the panel certificates modulo 61. -/
noncomputable def e61x284 : Entry := ⟨((-780,-315,-360),(315,180,-840),(-360,840,45)),0,0,43⟩
/-- Rotation entry 285 in the panel certificates modulo 61. -/
noncomputable def e61x285 : Entry := ⟨((-675,-300,-540),(300,540,-675),(540,-675,-300)),0,0,48⟩
/-- Rotation entry 286 in the panel certificates modulo 61. -/
noncomputable def e61x286 : Entry := ⟨((-360,-45,-840),(-780,360,315),(-315,-840,180)),0,0,52⟩
/-- Rotation entry 287 in the panel certificates modulo 61. -/
noncomputable def e61x287 : Entry := ⟨((-815,-370,190),(70,290,865),(-410,785,-230)),3,0,38⟩
/-- Rotation entry 288 in the panel certificates modulo 61. -/
noncomputable def e61x288 : Entry := ⟨((610,-610,-305),(-545,-190,-710),(-410,-655,490)),3,0,55⟩
/-- Rotation entry 289 in the panel certificates modulo 61. -/
noncomputable def e61x289 : Entry := ⟨((-865,70,290),(190,815,370),(230,-410,785)),3,0,57⟩
/-- Rotation entry 290 in the panel certificates modulo 61. -/
noncomputable def e61x290 : Entry := ⟨((650,-575,290),(335,-50,-850),(-550,-710,-175)),3,0,60⟩
/-- Rotation entry 291 in the panel certificates modulo 61. -/
noncomputable def e61x291 : Entry := ⟨((564,-648,315),(-477,-36,780),(-540,-645,-360)),0,1,8⟩
/-- Rotation entry 292 in the panel certificates modulo 61. -/
noncomputable def e61x292 : Entry := ⟨((-756,-483,180),(-315,180,-840),(-408,756,315)),0,1,42⟩
/-- Rotation entry 293 in the panel certificates modulo 61. -/
noncomputable def e61x293 : Entry := ⟨((-456,45,-792),(-720,360,435),(-333,-840,144)),0,3,8⟩
/-- Rotation entry 294 in the panel certificates modulo 61. -/
noncomputable def e61x294 : Entry := ⟨((-216,45,888),(813,-360,216),(-360,-840,-45)),0,3,42⟩
/-- Rotation entry 295 in the panel certificates modulo 61. -/
noncomputable def e61x295 : Entry := ⟨((-360,-645,540),(-837,216,-300),(84,-612,-675)),0,4,18⟩
/-- Rotation entry 296 in the panel certificates modulo 61. -/
noncomputable def e61x296 : Entry := ⟨((-477,-564,-540),(-36,648,-645),(-780,315,360)),0,4,42⟩
/-- Rotation entry 297 in the panel certificates modulo 61. -/
noncomputable def e61x297 : Entry := ⟨((564,-27,720),(-675,300,540),(-252,-864,165)),0,4,49⟩
/-- Rotation entry 298 in the panel certificates modulo 61. -/
noncomputable def e61x298 : Entry := ⟨((0,-732,-549),(-165,540,-720),(900,99,-132)),0,6,8⟩
/-- Rotation entry 299 in the panel certificates modulo 61. -/
noncomputable def e61x299 : Entry := ⟨((-435,360,720),(720,-192,531),(-360,-819,192)),0,6,15⟩
/-- Rotation entry 300 in the panel certificates modulo 61. -/
noncomputable def e61x300 : Entry := ⟨((315,-180,840),(840,252,-261),(180,-861,-252)),0,6,42⟩
/-- Rotation entry 301 in the panel certificates modulo 61. -/
noncomputable def e61x301 : Entry := ⟨((-840,-45,-360),(180,-840,-315),(-315,-360,780)),0,0,45⟩
/-- Rotation entry 302 in the panel certificates modulo 61. -/
noncomputable def e61x302 : Entry := ⟨((-890,95,190),(95,910,-10),(-190,10,-895)),3,0,15⟩
/-- Rotation entry 303 in the panel certificates modulo 61. -/
noncomputable def e61x303 : Entry := ⟨((-815,-70,-410),(190,-865,-230),(-370,-290,785)),3,0,23⟩
/-- Rotation entry 304 in the panel certificates modulo 61. -/
noncomputable def e61x304 : Entry := ⟨((-865,-290,-70),(-190,370,815),(-230,785,-410)),3,0,42⟩
/-- Rotation entry 305 in the panel certificates modulo 61. -/
noncomputable def e61x305 : Entry := ⟨((-410,-655,490),(610,-610,-305),(545,190,710)),3,0,55⟩
/-- Rotation entry 306 in the panel certificates modulo 61. -/
noncomputable def e61x306 : Entry := ⟨((192,-819,-360),(-531,192,-720),(720,360,-435)),0,1,4⟩
/-- Rotation entry 307 in the panel certificates modulo 61. -/
noncomputable def e61x307 : Entry := ⟨((-477,-36,780),(-564,648,-315),(540,645,360)),0,1,8⟩
/-- Rotation entry 308 in the panel certificates modulo 61. -/
noncomputable def e61x308 : Entry := ⟨((333,-840,-144),(456,45,792),(720,360,-435)),0,3,4⟩
/-- Rotation entry 309 in the panel certificates modulo 61. -/
noncomputable def e61x309 : Entry := ⟨((-477,36,780),(-540,645,-360),(-564,-648,-315)),0,4,4⟩
/-- Rotation entry 310 in the panel certificates modulo 61. -/
noncomputable def e61x310 : Entry := ⟨((-300,216,837),(540,-645,360),(-675,-612,-84)),0,6,4⟩
/-- Rotation entry 311 in the panel certificates modulo 61. -/
noncomputable def e61x311 : Entry := ⟨((-315,180,-840),(780,-315,-360),(-360,-840,-45)),0,0,42⟩
/-- Rotation entry 312 in the panel certificates modulo 61. -/
noncomputable def e61x312 : Entry := ⟨((-531,-192,-720),(192,819,-360),(720,-360,-435)),0,4,8⟩
/-- Rotation entry 313 in the panel certificates modulo 61. -/
noncomputable def e61x313 : Entry := ⟨((-385,-830,-10),(430,-190,-785),(710,-335,470)),3,0,53⟩
/-- Rotation entry 314 in the panel certificates modulo 61. -/
noncomputable def e61x314 : Entry := ⟨((-645,-360,-540),(-648,315,564),(36,-780,477)),0,3,26⟩
/-- Rotation entry 315 in the panel certificates modulo 61. -/
noncomputable def e61x315 : Entry := ⟨((673,-550,286),(286,650,577),(550,335,-650)),3,3,8⟩
/-- Rotation entry 316 in the panel certificates modulo 61. -/
noncomputable def e61x316 : Entry := ⟨((216,-837,300),(-612,84,675),(645,360,540)),0,1,26⟩
/-- Rotation entry 317 in the panel certificates modulo 61. -/
noncomputable def e61x317 : Entry := ⟨((531,192,720),(720,-360,-435),(-192,-819,360)),0,4,8⟩
/-- Rotation entry 318 in the panel certificates modulo 61. -/
noncomputable def e61x318 : Entry := ⟨((540,-720,-165),(732,549,0),(-99,132,-900)),0,4,26⟩
/-- Rotation entry 319 in the panel certificates modulo 61. -/
noncomputable def e61x319 : Entry := ⟨((-840,360,45),(45,216,-888),(-360,-813,-216)),0,6,54⟩
/-- Rotation entry 320 in the panel certificates modulo 61. -/
noncomputable def e61x320 : Entry := ⟨((610,-305,610),(122,854,305),(-671,-122,610)),1,4,0⟩
/-- Rotation entry 321 in the panel certificates modulo 61. -/
noncomputable def e61x321 : Entry := ⟨((-780,315,360),(360,840,45),(315,-180,840)),0,0,42⟩
/-- Rotation entry 322 in the panel certificates modulo 61. -/
noncomputable def e61x322 : Entry := ⟨((-575,-650,-290),(50,335,-850),(-710,550,175)),1,0,58⟩
/-- Rotation entry 323 in the panel certificates modulo 61. -/
noncomputable def e61x323 : Entry := ⟨((-190,-785,-430),(-335,470,-710),(-830,-10,385)),3,0,58⟩
/-- Rotation entry 324 in the panel certificates modulo 61. -/
noncomputable def e61x324 : Entry := ⟨((477,-564,540),(780,315,-360),(-36,-648,-645)),0,1,53⟩
/-- Rotation entry 325 in the panel certificates modulo 61. -/
noncomputable def e61x325 : Entry := ⟨((-720,-333,-456),(435,144,-792),(-360,840,-45)),0,6,53⟩
/-- Rotation entry 326 in the panel certificates modulo 61. -/
noncomputable def e61x326 : Entry := ⟨((175,-850,-290),(-14,-298,865),(-898,-161,-70)),3,4,8⟩
/-- Rotation entry 327 in the panel certificates modulo 61. -/
noncomputable def e61x327 : Entry := ⟨((494,-767,-70),(770,490,65),(-17,-94,910)),3,4,18⟩
/-- Rotation entry 328 in the panel certificates modulo 61. -/
noncomputable def e61x328 : Entry := ⟨((-430,-385,710),(-190,830,335),(785,-10,470)),1,0,49⟩
/-- Rotation entry 329 in the panel certificates modulo 61. -/
noncomputable def e61x329 : Entry := ⟨((-830,385,10),(335,710,470),(-190,-430,785)),1,0,55⟩
/-- Rotation entry 330 in the panel certificates modulo 61. -/
noncomputable def e61x330 : Entry := ⟨((-655,-490,410),(-190,710,545),(-610,305,-610)),1,0,57⟩
/-- Rotation entry 331 in the panel certificates modulo 61. -/
noncomputable def e61x331 : Entry := ⟨((192,-819,-360),(720,360,-435),(-531,192,-720)),0,1,4⟩
/-- Rotation entry 332 in the panel certificates modulo 61. -/
noncomputable def e61x332 : Entry := ⟨((-732,549,0),(0,0,915),(-549,-732,0)),0,1,0⟩
/-- Rotation entry 333 in the panel certificates modulo 61. -/
noncomputable def e61x333 : Entry := ⟨((165,0,900),(900,0,-165),(0,-915,0)),0,0,6⟩
/-- Rotation entry 334 in the panel certificates modulo 61. -/
noncomputable def e61x334 : Entry := ⟨((-385,10,830),(430,785,190),(-710,470,-335)),3,0,39⟩
/-- Rotation entry 335 in the panel certificates modulo 61. -/
noncomputable def e61x335 : Entry := ⟨((540,-645,360),(-720,-360,435),(-165,-540,-720)),0,0,4⟩
/-- Rotation entry 336 in the panel certificates modulo 61. -/
noncomputable def e61x336 : Entry := ⟨((540,-645,-360),(-165,-540,720),(-720,-360,-435)),0,0,5⟩
/-- Rotation entry 337 in the panel certificates modulo 61. -/
noncomputable def e61x337 : Entry := ⟨((-540,-165,-720),(360,720,-435),(-645,540,360)),0,0,21⟩
/-- Rotation entry 338 in the panel certificates modulo 61. -/
noncomputable def e61x338 : Entry := ⟨((-360,45,-840),(-315,840,180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 339 in the panel certificates modulo 61. -/
noncomputable def e61x339 : Entry := ⟨((-315,-180,-840),(360,-840,45),(-780,-315,360)),0,0,53⟩
/-- Rotation entry 340 in the panel certificates modulo 61. -/
noncomputable def e61x340 : Entry := ⟨((-699,-468,360),(-360,780,315),(-468,99,-780)),0,4,37⟩
/-- Rotation entry 341 in the panel certificates modulo 61. -/
noncomputable def e61x341 : Entry := ⟨((-732,0,-549),(0,915,0),(549,0,-732)),0,3,0⟩
/-- Rotation entry 342 in the panel certificates modulo 61. -/
noncomputable def e61x342 : Entry := ⟨((-720,-360,435),(540,-645,360),(165,540,720)),0,0,4⟩
/-- Rotation entry 343 in the panel certificates modulo 61. -/
noncomputable def e61x343 : Entry := ⟨((-720,-435,-360),(-165,720,-540),(540,-360,-645)),0,0,10⟩
/-- Rotation entry 344 in the panel certificates modulo 61. -/
noncomputable def e61x344 : Entry := ⟨((-540,-675,300),(675,-300,540),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 345 in the panel certificates modulo 61. -/
noncomputable def e61x345 : Entry := ⟨((-230,-865,190),(-785,290,370),(410,70,815)),3,0,2⟩
/-- Rotation entry 346 in the panel certificates modulo 61. -/
noncomputable def e61x346 : Entry := ⟨((-190,-710,545),(-655,490,410),(-610,-305,-610)),3,0,46⟩
/-- Rotation entry 347 in the panel certificates modulo 61. -/
noncomputable def e61x347 : Entry := ⟨((99,-732,540),(-132,-549,-720),(-900,0,165)),0,4,6⟩
/-- Rotation entry 348 in the panel certificates modulo 61. -/
noncomputable def e61x348 : Entry := ⟨((-756,408,315),(180,-315,840),(-483,-756,-180)),0,4,41⟩
/-- Rotation entry 349 in the panel certificates modulo 61. -/
noncomputable def e61x349 : Entry := ⟨((-675,-300,540),(540,-675,300),(300,540,675)),0,0,32⟩
/-- Rotation entry 350 in the panel certificates modulo 61. -/
noncomputable def e61x350 : Entry := ⟨((-840,180,315),(45,840,-360),(360,315,780)),0,0,60⟩
/-- Rotation entry 351 in the panel certificates modulo 61. -/
noncomputable def e61x351 : Entry := ⟨((-610,122,671),(-610,305,-610),(305,854,122)),1,5,0⟩
/-- Rotation entry 352 in the panel certificates modulo 61. -/
noncomputable def e61x352 : Entry := ⟨((610,122,671),(610,305,-610),(-305,854,122)),4,5,0⟩
/-- Rotation entry 353 in the panel certificates modulo 61. -/
noncomputable def e61x353 : Entry := ⟨((165,720,-540),(720,-435,-360),(540,360,645)),0,0,3⟩
/-- Rotation entry 354 in the panel certificates modulo 61. -/
noncomputable def e61x354 : Entry := ⟨((-540,360,645),(165,-720,540),(-720,-435,-360)),0,0,10⟩
/-- Rotation entry 355 in the panel certificates modulo 61. -/
noncomputable def e61x355 : Entry := ⟨((-435,720,360),(-360,-540,645),(720,165,540)),0,0,13⟩
/-- Rotation entry 356 in the panel certificates modulo 61. -/
noncomputable def e61x356 : Entry := ⟨((720,540,-165),(-435,360,-720),(-360,645,540)),0,0,16⟩
/-- Rotation entry 357 in the panel certificates modulo 61. -/
noncomputable def e61x357 : Entry := ⟨((-720,540,-165),(435,360,-720),(360,645,540)),0,0,17⟩
/-- Rotation entry 358 in the panel certificates modulo 61. -/
noncomputable def e61x358 : Entry := ⟨((435,720,360),(360,-540,645),(-720,165,540)),0,0,20⟩
/-- Rotation entry 359 in the panel certificates modulo 61. -/
noncomputable def e61x359 : Entry := ⟨((-645,540,360),(-360,-720,435),(540,165,720)),0,0,21⟩
/-- Rotation entry 360 in the panel certificates modulo 61. -/
noncomputable def e61x360 : Entry := ⟨((-540,-165,720),(645,-540,360),(360,720,435)),0,0,22⟩
/-- Rotation entry 361 in the panel certificates modulo 61. -/
noncomputable def e61x361 : Entry := ⟨((540,720,165),(645,-360,-540),(360,-435,720)),0,0,23⟩
/-- Rotation entry 362 in the panel certificates modulo 61. -/
noncomputable def e61x362 : Entry := ⟨((-360,435,720),(-540,-720,165),(-645,360,-540)),0,0,24⟩
/-- Rotation entry 363 in the panel certificates modulo 61. -/
noncomputable def e61x363 : Entry := ⟨((360,435,720),(540,-720,165),(645,360,-540)),0,0,25⟩
/-- Rotation entry 364 in the panel certificates modulo 61. -/
noncomputable def e61x364 : Entry := ⟨((-540,720,165),(-645,-360,-540),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 365 in the panel certificates modulo 61. -/
noncomputable def e61x365 : Entry := ⟨((540,-165,720),(-645,-540,360),(-360,720,435)),0,0,27⟩
/-- Rotation entry 366 in the panel certificates modulo 61. -/
noncomputable def e61x366 : Entry := ⟨((645,540,360),(360,-720,435),(-540,165,720)),0,0,28⟩
/-- Rotation entry 367 in the panel certificates modulo 61. -/
noncomputable def e61x367 : Entry := ⟨((0,165,900),(915,0,0),(0,900,-165)),0,0,29⟩
/-- Rotation entry 368 in the panel certificates modulo 61. -/
noncomputable def e61x368 : Entry := ⟨((-540,300,675),(-675,-540,-300),(-300,675,-540)),0,0,31⟩
/-- Rotation entry 369 in the panel certificates modulo 61. -/
noncomputable def e61x369 : Entry := ⟨((540,300,675),(675,-540,-300),(300,675,-540)),0,0,34⟩
/-- Rotation entry 370 in the panel certificates modulo 61. -/
noncomputable def e61x370 : Entry := ⟨((-45,840,360),(-360,315,-780),(-840,-180,315)),0,0,35⟩
/-- Rotation entry 371 in the panel certificates modulo 61. -/
noncomputable def e61x371 : Entry := ⟨((360,780,315),(-45,360,-840),(-840,315,180)),0,0,36⟩
/-- Rotation entry 372 in the panel certificates modulo 61. -/
noncomputable def e61x372 : Entry := ⟨((-360,780,315),(45,360,-840),(840,315,180)),0,0,37⟩
/-- Rotation entry 373 in the panel certificates modulo 61. -/
noncomputable def e61x373 : Entry := ⟨((45,840,360),(360,315,-780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 374 in the panel certificates modulo 61. -/
noncomputable def e61x374 : Entry := ⟨((-315,840,180),(-360,45,-840),(780,360,-315)),0,0,39⟩
/-- Rotation entry 375 in the panel certificates modulo 61. -/
noncomputable def e61x375 : Entry := ⟨((315,840,180),(360,45,-840),(-780,360,-315)),0,0,46⟩
/-- Rotation entry 376 in the panel certificates modulo 61. -/
noncomputable def e61x376 : Entry := ⟨((-780,360,315),(-360,-45,-840),(315,840,-180)),0,0,52⟩
/-- Rotation entry 377 in the panel certificates modulo 61. -/
noncomputable def e61x377 : Entry := ⟨((840,-315,180),(-360,-780,315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 378 in the panel certificates modulo 61. -/
noncomputable def e61x378 : Entry := ⟨((710,575,50),(-175,290,-850),(-550,650,335)),1,0,2⟩
/-- Rotation entry 379 in the panel certificates modulo 61. -/
noncomputable def e61x379 : Entry := ⟨((-770,310,385),(-490,-385,-670),(-65,-770,490)),1,0,11⟩
/-- Rotation entry 380 in the panel certificates modulo 61. -/
noncomputable def e61x380 : Entry := ⟨((-545,-410,610),(-710,490,-305),(190,655,610)),1,0,12⟩
/-- Rotation entry 381 in the panel certificates modulo 61. -/
noncomputable def e61x381 : Entry := ⟨((-95,10,910),(-890,190,-95),(-190,-895,-10)),1,0,14⟩
/-- Rotation entry 382 in the panel certificates modulo 61. -/
noncomputable def e61x382 : Entry := ⟨((-410,655,490),(610,610,-305),(-545,190,-710)),1,0,44⟩
/-- Rotation entry 383 in the panel certificates modulo 61. -/
noncomputable def e61x383 : Entry := ⟨((335,470,710),(-190,785,-430),(830,-10,-385)),1,0,45⟩
/-- Rotation entry 384 in the panel certificates modulo 61. -/
noncomputable def e61x384 : Entry := ⟨((335,830,-190),(-470,10,-785),(-710,385,430)),1,0,47⟩
/-- Rotation entry 385 in the panel certificates modulo 61. -/
noncomputable def e61x385 : Entry := ⟨((70,910,-65),(65,-70,-910),(910,-65,70)),1,0,50⟩
/-- Rotation entry 386 in the panel certificates modulo 61. -/
noncomputable def e61x386 : Entry := ⟨((-410,490,655),(-545,-710,190),(610,-305,610)),1,0,51⟩
/-- Rotation entry 387 in the panel certificates modulo 61. -/
noncomputable def e61x387 : Entry := ⟨((230,785,410),(-865,290,-70),(-190,-370,815)),1,0,53⟩
/-- Rotation entry 388 in the panel certificates modulo 61. -/
noncomputable def e61x388 : Entry := ⟨((-175,710,-550),(-850,50,335),(290,575,650)),1,0,56⟩
/-- Rotation entry 389 in the panel certificates modulo 61. -/
noncomputable def e61x389 : Entry := ⟨((575,650,290),(710,-550,-175),(50,335,-850)),1,0,58⟩
/-- Rotation entry 390 in the panel certificates modulo 61. -/
noncomputable def e61x390 : Entry := ⟨((-10,-385,830),(-470,-710,-335),(785,-430,-190)),1,0,59⟩
/-- Rotation entry 391 in the panel certificates modulo 61. -/
noncomputable def e61x391 : Entry := ⟨((545,-410,610),(710,490,-305),(-190,655,610)),4,0,1⟩
/-- Rotation entry 392 in the panel certificates modulo 61. -/
noncomputable def e61x392 : Entry := ⟨((770,310,385),(490,-385,-670),(65,-770,490)),4,0,2⟩
/-- Rotation entry 393 in the panel certificates modulo 61. -/
noncomputable def e61x393 : Entry := ⟨((-710,575,50),(175,290,-850),(550,650,335)),4,0,11⟩
/-- Rotation entry 394 in the panel certificates modulo 61. -/
noncomputable def e61x394 : Entry := ⟨((770,-65,490),(385,-490,-670),(310,770,-385)),4,0,14⟩
/-- Rotation entry 395 in the panel certificates modulo 61. -/
noncomputable def e61x395 : Entry := ⟨((95,10,910),(890,190,-95),(190,-895,-10)),4,0,19⟩
/-- Rotation entry 396 in the panel certificates modulo 61. -/
noncomputable def e61x396 : Entry := ⟨((-335,470,710),(190,785,-430),(-830,-10,-385)),4,0,40⟩
/-- Rotation entry 397 in the panel certificates modulo 61. -/
noncomputable def e61x397 : Entry := ⟨((410,655,490),(-610,610,-305),(545,190,-710)),4,0,41⟩
/-- Rotation entry 398 in the panel certificates modulo 61. -/
noncomputable def e61x398 : Entry := ⟨((430,-190,785),(-710,335,470),(385,830,-10)),4,0,43⟩
/-- Rotation entry 399 in the panel certificates modulo 61. -/
noncomputable def e61x399 : Entry := ⟨((-70,910,-65),(-65,-70,-910),(-910,-65,70)),4,0,47⟩
/-- Rotation entry 400 in the panel certificates modulo 61. -/
noncomputable def e61x400 : Entry := ⟨((-335,830,-190),(470,10,-785),(710,385,430)),4,0,50⟩
/-- Rotation entry 401 in the panel certificates modulo 61. -/
noncomputable def e61x401 : Entry := ⟨((-575,650,290),(-710,-550,-175),(-50,335,-850)),4,0,51⟩
/-- Rotation entry 402 in the panel certificates modulo 61. -/
noncomputable def e61x402 : Entry := ⟨((190,-370,815),(230,-785,-410),(865,290,-70)),4,0,56⟩
/-- Rotation entry 403 in the panel certificates modulo 61. -/
noncomputable def e61x403 : Entry := ⟨((410,490,655),(545,-710,190),(-610,-305,610)),4,0,58⟩
/-- Rotation entry 404 in the panel certificates modulo 61. -/
noncomputable def e61x404 : Entry := ⟨((335,850,-50),(650,-290,-575),(-550,175,-710)),4,0,59⟩
/-- Rotation entry 405 in the panel certificates modulo 61. -/
noncomputable def e61x405 : Entry := ⟨((-165,900,0),(-540,-99,732),(720,132,549)),0,6,12⟩
/-- Rotation entry 406 in the panel certificates modulo 61. -/
noncomputable def e61x406 : Entry := ⟨((315,-360,780),(-780,-468,99),(-360,699,468)),0,6,40⟩
/-- Rotation entry 407 in the panel certificates modulo 61. -/
noncomputable def e61x407 : Entry := ⟨((-315,780,360),(-780,-99,-468),(360,468,-699)),0,6,41⟩
/-- Rotation entry 408 in the panel certificates modulo 61. -/
noncomputable def e61x408 : Entry := ⟨((315,780,360),(780,-99,-468),(-360,468,-699)),0,6,44⟩
/-- Rotation entry 409 in the panel certificates modulo 61. -/
noncomputable def e61x409 : Entry := ⟨((-315,-360,780),(780,-468,99),(360,699,468)),0,6,45⟩
/-- Rotation entry 410 in the panel certificates modulo 61. -/
noncomputable def e61x410 : Entry := ⟨((-360,840,-45),(-720,-333,-456),(-435,-144,792)),0,6,53⟩
/-- Rotation entry 411 in the panel certificates modulo 61. -/
noncomputable def e61x411 : Entry := ⟨((-310,770,-385),(385,-242,-794),(770,431,242)),1,6,19⟩
/-- Rotation entry 412 in the panel certificates modulo 61. -/
noncomputable def e61x412 : Entry := ⟨((-470,367,694),(10,-806,433),(-785,-230,-410)),1,6,54⟩
/-- Rotation entry 413 in the panel certificates modulo 61. -/
noncomputable def e61x413 : Entry := ⟨((540,-360,645),(165,-720,-540),(-720,-435,360)),0,0,11⟩
/-- Rotation entry 414 in the panel certificates modulo 61. -/
noncomputable def e61x414 : Entry := ⟨((645,360,540),(-540,720,165),(360,435,-720)),0,0,26⟩
/-- Rotation entry 415 in the panel certificates modulo 61. -/
noncomputable def e61x415 : Entry := ⟨((360,-840,45),(-780,-315,360),(315,180,840)),0,0,53⟩
/-- Rotation entry 416 in the panel certificates modulo 61. -/
noncomputable def e61x416 : Entry := ⟨((180,315,840),(315,780,-360),(-840,360,45)),0,0,54⟩
/-- Rotation entry 417 in the panel certificates modulo 61. -/
noncomputable def e61x417 : Entry := ⟨((-180,315,840),(-315,780,-360),(840,360,45)),0,0,55⟩
/-- Rotation entry 418 in the panel certificates modulo 61. -/
noncomputable def e61x418 : Entry := ⟨((780,-315,360),(-360,-840,45),(315,-180,-840)),0,0,56⟩
/-- Rotation entry 419 in the panel certificates modulo 61. -/
noncomputable def e61x419 : Entry := ⟨((-310,-385,770),(-385,-670,-490),(770,-490,65)),1,0,16⟩
/-- Rotation entry 420 in the panel certificates modulo 61. -/
noncomputable def e61x420 : Entry := ⟨((190,10,895),(-95,910,10),(-890,-95,190)),1,0,17⟩
/-- Rotation entry 421 in the panel certificates modulo 61. -/
noncomputable def e61x421 : Entry := ⟨((385,-770,310),(-490,65,770),(670,490,385)),1,0,27⟩
/-- Rotation entry 422 in the panel certificates modulo 61. -/
noncomputable def e61x422 : Entry := ⟨((370,-815,190),(290,-70,-865),(-785,-410,-230)),1,0,40⟩
/-- Rotation entry 423 in the panel certificates modulo 61. -/
noncomputable def e61x423 : Entry := ⟨((50,-850,335),(-575,-290,-650),(-710,175,550)),1,0,41⟩
/-- Rotation entry 424 in the panel certificates modulo 61. -/
noncomputable def e61x424 : Entry := ⟨((610,-305,610),(410,-490,-655),(-545,-710,190)),1,0,51⟩
/-- Rotation entry 425 in the panel certificates modulo 61. -/
noncomputable def e61x425 : Entry := ⟨((710,-550,-175),(575,650,290),(-50,-335,850)),1,0,58⟩
/-- Rotation entry 426 in the panel certificates modulo 61. -/
noncomputable def e61x426 : Entry := ⟨((900,-165,0),(99,540,-732),(132,720,549)),0,3,1⟩
/-- Rotation entry 427 in the panel certificates modulo 61. -/
noncomputable def e61x427 : Entry := ⟨((252,165,864),(-564,720,27),(675,540,-300)),0,3,50⟩
/-- Rotation entry 428 in the panel certificates modulo 61. -/
noncomputable def e61x428 : Entry := ⟨((-529,-190,722),(-190,890,95),(-722,-95,-554)),1,3,3⟩
/-- Rotation entry 429 in the panel certificates modulo 61. -/
noncomputable def e61x429 : Entry := ⟨((-290,-785,370),(865,-230,190),(-70,410,815)),1,0,20⟩
/-- Rotation entry 430 in the panel certificates modulo 61. -/
noncomputable def e61x430 : Entry := ⟨((-70,-865,290),(-410,-230,-785),(815,-190,-370)),1,0,37⟩
/-- Rotation entry 431 in the panel certificates modulo 61. -/
noncomputable def e61x431 : Entry := ⟨((36,780,477),(-645,360,-540),(-648,-315,564)),0,3,24⟩
/-- Rotation entry 432 in the panel certificates modulo 61. -/
noncomputable def e61x432 : Entry := ⟨((-192,-720,531),(-360,-435,-720),(-819,360,192)),0,3,25⟩
/-- Rotation entry 433 in the panel certificates modulo 61. -/
noncomputable def e61x433 : Entry := ⟨((-540,-720,165),(-360,435,720),(645,-360,540)),0,0,24⟩
/-- Rotation entry 434 in the panel certificates modulo 61. -/
noncomputable def e61x434 : Entry := ⟨((0,165,900),(-915,0,0),(0,900,-165)),0,0,29⟩
/-- Rotation entry 435 in the panel certificates modulo 61. -/
noncomputable def e61x435 : Entry := ⟨((540,300,675),(300,675,-540),(675,-540,-300)),0,0,34⟩
/-- Rotation entry 436 in the panel certificates modulo 61. -/
noncomputable def e61x436 : Entry := ⟨((410,-70,815),(-785,-290,370),(-230,865,190)),1,0,10⟩
/-- Rotation entry 437 in the panel certificates modulo 61. -/
noncomputable def e61x437 : Entry := ⟨((290,-850,-175),(650,335,-550),(575,50,710)),1,0,15⟩
/-- Rotation entry 438 in the panel certificates modulo 61. -/
noncomputable def e61x438 : Entry := ⟨((670,490,385),(-490,65,770),(385,-770,310)),1,0,27⟩
/-- Rotation entry 439 in the panel certificates modulo 61. -/
noncomputable def e61x439 : Entry := ⟨((95,-190,890),(-910,-10,95),(-10,-895,-190)),1,0,28⟩
/-- Rotation entry 440 in the panel certificates modulo 61. -/
noncomputable def e61x440 : Entry := ⟨((-385,-430,710),(-830,190,-335),(-10,785,470)),1,0,31⟩
/-- Rotation entry 441 in the panel certificates modulo 61. -/
noncomputable def e61x441 : Entry := ⟨((910,70,-65),(-65,910,70),(70,-65,910)),1,0,33⟩
/-- Rotation entry 442 in the panel certificates modulo 61. -/
noncomputable def e61x442 : Entry := ⟨((-70,-910,65),(65,-70,-910),(910,-65,70)),1,0,50⟩
/-- Rotation entry 443 in the panel certificates modulo 61. -/
noncomputable def e61x443 : Entry := ⟨((-564,-315,648),(-540,-360,-645),(477,-780,36)),0,2,3⟩
/-- Rotation entry 444 in the panel certificates modulo 61. -/
noncomputable def e61x444 : Entry := ⟨((-699,360,468),(-468,-780,-99),(360,-315,780)),0,2,35⟩
/-- Rotation entry 445 in the panel certificates modulo 61. -/
noncomputable def e61x445 : Entry := ⟨((840,-360,45),(-333,-720,456),(144,435,792)),0,2,44⟩
/-- Rotation entry 446 in the panel certificates modulo 61. -/
noncomputable def e61x446 : Entry := ⟨((813,-360,-216),(360,840,-45),(216,-45,888)),0,2,56⟩
/-- Rotation entry 447 in the panel certificates modulo 61. -/
noncomputable def e61x447 : Entry := ⟨((410,-70,815),(230,-865,-190),(785,290,-370)),1,0,10⟩
/-- Rotation entry 448 in the panel certificates modulo 61. -/
noncomputable def e61x448 : Entry := ⟨((370,-815,190),(290,-70,-865),(785,410,230)),1,0,40⟩
/-- Rotation entry 449 in the panel certificates modulo 61. -/
noncomputable def e61x449 : Entry := ⟨((290,575,650),(-850,50,335),(-175,710,-550)),1,0,56⟩
/-- Rotation entry 450 in the panel certificates modulo 61. -/
noncomputable def e61x450 : Entry := ⟨((-410,-70,815),(-230,-865,-190),(-785,290,-370)),4,0,3⟩
/-- Rotation entry 451 in the panel certificates modulo 61. -/
noncomputable def e61x451 : Entry := ⟨((-190,10,895),(95,910,10),(890,-95,190)),4,0,16⟩
/-- Rotation entry 452 in the panel certificates modulo 61. -/
noncomputable def e61x452 : Entry := ⟨((310,-385,770),(385,-670,-490),(-770,-490,65)),4,0,17⟩
/-- Rotation entry 453 in the panel certificates modulo 61. -/
noncomputable def e61x453 : Entry := ⟨((370,785,290),(190,230,-865),(815,-410,70)),4,0,27⟩
/-- Rotation entry 454 in the panel certificates modulo 61. -/
noncomputable def e61x454 : Entry := ⟨((305,610,610),(710,190,-545),(-490,655,-410)),4,0,37⟩
/-- Rotation entry 455 in the panel certificates modulo 61. -/
noncomputable def e61x455 : Entry := ⟨((-190,-815,370),(230,-410,-785),(865,-70,290)),4,0,39⟩
/-- Rotation entry 456 in the panel certificates modulo 61. -/
noncomputable def e61x456 : Entry := ⟨((-50,-850,335),(575,-290,-650),(710,175,550)),4,0,44⟩
/-- Rotation entry 457 in the panel certificates modulo 61. -/
noncomputable def e61x457 : Entry := ⟨((-230,785,410),(865,290,-70),(190,-370,815)),4,0,56⟩
/-- Rotation entry 458 in the panel certificates modulo 61. -/
noncomputable def e61x458 : Entry := ⟨((-610,-305,610),(-410,-490,-655),(545,-710,190)),4,0,58⟩
/-- Rotation entry 459 in the panel certificates modulo 61. -/
noncomputable def e61x459 : Entry := ⟨((564,-315,648),(540,-360,-645),(-477,-780,36)),0,3,10⟩
/-- Rotation entry 460 in the panel certificates modulo 61. -/
noncomputable def e61x460 : Entry := ⟨((-99,540,732),(-132,720,-549),(900,165,0)),0,3,12⟩
/-- Rotation entry 461 in the panel certificates modulo 61. -/
noncomputable def e61x461 : Entry := ⟨((612,-675,84),(645,540,-360),(216,300,837)),0,3,27⟩
/-- Rotation entry 462 in the panel certificates modulo 61. -/
noncomputable def e61x462 : Entry := ⟨((675,-540,300),(612,645,-216),(-84,360,837)),0,3,47⟩
/-- Rotation entry 463 in the panel certificates modulo 61. -/
noncomputable def e61x463 : Entry := ⟨((315,360,780),(564,540,-477),(-648,645,-36)),0,3,51⟩
/-- Rotation entry 464 in the panel certificates modulo 61. -/
noncomputable def e61x464 : Entry := ⟨((-180,-840,315),(-756,315,408),(483,180,756)),0,3,58⟩
/-- Rotation entry 465 in the panel certificates modulo 61. -/
noncomputable def e61x465 : Entry := ⟨((850,-335,-50),(337,850,34),(34,-50,913)),1,3,39⟩
/-- Rotation entry 466 in the panel certificates modulo 61. -/
noncomputable def e61x466 : Entry := ⟨((192,-360,819),(531,720,192),(720,-435,-360)),0,3,3⟩
/-- Rotation entry 467 in the panel certificates modulo 61. -/
noncomputable def e61x467 : Entry := ⟨((-192,-720,531),(-819,360,192),(-360,-435,-720)),0,3,25⟩
/-- Rotation entry 468 in the panel certificates modulo 61. -/
noncomputable def e61x468 : Entry := ⟨((-216,-360,813),(45,-840,-360),(-888,45,-216)),0,3,35⟩
/-- Rotation entry 469 in the panel certificates modulo 61. -/
noncomputable def e61x469 : Entry := ⟨((99,780,468),(-468,-360,699),(780,-315,360)),0,3,56⟩
/-- Rotation entry 470 in the panel certificates modulo 61. -/
noncomputable def e61x470 : Entry := ⟨((-540,300,675),(-300,675,-540),(-675,-540,-300)),0,0,31⟩
/-- Rotation entry 471 in the panel certificates modulo 61. -/
noncomputable def e61x471 : Entry := ⟨((-360,-840,45),(780,-315,360),(-315,180,840)),0,0,56⟩
/-- Rotation entry 472 in the panel certificates modulo 61. -/
noncomputable def e61x472 : Entry := ⟨((410,-610,545),(655,610,190),(490,-305,-710)),1,0,6⟩
/-- Rotation entry 473 in the panel certificates modulo 61. -/
noncomputable def e61x473 : Entry := ⟨((99,540,732),(132,720,-549),(-900,165,0)),0,2,1⟩
/-- Rotation entry 474 in the panel certificates modulo 61. -/
noncomputable def e61x474 : Entry := ⟨((-36,780,477),(645,360,-540),(648,-315,564)),0,2,25⟩
/-- Rotation entry 475 in the panel certificates modulo 61. -/
noncomputable def e61x475 : Entry := ⟨((-531,-720,-192),(720,-435,-360),(192,-360,819)),0,3,3⟩
/-- Rotation entry 476 in the panel certificates modulo 61. -/
noncomputable def e61x476 : Entry := ⟨((-612,-675,-84),(645,-540,-360),(216,-300,837)),0,3,21⟩
/-- Rotation entry 477 in the panel certificates modulo 61. -/
noncomputable def e61x477 : Entry := ⟨((881,-190,158),(-50,-710,-575),(-242,-545,694)),1,2,21⟩
/-- Rotation entry 478 in the panel certificates modulo 61. -/
noncomputable def e61x478 : Entry := ⟨((-622,-10,671),(-655,-190,-610),(146,-895,122)),1,3,1⟩
/-- Rotation entry 479 in the panel certificates modulo 61. -/
noncomputable def e61x479 : Entry := ⟨((682,-545,274),(610,610,-305),(1,-410,-818)),1,3,44⟩
/-- Rotation entry 480 in the panel certificates modulo 61. -/
noncomputable def e61x480 : Entry := ⟨((-230,-865,-190),(-410,-70,815),(785,-290,370)),4,0,3⟩
/-- Rotation entry 481 in the panel certificates modulo 61. -/
noncomputable def e61x481 : Entry := ⟨((895,-190,-10),(10,95,-910),(-190,-890,-95)),4,0,10⟩
/-- Rotation entry 482 in the panel certificates modulo 61. -/
noncomputable def e61x482 : Entry := ⟨((374,-815,-182),(518,70,751),(-655,-410,490)),4,3,42⟩
/-- Rotation entry 483 in the panel certificates modulo 61. -/
noncomputable def e61x483 : Entry := ⟨((540,360,645),(-165,-720,540),(720,-435,-360)),0,0,3⟩
/-- Rotation entry 484 in the panel certificates modulo 61. -/
noncomputable def e61x484 : Entry := ⟨((-165,720,-540),(-720,-435,-360),(-540,360,645)),0,0,10⟩
/-- Rotation entry 485 in the panel certificates modulo 61. -/
noncomputable def e61x485 : Entry := ⟨((780,360,315),(360,-45,-840),(-315,840,-180)),0,0,57⟩
/-- Rotation entry 486 in the panel certificates modulo 61. -/
noncomputable def e61x486 : Entry := ⟨((-840,-315,180),(360,-780,315),(45,360,840)),0,0,59⟩
/-- Rotation entry 487 in the panel certificates modulo 61. -/
noncomputable def e61x487 : Entry := ⟨((-770,-65,490),(-385,-490,-670),(-310,770,-385)),1,0,19⟩
/-- Rotation entry 488 in the panel certificates modulo 61. -/
noncomputable def e61x488 : Entry := ⟨((-430,-190,785),(710,335,470),(-385,830,-10)),1,0,42⟩
/-- Rotation entry 489 in the panel certificates modulo 61. -/
noncomputable def e61x489 : Entry := ⟨((-190,-370,815),(-230,-785,-410),(-865,290,-70)),1,0,53⟩
/-- Rotation entry 490 in the panel certificates modulo 61. -/
noncomputable def e61x490 : Entry := ⟨((-335,850,-50),(-650,-290,-575),(550,175,-710)),1,0,62⟩
/-- Rotation entry 491 in the panel certificates modulo 61. -/
noncomputable def e61x491 : Entry := ⟨((175,710,-550),(850,50,335),(-290,575,650)),4,0,53⟩
/-- Rotation entry 492 in the panel certificates modulo 61. -/
noncomputable def e61x492 : Entry := ⟨((10,-385,830),(470,-710,-335),(-785,-430,-190)),4,0,62⟩
/-- Rotation entry 493 in the panel certificates modulo 61. -/
noncomputable def e61x493 : Entry := ⟨((165,900,0),(540,-99,732),(-720,132,549)),0,6,1⟩
/-- Rotation entry 494 in the panel certificates modulo 61. -/
noncomputable def e61x494 : Entry := ⟨((360,840,-45),(720,-333,-456),(435,-144,792)),0,6,56⟩
/-- Rotation entry 495 in the panel certificates modulo 61. -/
noncomputable def e61x495 : Entry := ⟨((310,770,-385),(-385,-242,-794),(-770,431,242)),4,6,14⟩
/-- Rotation entry 496 in the panel certificates modulo 61. -/
noncomputable def e61x496 : Entry := ⟨((470,367,694),(-10,-806,433),(785,-230,-410)),4,6,55⟩
/-- Rotation entry 497 in the panel certificates modulo 61. -/
noncomputable def e61x497 : Entry := ⟨((-540,-360,645),(-165,-720,-540),(720,-435,360)),0,0,2⟩
/-- Rotation entry 498 in the panel certificates modulo 61. -/
noncomputable def e61x498 : Entry := ⟨((-645,360,540),(540,720,165),(-360,435,-720)),0,0,23⟩
/-- Rotation entry 499 in the panel certificates modulo 61. -/
noncomputable def e61x499 : Entry := ⟨((-540,720,165),(645,360,540),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 500 in the panel certificates modulo 61. -/
noncomputable def e61x500 : Entry := ⟨((-370,785,290),(-190,230,-865),(-815,-410,70)),1,0,22⟩
/-- Rotation entry 501 in the panel certificates modulo 61. -/
noncomputable def e61x501 : Entry := ⟨((-305,610,610),(-710,190,-545),(490,655,-410)),1,0,36⟩
/-- Rotation entry 502 in the panel certificates modulo 61. -/
noncomputable def e61x502 : Entry := ⟨((190,-815,370),(-230,-410,-785),(-865,-70,290)),1,0,46⟩
/-- Rotation entry 503 in the panel certificates modulo 61. -/
noncomputable def e61x503 : Entry := ⟨((70,-865,290),(410,-230,-785),(-815,-190,-370)),4,0,36⟩
/-- Rotation entry 504 in the panel certificates modulo 61. -/
noncomputable def e61x504 : Entry := ⟨((-370,-815,190),(-290,-70,-865),(-785,410,230)),4,0,45⟩
/-- Rotation entry 505 in the panel certificates modulo 61. -/
noncomputable def e61x505 : Entry := ⟨((-290,575,650),(850,50,335),(175,710,-550)),4,0,53⟩
/-- Rotation entry 506 in the panel certificates modulo 61. -/
noncomputable def e61x506 : Entry := ⟨((-900,-165,0),(-99,540,-732),(-132,720,549)),0,2,12⟩
/-- Rotation entry 507 in the panel certificates modulo 61. -/
noncomputable def e61x507 : Entry := ⟨((-612,-675,84),(-645,540,-360),(-216,300,837)),0,2,22⟩
/-- Rotation entry 508 in the panel certificates modulo 61. -/
noncomputable def e61x508 : Entry := ⟨((-252,165,864),(564,720,27),(-675,540,-300)),0,2,47⟩
/-- Rotation entry 509 in the panel certificates modulo 61. -/
noncomputable def e61x509 : Entry := ⟨((-675,-540,300),(-612,645,-216),(84,360,837)),0,2,50⟩
/-- Rotation entry 510 in the panel certificates modulo 61. -/
noncomputable def e61x510 : Entry := ⟨((180,-840,315),(756,315,408),(-483,180,756)),0,2,51⟩
/-- Rotation entry 511 in the panel certificates modulo 61. -/
noncomputable def e61x511 : Entry := ⟨((-315,360,780),(-564,540,-477),(648,645,-36)),0,2,58⟩
/-- Rotation entry 512 in the panel certificates modulo 61. -/
noncomputable def e61x512 : Entry := ⟨((529,-190,722),(190,890,95),(722,-95,-554)),4,2,10⟩
/-- Rotation entry 513 in the panel certificates modulo 61. -/
noncomputable def e61x513 : Entry := ⟨((-850,-335,-50),(-337,850,34),(-34,-50,913)),4,2,46⟩
/-- Rotation entry 514 in the panel certificates modulo 61. -/
noncomputable def e61x514 : Entry := ⟨((540,-720,165),(360,435,720),(-645,-360,540)),0,0,25⟩
/-- Rotation entry 515 in the panel certificates modulo 61. -/
noncomputable def e61x515 : Entry := ⟨((-670,490,385),(490,65,770),(-385,-770,310)),4,0,22⟩
/-- Rotation entry 516 in the panel certificates modulo 61. -/
noncomputable def e61x516 : Entry := ⟨((-192,-360,819),(-531,720,192),(-720,-435,-360)),0,2,10⟩
/-- Rotation entry 517 in the panel certificates modulo 61. -/
noncomputable def e61x517 : Entry := ⟨((192,-720,531),(819,360,192),(360,-435,-720)),0,2,24⟩
/-- Rotation entry 518 in the panel certificates modulo 61. -/
noncomputable def e61x518 : Entry := ⟨((216,-360,813),(-45,-840,-360),(888,45,-216)),0,2,38⟩
/-- Rotation entry 519 in the panel certificates modulo 61. -/
noncomputable def e61x519 : Entry := ⟨((-99,780,468),(468,-360,699),(-780,-315,360)),0,2,53⟩
/-- Rotation entry 520 in the panel certificates modulo 61. -/
noncomputable def e61x520 : Entry := ⟨((-410,-610,545),(-655,610,190),(-490,-305,-710)),4,0,7⟩
/-- Rotation entry 521 in the panel certificates modulo 61. -/
noncomputable def e61x521 : Entry := ⟨((-95,-190,890),(910,-10,95),(10,-895,-190)),4,0,21⟩
/-- Rotation entry 522 in the panel certificates modulo 61. -/
noncomputable def e61x522 : Entry := ⟨((70,-910,65),(-65,-70,-910),(-910,-65,70)),4,0,47⟩
/-- Rotation entry 523 in the panel certificates modulo 61. -/
noncomputable def e61x523 : Entry := ⟨((531,-720,-192),(-720,-435,-360),(-192,-360,819)),0,2,10⟩
/-- Rotation entry 524 in the panel certificates modulo 61. -/
noncomputable def e61x524 : Entry := ⟨((612,-675,-84),(-645,-540,-360),(-216,-300,837)),0,2,28⟩
/-- Rotation entry 525 in the panel certificates modulo 61. -/
noncomputable def e61x525 : Entry := ⟨((699,360,468),(468,-780,-99),(-360,-315,780)),0,3,38⟩
/-- Rotation entry 526 in the panel certificates modulo 61. -/
noncomputable def e61x526 : Entry := ⟨((622,-10,671),(655,-190,-610),(-146,-895,122)),4,2,12⟩
/-- Rotation entry 527 in the panel certificates modulo 61. -/
noncomputable def e61x527 : Entry := ⟨((-682,-545,274),(-610,610,-305),(-1,-410,-818)),4,2,41⟩
/-- Rotation entry 528 in the panel certificates modulo 61. -/
noncomputable def e61x528 : Entry := ⟨((-881,-190,158),(50,-710,-575),(242,-545,694)),4,3,28⟩
/-- Rotation entry 529 in the panel certificates modulo 61. -/
noncomputable def e61x529 : Entry := ⟨((-780,-315,360),(360,-840,45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 530 in the panel certificates modulo 61. -/
noncomputable def e61x530 : Entry := ⟨((-385,-770,310),(490,65,770),(-670,490,385)),4,0,22⟩
/-- Rotation entry 531 in the panel certificates modulo 61. -/
noncomputable def e61x531 : Entry := ⟨((-710,-550,-175),(-575,650,290),(50,-335,850)),4,0,51⟩
/-- Rotation entry 532 in the panel certificates modulo 61. -/
noncomputable def e61x532 : Entry := ⟨((290,-785,370),(-865,-230,190),(70,410,815)),4,0,13⟩
/-- Rotation entry 533 in the panel certificates modulo 61. -/
noncomputable def e61x533 : Entry := ⟨((192,-720,531),(360,-435,-720),(819,360,192)),0,2,24⟩
/-- Rotation entry 534 in the panel certificates modulo 61. -/
noncomputable def e61x534 : Entry := ⟨((-410,-70,815),(785,-290,370),(230,865,190)),4,0,3⟩
/-- Rotation entry 535 in the panel certificates modulo 61. -/
noncomputable def e61x535 : Entry := ⟨((-290,-850,-175),(-650,335,-550),(-575,50,710)),4,0,18⟩
/-- Rotation entry 536 in the panel certificates modulo 61. -/
noncomputable def e61x536 : Entry := ⟨((-910,70,-65),(65,910,70),(-70,-65,910)),4,0,32⟩
/-- Rotation entry 537 in the panel certificates modulo 61. -/
noncomputable def e61x537 : Entry := ⟨((385,-430,710),(830,190,-335),(10,785,470)),4,0,34⟩
/-- Rotation entry 538 in the panel certificates modulo 61. -/
noncomputable def e61x538 : Entry := ⟨((-840,-360,45),(333,-720,456),(-144,435,792)),0,3,41⟩
/-- Rotation entry 539 in the panel certificates modulo 61. -/
noncomputable def e61x539 : Entry := ⟨((-813,-360,-216),(-360,840,-45),(-216,-45,888)),0,3,53⟩
/-- Rotation entry 540 in the panel certificates modulo 61. -/
noncomputable def e61x540 : Entry := ⟨((-895,-190,-10),(-10,95,-910),(190,-890,-95)),1,0,3⟩
/-- Rotation entry 541 in the panel certificates modulo 61. -/
noncomputable def e61x541 : Entry := ⟨((230,-865,-190),(410,-70,815),(-785,-290,370)),1,0,10⟩
/-- Rotation entry 542 in the panel certificates modulo 61. -/
noncomputable def e61x542 : Entry := ⟨((-374,-815,-182),(-518,70,751),(655,-410,490)),1,2,43⟩
/-- Rotation entry 543 in the panel certificates modulo 61. -/
noncomputable def e61x543 : Entry := ⟨((610,610,305),(-305,-122,854),(610,-671,122)),2,5,0⟩
/-- Rotation entry 544 in the panel certificates modulo 61. -/
noncomputable def e61x544 : Entry := ⟨((671,-122,-610),(-610,-305,-610),(122,-854,305)),3,1,0⟩
/-- Rotation entry 545 in the panel certificates modulo 61. -/
noncomputable def e61x545 : Entry := ⟨((610,305,-610),(610,122,671),(305,-854,-122)),4,5,0⟩
/-- Rotation entry 546 in the panel certificates modulo 61. -/
noncomputable def e61x546 : Entry := ⟨((-610,305,-610),(-610,122,671),(-305,-854,-122)),1,5,0⟩
/-- Rotation entry 547 in the panel certificates modulo 61. -/
noncomputable def e61x547 : Entry := ⟨((-671,-122,-610),(610,-305,-610),(-122,-854,305)),2,4,0⟩
/-- Rotation entry 548 in the panel certificates modulo 61. -/
noncomputable def e61x548 : Entry := ⟨((-610,610,305),(305,-122,854),(-610,-671,122)),3,5,0⟩
/-- Rotation entry 549 in the panel certificates modulo 61. -/
noncomputable def e61x549 : Entry := ⟨((564,-315,-648),(-540,360,-645),(-477,-780,-36)),0,2,11⟩
/-- Rotation entry 550 in the panel certificates modulo 61. -/
noncomputable def e61x550 : Entry := ⟨((-10,-910,-95),(190,-95,890),(895,10,-190)),2,0,9⟩
/-- Rotation entry 551 in the panel certificates modulo 61. -/
noncomputable def e61x551 : Entry := ⟨((45,-360,840),(-216,813,360),(-888,-216,-45)),0,4,36⟩
/-- Rotation entry 552 in the panel certificates modulo 61. -/
noncomputable def e61x552 : Entry := ⟨((840,-360,45),(-315,-780,-360),(180,315,-840)),0,0,44⟩
/-- Rotation entry 553 in the panel certificates modulo 61. -/
noncomputable def e61x553 : Entry := ⟨((333,144,840),(-456,792,45),(-720,-435,360)),0,1,11⟩
/-- Rotation entry 554 in the panel certificates modulo 61. -/
noncomputable def e61x554 : Entry := ⟨((864,-165,252),(27,-720,-564),(-300,-540,675)),0,2,48⟩
/-- Rotation entry 555 in the panel certificates modulo 61. -/
noncomputable def e61x555 : Entry := ⟨((-670,-385,490),(-602,214,-655),(161,-802,-410)),2,1,23⟩
/-- Rotation entry 556 in the panel certificates modulo 61. -/
noncomputable def e61x556 : Entry := ⟨((610,610,305),(122,305,-854),(671,-610,-122)),2,2,0⟩
/-- Rotation entry 557 in the panel certificates modulo 61. -/
noncomputable def e61x557 : Entry := ⟨((-216,-837,300),(612,84,675),(645,-360,-540)),0,4,23⟩
/-- Rotation entry 558 in the panel certificates modulo 61. -/
noncomputable def e61x558 : Entry := ⟨((575,-290,-650),(-710,-175,-550),(-50,-850,335)),4,0,44⟩
/-- Rotation entry 559 in the panel certificates modulo 61. -/
noncomputable def e61x559 : Entry := ⟨((780,-99,-468),(315,780,360),(360,-468,699)),0,6,44⟩
/-- Rotation entry 560 in the panel certificates modulo 61. -/
noncomputable def e61x560 : Entry := ⟨((216,-837,300),(-612,84,675),(-645,-360,-540)),0,1,26⟩
/-- Rotation entry 561 in the panel certificates modulo 61. -/
noncomputable def e61x561 : Entry := ⟨((-27,-300,864),(-720,540,165),(564,675,252)),0,2,18⟩
/-- Rotation entry 562 in the panel certificates modulo 61. -/
noncomputable def e61x562 : Entry := ⟨((27,-720,-564),(864,-165,252),(-300,-540,675)),0,2,48⟩
/-- Rotation entry 563 in the panel certificates modulo 61. -/
noncomputable def e61x563 : Entry := ⟨((840,180,-315),(-261,-252,-840),(252,-861,180)),0,4,35⟩
/-- Rotation entry 564 in the panel certificates modulo 61. -/
noncomputable def e61x564 : Entry := ⟨((-645,-612,216),(-540,675,300),(-360,84,-837)),0,6,48⟩
/-- Rotation entry 565 in the panel certificates modulo 61. -/
noncomputable def e61x565 : Entry := ⟨((840,-360,-45),(45,216,-888),(-360,-813,-216)),0,6,54⟩
/-- Rotation entry 566 in the panel certificates modulo 61. -/
noncomputable def e61x566 : Entry := ⟨((490,-410,-655),(710,545,190),(305,-610,610)),2,0,38⟩
/-- Rotation entry 567 in the panel certificates modulo 61. -/
noncomputable def e61x567 : Entry := ⟨((-468,-699,360),(-780,360,-315),(-99,468,780)),0,1,46⟩
/-- Rotation entry 568 in the panel certificates modulo 61. -/
noncomputable def e61x568 : Entry := ⟨((840,-315,-180),(252,180,861),(-261,-840,252)),0,2,36⟩
/-- Rotation entry 569 in the panel certificates modulo 61. -/
noncomputable def e61x569 : Entry := ⟨((-36,-645,-648),(-780,360,-315),(477,540,-564)),0,2,46⟩
/-- Rotation entry 570 in the panel certificates modulo 61. -/
noncomputable def e61x570 : Entry := ⟨((840,-261,-252),(180,-252,861),(-315,-840,-180)),0,6,46⟩
/-- Rotation entry 571 in the panel certificates modulo 61. -/
noncomputable def e61x571 : Entry := ⟨((686,65,-602),(-598,-70,-689),(95,-910,10)),2,2,18⟩
/-- Rotation entry 572 in the panel certificates modulo 61. -/
noncomputable def e61x572 : Entry := ⟨((610,-545,410),(305,710,490),(-610,-190,655)),2,0,29⟩
/-- Rotation entry 573 in the panel certificates modulo 61. -/
noncomputable def e61x573 : Entry := ⟨((-610,-655,190),(-305,490,710),(610,-410,545)),2,0,30⟩
/-- Rotation entry 574 in the panel certificates modulo 61. -/
noncomputable def e61x574 : Entry := ⟨((305,-710,490),(610,545,410),(-610,190,655)),4,0,30⟩
/-- Rotation entry 575 in the panel certificates modulo 61. -/
noncomputable def e61x575 : Entry := ⟨((650,-575,-290),(550,710,-175),(335,-50,850)),4,0,38⟩
/-- Rotation entry 576 in the panel certificates modulo 61. -/
noncomputable def e61x576 : Entry := ⟨((-840,-315,-180),(-252,180,861),(261,-840,252)),0,3,37⟩
/-- Rotation entry 577 in the panel certificates modulo 61. -/
noncomputable def e61x577 : Entry := ⟨((-144,-435,792),(-840,360,45),(333,720,456)),0,3,54⟩
/-- Rotation entry 578 in the panel certificates modulo 61. -/
noncomputable def e61x578 : Entry := ⟨((-252,-840,261),(-861,180,-252),(-180,315,840)),0,3,55⟩
/-- Rotation entry 579 in the panel certificates modulo 61. -/
noncomputable def e61x579 : Entry := ⟨((-468,99,780),(699,468,360),(360,-780,315)),0,4,59⟩
/-- Rotation entry 580 in the panel certificates modulo 61. -/
noncomputable def e61x580 : Entry := ⟨((95,-890,190),(722,190,529),(554,-95,-722)),4,3,23⟩
/-- Rotation entry 581 in the panel certificates modulo 61. -/
noncomputable def e61x581 : Entry := ⟨((-305,-710,490),(-610,545,410),(610,190,655)),1,0,30⟩
/-- Rotation entry 582 in the panel certificates modulo 61. -/
noncomputable def e61x582 : Entry := ⟨((-650,-575,-290),(-550,710,-175),(-335,-50,850)),1,0,35⟩
/-- Rotation entry 583 in the panel certificates modulo 61. -/
noncomputable def e61x583 : Entry := ⟨((-610,-545,410),(-305,710,490),(610,-190,655)),3,0,29⟩
/-- Rotation entry 584 in the panel certificates modulo 61. -/
noncomputable def e61x584 : Entry := ⟨((610,-655,190),(305,490,710),(-610,-410,545)),3,0,30⟩
/-- Rotation entry 585 in the panel certificates modulo 61. -/
noncomputable def e61x585 : Entry := ⟨((-490,-410,-655),(-710,545,190),(-305,-610,610)),3,0,35⟩
/-- Rotation entry 586 in the panel certificates modulo 61. -/
noncomputable def e61x586 : Entry := ⟨((468,99,780),(-699,468,360),(-360,-780,315)),0,1,62⟩
/-- Rotation entry 587 in the panel certificates modulo 61. -/
noncomputable def e61x587 : Entry := ⟨((252,-840,261),(861,180,-252),(180,315,840)),0,2,54⟩
/-- Rotation entry 588 in the panel certificates modulo 61. -/
noncomputable def e61x588 : Entry := ⟨((144,-435,792),(840,360,45),(-333,720,456)),0,2,55⟩
/-- Rotation entry 589 in the panel certificates modulo 61. -/
noncomputable def e61x589 : Entry := ⟨((-840,-360,-45),(-45,216,-888),(360,-813,-216)),0,6,55⟩
/-- Rotation entry 590 in the panel certificates modulo 61. -/
noncomputable def e61x590 : Entry := ⟨((-95,-890,190),(-722,190,529),(-554,-95,-722)),1,2,26⟩
/-- Rotation entry 591 in the panel certificates modulo 61. -/
noncomputable def e61x591 : Entry := ⟨((-45,-360,840),(216,813,360),(888,-216,-45)),0,1,37⟩
/-- Rotation entry 592 in the panel certificates modulo 61. -/
noncomputable def e61x592 : Entry := ⟨((36,-645,-648),(780,360,-315),(-477,540,-564)),0,3,39⟩
/-- Rotation entry 593 in the panel certificates modulo 61. -/
noncomputable def e61x593 : Entry := ⟨((468,-699,360),(780,360,-315),(99,468,780)),0,4,39⟩
/-- Rotation entry 594 in the panel certificates modulo 61. -/
noncomputable def e61x594 : Entry := ⟨((-840,-261,-252),(-180,-252,861),(315,-840,-180)),0,6,39⟩
/-- Rotation entry 595 in the panel certificates modulo 61. -/
noncomputable def e61x595 : Entry := ⟨((-686,65,-602),(598,-70,-689),(-95,-910,10)),3,3,15⟩
/-- Rotation entry 596 in the panel certificates modulo 61. -/
noncomputable def e61x596 : Entry := ⟨((-840,180,-315),(261,-252,-840),(-252,-861,180)),0,1,38⟩
/-- Rotation entry 597 in the panel certificates modulo 61. -/
noncomputable def e61x597 : Entry := ⟨((27,-300,864),(720,540,165),(-564,675,252)),0,3,15⟩
/-- Rotation entry 598 in the panel certificates modulo 61. -/
noncomputable def e61x598 : Entry := ⟨((-27,-720,-564),(-864,-165,252),(300,-540,675)),0,3,49⟩
/-- Rotation entry 599 in the panel certificates modulo 61. -/
noncomputable def e61x599 : Entry := ⟨((645,-612,216),(540,675,300),(360,84,-837)),0,6,49⟩
/-- Rotation entry 600 in the panel certificates modulo 61. -/
noncomputable def e61x600 : Entry := ⟨((-575,-290,-650),(710,-175,-550),(50,-850,335)),1,0,41⟩
/-- Rotation entry 601 in the panel certificates modulo 61. -/
noncomputable def e61x601 : Entry := ⟨((-780,-99,-468),(-315,780,360),(-360,-468,699)),0,6,41⟩
/-- Rotation entry 602 in the panel certificates modulo 61. -/
noncomputable def e61x602 : Entry := ⟨((-864,-165,252),(-27,-720,-564),(300,-540,675)),0,3,49⟩
/-- Rotation entry 603 in the panel certificates modulo 61. -/
noncomputable def e61x603 : Entry := ⟨((670,-385,490),(602,214,-655),(-161,-802,-410)),3,4,26⟩
/-- Rotation entry 604 in the panel certificates modulo 61. -/
noncomputable def e61x604 : Entry := ⟨((-165,-720,-540),(-252,564,-675),(-864,-27,300)),0,1,2⟩
/-- Rotation entry 605 in the panel certificates modulo 61. -/
noncomputable def e61x605 : Entry := ⟨((-564,-315,-648),(540,360,-645),(477,-780,-36)),0,3,2⟩
/-- Rotation entry 606 in the panel certificates modulo 61. -/
noncomputable def e61x606 : Entry := ⟨((-610,610,305),(-122,305,-854),(-671,-610,-122)),3,3,0⟩
/-- Rotation entry 607 in the panel certificates modulo 61. -/
noncomputable def e61x607 : Entry := ⟨((-840,-360,45),(315,-780,-360),(-180,315,-840)),0,0,41⟩
/-- Rotation entry 608 in the panel certificates modulo 61. -/
noncomputable def e61x608 : Entry := ⟨((10,-910,-95),(-190,-95,890),(-895,10,-190)),3,0,4⟩
/-- Rotation entry 609 in the panel certificates modulo 61. -/
noncomputable def e61x609 : Entry := ⟨((0,915,0),(-732,0,-549),(-549,0,732)),0,3,0⟩
/-- Rotation entry 610 in the panel certificates modulo 61. -/
noncomputable def e61x610 : Entry := ⟨((305,610,610),(-122,671,-610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 611 in the panel certificates modulo 61. -/
noncomputable def e61x611 : Entry := ⟨((-95,910,10),(-190,-10,-895),(890,95,-190)),1,0,17⟩
/-- Rotation entry 612 in the panel certificates modulo 61. -/
noncomputable def e61x612 : Entry := ⟨((0,0,915),(-819,-408,0),(408,-819,0)),0,4,1⟩
/-- Rotation entry 613 in the panel certificates modulo 61. -/
noncomputable def e61x613 : Entry := ⟨((-252,-564,675),(-864,27,-300),(-165,720,540)),0,4,11⟩
/-- Rotation entry 614 in the panel certificates modulo 61. -/
noncomputable def e61x614 : Entry := ⟨((435,720,-360),(-792,456,-45),(144,333,840)),0,4,19⟩
/-- Rotation entry 615 in the panel certificates modulo 61. -/
noncomputable def e61x615 : Entry := ⟨((333,456,720),(144,-792,435),(840,-45,-360)),0,4,40⟩
/-- Rotation entry 616 in the panel certificates modulo 61. -/
noncomputable def e61x616 : Entry := ⟨((180,-315,840),(756,-408,-315),(483,756,180)),0,4,41⟩
/-- Rotation entry 617 in the panel certificates modulo 61. -/
noncomputable def e61x617 : Entry := ⟨((315,780,360),(648,36,-645),(564,-477,540)),0,4,44⟩
/-- Rotation entry 618 in the panel certificates modulo 61. -/
noncomputable def e61x618 : Entry := ⟨((675,300,540),(-84,837,-360),(-612,216,645)),0,4,48⟩
/-- Rotation entry 619 in the panel certificates modulo 61. -/
noncomputable def e61x619 : Entry := ⟨((-216,888,45),(813,216,-360),(360,45,840)),0,4,52⟩
/-- Rotation entry 620 in the panel certificates modulo 61. -/
noncomputable def e61x620 : Entry := ⟨((-564,477,540),(-648,-36,-645),(-315,-780,360)),0,4,54⟩
/-- Rotation entry 621 in the panel certificates modulo 61. -/
noncomputable def e61x621 : Entry := ⟨((-315,564,648),(-780,-477,36),(-360,540,-645)),0,6,20⟩
/-- Rotation entry 622 in the panel certificates modulo 61. -/
noncomputable def e61x622 : Entry := ⟨((122,305,854),(671,-610,122),(610,610,-305)),1,3,0⟩
/-- Rotation entry 623 in the panel certificates modulo 61. -/
noncomputable def e61x623 : Entry := ⟨((-545,-610,410),(-710,305,-490),(-190,610,655)),4,0,6⟩
/-- Rotation entry 624 in the panel certificates modulo 61. -/
noncomputable def e61x624 : Entry := ⟨((-95,-190,890),(-910,10,-95),(10,-895,-190)),4,0,21⟩
/-- Rotation entry 625 in the panel certificates modulo 61. -/
noncomputable def e61x625 : Entry := ⟨((-65,-770,490),(770,-310,-385),(-490,-385,-670)),1,0,11⟩
/-- Rotation entry 626 in the panel certificates modulo 61. -/
noncomputable def e61x626 : Entry := ⟨((410,-815,70),(-785,-370,290),(230,190,865)),4,0,8⟩
/-- Rotation entry 627 in the panel certificates modulo 61. -/
noncomputable def e61x627 : Entry := ⟨((-430,-710,385),(-785,470,-10),(190,335,830)),4,0,31⟩
/-- Rotation entry 628 in the panel certificates modulo 61. -/
noncomputable def e61x628 : Entry := ⟨((261,-840,-252),(840,315,-180),(252,-180,861)),0,2,59⟩
/-- Rotation entry 629 in the panel certificates modulo 61. -/
noncomputable def e61x629 : Entry := ⟨((192,360,819),(720,435,-360),(531,-720,192)),0,3,11⟩
/-- Rotation entry 630 in the panel certificates modulo 61. -/
noncomputable def e61x630 : Entry := ⟨((766,-410,-287),(410,815,-70),(287,-70,866)),1,2,5⟩
/-- Rotation entry 631 in the panel certificates modulo 61. -/
noncomputable def e61x631 : Entry := ⟨((602,65,686),(-689,70,598),(-10,-910,95)),1,2,8⟩
/-- Rotation entry 632 in the panel certificates modulo 61. -/
noncomputable def e61x632 : Entry := ⟨((-238,-175,866),(241,850,238),(850,-290,175)),1,2,23⟩
/-- Rotation entry 633 in the panel certificates modulo 61. -/
noncomputable def e61x633 : Entry := ⟨((-106,-785,-458),(-895,10,190),(158,-470,769)),4,2,5⟩
/-- Rotation entry 634 in the panel certificates modulo 61. -/
noncomputable def e61x634 : Entry := ⟨((-122,305,854),(770,490,-65),(479,-710,322)),4,2,17⟩
/-- Rotation entry 635 in the panel certificates modulo 61. -/
noncomputable def e61x635 : Entry := ⟨((0,915,0),(732,0,-549),(549,0,732)),0,2,0⟩
/-- Rotation entry 636 in the panel certificates modulo 61. -/
noncomputable def e61x636 : Entry := ⟨((-305,610,610),(122,671,-610),(-854,-122,-305)),1,1,0⟩
/-- Rotation entry 637 in the panel certificates modulo 61. -/
noncomputable def e61x637 : Entry := ⟨((95,910,10),(190,-10,-895),(-890,95,-190)),4,0,16⟩
/-- Rotation entry 638 in the panel certificates modulo 61. -/
noncomputable def e61x638 : Entry := ⟨((252,-564,675),(864,27,-300),(165,720,540)),0,1,2⟩
/-- Rotation entry 639 in the panel certificates modulo 61. -/
noncomputable def e61x639 : Entry := ⟨((0,0,915),(819,-408,0),(-408,-819,0)),0,1,12⟩
/-- Rotation entry 640 in the panel certificates modulo 61. -/
noncomputable def e61x640 : Entry := ⟨((-435,720,-360),(792,456,-45),(-144,333,840)),0,1,14⟩
/-- Rotation entry 641 in the panel certificates modulo 61. -/
noncomputable def e61x641 : Entry := ⟨((-315,780,360),(-648,36,-645),(-564,-477,540)),0,1,41⟩
/-- Rotation entry 642 in the panel certificates modulo 61. -/
noncomputable def e61x642 : Entry := ⟨((-180,-315,840),(-756,-408,-315),(-483,756,180)),0,1,44⟩
/-- Rotation entry 643 in the panel certificates modulo 61. -/
noncomputable def e61x643 : Entry := ⟨((-333,456,720),(-144,-792,435),(-840,-45,-360)),0,1,45⟩
/-- Rotation entry 644 in the panel certificates modulo 61. -/
noncomputable def e61x644 : Entry := ⟨((-675,300,540),(84,837,-360),(612,216,645)),0,1,49⟩
/-- Rotation entry 645 in the panel certificates modulo 61. -/
noncomputable def e61x645 : Entry := ⟨((564,477,540),(648,-36,-645),(315,-780,360)),0,1,55⟩
/-- Rotation entry 646 in the panel certificates modulo 61. -/
noncomputable def e61x646 : Entry := ⟨((216,888,45),(-813,216,-360),(-360,45,840)),0,1,57⟩
/-- Rotation entry 647 in the panel certificates modulo 61. -/
noncomputable def e61x647 : Entry := ⟨((315,564,648),(780,-477,36),(360,540,-645)),0,6,13⟩
/-- Rotation entry 648 in the panel certificates modulo 61. -/
noncomputable def e61x648 : Entry := ⟨((-122,305,854),(-671,-610,122),(-610,610,-305)),4,2,0⟩
/-- Rotation entry 649 in the panel certificates modulo 61. -/
noncomputable def e61x649 : Entry := ⟨((545,-610,410),(710,305,-490),(190,610,655)),1,0,7⟩
/-- Rotation entry 650 in the panel certificates modulo 61. -/
noncomputable def e61x650 : Entry := ⟨((95,-190,890),(910,10,-95),(-10,-895,-190)),1,0,28⟩
/-- Rotation entry 651 in the panel certificates modulo 61. -/
noncomputable def e61x651 : Entry := ⟨((99,-900,132),(732,0,-549),(-540,-165,-720)),0,2,21⟩
/-- Rotation entry 652 in the panel certificates modulo 61. -/
noncomputable def e61x652 : Entry := ⟨((-410,-815,70),(785,-370,290),(-230,190,865)),1,0,5⟩
/-- Rotation entry 653 in the panel certificates modulo 61. -/
noncomputable def e61x653 : Entry := ⟨((430,-710,385),(785,470,-10),(-190,335,830)),1,0,34⟩
/-- Rotation entry 654 in the panel certificates modulo 61. -/
noncomputable def e61x654 : Entry := ⟨((65,-770,490),(-770,-310,-385),(490,-385,-670)),4,0,2⟩
/-- Rotation entry 655 in the panel certificates modulo 61. -/
noncomputable def e61x655 : Entry := ⟨((-192,360,819),(-720,435,-360),(-531,-720,192)),0,2,2⟩
/-- Rotation entry 656 in the panel certificates modulo 61. -/
noncomputable def e61x656 : Entry := ⟨((-45,360,840),(-456,720,-333),(-792,-435,144)),0,2,62⟩
/-- Rotation entry 657 in the panel certificates modulo 61. -/
noncomputable def e61x657 : Entry := ⟨((106,-785,-458),(895,10,190),(-158,-470,769)),1,3,8⟩
/-- Rotation entry 658 in the panel certificates modulo 61. -/
noncomputable def e61x658 : Entry := ⟨((122,305,854),(-770,490,-65),(-479,-710,322)),1,3,16⟩
/-- Rotation entry 659 in the panel certificates modulo 61. -/
noncomputable def e61x659 : Entry := ⟨((-895,10,190),(-106,-785,-458),(158,-470,769)),4,2,5⟩
/-- Rotation entry 660 in the panel certificates modulo 61. -/
noncomputable def e61x660 : Entry := ⟨((-766,-410,-287),(-410,815,-70),(-287,-70,866)),4,3,8⟩
/-- Rotation entry 661 in the panel certificates modulo 61. -/
noncomputable def e61x661 : Entry := ⟨((0,915,0),(0,0,915),(915,0,0)),0,0,0⟩
/-- Rotation entry 662 in the panel certificates modulo 61. -/
noncomputable def e61x662 : Entry := ⟨((0,0,915),(0,915,0),(915,0,0)),0,0,0⟩
/-- Rotation entry 663 in the panel certificates modulo 61. -/
noncomputable def e61x663 : Entry := ⟨((305,-610,-610),(-610,305,-610),(-610,-610,305)),1,0,0⟩
/-- Rotation entry 664 in the panel certificates modulo 61. -/
noncomputable def e61x664 : Entry := ⟨((610,610,305),(-610,305,610),(305,-610,610)),2,0,0⟩
/-- Rotation entry 665 in the panel certificates modulo 61. -/
noncomputable def e61x665 : Entry := ⟨((610,305,610),(-610,610,305),(305,610,-610)),3,0,0⟩
/-- Rotation entry 666 in the panel certificates modulo 61. -/
noncomputable def e61x666 : Entry := ⟨((610,305,-610),(-305,-610,-610),(-610,610,-305)),4,0,0⟩
/-- Rotation entry 667 in the panel certificates modulo 61. -/
noncomputable def e61x667 : Entry := ⟨((0,0,-915),(549,732,0),(732,-549,0)),0,1,0⟩
/-- Rotation entry 668 in the panel certificates modulo 61. -/
noncomputable def e61x668 : Entry := ⟨((0,-915,0),(549,0,732),(732,0,-549)),0,2,0⟩
/-- Rotation entry 669 in the panel certificates modulo 61. -/
noncomputable def e61x669 : Entry := ⟨((915,0,0),(0,-732,549),(0,-549,-732)),0,5,0⟩
/-- Rotation entry 670 in the panel certificates modulo 61. -/
noncomputable def e61x670 : Entry := ⟨((915,0,0),(0,549,-732),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 671 in the panel certificates modulo 61. -/
noncomputable def e61x671 : Entry := ⟨((305,-610,610),(-854,-305,122),(122,-610,-671)),2,3,0⟩
/-- Rotation entry 672 in the panel certificates modulo 61. -/
noncomputable def e61x672 : Entry := ⟨((305,610,-610),(-854,122,-305),(122,-671,-610)),3,4,0⟩
/-- Rotation entry 673 in the panel certificates modulo 61. -/
noncomputable def e61x673 : Entry := ⟨((122,610,-671),(305,610,610),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 674 in the panel certificates modulo 61. -/
noncomputable def e61x674 : Entry := ⟨((122,-671,610),(305,610,610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 675 in the panel certificates modulo 61. -/
noncomputable def e61x675 : Entry := ⟨((-165,-900,0),(0,0,915),(900,-165,0)),0,0,1⟩
/-- Rotation entry 676 in the panel certificates modulo 61. -/
noncomputable def e61x676 : Entry := ⟨((-165,-720,-540),(-540,-360,645),(720,-435,360)),0,0,2⟩
/-- Rotation entry 677 in the panel certificates modulo 61. -/
noncomputable def e61x677 : Entry := ⟨((720,-435,-360),(-165,-720,540),(540,360,645)),0,0,3⟩
/-- Rotation entry 678 in the panel certificates modulo 61. -/
noncomputable def e61x678 : Entry := ⟨((-165,-540,-720),(-540,645,-360),(720,360,-435)),0,0,4⟩
/-- Rotation entry 679 in the panel certificates modulo 61. -/
noncomputable def e61x679 : Entry := ⟨((165,540,-720),(-720,-360,-435),(540,-645,-360)),0,0,5⟩
/-- Rotation entry 680 in the panel certificates modulo 61. -/
noncomputable def e61x680 : Entry := ⟨((-165,0,-900),(0,915,0),(900,0,-165)),0,0,6⟩
/-- Rotation entry 681 in the panel certificates modulo 61. -/
noncomputable def e61x681 : Entry := ⟨((165,0,-900),(0,915,0),(900,0,165)),0,0,7⟩
/-- Rotation entry 682 in the panel certificates modulo 61. -/
noncomputable def e61x682 : Entry := ⟨((720,-360,-435),(-165,540,-720),(540,645,360)),0,0,8⟩
/-- Rotation entry 683 in the panel certificates modulo 61. -/
noncomputable def e61x683 : Entry := ⟨((540,645,-360),(165,-540,-720),(720,-360,435)),0,0,9⟩
/-- Rotation entry 684 in the panel certificates modulo 61. -/
noncomputable def e61x684 : Entry := ⟨((165,-720,540),(-720,-435,-360),(540,-360,-645)),0,0,10⟩
/-- Rotation entry 685 in the panel certificates modulo 61. -/
noncomputable def e61x685 : Entry := ⟨((720,435,-360),(-165,720,540),(-540,360,-645)),0,0,11⟩
/-- Rotation entry 686 in the panel certificates modulo 61. -/
noncomputable def e61x686 : Entry := ⟨((165,-900,0),(0,0,915),(900,165,0)),0,0,12⟩
/-- Rotation entry 687 in the panel certificates modulo 61. -/
noncomputable def e61x687 : Entry := ⟨((435,-720,-360),(-360,-540,645),(720,165,540)),0,0,13⟩
/-- Rotation entry 688 in the panel certificates modulo 61. -/
noncomputable def e61x688 : Entry := ⟨((435,-720,360),(-720,-165,540),(360,540,645)),0,0,14⟩
/-- Rotation entry 689 in the panel certificates modulo 61. -/
noncomputable def e61x689 : Entry := ⟨((435,-360,-720),(-360,645,-540),(720,540,165)),0,0,15⟩
/-- Rotation entry 690 in the panel certificates modulo 61. -/
noncomputable def e61x690 : Entry := ⟨((720,540,-165),(-435,360,-720),(360,-645,-540)),0,0,16⟩
/-- Rotation entry 691 in the panel certificates modulo 61. -/
noncomputable def e61x691 : Entry := ⟨((435,360,-720),(-720,540,-165),(360,645,540)),0,0,17⟩
/-- Rotation entry 692 in the panel certificates modulo 61. -/
noncomputable def e61x692 : Entry := ⟨((360,645,-540),(-435,-360,-720),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 693 in the panel certificates modulo 61. -/
noncomputable def e61x693 : Entry := ⟨((720,-165,540),(-435,-720,360),(360,-540,-645)),0,0,19⟩
/-- Rotation entry 694 in the panel certificates modulo 61. -/
noncomputable def e61x694 : Entry := ⟨((720,-165,-540),(-360,540,-645),(-435,-720,-360)),0,0,20⟩
/-- Rotation entry 695 in the panel certificates modulo 61. -/
noncomputable def e61x695 : Entry := ⟨((540,165,720),(360,720,-435),(645,-540,-360)),0,0,21⟩
/-- Rotation entry 696 in the panel certificates modulo 61. -/
noncomputable def e61x696 : Entry := ⟨((540,720,165),(360,-435,720),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 697 in the panel certificates modulo 61. -/
noncomputable def e61x697 : Entry := ⟨((645,-360,540),(-360,435,720),(540,720,-165)),0,0,24⟩
/-- Rotation entry 698 in the panel certificates modulo 61. -/
noncomputable def e61x698 : Entry := ⟨((645,540,-360),(-360,720,435),(540,-165,720)),0,0,27⟩
/-- Rotation entry 699 in the panel certificates modulo 61. -/
noncomputable def e61x699 : Entry := ⟨((0,-165,-900),(0,-900,165),(915,0,0)),0,0,29⟩
/-- Rotation entry 700 in the panel certificates modulo 61. -/
noncomputable def e61x700 : Entry := ⟨((0,165,-900),(0,-900,-165),(915,0,0)),0,0,30⟩
/-- Rotation entry 701 in the panel certificates modulo 61. -/
noncomputable def e61x701 : Entry := ⟨((300,-675,540),(-675,-540,-300),(540,-300,-675)),0,0,31⟩
/-- Rotation entry 702 in the panel certificates modulo 61. -/
noncomputable def e61x702 : Entry := ⟨((540,-675,300),(300,540,675),(-675,-300,540)),0,0,32⟩
/-- Rotation entry 703 in the panel certificates modulo 61. -/
noncomputable def e61x703 : Entry := ⟨((675,-540,-300),(-300,-675,540),(540,300,675)),0,0,34⟩
/-- Rotation entry 704 in the panel certificates modulo 61. -/
noncomputable def e61x704 : Entry := ⟨((360,-315,780),(-45,840,360),(840,180,-315)),0,0,35⟩
/-- Rotation entry 705 in the panel certificates modulo 61. -/
noncomputable def e61x705 : Entry := ⟨((45,360,-840),(-840,-315,-180),(360,-780,-315)),0,0,37⟩
/-- Rotation entry 706 in the panel certificates modulo 61. -/
noncomputable def e61x706 : Entry := ⟨((840,-180,315),(45,840,360),(360,315,-780)),0,0,38⟩
/-- Rotation entry 707 in the panel certificates modulo 61. -/
noncomputable def e61x707 : Entry := ⟨((780,360,-315),(360,-45,840),(315,-840,-180)),0,0,39⟩
/-- Rotation entry 708 in the panel certificates modulo 61. -/
noncomputable def e61x708 : Entry := ⟨((840,-45,-360),(315,-360,780),(180,840,315)),0,0,40⟩
/-- Rotation entry 709 in the panel certificates modulo 61. -/
noncomputable def e61x709 : Entry := ⟨((840,360,-45),(180,-315,840),(-315,780,360)),0,0,41⟩
/-- Rotation entry 710 in the panel certificates modulo 61. -/
noncomputable def e61x710 : Entry := ⟨((315,180,-840),(780,315,360),(360,-840,-45)),0,0,43⟩
/-- Rotation entry 711 in the panel certificates modulo 61. -/
noncomputable def e61x711 : Entry := ⟨((540,300,-675),(300,675,540),(-675,540,-300)),0,0,47⟩
/-- Rotation entry 712 in the panel certificates modulo 61. -/
noncomputable def e61x712 : Entry := ⟨((300,540,-675),(-675,-300,-540),(540,-675,-300)),0,0,48⟩
/-- Rotation entry 713 in the panel certificates modulo 61. -/
noncomputable def e61x713 : Entry := ⟨((675,-300,-540),(-300,540,-675),(540,675,300)),0,0,49⟩
/-- Rotation entry 714 in the panel certificates modulo 61. -/
noncomputable def e61x714 : Entry := ⟨((840,-360,-45),(315,780,-360),(180,315,840)),0,0,54⟩
/-- Rotation entry 715 in the panel certificates modulo 61. -/
noncomputable def e61x715 : Entry := ⟨((780,-315,360),(360,840,-45),(315,-180,-840)),0,0,56⟩
/-- Rotation entry 716 in the panel certificates modulo 61. -/
noncomputable def e61x716 : Entry := ⟨((315,-840,180),(780,360,315),(360,-45,-840)),0,0,57⟩
/-- Rotation entry 717 in the panel certificates modulo 61. -/
noncomputable def e61x717 : Entry := ⟨((840,-45,360),(180,840,-315),(-315,360,780)),0,0,58⟩
/-- Rotation entry 718 in the panel certificates modulo 61. -/
noncomputable def e61x718 : Entry := ⟨((840,315,-180),(45,360,840),(360,-780,315)),0,0,59⟩
/-- Rotation entry 719 in the panel certificates modulo 61. -/
noncomputable def e61x719 : Entry := ⟨((45,-840,360),(-840,-180,-315),(360,-315,-780)),0,0,61⟩
/-- Rotation entry 720 in the panel certificates modulo 61. -/
noncomputable def e61x720 : Entry := ⟨((360,780,-315),(-45,360,840),(840,-315,180)),0,0,62⟩
/-- Rotation entry 721 in the panel certificates modulo 61. -/
noncomputable def e61x721 : Entry := ⟨((850,175,290),(-335,550,650),(-50,-710,575)),2,0,22⟩
/-- Rotation entry 722 in the panel certificates modulo 61. -/
noncomputable def e61x722 : Entry := ⟨((815,-70,-410),(-370,290,-785),(-190,-865,-230)),2,0,26⟩
/-- Rotation entry 723 in the panel certificates modulo 61. -/
noncomputable def e61x723 : Entry := ⟨((785,-10,-470),(-190,830,-335),(-430,-385,-710)),2,0,33⟩
/-- Rotation entry 724 in the panel certificates modulo 61. -/
noncomputable def e61x724 : Entry := ⟨((550,175,710),(-650,-290,575),(335,-850,-50)),2,0,36⟩
/-- Rotation entry 725 in the panel certificates modulo 61. -/
noncomputable def e61x725 : Entry := ⟨((190,-785,-430),(-335,-470,710),(-830,10,-385)),2,0,51⟩
/-- Rotation entry 726 in the panel certificates modulo 61. -/
noncomputable def e61x726 : Entry := ⟨((190,-815,-370),(-230,-410,785),(865,70,290)),2,0,52⟩
/-- Rotation entry 727 in the panel certificates modulo 61. -/
noncomputable def e61x727 : Entry := ⟨((710,-175,550),(50,-850,-335),(575,290,-650)),2,0,55⟩
/-- Rotation entry 728 in the panel certificates modulo 61. -/
noncomputable def e61x728 : Entry := ⟨((470,335,-710),(-10,830,385),(785,-190,430)),2,0,60⟩
/-- Rotation entry 729 in the panel certificates modulo 61. -/
noncomputable def e61x729 : Entry := ⟨((850,290,175),(-335,650,550),(-50,575,-710)),3,0,25⟩
/-- Rotation entry 730 in the panel certificates modulo 61. -/
noncomputable def e61x730 : Entry := ⟨((815,-410,-70),(-370,-785,290),(-190,-230,-865)),3,0,28⟩
/-- Rotation entry 731 in the panel certificates modulo 61. -/
noncomputable def e61x731 : Entry := ⟨((470,-710,335),(-10,385,830),(785,430,-190)),3,0,36⟩
/-- Rotation entry 732 in the panel certificates modulo 61. -/
noncomputable def e61x732 : Entry := ⟨((190,-370,-815),(-230,785,-410),(865,290,70)),3,0,42⟩
/-- Rotation entry 733 in the panel certificates modulo 61. -/
noncomputable def e61x733 : Entry := ⟨((190,-430,-785),(-335,710,-470),(-830,-385,10)),3,0,44⟩
/-- Rotation entry 734 in the panel certificates modulo 61. -/
noncomputable def e61x734 : Entry := ⟨((710,550,-175),(50,-335,-850),(575,-650,290)),3,0,45⟩
/-- Rotation entry 735 in the panel certificates modulo 61. -/
noncomputable def e61x735 : Entry := ⟨((785,-470,-10),(-190,-335,830),(-430,-710,-385)),3,0,50⟩
/-- Rotation entry 736 in the panel certificates modulo 61. -/
noncomputable def e61x736 : Entry := ⟨((550,710,175),(-650,575,-290),(335,-50,-850)),3,0,60⟩
/-- Rotation entry 737 in the panel certificates modulo 61. -/
noncomputable def e61x737 : Entry := ⟨((540,165,-720),(-99,900,132),(732,0,549)),0,3,22⟩
/-- Rotation entry 738 in the panel certificates modulo 61. -/
noncomputable def e61x738 : Entry := ⟨((645,360,540),(-36,780,-477),(648,-315,-564)),0,3,26⟩
/-- Rotation entry 739 in the panel certificates modulo 61. -/
noncomputable def e61x739 : Entry := ⟨((837,360,84),(-216,645,-612),(-300,540,675)),0,3,33⟩
/-- Rotation entry 740 in the panel certificates modulo 61. -/
noncomputable def e61x740 : Entry := ⟨((-315,-840,-180),(408,-315,756),(756,-180,-483)),0,3,46⟩
/-- Rotation entry 741 in the panel certificates modulo 61. -/
noncomputable def e61x741 : Entry := ⟨((-477,-540,-564),(36,645,-648),(780,-360,-315)),0,3,52⟩
/-- Rotation entry 742 in the panel certificates modulo 61. -/
noncomputable def e61x742 : Entry := ⟨((360,-840,45),(-813,-360,-216),(216,45,-888)),0,3,53⟩
/-- Rotation entry 743 in the panel certificates modulo 61. -/
noncomputable def e61x743 : Entry := ⟨((180,-315,-840),(-252,-840,261),(861,-180,252)),0,3,55⟩
/-- Rotation entry 744 in the panel certificates modulo 61. -/
noncomputable def e61x744 : Entry := ⟨((732,549,0),(-540,720,-165),(-99,132,900)),0,4,25⟩
/-- Rotation entry 745 in the panel certificates modulo 61. -/
noncomputable def e61x745 : Entry := ⟨((645,540,360),(-36,-477,780),(648,-564,-315)),0,4,28⟩
/-- Rotation entry 746 in the panel certificates modulo 61. -/
noncomputable def e61x746 : Entry := ⟨((-477,-564,-540),(36,-648,645),(780,-315,-360)),0,4,42⟩
/-- Rotation entry 747 in the panel certificates modulo 61. -/
noncomputable def e61x747 : Entry := ⟨((180,-840,-315),(-252,261,-840),(861,252,-180)),0,4,45⟩
/-- Rotation entry 748 in the panel certificates modulo 61. -/
noncomputable def e61x748 : Entry := ⟨((360,45,-840),(-813,-216,-360),(216,-888,45)),0,4,46⟩
/-- Rotation entry 749 in the panel certificates modulo 61. -/
noncomputable def e61x749 : Entry := ⟨((837,84,360),(-216,-612,645),(-300,675,540)),0,4,50⟩
/-- Rotation entry 750 in the panel certificates modulo 61. -/
noncomputable def e61x750 : Entry := ⟨((-315,-180,-840),(408,756,-315),(756,-483,-180)),0,4,53⟩
/-- Rotation entry 751 in the panel certificates modulo 61. -/
noncomputable def e61x751 : Entry := ⟨((610,-610,305),(-305,-610,-610),(-610,-305,610)),4,0,0⟩
/-- Rotation entry 752 in the panel certificates modulo 61. -/
noncomputable def e61x752 : Entry := ⟨((0,-915,0),(-549,0,732),(-732,0,-549)),0,3,0⟩
/-- Rotation entry 753 in the panel certificates modulo 61. -/
noncomputable def e61x753 : Entry := ⟨((0,0,-915),(-549,732,0),(-732,-549,0)),0,4,0⟩
/-- Rotation entry 754 in the panel certificates modulo 61. -/
noncomputable def e61x754 : Entry := ⟨((-305,-610,-610),(610,-610,305),(610,305,-610)),4,0,0⟩
/-- Rotation entry 755 in the panel certificates modulo 61. -/
noncomputable def e61x755 : Entry := ⟨((732,549,0),(549,-732,0),(0,0,-915)),0,4,0⟩
/-- Rotation entry 756 in the panel certificates modulo 61. -/
noncomputable def e61x756 : Entry := ⟨((720,-360,-435),(-540,-645,-360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 757 in the panel certificates modulo 61. -/
noncomputable def e61x757 : Entry := ⟨((720,-360,435),(-165,540,720),(-540,-645,360)),0,0,9⟩
/-- Rotation entry 758 in the panel certificates modulo 61. -/
noncomputable def e61x758 : Entry := ⟨((-360,-720,-435),(-645,540,-360),(540,165,-720)),0,0,22⟩
/-- Rotation entry 759 in the panel certificates modulo 61. -/
noncomputable def e61x759 : Entry := ⟨((-360,-435,-720),(-645,-360,540),(540,-720,165)),0,0,25⟩
/-- Rotation entry 760 in the panel certificates modulo 61. -/
noncomputable def e61x760 : Entry := ⟨((540,-720,-165),(645,360,540),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 761 in the panel certificates modulo 61. -/
noncomputable def e61x761 : Entry := ⟨((-300,-540,-675),(-675,-300,540),(540,-675,300)),0,0,32⟩
/-- Rotation entry 762 in the panel certificates modulo 61. -/
noncomputable def e61x762 : Entry := ⟨((300,-540,-675),(675,-300,540),(-540,-675,300)),0,0,33⟩
/-- Rotation entry 763 in the panel certificates modulo 61. -/
noncomputable def e61x763 : Entry := ⟨((-45,360,-840),(-840,315,180),(-360,-780,-315)),0,0,36⟩
/-- Rotation entry 764 in the panel certificates modulo 61. -/
noncomputable def e61x764 : Entry := ⟨((45,360,-840),(840,315,180),(360,-780,-315)),0,0,37⟩
/-- Rotation entry 765 in the panel certificates modulo 61. -/
noncomputable def e61x765 : Entry := ⟨((-300,-675,-540),(-675,540,-300),(540,300,-675)),0,0,47⟩
/-- Rotation entry 766 in the panel certificates modulo 61. -/
noncomputable def e61x766 : Entry := ⟨((-180,840,-315),(315,360,780),(840,45,-360)),0,0,51⟩
/-- Rotation entry 767 in the panel certificates modulo 61. -/
noncomputable def e61x767 : Entry := ⟨((-315,-180,-840),(-780,-315,360),(360,-840,45)),0,0,53⟩
/-- Rotation entry 768 in the panel certificates modulo 61. -/
noncomputable def e61x768 : Entry := ⟨((180,840,-315),(840,-45,360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 769 in the panel certificates modulo 61. -/
noncomputable def e61x769 : Entry := ⟨((840,-180,-315),(-45,-840,360),(360,315,780)),0,0,60⟩
/-- Rotation entry 770 in the panel certificates modulo 61. -/
noncomputable def e61x770 : Entry := ⟨((575,710,-50),(290,-175,850),(650,-550,-335)),2,0,14⟩
/-- Rotation entry 771 in the panel certificates modulo 61. -/
noncomputable def e61x771 : Entry := ⟨((70,-290,-865),(-815,370,-190),(-410,-785,230)),2,0,35⟩
/-- Rotation entry 772 in the panel certificates modulo 61. -/
noncomputable def e61x772 : Entry := ⟨((175,-710,-550),(850,-50,335),(290,575,-650)),2,0,42⟩
/-- Rotation entry 773 in the panel certificates modulo 61. -/
noncomputable def e61x773 : Entry := ⟨((-370,-190,-815),(290,-865,70),(785,230,-410)),2,0,44⟩
/-- Rotation entry 774 in the panel certificates modulo 61. -/
noncomputable def e61x774 : Entry := ⟨((545,-190,-710),(610,610,305),(-410,655,-490)),2,0,54⟩
/-- Rotation entry 775 in the panel certificates modulo 61. -/
noncomputable def e61x775 : Entry := ⟨((575,290,-650),(710,-175,550),(-50,850,335)),2,0,55⟩
/-- Rotation entry 776 in the panel certificates modulo 61. -/
noncomputable def e61x776 : Entry := ⟨((650,575,-290),(-550,710,175),(335,50,850)),2,0,61⟩
/-- Rotation entry 777 in the panel certificates modulo 61. -/
noncomputable def e61x777 : Entry := ⟨((865,230,190),(70,410,-815),(290,-785,-370)),3,0,14⟩
/-- Rotation entry 778 in the panel certificates modulo 61. -/
noncomputable def e61x778 : Entry := ⟨((710,-545,-190),(-490,-410,-655),(-305,-610,610)),3,0,35⟩
/-- Rotation entry 779 in the panel certificates modulo 61. -/
noncomputable def e61x779 : Entry := ⟨((710,550,-175),(575,-650,290),(50,-335,-850)),3,0,45⟩
/-- Rotation entry 780 in the panel certificates modulo 61. -/
noncomputable def e61x780 : Entry := ⟨((655,-490,-410),(610,305,610),(-190,-710,545)),3,0,46⟩
/-- Rotation entry 781 in the panel certificates modulo 61. -/
noncomputable def e61x781 : Entry := ⟨((-50,-850,-335),(-710,-175,550),(575,-290,650)),3,0,54⟩
/-- Rotation entry 782 in the panel certificates modulo 61. -/
noncomputable def e61x782 : Entry := ⟨((-10,-830,-385),(-785,-190,430),(-470,335,-710)),3,0,61⟩
/-- Rotation entry 783 in the panel certificates modulo 61. -/
noncomputable def e61x783 : Entry := ⟨((645,-540,-360),(-216,300,-837),(-612,-675,-84)),0,3,21⟩
/-- Rotation entry 784 in the panel certificates modulo 61. -/
noncomputable def e61x784 : Entry := ⟨((540,-165,-720),(99,900,-132),(732,0,549)),0,3,28⟩
/-- Rotation entry 785 in the panel certificates modulo 61. -/
noncomputable def e61x785 : Entry := ⟨((180,-840,-315),(483,-180,756),(756,315,-408)),0,3,45⟩
/-- Rotation entry 786 in the panel certificates modulo 61. -/
noncomputable def e61x786 : Entry := ⟨((549,0,-732),(732,0,549),(0,915,0)),0,3,0⟩
/-- Rotation entry 787 in the panel certificates modulo 61. -/
noncomputable def e61x787 : Entry := ⟨((0,549,-732),(-915,0,0),(0,732,549)),0,6,0⟩
/-- Rotation entry 788 in the panel certificates modulo 61. -/
noncomputable def e61x788 : Entry := ⟨((540,-360,-645),(-720,-435,-360),(165,-720,540)),0,0,10⟩
/-- Rotation entry 789 in the panel certificates modulo 61. -/
noncomputable def e61x789 : Entry := ⟨((540,675,300),(-300,540,-675),(675,-300,-540)),0,0,49⟩
/-- Rotation entry 790 in the panel certificates modulo 61. -/
noncomputable def e61x790 : Entry := ⟨((315,840,-180),(-780,360,315),(-360,-45,-840)),0,0,52⟩
/-- Rotation entry 791 in the panel certificates modulo 61. -/
noncomputable def e61x791 : Entry := ⟨((-10,-910,-95),(-190,95,-890),(895,10,-190)),2,0,9⟩
/-- Rotation entry 792 in the panel certificates modulo 61. -/
noncomputable def e61x792 : Entry := ⟨((815,-70,-410),(370,-290,785),(-190,-865,-230)),2,0,26⟩
/-- Rotation entry 793 in the panel certificates modulo 61. -/
noncomputable def e61x793 : Entry := ⟨((-490,65,-770),(-670,-490,385),(385,-770,-310)),2,0,28⟩
/-- Rotation entry 794 in the panel certificates modulo 61. -/
noncomputable def e61x794 : Entry := ⟨((910,-65,-70),(70,910,65),(65,-70,910)),2,0,31⟩
/-- Rotation entry 795 in the panel certificates modulo 61. -/
noncomputable def e61x795 : Entry := ⟨((230,785,-410),(-190,-370,-815),(865,-290,-70)),2,0,43⟩
/-- Rotation entry 796 in the panel certificates modulo 61. -/
noncomputable def e61x796 : Entry := ⟨((545,-410,-610),(-190,655,-610),(-710,-490,-305)),3,0,1⟩
/-- Rotation entry 797 in the panel certificates modulo 61. -/
noncomputable def e61x797 : Entry := ⟨((785,370,290),(-230,-190,865),(410,-815,-70)),3,0,9⟩
/-- Rotation entry 798 in the panel certificates modulo 61. -/
noncomputable def e61x798 : Entry := ⟨((335,-830,-190),(-710,-385,430),(-470,-10,-785)),3,0,31⟩
/-- Rotation entry 799 in the panel certificates modulo 61. -/
noncomputable def e61x799 : Entry := ⟨((-175,-710,-550),(-850,-50,335),(-290,575,-650)),3,0,43⟩
/-- Rotation entry 800 in the panel certificates modulo 61. -/
noncomputable def e61x800 : Entry := ⟨((900,-165,0),(132,720,549),(99,540,-732)),0,3,1⟩
/-- Rotation entry 801 in the panel certificates modulo 61. -/
noncomputable def e61x801 : Entry := ⟨((675,540,-300),(252,165,864),(564,-720,-27)),0,3,50⟩
/-- Rotation entry 802 in the panel certificates modulo 61. -/
noncomputable def e61x802 : Entry := ⟨((144,435,-792),(-840,360,45),(333,720,456)),0,3,54⟩
/-- Rotation entry 803 in the panel certificates modulo 61. -/
noncomputable def e61x803 : Entry := ⟨((540,-165,-720),(645,540,360),(-360,720,-435)),0,0,28⟩
/-- Rotation entry 804 in the panel certificates modulo 61. -/
noncomputable def e61x804 : Entry := ⟨((-190,-785,-430),(335,-470,710),(830,10,-385)),3,0,58⟩
/-- Rotation entry 805 in the panel certificates modulo 61. -/
noncomputable def e61x805 : Entry := ⟨((792,435,144),(-456,720,333),(45,-360,840)),0,3,36⟩
/-- Rotation entry 806 in the panel certificates modulo 61. -/
noncomputable def e61x806 : Entry := ⟨((813,-360,216),(360,840,45),(-216,45,888)),0,3,42⟩
/-- Rotation entry 807 in the panel certificates modulo 61. -/
noncomputable def e61x807 : Entry := ⟨((830,-335,-190),(223,50,886),(314,850,-127)),3,3,33⟩
/-- Rotation entry 808 in the panel certificates modulo 61. -/
noncomputable def e61x808 : Entry := ⟨((-305,-610,-610),(610,305,-610),(610,-610,305)),4,0,0⟩
/-- Rotation entry 809 in the panel certificates modulo 61. -/
noncomputable def e61x809 : Entry := ⟨((720,-435,-360),(-540,-360,-645),(165,720,-540)),0,0,3⟩
/-- Rotation entry 810 in the panel certificates modulo 61. -/
noncomputable def e61x810 : Entry := ⟨((360,-645,-540),(720,540,-165),(435,-360,720)),0,0,16⟩
/-- Rotation entry 811 in the panel certificates modulo 61. -/
noncomputable def e61x811 : Entry := ⟨((0,-900,-165),(0,165,-900),(915,0,0)),0,0,30⟩
/-- Rotation entry 812 in the panel certificates modulo 61. -/
noncomputable def e61x812 : Entry := ⟨((840,-315,-180),(-45,360,-840),(360,780,315)),0,0,36⟩
/-- Rotation entry 813 in the panel certificates modulo 61. -/
noncomputable def e61x813 : Entry := ⟨((180,-315,840),(840,360,-45),(315,-780,-360)),0,0,41⟩
/-- Rotation entry 814 in the panel certificates modulo 61. -/
noncomputable def e61x814 : Entry := ⟨((-180,-315,840),(315,780,360),(840,-360,45)),0,0,44⟩
/-- Rotation entry 815 in the panel certificates modulo 61. -/
noncomputable def e61x815 : Entry := ⟨((-315,-840,-180),(-780,360,-315),(360,45,-840)),0,0,46⟩
/-- Rotation entry 816 in the panel certificates modulo 61. -/
noncomputable def e61x816 : Entry := ⟨((300,-675,-540),(675,540,-300),(-540,300,-675)),0,0,50⟩
/-- Rotation entry 817 in the panel certificates modulo 61. -/
noncomputable def e61x817 : Entry := ⟨((-45,-840,360),(-840,180,315),(-360,-315,-780)),0,0,60⟩
/-- Rotation entry 818 in the panel certificates modulo 61. -/
noncomputable def e61x818 : Entry := ⟨((45,-840,360),(840,180,315),(360,-315,-780)),0,0,61⟩
/-- Rotation entry 819 in the panel certificates modulo 61. -/
noncomputable def e61x819 : Entry := ⟨((865,190,230),(70,-815,410),(290,-370,-785)),2,0,17⟩
/-- Rotation entry 820 in the panel certificates modulo 61. -/
noncomputable def e61x820 : Entry := ⟨((-10,-385,-830),(-785,430,-190),(-470,-710,335)),2,0,37⟩
/-- Rotation entry 821 in the panel certificates modulo 61. -/
noncomputable def e61x821 : Entry := ⟨((-50,-335,-850),(-710,550,-175),(575,650,-290)),2,0,40⟩
/-- Rotation entry 822 in the panel certificates modulo 61. -/
noncomputable def e61x822 : Entry := ⟨((655,-410,-490),(610,610,305),(-190,545,-710)),2,0,53⟩
/-- Rotation entry 823 in the panel certificates modulo 61. -/
noncomputable def e61x823 : Entry := ⟨((710,-175,550),(575,290,-650),(50,-850,-335)),2,0,55⟩
/-- Rotation entry 824 in the panel certificates modulo 61. -/
noncomputable def e61x824 : Entry := ⟨((710,-190,-545),(-490,-655,-410),(-305,610,-610)),2,0,62⟩
/-- Rotation entry 825 in the panel certificates modulo 61. -/
noncomputable def e61x825 : Entry := ⟨((575,-50,710),(290,850,-175),(650,-335,-550)),3,0,17⟩
/-- Rotation entry 826 in the panel certificates modulo 61. -/
noncomputable def e61x826 : Entry := ⟨((550,-175,-710),(335,850,50),(650,-290,575)),3,0,37⟩
/-- Rotation entry 827 in the panel certificates modulo 61. -/
noncomputable def e61x827 : Entry := ⟨((545,-710,-190),(610,305,610),(-410,-490,655)),3,0,40⟩
/-- Rotation entry 828 in the panel certificates modulo 61. -/
noncomputable def e61x828 : Entry := ⟨((575,-650,290),(710,550,-175),(-50,335,850)),3,0,45⟩
/-- Rotation entry 829 in the panel certificates modulo 61. -/
noncomputable def e61x829 : Entry := ⟨((-370,-815,-190),(290,70,-865),(785,-410,230)),3,0,51⟩
/-- Rotation entry 830 in the panel certificates modulo 61. -/
noncomputable def e61x830 : Entry := ⟨((175,-550,-710),(850,335,-50),(290,-650,575)),3,0,52⟩
/-- Rotation entry 831 in the panel certificates modulo 61. -/
noncomputable def e61x831 : Entry := ⟨((70,-865,-290),(-815,-190,370),(-410,230,-785)),3,0,62⟩
/-- Rotation entry 832 in the panel certificates modulo 61. -/
noncomputable def e61x832 : Entry := ⟨((645,-360,-540),(-216,-837,300),(-612,-84,-675)),0,4,23⟩
/-- Rotation entry 833 in the panel certificates modulo 61. -/
noncomputable def e61x833 : Entry := ⟨((732,549,0),(-540,720,165),(99,-132,900)),0,4,26⟩
/-- Rotation entry 834 in the panel certificates modulo 61. -/
noncomputable def e61x834 : Entry := ⟨((675,-300,540),(252,864,165),(564,-27,-720)),0,4,33⟩
/-- Rotation entry 835 in the panel certificates modulo 61. -/
noncomputable def e61x835 : Entry := ⟨((549,-732,0),(732,549,0),(0,0,915)),0,4,0⟩
/-- Rotation entry 836 in the panel certificates modulo 61. -/
noncomputable def e61x836 : Entry := ⟨((830,-385,10),(190,430,785),(335,710,-470)),2,0,41⟩
/-- Rotation entry 837 in the panel certificates modulo 61. -/
noncomputable def e61x837 : Entry := ⟨((483,756,180),(-180,315,-840),(756,-408,-315)),0,4,41⟩
/-- Rotation entry 838 in the panel certificates modulo 61. -/
noncomputable def e61x838 : Entry := ⟨((813,216,-360),(360,45,840),(-216,888,45)),0,4,52⟩
/-- Rotation entry 839 in the panel certificates modulo 61. -/
noncomputable def e61x839 : Entry := ⟨((180,-315,-840),(483,756,-180),(756,-408,315)),0,4,55⟩
/-- Rotation entry 840 in the panel certificates modulo 61. -/
noncomputable def e61x840 : Entry := ⟨((830,-190,-335),(223,886,50),(314,-127,850)),2,4,50⟩
/-- Rotation entry 841 in the panel certificates modulo 61. -/
noncomputable def e61x841 : Entry := ⟨((0,-732,549),(-915,0,0),(0,549,732)),0,5,0⟩
/-- Rotation entry 842 in the panel certificates modulo 61. -/
noncomputable def e61x842 : Entry := ⟨((540,-645,-360),(-720,-360,-435),(165,540,-720)),0,0,5⟩
/-- Rotation entry 843 in the panel certificates modulo 61. -/
noncomputable def e61x843 : Entry := ⟨((0,-900,165),(0,-165,-900),(915,0,0)),0,0,29⟩
/-- Rotation entry 844 in the panel certificates modulo 61. -/
noncomputable def e61x844 : Entry := ⟨((540,300,675),(-300,-675,540),(675,-540,-300)),0,0,34⟩
/-- Rotation entry 845 in the panel certificates modulo 61. -/
noncomputable def e61x845 : Entry := ⟨((315,-180,840),(-780,315,360),(-360,-840,-45)),0,0,42⟩
/-- Rotation entry 846 in the panel certificates modulo 61. -/
noncomputable def e61x846 : Entry := ⟨((545,-610,-410),(-190,-610,655),(-710,-305,-490)),2,0,6⟩
/-- Rotation entry 847 in the panel certificates modulo 61. -/
noncomputable def e61x847 : Entry := ⟨((785,290,370),(-230,865,-190),(410,-70,-815)),2,0,11⟩
/-- Rotation entry 848 in the panel certificates modulo 61. -/
noncomputable def e61x848 : Entry := ⟨((335,-190,-830),(-710,430,-385),(-470,-785,-10)),2,0,48⟩
/-- Rotation entry 849 in the panel certificates modulo 61. -/
noncomputable def e61x849 : Entry := ⟨((-175,-550,-710),(-850,335,-50),(-290,-650,575)),2,0,57⟩
/-- Rotation entry 850 in the panel certificates modulo 61. -/
noncomputable def e61x850 : Entry := ⟨((-10,-95,-910),(-190,-890,95),(895,-190,10)),3,0,11⟩
/-- Rotation entry 851 in the panel certificates modulo 61. -/
noncomputable def e61x851 : Entry := ⟨((-490,-770,65),(-670,385,-490),(385,-310,-770)),3,0,26⟩
/-- Rotation entry 852 in the panel certificates modulo 61. -/
noncomputable def e61x852 : Entry := ⟨((815,-410,-70),(370,785,-290),(-190,-230,-865)),3,0,28⟩
/-- Rotation entry 853 in the panel certificates modulo 61. -/
noncomputable def e61x853 : Entry := ⟨((910,-70,-65),(70,65,910),(65,910,-70)),3,0,48⟩
/-- Rotation entry 854 in the panel certificates modulo 61. -/
noncomputable def e61x854 : Entry := ⟨((230,-410,785),(-190,-815,-370),(865,-70,-290)),3,0,57⟩
/-- Rotation entry 855 in the panel certificates modulo 61. -/
noncomputable def e61x855 : Entry := ⟨((900,0,-165),(132,549,720),(99,-732,540)),0,4,6⟩
/-- Rotation entry 856 in the panel certificates modulo 61. -/
noncomputable def e61x856 : Entry := ⟨((144,-792,435),(-840,45,360),(333,456,720)),0,4,40⟩
/-- Rotation entry 857 in the panel certificates modulo 61. -/
noncomputable def e61x857 : Entry := ⟨((0,915,0),(0,0,915),(-915,0,0)),0,0,0⟩
/-- Rotation entry 858 in the panel certificates modulo 61. -/
noncomputable def e61x858 : Entry := ⟨((0,0,915),(0,915,0),(-915,0,0)),0,0,0⟩
/-- Rotation entry 859 in the panel certificates modulo 61. -/
noncomputable def e61x859 : Entry := ⟨((-610,305,-610),(305,-610,-610),(610,610,-305)),1,0,0⟩
/-- Rotation entry 860 in the panel certificates modulo 61. -/
noncomputable def e61x860 : Entry := ⟨((-610,305,610),(610,610,305),(305,-610,610)),2,0,0⟩
/-- Rotation entry 861 in the panel certificates modulo 61. -/
noncomputable def e61x861 : Entry := ⟨((-610,610,305),(610,305,610),(305,610,-610)),3,0,0⟩
/-- Rotation entry 862 in the panel certificates modulo 61. -/
noncomputable def e61x862 : Entry := ⟨((-915,0,0),(0,-732,549),(0,-549,-732)),0,5,0⟩
/-- Rotation entry 863 in the panel certificates modulo 61. -/
noncomputable def e61x863 : Entry := ⟨((-915,0,0),(0,549,-732),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 864 in the panel certificates modulo 61. -/
noncomputable def e61x864 : Entry := ⟨((-122,-671,610),(-305,610,610),(-854,-122,-305)),1,1,0⟩
/-- Rotation entry 865 in the panel certificates modulo 61. -/
noncomputable def e61x865 : Entry := ⟨((-122,610,-671),(-305,610,610),(-854,-305,-122)),1,2,0⟩
/-- Rotation entry 866 in the panel certificates modulo 61. -/
noncomputable def e61x866 : Entry := ⟨((-305,610,-610),(854,122,-305),(-122,-671,-610)),2,1,0⟩
/-- Rotation entry 867 in the panel certificates modulo 61. -/
noncomputable def e61x867 : Entry := ⟨((-305,-610,610),(854,-305,122),(-122,-610,-671)),3,2,0⟩
/-- Rotation entry 868 in the panel certificates modulo 61. -/
noncomputable def e61x868 : Entry := ⟨((-165,-900,0),(0,0,915),(-900,165,0)),0,0,1⟩
/-- Rotation entry 869 in the panel certificates modulo 61. -/
noncomputable def e61x869 : Entry := ⟨((-720,435,-360),(165,720,540),(540,360,-645)),0,0,2⟩
/-- Rotation entry 870 in the panel certificates modulo 61. -/
noncomputable def e61x870 : Entry := ⟨((-165,-720,540),(720,-435,-360),(-540,-360,-645)),0,0,3⟩
/-- Rotation entry 871 in the panel certificates modulo 61. -/
noncomputable def e61x871 : Entry := ⟨((-540,645,-360),(-165,-540,-720),(-720,-360,435)),0,0,4⟩
/-- Rotation entry 872 in the panel certificates modulo 61. -/
noncomputable def e61x872 : Entry := ⟨((-720,-360,-435),(165,540,-720),(-540,645,360)),0,0,5⟩
/-- Rotation entry 873 in the panel certificates modulo 61. -/
noncomputable def e61x873 : Entry := ⟨((-165,0,-900),(0,915,0),(-900,0,165)),0,0,6⟩
/-- Rotation entry 874 in the panel certificates modulo 61. -/
noncomputable def e61x874 : Entry := ⟨((165,0,-900),(0,915,0),(-900,0,-165)),0,0,7⟩
/-- Rotation entry 875 in the panel certificates modulo 61. -/
noncomputable def e61x875 : Entry := ⟨((-165,540,-720),(720,-360,-435),(-540,-645,-360)),0,0,8⟩
/-- Rotation entry 876 in the panel certificates modulo 61. -/
noncomputable def e61x876 : Entry := ⟨((165,-540,-720),(540,645,-360),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 877 in the panel certificates modulo 61. -/
noncomputable def e61x877 : Entry := ⟨((-720,-435,-360),(165,-720,540),(-540,360,645)),0,0,10⟩
/-- Rotation entry 878 in the panel certificates modulo 61. -/
noncomputable def e61x878 : Entry := ⟨((165,-720,-540),(540,-360,645),(-720,-435,360)),0,0,11⟩
/-- Rotation entry 879 in the panel certificates modulo 61. -/
noncomputable def e61x879 : Entry := ⟨((165,-900,0),(0,0,915),(-900,-165,0)),0,0,12⟩
/-- Rotation entry 880 in the panel certificates modulo 61. -/
noncomputable def e61x880 : Entry := ⟨((-720,-165,-540),(360,540,-645),(435,-720,-360)),0,0,13⟩
/-- Rotation entry 881 in the panel certificates modulo 61. -/
noncomputable def e61x881 : Entry := ⟨((-720,-165,540),(435,-720,360),(-360,-540,-645)),0,0,14⟩
/-- Rotation entry 882 in the panel certificates modulo 61. -/
noncomputable def e61x882 : Entry := ⟨((-360,645,-540),(435,-360,-720),(-720,-540,-165)),0,0,15⟩
/-- Rotation entry 883 in the panel certificates modulo 61. -/
noncomputable def e61x883 : Entry := ⟨((-435,360,-720),(720,540,-165),(-360,645,540)),0,0,16⟩
/-- Rotation entry 884 in the panel certificates modulo 61. -/
noncomputable def e61x884 : Entry := ⟨((-720,540,-165),(435,360,-720),(-360,-645,-540)),0,0,17⟩
/-- Rotation entry 885 in the panel certificates modulo 61. -/
noncomputable def e61x885 : Entry := ⟨((-435,-360,-720),(360,645,-540),(-720,540,165)),0,0,18⟩
/-- Rotation entry 886 in the panel certificates modulo 61. -/
noncomputable def e61x886 : Entry := ⟨((-435,-720,360),(720,-165,540),(-360,540,645)),0,0,19⟩
/-- Rotation entry 887 in the panel certificates modulo 61. -/
noncomputable def e61x887 : Entry := ⟨((-435,-720,-360),(360,-540,645),(-720,165,540)),0,0,20⟩
/-- Rotation entry 888 in the panel certificates modulo 61. -/
noncomputable def e61x888 : Entry := ⟨((-645,540,-360),(360,720,435),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 889 in the panel certificates modulo 61. -/
noncomputable def e61x889 : Entry := ⟨((-645,-360,540),(360,435,720),(-540,720,-165)),0,0,25⟩
/-- Rotation entry 890 in the panel certificates modulo 61. -/
noncomputable def e61x890 : Entry := ⟨((-540,720,165),(-360,-435,720),(-645,-360,-540)),0,0,26⟩
/-- Rotation entry 891 in the panel certificates modulo 61. -/
noncomputable def e61x891 : Entry := ⟨((-540,165,720),(-360,720,-435),(-645,-540,-360)),0,0,28⟩
/-- Rotation entry 892 in the panel certificates modulo 61. -/
noncomputable def e61x892 : Entry := ⟨((0,-165,-900),(0,-900,165),(-915,0,0)),0,0,29⟩
/-- Rotation entry 893 in the panel certificates modulo 61. -/
noncomputable def e61x893 : Entry := ⟨((0,165,-900),(0,-900,-165),(-915,0,0)),0,0,30⟩
/-- Rotation entry 894 in the panel certificates modulo 61. -/
noncomputable def e61x894 : Entry := ⟨((-675,-540,-300),(300,-675,540),(-540,300,675)),0,0,31⟩
/-- Rotation entry 895 in the panel certificates modulo 61. -/
noncomputable def e61x895 : Entry := ⟨((-540,-675,300),(-300,540,675),(675,-300,540)),0,0,33⟩
/-- Rotation entry 896 in the panel certificates modulo 61. -/
noncomputable def e61x896 : Entry := ⟨((-300,-675,540),(675,-540,-300),(-540,-300,-675)),0,0,34⟩
/-- Rotation entry 897 in the panel certificates modulo 61. -/
noncomputable def e61x897 : Entry := ⟨((-840,-180,315),(-45,840,360),(-360,315,-780)),0,0,35⟩
/-- Rotation entry 898 in the panel certificates modulo 61. -/
noncomputable def e61x898 : Entry := ⟨((-45,360,-840),(840,-315,-180),(-360,-780,-315)),0,0,36⟩
/-- Rotation entry 899 in the panel certificates modulo 61. -/
noncomputable def e61x899 : Entry := ⟨((-360,-315,780),(45,840,360),(-840,180,-315)),0,0,38⟩
/-- Rotation entry 900 in the panel certificates modulo 61. -/
noncomputable def e61x900 : Entry := ⟨((-315,180,-840),(-780,315,360),(-360,-840,-45)),0,0,42⟩
/-- Rotation entry 901 in the panel certificates modulo 61. -/
noncomputable def e61x901 : Entry := ⟨((-840,360,-45),(-180,-315,840),(315,780,360)),0,0,44⟩
/-- Rotation entry 902 in the panel certificates modulo 61. -/
noncomputable def e61x902 : Entry := ⟨((-840,-45,-360),(-315,-360,780),(-180,840,315)),0,0,45⟩
/-- Rotation entry 903 in the panel certificates modulo 61. -/
noncomputable def e61x903 : Entry := ⟨((-780,360,-315),(-360,-45,840),(-315,-840,-180)),0,0,46⟩
/-- Rotation entry 904 in the panel certificates modulo 61. -/
noncomputable def e61x904 : Entry := ⟨((-675,-300,-540),(300,540,-675),(-540,675,300)),0,0,48⟩
/-- Rotation entry 905 in the panel certificates modulo 61. -/
noncomputable def e61x905 : Entry := ⟨((-300,540,-675),(675,-300,-540),(-540,-675,-300)),0,0,49⟩
/-- Rotation entry 906 in the panel certificates modulo 61. -/
noncomputable def e61x906 : Entry := ⟨((-540,300,-675),(-300,675,540),(675,540,-300)),0,0,50⟩
/-- Rotation entry 907 in the panel certificates modulo 61. -/
noncomputable def e61x907 : Entry := ⟨((-840,-45,360),(-180,840,-315),(315,360,780)),0,0,51⟩
/-- Rotation entry 908 in the panel certificates modulo 61. -/
noncomputable def e61x908 : Entry := ⟨((-315,-840,180),(-780,360,315),(-360,-45,-840)),0,0,52⟩
/-- Rotation entry 909 in the panel certificates modulo 61. -/
noncomputable def e61x909 : Entry := ⟨((-780,-315,360),(-360,840,-45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 910 in the panel certificates modulo 61. -/
noncomputable def e61x910 : Entry := ⟨((-840,-360,-45),(-315,780,-360),(-180,315,840)),0,0,55⟩
/-- Rotation entry 911 in the panel certificates modulo 61. -/
noncomputable def e61x911 : Entry := ⟨((-360,780,-315),(45,360,840),(-840,-315,180)),0,0,59⟩
/-- Rotation entry 912 in the panel certificates modulo 61. -/
noncomputable def e61x912 : Entry := ⟨((-45,-840,360),(840,-180,-315),(-360,-315,-780)),0,0,60⟩
/-- Rotation entry 913 in the panel certificates modulo 61. -/
noncomputable def e61x913 : Entry := ⟨((-840,315,-180),(-45,360,840),(-360,-780,315)),0,0,62⟩
/-- Rotation entry 914 in the panel certificates modulo 61. -/
noncomputable def e61x914 : Entry := ⟨((-815,-410,-70),(370,-785,290),(190,-230,-865)),2,0,21⟩
/-- Rotation entry 915 in the panel certificates modulo 61. -/
noncomputable def e61x915 : Entry := ⟨((-850,290,175),(335,650,550),(50,575,-710)),2,0,24⟩
/-- Rotation entry 916 in the panel certificates modulo 61. -/
noncomputable def e61x916 : Entry := ⟨((-470,-710,335),(10,385,830),(-785,430,-190)),2,0,37⟩
/-- Rotation entry 917 in the panel certificates modulo 61. -/
noncomputable def e61x917 : Entry := ⟨((-710,550,-175),(-50,-335,-850),(-575,-650,290)),2,0,40⟩
/-- Rotation entry 918 in the panel certificates modulo 61. -/
noncomputable def e61x918 : Entry := ⟨((-190,-430,-785),(335,710,-470),(830,-385,10)),2,0,41⟩
/-- Rotation entry 919 in the panel certificates modulo 61. -/
noncomputable def e61x919 : Entry := ⟨((-190,-370,-815),(230,785,-410),(-865,290,70)),2,0,43⟩
/-- Rotation entry 920 in the panel certificates modulo 61. -/
noncomputable def e61x920 : Entry := ⟨((-785,-470,-10),(190,-335,830),(430,-710,-385)),2,0,47⟩
/-- Rotation entry 921 in the panel certificates modulo 61. -/
noncomputable def e61x921 : Entry := ⟨((-550,710,175),(650,575,-290),(-335,-50,-850)),2,0,61⟩
/-- Rotation entry 922 in the panel certificates modulo 61. -/
noncomputable def e61x922 : Entry := ⟨((-815,-70,-410),(370,290,-785),(190,-865,-230)),3,0,23⟩
/-- Rotation entry 923 in the panel certificates modulo 61. -/
noncomputable def e61x923 : Entry := ⟨((-850,175,290),(335,550,650),(50,-710,575)),3,0,27⟩
/-- Rotation entry 924 in the panel certificates modulo 61. -/
noncomputable def e61x924 : Entry := ⟨((-785,-10,-470),(190,830,-335),(430,-385,-710)),3,0,32⟩
/-- Rotation entry 925 in the panel certificates modulo 61. -/
noncomputable def e61x925 : Entry := ⟨((-550,175,710),(650,-290,575),(-335,-850,-50)),3,0,37⟩
/-- Rotation entry 926 in the panel certificates modulo 61. -/
noncomputable def e61x926 : Entry := ⟨((-710,-175,550),(-50,-850,-335),(-575,290,-650)),3,0,54⟩
/-- Rotation entry 927 in the panel certificates modulo 61. -/
noncomputable def e61x927 : Entry := ⟨((-190,-815,-370),(230,-410,785),(-865,70,290)),3,0,57⟩
/-- Rotation entry 928 in the panel certificates modulo 61. -/
noncomputable def e61x928 : Entry := ⟨((-470,335,-710),(10,830,385),(-785,-190,430)),3,0,61⟩
/-- Rotation entry 929 in the panel certificates modulo 61. -/
noncomputable def e61x929 : Entry := ⟨((-645,540,360),(36,-477,780),(-648,-564,-315)),0,1,21⟩
/-- Rotation entry 930 in the panel certificates modulo 61. -/
noncomputable def e61x930 : Entry := ⟨((-732,549,0),(540,720,-165),(99,132,900)),0,1,24⟩
/-- Rotation entry 931 in the panel certificates modulo 61. -/
noncomputable def e61x931 : Entry := ⟨((-360,45,-840),(813,-216,-360),(-216,-888,45)),0,1,39⟩
/-- Rotation entry 932 in the panel certificates modulo 61. -/
noncomputable def e61x932 : Entry := ⟨((-180,-840,-315),(252,261,-840),(-861,252,-180)),0,1,40⟩
/-- Rotation entry 933 in the panel certificates modulo 61. -/
noncomputable def e61x933 : Entry := ⟨((477,-564,-540),(-36,-648,645),(-780,-315,-360)),0,1,43⟩
/-- Rotation entry 934 in the panel certificates modulo 61. -/
noncomputable def e61x934 : Entry := ⟨((-837,84,360),(216,-612,645),(300,675,540)),0,1,47⟩
/-- Rotation entry 935 in the panel certificates modulo 61. -/
noncomputable def e61x935 : Entry := ⟨((315,-180,-840),(-408,756,-315),(-756,-483,-180)),0,1,56⟩
/-- Rotation entry 936 in the panel certificates modulo 61. -/
noncomputable def e61x936 : Entry := ⟨((-645,360,540),(36,780,-477),(-648,-315,-564)),0,2,23⟩
/-- Rotation entry 937 in the panel certificates modulo 61. -/
noncomputable def e61x937 : Entry := ⟨((-540,165,-720),(99,900,132),(-732,0,549)),0,2,27⟩
/-- Rotation entry 938 in the panel certificates modulo 61. -/
noncomputable def e61x938 : Entry := ⟨((-837,360,84),(216,645,-612),(300,540,675)),0,2,32⟩
/-- Rotation entry 939 in the panel certificates modulo 61. -/
noncomputable def e61x939 : Entry := ⟨((315,-840,-180),(-408,-315,756),(-756,-180,-483)),0,2,39⟩
/-- Rotation entry 940 in the panel certificates modulo 61. -/
noncomputable def e61x940 : Entry := ⟨((-180,-315,-840),(252,-840,261),(-861,-180,252)),0,2,54⟩
/-- Rotation entry 941 in the panel certificates modulo 61. -/
noncomputable def e61x941 : Entry := ⟨((-360,-840,45),(813,-360,-216),(-216,45,-888)),0,2,56⟩
/-- Rotation entry 942 in the panel certificates modulo 61. -/
noncomputable def e61x942 : Entry := ⟨((477,-540,-564),(-36,645,-648),(-780,-360,-315)),0,2,57⟩
/-- Rotation entry 943 in the panel certificates modulo 61. -/
noncomputable def e61x943 : Entry := ⟨((-610,305,610),(610,610,305),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 944 in the panel certificates modulo 61. -/
noncomputable def e61x944 : Entry := ⟨((-610,-610,305),(305,-610,-610),(610,-305,610)),1,0,0⟩
/-- Rotation entry 945 in the panel certificates modulo 61. -/
noncomputable def e61x945 : Entry := ⟨((-610,610,305),(610,305,610),(-305,-610,610)),3,0,0⟩
/-- Rotation entry 946 in the panel certificates modulo 61. -/
noncomputable def e61x946 : Entry := ⟨((305,-610,-610),(-610,-610,305),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 947 in the panel certificates modulo 61. -/
noncomputable def e61x947 : Entry := ⟨((-732,549,0),(-549,-732,0),(0,0,-915)),0,1,0⟩
/-- Rotation entry 948 in the panel certificates modulo 61. -/
noncomputable def e61x948 : Entry := ⟨((-720,-360,435),(165,540,720),(540,-645,360)),0,0,4⟩
/-- Rotation entry 949 in the panel certificates modulo 61. -/
noncomputable def e61x949 : Entry := ⟨((-720,-360,-435),(540,-645,-360),(-165,-540,720)),0,0,5⟩
/-- Rotation entry 950 in the panel certificates modulo 61. -/
noncomputable def e61x950 : Entry := ⟨((-540,-720,-165),(-645,360,540),(360,-435,720)),0,0,23⟩
/-- Rotation entry 951 in the panel certificates modulo 61. -/
noncomputable def e61x951 : Entry := ⟨((360,-435,-720),(645,-360,540),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 952 in the panel certificates modulo 61. -/
noncomputable def e61x952 : Entry := ⟨((360,-720,-435),(645,540,-360),(-540,165,-720)),0,0,27⟩
/-- Rotation entry 953 in the panel certificates modulo 61. -/
noncomputable def e61x953 : Entry := ⟨((-180,840,-315),(-840,-45,360),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 954 in the panel certificates modulo 61. -/
noncomputable def e61x954 : Entry := ⟨((315,-180,-840),(780,-315,360),(-360,-840,45)),0,0,56⟩
/-- Rotation entry 955 in the panel certificates modulo 61. -/
noncomputable def e61x955 : Entry := ⟨((180,840,-315),(-315,360,780),(-840,45,-360)),0,0,58⟩
/-- Rotation entry 956 in the panel certificates modulo 61. -/
noncomputable def e61x956 : Entry := ⟨((-840,-180,-315),(45,-840,360),(-360,315,780)),0,0,61⟩
/-- Rotation entry 957 in the panel certificates modulo 61. -/
noncomputable def e61x957 : Entry := ⟨((-865,230,190),(-70,410,-815),(-290,-785,-370)),2,0,19⟩
/-- Rotation entry 958 in the panel certificates modulo 61. -/
noncomputable def e61x958 : Entry := ⟨((-710,-545,-190),(490,-410,-655),(-305,610,-610)),2,0,38⟩
/-- Rotation entry 959 in the panel certificates modulo 61. -/
noncomputable def e61x959 : Entry := ⟨((-655,-490,-410),(-610,305,610),(190,-710,545)),2,0,39⟩
/-- Rotation entry 960 in the panel certificates modulo 61. -/
noncomputable def e61x960 : Entry := ⟨((-710,550,-175),(-575,-650,290),(-50,-335,-850)),2,0,40⟩
/-- Rotation entry 961 in the panel certificates modulo 61. -/
noncomputable def e61x961 : Entry := ⟨((50,-850,-335),(710,-175,550),(-575,-290,650)),2,0,55⟩
/-- Rotation entry 962 in the panel certificates modulo 61. -/
noncomputable def e61x962 : Entry := ⟨((10,-830,-385),(785,-190,430),(470,335,-710)),2,0,60⟩
/-- Rotation entry 963 in the panel certificates modulo 61. -/
noncomputable def e61x963 : Entry := ⟨((-575,710,-50),(-290,-175,850),(-650,-550,-335)),3,0,19⟩
/-- Rotation entry 964 in the panel certificates modulo 61. -/
noncomputable def e61x964 : Entry := ⟨((-70,-290,-865),(815,370,-190),(410,-785,230)),3,0,38⟩
/-- Rotation entry 965 in the panel certificates modulo 61. -/
noncomputable def e61x965 : Entry := ⟨((370,-190,-815),(-290,-865,70),(-785,230,-410)),3,0,41⟩
/-- Rotation entry 966 in the panel certificates modulo 61. -/
noncomputable def e61x966 : Entry := ⟨((-575,290,-650),(-710,-175,550),(50,850,335)),3,0,54⟩
/-- Rotation entry 967 in the panel certificates modulo 61. -/
noncomputable def e61x967 : Entry := ⟨((-545,-190,-710),(-610,610,305),(410,655,-490)),3,0,55⟩
/-- Rotation entry 968 in the panel certificates modulo 61. -/
noncomputable def e61x968 : Entry := ⟨((-650,575,-290),(550,710,175),(-335,50,850)),3,0,60⟩
/-- Rotation entry 969 in the panel certificates modulo 61. -/
noncomputable def e61x969 : Entry := ⟨((-540,-165,-720),(-99,900,-132),(-732,0,549)),0,2,21⟩
/-- Rotation entry 970 in the panel certificates modulo 61. -/
noncomputable def e61x970 : Entry := ⟨((-645,-540,-360),(216,300,-837),(612,-675,-84)),0,2,28⟩
/-- Rotation entry 971 in the panel certificates modulo 61. -/
noncomputable def e61x971 : Entry := ⟨((-180,-840,-315),(-483,-180,756),(-756,315,-408)),0,2,40⟩
/-- Rotation entry 972 in the panel certificates modulo 61. -/
noncomputable def e61x972 : Entry := ⟨((-549,0,-732),(-732,0,549),(0,915,0)),0,2,0⟩
/-- Rotation entry 973 in the panel certificates modulo 61. -/
noncomputable def e61x973 : Entry := ⟨((0,549,-732),(915,0,0),(0,732,549)),0,6,0⟩
/-- Rotation entry 974 in the panel certificates modulo 61. -/
noncomputable def e61x974 : Entry := ⟨((-540,-360,-645),(720,-435,-360),(-165,-720,540)),0,0,3⟩
/-- Rotation entry 975 in the panel certificates modulo 61. -/
noncomputable def e61x975 : Entry := ⟨((-540,675,300),(300,540,-675),(-675,-300,-540)),0,0,48⟩
/-- Rotation entry 976 in the panel certificates modulo 61. -/
noncomputable def e61x976 : Entry := ⟨((-315,840,-180),(780,360,315),(360,-45,-840)),0,0,57⟩
/-- Rotation entry 977 in the panel certificates modulo 61. -/
noncomputable def e61x977 : Entry := ⟨((-785,370,290),(230,-190,865),(-410,-815,-70)),2,0,4⟩
/-- Rotation entry 978 in the panel certificates modulo 61. -/
noncomputable def e61x978 : Entry := ⟨((-545,-410,-610),(190,655,-610),(710,-490,-305)),2,0,12⟩
/-- Rotation entry 979 in the panel certificates modulo 61. -/
noncomputable def e61x979 : Entry := ⟨((-335,-830,-190),(710,-385,430),(470,-10,-785)),2,0,34⟩
/-- Rotation entry 980 in the panel certificates modulo 61. -/
noncomputable def e61x980 : Entry := ⟨((10,-910,-95),(190,95,-890),(-895,10,-190)),3,0,4⟩
/-- Rotation entry 981 in the panel certificates modulo 61. -/
noncomputable def e61x981 : Entry := ⟨((490,65,-770),(670,-490,385),(-385,-770,-310)),3,0,21⟩
/-- Rotation entry 982 in the panel certificates modulo 61. -/
noncomputable def e61x982 : Entry := ⟨((-815,-70,-410),(-370,-290,785),(190,-865,-230)),3,0,23⟩
/-- Rotation entry 983 in the panel certificates modulo 61. -/
noncomputable def e61x983 : Entry := ⟨((-910,-65,-70),(-70,910,65),(-65,-70,910)),3,0,34⟩
/-- Rotation entry 984 in the panel certificates modulo 61. -/
noncomputable def e61x984 : Entry := ⟨((-230,785,-410),(190,-370,-815),(-865,-290,-70)),3,0,42⟩
/-- Rotation entry 985 in the panel certificates modulo 61. -/
noncomputable def e61x985 : Entry := ⟨((-900,-165,0),(-132,720,549),(-99,540,-732)),0,2,12⟩
/-- Rotation entry 986 in the panel certificates modulo 61. -/
noncomputable def e61x986 : Entry := ⟨((-675,540,-300),(-252,165,864),(-564,-720,-27)),0,2,47⟩
/-- Rotation entry 987 in the panel certificates modulo 61. -/
noncomputable def e61x987 : Entry := ⟨((-144,435,-792),(840,360,45),(-333,720,456)),0,2,55⟩
/-- Rotation entry 988 in the panel certificates modulo 61. -/
noncomputable def e61x988 : Entry := ⟨((-540,-165,-720),(-645,540,360),(360,720,-435)),0,0,21⟩
/-- Rotation entry 989 in the panel certificates modulo 61. -/
noncomputable def e61x989 : Entry := ⟨((-792,435,144),(456,720,333),(-45,-360,840)),0,2,37⟩
/-- Rotation entry 990 in the panel certificates modulo 61. -/
noncomputable def e61x990 : Entry := ⟨((-813,-360,216),(-360,840,45),(216,45,888)),0,2,43⟩
/-- Rotation entry 991 in the panel certificates modulo 61. -/
noncomputable def e61x991 : Entry := ⟨((-830,-335,-190),(-223,50,886),(-314,850,-127)),2,2,32⟩
/-- Rotation entry 992 in the panel certificates modulo 61. -/
noncomputable def e61x992 : Entry := ⟨((-720,-435,-360),(540,-360,-645),(-165,720,-540)),0,0,10⟩
/-- Rotation entry 993 in the panel certificates modulo 61. -/
noncomputable def e61x993 : Entry := ⟨((-360,-645,-540),(-720,540,-165),(-435,-360,720)),0,0,17⟩
/-- Rotation entry 994 in the panel certificates modulo 61. -/
noncomputable def e61x994 : Entry := ⟨((0,-900,-165),(0,165,-900),(-915,0,0)),0,0,30⟩
/-- Rotation entry 995 in the panel certificates modulo 61. -/
noncomputable def e61x995 : Entry := ⟨((-840,-315,-180),(45,360,-840),(-360,780,315)),0,0,37⟩
/-- Rotation entry 996 in the panel certificates modulo 61. -/
noncomputable def e61x996 : Entry := ⟨((315,-840,-180),(780,360,-315),(-360,45,-840)),0,0,39⟩
/-- Rotation entry 997 in the panel certificates modulo 61. -/
noncomputable def e61x997 : Entry := ⟨((180,-315,840),(-315,780,360),(-840,-360,45)),0,0,41⟩
/-- Rotation entry 998 in the panel certificates modulo 61. -/
noncomputable def e61x998 : Entry := ⟨((-180,-315,840),(-840,360,-45),(-315,-780,-360)),0,0,44⟩
/-- Rotation entry 999 in the panel certificates modulo 61. -/
noncomputable def e61x999 : Entry := ⟨((-575,-50,710),(-290,850,-175),(-650,-335,-550)),2,0,16⟩
/-- Rotation entry 1000 in the panel certificates modulo 61. -/
noncomputable def e61x1000 : Entry := ⟨((-550,-175,-710),(-335,850,50),(-650,-290,575)),2,0,36⟩
/-- Rotation entry 1001 in the panel certificates modulo 61. -/
noncomputable def e61x1001 : Entry := ⟨((-575,-650,290),(-710,550,-175),(50,335,850)),2,0,40⟩
/-- Rotation entry 1002 in the panel certificates modulo 61. -/
noncomputable def e61x1002 : Entry := ⟨((-545,-710,-190),(-610,305,610),(410,-490,655)),2,0,45⟩
/-- Rotation entry 1003 in the panel certificates modulo 61. -/
noncomputable def e61x1003 : Entry := ⟨((370,-815,-190),(-290,70,-865),(-785,-410,230)),2,0,58⟩
/-- Rotation entry 1004 in the panel certificates modulo 61. -/
noncomputable def e61x1004 : Entry := ⟨((-70,-865,-290),(815,-190,370),(410,230,-785)),2,0,59⟩
/-- Rotation entry 1005 in the panel certificates modulo 61. -/
noncomputable def e61x1005 : Entry := ⟨((-865,190,230),(-70,-815,410),(-290,-370,-785)),3,0,16⟩
/-- Rotation entry 1006 in the panel certificates modulo 61. -/
noncomputable def e61x1006 : Entry := ⟨((10,-385,-830),(785,430,-190),(470,-710,335)),3,0,36⟩
/-- Rotation entry 1007 in the panel certificates modulo 61. -/
noncomputable def e61x1007 : Entry := ⟨((50,-335,-850),(710,550,-175),(-575,650,-290)),3,0,45⟩
/-- Rotation entry 1008 in the panel certificates modulo 61. -/
noncomputable def e61x1008 : Entry := ⟨((-710,-175,550),(-575,290,-650),(-50,-850,-335)),3,0,54⟩
/-- Rotation entry 1009 in the panel certificates modulo 61. -/
noncomputable def e61x1009 : Entry := ⟨((-655,-410,-490),(-610,610,305),(190,545,-710)),3,0,56⟩
/-- Rotation entry 1010 in the panel certificates modulo 61. -/
noncomputable def e61x1010 : Entry := ⟨((-710,-190,-545),(490,-655,-410),(-305,-610,610)),3,0,59⟩
/-- Rotation entry 1011 in the panel certificates modulo 61. -/
noncomputable def e61x1011 : Entry := ⟨((-732,549,0),(540,720,165),(-99,-132,900)),0,1,23⟩
/-- Rotation entry 1012 in the panel certificates modulo 61. -/
noncomputable def e61x1012 : Entry := ⟨((-645,-360,-540),(216,-837,300),(612,-84,-675)),0,1,26⟩
/-- Rotation entry 1013 in the panel certificates modulo 61. -/
noncomputable def e61x1013 : Entry := ⟨((-675,-300,540),(-252,864,165),(-564,-27,-720)),0,1,32⟩
/-- Rotation entry 1014 in the panel certificates modulo 61. -/
noncomputable def e61x1014 : Entry := ⟨((-180,-315,-840),(-483,756,-180),(-756,-408,315)),0,1,54⟩
/-- Rotation entry 1015 in the panel certificates modulo 61. -/
noncomputable def e61x1015 : Entry := ⟨((-549,-732,0),(-732,549,0),(0,0,915)),0,1,0⟩
/-- Rotation entry 1016 in the panel certificates modulo 61. -/
noncomputable def e61x1016 : Entry := ⟨((-830,-385,10),(-190,430,785),(-335,710,-470)),3,0,44⟩
/-- Rotation entry 1017 in the panel certificates modulo 61. -/
noncomputable def e61x1017 : Entry := ⟨((-483,756,180),(180,315,-840),(-756,-408,-315)),0,1,44⟩
/-- Rotation entry 1018 in the panel certificates modulo 61. -/
noncomputable def e61x1018 : Entry := ⟨((-813,216,-360),(-360,45,840),(216,888,45)),0,1,57⟩
/-- Rotation entry 1019 in the panel certificates modulo 61. -/
noncomputable def e61x1019 : Entry := ⟨((-830,-190,-335),(-223,886,50),(-314,-127,850)),3,1,47⟩
/-- Rotation entry 1020 in the panel certificates modulo 61. -/
noncomputable def e61x1020 : Entry := ⟨((0,-732,549),(915,0,0),(0,549,732)),0,5,0⟩
/-- Rotation entry 1021 in the panel certificates modulo 61. -/
noncomputable def e61x1021 : Entry := ⟨((-540,-645,-360),(720,-360,-435),(-165,540,-720)),0,0,8⟩
/-- Rotation entry 1022 in the panel certificates modulo 61. -/
noncomputable def e61x1022 : Entry := ⟨((0,-900,165),(0,-165,-900),(-915,0,0)),0,0,29⟩
/-- Rotation entry 1023 in the panel certificates modulo 61. -/
noncomputable def e61x1023 : Entry := ⟨((-540,300,675),(300,-675,540),(-675,-540,-300)),0,0,31⟩
/-- Rotation entry 1024 in the panel certificates modulo 61. -/
noncomputable def e61x1024 : Entry := ⟨((-315,-180,840),(780,315,360),(360,-840,-45)),0,0,43⟩
/-- Rotation entry 1025 in the panel certificates modulo 61. -/
noncomputable def e61x1025 : Entry := ⟨((10,-95,-910),(190,-890,95),(-895,-190,10)),2,0,2⟩
/-- Rotation entry 1026 in the panel certificates modulo 61. -/
noncomputable def e61x1026 : Entry := ⟨((-815,-410,-70),(-370,785,-290),(190,-230,-865)),2,0,21⟩
/-- Rotation entry 1027 in the panel certificates modulo 61. -/
noncomputable def e61x1027 : Entry := ⟨((490,-770,65),(670,385,-490),(-385,-310,-770)),2,0,23⟩
/-- Rotation entry 1028 in the panel certificates modulo 61. -/
noncomputable def e61x1028 : Entry := ⟨((-910,-70,-65),(-70,65,910),(-65,910,-70)),2,0,49⟩
/-- Rotation entry 1029 in the panel certificates modulo 61. -/
noncomputable def e61x1029 : Entry := ⟨((-230,-410,785),(190,-815,-370),(-865,-70,-290)),2,0,52⟩
/-- Rotation entry 1030 in the panel certificates modulo 61. -/
noncomputable def e61x1030 : Entry := ⟨((-785,290,370),(230,865,-190),(-410,-70,-815)),3,0,2⟩
/-- Rotation entry 1031 in the panel certificates modulo 61. -/
noncomputable def e61x1031 : Entry := ⟨((-545,-610,-410),(190,-610,655),(710,-305,-490)),3,0,7⟩
/-- Rotation entry 1032 in the panel certificates modulo 61. -/
noncomputable def e61x1032 : Entry := ⟨((-335,-190,-830),(710,430,-385),(470,-785,-10)),3,0,49⟩
/-- Rotation entry 1033 in the panel certificates modulo 61. -/
noncomputable def e61x1033 : Entry := ⟨((-900,0,-165),(-132,549,720),(-99,-732,540)),0,1,7⟩
/-- Rotation entry 1034 in the panel certificates modulo 61. -/
noncomputable def e61x1034 : Entry := ⟨((-144,-792,435),(840,45,360),(-333,456,720)),0,1,45⟩
/-- Rotation entry 1035 in the panel certificates modulo 61. -/
noncomputable def e61x1035 : Entry := ⟨((549,732,0),(0,0,-915),(-732,549,0)),0,1,0⟩
/-- Rotation entry 1036 in the panel certificates modulo 61. -/
noncomputable def e61x1036 : Entry := ⟨((549,0,732),(0,-915,0),(-732,0,549)),0,2,0⟩
/-- Rotation entry 1037 in the panel certificates modulo 61. -/
noncomputable def e61x1037 : Entry := ⟨((-549,732,0),(0,0,-915),(732,549,0)),0,4,0⟩
/-- Rotation entry 1038 in the panel certificates modulo 61. -/
noncomputable def e61x1038 : Entry := ⟨((610,610,-305),(671,-610,122),(122,305,854)),1,3,0⟩
/-- Rotation entry 1039 in the panel certificates modulo 61. -/
noncomputable def e61x1039 : Entry := ⟨((671,610,122),(610,-610,-305),(122,-305,854)),3,3,0⟩
/-- Rotation entry 1040 in the panel certificates modulo 61. -/
noncomputable def e61x1040 : Entry := ⟨((305,-122,854),(610,-610,-305),(610,671,-122)),3,5,0⟩
/-- Rotation entry 1041 in the panel certificates modulo 61. -/
noncomputable def e61x1041 : Entry := ⟨((610,122,671),(305,-854,-122),(610,305,-610)),4,5,0⟩
/-- Rotation entry 1042 in the panel certificates modulo 61. -/
noncomputable def e61x1042 : Entry := ⟨((0,0,915),(-165,-900,0),(-900,165,0)),0,0,1⟩
/-- Rotation entry 1043 in the panel certificates modulo 61. -/
noncomputable def e61x1043 : Entry := ⟨((165,720,540),(-720,435,-360),(-540,-360,645)),0,0,2⟩
/-- Rotation entry 1044 in the panel certificates modulo 61. -/
noncomputable def e61x1044 : Entry := ⟨((165,540,720),(-720,-360,435),(-540,645,-360)),0,0,4⟩
/-- Rotation entry 1045 in the panel certificates modulo 61. -/
noncomputable def e61x1045 : Entry := ⟨((0,915,0),(-165,0,-900),(-900,0,165)),0,0,6⟩
/-- Rotation entry 1046 in the panel certificates modulo 61. -/
noncomputable def e61x1046 : Entry := ⟨((0,915,0),(165,0,-900),(900,0,165)),0,0,7⟩
/-- Rotation entry 1047 in the panel certificates modulo 61. -/
noncomputable def e61x1047 : Entry := ⟨((-165,540,720),(720,-360,435),(540,645,-360)),0,0,9⟩
/-- Rotation entry 1048 in the panel certificates modulo 61. -/
noncomputable def e61x1048 : Entry := ⟨((540,-360,645),(165,-720,-540),(720,435,-360)),0,0,11⟩
/-- Rotation entry 1049 in the panel certificates modulo 61. -/
noncomputable def e61x1049 : Entry := ⟨((0,0,915),(165,-900,0),(900,165,0)),0,0,12⟩
/-- Rotation entry 1050 in the panel certificates modulo 61. -/
noncomputable def e61x1050 : Entry := ⟨((360,540,-645),(-720,-165,-540),(-435,720,360)),0,0,13⟩
/-- Rotation entry 1051 in the panel certificates modulo 61. -/
noncomputable def e61x1051 : Entry := ⟨((-360,540,-645),(720,-165,-540),(435,720,360)),0,0,20⟩
/-- Rotation entry 1052 in the panel certificates modulo 61. -/
noncomputable def e61x1052 : Entry := ⟨((360,720,435),(-645,540,-360),(540,165,-720)),0,0,22⟩
/-- Rotation entry 1053 in the panel certificates modulo 61. -/
noncomputable def e61x1053 : Entry := ⟨((360,435,720),(-645,-360,540),(540,-720,165)),0,0,25⟩
/-- Rotation entry 1054 in the panel certificates modulo 61. -/
noncomputable def e61x1054 : Entry := ⟨((645,360,540),(540,-720,-165),(360,435,-720)),0,0,26⟩
/-- Rotation entry 1055 in the panel certificates modulo 61. -/
noncomputable def e61x1055 : Entry := ⟨((645,540,-360),(360,-720,-435),(540,-165,720)),0,0,27⟩
/-- Rotation entry 1056 in the panel certificates modulo 61. -/
noncomputable def e61x1056 : Entry := ⟨((645,540,360),(540,-165,-720),(360,-720,435)),0,0,28⟩
/-- Rotation entry 1057 in the panel certificates modulo 61. -/
noncomputable def e61x1057 : Entry := ⟨((300,540,675),(540,-675,300),(675,300,-540)),0,0,32⟩
/-- Rotation entry 1058 in the panel certificates modulo 61. -/
noncomputable def e61x1058 : Entry := ⟨((675,-300,540),(300,-540,-675),(540,675,-300)),0,0,33⟩
/-- Rotation entry 1059 in the panel certificates modulo 61. -/
noncomputable def e61x1059 : Entry := ⟨((-45,840,360),(360,-315,780),(-840,-180,315)),0,0,35⟩
/-- Rotation entry 1060 in the panel certificates modulo 61. -/
noncomputable def e61x1060 : Entry := ⟨((-840,315,180),(-45,360,-840),(360,780,315)),0,0,36⟩
/-- Rotation entry 1061 in the panel certificates modulo 61. -/
noncomputable def e61x1061 : Entry := ⟨((840,315,180),(45,360,-840),(-360,780,315)),0,0,37⟩
/-- Rotation entry 1062 in the panel certificates modulo 61. -/
noncomputable def e61x1062 : Entry := ⟨((45,840,360),(-360,-315,780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 1063 in the panel certificates modulo 61. -/
noncomputable def e61x1063 : Entry := ⟨((360,-45,840),(780,360,-315),(-315,840,180)),0,0,39⟩
/-- Rotation entry 1064 in the panel certificates modulo 61. -/
noncomputable def e61x1064 : Entry := ⟨((315,-360,780),(840,-45,-360),(180,840,315)),0,0,40⟩
/-- Rotation entry 1065 in the panel certificates modulo 61. -/
noncomputable def e61x1065 : Entry := ⟨((-315,780,360),(180,-315,840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 1066 in the panel certificates modulo 61. -/
noncomputable def e61x1066 : Entry := ⟨((-780,315,360),(-315,180,-840),(360,840,45)),0,0,42⟩
/-- Rotation entry 1067 in the panel certificates modulo 61. -/
noncomputable def e61x1067 : Entry := ⟨((780,315,360),(315,180,-840),(-360,840,45)),0,0,43⟩
/-- Rotation entry 1068 in the panel certificates modulo 61. -/
noncomputable def e61x1068 : Entry := ⟨((315,780,360),(-180,-315,840),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 1069 in the panel certificates modulo 61. -/
noncomputable def e61x1069 : Entry := ⟨((-360,-45,840),(-780,360,-315),(315,840,180)),0,0,46⟩
/-- Rotation entry 1070 in the panel certificates modulo 61. -/
noncomputable def e61x1070 : Entry := ⟨((300,540,-675),(-540,675,300),(675,300,540)),0,0,48⟩
/-- Rotation entry 1071 in the panel certificates modulo 61. -/
noncomputable def e61x1071 : Entry := ⟨((675,540,-300),(300,-675,-540),(540,-300,675)),0,0,50⟩
/-- Rotation entry 1072 in the panel certificates modulo 61. -/
noncomputable def e61x1072 : Entry := ⟨((-360,840,-45),(-780,-315,360),(315,180,840)),0,0,53⟩
/-- Rotation entry 1073 in the panel certificates modulo 61. -/
noncomputable def e61x1073 : Entry := ⟨((315,780,-360),(840,-360,-45),(180,315,840)),0,0,54⟩
/-- Rotation entry 1074 in the panel certificates modulo 61. -/
noncomputable def e61x1074 : Entry := ⟨((-315,780,-360),(-840,-360,-45),(-180,315,840)),0,0,55⟩
/-- Rotation entry 1075 in the panel certificates modulo 61. -/
noncomputable def e61x1075 : Entry := ⟨((780,-315,360),(315,-180,-840),(360,840,-45)),0,0,56⟩
/-- Rotation entry 1076 in the panel certificates modulo 61. -/
noncomputable def e61x1076 : Entry := ⟨((780,360,315),(315,-840,180),(-360,45,840)),0,0,57⟩
/-- Rotation entry 1077 in the panel certificates modulo 61. -/
noncomputable def e61x1077 : Entry := ⟨((-315,360,780),(180,840,-315),(840,-45,360)),0,0,58⟩
/-- Rotation entry 1078 in the panel certificates modulo 61. -/
noncomputable def e61x1078 : Entry := ⟨((45,360,840),(-360,780,-315),(840,315,-180)),0,0,59⟩
/-- Rotation entry 1079 in the panel certificates modulo 61. -/
noncomputable def e61x1079 : Entry := ⟨((840,180,315),(45,-840,360),(-360,315,780)),0,0,61⟩
/-- Rotation entry 1080 in the panel certificates modulo 61. -/
noncomputable def e61x1080 : Entry := ⟨((-45,360,840),(-840,315,-180),(360,780,-315)),0,0,62⟩
/-- Rotation entry 1081 in the panel certificates modulo 61. -/
noncomputable def e61x1081 : Entry := ⟨((-190,890,95),(-895,-190,-10),(-10,95,-910)),1,0,3⟩
/-- Rotation entry 1082 in the panel certificates modulo 61. -/
noncomputable def e61x1082 : Entry := ⟨((-95,10,910),(-190,-895,-10),(-890,190,-95)),1,0,14⟩
/-- Rotation entry 1083 in the panel certificates modulo 61. -/
noncomputable def e61x1083 : Entry := ⟨((650,335,-550),(-575,-50,-710),(-290,850,175)),1,0,15⟩
/-- Rotation entry 1084 in the panel certificates modulo 61. -/
noncomputable def e61x1084 : Entry := ⟨((335,470,710),(830,-10,-385),(190,-785,430)),1,0,45⟩
/-- Rotation entry 1085 in the panel certificates modulo 61. -/
noncomputable def e61x1085 : Entry := ⟨((470,-10,785),(710,-385,-430),(335,830,-190)),1,0,47⟩
/-- Rotation entry 1086 in the panel certificates modulo 61. -/
noncomputable def e61x1086 : Entry := ⟨((-410,490,655),(-610,305,-610),(545,710,-190)),1,0,51⟩
/-- Rotation entry 1087 in the panel certificates modulo 61. -/
noncomputable def e61x1087 : Entry := ⟨((710,575,-50),(-550,650,-335),(175,-290,-850)),2,0,3⟩
/-- Rotation entry 1088 in the panel certificates modulo 61. -/
noncomputable def e61x1088 : Entry := ⟨((175,850,290),(-710,-50,575),(550,-335,650)),2,0,5⟩
/-- Rotation entry 1089 in the panel certificates modulo 61. -/
noncomputable def e61x1089 : Entry := ⟨((-65,490,770),(-770,385,-310),(490,670,-385)),2,0,8⟩
/-- Rotation entry 1090 in the panel certificates modulo 61. -/
noncomputable def e61x1090 : Entry := ⟨((290,-175,850),(-575,-710,50),(-650,550,335)),2,0,14⟩
/-- Rotation entry 1091 in the panel certificates modulo 61. -/
noncomputable def e61x1091 : Entry := ⟨((385,670,-490),(-310,-385,-770),(-770,490,65)),2,0,15⟩
/-- Rotation entry 1092 in the panel certificates modulo 61. -/
noncomputable def e61x1092 : Entry := ⟨((-370,785,-290),(-815,-410,-70),(-190,230,865)),2,0,21⟩
/-- Rotation entry 1093 in the panel certificates modulo 61. -/
noncomputable def e61x1093 : Entry := ⟨((305,710,490),(-610,545,-410),(-610,-190,655)),2,0,29⟩
/-- Rotation entry 1094 in the panel certificates modulo 61. -/
noncomputable def e61x1094 : Entry := ⟨((-305,490,710),(610,-410,545),(610,655,-190)),2,0,30⟩
/-- Rotation entry 1095 in the panel certificates modulo 61. -/
noncomputable def e61x1095 : Entry := ⟨((190,-335,830),(-785,-470,-10),(-430,710,385)),2,0,47⟩
/-- Rotation entry 1096 in the panel certificates modulo 61. -/
noncomputable def e61x1096 : Entry := ⟨((-190,785,430),(-830,10,-385),(335,470,-710)),2,0,51⟩
/-- Rotation entry 1097 in the panel certificates modulo 61. -/
noncomputable def e61x1097 : Entry := ⟨((785,-290,370),(-230,-865,-190),(-410,-70,815)),4,0,3⟩
/-- Rotation entry 1098 in the panel certificates modulo 61. -/
noncomputable def e61x1098 : Entry := ⟨((895,-10,-190),(190,95,890),(-10,910,-95)),4,0,5⟩
/-- Rotation entry 1099 in the panel certificates modulo 61. -/
noncomputable def e61x1099 : Entry := ⟨((785,370,-290),(-230,-190,-865),(-410,815,-70)),4,0,8⟩
/-- Rotation entry 1100 in the panel certificates modulo 61. -/
noncomputable def e61x1100 : Entry := ⟨((310,770,-385),(-770,65,-490),(385,-490,-670)),4,0,14⟩
/-- Rotation entry 1101 in the panel certificates modulo 61. -/
noncomputable def e61x1101 : Entry := ⟨((-95,-190,890),(910,-10,95),(-10,895,190)),4,0,21⟩
/-- Rotation entry 1102 in the panel certificates modulo 61. -/
noncomputable def e61x1102 : Entry := ⟨((190,335,830),(-430,-710,385),(-785,470,-10)),4,0,31⟩
/-- Rotation entry 1103 in the panel certificates modulo 61. -/
noncomputable def e61x1103 : Entry := ⟨((-70,910,-65),(910,65,-70),(65,70,910)),4,0,47⟩
/-- Rotation entry 1104 in the panel certificates modulo 61. -/
noncomputable def e61x1104 : Entry := ⟨((477,780,-36),(-564,315,-648),(540,-360,-645)),0,3,10⟩
/-- Rotation entry 1105 in the panel certificates modulo 61. -/
noncomputable def e61x1105 : Entry := ⟨((549,720,-132),(732,-540,99),(0,-165,-900)),0,3,29⟩
/-- Rotation entry 1106 in the panel certificates modulo 61. -/
noncomputable def e61x1106 : Entry := ⟨((0,-165,900),(549,-720,-132),(732,540,99)),0,3,30⟩
/-- Rotation entry 1107 in the panel certificates modulo 61. -/
noncomputable def e61x1107 : Entry := ⟨((483,-180,756),(180,-840,-315),(-756,-315,408)),0,3,45⟩
/-- Rotation entry 1108 in the panel certificates modulo 61. -/
noncomputable def e61x1108 : Entry := ⟨((-540,645,360),(-675,-612,84),(300,-216,837)),0,5,5⟩
/-- Rotation entry 1109 in the panel certificates modulo 61. -/
noncomputable def e61x1109 : Entry := ⟨((540,645,360),(675,-612,84),(-300,-216,837)),0,5,8⟩
/-- Rotation entry 1110 in the panel certificates modulo 61. -/
noncomputable def e61x1110 : Entry := ⟨((-165,720,-540),(900,132,-99),(0,549,732)),0,5,10⟩
/-- Rotation entry 1111 in the panel certificates modulo 61. -/
noncomputable def e61x1111 : Entry := ⟨((-300,864,27),(-675,-252,564),(-540,-165,-720)),0,5,21⟩
/-- Rotation entry 1112 in the panel certificates modulo 61. -/
noncomputable def e61x1112 : Entry := ⟨((915,0,0),(0,621,-672),(0,672,621)),0,5,29⟩
/-- Rotation entry 1113 in the panel certificates modulo 61. -/
noncomputable def e61x1113 : Entry := ⟨((915,0,0),(0,819,-408),(0,408,819)),0,5,30⟩
/-- Rotation entry 1114 in the panel certificates modulo 61. -/
noncomputable def e61x1114 : Entry := ⟨((840,45,360),(-360,216,813),(45,888,-216)),0,5,45⟩
/-- Rotation entry 1115 in the panel certificates modulo 61. -/
noncomputable def e61x1115 : Entry := ⟨((865,-190,230),(-118,430,799),(274,785,-382)),4,3,15⟩
/-- Rotation entry 1116 in the panel certificates modulo 61. -/
noncomputable def e61x1116 : Entry := ⟨((-549,0,732),(0,-915,0),(732,0,549)),0,3,0⟩
/-- Rotation entry 1117 in the panel certificates modulo 61. -/
noncomputable def e61x1117 : Entry := ⟨((-305,-122,854),(-610,-610,-305),(-610,671,-122)),2,5,0⟩
/-- Rotation entry 1118 in the panel certificates modulo 61. -/
noncomputable def e61x1118 : Entry := ⟨((305,854,-122),(610,-305,-610),(610,-122,671)),2,6,0⟩
/-- Rotation entry 1119 in the panel certificates modulo 61. -/
noncomputable def e61x1119 : Entry := ⟨((-305,854,-122),(-610,-305,-610),(-610,-122,671)),3,6,0⟩
/-- Rotation entry 1120 in the panel certificates modulo 61. -/
noncomputable def e61x1120 : Entry := ⟨((610,671,122),(305,-122,-854),(610,-610,305)),4,6,0⟩
/-- Rotation entry 1121 in the panel certificates modulo 61. -/
noncomputable def e61x1121 : Entry := ⟨((300,-675,540),(-540,300,675),(675,540,300)),0,0,31⟩
/-- Rotation entry 1122 in the panel certificates modulo 61. -/
noncomputable def e61x1122 : Entry := ⟨((-45,840,360),(-840,-180,315),(360,-315,780)),0,0,35⟩
/-- Rotation entry 1123 in the panel certificates modulo 61. -/
noncomputable def e61x1123 : Entry := ⟨((-315,-360,780),(-840,-45,-360),(-180,840,315)),0,0,45⟩
/-- Rotation entry 1124 in the panel certificates modulo 61. -/
noncomputable def e61x1124 : Entry := ⟨((300,675,540),(540,300,-675),(675,-540,300)),0,0,47⟩
/-- Rotation entry 1125 in the panel certificates modulo 61. -/
noncomputable def e61x1125 : Entry := ⟨((-780,360,315),(-315,-840,180),(360,45,840)),0,0,52⟩
/-- Rotation entry 1126 in the panel certificates modulo 61. -/
noncomputable def e61x1126 : Entry := ⟨((-840,180,315),(-45,-840,360),(360,315,780)),0,0,60⟩
/-- Rotation entry 1127 in the panel certificates modulo 61. -/
noncomputable def e61x1127 : Entry := ⟨((-190,95,890),(-895,-10,-190),(-10,-910,95)),1,0,8⟩
/-- Rotation entry 1128 in the panel certificates modulo 61. -/
noncomputable def e61x1128 : Entry := ⟨((290,-370,785),(-865,-190,230),(-70,815,410)),1,0,18⟩
/-- Rotation entry 1129 in the panel certificates modulo 61. -/
noncomputable def e61x1129 : Entry := ⟨((290,785,-370),(-865,230,-190),(-70,410,815)),1,0,20⟩
/-- Rotation entry 1130 in the panel certificates modulo 61. -/
noncomputable def e61x1130 : Entry := ⟨((-165,-540,720),(-900,99,-132),(0,732,549)),0,6,5⟩
/-- Rotation entry 1131 in the panel certificates modulo 61. -/
noncomputable def e61x1131 : Entry := ⟨((-540,360,645),(675,-84,612),(300,837,-216)),0,6,10⟩
/-- Rotation entry 1132 in the panel certificates modulo 61. -/
noncomputable def e61x1132 : Entry := ⟨((915,0,0),(0,-408,819),(0,819,408)),0,6,29⟩
/-- Rotation entry 1133 in the panel certificates modulo 61. -/
noncomputable def e61x1133 : Entry := ⟨((915,0,0),(0,-672,621),(0,621,672)),0,6,30⟩
/-- Rotation entry 1134 in the panel certificates modulo 61. -/
noncomputable def e61x1134 : Entry := ⟨((-650,577,286),(-335,-650,550),(550,286,673)),1,5,23⟩
/-- Rotation entry 1135 in the panel certificates modulo 61. -/
noncomputable def e61x1135 : Entry := ⟨((-650,286,577),(-335,550,-650),(550,673,286)),1,6,21⟩
/-- Rotation entry 1136 in the panel certificates modulo 61. -/
noncomputable def e61x1136 : Entry := ⟨((-610,305,610),(-545,-710,-190),(410,-490,655)),2,0,45⟩
/-- Rotation entry 1137 in the panel certificates modulo 61. -/
noncomputable def e61x1137 : Entry := ⟨((-780,315,360),(315,-180,840),(360,840,45)),0,0,42⟩
/-- Rotation entry 1138 in the panel certificates modulo 61. -/
noncomputable def e61x1138 : Entry := ⟨((645,-216,612),(540,-300,-675),(-360,-837,84)),0,5,31⟩
/-- Rotation entry 1139 in the panel certificates modulo 61. -/
noncomputable def e61x1139 : Entry := ⟨((-645,540,360),(-540,-165,-720),(-360,-720,435)),0,0,21⟩
/-- Rotation entry 1140 in the panel certificates modulo 61. -/
noncomputable def e61x1140 : Entry := ⟨((-645,360,540),(-540,-720,-165),(-360,435,-720)),0,0,23⟩
/-- Rotation entry 1141 in the panel certificates modulo 61. -/
noncomputable def e61x1141 : Entry := ⟨((-410,655,490),(-610,-610,305),(545,-190,710)),1,0,44⟩
/-- Rotation entry 1142 in the panel certificates modulo 61. -/
noncomputable def e61x1142 : Entry := ⟨((-540,300,675),(720,27,564),(165,864,-252)),0,6,31⟩
/-- Rotation entry 1143 in the panel certificates modulo 61. -/
noncomputable def e61x1143 : Entry := ⟨((770,65,-490),(-310,770,-385),(385,490,670)),1,0,19⟩
/-- Rotation entry 1144 in the panel certificates modulo 61. -/
noncomputable def e61x1144 : Entry := ⟨((-335,550,-650),(-850,-175,290),(50,710,575)),1,0,21⟩
/-- Rotation entry 1145 in the panel certificates modulo 61. -/
noncomputable def e61x1145 : Entry := ⟨((65,770,490),(770,-310,385),(-490,-385,670)),2,0,10⟩
/-- Rotation entry 1146 in the panel certificates modulo 61. -/
noncomputable def e61x1146 : Entry := ⟨((-865,230,190),(-70,410,-815),(290,785,370)),2,0,19⟩
/-- Rotation entry 1147 in the panel certificates modulo 61. -/
noncomputable def e61x1147 : Entry := ⟨((70,910,65),(910,-65,-70),(-65,70,-910)),2,0,31⟩
/-- Rotation entry 1148 in the panel certificates modulo 61. -/
noncomputable def e61x1148 : Entry := ⟨((483,180,756),(756,-315,-408),(-180,-840,315)),0,3,58⟩
/-- Rotation entry 1149 in the panel certificates modulo 61. -/
noncomputable def e61x1149 : Entry := ⟨((360,540,645),(-315,-564,648),(780,-477,-36)),0,5,14⟩
/-- Rotation entry 1150 in the panel certificates modulo 61. -/
noncomputable def e61x1150 : Entry := ⟨((-360,699,-468),(315,-360,-780),(780,468,99)),0,5,58⟩
/-- Rotation entry 1151 in the panel certificates modulo 61. -/
noncomputable def e61x1151 : Entry := ⟨((610,305,-610),(610,122,671),(-305,854,122)),4,5,0⟩
/-- Rotation entry 1152 in the panel certificates modulo 61. -/
noncomputable def e61x1152 : Entry := ⟨((645,-360,540),(360,-435,-720),(540,720,-165)),0,0,24⟩
/-- Rotation entry 1153 in the panel certificates modulo 61. -/
noncomputable def e61x1153 : Entry := ⟨((45,360,840),(840,315,-180),(-360,780,-315)),0,0,59⟩
/-- Rotation entry 1154 in the panel certificates modulo 61. -/
noncomputable def e61x1154 : Entry := ⟨((-785,370,-290),(230,-190,-865),(410,815,-70)),1,0,5⟩
/-- Rotation entry 1155 in the panel certificates modulo 61. -/
noncomputable def e61x1155 : Entry := ⟨((710,545,-190),(305,-610,-610),(-490,410,-655)),1,0,60⟩
/-- Rotation entry 1156 in the panel certificates modulo 61. -/
noncomputable def e61x1156 : Entry := ⟨((-230,865,-190),(-785,-290,-370),(-410,70,815)),2,0,11⟩
/-- Rotation entry 1157 in the panel certificates modulo 61. -/
noncomputable def e61x1157 : Entry := ⟨((-335,550,650),(50,710,-575),(850,175,290)),2,0,22⟩
/-- Rotation entry 1158 in the panel certificates modulo 61. -/
noncomputable def e61x1158 : Entry := ⟨((-610,305,610),(-545,-710,-190),(-410,490,-655)),2,0,45⟩
/-- Rotation entry 1159 in the panel certificates modulo 61. -/
noncomputable def e61x1159 : Entry := ⟨((190,890,95),(895,-190,-10),(10,95,-910)),4,0,10⟩
/-- Rotation entry 1160 in the panel certificates modulo 61. -/
noncomputable def e61x1160 : Entry := ⟨((-290,-370,785),(865,-190,230),(70,815,410)),4,0,15⟩
/-- Rotation entry 1161 in the panel certificates modulo 61. -/
noncomputable def e61x1161 : Entry := ⟨((95,10,910),(190,-895,-10),(890,190,-95)),4,0,19⟩
/-- Rotation entry 1162 in the panel certificates modulo 61. -/
noncomputable def e61x1162 : Entry := ⟨((490,65,770),(670,-490,-385),(385,770,-310)),4,0,22⟩
/-- Rotation entry 1163 in the panel certificates modulo 61. -/
noncomputable def e61x1163 : Entry := ⟨((-785,410,230),(-370,-815,190),(290,70,865)),4,0,45⟩
/-- Rotation entry 1164 in the panel certificates modulo 61. -/
noncomputable def e61x1164 : Entry := ⟨((-410,785,230),(-815,-370,-190),(70,290,-865)),4,0,60⟩
/-- Rotation entry 1165 in the panel certificates modulo 61. -/
noncomputable def e61x1165 : Entry := ⟨((-720,435,360),(-531,-720,-192),(192,-360,819)),0,3,3⟩
/-- Rotation entry 1166 in the panel certificates modulo 61. -/
noncomputable def e61x1166 : Entry := ⟨((192,360,819),(-720,-435,360),(-531,720,-192)),0,3,11⟩
/-- Rotation entry 1167 in the panel certificates modulo 61. -/
noncomputable def e61x1167 : Entry := ⟨((-675,84,612),(-540,360,-645),(300,837,216)),0,5,11⟩
/-- Rotation entry 1168 in the panel certificates modulo 61. -/
noncomputable def e61x1168 : Entry := ⟨((360,720,435),(-840,333,144),(-45,-456,792)),0,5,22⟩
/-- Rotation entry 1169 in the panel certificates modulo 61. -/
noncomputable def e61x1169 : Entry := ⟨((-610,305,-610),(-610,122,671),(305,854,122)),1,5,0⟩
/-- Rotation entry 1170 in the panel certificates modulo 61. -/
noncomputable def e61x1170 : Entry := ⟨((-671,610,122),(-610,-610,-305),(-122,-305,854)),2,2,0⟩
/-- Rotation entry 1171 in the panel certificates modulo 61. -/
noncomputable def e61x1171 : Entry := ⟨((-610,610,-305),(-671,-610,122),(-122,305,854)),4,2,0⟩
/-- Rotation entry 1172 in the panel certificates modulo 61. -/
noncomputable def e61x1172 : Entry := ⟨((720,540,-165),(360,-645,-540),(-435,360,-720)),0,0,16⟩
/-- Rotation entry 1173 in the panel certificates modulo 61. -/
noncomputable def e61x1173 : Entry := ⟨((-300,540,675),(-540,-675,300),(-675,300,-540)),0,0,33⟩
/-- Rotation entry 1174 in the panel certificates modulo 61. -/
noncomputable def e61x1174 : Entry := ⟨((360,840,-45),(780,-315,360),(-315,180,840)),0,0,56⟩
/-- Rotation entry 1175 in the panel certificates modulo 61. -/
noncomputable def e61x1175 : Entry := ⟨((410,545,-610),(-655,-190,-610),(-490,710,305)),1,0,1⟩
/-- Rotation entry 1176 in the panel certificates modulo 61. -/
noncomputable def e61x1176 : Entry := ⟨((670,385,490),(-385,-310,770),(-490,770,65)),1,0,24⟩
/-- Rotation entry 1177 in the panel certificates modulo 61. -/
noncomputable def e61x1177 : Entry := ⟨((-385,710,-430),(10,-470,-785),(830,335,-190)),1,0,48⟩
/-- Rotation entry 1178 in the panel certificates modulo 61. -/
noncomputable def e61x1178 : Entry := ⟨((335,650,550),(-50,-575,710),(-850,290,175)),2,0,24⟩
/-- Rotation entry 1179 in the panel certificates modulo 61. -/
noncomputable def e61x1179 : Entry := ⟨((470,785,10),(-710,430,-385),(-335,190,830)),2,0,48⟩
/-- Rotation entry 1180 in the panel certificates modulo 61. -/
noncomputable def e61x1180 : Entry := ⟨((-190,655,-610),(545,-410,-610),(710,490,305)),3,0,1⟩
/-- Rotation entry 1181 in the panel certificates modulo 61. -/
noncomputable def e61x1181 : Entry := ⟨((230,865,-190),(785,-290,-370),(410,70,815)),3,0,2⟩
/-- Rotation entry 1182 in the panel certificates modulo 61. -/
noncomputable def e61x1182 : Entry := ⟨((-65,770,490),(-770,-310,385),(490,-385,670)),3,0,3⟩
/-- Rotation entry 1183 in the panel certificates modulo 61. -/
noncomputable def e61x1183 : Entry := ⟨((-490,670,-385),(-65,-490,-770),(770,385,-310)),3,0,5⟩
/-- Rotation entry 1184 in the panel certificates modulo 61. -/
noncomputable def e61x1184 : Entry := ⟨((175,290,850),(-710,575,-50),(550,650,-335)),3,0,10⟩
/-- Rotation entry 1185 in the panel certificates modulo 61. -/
noncomputable def e61x1185 : Entry := ⟨((865,230,190),(70,410,-815),(-290,785,370)),3,0,14⟩
/-- Rotation entry 1186 in the panel certificates modulo 61. -/
noncomputable def e61x1186 : Entry := ⟨((95,910,-10),(-190,10,-895),(890,-95,-190)),3,0,15⟩
/-- Rotation entry 1187 in the panel certificates modulo 61. -/
noncomputable def e61x1187 : Entry := ⟨((-290,-175,850),(575,-710,50),(650,550,335)),3,0,19⟩
/-- Rotation entry 1188 in the panel certificates modulo 61. -/
noncomputable def e61x1188 : Entry := ⟨((-305,710,490),(610,-190,655),(610,545,-410)),3,0,29⟩
/-- Rotation entry 1189 in the panel certificates modulo 61. -/
noncomputable def e61x1189 : Entry := ⟨((305,490,710),(-610,-410,545),(-610,655,-190)),3,0,30⟩
/-- Rotation entry 1190 in the panel certificates modulo 61. -/
noncomputable def e61x1190 : Entry := ⟨((470,10,785),(-710,-385,430),(-335,830,190)),3,0,31⟩
/-- Rotation entry 1191 in the panel certificates modulo 61. -/
noncomputable def e61x1191 : Entry := ⟨((430,-385,710),(-785,-10,470),(190,830,335)),4,0,48⟩
/-- Rotation entry 1192 in the panel certificates modulo 61. -/
noncomputable def e61x1192 : Entry := ⟨((-192,360,819),(720,-435,360),(-531,-720,192)),0,2,2⟩
/-- Rotation entry 1193 in the panel certificates modulo 61. -/
noncomputable def e61x1193 : Entry := ⟨((-165,540,-720),(864,300,27),(-252,675,564)),0,2,8⟩
/-- Rotation entry 1194 in the panel certificates modulo 61. -/
noncomputable def e61x1194 : Entry := ⟨((720,435,360),(531,-720,-192),(-192,-360,819)),0,2,10⟩
/-- Rotation entry 1195 in the panel certificates modulo 61. -/
noncomputable def e61x1195 : Entry := ⟨((-564,315,648),(-477,-780,-36),(540,-360,645)),0,2,11⟩
/-- Rotation entry 1196 in the panel certificates modulo 61. -/
noncomputable def e61x1196 : Entry := ⟨((720,165,-540),(-549,0,-732),(-132,900,99)),0,2,14⟩
/-- Rotation entry 1197 in the panel certificates modulo 61. -/
noncomputable def e61x1197 : Entry := ⟨((612,675,-84),(645,-540,360),(-216,300,837)),0,2,22⟩
/-- Rotation entry 1198 in the panel certificates modulo 61. -/
noncomputable def e61x1198 : Entry := ⟨((819,360,192),(-192,720,-531),(-360,435,720)),0,2,24⟩
/-- Rotation entry 1199 in the panel certificates modulo 61. -/
noncomputable def e61x1199 : Entry := ⟨((-549,720,-132),(-732,-540,99),(0,-165,-900)),0,2,29⟩
/-- Rotation entry 1200 in the panel certificates modulo 61. -/
noncomputable def e61x1200 : Entry := ⟨((549,720,132),(732,-540,-99),(0,165,-900)),0,2,30⟩
/-- Rotation entry 1201 in the panel certificates modulo 61. -/
noncomputable def e61x1201 : Entry := ⟨((675,540,300),(564,-720,27),(252,165,-864)),0,2,31⟩
/-- Rotation entry 1202 in the panel certificates modulo 61. -/
noncomputable def e61x1202 : Entry := ⟨((132,720,549),(-900,165,0),(-99,-540,732)),0,3,1⟩
/-- Rotation entry 1203 in the panel certificates modulo 61. -/
noncomputable def e61x1203 : Entry := ⟨((564,315,648),(477,-780,-36),(-540,-360,645)),0,3,2⟩
/-- Rotation entry 1204 in the panel certificates modulo 61. -/
noncomputable def e61x1204 : Entry := ⟨((165,540,-720),(-864,300,27),(252,675,564)),0,3,5⟩
/-- Rotation entry 1205 in the panel certificates modulo 61. -/
noncomputable def e61x1205 : Entry := ⟨((720,540,165),(27,-300,864),(-564,675,252)),0,3,15⟩
/-- Rotation entry 1206 in the panel certificates modulo 61. -/
noncomputable def e61x1206 : Entry := ⟨((-99,900,132),(540,165,-720),(-732,0,-549)),0,3,22⟩
/-- Rotation entry 1207 in the panel certificates modulo 61. -/
noncomputable def e61x1207 : Entry := ⟨((-549,720,132),(-732,-540,-99),(0,165,-900)),0,3,30⟩
/-- Rotation entry 1208 in the panel certificates modulo 61. -/
noncomputable def e61x1208 : Entry := ⟨((720,-132,549),(540,-99,-732),(165,900,0)),0,5,1⟩
/-- Rotation entry 1209 in the panel certificates modulo 61. -/
noncomputable def e61x1209 : Entry := ⟨((675,84,612),(540,360,-645),(-300,837,216)),0,5,2⟩
/-- Rotation entry 1210 in the panel certificates modulo 61. -/
noncomputable def e61x1210 : Entry := ⟨((165,720,-540),(-900,132,-99),(0,549,732)),0,5,3⟩
/-- Rotation entry 1211 in the panel certificates modulo 61. -/
noncomputable def e61x1211 : Entry := ⟨((-305,862,-34),(-610,-241,-638),(610,190,-655)),2,5,29⟩
/-- Rotation entry 1212 in the panel certificates modulo 61. -/
noncomputable def e61x1212 : Entry := ⟨((720,-165,540),(360,-540,-645),(-435,-720,360)),0,0,19⟩
/-- Rotation entry 1213 in the panel certificates modulo 61. -/
noncomputable def e61x1213 : Entry := ⟨((470,335,710),(-785,190,430),(10,-830,385)),1,0,38⟩
/-- Rotation entry 1214 in the panel certificates modulo 61. -/
noncomputable def e61x1214 : Entry := ⟨((470,710,335),(-785,430,190),(10,385,-830)),1,0,59⟩
/-- Rotation entry 1215 in the panel certificates modulo 61. -/
noncomputable def e61x1215 : Entry := ⟨((360,-645,540),(780,36,-477),(315,648,564)),0,5,15⟩
/-- Rotation entry 1216 in the panel certificates modulo 61. -/
noncomputable def e61x1216 : Entry := ⟨((770,65,-490),(310,-770,385),(385,490,670)),1,0,19⟩
/-- Rotation entry 1217 in the panel certificates modulo 61. -/
noncomputable def e61x1217 : Entry := ⟨((550,-335,650),(-710,-50,575),(175,850,290)),2,0,5⟩
/-- Rotation entry 1218 in the panel certificates modulo 61. -/
noncomputable def e61x1218 : Entry := ⟨((-95,910,-10),(190,10,-895),(-890,-95,-190)),2,0,18⟩
/-- Rotation entry 1219 in the panel certificates modulo 61. -/
noncomputable def e61x1219 : Entry := ⟨((-10,830,385),(470,335,-710),(-785,190,-430)),2,0,60⟩
/-- Rotation entry 1220 in the panel certificates modulo 61. -/
noncomputable def e61x1220 : Entry := ⟨((-645,648,-36),(360,315,-780),(540,564,477)),0,5,38⟩
/-- Rotation entry 1221 in the panel certificates modulo 61. -/
noncomputable def e61x1221 : Entry := ⟨((315,-408,756),(-840,-315,180),(-180,756,483)),0,5,59⟩
/-- Rotation entry 1222 in the panel certificates modulo 61. -/
noncomputable def e61x1222 : Entry := ⟨((-610,122,671),(-305,-854,-122),(-610,305,-610)),1,5,0⟩
/-- Rotation entry 1223 in the panel certificates modulo 61. -/
noncomputable def e61x1223 : Entry := ⟨((-165,720,540),(720,435,-360),(540,-360,645)),0,0,11⟩
/-- Rotation entry 1224 in the panel certificates modulo 61. -/
noncomputable def e61x1224 : Entry := ⟨((-645,540,-360),(-360,-720,-435),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 1225 in the panel certificates modulo 61. -/
noncomputable def e61x1225 : Entry := ⟨((-360,435,720),(645,-360,540),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 1226 in the panel certificates modulo 61. -/
noncomputable def e61x1226 : Entry := ⟨((-645,-360,540),(-360,-435,-720),(-540,720,-165)),0,0,25⟩
/-- Rotation entry 1227 in the panel certificates modulo 61. -/
noncomputable def e61x1227 : Entry := ⟨((-360,720,435),(645,540,-360),(-540,165,-720)),0,0,27⟩
/-- Rotation entry 1228 in the panel certificates modulo 61. -/
noncomputable def e61x1228 : Entry := ⟨((-675,-300,540),(-300,-540,-675),(-540,675,-300)),0,0,32⟩
/-- Rotation entry 1229 in the panel certificates modulo 61. -/
noncomputable def e61x1229 : Entry := ⟨((45,840,360),(840,-180,315),(-360,-315,780)),0,0,38⟩
/-- Rotation entry 1230 in the panel certificates modulo 61. -/
noncomputable def e61x1230 : Entry := ⟨((-675,540,-300),(-300,-675,-540),(-540,-300,675)),0,0,47⟩
/-- Rotation entry 1231 in the panel certificates modulo 61. -/
noncomputable def e61x1231 : Entry := ⟨((-300,675,540),(-540,300,-675),(-675,-540,300)),0,0,50⟩
/-- Rotation entry 1232 in the panel certificates modulo 61. -/
noncomputable def e61x1232 : Entry := ⟨((-780,-315,360),(-315,-180,-840),(-360,840,-45)),0,0,53⟩
/-- Rotation entry 1233 in the panel certificates modulo 61. -/
noncomputable def e61x1233 : Entry := ⟨((65,490,770),(770,385,-310),(-490,670,-385)),3,0,5⟩
/-- Rotation entry 1234 in the panel certificates modulo 61. -/
noncomputable def e61x1234 : Entry := ⟨((-550,-335,650),(710,-50,575),(-175,850,290)),3,0,8⟩
/-- Rotation entry 1235 in the panel certificates modulo 61. -/
noncomputable def e61x1235 : Entry := ⟨((-385,670,-490),(310,-385,-770),(770,490,65)),3,0,18⟩
/-- Rotation entry 1236 in the panel certificates modulo 61. -/
noncomputable def e61x1236 : Entry := ⟨((-305,710,490),(610,545,-410),(610,-190,655)),3,0,29⟩
/-- Rotation entry 1237 in the panel certificates modulo 61. -/
noncomputable def e61x1237 : Entry := ⟨((-70,910,65),(-910,-65,-70),(65,70,-910)),3,0,34⟩
/-- Rotation entry 1238 in the panel certificates modulo 61. -/
noncomputable def e61x1238 : Entry := ⟨((610,305,610),(545,-710,-190),(410,490,-655)),3,0,40⟩
/-- Rotation entry 1239 in the panel certificates modulo 61. -/
noncomputable def e61x1239 : Entry := ⟨((-470,785,10),(710,430,-385),(335,190,830)),3,0,49⟩
/-- Rotation entry 1240 in the panel certificates modulo 61. -/
noncomputable def e61x1240 : Entry := ⟨((190,785,430),(830,10,-385),(-335,470,-710)),3,0,58⟩
/-- Rotation entry 1241 in the panel certificates modulo 61. -/
noncomputable def e61x1241 : Entry := ⟨((10,830,385),(-470,335,-710),(785,190,-430)),3,0,61⟩
/-- Rotation entry 1242 in the panel certificates modulo 61. -/
noncomputable def e61x1242 : Entry := ⟨((190,95,890),(895,-10,-190),(10,-910,95)),4,0,5⟩
/-- Rotation entry 1243 in the panel certificates modulo 61. -/
noncomputable def e61x1243 : Entry := ⟨((-770,65,-490),(-310,-770,385),(-385,490,670)),4,0,14⟩
/-- Rotation entry 1244 in the panel certificates modulo 61. -/
noncomputable def e61x1244 : Entry := ⟨((-650,335,-550),(575,-50,-710),(290,850,175)),4,0,18⟩
/-- Rotation entry 1245 in the panel certificates modulo 61. -/
noncomputable def e61x1245 : Entry := ⟨((-470,335,710),(785,190,430),(-10,-830,385)),4,0,35⟩
/-- Rotation entry 1246 in the panel certificates modulo 61. -/
noncomputable def e61x1246 : Entry := ⟨((-335,470,710),(-830,-10,-385),(-190,-785,430)),4,0,40⟩
/-- Rotation entry 1247 in the panel certificates modulo 61. -/
noncomputable def e61x1247 : Entry := ⟨((385,710,-430),(-10,-470,-785),(-830,335,-190)),4,0,49⟩
/-- Rotation entry 1248 in the panel certificates modulo 61. -/
noncomputable def e61x1248 : Entry := ⟨((410,490,655),(610,305,-610),(-545,710,-190)),4,0,58⟩
/-- Rotation entry 1249 in the panel certificates modulo 61. -/
noncomputable def e61x1249 : Entry := ⟨((-710,545,-190),(-305,-610,-610),(490,410,-655)),4,0,61⟩
/-- Rotation entry 1250 in the panel certificates modulo 61. -/
noncomputable def e61x1250 : Entry := ⟨((-915,0,0),(0,621,-672),(0,672,621)),0,5,29⟩
/-- Rotation entry 1251 in the panel certificates modulo 61. -/
noncomputable def e61x1251 : Entry := ⟨((-915,0,0),(0,819,-408),(0,408,819)),0,5,30⟩
/-- Rotation entry 1252 in the panel certificates modulo 61. -/
noncomputable def e61x1252 : Entry := ⟨((645,648,-36),(-360,315,-780),(-540,564,477)),0,5,35⟩
/-- Rotation entry 1253 in the panel certificates modulo 61. -/
noncomputable def e61x1253 : Entry := ⟨((-315,-408,756),(840,-315,180),(180,756,483)),0,5,62⟩
/-- Rotation entry 1254 in the panel certificates modulo 61. -/
noncomputable def e61x1254 : Entry := ⟨((-540,-360,645),(-165,-720,-540),(-720,435,-360)),0,0,2⟩
/-- Rotation entry 1255 in the panel certificates modulo 61. -/
noncomputable def e61x1255 : Entry := ⟨((-720,-165,540),(-360,-540,-645),(435,-720,360)),0,0,14⟩
/-- Rotation entry 1256 in the panel certificates modulo 61. -/
noncomputable def e61x1256 : Entry := ⟨((-720,540,-165),(-360,-645,-540),(435,360,-720)),0,0,17⟩
/-- Rotation entry 1257 in the panel certificates modulo 61. -/
noncomputable def e61x1257 : Entry := ⟨((-290,785,-370),(865,230,-190),(70,410,815)),4,0,13⟩
/-- Rotation entry 1258 in the panel certificates modulo 61. -/
noncomputable def e61x1258 : Entry := ⟨((-470,710,335),(785,430,190),(-10,385,-830)),4,0,62⟩
/-- Rotation entry 1259 in the panel certificates modulo 61. -/
noncomputable def e61x1259 : Entry := ⟨((-360,-645,540),(-780,36,-477),(-315,648,564)),0,5,18⟩
/-- Rotation entry 1260 in the panel certificates modulo 61. -/
noncomputable def e61x1260 : Entry := ⟨((-645,-216,612),(-540,-300,-675),(360,-837,84)),0,5,34⟩
/-- Rotation entry 1261 in the panel certificates modulo 61. -/
noncomputable def e61x1261 : Entry := ⟨((-310,770,-385),(770,65,-490),(-385,-490,-670)),1,0,19⟩
/-- Rotation entry 1262 in the panel certificates modulo 61. -/
noncomputable def e61x1262 : Entry := ⟨((-490,65,770),(-670,-490,-385),(-385,770,-310)),1,0,27⟩
/-- Rotation entry 1263 in the panel certificates modulo 61. -/
noncomputable def e61x1263 : Entry := ⟨((-190,335,830),(430,-710,385),(785,470,-10)),1,0,34⟩
/-- Rotation entry 1264 in the panel certificates modulo 61. -/
noncomputable def e61x1264 : Entry := ⟨((785,410,230),(370,-815,190),(-290,70,865)),1,0,40⟩
/-- Rotation entry 1265 in the panel certificates modulo 61. -/
noncomputable def e61x1265 : Entry := ⟨((-430,-385,710),(785,-10,470),(-190,830,335)),1,0,49⟩
/-- Rotation entry 1266 in the panel certificates modulo 61. -/
noncomputable def e61x1266 : Entry := ⟨((-175,290,850),(710,575,-50),(-550,650,-335)),2,0,3⟩
/-- Rotation entry 1267 in the panel certificates modulo 61. -/
noncomputable def e61x1267 : Entry := ⟨((490,670,-385),(65,-490,-770),(-770,385,-310)),2,0,8⟩
/-- Rotation entry 1268 in the panel certificates modulo 61. -/
noncomputable def e61x1268 : Entry := ⟨((190,655,-610),(-545,-410,-610),(-710,490,305)),2,0,12⟩
/-- Rotation entry 1269 in the panel certificates modulo 61. -/
noncomputable def e61x1269 : Entry := ⟨((305,710,490),(-610,-190,655),(-610,545,-410)),2,0,29⟩
/-- Rotation entry 1270 in the panel certificates modulo 61. -/
noncomputable def e61x1270 : Entry := ⟨((-470,10,785),(710,-385,430),(335,830,190)),2,0,34⟩
/-- Rotation entry 1271 in the panel certificates modulo 61. -/
noncomputable def e61x1271 : Entry := ⟨((-175,850,290),(710,-50,575),(-550,-335,650)),3,0,8⟩
/-- Rotation entry 1272 in the panel certificates modulo 61. -/
noncomputable def e61x1272 : Entry := ⟨((-335,650,550),(50,-575,710),(850,290,175)),3,0,25⟩
/-- Rotation entry 1273 in the panel certificates modulo 61. -/
noncomputable def e61x1273 : Entry := ⟨((-410,545,-610),(655,-190,-610),(490,710,305)),4,0,12⟩
/-- Rotation entry 1274 in the panel certificates modulo 61. -/
noncomputable def e61x1274 : Entry := ⟨((-670,385,490),(385,-310,770),(490,770,65)),4,0,25⟩
/-- Rotation entry 1275 in the panel certificates modulo 61. -/
noncomputable def e61x1275 : Entry := ⟨((-132,720,549),(900,165,0),(99,-540,732)),0,2,12⟩
/-- Rotation entry 1276 in the panel certificates modulo 61. -/
noncomputable def e61x1276 : Entry := ⟨((-720,540,165),(-27,-300,864),(564,675,252)),0,2,18⟩
/-- Rotation entry 1277 in the panel certificates modulo 61. -/
noncomputable def e61x1277 : Entry := ⟨((99,900,132),(-540,165,-720),(732,0,-549)),0,2,27⟩
/-- Rotation entry 1278 in the panel certificates modulo 61. -/
noncomputable def e61x1278 : Entry := ⟨((-720,165,-540),(549,0,-732),(132,900,99)),0,3,19⟩
/-- Rotation entry 1279 in the panel certificates modulo 61. -/
noncomputable def e61x1279 : Entry := ⟨((-819,360,192),(192,720,-531),(360,435,720)),0,3,25⟩
/-- Rotation entry 1280 in the panel certificates modulo 61. -/
noncomputable def e61x1280 : Entry := ⟨((-612,675,-84),(-645,-540,360),(216,300,837)),0,3,27⟩
/-- Rotation entry 1281 in the panel certificates modulo 61. -/
noncomputable def e61x1281 : Entry := ⟨((-675,540,300),(-564,-720,27),(-252,165,-864)),0,3,34⟩
/-- Rotation entry 1282 in the panel certificates modulo 61. -/
noncomputable def e61x1282 : Entry := ⟨((-720,-132,549),(-540,-99,-732),(-165,900,0)),0,5,12⟩
/-- Rotation entry 1283 in the panel certificates modulo 61. -/
noncomputable def e61x1283 : Entry := ⟨((305,862,-34),(610,-241,-638),(-610,190,-655)),3,5,29⟩
/-- Rotation entry 1284 in the panel certificates modulo 61. -/
noncomputable def e61x1284 : Entry := ⟨((-300,540,-675),(540,675,300),(-675,300,540)),0,0,49⟩
/-- Rotation entry 1285 in the panel certificates modulo 61. -/
noncomputable def e61x1285 : Entry := ⟨((-895,-10,-190),(-190,95,890),(10,910,-95)),1,0,8⟩
/-- Rotation entry 1286 in the panel certificates modulo 61. -/
noncomputable def e61x1286 : Entry := ⟨((410,785,230),(815,-370,-190),(-70,290,-865)),1,0,61⟩
/-- Rotation entry 1287 in the panel certificates modulo 61. -/
noncomputable def e61x1287 : Entry := ⟨((-710,575,-50),(550,650,-335),(-175,-290,-850)),3,0,10⟩
/-- Rotation entry 1288 in the panel certificates modulo 61. -/
noncomputable def e61x1288 : Entry := ⟨((335,550,650),(-50,710,-575),(-850,175,290)),3,0,27⟩
/-- Rotation entry 1289 in the panel certificates modulo 61. -/
noncomputable def e61x1289 : Entry := ⟨((-770,65,-490),(310,770,-385),(-385,490,670)),4,0,14⟩
/-- Rotation entry 1290 in the panel certificates modulo 61. -/
noncomputable def e61x1290 : Entry := ⟨((-360,720,435),(840,333,144),(45,-456,792)),0,5,27⟩
/-- Rotation entry 1291 in the panel certificates modulo 61. -/
noncomputable def e61x1291 : Entry := ⟨((-45,360,840),(360,780,-315),(-840,315,-180)),0,0,62⟩
/-- Rotation entry 1292 in the panel certificates modulo 61. -/
noncomputable def e61x1292 : Entry := ⟨((370,785,-290),(815,-410,-70),(190,230,865)),3,0,28⟩
/-- Rotation entry 1293 in the panel certificates modulo 61. -/
noncomputable def e61x1293 : Entry := ⟨((-190,-335,830),(785,-470,-10),(430,710,385)),3,0,50⟩
/-- Rotation entry 1294 in the panel certificates modulo 61. -/
noncomputable def e61x1294 : Entry := ⟨((335,550,-650),(850,-175,290),(-50,710,575)),4,0,28⟩
/-- Rotation entry 1295 in the panel certificates modulo 61. -/
noncomputable def e61x1295 : Entry := ⟨((-470,-10,785),(-710,-385,-430),(-335,830,-190)),4,0,50⟩
/-- Rotation entry 1296 in the panel certificates modulo 61. -/
noncomputable def e61x1296 : Entry := ⟨((-483,180,756),(-756,-315,-408),(180,-840,315)),0,2,51⟩
/-- Rotation entry 1297 in the panel certificates modulo 61. -/
noncomputable def e61x1297 : Entry := ⟨((-360,540,645),(315,-564,648),(-780,-477,-36)),0,5,19⟩
/-- Rotation entry 1298 in the panel certificates modulo 61. -/
noncomputable def e61x1298 : Entry := ⟨((-840,45,360),(360,216,813),(-45,888,-216)),0,5,40⟩
/-- Rotation entry 1299 in the panel certificates modulo 61. -/
noncomputable def e61x1299 : Entry := ⟨((360,699,-468),(-315,-360,-780),(-780,468,99)),0,5,51⟩
/-- Rotation entry 1300 in the panel certificates modulo 61. -/
noncomputable def e61x1300 : Entry := ⟨((-610,671,122),(-305,-122,-854),(-610,-610,305)),1,6,0⟩
/-- Rotation entry 1301 in the panel certificates modulo 61. -/
noncomputable def e61x1301 : Entry := ⟨((315,360,780),(-180,840,-315),(-840,-45,360)),0,0,51⟩
/-- Rotation entry 1302 in the panel certificates modulo 61. -/
noncomputable def e61x1302 : Entry := ⟨((-780,360,315),(315,840,-180),(360,45,840)),0,0,52⟩
/-- Rotation entry 1303 in the panel certificates modulo 61. -/
noncomputable def e61x1303 : Entry := ⟨((410,655,490),(610,-610,305),(-545,-190,710)),4,0,41⟩
/-- Rotation entry 1304 in the panel certificates modulo 61. -/
noncomputable def e61x1304 : Entry := ⟨((540,645,360),(-675,612,-84),(-300,-216,837)),0,5,8⟩
/-- Rotation entry 1305 in the panel certificates modulo 61. -/
noncomputable def e61x1305 : Entry := ⟨((540,360,645),(675,84,-612),(-300,837,-216)),0,6,3⟩
/-- Rotation entry 1306 in the panel certificates modulo 61. -/
noncomputable def e61x1306 : Entry := ⟨((165,-540,720),(900,99,-132),(0,732,549)),0,6,8⟩
/-- Rotation entry 1307 in the panel certificates modulo 61. -/
noncomputable def e61x1307 : Entry := ⟨((-915,0,0),(0,-408,819),(0,819,408)),0,6,29⟩
/-- Rotation entry 1308 in the panel certificates modulo 61. -/
noncomputable def e61x1308 : Entry := ⟨((-915,0,0),(0,-672,621),(0,621,672)),0,6,30⟩
/-- Rotation entry 1309 in the panel certificates modulo 61. -/
noncomputable def e61x1309 : Entry := ⟨((540,300,675),(-720,27,564),(-165,864,-252)),0,6,34⟩
/-- Rotation entry 1310 in the panel certificates modulo 61. -/
noncomputable def e61x1310 : Entry := ⟨((-300,-675,540),(540,300,675),(-675,540,300)),0,0,34⟩
/-- Rotation entry 1311 in the panel certificates modulo 61. -/
noncomputable def e61x1311 : Entry := ⟨((610,305,610),(545,-710,-190),(-410,-490,655)),3,0,40⟩
/-- Rotation entry 1312 in the panel certificates modulo 61. -/
noncomputable def e61x1312 : Entry := ⟨((650,577,286),(335,-650,550),(-550,286,673)),4,5,26⟩
/-- Rotation entry 1313 in the panel certificates modulo 61. -/
noncomputable def e61x1313 : Entry := ⟨((650,286,577),(335,550,-650),(-550,673,286)),4,6,28⟩
/-- Rotation entry 1314 in the panel certificates modulo 61. -/
noncomputable def e61x1314 : Entry := ⟨((-785,-290,370),(230,-865,-190),(410,-70,815)),1,0,10⟩
/-- Rotation entry 1315 in the panel certificates modulo 61. -/
noncomputable def e61x1315 : Entry := ⟨((95,-190,890),(-910,-10,95),(10,895,190)),1,0,28⟩
/-- Rotation entry 1316 in the panel certificates modulo 61. -/
noncomputable def e61x1316 : Entry := ⟨((70,910,-65),(-910,65,-70),(-65,70,910)),1,0,50⟩
/-- Rotation entry 1317 in the panel certificates modulo 61. -/
noncomputable def e61x1317 : Entry := ⟨((-477,780,-36),(564,315,-648),(-540,-360,-645)),0,2,3⟩
/-- Rotation entry 1318 in the panel certificates modulo 61. -/
noncomputable def e61x1318 : Entry := ⟨((0,-165,900),(-549,-720,-132),(-732,540,99)),0,2,30⟩
/-- Rotation entry 1319 in the panel certificates modulo 61. -/
noncomputable def e61x1319 : Entry := ⟨((-483,-180,756),(-180,-840,-315),(756,-315,408)),0,2,40⟩
/-- Rotation entry 1320 in the panel certificates modulo 61. -/
noncomputable def e61x1320 : Entry := ⟨((300,864,27),(675,-252,564),(540,-165,-720)),0,5,28⟩
/-- Rotation entry 1321 in the panel certificates modulo 61. -/
noncomputable def e61x1321 : Entry := ⟨((-865,-190,230),(118,430,799),(-274,785,-382)),1,2,18⟩
/-- Rotation entry 1322 in the panel certificates modulo 61. -/
noncomputable def e61x1322 : Entry := ⟨((610,305,610),(-610,610,305),(-305,-610,610)),3,0,0⟩
/-- Rotation entry 1323 in the panel certificates modulo 61. -/
noncomputable def e61x1323 : Entry := ⟨((854,-305,122),(305,610,-610),(122,610,671)),3,2,0⟩
/-- Rotation entry 1324 in the panel certificates modulo 61. -/
noncomputable def e61x1324 : Entry := ⟨((360,-435,720),(540,720,165),(-645,360,540)),0,0,23⟩
/-- Rotation entry 1325 in the panel certificates modulo 61. -/
noncomputable def e61x1325 : Entry := ⟨((315,-360,780),(840,-45,-360),(-180,-840,-315)),0,0,40⟩
/-- Rotation entry 1326 in the panel certificates modulo 61. -/
noncomputable def e61x1326 : Entry := ⟨((-315,-360,780),(-840,-45,-360),(180,-840,-315)),0,0,45⟩
/-- Rotation entry 1327 in the panel certificates modulo 61. -/
noncomputable def e61x1327 : Entry := ⟨((-190,-610,655),(710,305,490),(545,-610,-410)),2,0,6⟩
/-- Rotation entry 1328 in the panel certificates modulo 61. -/
noncomputable def e61x1328 : Entry := ⟨((385,-770,-310),(670,490,-385),(490,-65,770)),2,0,28⟩
/-- Rotation entry 1329 in the panel certificates modulo 61. -/
noncomputable def e61x1329 : Entry := ⟨((710,-385,430),(-470,10,785),(-335,-830,-190)),2,0,34⟩
/-- Rotation entry 1330 in the panel certificates modulo 61. -/
noncomputable def e61x1330 : Entry := ⟨((-490,-655,-410),(710,-190,-545),(305,-610,610)),2,0,62⟩
/-- Rotation entry 1331 in the panel certificates modulo 61. -/
noncomputable def e61x1331 : Entry := ⟨((-165,-540,-720),(-252,-675,564),(864,-300,27)),0,2,4⟩
/-- Rotation entry 1332 in the panel certificates modulo 61. -/
noncomputable def e61x1332 : Entry := ⟨((819,0,-408),(408,0,819),(0,-915,0)),0,2,7⟩
/-- Rotation entry 1333 in the panel certificates modulo 61. -/
noncomputable def e61x1333 : Entry := ⟨((-477,-780,-36),(-564,315,648),(-540,360,-645)),0,2,11⟩
/-- Rotation entry 1334 in the panel certificates modulo 61. -/
noncomputable def e61x1334 : Entry := ⟨((837,-300,216),(84,675,612),(360,540,-645)),0,2,13⟩
/-- Rotation entry 1335 in the panel certificates modulo 61. -/
noncomputable def e61x1335 : Entry := ⟨((-27,-300,864),(-720,540,165),(-564,-675,-252)),0,2,18⟩
/-- Rotation entry 1336 in the panel certificates modulo 61. -/
noncomputable def e61x1336 : Entry := ⟨((360,-645,540),(-720,-540,-165),(-435,360,720)),0,0,15⟩
/-- Rotation entry 1337 in the panel certificates modulo 61. -/
noncomputable def e61x1337 : Entry := ⟨((-190,-895,10),(95,-10,910),(-890,190,95)),2,0,13⟩
/-- Rotation entry 1338 in the panel certificates modulo 61. -/
noncomputable def e61x1338 : Entry := ⟨((-190,-10,895),(890,95,190),(95,-910,10)),2,0,18⟩
/-- Rotation entry 1339 in the panel certificates modulo 61. -/
noncomputable def e61x1339 : Entry := ⟨((370,-785,290),(-815,-410,-70),(-190,230,865)),2,0,21⟩
/-- Rotation entry 1340 in the panel certificates modulo 61. -/
noncomputable def e61x1340 : Entry := ⟨((-785,-410,230),(-290,70,-865),(370,-815,-190)),2,0,58⟩
/-- Rotation entry 1341 in the panel certificates modulo 61. -/
noncomputable def e61x1341 : Entry := ⟨((180,-840,315),(-483,180,756),(756,315,408)),0,2,51⟩
/-- Rotation entry 1342 in the panel certificates modulo 61. -/
noncomputable def e61x1342 : Entry := ⟨((-732,0,549),(-549,0,-732),(0,-915,0)),0,2,0⟩
/-- Rotation entry 1343 in the panel certificates modulo 61. -/
noncomputable def e61x1343 : Entry := ⟨((305,-854,122),(-610,-122,671),(610,305,610)),3,6,0⟩
/-- Rotation entry 1344 in the panel certificates modulo 61. -/
noncomputable def e61x1344 : Entry := ⟨((-360,-435,720),(-540,720,165),(645,360,540)),0,0,26⟩
/-- Rotation entry 1345 in the panel certificates modulo 61. -/
noncomputable def e61x1345 : Entry := ⟨((-310,-385,-770),(385,670,-490),(770,-490,-65)),2,0,15⟩
/-- Rotation entry 1346 in the panel certificates modulo 61. -/
noncomputable def e61x1346 : Entry := ⟨((-710,-545,-190),(490,-410,-655),(305,-610,610)),2,0,38⟩
/-- Rotation entry 1347 in the panel certificates modulo 61. -/
noncomputable def e61x1347 : Entry := ⟨((65,-910,70),(-910,-70,-65),(-70,65,910)),2,0,49⟩
/-- Rotation entry 1348 in the panel certificates modulo 61. -/
noncomputable def e61x1348 : Entry := ⟨((815,-190,370),(70,865,290),(-410,-230,785)),2,0,59⟩
/-- Rotation entry 1349 in the panel certificates modulo 61. -/
noncomputable def e61x1349 : Entry := ⟨((550,-710,-175),(335,50,850),(650,575,-290)),2,0,61⟩
/-- Rotation entry 1350 in the panel certificates modulo 61. -/
noncomputable def e61x1350 : Entry := ⟨((-540,-732,-99),(-720,549,-132),(165,0,-900)),0,6,7⟩
/-- Rotation entry 1351 in the panel certificates modulo 61. -/
noncomputable def e61x1351 : Entry := ⟨((840,-333,144),(-45,-456,-792),(-360,-720,435)),0,6,21⟩
/-- Rotation entry 1352 in the panel certificates modulo 61. -/
noncomputable def e61x1352 : Entry := ⟨((-45,-888,-216),(-360,216,-813),(-840,-45,360)),0,6,51⟩
/-- Rotation entry 1353 in the panel certificates modulo 61. -/
noncomputable def e61x1353 : Entry := ⟨((655,-518,374),(-410,70,815),(490,751,182)),2,6,11⟩
/-- Rotation entry 1354 in the panel certificates modulo 61. -/
noncomputable def e61x1354 : Entry := ⟨((-305,-854,-122),(-610,122,671),(610,-305,610)),1,5,0⟩
/-- Rotation entry 1355 in the panel certificates modulo 61. -/
noncomputable def e61x1355 : Entry := ⟨((-610,-610,-305),(-305,-122,854),(610,-671,122)),2,5,0⟩
/-- Rotation entry 1356 in the panel certificates modulo 61. -/
noncomputable def e61x1356 : Entry := ⟨((610,-610,-305),(305,-122,854),(-610,-671,122)),3,5,0⟩
/-- Rotation entry 1357 in the panel certificates modulo 61. -/
noncomputable def e61x1357 : Entry := ⟨((305,-854,-122),(610,122,671),(-610,-305,610)),4,5,0⟩
/-- Rotation entry 1358 in the panel certificates modulo 61. -/
noncomputable def e61x1358 : Entry := ⟨((-610,-610,-305),(-671,610,122),(122,305,-854)),2,2,0⟩
/-- Rotation entry 1359 in the panel certificates modulo 61. -/
noncomputable def e61x1359 : Entry := ⟨((610,-610,-305),(671,610,122),(-122,305,-854)),3,3,0⟩
/-- Rotation entry 1360 in the panel certificates modulo 61. -/
noncomputable def e61x1360 : Entry := ⟨((732,0,549),(549,0,-732),(0,-915,0)),0,3,0⟩
/-- Rotation entry 1361 in the panel certificates modulo 61. -/
noncomputable def e61x1361 : Entry := ⟨((-305,-854,122),(610,-122,671),(-610,305,610)),2,6,0⟩
/-- Rotation entry 1362 in the panel certificates modulo 61. -/
noncomputable def e61x1362 : Entry := ⟨((190,-610,655),(-710,305,490),(-545,-610,-410)),3,0,7⟩
/-- Rotation entry 1363 in the panel certificates modulo 61. -/
noncomputable def e61x1363 : Entry := ⟨((190,-10,895),(-890,95,190),(-95,-910,10)),3,0,15⟩
/-- Rotation entry 1364 in the panel certificates modulo 61. -/
noncomputable def e61x1364 : Entry := ⟨((310,-385,-770),(-385,670,-490),(-770,-490,-65)),3,0,18⟩
/-- Rotation entry 1365 in the panel certificates modulo 61. -/
noncomputable def e61x1365 : Entry := ⟨((190,-895,10),(-95,-10,910),(890,190,95)),3,0,20⟩
/-- Rotation entry 1366 in the panel certificates modulo 61. -/
noncomputable def e61x1366 : Entry := ⟨((-385,-770,-310),(-670,490,-385),(-490,-65,770)),3,0,21⟩
/-- Rotation entry 1367 in the panel certificates modulo 61. -/
noncomputable def e61x1367 : Entry := ⟨((-65,-910,70),(910,-70,-65),(70,65,910)),3,0,48⟩
/-- Rotation entry 1368 in the panel certificates modulo 61. -/
noncomputable def e61x1368 : Entry := ⟨((785,-410,230),(290,70,-865),(-370,-815,-190)),3,0,51⟩
/-- Rotation entry 1369 in the panel certificates modulo 61. -/
noncomputable def e61x1369 : Entry := ⟨((490,-655,-410),(-710,-190,-545),(-305,-610,610)),3,0,59⟩
/-- Rotation entry 1370 in the panel certificates modulo 61. -/
noncomputable def e61x1370 : Entry := ⟨((-550,-710,-175),(-335,50,850),(-650,575,-290)),3,0,60⟩
/-- Rotation entry 1371 in the panel certificates modulo 61. -/
noncomputable def e61x1371 : Entry := ⟨((-815,-190,370),(-70,865,290),(410,-230,785)),3,0,62⟩
/-- Rotation entry 1372 in the panel certificates modulo 61. -/
noncomputable def e61x1372 : Entry := ⟨((540,-732,-99),(720,549,-132),(-165,0,-900)),0,6,6⟩
/-- Rotation entry 1373 in the panel certificates modulo 61. -/
noncomputable def e61x1373 : Entry := ⟨((-840,-333,144),(45,-456,-792),(360,-720,435)),0,6,28⟩
/-- Rotation entry 1374 in the panel certificates modulo 61. -/
noncomputable def e61x1374 : Entry := ⟨((45,-888,-216),(360,216,-813),(840,-45,360)),0,6,58⟩
/-- Rotation entry 1375 in the panel certificates modulo 61. -/
noncomputable def e61x1375 : Entry := ⟨((-655,-518,374),(410,70,815),(-490,751,182)),3,6,2⟩
/-- Rotation entry 1376 in the panel certificates modulo 61. -/
noncomputable def e61x1376 : Entry := ⟨((-854,-305,122),(-305,610,-610),(-122,610,671)),2,3,0⟩
/-- Rotation entry 1377 in the panel certificates modulo 61. -/
noncomputable def e61x1377 : Entry := ⟨((-360,-645,540),(720,-540,-165),(435,360,720)),0,0,18⟩
/-- Rotation entry 1378 in the panel certificates modulo 61. -/
noncomputable def e61x1378 : Entry := ⟨((-370,-785,290),(815,-410,-70),(190,230,865)),3,0,28⟩
/-- Rotation entry 1379 in the panel certificates modulo 61. -/
noncomputable def e61x1379 : Entry := ⟨((-710,-385,430),(470,10,785),(335,-830,-190)),3,0,31⟩
/-- Rotation entry 1380 in the panel certificates modulo 61. -/
noncomputable def e61x1380 : Entry := ⟨((477,-780,-36),(564,315,648),(540,360,-645)),0,3,2⟩
/-- Rotation entry 1381 in the panel certificates modulo 61. -/
noncomputable def e61x1381 : Entry := ⟨((-819,0,-408),(-408,0,819),(0,-915,0)),0,3,6⟩
/-- Rotation entry 1382 in the panel certificates modulo 61. -/
noncomputable def e61x1382 : Entry := ⟨((-180,-840,315),(483,180,756),(-756,315,408)),0,3,58⟩
/-- Rotation entry 1383 in the panel certificates modulo 61. -/
noncomputable def e61x1383 : Entry := ⟨((165,-540,-720),(252,-675,564),(-864,-300,27)),0,3,9⟩
/-- Rotation entry 1384 in the panel certificates modulo 61. -/
noncomputable def e61x1384 : Entry := ⟨((27,-300,864),(720,540,165),(564,-675,-252)),0,3,15⟩
/-- Rotation entry 1385 in the panel certificates modulo 61. -/
noncomputable def e61x1385 : Entry := ⟨((-837,-300,216),(-84,675,612),(-360,540,-645)),0,3,20⟩
/-- Rotation entry 1386 in the panel certificates modulo 61. -/
noncomputable def e61x1386 : Entry := ⟨((650,-550,335),(-575,-710,-50),(-290,175,850)),1,0,13⟩
/-- Rotation entry 1387 in the panel certificates modulo 61. -/
noncomputable def e61x1387 : Entry := ⟨((-165,720,-540),(-900,-132,99),(0,549,732)),0,5,10⟩
/-- Rotation entry 1388 in the panel certificates modulo 61. -/
noncomputable def e61x1388 : Entry := ⟨((360,-540,645),(-435,-720,-360),(720,-165,-540)),0,0,20⟩
/-- Rotation entry 1389 in the panel certificates modulo 61. -/
noncomputable def e61x1389 : Entry := ⟨((335,710,470),(830,-385,-10),(190,430,-785)),1,0,55⟩
/-- Rotation entry 1390 in the panel certificates modulo 61. -/
noncomputable def e61x1390 : Entry := ⟨((710,-50,575),(-550,-335,650),(175,-850,-290)),3,0,8⟩
/-- Rotation entry 1391 in the panel certificates modulo 61. -/
noncomputable def e61x1391 : Entry := ⟨((385,-490,670),(-310,-770,-385),(-770,65,490)),3,0,13⟩
/-- Rotation entry 1392 in the panel certificates modulo 61. -/
noncomputable def e61x1392 : Entry := ⟨((-370,-290,785),(-815,-70,-410),(-190,865,230)),3,0,23⟩
/-- Rotation entry 1393 in the panel certificates modulo 61. -/
noncomputable def e61x1393 : Entry := ⟨((305,490,710),(-610,655,-190),(-610,-410,545)),3,0,30⟩
/-- Rotation entry 1394 in the panel certificates modulo 61. -/
noncomputable def e61x1394 : Entry := ⟨((-190,430,785),(-830,-385,10),(335,-710,470)),3,0,44⟩
/-- Rotation entry 1395 in the panel certificates modulo 61. -/
noncomputable def e61x1395 : Entry := ⟨((-610,610,305),(-545,-190,-710),(410,655,-490)),3,0,55⟩
/-- Rotation entry 1396 in the panel certificates modulo 61. -/
noncomputable def e61x1396 : Entry := ⟨((-540,360,645),(-675,84,-612),(300,837,-216)),0,6,10⟩
/-- Rotation entry 1397 in the panel certificates modulo 61. -/
noncomputable def e61x1397 : Entry := ⟨((645,612,-216),(540,-675,-300),(-360,84,-837)),0,6,48⟩
/-- Rotation entry 1398 in the panel certificates modulo 61. -/
noncomputable def e61x1398 : Entry := ⟨((610,-305,610),(671,122,-610),(122,854,305)),1,4,0⟩
/-- Rotation entry 1399 in the panel certificates modulo 61. -/
noncomputable def e61x1399 : Entry := ⟨((671,122,610),(610,-305,-610),(122,854,-305)),2,4,0⟩
/-- Rotation entry 1400 in the panel certificates modulo 61. -/
noncomputable def e61x1400 : Entry := ⟨((780,360,-315),(315,-840,-180),(360,-45,840)),0,0,39⟩
/-- Rotation entry 1401 in the panel certificates modulo 61. -/
noncomputable def e61x1401 : Entry := ⟨((-95,910,10),(-190,-10,-895),(-890,-95,190)),1,0,17⟩
/-- Rotation entry 1402 in the panel certificates modulo 61. -/
noncomputable def e61x1402 : Entry := ⟨((470,785,-10),(710,-430,-385),(335,-190,830)),1,0,32⟩
/-- Rotation entry 1403 in the panel certificates modulo 61. -/
noncomputable def e61x1403 : Entry := ⟨((290,850,-175),(-575,50,-710),(-650,335,550)),3,0,17⟩
/-- Rotation entry 1404 in the panel certificates modulo 61. -/
noncomputable def e61x1404 : Entry := ⟨((190,830,-335),(-785,-10,-470),(-430,385,710)),3,0,32⟩
/-- Rotation entry 1405 in the panel certificates modulo 61. -/
noncomputable def e61x1405 : Entry := ⟨((895,-190,-10),(190,890,95),(-10,-95,910)),4,0,10⟩
/-- Rotation entry 1406 in the panel certificates modulo 61. -/
noncomputable def e61x1406 : Entry := ⟨((310,-385,770),(-770,-490,65),(385,-670,-490)),4,0,17⟩
/-- Rotation entry 1407 in the panel certificates modulo 61. -/
noncomputable def e61x1407 : Entry := ⟨((-95,890,-190),(910,95,-10),(-10,190,895)),4,0,23⟩
/-- Rotation entry 1408 in the panel certificates modulo 61. -/
noncomputable def e61x1408 : Entry := ⟨((-70,-65,910),(910,-70,65),(65,910,70)),4,0,32⟩
/-- Rotation entry 1409 in the panel certificates modulo 61. -/
noncomputable def e61x1409 : Entry := ⟨((477,-36,780),(-564,-648,315),(540,-645,-360)),0,4,5⟩
/-- Rotation entry 1410 in the panel certificates modulo 61. -/
noncomputable def e61x1410 : Entry := ⟨((0,900,-165),(549,-132,-720),(732,99,540)),0,4,29⟩
/-- Rotation entry 1411 in the panel certificates modulo 61. -/
noncomputable def e61x1411 : Entry := ⟨((549,-132,720),(732,99,-540),(0,-900,-165)),0,4,30⟩
/-- Rotation entry 1412 in the panel certificates modulo 61. -/
noncomputable def e61x1412 : Entry := ⟨((483,756,-180),(180,-315,-840),(-756,408,-315)),0,4,55⟩
/-- Rotation entry 1413 in the panel certificates modulo 61. -/
noncomputable def e61x1413 : Entry := ⟨((-300,27,864),(-675,564,-252),(-540,-720,-165)),0,6,23⟩
/-- Rotation entry 1414 in the panel certificates modulo 61. -/
noncomputable def e61x1414 : Entry := ⟨((840,360,45),(-360,813,216),(45,-216,888)),0,6,55⟩
/-- Rotation entry 1415 in the panel certificates modulo 61. -/
noncomputable def e61x1415 : Entry := ⟨((865,230,-190),(-118,799,430),(274,-382,785)),4,4,13⟩
/-- Rotation entry 1416 in the panel certificates modulo 61. -/
noncomputable def e61x1416 : Entry := ⟨((360,540,-645),(780,-477,36),(315,564,648)),0,6,13⟩
/-- Rotation entry 1417 in the panel certificates modulo 61. -/
noncomputable def e61x1417 : Entry := ⟨((165,864,-252),(720,27,564),(-540,300,675)),0,6,31⟩
/-- Rotation entry 1418 in the panel certificates modulo 61. -/
noncomputable def e61x1418 : Entry := ⟨((770,-490,65),(310,385,-770),(385,670,490)),1,0,16⟩
/-- Rotation entry 1419 in the panel certificates modulo 61. -/
noncomputable def e61x1419 : Entry := ⟨((-385,-430,710),(10,-785,-470),(830,-190,335)),1,0,31⟩
/-- Rotation entry 1420 in the panel certificates modulo 61. -/
noncomputable def e61x1420 : Entry := ⟨((710,-190,545),(305,-610,-610),(-490,-655,410)),1,0,36⟩
/-- Rotation entry 1421 in the panel certificates modulo 61. -/
noncomputable def e61x1421 : Entry := ⟨((-230,-190,865),(-785,-370,-290),(-410,815,70)),3,0,9⟩
/-- Rotation entry 1422 in the panel certificates modulo 61. -/
noncomputable def e61x1422 : Entry := ⟨((550,650,-335),(-710,575,-50),(175,290,850)),3,0,10⟩
/-- Rotation entry 1423 in the panel certificates modulo 61. -/
noncomputable def e61x1423 : Entry := ⟨((-865,190,230),(-70,-815,410),(290,370,785)),3,0,16⟩
/-- Rotation entry 1424 in the panel certificates modulo 61. -/
noncomputable def e61x1424 : Entry := ⟨((-95,-10,910),(190,-895,10),(-890,-190,-95)),3,0,20⟩
/-- Rotation entry 1425 in the panel certificates modulo 61. -/
noncomputable def e61x1425 : Entry := ⟨((-10,385,830),(470,-710,335),(-785,-430,190)),3,0,36⟩
/-- Rotation entry 1426 in the panel certificates modulo 61. -/
noncomputable def e61x1426 : Entry := ⟨((70,65,910),(910,-70,-65),(-65,-910,70)),3,0,48⟩
/-- Rotation entry 1427 in the panel certificates modulo 61. -/
noncomputable def e61x1427 : Entry := ⟨((-610,610,305),(-545,-190,-710),(-410,-655,490)),3,0,55⟩
/-- Rotation entry 1428 in the panel certificates modulo 61. -/
noncomputable def e61x1428 : Entry := ⟨((-675,612,84),(-540,-645,360),(300,216,837)),0,6,9⟩
/-- Rotation entry 1429 in the panel certificates modulo 61. -/
noncomputable def e61x1429 : Entry := ⟨((315,756,-408),(-840,180,-315),(-180,483,756)),0,6,38⟩
/-- Rotation entry 1430 in the panel certificates modulo 61. -/
noncomputable def e61x1430 : Entry := ⟨((770,-490,65),(-310,-385,770),(385,670,490)),1,0,16⟩
/-- Rotation entry 1431 in the panel certificates modulo 61. -/
noncomputable def e61x1431 : Entry := ⟨((-335,-650,550),(-850,290,-175),(50,575,710)),1,0,23⟩
/-- Rotation entry 1432 in the panel certificates modulo 61. -/
noncomputable def e61x1432 : Entry := ⟨((360,645,540),(-315,648,-564),(780,-36,-477)),0,6,17⟩
/-- Rotation entry 1433 in the panel certificates modulo 61. -/
noncomputable def e61x1433 : Entry := ⟨((-360,-468,699),(315,-780,-360),(780,99,468)),0,6,41⟩
/-- Rotation entry 1434 in the panel certificates modulo 61. -/
noncomputable def e61x1434 : Entry := ⟨((95,910,10),(190,-10,-895),(890,-95,190)),4,0,16⟩
/-- Rotation entry 1435 in the panel certificates modulo 61. -/
noncomputable def e61x1435 : Entry := ⟨((490,770,65),(670,-385,-490),(385,-310,770)),4,0,25⟩
/-- Rotation entry 1436 in the panel certificates modulo 61. -/
noncomputable def e61x1436 : Entry := ⟨((-410,230,785),(-815,-190,-370),(70,-865,290)),4,0,36⟩
/-- Rotation entry 1437 in the panel certificates modulo 61. -/
noncomputable def e61x1437 : Entry := ⟨((-785,230,410),(-370,190,-815),(290,865,70)),4,0,55⟩
/-- Rotation entry 1438 in the panel certificates modulo 61. -/
noncomputable def e61x1438 : Entry := ⟨((-720,360,435),(-531,-192,-720),(192,819,-360)),0,4,8⟩
/-- Rotation entry 1439 in the panel certificates modulo 61. -/
noncomputable def e61x1439 : Entry := ⟨((192,819,360),(-720,360,-435),(-531,-192,720)),0,4,9⟩
/-- Rotation entry 1440 in the panel certificates modulo 61. -/
noncomputable def e61x1440 : Entry := ⟨((-549,132,720),(-732,-99,-540),(0,-900,165)),0,4,29⟩
/-- Rotation entry 1441 in the panel certificates modulo 61. -/
noncomputable def e61x1441 : Entry := ⟨((360,435,720),(-840,144,333),(-45,792,-456)),0,6,25⟩
/-- Rotation entry 1442 in the panel certificates modulo 61. -/
noncomputable def e61x1442 : Entry := ⟨((-610,-610,305),(-610,671,122),(305,122,854)),1,6,0⟩
/-- Rotation entry 1443 in the panel certificates modulo 61. -/
noncomputable def e61x1443 : Entry := ⟨((-671,122,610),(-610,-305,-610),(-122,854,-305)),3,1,0⟩
/-- Rotation entry 1444 in the panel certificates modulo 61. -/
noncomputable def e61x1444 : Entry := ⟨((-610,-305,610),(-671,122,-610),(-122,854,305)),4,1,0⟩
/-- Rotation entry 1445 in the panel certificates modulo 61. -/
noncomputable def e61x1445 : Entry := ⟨((410,-610,545),(-655,-610,-190),(-490,305,710)),1,0,6⟩
/-- Rotation entry 1446 in the panel certificates modulo 61. -/
noncomputable def e61x1446 : Entry := ⟨((230,-190,865),(785,-370,-290),(410,815,70)),2,0,4⟩
/-- Rotation entry 1447 in the panel certificates modulo 61. -/
noncomputable def e61x1447 : Entry := ⟨((710,305,490),(-190,-610,655),(-545,610,410)),2,0,6⟩
/-- Rotation entry 1448 in the panel certificates modulo 61. -/
noncomputable def e61x1448 : Entry := ⟨((-490,-385,670),(-65,-770,-490),(770,-310,385)),2,0,10⟩
/-- Rotation entry 1449 in the panel certificates modulo 61. -/
noncomputable def e61x1449 : Entry := ⟨((95,-10,910),(-190,-895,10),(890,-190,-95)),2,0,13⟩
/-- Rotation entry 1450 in the panel certificates modulo 61. -/
noncomputable def e61x1450 : Entry := ⟨((-290,850,-175),(575,50,-710),(650,335,550)),2,0,16⟩
/-- Rotation entry 1451 in the panel certificates modulo 61. -/
noncomputable def e61x1451 : Entry := ⟨((865,190,230),(70,-815,410),(-290,370,785)),2,0,17⟩
/-- Rotation entry 1452 in the panel certificates modulo 61. -/
noncomputable def e61x1452 : Entry := ⟨((-305,490,710),(610,655,-190),(610,-410,545)),2,0,30⟩
/-- Rotation entry 1453 in the panel certificates modulo 61. -/
noncomputable def e61x1453 : Entry := ⟨((-710,-385,430),(335,-830,-190),(470,10,785)),3,0,31⟩
/-- Rotation entry 1454 in the panel certificates modulo 61. -/
noncomputable def e61x1454 : Entry := ⟨((430,710,-385),(-785,470,-10),(190,335,830)),4,0,31⟩
/-- Rotation entry 1455 in the panel certificates modulo 61. -/
noncomputable def e61x1455 : Entry := ⟨((-165,-720,540),(864,27,300),(-252,564,675)),0,1,3⟩
/-- Rotation entry 1456 in the panel certificates modulo 61. -/
noncomputable def e61x1456 : Entry := ⟨((-192,819,360),(720,360,-435),(-531,192,-720)),0,1,4⟩
/-- Rotation entry 1457 in the panel certificates modulo 61. -/
noncomputable def e61x1457 : Entry := ⟨((720,360,435),(531,-192,-720),(-192,819,-360)),0,1,5⟩
/-- Rotation entry 1458 in the panel certificates modulo 61. -/
noncomputable def e61x1458 : Entry := ⟨((-564,648,315),(-477,-36,-780),(540,645,-360)),0,1,9⟩
/-- Rotation entry 1459 in the panel certificates modulo 61. -/
noncomputable def e61x1459 : Entry := ⟨((720,-540,165),(-549,-732,0),(-132,99,900)),0,1,17⟩
/-- Rotation entry 1460 in the panel certificates modulo 61. -/
noncomputable def e61x1460 : Entry := ⟨((612,-84,675),(645,360,-540),(-216,837,300)),0,1,25⟩
/-- Rotation entry 1461 in the panel certificates modulo 61. -/
noncomputable def e61x1461 : Entry := ⟨((819,192,360),(-192,-531,720),(-360,720,435)),0,1,27⟩
/-- Rotation entry 1462 in the panel certificates modulo 61. -/
noncomputable def e61x1462 : Entry := ⟨((549,132,720),(732,-99,-540),(0,-900,165)),0,1,29⟩
/-- Rotation entry 1463 in the panel certificates modulo 61. -/
noncomputable def e61x1463 : Entry := ⟨((-549,-132,720),(-732,99,-540),(0,-900,-165)),0,1,30⟩
/-- Rotation entry 1464 in the panel certificates modulo 61. -/
noncomputable def e61x1464 : Entry := ⟨((675,300,540),(564,27,-720),(252,-864,165)),0,1,48⟩
/-- Rotation entry 1465 in the panel certificates modulo 61. -/
noncomputable def e61x1465 : Entry := ⟨((564,648,315),(477,-36,-780),(-540,645,-360)),0,4,4⟩
/-- Rotation entry 1466 in the panel certificates modulo 61. -/
noncomputable def e61x1466 : Entry := ⟨((132,549,720),(-900,0,165),(-99,732,-540)),0,4,6⟩
/-- Rotation entry 1467 in the panel certificates modulo 61. -/
noncomputable def e61x1467 : Entry := ⟨((165,-720,540),(-864,27,300),(252,564,675)),0,4,10⟩
/-- Rotation entry 1468 in the panel certificates modulo 61. -/
noncomputable def e61x1468 : Entry := ⟨((720,165,540),(27,864,-300),(-564,252,675)),0,4,13⟩
/-- Rotation entry 1469 in the panel certificates modulo 61. -/
noncomputable def e61x1469 : Entry := ⟨((-99,132,900),(540,-720,165),(-732,-549,0)),0,4,25⟩
/-- Rotation entry 1470 in the panel certificates modulo 61. -/
noncomputable def e61x1470 : Entry := ⟨((675,612,84),(540,-645,360),(-300,216,837)),0,6,4⟩
/-- Rotation entry 1471 in the panel certificates modulo 61. -/
noncomputable def e61x1471 : Entry := ⟨((720,549,-132),(540,-732,-99),(165,0,900)),0,6,6⟩
/-- Rotation entry 1472 in the panel certificates modulo 61. -/
noncomputable def e61x1472 : Entry := ⟨((-305,-34,862),(-610,-638,-241),(610,-655,190)),3,6,30⟩
/-- Rotation entry 1473 in the panel certificates modulo 61. -/
noncomputable def e61x1473 : Entry := ⟨((-360,540,-645),(-780,-477,36),(-315,564,648)),0,6,20⟩
/-- Rotation entry 1474 in the panel certificates modulo 61. -/
noncomputable def e61x1474 : Entry := ⟨((-165,864,-252),(-720,27,564),(540,300,675)),0,6,34⟩
/-- Rotation entry 1475 in the panel certificates modulo 61. -/
noncomputable def e61x1475 : Entry := ⟨((-550,650,-335),(710,575,-50),(-175,290,850)),2,0,3⟩
/-- Rotation entry 1476 in the panel certificates modulo 61. -/
noncomputable def e61x1476 : Entry := ⟨((-385,-490,670),(310,-770,-385),(770,65,490)),2,0,20⟩
/-- Rotation entry 1477 in the panel certificates modulo 61. -/
noncomputable def e61x1477 : Entry := ⟨((10,385,830),(-470,-710,335),(785,-430,190)),2,0,37⟩
/-- Rotation entry 1478 in the panel certificates modulo 61. -/
noncomputable def e61x1478 : Entry := ⟨((190,430,785),(830,-385,10),(-335,-710,470)),2,0,41⟩
/-- Rotation entry 1479 in the panel certificates modulo 61. -/
noncomputable def e61x1479 : Entry := ⟨((-70,65,910),(-910,-70,-65),(65,-910,70)),2,0,49⟩
/-- Rotation entry 1480 in the panel certificates modulo 61. -/
noncomputable def e61x1480 : Entry := ⟨((610,610,305),(545,-190,-710),(410,-655,490)),2,0,54⟩
/-- Rotation entry 1481 in the panel certificates modulo 61. -/
noncomputable def e61x1481 : Entry := ⟨((-770,-490,65),(-310,385,-770),(-385,670,490)),4,0,17⟩
/-- Rotation entry 1482 in the panel certificates modulo 61. -/
noncomputable def e61x1482 : Entry := ⟨((-650,-550,335),(575,-710,-50),(290,175,850)),4,0,20⟩
/-- Rotation entry 1483 in the panel certificates modulo 61. -/
noncomputable def e61x1483 : Entry := ⟨((385,-430,710),(-10,-785,-470),(-830,-190,335)),4,0,34⟩
/-- Rotation entry 1484 in the panel certificates modulo 61. -/
noncomputable def e61x1484 : Entry := ⟨((-710,-190,545),(-305,-610,-610),(490,-655,410)),4,0,37⟩
/-- Rotation entry 1485 in the panel certificates modulo 61. -/
noncomputable def e61x1485 : Entry := ⟨((-335,710,470),(-830,-385,-10),(-190,430,-785)),4,0,54⟩
/-- Rotation entry 1486 in the panel certificates modulo 61. -/
noncomputable def e61x1486 : Entry := ⟨((-315,756,-408),(840,180,-315),(180,483,756)),0,6,35⟩
/-- Rotation entry 1487 in the panel certificates modulo 61. -/
noncomputable def e61x1487 : Entry := ⟨((610,-610,305),(610,671,122),(-305,122,854)),4,6,0⟩
/-- Rotation entry 1488 in the panel certificates modulo 61. -/
noncomputable def e61x1488 : Entry := ⟨((-360,-540,645),(435,-720,-360),(-720,-165,-540)),0,0,13⟩
/-- Rotation entry 1489 in the panel certificates modulo 61. -/
noncomputable def e61x1489 : Entry := ⟨((-310,-385,770),(770,-490,65),(-385,-670,-490)),1,0,16⟩
/-- Rotation entry 1490 in the panel certificates modulo 61. -/
noncomputable def e61x1490 : Entry := ⟨((-490,770,65),(-670,-385,-490),(-385,-310,770)),1,0,24⟩
/-- Rotation entry 1491 in the panel certificates modulo 61. -/
noncomputable def e61x1491 : Entry := ⟨((-430,710,-385),(785,470,-10),(-190,335,830)),1,0,34⟩
/-- Rotation entry 1492 in the panel certificates modulo 61. -/
noncomputable def e61x1492 : Entry := ⟨((785,230,410),(370,190,-815),(-290,865,70)),1,0,54⟩
/-- Rotation entry 1493 in the panel certificates modulo 61. -/
noncomputable def e61x1493 : Entry := ⟨((710,-385,430),(-335,-830,-190),(-470,10,785)),2,0,34⟩
/-- Rotation entry 1494 in the panel certificates modulo 61. -/
noncomputable def e61x1494 : Entry := ⟨((490,-385,670),(65,-770,-490),(-770,-310,385)),3,0,3⟩
/-- Rotation entry 1495 in the panel certificates modulo 61. -/
noncomputable def e61x1495 : Entry := ⟨((-710,305,490),(190,-610,655),(545,610,410)),3,0,7⟩
/-- Rotation entry 1496 in the panel certificates modulo 61. -/
noncomputable def e61x1496 : Entry := ⟨((-410,-610,545),(655,-610,-190),(490,305,710)),4,0,7⟩
/-- Rotation entry 1497 in the panel certificates modulo 61. -/
noncomputable def e61x1497 : Entry := ⟨((-132,549,720),(900,0,165),(99,732,-540)),0,1,7⟩
/-- Rotation entry 1498 in the panel certificates modulo 61. -/
noncomputable def e61x1498 : Entry := ⟨((-720,165,540),(-27,864,-300),(564,252,675)),0,1,20⟩
/-- Rotation entry 1499 in the panel certificates modulo 61. -/
noncomputable def e61x1499 : Entry := ⟨((99,132,900),(-540,-720,165),(732,-549,0)),0,1,24⟩
/-- Rotation entry 1500 in the panel certificates modulo 61. -/
noncomputable def e61x1500 : Entry := ⟨((-720,-540,165),(549,-732,0),(132,99,900)),0,4,16⟩
/-- Rotation entry 1501 in the panel certificates modulo 61. -/
noncomputable def e61x1501 : Entry := ⟨((-819,192,360),(192,-531,720),(360,720,435)),0,4,22⟩
/-- Rotation entry 1502 in the panel certificates modulo 61. -/
noncomputable def e61x1502 : Entry := ⟨((-612,-84,675),(-645,360,-540),(216,837,300)),0,4,24⟩
/-- Rotation entry 1503 in the panel certificates modulo 61. -/
noncomputable def e61x1503 : Entry := ⟨((-675,300,540),(-564,27,-720),(-252,-864,165)),0,4,49⟩
/-- Rotation entry 1504 in the panel certificates modulo 61. -/
noncomputable def e61x1504 : Entry := ⟨((-720,549,-132),(-540,-732,-99),(-165,0,900)),0,6,7⟩
/-- Rotation entry 1505 in the panel certificates modulo 61. -/
noncomputable def e61x1505 : Entry := ⟨((305,-34,862),(610,-638,-241),(-610,-655,190)),2,6,30⟩
/-- Rotation entry 1506 in the panel certificates modulo 61. -/
noncomputable def e61x1506 : Entry := ⟨((-895,-190,-10),(-190,890,95),(10,-95,910)),1,0,3⟩
/-- Rotation entry 1507 in the panel certificates modulo 61. -/
noncomputable def e61x1507 : Entry := ⟨((410,230,785),(815,-190,-370),(-70,-865,290)),1,0,37⟩
/-- Rotation entry 1508 in the panel certificates modulo 61. -/
noncomputable def e61x1508 : Entry := ⟨((-710,-50,575),(550,-335,650),(-175,-850,-290)),2,0,5⟩
/-- Rotation entry 1509 in the panel certificates modulo 61. -/
noncomputable def e61x1509 : Entry := ⟨((-770,-490,65),(310,-385,770),(-385,670,490)),4,0,17⟩
/-- Rotation entry 1510 in the panel certificates modulo 61. -/
noncomputable def e61x1510 : Entry := ⟨((-360,435,720),(840,144,333),(45,792,-456)),0,6,24⟩
/-- Rotation entry 1511 in the panel certificates modulo 61. -/
noncomputable def e61x1511 : Entry := ⟨((-780,360,-315),(-315,-840,-180),(-360,-45,840)),0,0,46⟩
/-- Rotation entry 1512 in the panel certificates modulo 61. -/
noncomputable def e61x1512 : Entry := ⟨((370,-290,785),(815,-70,-410),(190,865,230)),2,0,26⟩
/-- Rotation entry 1513 in the panel certificates modulo 61. -/
noncomputable def e61x1513 : Entry := ⟨((-190,830,-335),(785,-10,-470),(430,385,710)),2,0,33⟩
/-- Rotation entry 1514 in the panel certificates modulo 61. -/
noncomputable def e61x1514 : Entry := ⟨((335,-650,550),(850,290,-175),(-50,575,710)),4,0,26⟩
/-- Rotation entry 1515 in the panel certificates modulo 61. -/
noncomputable def e61x1515 : Entry := ⟨((-470,785,-10),(-710,-430,-385),(-335,-190,830)),4,0,33⟩
/-- Rotation entry 1516 in the panel certificates modulo 61. -/
noncomputable def e61x1516 : Entry := ⟨((-360,645,540),(315,648,-564),(-780,-36,-477)),0,6,16⟩
/-- Rotation entry 1517 in the panel certificates modulo 61. -/
noncomputable def e61x1517 : Entry := ⟨((360,-468,699),(-315,-780,-360),(-780,99,468)),0,6,44⟩
/-- Rotation entry 1518 in the panel certificates modulo 61. -/
noncomputable def e61x1518 : Entry := ⟨((-645,612,-216),(-540,-675,-300),(360,84,-837)),0,6,49⟩
/-- Rotation entry 1519 in the panel certificates modulo 61. -/
noncomputable def e61x1519 : Entry := ⟨((165,720,-540),(900,-132,99),(0,549,732)),0,5,3⟩
/-- Rotation entry 1520 in the panel certificates modulo 61. -/
noncomputable def e61x1520 : Entry := ⟨((610,610,305),(545,-190,-710),(-410,655,-490)),2,0,54⟩
/-- Rotation entry 1521 in the panel certificates modulo 61. -/
noncomputable def e61x1521 : Entry := ⟨((95,890,-190),(-910,95,-10),(10,190,895)),1,0,26⟩
/-- Rotation entry 1522 in the panel certificates modulo 61. -/
noncomputable def e61x1522 : Entry := ⟨((70,-65,910),(-910,-70,65),(-65,910,70)),1,0,33⟩
/-- Rotation entry 1523 in the panel certificates modulo 61. -/
noncomputable def e61x1523 : Entry := ⟨((-477,-36,780),(564,-648,315),(-540,-645,-360)),0,1,8⟩
/-- Rotation entry 1524 in the panel certificates modulo 61. -/
noncomputable def e61x1524 : Entry := ⟨((0,900,-165),(-549,-132,-720),(-732,99,540)),0,1,29⟩
/-- Rotation entry 1525 in the panel certificates modulo 61. -/
noncomputable def e61x1525 : Entry := ⟨((-483,756,-180),(-180,-315,-840),(756,408,-315)),0,1,54⟩
/-- Rotation entry 1526 in the panel certificates modulo 61. -/
noncomputable def e61x1526 : Entry := ⟨((300,27,864),(675,564,-252),(540,-720,-165)),0,6,26⟩
/-- Rotation entry 1527 in the panel certificates modulo 61. -/
noncomputable def e61x1527 : Entry := ⟨((-840,360,45),(360,813,216),(-45,-216,888)),0,6,54⟩
/-- Rotation entry 1528 in the panel certificates modulo 61. -/
noncomputable def e61x1528 : Entry := ⟨((-865,230,-190),(118,799,430),(-274,-382,785)),1,1,20⟩
/-- Rotation entry 1529 in the panel certificates modulo 61. -/
noncomputable def e61x1529 : Entry := ⟨((610,610,305),(-610,305,610),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 1530 in the panel certificates modulo 61. -/
noncomputable def e61x1530 : Entry := ⟨((854,122,-305),(305,-610,610),(122,671,610)),2,1,0⟩
/-- Rotation entry 1531 in the panel certificates modulo 61. -/
noncomputable def e61x1531 : Entry := ⟨((-360,-540,-645),(-720,-165,540),(-435,720,-360)),0,0,14⟩
/-- Rotation entry 1532 in the panel certificates modulo 61. -/
noncomputable def e61x1532 : Entry := ⟨((720,-540,-165),(-360,-645,540),(-435,-360,-720)),0,0,18⟩
/-- Rotation entry 1533 in the panel certificates modulo 61. -/
noncomputable def e61x1533 : Entry := ⟨((360,-540,-645),(720,-165,540),(435,720,-360)),0,0,19⟩
/-- Rotation entry 1534 in the panel certificates modulo 61. -/
noncomputable def e61x1534 : Entry := ⟨((315,780,-360),(840,-360,-45),(-180,-315,-840)),0,0,54⟩
/-- Rotation entry 1535 in the panel certificates modulo 61. -/
noncomputable def e61x1535 : Entry := ⟨((-315,780,-360),(-840,-360,-45),(180,-315,-840)),0,0,55⟩
/-- Rotation entry 1536 in the panel certificates modulo 61. -/
noncomputable def e61x1536 : Entry := ⟨((-190,655,-610),(710,490,305),(545,-410,-610)),3,0,1⟩
/-- Rotation entry 1537 in the panel certificates modulo 61. -/
noncomputable def e61x1537 : Entry := ⟨((385,-310,-770),(670,-385,490),(490,770,-65)),3,0,26⟩
/-- Rotation entry 1538 in the panel certificates modulo 61. -/
noncomputable def e61x1538 : Entry := ⟨((710,-545,-190),(-490,-410,-655),(305,610,-610)),3,0,35⟩
/-- Rotation entry 1539 in the panel certificates modulo 61. -/
noncomputable def e61x1539 : Entry := ⟨((710,430,-385),(-470,785,10),(-335,-190,-830)),3,0,49⟩
/-- Rotation entry 1540 in the panel certificates modulo 61. -/
noncomputable def e61x1540 : Entry := ⟨((-165,-720,-540),(-252,564,-675),(864,27,-300)),0,1,2⟩
/-- Rotation entry 1541 in the panel certificates modulo 61. -/
noncomputable def e61x1541 : Entry := ⟨((-477,-36,-780),(-564,648,315),(-540,-645,360)),0,1,9⟩
/-- Rotation entry 1542 in the panel certificates modulo 61. -/
noncomputable def e61x1542 : Entry := ⟨((819,-408,0),(408,819,0),(0,0,-915)),0,1,12⟩
/-- Rotation entry 1543 in the panel certificates modulo 61. -/
noncomputable def e61x1543 : Entry := ⟨((837,216,-300),(84,612,675),(360,-645,540)),0,1,15⟩
/-- Rotation entry 1544 in the panel certificates modulo 61. -/
noncomputable def e61x1544 : Entry := ⟨((-27,864,-300),(-720,165,540),(-564,-252,-675)),0,1,20⟩
/-- Rotation entry 1545 in the panel certificates modulo 61. -/
noncomputable def e61x1545 : Entry := ⟨((-190,10,-895),(95,910,-10),(-890,95,190)),3,0,15⟩
/-- Rotation entry 1546 in the panel certificates modulo 61. -/
noncomputable def e61x1546 : Entry := ⟨((-190,895,-10),(890,190,95),(95,10,-910)),3,0,20⟩
/-- Rotation entry 1547 in the panel certificates modulo 61. -/
noncomputable def e61x1547 : Entry := ⟨((370,290,-785),(-815,-70,-410),(-190,865,230)),3,0,23⟩
/-- Rotation entry 1548 in the panel certificates modulo 61. -/
noncomputable def e61x1548 : Entry := ⟨((-785,230,-410),(-290,-865,70),(370,-190,-815)),3,0,41⟩
/-- Rotation entry 1549 in the panel certificates modulo 61. -/
noncomputable def e61x1549 : Entry := ⟨((180,315,-840),(-483,756,180),(756,408,315)),0,1,44⟩
/-- Rotation entry 1550 in the panel certificates modulo 61. -/
noncomputable def e61x1550 : Entry := ⟨((305,122,-854),(-610,671,-122),(610,610,305)),2,5,0⟩
/-- Rotation entry 1551 in the panel certificates modulo 61. -/
noncomputable def e61x1551 : Entry := ⟨((-310,-770,-385),(385,-490,670),(770,-65,-490)),3,0,13⟩
/-- Rotation entry 1552 in the panel certificates modulo 61. -/
noncomputable def e61x1552 : Entry := ⟨((65,70,-910),(-910,-65,-70),(-70,910,65)),3,0,34⟩
/-- Rotation entry 1553 in the panel certificates modulo 61. -/
noncomputable def e61x1553 : Entry := ⟨((-490,-410,-655),(710,-545,-190),(305,610,-610)),3,0,35⟩
/-- Rotation entry 1554 in the panel certificates modulo 61. -/
noncomputable def e61x1554 : Entry := ⟨((815,370,-190),(70,290,865),(-410,785,-230)),3,0,38⟩
/-- Rotation entry 1555 in the panel certificates modulo 61. -/
noncomputable def e61x1555 : Entry := ⟨((490,-655,-410),(-710,-190,-545),(305,610,-610)),3,0,59⟩
/-- Rotation entry 1556 in the panel certificates modulo 61. -/
noncomputable def e61x1556 : Entry := ⟨((-540,-99,-732),(-720,-132,549),(165,-900,0)),0,5,12⟩
/-- Rotation entry 1557 in the panel certificates modulo 61. -/
noncomputable def e61x1557 : Entry := ⟨((840,144,-333),(-45,-792,-456),(-360,435,-720)),0,5,23⟩
/-- Rotation entry 1558 in the panel certificates modulo 61. -/
noncomputable def e61x1558 : Entry := ⟨((-45,-216,-888),(-360,-813,216),(-840,360,-45)),0,5,44⟩
/-- Rotation entry 1559 in the panel certificates modulo 61. -/
noncomputable def e61x1559 : Entry := ⟨((655,374,-518),(-410,815,70),(490,182,751)),3,5,9⟩
/-- Rotation entry 1560 in the panel certificates modulo 61. -/
noncomputable def e61x1560 : Entry := ⟨((610,-305,-610),(305,854,-122),(-610,122,-671)),2,6,0⟩
/-- Rotation entry 1561 in the panel certificates modulo 61. -/
noncomputable def e61x1561 : Entry := ⟨((-610,-305,-610),(-671,122,610),(122,-854,305)),3,1,0⟩
/-- Rotation entry 1562 in the panel certificates modulo 61. -/
noncomputable def e61x1562 : Entry := ⟨((-610,-305,-610),(-305,854,-122),(610,122,-671)),3,6,0⟩
/-- Rotation entry 1563 in the panel certificates modulo 61. -/
noncomputable def e61x1563 : Entry := ⟨((-305,-122,-854),(-610,671,122),(610,610,-305)),1,6,0⟩
/-- Rotation entry 1564 in the panel certificates modulo 61. -/
noncomputable def e61x1564 : Entry := ⟨((305,-122,-854),(610,671,122),(-610,610,-305)),4,6,0⟩
/-- Rotation entry 1565 in the panel certificates modulo 61. -/
noncomputable def e61x1565 : Entry := ⟨((-305,122,-854),(610,671,-122),(-610,610,305)),3,5,0⟩
/-- Rotation entry 1566 in the panel certificates modulo 61. -/
noncomputable def e61x1566 : Entry := ⟨((-720,-540,-165),(360,-645,540),(435,-360,-720)),0,0,15⟩
/-- Rotation entry 1567 in the panel certificates modulo 61. -/
noncomputable def e61x1567 : Entry := ⟨((190,655,-610),(-710,490,305),(-545,-410,-610)),2,0,12⟩
/-- Rotation entry 1568 in the panel certificates modulo 61. -/
noncomputable def e61x1568 : Entry := ⟨((190,895,-10),(-890,190,95),(-95,10,-910)),2,0,13⟩
/-- Rotation entry 1569 in the panel certificates modulo 61. -/
noncomputable def e61x1569 : Entry := ⟨((190,10,-895),(-95,910,-10),(890,95,190)),2,0,18⟩
/-- Rotation entry 1570 in the panel certificates modulo 61. -/
noncomputable def e61x1570 : Entry := ⟨((310,-770,-385),(-385,-490,670),(-770,-65,-490)),2,0,20⟩
/-- Rotation entry 1571 in the panel certificates modulo 61. -/
noncomputable def e61x1571 : Entry := ⟨((-385,-310,-770),(-670,-385,490),(-490,770,-65)),2,0,23⟩
/-- Rotation entry 1572 in the panel certificates modulo 61. -/
noncomputable def e61x1572 : Entry := ⟨((-65,70,-910),(910,-65,-70),(70,910,65)),2,0,31⟩
/-- Rotation entry 1573 in the panel certificates modulo 61. -/
noncomputable def e61x1573 : Entry := ⟨((-815,370,-190),(-70,290,865),(410,785,-230)),2,0,35⟩
/-- Rotation entry 1574 in the panel certificates modulo 61. -/
noncomputable def e61x1574 : Entry := ⟨((490,-410,-655),(-710,-545,-190),(-305,610,-610)),2,0,38⟩
/-- Rotation entry 1575 in the panel certificates modulo 61. -/
noncomputable def e61x1575 : Entry := ⟨((785,230,-410),(290,-865,70),(-370,-190,-815)),2,0,44⟩
/-- Rotation entry 1576 in the panel certificates modulo 61. -/
noncomputable def e61x1576 : Entry := ⟨((-490,-655,-410),(710,-190,-545),(-305,610,-610)),2,0,62⟩
/-- Rotation entry 1577 in the panel certificates modulo 61. -/
noncomputable def e61x1577 : Entry := ⟨((540,-99,-732),(720,-132,549),(-165,-900,0)),0,5,1⟩
/-- Rotation entry 1578 in the panel certificates modulo 61. -/
noncomputable def e61x1578 : Entry := ⟨((-840,144,-333),(45,-792,-456),(360,435,-720)),0,5,26⟩
/-- Rotation entry 1579 in the panel certificates modulo 61. -/
noncomputable def e61x1579 : Entry := ⟨((45,-216,-888),(360,-813,216),(840,360,-45)),0,5,41⟩
/-- Rotation entry 1580 in the panel certificates modulo 61. -/
noncomputable def e61x1580 : Entry := ⟨((-655,374,-518),(410,815,70),(-490,182,751)),2,5,4⟩
/-- Rotation entry 1581 in the panel certificates modulo 61. -/
noncomputable def e61x1581 : Entry := ⟨((-854,122,-305),(-305,-610,610),(-122,671,610)),3,4,0⟩
/-- Rotation entry 1582 in the panel certificates modulo 61. -/
noncomputable def e61x1582 : Entry := ⟨((-370,290,-785),(815,-70,-410),(190,865,230)),2,0,26⟩
/-- Rotation entry 1583 in the panel certificates modulo 61. -/
noncomputable def e61x1583 : Entry := ⟨((-710,430,-385),(470,785,10),(335,-190,-830)),2,0,48⟩
/-- Rotation entry 1584 in the panel certificates modulo 61. -/
noncomputable def e61x1584 : Entry := ⟨((-819,-408,0),(-408,819,0),(0,0,-915)),0,4,1⟩
/-- Rotation entry 1585 in the panel certificates modulo 61. -/
noncomputable def e61x1585 : Entry := ⟨((477,-36,-780),(564,648,315),(540,-645,360)),0,4,4⟩
/-- Rotation entry 1586 in the panel certificates modulo 61. -/
noncomputable def e61x1586 : Entry := ⟨((-180,315,-840),(483,756,180),(-756,408,315)),0,4,41⟩
/-- Rotation entry 1587 in the panel certificates modulo 61. -/
noncomputable def e61x1587 : Entry := ⟨((165,-720,-540),(252,564,-675),(-864,27,-300)),0,4,11⟩
/-- Rotation entry 1588 in the panel certificates modulo 61. -/
noncomputable def e61x1588 : Entry := ⟨((27,864,-300),(720,165,540),(564,-252,-675)),0,4,13⟩
/-- Rotation entry 1589 in the panel certificates modulo 61. -/
noncomputable def e61x1589 : Entry := ⟨((-837,216,-300),(-84,612,675),(-360,-645,540)),0,4,18⟩
/-- Rotation entry 1590 in the panel certificates modulo 61. -/
noncomputable def e61x1590 : Entry := ⟨((610,-305,-610),(671,122,610),(-122,-854,305)),2,4,0⟩
/-- Rotation entry 1591 in the panel certificates modulo 61. -/
noncomputable def e61x1591 : Entry := ⟨((780,315,360),(-315,-180,840),(-360,840,45)),0,0,43⟩
/-- Rotation entry 1592 in the panel certificates modulo 61. -/
noncomputable def e61x1592 : Entry := ⟨((780,360,315),(-315,840,-180),(-360,45,840)),0,0,57⟩
/-- Rotation entry 1593 in the panel certificates modulo 61. -/
noncomputable def e61x1593 : Entry := ⟨((910,-70,65),(-70,-65,910),(-65,-910,-70)),4,0,32⟩
/-- Rotation entry 1594 in the panel certificates modulo 61. -/
noncomputable def e61x1594 : Entry := ⟨((335,190,-830),(470,-785,10),(710,430,385)),4,0,33⟩
/-- Rotation entry 1595 in the panel certificates modulo 61. -/
noncomputable def e61x1595 : Entry := ⟨((230,-410,-785),(-865,70,-290),(190,815,-370)),4,0,39⟩
/-- Rotation entry 1596 in the panel certificates modulo 61. -/
noncomputable def e61x1596 : Entry := ⟨((610,-610,305),(190,545,710),(655,410,-490)),4,0,42⟩
/-- Rotation entry 1597 in the panel certificates modulo 61. -/
noncomputable def e61x1597 : Entry := ⟨((575,-290,-650),(50,850,-335),(710,175,550)),4,0,44⟩
/-- Rotation entry 1598 in the panel certificates modulo 61. -/
noncomputable def e61x1598 : Entry := ⟨((850,335,50),(-290,650,575),(175,-550,710)),4,0,46⟩
/-- Rotation entry 1599 in the panel certificates modulo 61. -/
noncomputable def e61x1599 : Entry := ⟨((910,65,-70),(-70,910,-65),(-65,-70,-910)),4,0,47⟩
/-- Rotation entry 1600 in the panel certificates modulo 61. -/
noncomputable def e61x1600 : Entry := ⟨((335,-830,190),(470,10,-785),(710,385,430)),4,0,50⟩
/-- Rotation entry 1601 in the panel certificates modulo 61. -/
noncomputable def e61x1601 : Entry := ⟨((575,-650,-290),(50,-335,850),(710,550,175)),4,0,51⟩
/-- Rotation entry 1602 in the panel certificates modulo 61. -/
noncomputable def e61x1602 : Entry := ⟨((610,305,-610),(190,710,545),(655,-490,410)),4,0,52⟩
/-- Rotation entry 1603 in the panel certificates modulo 61. -/
noncomputable def e61x1603 : Entry := ⟨((850,50,335),(-290,575,650),(175,710,-550)),4,0,53⟩
/-- Rotation entry 1604 in the panel certificates modulo 61. -/
noncomputable def e61x1604 : Entry := ⟨((230,-785,-410),(-865,-290,70),(190,-370,815)),4,0,56⟩
/-- Rotation entry 1605 in the panel certificates modulo 61. -/
noncomputable def e61x1605 : Entry := ⟨((720,360,-435),(-192,819,360),(-531,192,-720)),0,1,4⟩
/-- Rotation entry 1606 in the panel certificates modulo 61. -/
noncomputable def e61x1606 : Entry := ⟨((216,-837,300),(-645,-360,-540),(612,-84,-675)),0,1,26⟩
/-- Rotation entry 1607 in the panel certificates modulo 61. -/
noncomputable def e61x1607 : Entry := ⟨((360,-720,435),(-819,-192,360),(-192,-531,-720)),0,1,28⟩
/-- Rotation entry 1608 in the panel certificates modulo 61. -/
noncomputable def e61x1608 : Entry := ⟨((252,261,-840),(-180,-840,-315),(861,-252,180)),0,1,40⟩
/-- Rotation entry 1609 in the panel certificates modulo 61. -/
noncomputable def e61x1609 : Entry := ⟨((840,45,360),(-144,-792,435),(333,-456,-720)),0,1,45⟩
/-- Rotation entry 1610 in the panel certificates modulo 61. -/
noncomputable def e61x1610 : Entry := ⟨((315,-780,360),(-564,-477,-540),(648,-36,-645)),0,1,55⟩
/-- Rotation entry 1611 in the panel certificates modulo 61. -/
noncomputable def e61x1611 : Entry := ⟨((840,-180,-315),(-252,-861,-180),(-261,252,-840)),0,1,60⟩
/-- Rotation entry 1612 in the panel certificates modulo 61. -/
noncomputable def e61x1612 : Entry := ⟨((720,-435,360),(-192,360,819),(-531,-720,192)),0,2,2⟩
/-- Rotation entry 1613 in the panel certificates modulo 61. -/
noncomputable def e61x1613 : Entry := ⟨((840,-315,-180),(-252,-180,-861),(-261,-840,252)),0,2,36⟩
/-- Rotation entry 1614 in the panel certificates modulo 61. -/
noncomputable def e61x1614 : Entry := ⟨((610,-122,671),(-305,-854,122),(610,-305,-610)),2,6,0⟩
/-- Rotation entry 1615 in the panel certificates modulo 61. -/
noncomputable def e61x1615 : Entry := ⟨((-95,-190,-890),(-910,10,95),(-10,895,-190)),3,0,22⟩
/-- Rotation entry 1616 in the panel certificates modulo 61. -/
noncomputable def e61x1616 : Entry := ⟨((290,70,-865),(-370,-815,-190),(-785,410,-230)),3,0,51⟩
/-- Rotation entry 1617 in the panel certificates modulo 61. -/
noncomputable def e61x1617 : Entry := ⟨((861,180,252),(-252,840,261),(-180,-315,840)),0,3,44⟩
/-- Rotation entry 1618 in the panel certificates modulo 61. -/
noncomputable def e61x1618 : Entry := ⟨((540,-675,300),(-165,252,864),(720,564,-27)),0,6,32⟩
/-- Rotation entry 1619 in the panel certificates modulo 61. -/
noncomputable def e61x1619 : Entry := ⟨((360,-315,-780),(-540,564,-477),(645,648,36)),0,6,61⟩
/-- Rotation entry 1620 in the panel certificates modulo 61. -/
noncomputable def e61x1620 : Entry := ⟨((610,671,-122),(-305,122,-854),(610,-610,-305)),3,5,0⟩
/-- Rotation entry 1621 in the panel certificates modulo 61. -/
noncomputable def e61x1621 : Entry := ⟨((-95,-890,-190),(-910,95,10),(-10,-190,895)),2,0,25⟩
/-- Rotation entry 1622 in the panel certificates modulo 61. -/
noncomputable def e61x1622 : Entry := ⟨((290,-865,70),(-370,-190,-815),(-785,-230,410)),2,0,44⟩
/-- Rotation entry 1623 in the panel certificates modulo 61. -/
noncomputable def e61x1623 : Entry := ⟨((861,252,180),(-252,261,840),(-180,840,-315)),0,4,51⟩
/-- Rotation entry 1624 in the panel certificates modulo 61. -/
noncomputable def e61x1624 : Entry := ⟨((360,-780,-315),(-540,-477,564),(645,36,648)),0,5,37⟩
/-- Rotation entry 1625 in the panel certificates modulo 61. -/
noncomputable def e61x1625 : Entry := ⟨((540,300,-675),(-165,864,252),(720,-27,564)),0,5,47⟩
/-- Rotation entry 1626 in the panel certificates modulo 61. -/
noncomputable def e61x1626 : Entry := ⟨((-335,190,-830),(-470,-785,10),(-710,430,385)),1,0,32⟩
/-- Rotation entry 1627 in the panel certificates modulo 61. -/
noncomputable def e61x1627 : Entry := ⟨((-910,-70,65),(70,-65,910),(65,-910,-70)),1,0,33⟩
/-- Rotation entry 1628 in the panel certificates modulo 61. -/
noncomputable def e61x1628 : Entry := ⟨((-850,335,50),(290,650,575),(-175,-550,710)),1,0,39⟩
/-- Rotation entry 1629 in the panel certificates modulo 61. -/
noncomputable def e61x1629 : Entry := ⟨((-575,-290,-650),(-50,850,-335),(-710,175,550)),1,0,41⟩
/-- Rotation entry 1630 in the panel certificates modulo 61. -/
noncomputable def e61x1630 : Entry := ⟨((-610,-610,305),(-190,545,710),(-655,410,-490)),1,0,43⟩
/-- Rotation entry 1631 in the panel certificates modulo 61. -/
noncomputable def e61x1631 : Entry := ⟨((-230,-410,-785),(865,70,-290),(-190,815,-370)),1,0,46⟩
/-- Rotation entry 1632 in the panel certificates modulo 61. -/
noncomputable def e61x1632 : Entry := ⟨((-335,-830,190),(-470,10,-785),(-710,385,430)),1,0,47⟩
/-- Rotation entry 1633 in the panel certificates modulo 61. -/
noncomputable def e61x1633 : Entry := ⟨((-910,65,-70),(70,910,-65),(65,-70,-910)),1,0,50⟩
/-- Rotation entry 1634 in the panel certificates modulo 61. -/
noncomputable def e61x1634 : Entry := ⟨((-230,-785,-410),(865,-290,70),(-190,-370,815)),1,0,53⟩
/-- Rotation entry 1635 in the panel certificates modulo 61. -/
noncomputable def e61x1635 : Entry := ⟨((-850,50,335),(290,575,650),(-175,710,-550)),1,0,56⟩
/-- Rotation entry 1636 in the panel certificates modulo 61. -/
noncomputable def e61x1636 : Entry := ⟨((-610,305,-610),(-190,710,545),(-655,-490,410)),1,0,57⟩
/-- Rotation entry 1637 in the panel certificates modulo 61. -/
noncomputable def e61x1637 : Entry := ⟨((-575,-650,-290),(-50,-335,850),(-710,550,175)),1,0,58⟩
/-- Rotation entry 1638 in the panel certificates modulo 61. -/
noncomputable def e61x1638 : Entry := ⟨((-720,-435,360),(192,360,819),(-531,720,-192)),0,3,11⟩
/-- Rotation entry 1639 in the panel certificates modulo 61. -/
noncomputable def e61x1639 : Entry := ⟨((-216,300,-837),(645,-540,-360),(-612,-675,-84)),0,3,21⟩
/-- Rotation entry 1640 in the panel certificates modulo 61. -/
noncomputable def e61x1640 : Entry := ⟨((-360,435,-720),(819,360,-192),(192,-720,-531)),0,3,23⟩
/-- Rotation entry 1641 in the panel certificates modulo 61. -/
noncomputable def e61x1641 : Entry := ⟨((-840,-315,-180),(252,-180,-861),(261,-840,252)),0,3,37⟩
/-- Rotation entry 1642 in the panel certificates modulo 61. -/
noncomputable def e61x1642 : Entry := ⟨((-315,360,-780),(564,-540,-477),(-648,-645,-36)),0,3,40⟩
/-- Rotation entry 1643 in the panel certificates modulo 61. -/
noncomputable def e61x1643 : Entry := ⟨((-840,360,45),(144,435,-792),(-333,-720,-456)),0,3,54⟩
/-- Rotation entry 1644 in the panel certificates modulo 61. -/
noncomputable def e61x1644 : Entry := ⟨((-252,-840,261),(180,-315,-840),(-861,180,-252)),0,3,55⟩
/-- Rotation entry 1645 in the panel certificates modulo 61. -/
noncomputable def e61x1645 : Entry := ⟨((-720,360,-435),(192,819,360),(-531,-192,720)),0,4,9⟩
/-- Rotation entry 1646 in the panel certificates modulo 61. -/
noncomputable def e61x1646 : Entry := ⟨((-252,261,-840),(180,-840,-315),(-861,-252,180)),0,4,45⟩
/-- Rotation entry 1647 in the panel certificates modulo 61. -/
noncomputable def e61x1647 : Entry := ⟨((-610,-122,671),(305,-854,122),(-610,-305,-610)),3,6,0⟩
/-- Rotation entry 1648 in the panel certificates modulo 61. -/
noncomputable def e61x1648 : Entry := ⟨((95,-190,-890),(910,10,95),(10,895,-190)),2,0,27⟩
/-- Rotation entry 1649 in the panel certificates modulo 61. -/
noncomputable def e61x1649 : Entry := ⟨((-290,70,-865),(370,-815,-190),(785,410,-230)),2,0,58⟩
/-- Rotation entry 1650 in the panel certificates modulo 61. -/
noncomputable def e61x1650 : Entry := ⟨((-861,180,252),(252,840,261),(180,-315,840)),0,2,41⟩
/-- Rotation entry 1651 in the panel certificates modulo 61. -/
noncomputable def e61x1651 : Entry := ⟨((-540,-675,300),(165,252,864),(-720,564,-27)),0,6,33⟩
/-- Rotation entry 1652 in the panel certificates modulo 61. -/
noncomputable def e61x1652 : Entry := ⟨((-360,-315,-780),(540,564,-477),(-645,648,36)),0,6,60⟩
/-- Rotation entry 1653 in the panel certificates modulo 61. -/
noncomputable def e61x1653 : Entry := ⟨((-610,671,-122),(305,122,-854),(-610,-610,-305)),2,5,0⟩
/-- Rotation entry 1654 in the panel certificates modulo 61. -/
noncomputable def e61x1654 : Entry := ⟨((95,-890,-190),(910,95,10),(10,-190,895)),3,0,24⟩
/-- Rotation entry 1655 in the panel certificates modulo 61. -/
noncomputable def e61x1655 : Entry := ⟨((-290,-865,70),(370,-190,-815),(785,-230,410)),3,0,41⟩
/-- Rotation entry 1656 in the panel certificates modulo 61. -/
noncomputable def e61x1656 : Entry := ⟨((-861,252,180),(252,261,840),(180,840,-315)),0,1,58⟩
/-- Rotation entry 1657 in the panel certificates modulo 61. -/
noncomputable def e61x1657 : Entry := ⟨((-360,-780,-315),(540,-477,564),(-645,36,648)),0,5,36⟩
/-- Rotation entry 1658 in the panel certificates modulo 61. -/
noncomputable def e61x1658 : Entry := ⟨((-540,300,-675),(165,864,252),(-720,-27,564)),0,5,50⟩
/-- Rotation entry 1659 in the panel certificates modulo 61. -/
noncomputable def e61x1659 : Entry := ⟨((-385,830,-10),(-710,-335,-470),(430,190,-785)),1,0,42⟩
/-- Rotation entry 1660 in the panel certificates modulo 61. -/
noncomputable def e61x1660 : Entry := ⟨((830,-10,-385),(-190,785,-430),(335,470,710)),1,0,45⟩
/-- Rotation entry 1661 in the panel certificates modulo 61. -/
noncomputable def e61x1661 : Entry := ⟨((890,95,190),(-190,-10,895),(-95,910,-10)),2,0,18⟩
/-- Rotation entry 1662 in the panel certificates modulo 61. -/
noncomputable def e61x1662 : Entry := ⟨((670,385,-490),(490,-770,65),(385,310,770)),2,0,23⟩
/-- Rotation entry 1663 in the panel certificates modulo 61. -/
noncomputable def e61x1663 : Entry := ⟨((-175,710,550),(-290,-575,650),(850,-50,335)),2,0,42⟩
/-- Rotation entry 1664 in the panel certificates modulo 61. -/
noncomputable def e61x1664 : Entry := ⟨((-84,675,612),(-837,-300,216),(360,-540,645)),0,3,20⟩
/-- Rotation entry 1665 in the panel certificates modulo 61. -/
noncomputable def e61x1665 : Entry := ⟨((300,540,675),(-864,165,252),(-27,720,-564)),0,3,32⟩
/-- Rotation entry 1666 in the panel certificates modulo 61. -/
noncomputable def e61x1666 : Entry := ⟨((-252,840,261),(180,315,-840),(861,180,252)),0,3,44⟩
/-- Rotation entry 1667 in the panel certificates modulo 61. -/
noncomputable def e61x1667 : Entry := ⟨((36,645,-648),(780,-360,-315),(477,540,564)),0,3,52⟩
/-- Rotation entry 1668 in the panel certificates modulo 61. -/
noncomputable def e61x1668 : Entry := ⟨((-180,252,861),(840,-261,252),(315,840,-180)),0,5,52⟩
/-- Rotation entry 1669 in the panel certificates modulo 61. -/
noncomputable def e61x1669 : Entry := ⟨((0,0,915),(-165,-900,0),(900,-165,0)),0,0,1⟩
/-- Rotation entry 1670 in the panel certificates modulo 61. -/
noncomputable def e61x1670 : Entry := ⟨((-70,410,-815),(-865,230,190),(290,785,370)),2,0,19⟩
/-- Rotation entry 1671 in the panel certificates modulo 61. -/
noncomputable def e61x1671 : Entry := ⟨((483,180,756),(-180,-840,315),(756,-315,-408)),0,3,58⟩
/-- Rotation entry 1672 in the panel certificates modulo 61. -/
noncomputable def e61x1672 : Entry := ⟨((-216,360,813),(888,45,216),(45,840,-360)),0,3,60⟩
/-- Rotation entry 1673 in the panel certificates modulo 61. -/
noncomputable def e61x1673 : Entry := ⟨((-165,864,252),(540,300,-675),(-720,27,-564)),0,5,47⟩
/-- Rotation entry 1674 in the panel certificates modulo 61. -/
noncomputable def e61x1674 : Entry := ⟨((-180,756,483),(-840,-315,180),(315,-408,756)),0,5,59⟩
/-- Rotation entry 1675 in the panel certificates modulo 61. -/
noncomputable def e61x1675 : Entry := ⟨((-192,360,819),(720,-435,360),(531,720,-192)),0,2,2⟩
/-- Rotation entry 1676 in the panel certificates modulo 61. -/
noncomputable def e61x1676 : Entry := ⟨((0,0,915),(165,-900,0),(-900,-165,0)),0,0,12⟩
/-- Rotation entry 1677 in the panel certificates modulo 61. -/
noncomputable def e61x1677 : Entry := ⟨((70,410,-815),(865,230,190),(-290,785,370)),3,0,14⟩
/-- Rotation entry 1678 in the panel certificates modulo 61. -/
noncomputable def e61x1678 : Entry := ⟨((-483,180,756),(180,-840,315),(-756,-315,-408)),0,2,51⟩
/-- Rotation entry 1679 in the panel certificates modulo 61. -/
noncomputable def e61x1679 : Entry := ⟨((216,360,813),(-888,45,216),(-45,840,-360)),0,2,61⟩
/-- Rotation entry 1680 in the panel certificates modulo 61. -/
noncomputable def e61x1680 : Entry := ⟨((165,864,252),(-540,300,-675),(720,27,-564)),0,5,50⟩
/-- Rotation entry 1681 in the panel certificates modulo 61. -/
noncomputable def e61x1681 : Entry := ⟨((180,756,483),(840,-315,180),(-315,-408,756)),0,5,62⟩
/-- Rotation entry 1682 in the panel certificates modulo 61. -/
noncomputable def e61x1682 : Entry := ⟨((-890,95,190),(190,-10,895),(95,910,-10)),3,0,15⟩
/-- Rotation entry 1683 in the panel certificates modulo 61. -/
noncomputable def e61x1683 : Entry := ⟨((-670,385,-490),(-490,-770,65),(-385,310,770)),3,0,26⟩
/-- Rotation entry 1684 in the panel certificates modulo 61. -/
noncomputable def e61x1684 : Entry := ⟨((175,710,550),(290,-575,650),(-850,-50,335)),3,0,43⟩
/-- Rotation entry 1685 in the panel certificates modulo 61. -/
noncomputable def e61x1685 : Entry := ⟨((-830,-10,-385),(190,785,-430),(-335,470,710)),4,0,40⟩
/-- Rotation entry 1686 in the panel certificates modulo 61. -/
noncomputable def e61x1686 : Entry := ⟨((385,830,-10),(710,-335,-470),(-430,190,-785)),4,0,43⟩
/-- Rotation entry 1687 in the panel certificates modulo 61. -/
noncomputable def e61x1687 : Entry := ⟨((84,675,612),(837,-300,216),(-360,-540,645)),0,2,13⟩
/-- Rotation entry 1688 in the panel certificates modulo 61. -/
noncomputable def e61x1688 : Entry := ⟨((-300,540,675),(864,165,252),(27,720,-564)),0,2,33⟩
/-- Rotation entry 1689 in the panel certificates modulo 61. -/
noncomputable def e61x1689 : Entry := ⟨((252,840,261),(-180,315,-840),(-861,180,252)),0,2,41⟩
/-- Rotation entry 1690 in the panel certificates modulo 61. -/
noncomputable def e61x1690 : Entry := ⟨((-36,645,-648),(-780,-360,-315),(-477,540,564)),0,2,57⟩
/-- Rotation entry 1691 in the panel certificates modulo 61. -/
noncomputable def e61x1691 : Entry := ⟨((180,252,861),(-840,-261,252),(-315,840,-180)),0,5,57⟩
/-- Rotation entry 1692 in the panel certificates modulo 61. -/
noncomputable def e61x1692 : Entry := ⟨((854,122,-305),(-305,610,-610),(122,671,610)),2,1,0⟩
/-- Rotation entry 1693 in the panel certificates modulo 61. -/
noncomputable def e61x1693 : Entry := ⟨((671,-122,-610),(-122,854,-305),(610,305,610)),3,1,0⟩
/-- Rotation entry 1694 in the panel certificates modulo 61. -/
noncomputable def e61x1694 : Entry := ⟨((-854,122,-305),(305,610,-610),(-122,671,610)),3,4,0⟩
/-- Rotation entry 1695 in the panel certificates modulo 61. -/
noncomputable def e61x1695 : Entry := ⟨((-385,-10,830),(-710,-470,-335),(430,-785,190)),1,0,52⟩
/-- Rotation entry 1696 in the panel certificates modulo 61. -/
noncomputable def e61x1696 : Entry := ⟨((830,-385,-10),(-190,-430,785),(335,710,470)),1,0,55⟩
/-- Rotation entry 1697 in the panel certificates modulo 61. -/
noncomputable def e61x1697 : Entry := ⟨((890,190,95),(-190,895,-10),(-95,-10,910)),3,0,20⟩
/-- Rotation entry 1698 in the panel certificates modulo 61. -/
noncomputable def e61x1698 : Entry := ⟨((670,-490,385),(490,65,-770),(385,770,310)),3,0,21⟩
/-- Rotation entry 1699 in the panel certificates modulo 61. -/
noncomputable def e61x1699 : Entry := ⟨((-175,550,710),(-290,650,-575),(850,335,-50)),3,0,52⟩
/-- Rotation entry 1700 in the panel certificates modulo 61. -/
noncomputable def e61x1700 : Entry := ⟨((-84,612,675),(-837,216,-300),(360,645,-540)),0,4,18⟩
/-- Rotation entry 1701 in the panel certificates modulo 61. -/
noncomputable def e61x1701 : Entry := ⟨((36,-648,645),(780,-315,-360),(477,564,540)),0,4,42⟩
/-- Rotation entry 1702 in the panel certificates modulo 61. -/
noncomputable def e61x1702 : Entry := ⟨((300,675,540),(-864,252,165),(-27,-564,720)),0,4,47⟩
/-- Rotation entry 1703 in the panel certificates modulo 61. -/
noncomputable def e61x1703 : Entry := ⟨((-252,261,840),(180,-840,315),(861,252,180)),0,4,51⟩
/-- Rotation entry 1704 in the panel certificates modulo 61. -/
noncomputable def e61x1704 : Entry := ⟨((360,840,45),(435,-144,-792),(720,-333,456)),0,5,42⟩
/-- Rotation entry 1705 in the panel certificates modulo 61. -/
noncomputable def e61x1705 : Entry := ⟨((0,915,0),(-165,0,-900),(900,0,-165)),0,0,6⟩
/-- Rotation entry 1706 in the panel certificates modulo 61. -/
noncomputable def e61x1706 : Entry := ⟨((-70,-815,410),(-865,190,230),(290,370,785)),3,0,16⟩
/-- Rotation entry 1707 in the panel certificates modulo 61. -/
noncomputable def e61x1707 : Entry := ⟨((-216,813,360),(888,216,45),(45,-360,840)),0,4,36⟩
/-- Rotation entry 1708 in the panel certificates modulo 61. -/
noncomputable def e61x1708 : Entry := ⟨((-165,252,864),(540,-675,300),(-720,-564,27)),0,6,32⟩
/-- Rotation entry 1709 in the panel certificates modulo 61. -/
noncomputable def e61x1709 : Entry := ⟨((-180,483,756),(-840,180,-315),(315,756,-408)),0,6,38⟩
/-- Rotation entry 1710 in the panel certificates modulo 61. -/
noncomputable def e61x1710 : Entry := ⟨((-192,819,360),(720,360,-435),(531,-192,720)),0,1,4⟩
/-- Rotation entry 1711 in the panel certificates modulo 61. -/
noncomputable def e61x1711 : Entry := ⟨((0,915,0),(165,0,-900),(-900,0,-165)),0,0,7⟩
/-- Rotation entry 1712 in the panel certificates modulo 61. -/
noncomputable def e61x1712 : Entry := ⟨((70,-815,410),(865,190,230),(-290,370,785)),2,0,17⟩
/-- Rotation entry 1713 in the panel certificates modulo 61. -/
noncomputable def e61x1713 : Entry := ⟨((216,813,360),(-888,216,45),(-45,-360,840)),0,1,37⟩
/-- Rotation entry 1714 in the panel certificates modulo 61. -/
noncomputable def e61x1714 : Entry := ⟨((165,252,864),(-540,-675,300),(720,-564,27)),0,6,33⟩
/-- Rotation entry 1715 in the panel certificates modulo 61. -/
noncomputable def e61x1715 : Entry := ⟨((180,483,756),(840,180,-315),(-315,756,-408)),0,6,35⟩
/-- Rotation entry 1716 in the panel certificates modulo 61. -/
noncomputable def e61x1716 : Entry := ⟨((-890,190,95),(190,895,-10),(95,-10,910)),2,0,13⟩
/-- Rotation entry 1717 in the panel certificates modulo 61. -/
noncomputable def e61x1717 : Entry := ⟨((-670,-490,385),(-490,65,-770),(-385,770,310)),2,0,28⟩
/-- Rotation entry 1718 in the panel certificates modulo 61. -/
noncomputable def e61x1718 : Entry := ⟨((175,550,710),(290,650,-575),(-850,335,-50)),2,0,57⟩
/-- Rotation entry 1719 in the panel certificates modulo 61. -/
noncomputable def e61x1719 : Entry := ⟨((-830,-385,-10),(190,-430,785),(-335,710,470)),4,0,54⟩
/-- Rotation entry 1720 in the panel certificates modulo 61. -/
noncomputable def e61x1720 : Entry := ⟨((385,-10,830),(710,-470,-335),(-430,-785,190)),4,0,57⟩
/-- Rotation entry 1721 in the panel certificates modulo 61. -/
noncomputable def e61x1721 : Entry := ⟨((84,612,675),(837,216,-300),(-360,645,-540)),0,1,15⟩
/-- Rotation entry 1722 in the panel certificates modulo 61. -/
noncomputable def e61x1722 : Entry := ⟨((-36,-648,645),(-780,-315,-360),(-477,564,540)),0,1,43⟩
/-- Rotation entry 1723 in the panel certificates modulo 61. -/
noncomputable def e61x1723 : Entry := ⟨((-300,675,540),(864,252,165),(27,-564,720)),0,1,50⟩
/-- Rotation entry 1724 in the panel certificates modulo 61. -/
noncomputable def e61x1724 : Entry := ⟨((252,261,840),(-180,-840,315),(-861,252,180)),0,1,58⟩
/-- Rotation entry 1725 in the panel certificates modulo 61. -/
noncomputable def e61x1725 : Entry := ⟨((-360,840,45),(-435,-144,-792),(-720,-333,456)),0,5,43⟩
/-- Rotation entry 1726 in the panel certificates modulo 61. -/
noncomputable def e61x1726 : Entry := ⟨((854,-305,122),(-305,-610,610),(122,610,671)),3,2,0⟩
/-- Rotation entry 1727 in the panel certificates modulo 61. -/
noncomputable def e61x1727 : Entry := ⟨((-854,-305,122),(305,-610,610),(-122,610,671)),2,3,0⟩
/-- Rotation entry 1728 in the panel certificates modulo 61. -/
noncomputable def e61x1728 : Entry := ⟨((-671,-610,-122),(122,-305,854),(-610,610,305)),3,3,0⟩
/-- Rotation entry 1729 in the panel certificates modulo 61. -/
noncomputable def e61x1729 : Entry := ⟨((915,0,0),(0,0,-915),(0,-915,0)),0,0,0⟩
/-- Rotation entry 1730 in the panel certificates modulo 61. -/
noncomputable def e61x1730 : Entry := ⟨((610,610,-305),(305,-610,-610),(610,-305,610)),1,0,0⟩
/-- Rotation entry 1731 in the panel certificates modulo 61. -/
noncomputable def e61x1731 : Entry := ⟨((305,-610,610),(-610,305,610),(610,610,305)),2,0,0⟩
/-- Rotation entry 1732 in the panel certificates modulo 61. -/
noncomputable def e61x1732 : Entry := ⟨((732,-549,0),(0,0,915),(-549,-732,0)),0,1,0⟩
/-- Rotation entry 1733 in the panel certificates modulo 61. -/
noncomputable def e61x1733 : Entry := ⟨((549,0,732),(0,915,0),(732,0,-549)),0,2,0⟩
/-- Rotation entry 1734 in the panel certificates modulo 61. -/
noncomputable def e61x1734 : Entry := ⟨((732,0,549),(-549,0,732),(0,-915,0)),0,3,0⟩
/-- Rotation entry 1735 in the panel certificates modulo 61. -/
noncomputable def e61x1735 : Entry := ⟨((549,-732,0),(-732,-549,0),(0,0,915)),0,4,0⟩
/-- Rotation entry 1736 in the panel certificates modulo 61. -/
noncomputable def e61x1736 : Entry := ⟨((0,-549,-732),(0,732,-549),(915,0,0)),0,5,0⟩
/-- Rotation entry 1737 in the panel certificates modulo 61. -/
noncomputable def e61x1737 : Entry := ⟨((610,-610,305),(-305,122,854),(610,671,122)),4,6,0⟩
/-- Rotation entry 1738 in the panel certificates modulo 61. -/
noncomputable def e61x1738 : Entry := ⟨((900,-165,0),(165,900,0),(0,0,915)),0,0,1⟩
/-- Rotation entry 1739 in the panel certificates modulo 61. -/
noncomputable def e61x1739 : Entry := ⟨((165,540,-720),(-540,645,360),(720,360,435)),0,0,5⟩
/-- Rotation entry 1740 in the panel certificates modulo 61. -/
noncomputable def e61x1740 : Entry := ⟨((540,645,360),(-720,360,435),(-165,540,-720)),0,0,8⟩
/-- Rotation entry 1741 in the panel certificates modulo 61. -/
noncomputable def e61x1741 : Entry := ⟨((165,-540,-720),(540,645,-360),(720,-360,435)),0,0,9⟩
/-- Rotation entry 1742 in the panel certificates modulo 61. -/
noncomputable def e61x1742 : Entry := ⟨((720,435,-360),(-540,360,-645),(-165,720,540)),0,0,11⟩
/-- Rotation entry 1743 in the panel certificates modulo 61. -/
noncomputable def e61x1743 : Entry := ⟨((900,165,0),(-165,900,0),(0,0,915)),0,0,12⟩
/-- Rotation entry 1744 in the panel certificates modulo 61. -/
noncomputable def e61x1744 : Entry := ⟨((720,165,540),(-360,-540,645),(435,-720,-360)),0,0,13⟩
/-- Rotation entry 1745 in the panel certificates modulo 61. -/
noncomputable def e61x1745 : Entry := ⟨((435,-720,360),(-720,-165,540),(-360,-540,-645)),0,0,14⟩
/-- Rotation entry 1746 in the panel certificates modulo 61. -/
noncomputable def e61x1746 : Entry := ⟨((435,-360,-720),(-360,645,-540),(-720,-540,-165)),0,0,15⟩
/-- Rotation entry 1747 in the panel certificates modulo 61. -/
noncomputable def e61x1747 : Entry := ⟨((360,-645,-540),(-720,-540,165),(435,-360,720)),0,0,16⟩
/-- Rotation entry 1748 in the panel certificates modulo 61. -/
noncomputable def e61x1748 : Entry := ⟨((360,645,-540),(435,360,720),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 1749 in the panel certificates modulo 61. -/
noncomputable def e61x1749 : Entry := ⟨((360,-540,-645),(-435,-720,360),(-720,165,-540)),0,0,19⟩
/-- Rotation entry 1750 in the panel certificates modulo 61. -/
noncomputable def e61x1750 : Entry := ⟨((435,720,360),(360,-540,645),(720,-165,-540)),0,0,20⟩
/-- Rotation entry 1751 in the panel certificates modulo 61. -/
noncomputable def e61x1751 : Entry := ⟨((540,165,-720),(-360,-720,-435),(645,-540,360)),0,0,22⟩
/-- Rotation entry 1752 in the panel certificates modulo 61. -/
noncomputable def e61x1752 : Entry := ⟨((360,-435,720),(-540,-720,-165),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 1753 in the panel certificates modulo 61. -/
noncomputable def e61x1753 : Entry := ⟨((540,720,-165),(-645,360,-540),(-360,435,720)),0,0,24⟩
/-- Rotation entry 1754 in the panel certificates modulo 61. -/
noncomputable def e61x1754 : Entry := ⟨((540,-720,165),(-645,-360,540),(360,435,720)),0,0,25⟩
/-- Rotation entry 1755 in the panel certificates modulo 61. -/
noncomputable def e61x1755 : Entry := ⟨((645,360,540),(-360,-435,720),(-540,720,165)),0,0,26⟩
/-- Rotation entry 1756 in the panel certificates modulo 61. -/
noncomputable def e61x1756 : Entry := ⟨((645,540,360),(-540,165,720),(360,-720,435)),0,0,28⟩
/-- Rotation entry 1757 in the panel certificates modulo 61. -/
noncomputable def e61x1757 : Entry := ⟨((915,0,0),(0,165,900),(0,900,-165)),0,0,29⟩
/-- Rotation entry 1758 in the panel certificates modulo 61. -/
noncomputable def e61x1758 : Entry := ⟨((915,0,0),(0,-165,900),(0,900,165)),0,0,30⟩
/-- Rotation entry 1759 in the panel certificates modulo 61. -/
noncomputable def e61x1759 : Entry := ⟨((540,-300,-675),(-675,-540,-300),(300,-675,540)),0,0,31⟩
/-- Rotation entry 1760 in the panel certificates modulo 61. -/
noncomputable def e61x1760 : Entry := ⟨((675,-300,540),(-540,-675,300),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 1761 in the panel certificates modulo 61. -/
noncomputable def e61x1761 : Entry := ⟨((675,-540,-300),(-300,-675,540),(-540,-300,-675)),0,0,34⟩
/-- Rotation entry 1762 in the panel certificates modulo 61. -/
noncomputable def e61x1762 : Entry := ⟨((840,180,-315),(-360,315,-780),(-45,840,360)),0,0,35⟩
/-- Rotation entry 1763 in the panel certificates modulo 61. -/
noncomputable def e61x1763 : Entry := ⟨((360,-780,-315),(45,360,-840),(840,315,180)),0,0,37⟩
/-- Rotation entry 1764 in the panel certificates modulo 61. -/
noncomputable def e61x1764 : Entry := ⟨((840,-180,315),(-45,-840,-360),(-360,-315,780)),0,0,38⟩
/-- Rotation entry 1765 in the panel certificates modulo 61. -/
noncomputable def e61x1765 : Entry := ⟨((315,-840,-180),(-360,45,-840),(780,360,-315)),0,0,39⟩
/-- Rotation entry 1766 in the panel certificates modulo 61. -/
noncomputable def e61x1766 : Entry := ⟨((840,-45,-360),(-315,360,-780),(-180,-840,-315)),0,0,40⟩
/-- Rotation entry 1767 in the panel certificates modulo 61. -/
noncomputable def e61x1767 : Entry := ⟨((315,-780,-360),(180,-315,840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 1768 in the panel certificates modulo 61. -/
noncomputable def e61x1768 : Entry := ⟨((360,840,45),(-315,180,-840),(780,-315,-360)),0,0,42⟩
/-- Rotation entry 1769 in the panel certificates modulo 61. -/
noncomputable def e61x1769 : Entry := ⟨((780,315,360),(-360,840,45),(315,180,-840)),0,0,43⟩
/-- Rotation entry 1770 in the panel certificates modulo 61. -/
noncomputable def e61x1770 : Entry := ⟨((360,45,-840),(-780,360,-315),(315,840,180)),0,0,46⟩
/-- Rotation entry 1771 in the panel certificates modulo 61. -/
noncomputable def e61x1771 : Entry := ⟨((540,675,300),(-675,300,540),(-300,540,-675)),0,0,49⟩
/-- Rotation entry 1772 in the panel certificates modulo 61. -/
noncomputable def e61x1772 : Entry := ⟨((675,540,-300),(-540,300,-675),(-300,675,540)),0,0,50⟩
/-- Rotation entry 1773 in the panel certificates modulo 61. -/
noncomputable def e61x1773 : Entry := ⟨((840,45,-360),(-180,840,-315),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 1774 in the panel certificates modulo 61. -/
noncomputable def e61x1774 : Entry := ⟨((780,315,-360),(-315,-180,-840),(360,-840,45)),0,0,53⟩
/-- Rotation entry 1775 in the panel certificates modulo 61. -/
noncomputable def e61x1775 : Entry := ⟨((315,780,-360),(-180,-315,-840),(840,-360,-45)),0,0,54⟩
/-- Rotation entry 1776 in the panel certificates modulo 61. -/
noncomputable def e61x1776 : Entry := ⟨((840,360,45),(-315,780,-360),(180,-315,-840)),0,0,55⟩
/-- Rotation entry 1777 in the panel certificates modulo 61. -/
noncomputable def e61x1777 : Entry := ⟨((780,-315,360),(-360,-840,45),(-315,180,840)),0,0,56⟩
/-- Rotation entry 1778 in the panel certificates modulo 61. -/
noncomputable def e61x1778 : Entry := ⟨((315,-840,180),(-780,-360,-315),(360,-45,-840)),0,0,57⟩
/-- Rotation entry 1779 in the panel certificates modulo 61. -/
noncomputable def e61x1779 : Entry := ⟨((315,-360,-780),(-840,45,-360),(180,840,-315)),0,0,58⟩
/-- Rotation entry 1780 in the panel certificates modulo 61. -/
noncomputable def e61x1780 : Entry := ⟨((840,-180,-315),(-360,-315,-780),(45,840,-360)),0,0,60⟩
/-- Rotation entry 1781 in the panel certificates modulo 61. -/
noncomputable def e61x1781 : Entry := ⟨((410,70,815),(230,865,-190),(785,-290,-370)),3,0,2⟩
/-- Rotation entry 1782 in the panel certificates modulo 61. -/
noncomputable def e61x1782 : Entry := ⟨((490,305,-710),(-410,-610,-545),(655,-610,190)),3,0,6⟩
/-- Rotation entry 1783 in the panel certificates modulo 61. -/
noncomputable def e61x1783 : Entry := ⟨((710,-305,-490),(190,-610,655),(-545,-610,-410)),3,0,7⟩
/-- Rotation entry 1784 in the panel certificates modulo 61. -/
noncomputable def e61x1784 : Entry := ⟨((710,-575,50),(-175,-290,-850),(-550,-650,335)),3,0,10⟩
/-- Rotation entry 1785 in the panel certificates modulo 61. -/
noncomputable def e61x1785 : Entry := ⟨((650,-335,-550),(290,850,-175),(-575,50,-710)),3,0,17⟩
/-- Rotation entry 1786 in the panel certificates modulo 61. -/
noncomputable def e61x1786 : Entry := ⟨((670,-490,385),(-490,-65,770),(385,770,310)),3,0,21⟩
/-- Rotation entry 1787 in the panel certificates modulo 61. -/
noncomputable def e61x1787 : Entry := ⟨((850,-175,-290),(-50,710,-575),(-335,-550,-650)),3,0,27⟩
/-- Rotation entry 1788 in the panel certificates modulo 61. -/
noncomputable def e61x1788 : Entry := ⟨((785,10,470),(190,830,-335),(430,-385,-710)),3,0,32⟩
/-- Rotation entry 1789 in the panel certificates modulo 61. -/
noncomputable def e61x1789 : Entry := ⟨((910,-70,-65),(-65,-910,70),(70,65,910)),3,0,48⟩
/-- Rotation entry 1790 in the panel certificates modulo 61. -/
noncomputable def e61x1790 : Entry := ⟨((175,-550,-710),(-290,650,-575),(850,335,-50)),3,0,52⟩
/-- Rotation entry 1791 in the panel certificates modulo 61. -/
noncomputable def e61x1791 : Entry := ⟨((710,190,545),(-305,-610,610),(490,-655,-410)),3,0,59⟩
/-- Rotation entry 1792 in the panel certificates modulo 61. -/
noncomputable def e61x1792 : Entry := ⟨((470,-335,710),(-785,-190,430),(-10,-830,-385)),3,0,61⟩
/-- Rotation entry 1793 in the panel certificates modulo 61. -/
noncomputable def e61x1793 : Entry := ⟨((815,190,-370),(-70,865,290),(410,-230,785)),3,0,62⟩
/-- Rotation entry 1794 in the panel certificates modulo 61. -/
noncomputable def e61x1794 : Entry := ⟨((675,84,-612),(-300,837,-216),(-540,-360,-645)),0,6,3⟩
/-- Rotation entry 1795 in the panel certificates modulo 61. -/
noncomputable def e61x1795 : Entry := ⟨((675,612,84),(-540,645,-360),(300,-216,-837)),0,6,4⟩
/-- Rotation entry 1796 in the panel certificates modulo 61. -/
noncomputable def e61x1796 : Entry := ⟨((840,-315,-180),(-180,-756,483),(-315,-408,-756)),0,6,36⟩
/-- Rotation entry 1797 in the panel certificates modulo 61. -/
noncomputable def e61x1797 : Entry := ⟨((360,-468,699),(-315,-780,-360),(780,-99,-468)),0,6,44⟩
/-- Rotation entry 1798 in the panel certificates modulo 61. -/
noncomputable def e61x1798 : Entry := ⟨((315,360,-780),(360,699,468),(780,-468,99)),0,6,45⟩
/-- Rotation entry 1799 in the panel certificates modulo 61. -/
noncomputable def e61x1799 : Entry := ⟨((0,-915,0),(-915,0,0),(0,0,-915)),0,0,0⟩
/-- Rotation entry 1800 in the panel certificates modulo 61. -/
noncomputable def e61x1800 : Entry := ⟨((610,610,-305),(-305,610,610),(610,-305,610)),1,0,0⟩
/-- Rotation entry 1801 in the panel certificates modulo 61. -/
noncomputable def e61x1801 : Entry := ⟨((305,854,-122),(-610,305,610),(610,-122,671)),2,6,0⟩
/-- Rotation entry 1802 in the panel certificates modulo 61. -/
noncomputable def e61x1802 : Entry := ⟨((610,122,-671),(305,-854,122),(-610,-305,-610)),3,6,0⟩
/-- Rotation entry 1803 in the panel certificates modulo 61. -/
noncomputable def e61x1803 : Entry := ⟨((0,549,-732),(-915,0,0),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 1804 in the panel certificates modulo 61. -/
noncomputable def e61x1804 : Entry := ⟨((-165,-720,-540),(-720,435,-360),(540,360,-645)),0,0,2⟩
/-- Rotation entry 1805 in the panel certificates modulo 61. -/
noncomputable def e61x1805 : Entry := ⟨((900,0,165),(0,-915,0),(165,0,-900)),0,0,7⟩
/-- Rotation entry 1806 in the panel certificates modulo 61. -/
noncomputable def e61x1806 : Entry := ⟨((720,-360,-435),(165,-540,720),(-540,-645,-360)),0,0,8⟩
/-- Rotation entry 1807 in the panel certificates modulo 61. -/
noncomputable def e61x1807 : Entry := ⟨((645,-540,-360),(540,165,720),(-360,-720,435)),0,0,21⟩
/-- Rotation entry 1808 in the panel certificates modulo 61. -/
noncomputable def e61x1808 : Entry := ⟨((675,300,-540),(300,540,675),(-540,675,-300)),0,0,32⟩
/-- Rotation entry 1809 in the panel certificates modulo 61. -/
noncomputable def e61x1809 : Entry := ⟨((-315,-780,-360),(-180,-315,840),(840,-360,45)),0,0,44⟩
/-- Rotation entry 1810 in the panel certificates modulo 61. -/
noncomputable def e61x1810 : Entry := ⟨((540,675,300),(300,-540,675),(675,-300,-540)),0,0,49⟩
/-- Rotation entry 1811 in the panel certificates modulo 61. -/
noncomputable def e61x1811 : Entry := ⟨((180,-315,-840),(-840,-360,-45),(-315,780,-360)),0,0,55⟩
/-- Rotation entry 1812 in the panel certificates modulo 61. -/
noncomputable def e61x1812 : Entry := ⟨((-45,-360,-840),(360,-780,315),(840,315,-180)),0,0,59⟩
/-- Rotation entry 1813 in the panel certificates modulo 61. -/
noncomputable def e61x1813 : Entry := ⟨((-360,-315,-780),(-45,-840,360),(840,-180,-315)),0,0,60⟩
/-- Rotation entry 1814 in the panel certificates modulo 61. -/
noncomputable def e61x1814 : Entry := ⟨((360,780,-315),(-840,315,-180),(45,-360,-840)),0,0,62⟩
/-- Rotation entry 1815 in the panel certificates modulo 61. -/
noncomputable def e61x1815 : Entry := ⟨((50,-335,-850),(710,550,-175),(575,-650,290)),3,0,45⟩
/-- Rotation entry 1816 in the panel certificates modulo 61. -/
noncomputable def e61x1816 : Entry := ⟨((915,0,0),(0,-732,-549),(0,549,-732)),0,6,0⟩
/-- Rotation entry 1817 in the panel certificates modulo 61. -/
noncomputable def e61x1817 : Entry := ⟨((122,-610,-671),(-854,-305,122),(305,-610,610)),2,3,0⟩
/-- Rotation entry 1818 in the panel certificates modulo 61. -/
noncomputable def e61x1818 : Entry := ⟨((671,610,122),(122,-305,854),(-610,610,305)),3,3,0⟩
/-- Rotation entry 1819 in the panel certificates modulo 61. -/
noncomputable def e61x1819 : Entry := ⟨((720,360,-435),(540,-645,360),(165,540,720)),0,0,4⟩
/-- Rotation entry 1820 in the panel certificates modulo 61. -/
noncomputable def e61x1820 : Entry := ⟨((900,0,-165),(0,-915,0),(-165,0,-900)),0,0,6⟩
/-- Rotation entry 1821 in the panel certificates modulo 61. -/
noncomputable def e61x1821 : Entry := ⟨((540,645,-360),(-165,540,720),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 1822 in the panel certificates modulo 61. -/
noncomputable def e61x1822 : Entry := ⟨((360,435,-720),(645,360,540),(540,-720,-165)),0,0,26⟩
/-- Rotation entry 1823 in the panel certificates modulo 61. -/
noncomputable def e61x1823 : Entry := ⟨((-45,-840,-360),(840,-180,315),(360,315,-780)),0,0,38⟩
/-- Rotation entry 1824 in the panel certificates modulo 61. -/
noncomputable def e61x1824 : Entry := ⟨((180,840,315),(315,-360,780),(840,-45,-360)),0,0,40⟩
/-- Rotation entry 1825 in the panel certificates modulo 61. -/
noncomputable def e61x1825 : Entry := ⟨((675,540,-300),(540,-300,675),(-300,675,540)),0,0,50⟩
/-- Rotation entry 1826 in the panel certificates modulo 61. -/
noncomputable def e61x1826 : Entry := ⟨((785,-290,370),(230,865,190),(410,70,-815)),4,0,3⟩
/-- Rotation entry 1827 in the panel certificates modulo 61. -/
noncomputable def e61x1827 : Entry := ⟨((770,490,-65),(-385,670,490),(-310,385,-770)),4,0,17⟩
/-- Rotation entry 1828 in the panel certificates modulo 61. -/
noncomputable def e61x1828 : Entry := ⟨((910,95,-10),(-95,890,-190),(-10,190,895)),4,0,23⟩
/-- Rotation entry 1829 in the panel certificates modulo 61. -/
noncomputable def e61x1829 : Entry := ⟨((815,-410,70),(-190,-230,865),(-370,-785,-290)),4,0,27⟩
/-- Rotation entry 1830 in the panel certificates modulo 61. -/
noncomputable def e61x1830 : Entry := ⟨((335,550,-650),(50,-710,-575),(850,-175,290)),4,0,28⟩
/-- Rotation entry 1831 in the panel certificates modulo 61. -/
noncomputable def e61x1831 : Entry := ⟨((410,-230,-785),(-70,865,-290),(815,190,370)),4,0,36⟩
/-- Rotation entry 1832 in the panel certificates modulo 61. -/
noncomputable def e61x1832 : Entry := ⟨((575,-290,-650),(50,850,-335),(-710,-175,-550)),4,0,44⟩
/-- Rotation entry 1833 in the panel certificates modulo 61. -/
noncomputable def e61x1833 : Entry := ⟨((785,-410,-230),(-370,-815,190),(290,70,865)),4,0,45⟩
/-- Rotation entry 1834 in the panel certificates modulo 61. -/
noncomputable def e61x1834 : Entry := ⟨((290,-575,-650),(-175,-710,550),(-850,-50,-335)),4,0,53⟩
/-- Rotation entry 1835 in the panel certificates modulo 61. -/
noncomputable def e61x1835 : Entry := ⟨((230,-785,-410),(190,-370,815),(865,290,-70)),4,0,56⟩
/-- Rotation entry 1836 in the panel certificates modulo 61. -/
noncomputable def e61x1836 : Entry := ⟨((490,410,-655),(-305,-610,-610),(-710,545,-190)),4,0,61⟩
/-- Rotation entry 1837 in the panel certificates modulo 61. -/
noncomputable def e61x1837 : Entry := ⟨((540,-360,-645),(-564,315,-648),(-477,-780,36)),0,3,10⟩
/-- Rotation entry 1838 in the panel certificates modulo 61. -/
noncomputable def e61x1838 : Entry := ⟨((837,-300,-216),(360,540,645),(-84,-675,612)),0,3,14⟩
/-- Rotation entry 1839 in the panel certificates modulo 61. -/
noncomputable def e61x1839 : Entry := ⟨((675,-540,300),(-84,360,837),(612,645,-216)),0,3,47⟩
/-- Rotation entry 1840 in the panel certificates modulo 61. -/
noncomputable def e61x1840 : Entry := ⟨((300,540,-675),(216,645,612),(837,-360,84)),0,3,48⟩
/-- Rotation entry 1841 in the panel certificates modulo 61. -/
noncomputable def e61x1841 : Entry := ⟨((602,670,-161),(-655,490,-410),(-214,385,802)),4,3,52⟩
/-- Rotation entry 1842 in the panel certificates modulo 61. -/
noncomputable def e61x1842 : Entry := ⟨((610,-305,-610),(610,610,305),(305,-610,610)),2,0,0⟩
/-- Rotation entry 1843 in the panel certificates modulo 61. -/
noncomputable def e61x1843 : Entry := ⟨((-732,0,-549),(0,-915,0),(549,0,-732)),0,3,0⟩
/-- Rotation entry 1844 in the panel certificates modulo 61. -/
noncomputable def e61x1844 : Entry := ⟨((305,610,-610),(610,-610,-305),(610,305,610)),3,0,0⟩
/-- Rotation entry 1845 in the panel certificates modulo 61. -/
noncomputable def e61x1845 : Entry := ⟨((732,-549,0),(0,0,915),(549,732,0)),0,1,0⟩
/-- Rotation entry 1846 in the panel certificates modulo 61. -/
noncomputable def e61x1846 : Entry := ⟨((0,915,0),(-732,0,549),(549,0,732)),0,2,0⟩
/-- Rotation entry 1847 in the panel certificates modulo 61. -/
noncomputable def e61x1847 : Entry := ⟨((0,0,-915),(-549,732,0),(732,549,0)),0,4,0⟩
/-- Rotation entry 1848 in the panel certificates modulo 61. -/
noncomputable def e61x1848 : Entry := ⟨((610,-122,-671),(-610,305,-610),(305,854,122)),1,5,0⟩
/-- Rotation entry 1849 in the panel certificates modulo 61. -/
noncomputable def e61x1849 : Entry := ⟨((610,610,305),(-610,671,-122),(305,122,-854)),2,5,0⟩
/-- Rotation entry 1850 in the panel certificates modulo 61. -/
noncomputable def e61x1850 : Entry := ⟨((610,305,-610),(-610,-122,-671),(-305,854,122)),4,5,0⟩
/-- Rotation entry 1851 in the panel certificates modulo 61. -/
noncomputable def e61x1851 : Entry := ⟨((305,610,610),(-122,-610,671),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 1852 in the panel certificates modulo 61. -/
noncomputable def e61x1852 : Entry := ⟨((0,0,-915),(-900,165,0),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 1853 in the panel certificates modulo 61. -/
noncomputable def e61x1853 : Entry := ⟨((165,720,-540),(-540,-360,-645),(-720,435,360)),0,0,3⟩
/-- Rotation entry 1854 in the panel certificates modulo 61. -/
noncomputable def e61x1854 : Entry := ⟨((720,360,-435),(540,-645,360),(-165,-540,-720)),0,0,4⟩
/-- Rotation entry 1855 in the panel certificates modulo 61. -/
noncomputable def e61x1855 : Entry := ⟨((720,540,165),(360,-645,540),(435,-360,-720)),0,0,15⟩
/-- Rotation entry 1856 in the panel certificates modulo 61. -/
noncomputable def e61x1856 : Entry := ⟨((540,720,165),(360,-435,720),(-645,360,540)),0,0,23⟩
/-- Rotation entry 1857 in the panel certificates modulo 61. -/
noncomputable def e61x1857 : Entry := ⟨((-540,165,-720),(-360,720,435),(645,540,-360)),0,0,27⟩
/-- Rotation entry 1858 in the panel certificates modulo 61. -/
noncomputable def e61x1858 : Entry := ⟨((-45,840,360),(-360,315,-780),(840,180,-315)),0,0,35⟩
/-- Rotation entry 1859 in the panel certificates modulo 61. -/
noncomputable def e61x1859 : Entry := ⟨((360,780,315),(-840,315,180),(-45,360,-840)),0,0,36⟩
/-- Rotation entry 1860 in the panel certificates modulo 61. -/
noncomputable def e61x1860 : Entry := ⟨((-360,840,-45),(315,180,840),(780,315,-360)),0,0,53⟩
/-- Rotation entry 1861 in the panel certificates modulo 61. -/
noncomputable def e61x1861 : Entry := ⟨((360,-45,-840),(315,-840,180),(780,360,315)),0,0,57⟩
/-- Rotation entry 1862 in the panel certificates modulo 61. -/
noncomputable def e61x1862 : Entry := ⟨((10,-95,-910),(-895,-190,10),(190,-890,95)),2,0,2⟩
/-- Rotation entry 1863 in the panel certificates modulo 61. -/
noncomputable def e61x1863 : Entry := ⟨((65,770,490),(-770,310,-385),(490,385,-670)),2,0,10⟩
/-- Rotation entry 1864 in the panel certificates modulo 61. -/
noncomputable def e61x1864 : Entry := ⟨((815,410,70),(370,-785,290),(190,-230,-865)),2,0,21⟩
/-- Rotation entry 1865 in the panel certificates modulo 61. -/
noncomputable def e61x1865 : Entry := ⟨((-370,290,-785),(-190,-865,-230),(815,-70,-410)),2,0,26⟩
/-- Rotation entry 1866 in the panel certificates modulo 61. -/
noncomputable def e61x1866 : Entry := ⟨((490,-410,-655),(305,-610,610),(710,545,190)),2,0,38⟩
/-- Rotation entry 1867 in the panel certificates modulo 61. -/
noncomputable def e61x1867 : Entry := ⟨((610,-305,-610),(-545,-710,-190),(-410,490,-655)),2,0,45⟩
/-- Rotation entry 1868 in the panel certificates modulo 61. -/
noncomputable def e61x1868 : Entry := ⟨((785,470,10),(-430,710,385),(-190,335,-830)),2,0,47⟩
/-- Rotation entry 1869 in the panel certificates modulo 61. -/
noncomputable def e61x1869 : Entry := ⟨((230,410,-785),(-190,815,370),(-865,-70,-290)),2,0,52⟩
/-- Rotation entry 1870 in the panel certificates modulo 61. -/
noncomputable def e61x1870 : Entry := ⟨((-385,830,10),(-430,-190,-785),(710,335,-470)),2,0,56⟩
/-- Rotation entry 1871 in the panel certificates modulo 61. -/
noncomputable def e61x1871 : Entry := ⟨((720,-540,165),(27,300,864),(564,675,-252)),0,3,17⟩
/-- Rotation entry 1872 in the panel certificates modulo 61. -/
noncomputable def e61x1872 : Entry := ⟨((837,360,84),(-300,540,675),(216,-645,612)),0,3,33⟩
/-- Rotation entry 1873 in the panel certificates modulo 61. -/
noncomputable def e61x1873 : Entry := ⟨((840,315,180),(-261,840,-252),(-252,180,861)),0,3,37⟩
/-- Rotation entry 1874 in the panel certificates modulo 61. -/
noncomputable def e61x1874 : Entry := ⟨((861,180,252),(-180,-315,840),(252,-840,-261)),0,3,44⟩
/-- Rotation entry 1875 in the panel certificates modulo 61. -/
noncomputable def e61x1875 : Entry := ⟨((648,-645,36),(315,360,780),(564,540,-477)),0,3,51⟩
/-- Rotation entry 1876 in the panel certificates modulo 61. -/
noncomputable def e61x1876 : Entry := ⟨((699,-360,468),(-360,315,780),(468,780,-99)),0,3,61⟩
/-- Rotation entry 1877 in the panel certificates modulo 61. -/
noncomputable def e61x1877 : Entry := ⟨((122,610,-671),(305,610,610),(-854,305,122)),4,3,0⟩
/-- Rotation entry 1878 in the panel certificates modulo 61. -/
noncomputable def e61x1878 : Entry := ⟨((671,-610,-122),(-610,-610,-305),(122,305,-854)),2,2,0⟩
/-- Rotation entry 1879 in the panel certificates modulo 61. -/
noncomputable def e61x1879 : Entry := ⟨((671,610,-122),(-122,305,854),(-610,610,-305)),4,2,0⟩
/-- Rotation entry 1880 in the panel certificates modulo 61. -/
noncomputable def e61x1880 : Entry := ⟨((165,900,0),(900,-165,0),(0,0,-915)),0,0,1⟩
/-- Rotation entry 1881 in the panel certificates modulo 61. -/
noncomputable def e61x1881 : Entry := ⟨((-165,720,-540),(-540,360,645),(-720,-435,-360)),0,0,10⟩
/-- Rotation entry 1882 in the panel certificates modulo 61. -/
noncomputable def e61x1882 : Entry := ⟨((-540,720,-165),(360,435,720),(645,360,-540)),0,0,25⟩
/-- Rotation entry 1883 in the panel certificates modulo 61. -/
noncomputable def e61x1883 : Entry := ⟨((815,-70,-410),(190,865,230),(370,-290,785)),2,0,26⟩
/-- Rotation entry 1884 in the panel certificates modulo 61. -/
noncomputable def e61x1884 : Entry := ⟨((410,785,-230),(-815,370,-190),(70,-290,-865)),2,0,35⟩
/-- Rotation entry 1885 in the panel certificates modulo 61. -/
noncomputable def e61x1885 : Entry := ⟨((785,470,10),(430,-710,-385),(-190,335,-830)),2,0,47⟩
/-- Rotation entry 1886 in the panel certificates modulo 61. -/
noncomputable def e61x1886 : Entry := ⟨((335,-190,-830),(710,-430,385),(-470,-785,-10)),2,0,48⟩
/-- Rotation entry 1887 in the panel certificates modulo 61. -/
noncomputable def e61x1887 : Entry := ⟨((865,230,190),(-290,785,370),(70,410,-815)),3,0,14⟩
/-- Rotation entry 1888 in the panel certificates modulo 61. -/
noncomputable def e61x1888 : Entry := ⟨((10,470,-785),(-385,-710,-430),(830,-335,-190)),3,0,33⟩
/-- Rotation entry 1889 in the panel certificates modulo 61. -/
noncomputable def e61x1889 : Entry := ⟨((305,610,-610),(-710,545,190),(-490,-410,-655)),3,0,35⟩
/-- Rotation entry 1890 in the panel certificates modulo 61. -/
noncomputable def e61x1890 : Entry := ⟨((550,-175,-710),(650,-290,575),(335,850,50)),3,0,37⟩
/-- Rotation entry 1891 in the panel certificates modulo 61. -/
noncomputable def e61x1891 : Entry := ⟨((815,370,-190),(410,-785,230),(-70,-290,-865)),3,0,38⟩
/-- Rotation entry 1892 in the panel certificates modulo 61. -/
noncomputable def e61x1892 : Entry := ⟨((710,550,-175),(575,-650,290),(-50,335,850)),3,0,45⟩
/-- Rotation entry 1893 in the panel certificates modulo 61. -/
noncomputable def e61x1893 : Entry := ⟨((190,545,-710),(655,410,490),(610,-610,-305)),3,0,56⟩
/-- Rotation entry 1894 in the panel certificates modulo 61. -/
noncomputable def e61x1894 : Entry := ⟨((-540,-165,-720),(99,-900,132),(732,0,-549)),0,2,21⟩
/-- Rotation entry 1895 in the panel certificates modulo 61. -/
noncomputable def e61x1895 : Entry := ⟨((360,435,-720),(192,720,531),(-819,360,-192)),0,2,26⟩
/-- Rotation entry 1896 in the panel certificates modulo 61. -/
noncomputable def e61x1896 : Entry := ⟨((840,-360,45),(144,435,792),(333,720,-456)),0,2,44⟩
/-- Rotation entry 1897 in the panel certificates modulo 61. -/
noncomputable def e61x1897 : Entry := ⟨((252,-165,-864),(-675,540,-300),(564,720,27)),0,2,47⟩
/-- Rotation entry 1898 in the panel certificates modulo 61. -/
noncomputable def e61x1898 : Entry := ⟨((483,-180,-756),(180,-840,315),(756,315,408)),0,2,51⟩
/-- Rotation entry 1899 in the panel certificates modulo 61. -/
noncomputable def e61x1899 : Entry := ⟨((-45,840,-360),(216,360,813),(888,-45,-216)),0,2,61⟩
/-- Rotation entry 1900 in the panel certificates modulo 61. -/
noncomputable def e61x1900 : Entry := ⟨((-27,-300,-864),(-564,-675,252),(-720,540,-165)),0,3,17⟩
/-- Rotation entry 1901 in the panel certificates modulo 61. -/
noncomputable def e61x1901 : Entry := ⟨((-385,-310,-770),(-794,385,242),(242,770,-431)),2,3,23⟩
/-- Rotation entry 1902 in the panel certificates modulo 61. -/
noncomputable def e61x1902 : Entry := ⟨((577,650,286),(-650,335,550),(-286,550,-673)),3,2,17⟩
/-- Rotation entry 1903 in the panel certificates modulo 61. -/
noncomputable def e61x1903 : Entry := ⟨((190,890,95),(-895,190,10),(10,95,-910)),4,0,10⟩
/-- Rotation entry 1904 in the panel certificates modulo 61. -/
noncomputable def e61x1904 : Entry := ⟨((490,770,65),(-670,385,490),(385,-310,770)),4,0,25⟩
/-- Rotation entry 1905 in the panel certificates modulo 61. -/
noncomputable def e61x1905 : Entry := ⟨((575,-650,-290),(-710,-550,-175),(-50,335,-850)),4,0,51⟩
/-- Rotation entry 1906 in the panel certificates modulo 61. -/
noncomputable def e61x1906 : Entry := ⟨((175,710,-550),(290,-575,-650),(850,50,335)),4,0,53⟩
/-- Rotation entry 1907 in the panel certificates modulo 61. -/
noncomputable def e61x1907 : Entry := ⟨((-216,300,-837),(612,675,84),(645,-540,-360)),0,3,21⟩
/-- Rotation entry 1908 in the panel certificates modulo 61. -/
noncomputable def e61x1908 : Entry := ⟨((550,710,-175),(-319,430,742),(658,-385,506)),4,3,38⟩
/-- Rotation entry 1909 in the panel certificates modulo 61. -/
noncomputable def e61x1909 : Entry := ⟨((0,0,-915),(915,0,0),(0,915,0)),0,0,0⟩
/-- Rotation entry 1910 in the panel certificates modulo 61. -/
noncomputable def e61x1910 : Entry := ⟨((0,732,-549),(0,549,732),(-915,0,0)),0,5,0⟩
/-- Rotation entry 1911 in the panel certificates modulo 61. -/
noncomputable def e61x1911 : Entry := ⟨((-720,435,-360),(-165,-720,-540),(540,360,-645)),0,0,2⟩
/-- Rotation entry 1912 in the panel certificates modulo 61. -/
noncomputable def e61x1912 : Entry := ⟨((-360,645,-540),(435,-360,-720),(720,540,165)),0,0,15⟩
/-- Rotation entry 1913 in the panel certificates modulo 61. -/
noncomputable def e61x1913 : Entry := ⟨((435,360,-720),(720,-540,165),(-360,-645,-540)),0,0,17⟩
/-- Rotation entry 1914 in the panel certificates modulo 61. -/
noncomputable def e61x1914 : Entry := ⟨((-645,540,-360),(360,720,435),(540,165,-720)),0,0,22⟩
/-- Rotation entry 1915 in the panel certificates modulo 61. -/
noncomputable def e61x1915 : Entry := ⟨((-300,675,-540),(-675,-540,-300),(-540,300,675)),0,0,31⟩
/-- Rotation entry 1916 in the panel certificates modulo 61. -/
noncomputable def e61x1916 : Entry := ⟨((45,360,-840),(360,-780,-315),(-840,-315,-180)),0,0,37⟩
/-- Rotation entry 1917 in the panel certificates modulo 61. -/
noncomputable def e61x1917 : Entry := ⟨((-180,840,315),(-840,-45,-360),(315,360,-780)),0,0,45⟩
/-- Rotation entry 1918 in the panel certificates modulo 61. -/
noncomputable def e61x1918 : Entry := ⟨((360,45,-840),(780,-360,315),(315,840,180)),0,0,46⟩
/-- Rotation entry 1919 in the panel certificates modulo 61. -/
noncomputable def e61x1919 : Entry := ⟨((540,300,-675),(675,-540,300),(-300,-675,-540)),0,0,47⟩
/-- Rotation entry 1920 in the panel certificates modulo 61. -/
noncomputable def e61x1920 : Entry := ⟨((360,-315,-780),(840,180,315),(-45,840,-360)),0,0,61⟩
/-- Rotation entry 1921 in the panel certificates modulo 61. -/
noncomputable def e61x1921 : Entry := ⟨((650,335,550),(290,-850,175),(575,50,-710)),2,0,16⟩
/-- Rotation entry 1922 in the panel certificates modulo 61. -/
noncomputable def e61x1922 : Entry := ⟨((360,540,645),(-837,300,216),(84,675,-612)),0,3,14⟩
/-- Rotation entry 1923 in the panel certificates modulo 61. -/
noncomputable def e61x1923 : Entry := ⟨((610,671,-122),(-610,610,305),(-305,122,-854)),3,5,0⟩
/-- Rotation entry 1924 in the panel certificates modulo 61. -/
noncomputable def e61x1924 : Entry := ⟨((0,0,-915),(-900,-165,0),(165,-900,0)),0,0,12⟩
/-- Rotation entry 1925 in the panel certificates modulo 61. -/
noncomputable def e61x1925 : Entry := ⟨((540,165,720),(645,-540,-360),(360,720,-435)),0,0,21⟩
/-- Rotation entry 1926 in the panel certificates modulo 61. -/
noncomputable def e61x1926 : Entry := ⟨((-540,675,-300),(300,540,675),(675,300,-540)),0,0,32⟩
/-- Rotation entry 1927 in the panel certificates modulo 61. -/
noncomputable def e61x1927 : Entry := ⟨((840,315,180),(360,-780,-315),(-45,-360,840)),0,0,37⟩
/-- Rotation entry 1928 in the panel certificates modulo 61. -/
noncomputable def e61x1928 : Entry := ⟨((-95,910,-10),(890,95,190),(190,10,-895)),2,0,18⟩
/-- Rotation entry 1929 in the panel certificates modulo 61. -/
noncomputable def e61x1929 : Entry := ⟨((-70,410,-815),(290,785,370),(865,-230,-190)),2,0,19⟩
/-- Rotation entry 1930 in the panel certificates modulo 61. -/
noncomputable def e61x1930 : Entry := ⟨((470,785,10),(710,-430,385),(-335,190,830)),2,0,48⟩
/-- Rotation entry 1931 in the panel certificates modulo 61. -/
noncomputable def e61x1931 : Entry := ⟨((-915,0,0),(0,-915,0),(0,0,915)),0,0,0⟩
/-- Rotation entry 1932 in the panel certificates modulo 61. -/
noncomputable def e61x1932 : Entry := ⟨((305,-610,-610),(610,610,-305),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 1933 in the panel certificates modulo 61. -/
noncomputable def e61x1933 : Entry := ⟨((-610,305,610),(305,-610,610),(-610,-610,-305)),2,0,0⟩
/-- Rotation entry 1934 in the panel certificates modulo 61. -/
noncomputable def e61x1934 : Entry := ⟨((-610,610,-305),(-610,-305,610),(-305,-610,-610)),4,0,0⟩
/-- Rotation entry 1935 in the panel certificates modulo 61. -/
noncomputable def e61x1935 : Entry := ⟨((-732,0,549),(0,915,0),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 1936 in the panel certificates modulo 61. -/
noncomputable def e61x1936 : Entry := ⟨((-549,732,0),(0,0,-915),(-732,-549,0)),0,4,0⟩
/-- Rotation entry 1937 in the panel certificates modulo 61. -/
noncomputable def e61x1937 : Entry := ⟨((-915,0,0),(0,549,-732),(0,732,549)),0,6,0⟩
/-- Rotation entry 1938 in the panel certificates modulo 61. -/
noncomputable def e61x1938 : Entry := ⟨((-122,305,-854),(610,-610,-305),(-671,-610,-122)),3,3,0⟩
/-- Rotation entry 1939 in the panel certificates modulo 61. -/
noncomputable def e61x1939 : Entry := ⟨((-900,165,0),(0,0,-915),(165,900,0)),0,0,1⟩
/-- Rotation entry 1940 in the panel certificates modulo 61. -/
noncomputable def e61x1940 : Entry := ⟨((-540,-360,-645),(165,720,-540),(720,-435,-360)),0,0,3⟩
/-- Rotation entry 1941 in the panel certificates modulo 61. -/
noncomputable def e61x1941 : Entry := ⟨((-540,645,360),(165,540,-720),(-720,-360,-435)),0,0,5⟩
/-- Rotation entry 1942 in the panel certificates modulo 61. -/
noncomputable def e61x1942 : Entry := ⟨((0,-915,0),(900,0,-165),(165,0,900)),0,0,6⟩
/-- Rotation entry 1943 in the panel certificates modulo 61. -/
noncomputable def e61x1943 : Entry := ⟨((0,-915,0),(900,0,165),(-165,0,900)),0,0,7⟩
/-- Rotation entry 1944 in the panel certificates modulo 61. -/
noncomputable def e61x1944 : Entry := ⟨((-720,360,435),(540,645,360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 1945 in the panel certificates modulo 61. -/
noncomputable def e61x1945 : Entry := ⟨((-540,360,-645),(720,435,-360),(165,-720,-540)),0,0,11⟩
/-- Rotation entry 1946 in the panel certificates modulo 61. -/
noncomputable def e61x1946 : Entry := ⟨((-720,-165,-540),(-435,720,360),(-360,-540,645)),0,0,13⟩
/-- Rotation entry 1947 in the panel certificates modulo 61. -/
noncomputable def e61x1947 : Entry := ⟨((-720,-165,540),(435,-720,360),(360,540,645)),0,0,14⟩
/-- Rotation entry 1948 in the panel certificates modulo 61. -/
noncomputable def e61x1948 : Entry := ⟨((-720,-540,165),(360,-645,-540),(-435,360,-720)),0,0,16⟩
/-- Rotation entry 1949 in the panel certificates modulo 61. -/
noncomputable def e61x1949 : Entry := ⟨((-360,-645,-540),(-435,-360,720),(720,-540,165)),0,0,17⟩
/-- Rotation entry 1950 in the panel certificates modulo 61. -/
noncomputable def e61x1950 : Entry := ⟨((-435,-360,-720),(720,-540,-165),(360,645,-540)),0,0,18⟩
/-- Rotation entry 1951 in the panel certificates modulo 61. -/
noncomputable def e61x1951 : Entry := ⟨((-360,-720,435),(540,165,720),(645,-540,-360)),0,0,21⟩
/-- Rotation entry 1952 in the panel certificates modulo 61. -/
noncomputable def e61x1952 : Entry := ⟨((-540,-720,-165),(360,-435,720),(-645,360,540)),0,0,23⟩
/-- Rotation entry 1953 in the panel certificates modulo 61. -/
noncomputable def e61x1953 : Entry := ⟨((-645,360,-540),(540,720,-165),(360,-435,-720)),0,0,24⟩
/-- Rotation entry 1954 in the panel certificates modulo 61. -/
noncomputable def e61x1954 : Entry := ⟨((-645,-360,540),(540,-720,165),(-360,-435,-720)),0,0,25⟩
/-- Rotation entry 1955 in the panel certificates modulo 61. -/
noncomputable def e61x1955 : Entry := ⟨((-645,-540,360),(-360,720,435),(540,-165,720)),0,0,27⟩
/-- Rotation entry 1956 in the panel certificates modulo 61. -/
noncomputable def e61x1956 : Entry := ⟨((-915,0,0),(0,900,-165),(0,-165,-900)),0,0,29⟩
/-- Rotation entry 1957 in the panel certificates modulo 61. -/
noncomputable def e61x1957 : Entry := ⟨((-915,0,0),(0,900,165),(0,165,-900)),0,0,30⟩
/-- Rotation entry 1958 in the panel certificates modulo 61. -/
noncomputable def e61x1958 : Entry := ⟨((-675,-540,-300),(-300,675,-540),(540,-300,-675)),0,0,31⟩
/-- Rotation entry 1959 in the panel certificates modulo 61. -/
noncomputable def e61x1959 : Entry := ⟨((-540,-675,300),(675,-300,540),(-300,540,675)),0,0,33⟩
/-- Rotation entry 1960 in the panel certificates modulo 61. -/
noncomputable def e61x1960 : Entry := ⟨((-300,-675,540),(540,300,675),(675,-540,-300)),0,0,34⟩
/-- Rotation entry 1961 in the panel certificates modulo 61. -/
noncomputable def e61x1961 : Entry := ⟨((-360,315,-780),(-45,840,360),(-840,-180,315)),0,0,35⟩
/-- Rotation entry 1962 in the panel certificates modulo 61. -/
noncomputable def e61x1962 : Entry := ⟨((-840,315,180),(45,-360,840),(360,780,315)),0,0,36⟩
/-- Rotation entry 1963 in the panel certificates modulo 61. -/
noncomputable def e61x1963 : Entry := ⟨((-360,45,-840),(315,-840,-180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 1964 in the panel certificates modulo 61. -/
noncomputable def e61x1964 : Entry := ⟨((-840,-360,45),(315,-780,-360),(180,-315,840)),0,0,41⟩
/-- Rotation entry 1965 in the panel certificates modulo 61. -/
noncomputable def e61x1965 : Entry := ⟨((-315,180,-840),(360,840,45),(-780,315,360)),0,0,42⟩
/-- Rotation entry 1966 in the panel certificates modulo 61. -/
noncomputable def e61x1966 : Entry := ⟨((-315,-180,840),(-360,840,45),(-780,-315,-360)),0,0,43⟩
/-- Rotation entry 1967 in the panel certificates modulo 61. -/
noncomputable def e61x1967 : Entry := ⟨((-315,-360,780),(-180,840,315),(-840,-45,-360)),0,0,45⟩
/-- Rotation entry 1968 in the panel certificates modulo 61. -/
noncomputable def e61x1968 : Entry := ⟨((-780,360,-315),(360,45,-840),(-315,-840,-180)),0,0,46⟩
/-- Rotation entry 1969 in the panel certificates modulo 61. -/
noncomputable def e61x1969 : Entry := ⟨((-675,-300,-540),(-540,675,300),(300,540,-675)),0,0,48⟩
/-- Rotation entry 1970 in the panel certificates modulo 61. -/
noncomputable def e61x1970 : Entry := ⟨((-675,300,540),(540,675,300),(300,-540,675)),0,0,49⟩
/-- Rotation entry 1971 in the panel certificates modulo 61. -/
noncomputable def e61x1971 : Entry := ⟨((-540,300,-675),(675,540,-300),(300,-675,-540)),0,0,50⟩
/-- Rotation entry 1972 in the panel certificates modulo 61. -/
noncomputable def e61x1972 : Entry := ⟨((-315,-360,-780),(180,-840,315),(-840,-45,360)),0,0,51⟩
/-- Rotation entry 1973 in the panel certificates modulo 61. -/
noncomputable def e61x1973 : Entry := ⟨((-315,-840,180),(360,45,840),(780,-360,-315)),0,0,52⟩
/-- Rotation entry 1974 in the panel certificates modulo 61. -/
noncomputable def e61x1974 : Entry := ⟨((-315,-180,-840),(780,315,-360),(-360,840,-45)),0,0,53⟩
/-- Rotation entry 1975 in the panel certificates modulo 61. -/
noncomputable def e61x1975 : Entry := ⟨((-180,-315,-840),(315,780,-360),(-840,360,45)),0,0,54⟩
/-- Rotation entry 1976 in the panel certificates modulo 61. -/
noncomputable def e61x1976 : Entry := ⟨((-360,-840,45),(-315,180,840),(-780,315,-360)),0,0,56⟩
/-- Rotation entry 1977 in the panel certificates modulo 61. -/
noncomputable def e61x1977 : Entry := ⟨((315,-840,180),(360,-45,-840),(-780,-360,-315)),0,0,57⟩
/-- Rotation entry 1978 in the panel certificates modulo 61. -/
noncomputable def e61x1978 : Entry := ⟨((-840,45,-360),(315,-360,-780),(-180,-840,315)),0,0,58⟩
/-- Rotation entry 1979 in the panel certificates modulo 61. -/
noncomputable def e61x1979 : Entry := ⟨((-360,-315,-780),(840,-180,-315),(-45,-840,360)),0,0,60⟩
/-- Rotation entry 1980 in the panel certificates modulo 61. -/
noncomputable def e61x1980 : Entry := ⟨((45,-840,360),(-360,315,780),(-840,-180,-315)),0,0,61⟩
/-- Rotation entry 1981 in the panel certificates modulo 61. -/
noncomputable def e61x1981 : Entry := ⟨((-840,315,-180),(360,780,-315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 1982 in the panel certificates modulo 61. -/
noncomputable def e61x1982 : Entry := ⟨((-895,10,-190),(-190,-95,890),(-10,910,95)),3,0,4⟩
/-- Rotation entry 1983 in the panel certificates modulo 61. -/
noncomputable def e61x1983 : Entry := ⟨((-230,-190,865),(-410,815,70),(-785,-370,-290)),3,0,9⟩
/-- Rotation entry 1984 in the panel certificates modulo 61. -/
noncomputable def e61x1984 : Entry := ⟨((-650,-550,-335),(575,-710,50),(-290,-175,850)),3,0,19⟩
/-- Rotation entry 1985 in the panel certificates modulo 61. -/
noncomputable def e61x1985 : Entry := ⟨((-890,-190,-95),(-95,-10,910),(190,-895,10)),3,0,20⟩
/-- Rotation entry 1986 in the panel certificates modulo 61. -/
noncomputable def e61x1986 : Entry := ⟨((-490,-770,65),(-385,310,770),(-670,385,-490)),3,0,26⟩
/-- Rotation entry 1987 in the panel certificates modulo 61. -/
noncomputable def e61x1987 : Entry := ⟨((-370,-785,290),(-190,-230,-865),(-815,410,70)),3,0,28⟩
/-- Rotation entry 1988 in the panel certificates modulo 61. -/
noncomputable def e61x1988 : Entry := ⟨((-430,385,710),(190,830,-335),(-785,-10,-470)),3,0,32⟩
/-- Rotation entry 1989 in the panel certificates modulo 61. -/
noncomputable def e61x1989 : Entry := ⟨((-545,710,190),(-410,-490,655),(-610,-305,-610)),3,0,40⟩
/-- Rotation entry 1990 in the panel certificates modulo 61. -/
noncomputable def e61x1990 : Entry := ⟨((-410,-655,490),(610,-610,-305),(-545,-190,-710)),3,0,55⟩
/-- Rotation entry 1991 in the panel certificates modulo 61. -/
noncomputable def e61x1991 : Entry := ⟨((-305,-610,610),(710,190,545),(-490,655,410)),3,0,59⟩
/-- Rotation entry 1992 in the panel certificates modulo 61. -/
noncomputable def e61x1992 : Entry := ⟨((-864,-27,300),(252,-564,675),(165,720,540)),0,1,2⟩
/-- Rotation entry 1993 in the panel certificates modulo 61. -/
noncomputable def e61x1993 : Entry := ⟨((-819,408,0),(0,0,915),(-408,-819,0)),0,1,12⟩
/-- Rotation entry 1994 in the panel certificates modulo 61. -/
noncomputable def e61x1994 : Entry := ⟨((-720,-132,549),(540,99,732),(-165,900,0)),0,5,12⟩
/-- Rotation entry 1995 in the panel certificates modulo 61. -/
noncomputable def e61x1995 : Entry := ⟨((165,-864,-252),(540,300,-675),(-720,27,-564)),0,5,47⟩
/-- Rotation entry 1996 in the panel certificates modulo 61. -/
noncomputable def e61x1996 : Entry := ⟨((-549,0,732),(732,0,549),(0,915,0)),0,3,0⟩
/-- Rotation entry 1997 in the panel certificates modulo 61. -/
noncomputable def e61x1997 : Entry := ⟨((-122,-671,610),(854,122,305),(-305,610,610)),1,1,0⟩
/-- Rotation entry 1998 in the panel certificates modulo 61. -/
noncomputable def e61x1998 : Entry := ⟨((-305,-854,-122),(610,-305,610),(610,-122,-671)),1,5,0⟩
/-- Rotation entry 1999 in the panel certificates modulo 61. -/
noncomputable def e61x1999 : Entry := ⟨((122,-854,305),(610,305,610),(-671,122,610)),3,1,0⟩
/-- Rotation entry 2000 in the panel certificates modulo 61. -/
noncomputable def e61x2000 : Entry := ⟨((-610,610,305),(610,671,-122),(305,-122,854)),3,5,0⟩
/-- Rotation entry 2001 in the panel certificates modulo 61. -/
noncomputable def e61x2001 : Entry := ⟨((-165,-720,-540),(-720,435,-360),(-540,-360,645)),0,0,2⟩
/-- Rotation entry 2002 in the panel certificates modulo 61. -/
noncomputable def e61x2002 : Entry := ⟨((-900,-165,0),(0,0,-915),(-165,900,0)),0,0,12⟩
/-- Rotation entry 2003 in the panel certificates modulo 61. -/
noncomputable def e61x2003 : Entry := ⟨((-435,-720,360),(-360,540,645),(720,-165,540)),0,0,19⟩
/-- Rotation entry 2004 in the panel certificates modulo 61. -/
noncomputable def e61x2004 : Entry := ⟨((-360,-435,720),(645,360,540),(540,-720,-165)),0,0,26⟩
/-- Rotation entry 2005 in the panel certificates modulo 61. -/
noncomputable def e61x2005 : Entry := ⟨((-540,165,720),(645,540,360),(-360,720,-435)),0,0,28⟩
/-- Rotation entry 2006 in the panel certificates modulo 61. -/
noncomputable def e61x2006 : Entry := ⟨((-300,-675,540),(675,-540,-300),(540,300,675)),0,0,34⟩
/-- Rotation entry 2007 in the panel certificates modulo 61. -/
noncomputable def e61x2007 : Entry := ⟨((-840,-360,-45),(180,-315,-840),(315,-780,360)),0,0,55⟩
/-- Rotation entry 2008 in the panel certificates modulo 61. -/
noncomputable def e61x2008 : Entry := ⟨((-45,-840,360),(-360,-315,-780),(-840,180,315)),0,0,60⟩
/-- Rotation entry 2009 in the panel certificates modulo 61. -/
noncomputable def e61x2009 : Entry := ⟨((-490,-670,-385),(65,-490,770),(770,-385,-310)),1,0,9⟩
/-- Rotation entry 2010 in the panel certificates modulo 61. -/
noncomputable def e61x2010 : Entry := ⟨((-575,-50,-710),(650,335,-550),(-290,850,175)),1,0,15⟩
/-- Rotation entry 2011 in the panel certificates modulo 61. -/
noncomputable def e61x2011 : Entry := ⟨((-890,-95,190),(190,10,895),(-95,910,10)),1,0,17⟩
/-- Rotation entry 2012 in the panel certificates modulo 61. -/
noncomputable def e61x2012 : Entry := ⟨((-710,430,385),(470,785,-10),(-335,190,-830)),1,0,32⟩
/-- Rotation entry 2013 in the panel certificates modulo 61. -/
noncomputable def e61x2013 : Entry := ⟨((-290,70,865),(370,-815,190),(-785,-410,-230)),1,0,40⟩
/-- Rotation entry 2014 in the panel certificates modulo 61. -/
noncomputable def e61x2014 : Entry := ⟨((-710,385,430),(-470,10,-785),(-335,-830,190)),1,0,47⟩
/-- Rotation entry 2015 in the panel certificates modulo 61. -/
noncomputable def e61x2015 : Entry := ⟨((-470,-710,-335),(785,-430,-190),(10,385,-830)),1,0,59⟩
/-- Rotation entry 2016 in the panel certificates modulo 61. -/
noncomputable def e61x2016 : Entry := ⟨((-650,335,550),(-575,50,-710),(-290,-850,175)),3,0,17⟩
/-- Rotation entry 2017 in the panel certificates modulo 61. -/
noncomputable def e61x2017 : Entry := ⟨((192,-819,-360),(-531,192,-720),(-720,-360,435)),0,1,4⟩
/-- Rotation entry 2018 in the panel certificates modulo 61. -/
noncomputable def e61x2018 : Entry := ⟨((-315,-648,-564),(780,36,-477),(360,-645,540)),0,5,15⟩
/-- Rotation entry 2019 in the panel certificates modulo 61. -/
noncomputable def e61x2019 : Entry := ⟨((-720,435,-360),(-165,-720,-540),(-540,-360,645)),0,0,2⟩
/-- Rotation entry 2020 in the panel certificates modulo 61. -/
noncomputable def e61x2020 : Entry := ⟨((-900,0,165),(165,0,900),(0,-915,0)),0,0,6⟩
/-- Rotation entry 2021 in the panel certificates modulo 61. -/
noncomputable def e61x2021 : Entry := ⟨((-900,0,-165),(-165,0,900),(0,-915,0)),0,0,7⟩
/-- Rotation entry 2022 in the panel certificates modulo 61. -/
noncomputable def e61x2022 : Entry := ⟨((-435,-360,720),(-360,-645,-540),(-720,540,-165)),0,0,17⟩
/-- Rotation entry 2023 in the panel certificates modulo 61. -/
noncomputable def e61x2023 : Entry := ⟨((-540,165,720),(645,540,360),(360,-720,435)),0,0,28⟩
/-- Rotation entry 2024 in the panel certificates modulo 61. -/
noncomputable def e61x2024 : Entry := ⟨((-675,300,-540),(300,-540,-675),(540,675,-300)),0,0,33⟩
/-- Rotation entry 2025 in the panel certificates modulo 61. -/
noncomputable def e61x2025 : Entry := ⟨((-540,-300,675),(-300,-675,-540),(-675,540,-300)),0,0,47⟩
/-- Rotation entry 2026 in the panel certificates modulo 61. -/
noncomputable def e61x2026 : Entry := ⟨((-65,490,-770),(770,-385,-310),(-490,-670,-385)),1,0,9⟩
/-- Rotation entry 2027 in the panel certificates modulo 61. -/
noncomputable def e61x2027 : Entry := ⟨((-385,-490,-670),(310,-770,385),(-770,-65,490)),1,0,19⟩
/-- Rotation entry 2028 in the panel certificates modulo 61. -/
noncomputable def e61x2028 : Entry := ⟨((-10,-190,-895),(95,890,-190),(-910,95,-10)),1,0,26⟩
/-- Rotation entry 2029 in the panel certificates modulo 61. -/
noncomputable def e61x2029 : Entry := ⟨((-470,-785,10),(-335,190,-830),(-710,430,385)),1,0,32⟩
/-- Rotation entry 2030 in the panel certificates modulo 61. -/
noncomputable def e61x2030 : Entry := ⟨((-385,310,770),(670,-385,490),(-490,-770,65)),3,0,26⟩
/-- Rotation entry 2031 in the panel certificates modulo 61. -/
noncomputable def e61x2031 : Entry := ⟨((-830,-385,10),(335,-710,470),(190,-430,-785)),3,0,44⟩
/-- Rotation entry 2032 in the panel certificates modulo 61. -/
noncomputable def e61x2032 : Entry := ⟨((-720,-360,435),(531,-192,720),(-192,819,360)),0,1,4⟩
/-- Rotation entry 2033 in the panel certificates modulo 61. -/
noncomputable def e61x2033 : Entry := ⟨((-720,165,540),(-27,864,-300),(-564,-252,-675)),0,1,20⟩
/-- Rotation entry 2034 in the panel certificates modulo 61. -/
noncomputable def e61x2034 : Entry := ⟨((180,-315,840),(315,-780,-360),(-840,-360,45)),0,0,41⟩
/-- Rotation entry 2035 in the panel certificates modulo 61. -/
noncomputable def e61x2035 : Entry := ⟨((-180,-315,840),(-315,-780,-360),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 2036 in the panel certificates modulo 61. -/
noncomputable def e61x2036 : Entry := ⟨((360,-780,315),(45,360,840),(-840,-315,180)),0,0,59⟩
/-- Rotation entry 2037 in the panel certificates modulo 61. -/
noncomputable def e61x2037 : Entry := ⟨((0,-549,-732),(165,-720,540),(-900,-132,99)),0,5,10⟩
/-- Rotation entry 2038 in the panel certificates modulo 61. -/
noncomputable def e61x2038 : Entry := ⟨((-671,610,-122),(-122,-305,-854),(-610,-610,305)),1,3,0⟩
/-- Rotation entry 2039 in the panel certificates modulo 61. -/
noncomputable def e61x2039 : Entry := ⟨((-671,122,-610),(610,305,-610),(-122,854,305)),4,1,0⟩
/-- Rotation entry 2040 in the panel certificates modulo 61. -/
noncomputable def e61x2040 : Entry := ⟨((-122,-610,671),(305,610,610),(-854,305,122)),4,3,0⟩
/-- Rotation entry 2041 in the panel certificates modulo 61. -/
noncomputable def e61x2041 : Entry := ⟨((-610,-122,-671),(610,305,-610),(305,-854,-122)),4,5,0⟩
/-- Rotation entry 2042 in the panel certificates modulo 61. -/
noncomputable def e61x2042 : Entry := ⟨((-360,-720,-435),(540,165,-720),(-645,540,-360)),0,0,22⟩
/-- Rotation entry 2043 in the panel certificates modulo 61. -/
noncomputable def e61x2043 : Entry := ⟨((-840,315,180),(360,780,315),(45,-360,840)),0,0,36⟩
/-- Rotation entry 2044 in the panel certificates modulo 61. -/
noncomputable def e61x2044 : Entry := ⟨((-70,-815,410),(-290,-370,-785),(-865,190,230)),3,0,16⟩
/-- Rotation entry 2045 in the panel certificates modulo 61. -/
noncomputable def e61x2045 : Entry := ⟨((-190,-230,-865),(815,-410,-70),(-370,-785,290)),3,0,28⟩
/-- Rotation entry 2046 in the panel certificates modulo 61. -/
noncomputable def e61x2046 : Entry := ⟨((-610,-305,-610),(410,490,-655),(545,-710,-190)),3,0,40⟩
/-- Rotation entry 2047 in the panel certificates modulo 61. -/
noncomputable def e61x2047 : Entry := ⟨((-290,-865,70),(785,-230,410),(370,-190,-815)),3,0,41⟩
/-- Rotation entry 2048 in the panel certificates modulo 61. -/
noncomputable def e61x2048 : Entry := ⟨((-435,-720,-360),(360,192,-819),(-720,531,-192)),0,5,20⟩
/-- Rotation entry 2049 in the panel certificates modulo 61. -/
noncomputable def e61x2049 : Entry := ⟨((610,-610,-305),(305,610,-610),(-610,-305,-610)),3,0,0⟩
/-- Rotation entry 2050 in the panel certificates modulo 61. -/
noncomputable def e61x2050 : Entry := ⟨((-305,-610,-610),(122,-671,610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 2051 in the panel certificates modulo 61. -/
noncomputable def e61x2051 : Entry := ⟨((-165,-252,864),(720,-564,-27),(-540,-675,-300)),0,5,49⟩
/-- Rotation entry 2052 in the panel certificates modulo 61. -/
noncomputable def e61x2052 : Entry := ⟨((-70,-161,-898),(-865,298,14),(-290,-850,175)),3,5,17⟩
/-- Rotation entry 2053 in the panel certificates modulo 61. -/
noncomputable def e61x2053 : Entry := ⟨((-315,360,-780),(840,-45,-360),(180,840,315)),0,0,40⟩
/-- Rotation entry 2054 in the panel certificates modulo 61. -/
noncomputable def e61x2054 : Entry := ⟨((-300,-675,-540),(-540,-300,675),(675,-540,300)),0,0,47⟩
/-- Rotation entry 2055 in the panel certificates modulo 61. -/
noncomputable def e61x2055 : Entry := ⟨((-470,785,10),(335,190,830),(-710,-430,385)),3,0,49⟩
/-- Rotation entry 2056 in the panel certificates modulo 61. -/
noncomputable def e61x2056 : Entry := ⟨((-610,-305,610),(-610,610,-305),(305,610,610)),4,0,0⟩
/-- Rotation entry 2057 in the panel certificates modulo 61. -/
noncomputable def e61x2057 : Entry := ⟨((0,0,915),(732,-549,0),(-549,-732,0)),0,1,0⟩
/-- Rotation entry 2058 in the panel certificates modulo 61. -/
noncomputable def e61x2058 : Entry := ⟨((122,-854,305),(610,305,610),(671,-122,-610)),3,1,0⟩
/-- Rotation entry 2059 in the panel certificates modulo 61. -/
noncomputable def e61x2059 : Entry := ⟨((305,-122,854),(-610,610,305),(-610,-671,122)),3,5,0⟩
/-- Rotation entry 2060 in the panel certificates modulo 61. -/
noncomputable def e61x2060 : Entry := ⟨((-720,-540,165),(-435,360,-720),(360,-645,-540)),0,0,16⟩
/-- Rotation entry 2061 in the panel certificates modulo 61. -/
noncomputable def e61x2061 : Entry := ⟨((-675,-300,-540),(-540,675,300),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 2062 in the panel certificates modulo 61. -/
noncomputable def e61x2062 : Entry := ⟨((-895,10,-190),(-10,910,95),(-190,-95,890)),3,0,4⟩
/-- Rotation entry 2063 in the panel certificates modulo 61. -/
noncomputable def e61x2063 : Entry := ⟨((-895,190,-10),(-10,-95,-910),(190,890,-95)),3,0,11⟩
/-- Rotation entry 2064 in the panel certificates modulo 61. -/
noncomputable def e61x2064 : Entry := ⟨((-430,190,785),(385,830,10),(-710,335,-470)),3,0,53⟩
/-- Rotation entry 2065 in the panel certificates modulo 61. -/
noncomputable def e61x2065 : Entry := ⟨((-540,-720,165),(-300,27,-864),(675,-564,-252)),0,5,24⟩
/-- Rotation entry 2066 in the panel certificates modulo 61. -/
noncomputable def e61x2066 : Entry := ⟨((-435,144,792),(360,840,45),(-720,333,-456)),0,5,42⟩
/-- Rotation entry 2067 in the panel certificates modulo 61. -/
noncomputable def e61x2067 : Entry := ⟨((-840,360,-45),(-45,-216,-888),(-360,-813,216)),0,5,44⟩
/-- Rotation entry 2068 in the panel certificates modulo 61. -/
noncomputable def e61x2068 : Entry := ⟨((-720,-27,564),(165,864,252),(-540,300,-675)),0,5,50⟩
/-- Rotation entry 2069 in the panel certificates modulo 61. -/
noncomputable def e61x2069 : Entry := ⟨((-305,610,610),(610,610,-305),(-610,305,-610)),1,0,0⟩
/-- Rotation entry 2070 in the panel certificates modulo 61. -/
noncomputable def e61x2070 : Entry := ⟨((-610,-305,-610),(-305,-610,610),(-610,610,305)),3,0,0⟩
/-- Rotation entry 2071 in the panel certificates modulo 61. -/
noncomputable def e61x2071 : Entry := ⟨((-610,-305,610),(-305,-610,-610),(610,-610,305)),4,0,0⟩
/-- Rotation entry 2072 in the panel certificates modulo 61. -/
noncomputable def e61x2072 : Entry := ⟨((-610,305,-610),(610,-122,-671),(-305,-854,-122)),1,5,0⟩
/-- Rotation entry 2073 in the panel certificates modulo 61. -/
noncomputable def e61x2073 : Entry := ⟨((-732,-549,0),(549,-732,0),(0,0,-915)),0,4,0⟩
/-- Rotation entry 2074 in the panel certificates modulo 61. -/
noncomputable def e61x2074 : Entry := ⟨((-540,-360,-645),(-720,435,360),(-165,-720,540)),0,0,3⟩
/-- Rotation entry 2075 in the panel certificates modulo 61. -/
noncomputable def e61x2075 : Entry := ⟨((165,-540,720),(720,-360,-435),(540,645,360)),0,0,8⟩
/-- Rotation entry 2076 in the panel certificates modulo 61. -/
noncomputable def e61x2076 : Entry := ⟨((-540,360,645),(-165,720,-540),(720,435,360)),0,0,10⟩
/-- Rotation entry 2077 in the panel certificates modulo 61. -/
noncomputable def e61x2077 : Entry := ⟨((-165,720,540),(540,-360,645),(-720,-435,360)),0,0,11⟩
/-- Rotation entry 2078 in the panel certificates modulo 61. -/
noncomputable def e61x2078 : Entry := ⟨((360,-645,540),(720,540,165),(-435,360,720)),0,0,15⟩
/-- Rotation entry 2079 in the panel certificates modulo 61. -/
noncomputable def e61x2079 : Entry := ⟨((-435,-720,360),(360,-540,-645),(720,-165,540)),0,0,19⟩
/-- Rotation entry 2080 in the panel certificates modulo 61. -/
noncomputable def e61x2080 : Entry := ⟨((360,-540,645),(435,720,360),(-720,165,540)),0,0,20⟩
/-- Rotation entry 2081 in the panel certificates modulo 61. -/
noncomputable def e61x2081 : Entry := ⟨((-540,-720,165),(-645,360,-540),(-360,435,720)),0,0,24⟩
/-- Rotation entry 2082 in the panel certificates modulo 61. -/
noncomputable def e61x2082 : Entry := ⟨((-360,720,435),(-540,165,-720),(-645,-540,360)),0,0,27⟩
/-- Rotation entry 2083 in the panel certificates modulo 61. -/
noncomputable def e61x2083 : Entry := ⟨((360,-45,840),(315,-840,-180),(-780,-360,315)),0,0,39⟩
/-- Rotation entry 2084 in the panel certificates modulo 61. -/
noncomputable def e61x2084 : Entry := ⟨((315,-360,780),(180,840,315),(-840,45,360)),0,0,40⟩
/-- Rotation entry 2085 in the panel certificates modulo 61. -/
noncomputable def e61x2085 : Entry := ⟨((315,180,840),(-360,840,-45),(-780,-315,360)),0,0,53⟩
/-- Rotation entry 2086 in the panel certificates modulo 61. -/
noncomputable def e61x2086 : Entry := ⟨((-360,-840,45),(780,-315,360),(315,-180,-840)),0,0,56⟩
/-- Rotation entry 2087 in the panel certificates modulo 61. -/
noncomputable def e61x2087 : Entry := ⟨((65,-490,770),(-490,-670,-385),(-770,385,310)),1,0,9⟩
/-- Rotation entry 2088 in the panel certificates modulo 61. -/
noncomputable def e61x2088 : Entry := ⟨((-650,-575,-290),(550,-710,175),(335,50,-850)),1,0,35⟩
/-- Rotation entry 2089 in the panel certificates modulo 61. -/
noncomputable def e61x2089 : Entry := ⟨((-815,190,370),(-410,-230,-785),(70,865,-290)),1,0,37⟩
/-- Rotation entry 2090 in the panel certificates modulo 61. -/
noncomputable def e61x2090 : Entry := ⟨((10,-830,385),(785,-190,-430),(-470,-335,-710)),1,0,38⟩
/-- Rotation entry 2091 in the panel certificates modulo 61. -/
noncomputable def e61x2091 : Entry := ⟨((-545,-710,190),(410,-490,-655),(610,-305,610)),1,0,51⟩
/-- Rotation entry 2092 in the panel certificates modulo 61. -/
noncomputable def e61x2092 : Entry := ⟨((-370,-190,815),(785,230,410),(290,-865,-70)),1,0,54⟩
/-- Rotation entry 2093 in the panel certificates modulo 61. -/
noncomputable def e61x2093 : Entry := ⟨((-315,648,564),(-780,36,-477),(-360,-645,540)),0,5,18⟩
/-- Rotation entry 2094 in the panel certificates modulo 61. -/
noncomputable def e61x2094 : Entry := ⟨((-545,-242,694),(190,-881,-158),(710,50,575)),1,5,4⟩
/-- Rotation entry 2095 in the panel certificates modulo 61. -/
noncomputable def e61x2095 : Entry := ⟨((610,610,305),(610,-305,-610),(-305,610,-610)),2,0,0⟩
/-- Rotation entry 2096 in the panel certificates modulo 61. -/
noncomputable def e61x2096 : Entry := ⟨((0,0,915),(732,-549,0),(549,732,0)),0,1,0⟩
/-- Rotation entry 2097 in the panel certificates modulo 61. -/
noncomputable def e61x2097 : Entry := ⟨((0,549,732),(0,732,-549),(915,0,0)),0,5,0⟩
/-- Rotation entry 2098 in the panel certificates modulo 61. -/
noncomputable def e61x2098 : Entry := ⟨((720,360,435),(165,540,-720),(540,-645,-360)),0,0,5⟩
/-- Rotation entry 2099 in the panel certificates modulo 61. -/
noncomputable def e61x2099 : Entry := ⟨((165,0,900),(-900,0,165),(0,915,0)),0,0,6⟩
/-- Rotation entry 2100 in the panel certificates modulo 61. -/
noncomputable def e61x2100 : Entry := ⟨((-165,0,900),(-900,0,-165),(0,915,0)),0,0,7⟩
/-- Rotation entry 2101 in the panel certificates modulo 61. -/
noncomputable def e61x2101 : Entry := ⟨((540,645,-360),(165,-540,-720),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 2102 in the panel certificates modulo 61. -/
noncomputable def e61x2102 : Entry := ⟨((-435,720,360),(-720,-165,-540),(360,540,-645)),0,0,13⟩
/-- Rotation entry 2103 in the panel certificates modulo 61. -/
noncomputable def e61x2103 : Entry := ⟨((720,-540,165),(435,360,-720),(360,645,540)),0,0,17⟩
/-- Rotation entry 2104 in the panel certificates modulo 61. -/
noncomputable def e61x2104 : Entry := ⟨((-360,540,645),(-435,-720,360),(-720,165,-540)),0,0,19⟩
/-- Rotation entry 2105 in the panel certificates modulo 61. -/
noncomputable def e61x2105 : Entry := ⟨((360,720,435),(-645,540,-360),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 2106 in the panel certificates modulo 61. -/
noncomputable def e61x2106 : Entry := ⟨((360,435,720),(-540,720,-165),(-645,-360,540)),0,0,25⟩
/-- Rotation entry 2107 in the panel certificates modulo 61. -/
noncomputable def e61x2107 : Entry := ⟨((-360,720,435),(-645,-540,360),(-540,165,-720)),0,0,27⟩
/-- Rotation entry 2108 in the panel certificates modulo 61. -/
noncomputable def e61x2108 : Entry := ⟨((0,900,-165),(-915,0,0),(0,165,900)),0,0,29⟩
/-- Rotation entry 2109 in the panel certificates modulo 61. -/
noncomputable def e61x2109 : Entry := ⟨((300,540,675),(-540,675,-300),(-675,-300,540)),0,0,32⟩
/-- Rotation entry 2110 in the panel certificates modulo 61. -/
noncomputable def e61x2110 : Entry := ⟨((540,300,675),(-300,-675,540),(-675,540,300)),0,0,34⟩
/-- Rotation entry 2111 in the panel certificates modulo 61. -/
noncomputable def e61x2111 : Entry := ⟨((-360,840,45),(-315,-180,840),(780,315,360)),0,0,43⟩
/-- Rotation entry 2112 in the panel certificates modulo 61. -/
noncomputable def e61x2112 : Entry := ⟨((840,-360,45),(180,315,-840),(315,780,360)),0,0,44⟩
/-- Rotation entry 2113 in the panel certificates modulo 61. -/
noncomputable def e61x2113 : Entry := ⟨((-180,840,315),(-315,-360,780),(840,45,360)),0,0,45⟩
/-- Rotation entry 2114 in the panel certificates modulo 61. -/
noncomputable def e61x2114 : Entry := ⟨((675,-540,300),(540,300,-675),(300,675,540)),0,0,47⟩
/-- Rotation entry 2115 in the panel certificates modulo 61. -/
noncomputable def e61x2115 : Entry := ⟨((-540,675,300),(-675,-300,-540),(300,540,-675)),0,0,48⟩
/-- Rotation entry 2116 in the panel certificates modulo 61. -/
noncomputable def e61x2116 : Entry := ⟨((-180,840,-315),(840,45,-360),(315,360,780)),0,0,51⟩
/-- Rotation entry 2117 in the panel certificates modulo 61. -/
noncomputable def e61x2117 : Entry := ⟨((360,45,840),(-315,-840,180),(-780,360,315)),0,0,52⟩
/-- Rotation entry 2118 in the panel certificates modulo 61. -/
noncomputable def e61x2118 : Entry := ⟨((-315,180,840),(-360,-840,45),(780,-315,360)),0,0,56⟩
/-- Rotation entry 2119 in the panel certificates modulo 61. -/
noncomputable def e61x2119 : Entry := ⟨((180,840,-315),(-840,45,-360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 2120 in the panel certificates modulo 61. -/
noncomputable def e61x2120 : Entry := ⟨((45,360,840),(360,-780,315),(840,315,-180)),0,0,59⟩
/-- Rotation entry 2121 in the panel certificates modulo 61. -/
noncomputable def e61x2121 : Entry := ⟨((-360,315,780),(45,-840,360),(840,180,315)),0,0,61⟩
/-- Rotation entry 2122 in the panel certificates modulo 61. -/
noncomputable def e61x2122 : Entry := ⟨((770,310,385),(65,-770,490),(-490,385,670)),4,0,2⟩
/-- Rotation entry 2123 in the panel certificates modulo 61. -/
noncomputable def e61x2123 : Entry := ⟨((310,770,-385),(385,-490,-670),(-770,65,-490)),4,0,14⟩
/-- Rotation entry 2124 in the panel certificates modulo 61. -/
noncomputable def e61x2124 : Entry := ⟨((-50,575,710),(335,-650,550),(-850,-290,175)),4,0,26⟩
/-- Rotation entry 2125 in the panel certificates modulo 61. -/
noncomputable def e61x2125 : Entry := ⟨((190,335,830),(-785,470,-10),(430,710,-385)),4,0,31⟩
/-- Rotation entry 2126 in the panel certificates modulo 61. -/
noncomputable def e61x2126 : Entry := ⟨((-335,-190,830),(470,-785,10),(710,430,385)),4,0,33⟩
/-- Rotation entry 2127 in the panel certificates modulo 61. -/
noncomputable def e61x2127 : Entry := ⟨((190,785,-430),(335,-470,-710),(830,10,385)),4,0,40⟩
/-- Rotation entry 2128 in the panel certificates modulo 61. -/
noncomputable def e61x2128 : Entry := ⟨((410,655,490),(545,190,-710),(-610,610,-305)),4,0,41⟩
/-- Rotation entry 2129 in the panel certificates modulo 61. -/
noncomputable def e61x2129 : Entry := ⟨((850,335,50),(290,-650,-575),(175,-550,710)),4,0,46⟩
/-- Rotation entry 2130 in the panel certificates modulo 61. -/
noncomputable def e61x2130 : Entry := ⟨((430,785,-190),(-710,470,335),(385,-10,830)),4,0,57⟩
/-- Rotation entry 2131 in the panel certificates modulo 61. -/
noncomputable def e61x2131 : Entry := ⟨((785,430,190),(470,-710,-335),(-10,385,-830)),4,0,62⟩
/-- Rotation entry 2132 in the panel certificates modulo 61. -/
noncomputable def e61x2132 : Entry := ⟨((333,-144,840),(-456,-792,45),(-720,435,360)),0,4,3⟩
/-- Rotation entry 2133 in the panel certificates modulo 61. -/
noncomputable def e61x2133 : Entry := ⟨((621,672,0),(-672,621,0),(0,0,-915)),0,4,12⟩
/-- Rotation entry 2134 in the panel certificates modulo 61. -/
noncomputable def e61x2134 : Entry := ⟨((720,540,-165),(549,-732,0),(132,99,900)),0,4,16⟩
/-- Rotation entry 2135 in the panel certificates modulo 61. -/
noncomputable def e61x2135 : Entry := ⟨((-84,612,675),(-360,-645,540),(837,-216,300)),0,4,18⟩
/-- Rotation entry 2136 in the panel certificates modulo 61. -/
noncomputable def e61x2136 : Entry := ⟨((-180,315,840),(-483,-756,180),(756,-408,315)),0,4,55⟩
/-- Rotation entry 2137 in the panel certificates modulo 61. -/
noncomputable def e61x2137 : Entry := ⟨((792,144,435),(-45,-840,360),(456,-333,-720)),0,4,60⟩
/-- Rotation entry 2138 in the panel certificates modulo 61. -/
noncomputable def e61x2138 : Entry := ⟨((650,550,-335),(-577,286,-650),(-286,673,550)),4,4,20⟩
/-- Rotation entry 2139 in the panel certificates modulo 61. -/
noncomputable def e61x2139 : Entry := ⟨((850,-175,290),(241,-238,-850),(238,866,-175)),4,4,28⟩
/-- Rotation entry 2140 in the panel certificates modulo 61. -/
noncomputable def e61x2140 : Entry := ⟨((122,854,-305),(-671,-122,-610),(-610,305,610)),2,4,0⟩
/-- Rotation entry 2141 in the panel certificates modulo 61. -/
noncomputable def e61x2141 : Entry := ⟨((545,-410,610),(-190,655,610),(710,490,-305)),4,0,1⟩
/-- Rotation entry 2142 in the panel certificates modulo 61. -/
noncomputable def e61x2142 : Entry := ⟨((895,-190,-10),(10,95,-910),(190,890,95)),4,0,10⟩
/-- Rotation entry 2143 in the panel certificates modulo 61. -/
noncomputable def e61x2143 : Entry := ⟨((770,490,-65),(385,-670,-490),(-310,385,-770)),4,0,17⟩
/-- Rotation entry 2144 in the panel certificates modulo 61. -/
noncomputable def e61x2144 : Entry := ⟨((95,10,910),(-890,-190,95),(-190,895,10)),4,0,19⟩
/-- Rotation entry 2145 in the panel certificates modulo 61. -/
noncomputable def e61x2145 : Entry := ⟨((865,-70,290),(-190,-815,370),(-230,410,785)),4,0,39⟩
/-- Rotation entry 2146 in the panel certificates modulo 61. -/
noncomputable def e61x2146 : Entry := ⟨((655,-490,410),(-610,-305,610),(190,710,545)),4,0,52⟩
/-- Rotation entry 2147 in the panel certificates modulo 61. -/
noncomputable def e61x2147 : Entry := ⟨((-549,732,0),(132,99,900),(720,540,-165)),0,4,16⟩
/-- Rotation entry 2148 in the panel certificates modulo 61. -/
noncomputable def e61x2148 : Entry := ⟨((252,864,165),(-564,27,720),(675,-300,540)),0,4,33⟩
/-- Rotation entry 2149 in the panel certificates modulo 61. -/
noncomputable def e61x2149 : Entry := ⟨((-180,315,-840),(756,-408,-315),(483,756,180)),0,4,41⟩
/-- Rotation entry 2150 in the panel certificates modulo 61. -/
noncomputable def e61x2150 : Entry := ⟨((756,-408,315),(-180,315,840),(483,756,-180)),0,4,55⟩
/-- Rotation entry 2151 in the panel certificates modulo 61. -/
noncomputable def e61x2151 : Entry := ⟨((477,564,-540),(36,-648,-645),(780,-315,360)),0,4,56⟩
/-- Rotation entry 2152 in the panel certificates modulo 61. -/
noncomputable def e61x2152 : Entry := ⟨((-689,602,-10),(70,65,-910),(598,686,95)),4,4,32⟩
/-- Rotation entry 2153 in the panel certificates modulo 61. -/
noncomputable def e61x2153 : Entry := ⟨((-70,910,-65),(-767,-94,-490),(494,-17,-770)),4,4,47⟩
/-- Rotation entry 2154 in the panel certificates modulo 61. -/
noncomputable def e61x2154 : Entry := ⟨((435,720,360),(720,-165,-540),(360,-540,645)),0,0,20⟩
/-- Rotation entry 2155 in the panel certificates modulo 61. -/
noncomputable def e61x2155 : Entry := ⟨((-610,610,-305),(545,190,-710),(410,655,490)),4,0,41⟩
/-- Rotation entry 2156 in the panel certificates modulo 61. -/
noncomputable def e61x2156 : Entry := ⟨((-122,610,671),(305,-610,610),(854,305,-122)),2,3,0⟩
/-- Rotation entry 2157 in the panel certificates modulo 61. -/
noncomputable def e61x2157 : Entry := ⟨((-650,575,290),(-335,50,-850),(550,710,-175)),4,0,38⟩
/-- Rotation entry 2158 in the panel certificates modulo 61. -/
noncomputable def e61x2158 : Entry := ⟨((190,710,545),(-610,-305,610),(655,-490,410)),4,0,52⟩
/-- Rotation entry 2159 in the panel certificates modulo 61. -/
noncomputable def e61x2159 : Entry := ⟨((682,-1,-610),(-274,-818,-305),(-545,410,-610)),4,4,1⟩
/-- Rotation entry 2160 in the panel certificates modulo 61. -/
noncomputable def e61x2160 : Entry := ⟨((0,732,-549),(0,-549,-732),(-915,0,0)),0,5,0⟩
/-- Rotation entry 2161 in the panel certificates modulo 61. -/
noncomputable def e61x2161 : Entry := ⟨((-780,360,315),(360,45,840),(315,840,-180)),0,0,52⟩
/-- Rotation entry 2162 in the panel certificates modulo 61. -/
noncomputable def e61x2162 : Entry := ⟨((655,-190,-610),(34,-862,305),(638,241,610)),4,4,12⟩
/-- Rotation entry 2163 in the panel certificates modulo 61. -/
noncomputable def e61x2163 : Entry := ⟨((430,785,-190),(-710,470,335),(-385,10,-830)),4,0,57⟩
/-- Rotation entry 2164 in the panel certificates modulo 61. -/
noncomputable def e61x2164 : Entry := ⟨((-335,470,710),(830,10,385),(190,785,-430)),4,0,40⟩
/-- Rotation entry 2165 in the panel certificates modulo 61. -/
noncomputable def e61x2165 : Entry := ⟨((645,360,540),(360,435,-720),(-540,720,165)),0,0,26⟩
/-- Rotation entry 2166 in the panel certificates modulo 61. -/
noncomputable def e61x2166 : Entry := ⟨((-410,815,-70),(-230,-190,-865),(-785,-370,290)),4,0,8⟩
/-- Rotation entry 2167 in the panel certificates modulo 61. -/
noncomputable def e61x2167 : Entry := ⟨((910,95,-10),(-10,190,895),(-95,890,-190)),4,0,23⟩
/-- Rotation entry 2168 in the panel certificates modulo 61. -/
noncomputable def e61x2168 : Entry := ⟨((850,335,50),(175,-550,710),(290,-650,-575)),4,0,46⟩
/-- Rotation entry 2169 in the panel certificates modulo 61. -/
noncomputable def e61x2169 : Entry := ⟨((-99,132,900),(540,-720,165),(732,549,0)),0,4,25⟩
/-- Rotation entry 2170 in the panel certificates modulo 61. -/
noncomputable def e61x2170 : Entry := ⟨((612,-216,645),(675,300,-540),(-84,837,360)),0,4,32⟩
/-- Rotation entry 2171 in the panel certificates modulo 61. -/
noncomputable def e61x2171 : Entry := ⟨((780,360,315),(-99,-468,780),(-468,699,360)),0,4,57⟩
/-- Rotation entry 2172 in the panel certificates modulo 61. -/
noncomputable def e61x2172 : Entry := ⟨((-470,785,-10),(158,106,895),(769,458,-190)),4,4,33⟩
/-- Rotation entry 2173 in the panel certificates modulo 61. -/
noncomputable def e61x2173 : Entry := ⟨((-190,655,610),(545,-410,610),(-710,-490,305)),4,0,1⟩
/-- Rotation entry 2174 in the panel certificates modulo 61. -/
noncomputable def e61x2174 : Entry := ⟨((370,290,785),(190,-865,230),(815,70,-410)),4,0,24⟩
/-- Rotation entry 2175 in the panel certificates modulo 61. -/
noncomputable def e61x2175 : Entry := ⟨((50,850,-335),(575,-290,-650),(710,175,550)),4,0,44⟩
/-- Rotation entry 2176 in the panel certificates modulo 61. -/
noncomputable def e61x2176 : Entry := ⟨((360,720,435),(819,-192,-360),(192,-531,720)),0,4,22⟩
/-- Rotation entry 2177 in the panel certificates modulo 61. -/
noncomputable def e61x2177 : Entry := ⟨((454,578,545),(122,-671,610),(-785,230,410)),4,4,55⟩
/-- Rotation entry 2178 in the panel certificates modulo 61. -/
noncomputable def e61x2178 : Entry := ⟨((165,540,-720),(720,360,435),(-540,645,360)),0,0,5⟩
/-- Rotation entry 2179 in the panel certificates modulo 61. -/
noncomputable def e61x2179 : Entry := ⟨((-435,360,-720),(-720,-540,165),(-360,645,540)),0,0,16⟩
/-- Rotation entry 2180 in the panel certificates modulo 61. -/
noncomputable def e61x2180 : Entry := ⟨((645,540,360),(-540,165,720),(-360,720,-435)),0,0,28⟩
/-- Rotation entry 2181 in the panel certificates modulo 61. -/
noncomputable def e61x2181 : Entry := ⟨((-840,180,-315),(-360,-315,780),(45,840,360)),0,0,38⟩
/-- Rotation entry 2182 in the panel certificates modulo 61. -/
noncomputable def e61x2182 : Entry := ⟨((-410,545,-610),(-490,-710,-305),(655,-190,-610)),4,0,12⟩
/-- Rotation entry 2183 in the panel certificates modulo 61. -/
noncomputable def e61x2183 : Entry := ⟨((-230,410,785),(865,-70,290),(190,815,-370)),4,0,39⟩
/-- Rotation entry 2184 in the panel certificates modulo 61. -/
noncomputable def e61x2184 : Entry := ⟨((435,360,720),(360,-819,192),(-720,-192,531)),0,6,18⟩
/-- Rotation entry 2185 in the panel certificates modulo 61. -/
noncomputable def e61x2185 : Entry := ⟨((-45,792,-456),(-360,-435,-720),(-840,144,333)),0,6,25⟩
/-- Rotation entry 2186 in the panel certificates modulo 61. -/
noncomputable def e61x2186 : Entry := ⟨((-165,252,864),(540,-675,300),(720,564,-27)),0,6,32⟩
/-- Rotation entry 2187 in the panel certificates modulo 61. -/
noncomputable def e61x2187 : Entry := ⟨((-360,813,216),(-840,-360,-45),(-45,216,-888)),0,6,55⟩
/-- Rotation entry 2188 in the panel certificates modulo 61. -/
noncomputable def e61x2188 : Entry := ⟨((360,315,780),(-540,-564,477),(-645,648,36)),0,6,60⟩
/-- Rotation entry 2189 in the panel certificates modulo 61. -/
noncomputable def e61x2189 : Entry := ⟨((-830,353,-154),(-385,-770,310),(-10,346,847)),4,6,22⟩
/-- Rotation entry 2190 in the panel certificates modulo 61. -/
noncomputable def e61x2190 : Entry := ⟨((910,65,-70),(95,-686,598),(10,602,689)),4,6,47⟩
/-- Rotation entry 2191 in the panel certificates modulo 61. -/
noncomputable def e61x2191 : Entry := ⟨((865,290,-70),(-70,406,817),(-290,767,-406)),4,6,56⟩
/-- Rotation entry 2192 in the panel certificates modulo 61. -/
noncomputable def e61x2192 : Entry := ⟨((-610,610,-305),(-122,305,854),(671,610,-122)),4,2,0⟩
/-- Rotation entry 2193 in the panel certificates modulo 61. -/
noncomputable def e61x2193 : Entry := ⟨((300,540,675),(675,300,-540),(540,-675,300)),0,0,32⟩
/-- Rotation entry 2194 in the panel certificates modulo 61. -/
noncomputable def e61x2194 : Entry := ⟨((-780,315,360),(-360,-840,-45),(315,-180,840)),0,0,42⟩
/-- Rotation entry 2195 in the panel certificates modulo 61. -/
noncomputable def e61x2195 : Entry := ⟨((-315,780,-360),(840,360,45),(-180,315,840)),0,0,55⟩
/-- Rotation entry 2196 in the panel certificates modulo 61. -/
noncomputable def e61x2196 : Entry := ⟨((-840,315,-180),(-360,-780,315),(-45,360,840)),0,0,62⟩
/-- Rotation entry 2197 in the panel certificates modulo 61. -/
noncomputable def e61x2197 : Entry := ⟨((-490,385,670),(770,310,385),(-65,770,-490)),4,0,2⟩
/-- Rotation entry 2198 in the panel certificates modulo 61. -/
noncomputable def e61x2198 : Entry := ⟨((-10,910,-95),(895,-10,-190),(190,95,890)),4,0,5⟩
/-- Rotation entry 2199 in the panel certificates modulo 61. -/
noncomputable def e61x2199 : Entry := ⟨((95,910,10),(890,-95,190),(190,-10,-895)),4,0,16⟩
/-- Rotation entry 2200 in the panel certificates modulo 61. -/
noncomputable def e61x2200 : Entry := ⟨((720,132,549),(165,-900,0),(540,99,-732)),0,6,12⟩
/-- Rotation entry 2201 in the panel certificates modulo 61. -/
noncomputable def e61x2201 : Entry := ⟨((-360,720,-435),(-840,-333,144),(45,-456,-792)),0,6,28⟩
/-- Rotation entry 2202 in the panel certificates modulo 61. -/
noncomputable def e61x2202 : Entry := ⟨((540,675,-300),(720,-564,27),(165,252,864)),0,6,33⟩
/-- Rotation entry 2203 in the panel certificates modulo 61. -/
noncomputable def e61x2203 : Entry := ⟨((645,216,612),(360,-837,-84),(-540,-300,675)),0,6,47⟩
/-- Rotation entry 2204 in the panel certificates modulo 61. -/
noncomputable def e61x2204 : Entry := ⟨((385,-310,770),(-490,-770,-65),(-670,385,490)),4,0,25⟩
/-- Rotation entry 2205 in the panel certificates modulo 61. -/
noncomputable def e61x2205 : Entry := ⟨((-655,622,-146),(-190,10,895),(610,671,122)),4,6,16⟩
/-- Rotation entry 2206 in the panel certificates modulo 61. -/
noncomputable def e61x2206 : Entry := ⟨((-165,900,0),(900,165,0),(0,0,-915)),0,0,12⟩
/-- Rotation entry 2207 in the panel certificates modulo 61. -/
noncomputable def e61x2207 : Entry := ⟨((435,360,720),(360,645,-540),(-720,540,165)),0,0,18⟩
/-- Rotation entry 2208 in the panel certificates modulo 61. -/
noncomputable def e61x2208 : Entry := ⟨((95,910,10),(890,-95,190),(-190,10,895)),4,0,16⟩
/-- Rotation entry 2209 in the panel certificates modulo 61. -/
noncomputable def e61x2209 : Entry := ⟨((-575,290,650),(-710,-175,-550),(-50,-850,335)),4,0,44⟩
/-- Rotation entry 2210 in the panel certificates modulo 61. -/
noncomputable def e61x2210 : Entry := ⟨((300,864,27),(540,-165,-720),(675,-252,564)),0,5,28⟩
/-- Rotation entry 2211 in the panel certificates modulo 61. -/
noncomputable def e61x2211 : Entry := ⟨((-315,840,-180),(-840,-261,252),(180,252,861)),0,5,57⟩
/-- Rotation entry 2212 in the panel certificates modulo 61. -/
noncomputable def e61x2212 : Entry := ⟨((-840,180,315),(-180,483,-756),(315,756,408)),0,5,60⟩
/-- Rotation entry 2213 in the panel certificates modulo 61. -/
noncomputable def e61x2213 : Entry := ⟨((-540,-165,720),(-675,-252,-564),(-300,864,-27)),0,6,22⟩
/-- Rotation entry 2214 in the panel certificates modulo 61. -/
noncomputable def e61x2214 : Entry := ⟨((490,65,770),(305,-854,-122),(-710,-322,479)),4,5,22⟩
/-- Rotation entry 2215 in the panel certificates modulo 61. -/
noncomputable def e61x2215 : Entry := ⟨((-550,673,286),(-650,-286,-577),(335,550,-650)),4,6,28⟩
/-- Rotation entry 2216 in the panel certificates modulo 61. -/
noncomputable def e61x2216 : Entry := ⟨((0,915,0),(549,0,732),(-732,0,549)),0,2,0⟩
/-- Rotation entry 2217 in the panel certificates modulo 61. -/
noncomputable def e61x2217 : Entry := ⟨((-645,540,-360),(612,675,-84),(-216,300,837)),0,2,22⟩
/-- Rotation entry 2218 in the panel certificates modulo 61. -/
noncomputable def e61x2218 : Entry := ⟨((645,360,-540),(648,-315,564),(-36,780,477)),0,2,25⟩
/-- Rotation entry 2219 in the panel certificates modulo 61. -/
noncomputable def e61x2219 : Entry := ⟨((-780,360,-315),(477,540,-564),(36,645,648)),0,2,46⟩
/-- Rotation entry 2220 in the panel certificates modulo 61. -/
noncomputable def e61x2220 : Entry := ⟨((-675,540,-300),(252,-165,-864),(564,720,27)),0,2,47⟩
/-- Rotation entry 2221 in the panel certificates modulo 61. -/
noncomputable def e61x2221 : Entry := ⟨((360,315,780),(699,360,-468),(-468,780,-99)),0,2,60⟩
/-- Rotation entry 2222 in the panel certificates modulo 61. -/
noncomputable def e61x2222 : Entry := ⟨((-305,-610,610),(-610,-305,-610),(610,-610,-305)),3,0,0⟩
/-- Rotation entry 2223 in the panel certificates modulo 61. -/
noncomputable def e61x2223 : Entry := ⟨((0,-732,-549),(915,0,0),(0,-549,732)),0,6,0⟩
/-- Rotation entry 2224 in the panel certificates modulo 61. -/
noncomputable def e61x2224 : Entry := ⟨((540,-645,360),(720,360,-435),(-165,-540,-720)),0,0,4⟩
/-- Rotation entry 2225 in the panel certificates modulo 61. -/
noncomputable def e61x2225 : Entry := ⟨((-720,-435,-360),(-540,360,645),(-165,720,-540)),0,0,10⟩
/-- Rotation entry 2226 in the panel certificates modulo 61. -/
noncomputable def e61x2226 : Entry := ⟨((720,-540,-165),(-435,-360,-720),(-360,-645,540)),0,0,18⟩
/-- Rotation entry 2227 in the panel certificates modulo 61. -/
noncomputable def e61x2227 : Entry := ⟨((360,-435,720),(540,720,165),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 2228 in the panel certificates modulo 61. -/
noncomputable def e61x2228 : Entry := ⟨((0,-165,900),(915,0,0),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 2229 in the panel certificates modulo 61. -/
noncomputable def e61x2229 : Entry := ⟨((300,-540,-675),(-675,300,-540),(-540,-675,300)),0,0,33⟩
/-- Rotation entry 2230 in the panel certificates modulo 61. -/
noncomputable def e61x2230 : Entry := ⟨((45,-360,840),(-840,315,180),(-360,-780,-315)),0,0,36⟩
/-- Rotation entry 2231 in the panel certificates modulo 61. -/
noncomputable def e61x2231 : Entry := ⟨((-360,-840,-45),(-780,315,360),(-315,180,-840)),0,0,42⟩
/-- Rotation entry 2232 in the panel certificates modulo 61. -/
noncomputable def e61x2232 : Entry := ⟨((780,-360,315),(360,45,-840),(-315,-840,-180)),0,0,46⟩
/-- Rotation entry 2233 in the panel certificates modulo 61. -/
noncomputable def e61x2233 : Entry := ⟨((300,-540,675),(540,675,300),(-675,300,540)),0,0,49⟩
/-- Rotation entry 2234 in the panel certificates modulo 61. -/
noncomputable def e61x2234 : Entry := ⟨((540,-300,675),(675,540,-300),(300,-675,-540)),0,0,50⟩
/-- Rotation entry 2235 in the panel certificates modulo 61. -/
noncomputable def e61x2235 : Entry := ⟨((-360,-780,315),(-840,315,-180),(45,-360,-840)),0,0,62⟩
/-- Rotation entry 2236 in the panel certificates modulo 61. -/
noncomputable def e61x2236 : Entry := ⟨((10,-910,95),(895,-10,-190),(190,95,890)),4,0,5⟩
/-- Rotation entry 2237 in the panel certificates modulo 61. -/
noncomputable def e61x2237 : Entry := ⟨((-175,-290,850),(550,650,335),(710,-575,-50)),4,0,11⟩
/-- Rotation entry 2238 in the panel certificates modulo 61. -/
noncomputable def e61x2238 : Entry := ⟨((385,-670,-490),(770,490,-65),(310,-385,770)),4,0,17⟩
/-- Rotation entry 2239 in the panel certificates modulo 61. -/
noncomputable def e61x2239 : Entry := ⟨((50,-710,-575),(335,550,-650),(-850,175,-290)),4,0,28⟩
/-- Rotation entry 2240 in the panel certificates modulo 61. -/
noncomputable def e61x2240 : Entry := ⟨((610,-655,-190),(610,410,545),(-305,-490,710)),4,0,29⟩
/-- Rotation entry 2241 in the panel certificates modulo 61. -/
noncomputable def e61x2241 : Entry := ⟨((-65,-910,-70),(70,65,-910),(910,-70,65)),4,0,32⟩
/-- Rotation entry 2242 in the panel certificates modulo 61. -/
noncomputable def e61x2242 : Entry := ⟨((-10,-830,385),(785,190,430),(470,-335,-710)),4,0,35⟩
/-- Rotation entry 2243 in the panel certificates modulo 61. -/
noncomputable def e61x2243 : Entry := ⟨((335,-470,-710),(190,785,-430),(-830,-10,-385)),4,0,40⟩
/-- Rotation entry 2244 in the panel certificates modulo 61. -/
noncomputable def e61x2244 : Entry := ⟨((290,-575,-650),(175,710,-550),(-850,-50,-335)),4,0,53⟩
/-- Rotation entry 2245 in the panel certificates modulo 61. -/
noncomputable def e61x2245 : Entry := ⟨((648,-315,564),(645,360,-540),(36,-780,-477)),0,2,25⟩
/-- Rotation entry 2246 in the panel certificates modulo 61. -/
noncomputable def e61x2246 : Entry := ⟨((-813,-360,216),(-216,-45,-888),(360,-840,-45)),0,2,43⟩
/-- Rotation entry 2247 in the panel certificates modulo 61. -/
noncomputable def e61x2247 : Entry := ⟨((-315,-360,780),(564,540,477),(648,-645,-36)),0,2,45⟩
/-- Rotation entry 2248 in the panel certificates modulo 61. -/
noncomputable def e61x2248 : Entry := ⟨((252,-165,-864),(-675,540,-300),(-564,-720,-27)),0,2,47⟩
/-- Rotation entry 2249 in the panel certificates modulo 61. -/
noncomputable def e61x2249 : Entry := ⟨((-756,-315,-408),(-180,840,-315),(483,-180,-756)),0,2,51⟩
/-- Rotation entry 2250 in the panel certificates modulo 61. -/
noncomputable def e61x2250 : Entry := ⟨((-732,-549,0),(-540,720,-165),(-99,132,900)),0,4,25⟩
/-- Rotation entry 2251 in the panel certificates modulo 61. -/
noncomputable def e61x2251 : Entry := ⟨((756,-483,180),(408,756,315),(-315,-180,840)),0,4,43⟩
/-- Rotation entry 2252 in the panel certificates modulo 61. -/
noncomputable def e61x2252 : Entry := ⟨((-861,-252,180),(-252,261,-840),(180,-840,-315)),0,4,45⟩
/-- Rotation entry 2253 in the panel certificates modulo 61. -/
noncomputable def e61x2253 : Entry := ⟨((252,-261,-840),(-861,-252,-180),(180,-840,315)),0,4,51⟩
/-- Rotation entry 2254 in the panel certificates modulo 61. -/
noncomputable def e61x2254 : Entry := ⟨((-734,-538,95),(-545,710,-190),(-38,209,890)),4,4,58⟩
/-- Rotation entry 2255 in the panel certificates modulo 61. -/
noncomputable def e61x2255 : Entry := ⟨((-305,-610,-610),(-610,-305,610),(-610,610,-305)),4,0,0⟩
/-- Rotation entry 2256 in the panel certificates modulo 61. -/
noncomputable def e61x2256 : Entry := ⟨((305,-610,610),(-122,610,671),(-854,-305,122)),2,3,0⟩
/-- Rotation entry 2257 in the panel certificates modulo 61. -/
noncomputable def e61x2257 : Entry := ⟨((-671,-122,-610),(122,854,-305),(610,-305,-610)),2,4,0⟩
/-- Rotation entry 2258 in the panel certificates modulo 61. -/
noncomputable def e61x2258 : Entry := ⟨((-360,315,-780),(840,180,-315),(45,-840,-360)),0,0,35⟩
/-- Rotation entry 2259 in the panel certificates modulo 61. -/
noncomputable def e61x2259 : Entry := ⟨((315,-840,-180),(360,-45,840),(780,360,-315)),0,0,39⟩
/-- Rotation entry 2260 in the panel certificates modulo 61. -/
noncomputable def e61x2260 : Entry := ⟨((-840,-45,-360),(-180,840,315),(-315,-360,780)),0,0,45⟩
/-- Rotation entry 2261 in the panel certificates modulo 61. -/
noncomputable def e61x2261 : Entry := ⟨((290,-370,-785),(865,190,230),(70,-815,410)),2,0,17⟩
/-- Rotation entry 2262 in the panel certificates modulo 61. -/
noncomputable def e61x2262 : Entry := ⟨((-770,-65,-490),(385,490,-670),(310,-770,-385)),2,0,20⟩
/-- Rotation entry 2263 in the panel certificates modulo 61. -/
noncomputable def e61x2263 : Entry := ⟨((385,-710,-430),(10,-470,785),(-830,-335,-190)),2,0,32⟩
/-- Rotation entry 2264 in the panel certificates modulo 61. -/
noncomputable def e61x2264 : Entry := ⟨((-50,-335,-850),(575,650,-290),(-710,550,-175)),2,0,40⟩
/-- Rotation entry 2265 in the panel certificates modulo 61. -/
noncomputable def e61x2265 : Entry := ⟨((430,-710,-385),(785,470,10),(190,-335,830)),2,0,47⟩
/-- Rotation entry 2266 in the panel certificates modulo 61. -/
noncomputable def e61x2266 : Entry := ⟨((-290,-850,-175),(-575,50,710),(-650,335,-550)),4,0,18⟩
/-- Rotation entry 2267 in the panel certificates modulo 61. -/
noncomputable def e61x2267 : Entry := ⟨((-290,-865,-70),(-785,230,410),(370,-190,815)),4,0,55⟩
/-- Rotation entry 2268 in the panel certificates modulo 61. -/
noncomputable def e61x2268 : Entry := ⟨((720,-540,-165),(-27,-300,864),(-564,-675,-252)),0,2,18⟩
/-- Rotation entry 2269 in the panel certificates modulo 61. -/
noncomputable def e61x2269 : Entry := ⟨((-132,-900,99),(549,0,732),(720,-165,-540)),0,2,20⟩
/-- Rotation entry 2270 in the panel certificates modulo 61. -/
noncomputable def e61x2270 : Entry := ⟨((-645,-540,-360),(-216,-300,837),(612,-675,-84)),0,2,28⟩
/-- Rotation entry 2271 in the panel certificates modulo 61. -/
noncomputable def e61x2271 : Entry := ⟨((-300,-540,-675),(216,645,-612),(-837,360,84)),0,2,32⟩
/-- Rotation entry 2272 in the panel certificates modulo 61. -/
noncomputable def e61x2272 : Entry := ⟨((-435,-720,-360),(-144,-333,840),(-792,456,45)),0,4,20⟩
/-- Rotation entry 2273 in the panel certificates modulo 61. -/
noncomputable def e61x2273 : Entry := ⟨((84,-837,-360),(612,-216,645),(675,300,-540)),0,4,32⟩
/-- Rotation entry 2274 in the panel certificates modulo 61. -/
noncomputable def e61x2274 : Entry := ⟨((-315,-180,840),(756,-483,180),(-408,-756,-315)),0,4,43⟩
/-- Rotation entry 2275 in the panel certificates modulo 61. -/
noncomputable def e61x2275 : Entry := ⟨((-252,-864,165),(675,-300,-540),(564,-27,720)),0,4,49⟩
/-- Rotation entry 2276 in the panel certificates modulo 61. -/
noncomputable def e61x2276 : Entry := ⟨((-861,-252,-180),(-252,261,840),(-180,840,-315)),0,4,51⟩
/-- Rotation entry 2277 in the panel certificates modulo 61. -/
noncomputable def e61x2277 : Entry := ⟨((286,-650,-577),(550,-335,650),(673,550,-286)),2,2,5⟩
/-- Rotation entry 2278 in the panel certificates modulo 61. -/
noncomputable def e61x2278 : Entry := ⟨((598,-650,239),(-575,-290,650),(-386,-575,-598)),2,2,55⟩
/-- Rotation entry 2279 in the panel certificates modulo 61. -/
noncomputable def e61x2279 : Entry := ⟨((70,-290,-865),(410,785,-230),(815,-370,190)),2,0,35⟩
/-- Rotation entry 2280 in the panel certificates modulo 61. -/
noncomputable def e61x2280 : Entry := ⟨((10,-785,470),(385,430,710),(-830,190,335)),2,0,50⟩
/-- Rotation entry 2281 in the panel certificates modulo 61. -/
noncomputable def e61x2281 : Entry := ⟨((655,-410,-490),(-190,545,-710),(-610,-610,-305)),2,0,53⟩
/-- Rotation entry 2282 in the panel certificates modulo 61. -/
noncomputable def e61x2282 : Entry := ⟨((132,-720,-549),(-99,540,-732),(900,165,0)),0,2,12⟩
/-- Rotation entry 2283 in the panel certificates modulo 61. -/
noncomputable def e61x2283 : Entry := ⟨((550,-335,650),(-286,650,577),(-673,-550,286)),2,2,5⟩
/-- Rotation entry 2284 in the panel certificates modulo 61. -/
noncomputable def e61x2284 : Entry := ⟨((-874,-190,193),(-230,865,-190),(143,230,874)),2,2,11⟩
/-- Rotation entry 2285 in the panel certificates modulo 61. -/
noncomputable def e61x2285 : Entry := ⟨((-550,-650,-335),(-175,-290,850),(-710,575,50)),4,0,11⟩
/-- Rotation entry 2286 in the panel certificates modulo 61. -/
noncomputable def e61x2286 : Entry := ⟨((-290,-175,-850),(-650,-550,335),(575,-710,-50)),4,0,20⟩
/-- Rotation entry 2287 in the panel certificates modulo 61. -/
noncomputable def e61x2287 : Entry := ⟨((-710,-385,-430),(-335,830,-190),(-470,-10,785)),4,0,50⟩
/-- Rotation entry 2288 in the panel certificates modulo 61. -/
noncomputable def e61x2288 : Entry := ⟨((-837,-360,84),(-300,540,-675),(-216,645,612)),0,2,49⟩
/-- Rotation entry 2289 in the panel certificates modulo 61. -/
noncomputable def e61x2289 : Entry := ⟨((-290,-850,-175),(575,-50,-710),(-650,335,-550)),4,0,18⟩
/-- Rotation entry 2290 in the panel certificates modulo 61. -/
noncomputable def e61x2290 : Entry := ⟨((286,-673,-550),(577,-286,650),(650,550,-335)),4,4,20⟩
/-- Rotation entry 2291 in the panel certificates modulo 61. -/
noncomputable def e61x2291 : Entry := ⟨((-490,-710,-305),(-410,545,-610),(-655,190,610)),4,0,12⟩
/-- Rotation entry 2292 in the panel certificates modulo 61. -/
noncomputable def e61x2292 : Entry := ⟨((-710,-175,-550),(-575,290,650),(50,850,-335)),4,0,44⟩
/-- Rotation entry 2293 in the panel certificates modulo 61. -/
noncomputable def e61x2293 : Entry := ⟨((756,-408,-315),(-180,315,-840),(-483,-756,-180)),0,4,41⟩
/-- Rotation entry 2294 in the panel certificates modulo 61. -/
noncomputable def e61x2294 : Entry := ⟨((-577,286,-650),(650,550,-335),(286,-673,-550)),4,4,20⟩
/-- Rotation entry 2295 in the panel certificates modulo 61. -/
noncomputable def e61x2295 : Entry := ⟨((360,-780,-315),(840,315,180),(45,360,-840)),0,0,37⟩
/-- Rotation entry 2296 in the panel certificates modulo 61. -/
noncomputable def e61x2296 : Entry := ⟨((-850,175,-290),(50,-710,-575),(-335,-550,650)),4,0,28⟩
/-- Rotation entry 2297 in the panel certificates modulo 61. -/
noncomputable def e61x2297 : Entry := ⟨((-910,-65,70),(65,70,910),(-70,910,-65)),4,0,47⟩
/-- Rotation entry 2298 in the panel certificates modulo 61. -/
noncomputable def e61x2298 : Entry := ⟨((-477,-564,-540),(780,-315,-360),(-36,648,-645)),0,4,42⟩
/-- Rotation entry 2299 in the panel certificates modulo 61. -/
noncomputable def e61x2299 : Entry := ⟨((-490,-710,-305),(410,-545,610),(-655,190,610)),4,0,12⟩
/-- Rotation entry 2300 in the panel certificates modulo 61. -/
noncomputable def e61x2300 : Entry := ⟨((-385,-830,10),(710,-335,-470),(430,-190,785)),4,0,43⟩
/-- Rotation entry 2301 in the panel certificates modulo 61. -/
noncomputable def e61x2301 : Entry := ⟨((144,333,-840),(-792,456,45),(-435,-720,-360)),0,4,20⟩
/-- Rotation entry 2302 in the panel certificates modulo 61. -/
noncomputable def e61x2302 : Entry := ⟨((-710,-490,305),(-545,410,-610),(190,-655,-610)),4,0,1⟩
/-- Rotation entry 2303 in the panel certificates modulo 61. -/
noncomputable def e61x2303 : Entry := ⟨((490,-670,-385),(770,385,310),(-65,-490,770)),4,0,4⟩
/-- Rotation entry 2304 in the panel certificates modulo 61. -/
noncomputable def e61x2304 : Entry := ⟨((175,-850,290),(-710,50,575),(-550,-335,-650)),4,0,9⟩
/-- Rotation entry 2305 in the panel certificates modulo 61. -/
noncomputable def e61x2305 : Entry := ⟨((-290,-865,-70),(-370,190,-815),(785,-230,-410)),4,0,55⟩
/-- Rotation entry 2306 in the panel certificates modulo 61. -/
noncomputable def e61x2306 : Entry := ⟨((470,-710,-335),(785,430,190),(10,-385,830)),4,0,62⟩
/-- Rotation entry 2307 in the panel certificates modulo 61. -/
noncomputable def e61x2307 : Entry := ⟨((-531,-192,-720),(192,819,-360),(-720,360,435)),0,4,8⟩
/-- Rotation entry 2308 in the panel certificates modulo 61. -/
noncomputable def e61x2308 : Entry := ⟨((165,-720,-540),(864,-27,300),(-252,-564,675)),0,4,11⟩
/-- Rotation entry 2309 in the panel certificates modulo 61. -/
noncomputable def e61x2309 : Entry := ⟨((-756,408,315),(-180,315,-840),(-483,-756,-180)),0,4,41⟩
/-- Rotation entry 2310 in the panel certificates modulo 61. -/
noncomputable def e61x2310 : Entry := ⟨((-648,-36,645),(315,780,360),(564,-477,540)),0,4,44⟩
/-- Rotation entry 2311 in the panel certificates modulo 61. -/
noncomputable def e61x2311 : Entry := ⟨((-890,95,-190),(-38,734,545),(-209,-538,710)),4,4,16⟩
/-- Rotation entry 2312 in the panel certificates modulo 61. -/
noncomputable def e61x2312 : Entry := ⟨((0,-915,0),(-732,0,-549),(-549,0,732)),0,3,0⟩
/-- Rotation entry 2313 in the panel certificates modulo 61. -/
noncomputable def e61x2313 : Entry := ⟨((-540,360,645),(-720,-435,-360),(165,-720,540)),0,0,10⟩
/-- Rotation entry 2314 in the panel certificates modulo 61. -/
noncomputable def e61x2314 : Entry := ⟨((0,165,900),(915,0,0),(0,-900,165)),0,0,29⟩
/-- Rotation entry 2315 in the panel certificates modulo 61. -/
noncomputable def e61x2315 : Entry := ⟨((-360,-315,780),(-840,180,-315),(-45,-840,-360)),0,0,38⟩
/-- Rotation entry 2316 in the panel certificates modulo 61. -/
noncomputable def e61x2316 : Entry := ⟨((180,-840,315),(-315,-360,-780),(840,45,-360)),0,0,51⟩
/-- Rotation entry 2317 in the panel certificates modulo 61. -/
noncomputable def e61x2317 : Entry := ⟨((360,45,840),(-780,360,315),(-315,-840,180)),0,0,52⟩
/-- Rotation entry 2318 in the panel certificates modulo 61. -/
noncomputable def e61x2318 : Entry := ⟨((655,190,610),(490,-710,-305),(-410,-545,610)),1,0,1⟩
/-- Rotation entry 2319 in the panel certificates modulo 61. -/
noncomputable def e61x2319 : Entry := ⟨((-410,-815,70),(-785,370,-290),(-230,190,865)),1,0,5⟩
/-- Rotation entry 2320 in the panel certificates modulo 61. -/
noncomputable def e61x2320 : Entry := ⟨((-65,-770,490),(490,385,670),(-770,310,385)),1,0,11⟩
/-- Rotation entry 2321 in the panel certificates modulo 61. -/
noncomputable def e61x2321 : Entry := ⟨((-190,-655,-610),(-710,490,-305),(-545,-410,610)),1,0,12⟩
/-- Rotation entry 2322 in the panel certificates modulo 61. -/
noncomputable def e61x2322 : Entry := ⟨((-190,-895,-10),(-890,190,-95),(-95,10,910)),1,0,14⟩
/-- Rotation entry 2323 in the panel certificates modulo 61. -/
noncomputable def e61x2323 : Entry := ⟨((370,-785,-290),(-190,230,-865),(-815,-410,70)),1,0,22⟩
/-- Rotation entry 2324 in the panel certificates modulo 61. -/
noncomputable def e61x2324 : Entry := ⟨((830,-190,335),(-10,785,470),(-385,-430,710)),1,0,31⟩
/-- Rotation entry 2325 in the panel certificates modulo 61. -/
noncomputable def e61x2325 : Entry := ⟨((70,-65,910),(-65,910,70),(910,70,-65)),1,0,33⟩
/-- Rotation entry 2326 in the panel certificates modulo 61. -/
noncomputable def e61x2326 : Entry := ⟨((-335,-50,850),(-650,-575,-290),(550,-710,175)),1,0,35⟩
/-- Rotation entry 2327 in the panel certificates modulo 61. -/
noncomputable def e61x2327 : Entry := ⟨((290,-865,-70),(370,190,-815),(785,230,410)),1,0,54⟩
/-- Rotation entry 2328 in the panel certificates modulo 61. -/
noncomputable def e61x2328 : Entry := ⟨((-575,-650,-290),(50,335,-850),(710,-550,-175)),1,0,58⟩
/-- Rotation entry 2329 in the panel certificates modulo 61. -/
noncomputable def e61x2329 : Entry := ⟨((70,-290,865),(-815,370,190),(410,785,230)),1,0,61⟩
/-- Rotation entry 2330 in the panel certificates modulo 61. -/
noncomputable def e61x2330 : Entry := ⟨((-410,-545,-610),(-490,710,-305),(-655,-190,610)),2,0,1⟩
/-- Rotation entry 2331 in the panel certificates modulo 61. -/
noncomputable def e61x2331 : Entry := ⟨((-10,-910,-95),(-190,95,-890),(-895,-10,190)),2,0,9⟩
/-- Rotation entry 2332 in the panel certificates modulo 61. -/
noncomputable def e61x2332 : Entry := ⟨((-410,70,815),(785,290,370),(230,-865,190)),2,0,11⟩
/-- Rotation entry 2333 in the panel certificates modulo 61. -/
noncomputable def e61x2333 : Entry := ⟨((545,410,610),(710,-490,-305),(-190,-655,610)),2,0,12⟩
/-- Rotation entry 2334 in the panel certificates modulo 61. -/
noncomputable def e61x2334 : Entry := ⟨((-335,550,650),(850,175,290),(-50,-710,575)),2,0,22⟩
/-- Rotation entry 2335 in the panel certificates modulo 61. -/
noncomputable def e61x2335 : Entry := ⟨((-910,65,70),(-65,70,-910),(-70,-910,-65)),2,0,31⟩
/-- Rotation entry 2336 in the panel certificates modulo 61. -/
noncomputable def e61x2336 : Entry := ⟨((10,-470,785),(385,-710,-430),(830,335,190)),2,0,32⟩
/-- Rotation entry 2337 in the panel certificates modulo 61. -/
noncomputable def e61x2337 : Entry := ⟨((190,-830,335),(430,385,710),(785,-10,-470)),2,0,33⟩
/-- Rotation entry 2338 in the panel certificates modulo 61. -/
noncomputable def e61x2338 : Entry := ⟨((10,385,830),(-785,430,-190),(-470,-710,335)),2,0,37⟩
/-- Rotation entry 2339 in the panel certificates modulo 61. -/
noncomputable def e61x2339 : Entry := ⟨((-545,190,710),(610,610,305),(-410,655,-490)),2,0,54⟩
/-- Rotation entry 2340 in the panel certificates modulo 61. -/
noncomputable def e61x2340 : Entry := ⟨((290,-70,865),(785,410,-230),(-370,815,190)),2,0,58⟩
/-- Rotation entry 2341 in the panel certificates modulo 61. -/
noncomputable def e61x2341 : Entry := ⟨((300,-216,837),(675,612,-84),(-540,645,360)),0,5,5⟩
/-- Rotation entry 2342 in the panel certificates modulo 61. -/
noncomputable def e61x2342 : Entry := ⟨((360,-315,780),(645,648,-36),(-540,564,477)),0,5,35⟩
/-- Rotation entry 2343 in the panel certificates modulo 61. -/
noncomputable def e61x2343 : Entry := ⟨((-540,-477,564),(-645,-36,-648),(360,-780,-315)),0,5,37⟩
/-- Rotation entry 2344 in the panel certificates modulo 61. -/
noncomputable def e61x2344 : Entry := ⟨((315,-756,-408),(840,180,315),(-180,-483,756)),0,5,61⟩
/-- Rotation entry 2345 in the panel certificates modulo 61. -/
noncomputable def e61x2345 : Entry := ⟨((-410,-161,802),(490,670,385),(655,-602,214)),1,5,9⟩
/-- Rotation entry 2346 in the panel certificates modulo 61. -/
noncomputable def e61x2346 : Entry := ⟨((-850,-238,241),(-290,175,-850),(175,-866,-238)),2,5,14⟩
/-- Rotation entry 2347 in the panel certificates modulo 61. -/
noncomputable def e61x2347 : Entry := ⟨((-180,-315,-840),(840,-360,-45),(-315,-780,360)),0,0,54⟩
/-- Rotation entry 2348 in the panel certificates modulo 61. -/
noncomputable def e61x2348 : Entry := ⟨((-95,-890,-190),(10,190,-895),(910,-95,-10)),2,0,25⟩
/-- Rotation entry 2349 in the panel certificates modulo 61. -/
noncomputable def e61x2349 : Entry := ⟨((-785,-230,410),(370,190,815),(-290,865,-70)),2,0,44⟩
/-- Rotation entry 2350 in the panel certificates modulo 61. -/
noncomputable def e61x2350 : Entry := ⟨((540,-645,-360),(-477,36,-780),(-564,-648,315)),0,4,5⟩
/-- Rotation entry 2351 in the panel certificates modulo 61. -/
noncomputable def e61x2351 : Entry := ⟨((-840,-180,315),(-261,-252,-840),(252,-861,180)),0,4,35⟩
/-- Rotation entry 2352 in the panel certificates modulo 61. -/
noncomputable def e61x2352 : Entry := ⟨((610,-305,610),(-671,-122,610),(-122,-854,-305)),1,4,0⟩
/-- Rotation entry 2353 in the panel certificates modulo 61. -/
noncomputable def e61x2353 : Entry := ⟨((610,-671,122),(-305,-122,854),(-610,-610,-305)),2,5,0⟩
/-- Rotation entry 2354 in the panel certificates modulo 61. -/
noncomputable def e61x2354 : Entry := ⟨((-360,-540,-645),(-720,-165,540),(435,-720,360)),0,0,14⟩
/-- Rotation entry 2355 in the panel certificates modulo 61. -/
noncomputable def e61x2355 : Entry := ⟨((-490,-385,670),(-770,310,-385),(-65,-770,-490)),2,0,10⟩
/-- Rotation entry 2356 in the panel certificates modulo 61. -/
noncomputable def e61x2356 : Entry := ⟨((-650,-575,290),(335,50,850),(-550,710,175)),2,0,61⟩
/-- Rotation entry 2357 in the panel certificates modulo 61. -/
noncomputable def e61x2357 : Entry := ⟨((-710,-490,-305),(-190,655,-610),(-545,410,610)),3,0,1⟩
/-- Rotation entry 2358 in the panel certificates modulo 61. -/
noncomputable def e61x2358 : Entry := ⟨((50,-575,710),(335,-650,-550),(850,290,175)),3,0,25⟩
/-- Rotation entry 2359 in the panel certificates modulo 61. -/
noncomputable def e61x2359 : Entry := ⟨((-305,-610,610),(490,410,655),(-710,545,190)),3,0,35⟩
/-- Rotation entry 2360 in the panel certificates modulo 61. -/
noncomputable def e61x2360 : Entry := ⟨((385,-430,-710),(830,190,335),(-10,-785,470)),3,0,47⟩
/-- Rotation entry 2361 in the panel certificates modulo 61. -/
noncomputable def e61x2361 : Entry := ⟨((-785,-190,430),(-470,335,-710),(10,830,385)),3,0,61⟩
/-- Rotation entry 2362 in the panel certificates modulo 61. -/
noncomputable def e61x2362 : Entry := ⟨((612,-216,645),(84,-837,-360),(-675,-300,540)),0,4,32⟩
/-- Rotation entry 2363 in the panel certificates modulo 61. -/
noncomputable def e61x2363 : Entry := ⟨((190,10,895),(-890,-95,190),(95,-910,-10)),1,0,17⟩
/-- Rotation entry 2364 in the panel certificates modulo 61. -/
noncomputable def e61x2364 : Entry := ⟨((550,-710,175),(-650,-575,-290),(-335,-50,850)),1,0,35⟩
/-- Rotation entry 2365 in the panel certificates modulo 61. -/
noncomputable def e61x2365 : Entry := ⟨((408,-819,0),(0,0,-915),(819,408,0)),0,4,1⟩
/-- Rotation entry 2366 in the panel certificates modulo 61. -/
noncomputable def e61x2366 : Entry := ⟨((-531,-192,720),(-720,360,-435),(192,819,360)),0,4,9⟩
/-- Rotation entry 2367 in the panel certificates modulo 61. -/
noncomputable def e61x2367 : Entry := ⟨((-886,223,50),(-127,-314,-850),(-190,-830,335)),3,4,32⟩
/-- Rotation entry 2368 in the panel certificates modulo 61. -/
noncomputable def e61x2368 : Entry := ⟨((-854,122,-305),(305,610,-610),(122,-671,-610)),3,4,0⟩
/-- Rotation entry 2369 in the panel certificates modulo 61. -/
noncomputable def e61x2369 : Entry := ⟨((-175,-550,710),(850,-335,-50),(-290,-650,-575)),1,0,39⟩
/-- Rotation entry 2370 in the panel certificates modulo 61. -/
noncomputable def e61x2370 : Entry := ⟨((-230,-785,-410),(190,370,-815),(865,-290,70)),1,0,53⟩
/-- Rotation entry 2371 in the panel certificates modulo 61. -/
noncomputable def e61x2371 : Entry := ⟨((300,-675,-540),(837,84,360),(-216,-612,645)),0,4,50⟩
/-- Rotation entry 2372 in the panel certificates modulo 61. -/
noncomputable def e61x2372 : Entry := ⟨((-799,-118,-430),(-382,-274,785),(230,-865,-190)),1,4,10⟩
/-- Rotation entry 2373 in the panel certificates modulo 61. -/
noncomputable def e61x2373 : Entry := ⟨((-671,-122,610),(610,-305,610),(122,854,305)),1,4,0⟩
/-- Rotation entry 2374 in the panel certificates modulo 61. -/
noncomputable def e61x2374 : Entry := ⟨((410,-655,-490),(610,610,-305),(545,-190,710)),1,0,44⟩
/-- Rotation entry 2375 in the panel certificates modulo 61. -/
noncomputable def e61x2375 : Entry := ⟨((-865,290,-70),(-190,-370,815),(-230,-785,-410)),1,0,53⟩
/-- Rotation entry 2376 in the panel certificates modulo 61. -/
noncomputable def e61x2376 : Entry := ⟨((-826,-82,-385),(-95,910,10),(-382,-49,830)),1,4,17⟩
/-- Rotation entry 2377 in the panel certificates modulo 61. -/
noncomputable def e61x2377 : Entry := ⟨((-550,-175,710),(335,-850,50),(-650,-290,-575)),1,0,62⟩
/-- Rotation entry 2378 in the panel certificates modulo 61. -/
noncomputable def e61x2378 : Entry := ⟨((-305,-610,610),(122,-671,-610),(-854,122,-305)),3,4,0⟩
/-- Rotation entry 2379 in the panel certificates modulo 61. -/
noncomputable def e61x2379 : Entry := ⟨((540,-645,360),(720,360,-435),(165,540,720)),0,0,4⟩
/-- Rotation entry 2380 in the panel certificates modulo 61. -/
noncomputable def e61x2380 : Entry := ⟨((0,900,165),(-915,0,0),(0,-165,900)),0,0,30⟩
/-- Rotation entry 2381 in the panel certificates modulo 61. -/
noncomputable def e61x2381 : Entry := ⟨((410,70,815),(785,-290,-370),(230,865,-190)),3,0,2⟩
/-- Rotation entry 2382 in the panel certificates modulo 61. -/
noncomputable def e61x2382 : Entry := ⟨((-410,815,70),(-230,-190,865),(785,370,290)),3,0,9⟩
/-- Rotation entry 2383 in the panel certificates modulo 61. -/
noncomputable def e61x2383 : Entry := ⟨((190,-10,895),(-95,-910,10),(-890,95,190)),3,0,15⟩
/-- Rotation entry 2384 in the panel certificates modulo 61. -/
noncomputable def e61x2384 : Entry := ⟨((470,10,785),(335,-830,-190),(710,385,-430)),3,0,31⟩
/-- Rotation entry 2385 in the panel certificates modulo 61. -/
noncomputable def e61x2385 : Entry := ⟨((-410,-490,655),(-545,710,190),(610,305,610)),3,0,40⟩
/-- Rotation entry 2386 in the panel certificates modulo 61. -/
noncomputable def e61x2386 : Entry := ⟨((710,-335,470),(-430,190,785),(385,830,10)),3,0,53⟩
/-- Rotation entry 2387 in the panel certificates modulo 61. -/
noncomputable def e61x2387 : Entry := ⟨((545,190,710),(410,655,-490),(-610,610,305)),3,0,55⟩
/-- Rotation entry 2388 in the panel certificates modulo 61. -/
noncomputable def e61x2388 : Entry := ⟨((190,815,370),(865,-70,-290),(-230,410,-785)),3,0,57⟩
/-- Rotation entry 2389 in the panel certificates modulo 61. -/
noncomputable def e61x2389 : Entry := ⟨((-490,655,410),(305,610,-610),(710,190,545)),3,0,59⟩
/-- Rotation entry 2390 in the panel certificates modulo 61. -/
noncomputable def e61x2390 : Entry := ⟨((-70,865,290),(-410,230,-785),(815,190,-370)),3,0,62⟩
/-- Rotation entry 2391 in the panel certificates modulo 61. -/
noncomputable def e61x2391 : Entry := ⟨((531,720,192),(720,-435,-360),(-192,360,-819)),0,3,3⟩
/-- Rotation entry 2392 in the panel certificates modulo 61. -/
noncomputable def e61x2392 : Entry := ⟨((732,0,549),(540,-165,-720),(99,900,-132)),0,3,28⟩
/-- Rotation entry 2393 in the panel certificates modulo 61. -/
noncomputable def e61x2393 : Entry := ⟨((-300,540,675),(-216,645,-612),(837,360,84)),0,3,33⟩
/-- Rotation entry 2394 in the panel certificates modulo 61. -/
noncomputable def e61x2394 : Entry := ⟨((315,840,180),(-756,180,483),(408,-315,756)),0,3,46⟩
/-- Rotation entry 2395 in the panel certificates modulo 61. -/
noncomputable def e61x2395 : Entry := ⟨((864,165,-252),(300,-540,675),(27,720,564)),0,3,49⟩
/-- Rotation entry 2396 in the panel certificates modulo 61. -/
noncomputable def e61x2396 : Entry := ⟨((333,720,456),(-840,360,45),(144,435,-792)),0,3,54⟩
/-- Rotation entry 2397 in the panel certificates modulo 61. -/
noncomputable def e61x2397 : Entry := ⟨((180,840,-315),(-756,315,408),(483,180,756)),0,3,58⟩
/-- Rotation entry 2398 in the panel certificates modulo 61. -/
noncomputable def e61x2398 : Entry := ⟨((45,840,-360),(-888,-45,-216),(-216,360,813)),0,3,60⟩
/-- Rotation entry 2399 in the panel certificates modulo 61. -/
noncomputable def e61x2399 : Entry := ⟨((-408,819,0),(819,408,0),(0,0,915)),0,4,1⟩
/-- Rotation entry 2400 in the panel certificates modulo 61. -/
noncomputable def e61x2400 : Entry := ⟨((132,99,900),(-549,732,0),(-720,-540,165)),0,4,16⟩
/-- Rotation entry 2401 in the panel certificates modulo 61. -/
noncomputable def e61x2401 : Entry := ⟨((-648,564,315),(-645,-540,-360),(-36,-477,780)),0,4,28⟩
/-- Rotation entry 2402 in the panel certificates modulo 61. -/
noncomputable def e61x2402 : Entry := ⟨((-564,27,720),(-252,-864,-165),(-675,300,-540)),0,4,33⟩
/-- Rotation entry 2403 in the panel certificates modulo 61. -/
noncomputable def e61x2403 : Entry := ⟨((-360,-45,840),(-813,-216,-360),(216,-888,45)),0,4,46⟩
/-- Rotation entry 2404 in the panel certificates modulo 61. -/
noncomputable def e61x2404 : Entry := ⟨((252,864,-165),(675,-300,-540),(564,-27,720)),0,4,49⟩
/-- Rotation entry 2405 in the panel certificates modulo 61. -/
noncomputable def e61x2405 : Entry := ⟨((648,36,645),(-315,-780,360),(564,-477,-540)),0,4,54⟩
/-- Rotation entry 2406 in the panel certificates modulo 61. -/
noncomputable def e61x2406 : Entry := ⟨((-144,792,435),(333,456,-720),(-840,45,-360)),0,4,58⟩
/-- Rotation entry 2407 in the panel certificates modulo 61. -/
noncomputable def e61x2407 : Entry := ⟨((165,900,0),(720,-132,-549),(540,-99,732)),0,6,1⟩
/-- Rotation entry 2408 in the panel certificates modulo 61. -/
noncomputable def e61x2408 : Entry := ⟨((-300,837,-216),(675,84,-612),(540,360,645)),0,6,3⟩
/-- Rotation entry 2409 in the panel certificates modulo 61. -/
noncomputable def e61x2409 : Entry := ⟨((-360,-84,837),(-540,-675,-300),(-645,612,-216)),0,6,49⟩
/-- Rotation entry 2410 in the panel certificates modulo 61. -/
noncomputable def e61x2410 : Entry := ⟨((-45,-216,888),(-360,-813,-216),(840,-360,-45)),0,6,54⟩
/-- Rotation entry 2411 in the panel certificates modulo 61. -/
noncomputable def e61x2411 : Entry := ⟨((840,-45,360),(360,216,-813),(-45,888,216)),0,6,58⟩
/-- Rotation entry 2412 in the panel certificates modulo 61. -/
noncomputable def e61x2412 : Entry := ⟨((-545,410,610),(454,785,-122),(578,-230,671)),3,3,1⟩
/-- Rotation entry 2413 in the panel certificates modulo 61. -/
noncomputable def e61x2413 : Entry := ⟨((190,-193,874),(865,-190,-230),(-230,-874,-143)),3,6,16⟩
/-- Rotation entry 2414 in the panel certificates modulo 61. -/
noncomputable def e61x2414 : Entry := ⟨((-70,-287,866),(-410,-766,-287),(815,-410,-70)),3,6,28⟩
/-- Rotation entry 2415 in the panel certificates modulo 61. -/
noncomputable def e61x2415 : Entry := ⟨((-305,854,-122),(-610,-305,-610),(610,122,-671)),3,6,0⟩
/-- Rotation entry 2416 in the panel certificates modulo 61. -/
noncomputable def e61x2416 : Entry := ⟨((-720,435,360),(-540,-360,-645),(165,720,-540)),0,0,3⟩
/-- Rotation entry 2417 in the panel certificates modulo 61. -/
noncomputable def e61x2417 : Entry := ⟨((-410,815,70),(785,370,290),(-230,-190,865)),3,0,9⟩
/-- Rotation entry 2418 in the panel certificates modulo 61. -/
noncomputable def e61x2418 : Entry := ⟨((190,890,-95),(-10,-95,-910),(-895,190,-10)),3,0,11⟩
/-- Rotation entry 2419 in the panel certificates modulo 61. -/
noncomputable def e61x2419 : Entry := ⟨((-10,385,830),(-785,-430,190),(470,-710,335)),3,0,36⟩
/-- Rotation entry 2420 in the panel certificates modulo 61. -/
noncomputable def e61x2420 : Entry := ⟨((-70,865,290),(815,190,-370),(-410,230,-785)),3,0,62⟩
/-- Rotation entry 2421 in the panel certificates modulo 61. -/
noncomputable def e61x2421 : Entry := ⟨((-216,-45,888),(360,-840,45),(813,360,216)),0,3,53⟩
/-- Rotation entry 2422 in the panel certificates modulo 61. -/
noncomputable def e61x2422 : Entry := ⟨((-36,-477,780),(648,-564,-315),(-645,-540,-360)),0,4,28⟩
/-- Rotation entry 2423 in the panel certificates modulo 61. -/
noncomputable def e61x2423 : Entry := ⟨((792,144,435),(456,-333,-720),(-45,-840,360)),0,4,60⟩
/-- Rotation entry 2424 in the panel certificates modulo 61. -/
noncomputable def e61x2424 : Entry := ⟨((-435,-144,792),(-720,-333,-456),(360,-840,45)),0,6,53⟩
/-- Rotation entry 2425 in the panel certificates modulo 61. -/
noncomputable def e61x2425 : Entry := ⟨((-287,410,766),(70,815,-410),(-866,-70,-287)),3,3,16⟩
/-- Rotation entry 2426 in the panel certificates modulo 61. -/
noncomputable def e61x2426 : Entry := ⟨((-70,-287,866),(815,-410,-70),(-410,-766,-287)),3,6,28⟩
/-- Rotation entry 2427 in the panel certificates modulo 61. -/
noncomputable def e61x2427 : Entry := ⟨((-410,818,1),(-545,-274,682),(610,305,610)),3,6,46⟩
/-- Rotation entry 2428 in the panel certificates modulo 61. -/
noncomputable def e61x2428 : Entry := ⟨((-165,540,720),(540,645,-360),(720,-360,435)),0,0,9⟩
/-- Rotation entry 2429 in the panel certificates modulo 61. -/
noncomputable def e61x2429 : Entry := ⟨((-540,675,300),(-675,-300,-540),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 2430 in the panel certificates modulo 61. -/
noncomputable def e61x2430 : Entry := ⟨((175,710,550),(-850,-50,335),(290,-575,650)),3,0,43⟩
/-- Rotation entry 2431 in the panel certificates modulo 61. -/
noncomputable def e61x2431 : Entry := ⟨((-190,-710,545),(-655,490,410),(610,305,610)),3,0,46⟩
/-- Rotation entry 2432 in the panel certificates modulo 61. -/
noncomputable def e61x2432 : Entry := ⟨((-190,-335,830),(-430,-710,-385),(785,-470,-10)),3,0,50⟩
/-- Rotation entry 2433 in the panel certificates modulo 61. -/
noncomputable def e61x2433 : Entry := ⟨((-549,0,732),(-720,165,-540),(-132,-900,-99)),0,3,19⟩
/-- Rotation entry 2434 in the panel certificates modulo 61. -/
noncomputable def e61x2434 : Entry := ⟨((864,-27,300),(165,-720,-540),(-252,-564,675)),0,4,11⟩
/-- Rotation entry 2435 in the panel certificates modulo 61. -/
noncomputable def e61x2435 : Entry := ⟨((840,-45,360),(333,456,-720),(144,-792,-435)),0,4,58⟩
/-- Rotation entry 2436 in the panel certificates modulo 61. -/
noncomputable def e61x2436 : Entry := ⟨((-165,720,540),(-900,-132,-99),(0,-549,732)),0,6,11⟩
/-- Rotation entry 2437 in the panel certificates modulo 61. -/
noncomputable def e61x2437 : Entry := ⟨((-720,531,192),(435,720,-360),(360,192,819)),0,6,19⟩
/-- Rotation entry 2438 in the panel certificates modulo 61. -/
noncomputable def e61x2438 : Entry := ⟨((-360,-84,837),(-645,612,-216),(-540,-675,-300)),0,6,49⟩
/-- Rotation entry 2439 in the panel certificates modulo 61. -/
noncomputable def e61x2439 : Entry := ⟨((694,410,433),(470,-785,-10),(-367,-230,806)),3,3,49⟩
/-- Rotation entry 2440 in the panel certificates modulo 61. -/
noncomputable def e61x2440 : Entry := ⟨((122,-305,854),(-550,-710,-175),(-721,490,278)),3,3,60⟩
/-- Rotation entry 2441 in the panel certificates modulo 61. -/
noncomputable def e61x2441 : Entry := ⟨((734,463,290),(-337,766,-370),(430,-190,-785)),3,4,53⟩
/-- Rotation entry 2442 in the panel certificates modulo 61. -/
noncomputable def e61x2442 : Entry := ⟨((-610,671,122),(-610,-610,305),(305,122,854)),1,6,0⟩
/-- Rotation entry 2443 in the panel certificates modulo 61. -/
noncomputable def e61x2443 : Entry := ⟨((895,190,10),(190,-890,-95),(10,-95,910)),1,0,3⟩
/-- Rotation entry 2444 in the panel certificates modulo 61. -/
noncomputable def e61x2444 : Entry := ⟨((575,710,50),(650,-550,335),(-290,175,850)),1,0,13⟩
/-- Rotation entry 2445 in the panel certificates modulo 61. -/
noncomputable def e61x2445 : Entry := ⟨((385,670,490),(-770,490,-65),(310,385,-770)),1,0,16⟩
/-- Rotation entry 2446 in the panel certificates modulo 61. -/
noncomputable def e61x2446 : Entry := ⟨((-410,490,655),(-545,-710,190),(-610,305,-610)),1,0,51⟩
/-- Rotation entry 2447 in the panel certificates modulo 61. -/
noncomputable def e61x2447 : Entry := ⟨((335,710,470),(190,430,-785),(830,-385,-10)),1,0,55⟩
/-- Rotation entry 2448 in the panel certificates modulo 61. -/
noncomputable def e61x2448 : Entry := ⟨((-655,-490,410),(190,-710,-545),(610,-305,610)),1,0,57⟩
/-- Rotation entry 2449 in the panel certificates modulo 61. -/
noncomputable def e61x2449 : Entry := ⟨((-305,610,610),(-710,-545,190),(490,-410,655)),1,0,60⟩
/-- Rotation entry 2450 in the panel certificates modulo 61. -/
noncomputable def e61x2450 : Entry := ⟨((-550,-175,710),(-650,-290,-575),(335,-850,50)),1,0,62⟩
/-- Rotation entry 2451 in the panel certificates modulo 61. -/
noncomputable def e61x2451 : Entry := ⟨((-540,-360,645),(477,-780,-36),(564,315,648)),0,3,2⟩
/-- Rotation entry 2452 in the panel certificates modulo 61. -/
noncomputable def e61x2452 : Entry := ⟨((675,540,300),(612,-645,-216),(-84,-360,837)),0,3,31⟩
/-- Rotation entry 2453 in the panel certificates modulo 61. -/
noncomputable def e61x2453 : Entry := ⟨((-456,-720,333),(-792,435,-144),(45,360,840)),0,3,59⟩
/-- Rotation entry 2454 in the panel certificates modulo 61. -/
noncomputable def e61x2454 : Entry := ⟨((431,770,242),(-242,385,-794),(770,-310,-385)),1,3,11⟩
/-- Rotation entry 2455 in the panel certificates modulo 61. -/
noncomputable def e61x2455 : Entry := ⟨((360,-780,315),(-45,-360,-840),(-840,-315,180)),0,0,59⟩
/-- Rotation entry 2456 in the panel certificates modulo 61. -/
noncomputable def e61x2456 : Entry := ⟨((670,385,490),(385,310,-770),(490,-770,-65)),1,0,24⟩
/-- Rotation entry 2457 in the panel certificates modulo 61. -/
noncomputable def e61x2457 : Entry := ⟨((-610,410,545),(-305,490,-710),(-610,-655,-190)),1,0,29⟩
/-- Rotation entry 2458 in the panel certificates modulo 61. -/
noncomputable def e61x2458 : Entry := ⟨((-10,785,470),(830,-190,335),(-385,-430,710)),1,0,31⟩
/-- Rotation entry 2459 in the panel certificates modulo 61. -/
noncomputable def e61x2459 : Entry := ⟨((-655,-490,410),(-190,710,545),(610,-305,610)),1,0,57⟩
/-- Rotation entry 2460 in the panel certificates modulo 61. -/
noncomputable def e61x2460 : Entry := ⟨((315,360,780),(648,-645,36),(564,540,-477)),0,3,51⟩
/-- Rotation entry 2461 in the panel certificates modulo 61. -/
noncomputable def e61x2461 : Entry := ⟨((483,180,756),(-756,315,408),(180,840,-315)),0,3,58⟩
/-- Rotation entry 2462 in the panel certificates modulo 61. -/
noncomputable def e61x2462 : Entry := ⟨((-360,840,45),(780,315,360),(-315,-180,840)),0,0,43⟩
/-- Rotation entry 2463 in the panel certificates modulo 61. -/
noncomputable def e61x2463 : Entry := ⟨((-770,-310,385),(-490,385,-670),(-65,770,490)),3,0,3⟩
/-- Rotation entry 2464 in the panel certificates modulo 61. -/
noncomputable def e61x2464 : Entry := ⟨((335,-470,710),(830,10,-385),(-190,-785,-430)),3,0,58⟩
/-- Rotation entry 2465 in the panel certificates modulo 61. -/
noncomputable def e61x2465 : Entry := ⟨((-99,-540,732),(-132,-720,-549),(-900,165,0)),0,3,1⟩
/-- Rotation entry 2466 in the panel certificates modulo 61. -/
noncomputable def e61x2466 : Entry := ⟨((819,0,408),(0,-915,0),(-408,0,819)),0,3,6⟩
/-- Rotation entry 2467 in the panel certificates modulo 61. -/
noncomputable def e61x2467 : Entry := ⟨((-531,720,-192),(720,435,-360),(192,360,819)),0,3,11⟩
/-- Rotation entry 2468 in the panel certificates modulo 61. -/
noncomputable def e61x2468 : Entry := ⟨((-900,0,165),(99,-732,540),(132,549,720)),0,4,6⟩
/-- Rotation entry 2469 in the panel certificates modulo 61. -/
noncomputable def e61x2469 : Entry := ⟨((410,610,545),(785,-122,-454),(230,-671,578)),3,6,6⟩
/-- Rotation entry 2470 in the panel certificates modulo 61. -/
noncomputable def e61x2470 : Entry := ⟨((-854,-122,305),(-305,610,-610),(122,671,610)),2,1,0⟩
/-- Rotation entry 2471 in the panel certificates modulo 61. -/
noncomputable def e61x2471 : Entry := ⟨((610,-122,671),(610,-305,-610),(-305,-854,122)),2,6,0⟩
/-- Rotation entry 2472 in the panel certificates modulo 61. -/
noncomputable def e61x2472 : Entry := ⟨((840,180,315),(360,-315,-780),(45,-840,360)),0,0,61⟩
/-- Rotation entry 2473 in the panel certificates modulo 61. -/
noncomputable def e61x2473 : Entry := ⟨((305,-490,710),(610,655,190),(610,-410,-545)),1,0,29⟩
/-- Rotation entry 2474 in the panel certificates modulo 61. -/
noncomputable def e61x2474 : Entry := ⟨((-290,70,865),(785,410,230),(-370,815,-190)),1,0,40⟩
/-- Rotation entry 2475 in the panel certificates modulo 61. -/
noncomputable def e61x2475 : Entry := ⟨((430,-785,190),(385,10,-830),(710,470,335)),1,0,52⟩
/-- Rotation entry 2476 in the panel certificates modulo 61. -/
noncomputable def e61x2476 : Entry := ⟨((335,-850,50),(-550,-175,710),(650,290,575)),1,0,62⟩
/-- Rotation entry 2477 in the panel certificates modulo 61. -/
noncomputable def e61x2477 : Entry := ⟨((165,720,540),(-252,564,-675),(864,27,-300)),0,1,2⟩
/-- Rotation entry 2478 in the panel certificates modulo 61. -/
noncomputable def e61x2478 : Entry := ⟨((-720,-435,360),(-333,-144,-840),(456,-792,-45)),0,1,11⟩
/-- Rotation entry 2479 in the panel certificates modulo 61. -/
noncomputable def e61x2479 : Entry := ⟨((-792,-456,-45),(435,-720,-360),(144,-333,840)),0,1,13⟩
/-- Rotation entry 2480 in the panel certificates modulo 61. -/
noncomputable def e61x2480 : Entry := ⟨((180,315,840),(756,408,-315),(483,-756,180)),0,1,54⟩
/-- Rotation entry 2481 in the panel certificates modulo 61. -/
noncomputable def e61x2481 : Entry := ⟨((-180,-840,315),(861,-252,-180),(252,261,840)),0,1,58⟩
/-- Rotation entry 2482 in the panel certificates modulo 61. -/
noncomputable def e61x2482 : Entry := ⟨((165,720,540),(-900,132,99),(0,-549,732)),0,6,2⟩
/-- Rotation entry 2483 in the panel certificates modulo 61. -/
noncomputable def e61x2483 : Entry := ⟨((175,-866,238),(290,-175,-850),(850,238,241)),1,6,13⟩
/-- Rotation entry 2484 in the panel certificates modulo 61. -/
noncomputable def e61x2484 : Entry := ⟨((540,-360,645),(-165,720,540),(720,435,-360)),0,0,11⟩
/-- Rotation entry 2485 in the panel certificates modulo 61. -/
noncomputable def e61x2485 : Entry := ⟨((650,-550,335),(575,710,50),(290,-175,-850)),1,0,13⟩
/-- Rotation entry 2486 in the panel certificates modulo 61. -/
noncomputable def e61x2486 : Entry := ⟨((-830,-335,190),(-385,710,-430),(-10,470,785)),1,0,48⟩
/-- Rotation entry 2487 in the panel certificates modulo 61. -/
noncomputable def e61x2487 : Entry := ⟨((-84,-612,675),(-360,645,540),(-837,-216,-300)),0,1,16⟩
/-- Rotation entry 2488 in the panel certificates modulo 61. -/
noncomputable def e61x2488 : Entry := ⟨((-720,-165,540),(-360,-540,-645),(-435,720,-360)),0,0,14⟩
/-- Rotation entry 2489 in the panel certificates modulo 61. -/
noncomputable def e61x2489 : Entry := ⟨((610,190,655),(610,-545,-410),(305,710,-490)),1,0,30⟩
/-- Rotation entry 2490 in the panel certificates modulo 61. -/
noncomputable def e61x2490 : Entry := ⟨((-190,-430,785),(335,710,470),(-830,385,10)),1,0,55⟩
/-- Rotation entry 2491 in the panel certificates modulo 61. -/
noncomputable def e61x2491 : Entry := ⟨((-710,-575,50),(-550,650,-335),(-175,290,850)),2,0,3⟩
/-- Rotation entry 2492 in the panel certificates modulo 61. -/
noncomputable def e61x2492 : Entry := ⟨((890,-190,-95),(-190,-895,10),(95,-10,910)),2,0,13⟩
/-- Rotation entry 2493 in the panel certificates modulo 61. -/
noncomputable def e61x2493 : Entry := ⟨((290,-850,175),(-650,-335,-550),(-575,-50,710)),2,0,16⟩
/-- Rotation entry 2494 in the panel certificates modulo 61. -/
noncomputable def e61x2494 : Entry := ⟨((-305,490,710),(-610,410,-545),(-610,-655,190)),2,0,30⟩
/-- Rotation entry 2495 in the panel certificates modulo 61. -/
noncomputable def e61x2495 : Entry := ⟨((-610,305,610),(-190,710,-545),(655,490,410)),2,0,39⟩
/-- Rotation entry 2496 in the panel certificates modulo 61. -/
noncomputable def e61x2496 : Entry := ⟨((710,-430,385),(335,-190,-830),(470,785,10)),2,0,48⟩
/-- Rotation entry 2497 in the panel certificates modulo 61. -/
noncomputable def e61x2497 : Entry := ⟨((610,610,305),(-545,190,710),(410,-655,490)),2,0,54⟩
/-- Rotation entry 2498 in the panel certificates modulo 61. -/
noncomputable def e61x2498 : Entry := ⟨((252,-564,675),(-864,-27,300),(-165,-720,-540)),0,1,2⟩
/-- Rotation entry 2499 in the panel certificates modulo 61. -/
noncomputable def e61x2499 : Entry := ⟨((675,-300,540),(-84,-837,-360),(-612,-216,645)),0,1,33⟩
/-- Rotation entry 2500 in the panel certificates modulo 61. -/
noncomputable def e61x2500 : Entry := ⟨((-648,36,645),(-315,780,-360),(-564,-477,-540)),0,1,55⟩
/-- Rotation entry 2501 in the panel certificates modulo 61. -/
noncomputable def e61x2501 : Entry := ⟨((-494,-17,770),(70,910,65),(-767,94,-490)),2,1,31⟩
/-- Rotation entry 2502 in the panel certificates modulo 61. -/
noncomputable def e61x2502 : Entry := ⟨((-610,305,610),(305,854,-122),(-610,122,-671)),2,6,0⟩
/-- Rotation entry 2503 in the panel certificates modulo 61. -/
noncomputable def e61x2503 : Entry := ⟨((-122,-671,610),(854,122,305),(305,-610,-610)),1,1,0⟩
/-- Rotation entry 2504 in the panel certificates modulo 61. -/
noncomputable def e61x2504 : Entry := ⟨((610,-305,610),(-305,-854,-122),(-610,122,671)),1,5,0⟩
/-- Rotation entry 2505 in the panel certificates modulo 61. -/
noncomputable def e61x2505 : Entry := ⟨((-895,-190,10),(10,-95,-910),(190,-890,95)),2,0,2⟩
/-- Rotation entry 2506 in the panel certificates modulo 61. -/
noncomputable def e61x2506 : Entry := ⟨((370,-785,290),(815,410,70),(-190,230,865)),2,0,21⟩
/-- Rotation entry 2507 in the panel certificates modulo 61. -/
noncomputable def e61x2507 : Entry := ⟨((-190,-865,-230),(-370,290,-785),(-815,70,410)),2,0,26⟩
/-- Rotation entry 2508 in the panel certificates modulo 61. -/
noncomputable def e61x2508 : Entry := ⟨((-70,-910,-65),(-65,70,-910),(-910,65,70)),2,0,31⟩
/-- Rotation entry 2509 in the panel certificates modulo 61. -/
noncomputable def e61x2509 : Entry := ⟨((-165,-900,0),(720,-132,549),(-540,99,732)),0,5,1⟩
/-- Rotation entry 2510 in the panel certificates modulo 61. -/
noncomputable def e61x2510 : Entry := ⟨((-540,-675,300),(-645,612,216),(360,84,837)),0,5,33⟩
/-- Rotation entry 2511 in the panel certificates modulo 61. -/
noncomputable def e61x2511 : Entry := ⟨((190,529,722),(95,722,-554),(-890,190,95)),2,5,13⟩
/-- Rotation entry 2512 in the panel certificates modulo 61. -/
noncomputable def e61x2512 : Entry := ⟨((-190,-895,10),(890,-190,-95),(-95,10,-910)),2,0,13⟩
/-- Rotation entry 2513 in the panel certificates modulo 61. -/
noncomputable def e61x2513 : Entry := ⟨((-360,-540,645),(720,165,540),(-435,720,360)),0,0,13⟩
/-- Rotation entry 2514 in the panel certificates modulo 61. -/
noncomputable def e61x2514 : Entry := ⟨((370,190,815),(-785,-230,410),(290,-865,70)),2,0,44⟩
/-- Rotation entry 2515 in the panel certificates modulo 61. -/
noncomputable def e61x2515 : Entry := ⟨((-290,-575,650),(-850,50,-335),(175,-710,-550)),2,0,42⟩
/-- Rotation entry 2516 in the panel certificates modulo 61. -/
noncomputable def e61x2516 : Entry := ⟨((470,-367,694),(785,230,-410),(-10,806,433)),2,5,44⟩
/-- Rotation entry 2517 in the panel certificates modulo 61. -/
noncomputable def e61x2517 : Entry := ⟨((-645,360,-540),(-540,-720,165),(360,-435,-720)),0,0,24⟩
/-- Rotation entry 2518 in the panel certificates modulo 61. -/
noncomputable def e61x2518 : Entry := ⟨((840,-360,-45),(-180,-315,-840),(315,780,-360)),0,0,54⟩
/-- Rotation entry 2519 in the panel certificates modulo 61. -/
noncomputable def e61x2519 : Entry := ⟨((785,290,370),(-410,70,815),(-230,865,-190)),2,0,11⟩
/-- Rotation entry 2520 in the panel certificates modulo 61. -/
noncomputable def e61x2520 : Entry := ⟨((-95,10,-910),(-890,190,95),(190,895,-10)),2,0,13⟩
/-- Rotation entry 2521 in the panel certificates modulo 61. -/
noncomputable def e61x2521 : Entry := ⟨((610,-305,-610),(-655,-490,-410),(-190,710,-545)),2,0,39⟩
/-- Rotation entry 2522 in the panel certificates modulo 61. -/
noncomputable def e61x2522 : Entry := ⟨((-671,122,-610),(-122,854,305),(610,305,-610)),4,1,0⟩
/-- Rotation entry 2523 in the panel certificates modulo 61. -/
noncomputable def e61x2523 : Entry := ⟨((315,-780,-360),(-840,-360,45),(-180,315,-840)),0,0,41⟩
/-- Rotation entry 2524 in the panel certificates modulo 61. -/
noncomputable def e61x2524 : Entry := ⟨((180,315,-840),(840,-360,45),(-315,-780,-360)),0,0,44⟩
/-- Rotation entry 2525 in the panel certificates modulo 61. -/
noncomputable def e61x2525 : Entry := ⟨((-10,-95,-910),(-895,190,-10),(-190,-890,95)),3,0,11⟩
/-- Rotation entry 2526 in the panel certificates modulo 61. -/
noncomputable def e61x2526 : Entry := ⟨((385,-10,-830),(-430,-785,-190),(-710,470,-335)),3,0,39⟩
/-- Rotation entry 2527 in the panel certificates modulo 61. -/
noncomputable def e61x2527 : Entry := ⟨((865,290,70),(190,-370,-815),(-230,785,-410)),3,0,42⟩
/-- Rotation entry 2528 in the panel certificates modulo 61. -/
noncomputable def e61x2528 : Entry := ⟨((-785,410,-230),(370,815,190),(290,70,-865)),3,0,51⟩
/-- Rotation entry 2529 in the panel certificates modulo 61. -/
noncomputable def e61x2529 : Entry := ⟨((315,-180,-840),(-756,-483,-180),(-408,756,-315)),0,1,56⟩
/-- Rotation entry 2530 in the panel certificates modulo 61. -/
noncomputable def e61x2530 : Entry := ⟨((-385,490,-670),(-770,65,490),(-310,-770,-385)),3,0,13⟩
/-- Rotation entry 2531 in the panel certificates modulo 61. -/
noncomputable def e61x2531 : Entry := ⟨((-575,50,-710),(-650,335,550),(290,850,-175)),3,0,17⟩
/-- Rotation entry 2532 in the panel certificates modulo 61. -/
noncomputable def e61x2532 : Entry := ⟨((-470,335,-710),(-785,-190,430),(-10,-830,-385)),3,0,61⟩
/-- Rotation entry 2533 in the panel certificates modulo 61. -/
noncomputable def e61x2533 : Entry := ⟨((910,95,10),(10,-190,895),(-95,890,190)),3,0,24⟩
/-- Rotation entry 2534 in the panel certificates modulo 61. -/
noncomputable def e61x2534 : Entry := ⟨((335,-650,-550),(50,-575,710),(-850,-290,-175)),3,0,25⟩
/-- Rotation entry 2535 in the panel certificates modulo 61. -/
noncomputable def e61x2535 : Entry := ⟨((290,70,-865),(370,815,190),(-785,410,-230)),3,0,51⟩
/-- Rotation entry 2536 in the panel certificates modulo 61. -/
noncomputable def e61x2536 : Entry := ⟨((385,830,10),(-430,190,785),(710,-335,470)),3,0,53⟩
/-- Rotation entry 2537 in the panel certificates modulo 61. -/
noncomputable def e61x2537 : Entry := ⟨((-144,-435,-792),(-333,-720,456),(-840,360,-45)),0,2,44⟩
/-- Rotation entry 2538 in the panel certificates modulo 61. -/
noncomputable def e61x2538 : Entry := ⟨((815,-410,-70),(-190,-230,-865),(370,785,-290)),3,0,28⟩
/-- Rotation entry 2539 in the panel certificates modulo 61. -/
noncomputable def e61x2539 : Entry := ⟨((-122,-610,-671),(-854,305,-122),(-305,-610,610)),3,2,0⟩
/-- Rotation entry 2540 in the panel certificates modulo 61. -/
noncomputable def e61x2540 : Entry := ⟨((-815,-70,-410),(190,-865,-230),(370,290,-785)),3,0,23⟩
/-- Rotation entry 2541 in the panel certificates modulo 61. -/
noncomputable def e61x2541 : Entry := ⟨((410,490,-655),(-610,-305,-610),(-545,710,190)),3,0,40⟩
/-- Rotation entry 2542 in the panel certificates modulo 61. -/
noncomputable def e61x2542 : Entry := ⟨((190,710,-545),(-610,-305,-610),(-655,490,410)),3,0,46⟩
/-- Rotation entry 2543 in the panel certificates modulo 61. -/
noncomputable def e61x2543 : Entry := ⟨((-305,610,-610),(-854,-122,305),(-122,-671,-610)),2,1,0⟩
/-- Rotation entry 2544 in the panel certificates modulo 61. -/
noncomputable def e61x2544 : Entry := ⟨((-290,650,-575),(175,-550,-710),(850,335,-50)),3,0,52⟩
/-- Rotation entry 2545 in the panel certificates modulo 61. -/
noncomputable def e61x2545 : Entry := ⟨((483,-756,-180),(756,408,315),(180,315,-840)),0,1,44⟩
/-- Rotation entry 2546 in the panel certificates modulo 61. -/
noncomputable def e61x2546 : Entry := ⟨((-305,610,-610),(-122,-671,-610),(-854,-122,305)),2,1,0⟩
/-- Rotation entry 2547 in the panel certificates modulo 61. -/
noncomputable def e61x2547 : Entry := ⟨((720,-165,-540),(435,720,360),(-360,540,-645)),0,0,20⟩
/-- Rotation entry 2548 in the panel certificates modulo 61. -/
noncomputable def e61x2548 : Entry := ⟨((-490,385,-670),(-770,-310,385),(65,-770,-490)),3,0,3⟩
/-- Rotation entry 2549 in the panel certificates modulo 61. -/
noncomputable def e61x2549 : Entry := ⟨((710,175,-550),(-50,-850,-335),(-575,290,-650)),3,0,54⟩
/-- Rotation entry 2550 in the panel certificates modulo 61. -/
noncomputable def e61x2550 : Entry := ⟨((-861,252,-180),(-180,-840,-315),(252,261,-840)),0,1,40⟩
/-- Rotation entry 2551 in the panel certificates modulo 61. -/
noncomputable def e61x2551 : Entry := ⟨((780,-360,-315),(99,-468,780),(-468,-699,-360)),0,1,52⟩
/-- Rotation entry 2552 in the panel certificates modulo 61. -/
noncomputable def e61x2552 : Entry := ⟨((694,575,-158),(242,-50,881),(-545,710,190)),3,2,40⟩
/-- Rotation entry 2553 in the panel certificates modulo 61. -/
noncomputable def e61x2553 : Entry := ⟨((190,-430,-785),(830,385,-10),(335,-710,470)),3,0,44⟩
/-- Rotation entry 2554 in the panel certificates modulo 61. -/
noncomputable def e61x2554 : Entry := ⟨((-335,-190,-830),(-710,-430,385),(-470,785,10)),3,0,49⟩
/-- Rotation entry 2555 in the panel certificates modulo 61. -/
noncomputable def e61x2555 : Entry := ⟨((122,854,-305),(671,122,610),(-610,305,610)),2,4,0⟩
/-- Rotation entry 2556 in the panel certificates modulo 61. -/
noncomputable def e61x2556 : Entry := ⟨((-675,-540,-300),(540,-300,-675),(-300,675,-540)),0,0,31⟩
/-- Rotation entry 2557 in the panel certificates modulo 61. -/
noncomputable def e61x2557 : Entry := ⟨((-840,45,-360),(180,840,-315),(-315,360,780)),0,0,58⟩
/-- Rotation entry 2558 in the panel certificates modulo 61. -/
noncomputable def e61x2558 : Entry := ⟨((-385,490,-670),(770,-65,-490),(-310,-770,-385)),3,0,13⟩
/-- Rotation entry 2559 in the panel certificates modulo 61. -/
noncomputable def e61x2559 : Entry := ⟨((-490,-65,770),(670,-490,385),(-385,-770,-310)),3,0,21⟩
/-- Rotation entry 2560 in the panel certificates modulo 61. -/
noncomputable def e61x2560 : Entry := ⟨((-850,175,290),(-50,710,-575),(-335,-550,-650)),3,0,27⟩
/-- Rotation entry 2561 in the panel certificates modulo 61. -/
noncomputable def e61x2561 : Entry := ⟨((65,70,-910),(-70,910,65),(-910,-65,-70)),3,0,34⟩
/-- Rotation entry 2562 in the panel certificates modulo 61. -/
noncomputable def e61x2562 : Entry := ⟨((-410,785,-230),(70,290,865),(-815,-370,190)),3,0,38⟩
/-- Rotation entry 2563 in the panel certificates modulo 61. -/
noncomputable def e61x2563 : Entry := ⟨((-850,-50,335),(175,710,550),(-290,575,-650)),3,0,43⟩
/-- Rotation entry 2564 in the panel certificates modulo 61. -/
noncomputable def e61x2564 : Entry := ⟨((-190,-815,-370),(865,-70,-290),(-230,410,-785)),3,0,57⟩
/-- Rotation entry 2565 in the panel certificates modulo 61. -/
noncomputable def e61x2565 : Entry := ⟨((-785,-190,430),(470,-335,710),(10,830,385)),3,0,61⟩
/-- Rotation entry 2566 in the panel certificates modulo 61. -/
noncomputable def e61x2566 : Entry := ⟨((-621,672,0),(0,0,915),(-672,-621,0)),0,1,1⟩
/-- Rotation entry 2567 in the panel certificates modulo 61. -/
noncomputable def e61x2567 : Entry := ⟨((-720,540,-165),(132,-99,-900),(-549,-732,0)),0,1,17⟩
/-- Rotation entry 2568 in the panel certificates modulo 61. -/
noncomputable def e61x2568 : Entry := ⟨((-549,-132,-720),(732,-99,-540),(0,-900,165)),0,1,29⟩
/-- Rotation entry 2569 in the panel certificates modulo 61. -/
noncomputable def e61x2569 : Entry := ⟨((-837,84,360),(300,675,540),(216,-612,645)),0,1,47⟩
/-- Rotation entry 2570 in the panel certificates modulo 61. -/
noncomputable def e61x2570 : Entry := ⟨((-45,-360,-840),(-216,-813,360),(-888,216,-45)),0,1,59⟩
/-- Rotation entry 2571 in the panel certificates modulo 61. -/
noncomputable def e61x2571 : Entry := ⟨((0,-549,-732),(-165,-720,540),(-900,132,-99)),0,5,3⟩
/-- Rotation entry 2572 in the panel certificates modulo 61. -/
noncomputable def e61x2572 : Entry := ⟨((-720,-549,-132),(165,0,-900),(540,-732,99)),0,5,7⟩
/-- Rotation entry 2573 in the panel certificates modulo 61. -/
noncomputable def e61x2573 : Entry := ⟨((165,-540,-720),(0,732,-549),(-900,-99,-132)),0,5,9⟩
/-- Rotation entry 2574 in the panel certificates modulo 61. -/
noncomputable def e61x2574 : Entry := ⟨((-720,-564,-27),(540,-675,-300),(-165,252,-864)),0,5,48⟩
/-- Rotation entry 2575 in the panel certificates modulo 61. -/
noncomputable def e61x2575 : Entry := ⟨((-721,-278,-490),(122,-854,305),(550,-175,-710)),3,1,37⟩
/-- Rotation entry 2576 in the panel certificates modulo 61. -/
noncomputable def e61x2576 : Entry := ⟨((-335,-778,346),(-470,479,622),(-710,50,-575)),3,5,8⟩
/-- Rotation entry 2577 in the panel certificates modulo 61. -/
noncomputable def e61x2577 : Entry := ⟨((175,-850,-290),(550,335,-650),(-710,50,-575)),3,0,8⟩
/-- Rotation entry 2578 in the panel certificates modulo 61. -/
noncomputable def e61x2578 : Entry := ⟨((-675,-300,540),(564,27,720),(252,-864,-165)),0,1,32⟩
/-- Rotation entry 2579 in the panel certificates modulo 61. -/
noncomputable def e61x2579 : Entry := ⟨((-675,300,540),(84,837,-360),(-612,-216,-645)),0,1,49⟩
/-- Rotation entry 2580 in the panel certificates modulo 61. -/
noncomputable def e61x2580 : Entry := ⟨((-192,531,-720),(-360,-720,-435),(-819,192,360)),0,4,22⟩
/-- Rotation entry 2581 in the panel certificates modulo 61. -/
noncomputable def e61x2581 : Entry := ⟨((-710,50,575),(175,-850,290),(550,335,650)),4,0,9⟩
/-- Rotation entry 2582 in the panel certificates modulo 61. -/
noncomputable def e61x2582 : Entry := ⟨((410,490,655),(-610,-305,610),(545,-710,190)),4,0,58⟩
/-- Rotation entry 2583 in the panel certificates modulo 61. -/
noncomputable def e61x2583 : Entry := ⟨((-549,732,0),(-132,-99,900),(720,540,165)),0,4,15⟩
/-- Rotation entry 2584 in the panel certificates modulo 61. -/
noncomputable def e61x2584 : Entry := ⟨((-165,900,0),(720,132,-549),(540,99,732)),0,5,12⟩
/-- Rotation entry 2585 in the panel certificates modulo 61. -/
noncomputable def e61x2585 : Entry := ⟨((-780,477,36),(315,564,-648),(360,540,645)),0,5,14⟩
/-- Rotation entry 2586 in the panel certificates modulo 61. -/
noncomputable def e61x2586 : Entry := ⟨((45,792,456),(-360,435,-720),(840,144,-333)),0,5,23⟩
/-- Rotation entry 2587 in the panel certificates modulo 61. -/
noncomputable def e61x2587 : Entry := ⟨((360,837,-84),(-645,216,-612),(540,-300,-675)),0,5,31⟩
/-- Rotation entry 2588 in the panel certificates modulo 61. -/
noncomputable def e61x2588 : Entry := ⟨((180,861,-252),(-315,-180,-840),(-840,252,261)),0,5,53⟩
/-- Rotation entry 2589 in the panel certificates modulo 61. -/
noncomputable def e61x2589 : Entry := ⟨((-435,720,-360),(360,-192,-819),(720,531,192)),0,6,14⟩
/-- Rotation entry 2590 in the panel certificates modulo 61. -/
noncomputable def e61x2590 : Entry := ⟨((360,819,-192),(720,-192,531),(-435,360,720)),0,6,15⟩
/-- Rotation entry 2591 in the panel certificates modulo 61. -/
noncomputable def e61x2591 : Entry := ⟨((540,720,165),(675,-564,252),(300,-27,-864)),0,6,23⟩
/-- Rotation entry 2592 in the panel certificates modulo 61. -/
noncomputable def e61x2592 : Entry := ⟨((-540,300,675),(-165,-864,252),(720,27,564)),0,6,31⟩
/-- Rotation entry 2593 in the panel certificates modulo 61. -/
noncomputable def e61x2593 : Entry := ⟨((-95,554,722),(-190,-722,529),(-890,95,-190)),4,5,16⟩
/-- Rotation entry 2594 in the panel certificates modulo 61. -/
noncomputable def e61x2594 : Entry := ⟨((-122,854,305),(-671,122,-610),(-610,-305,610)),4,1,0⟩
/-- Rotation entry 2595 in the panel certificates modulo 61. -/
noncomputable def e61x2595 : Entry := ⟨((252,-675,-564),(-165,540,-720),(864,300,27)),0,2,8⟩
/-- Rotation entry 2596 in the panel certificates modulo 61. -/
noncomputable def e61x2596 : Entry := ⟨((-216,-837,300),(-645,360,540),(612,84,675)),0,4,23⟩
/-- Rotation entry 2597 in the panel certificates modulo 61. -/
noncomputable def e61x2597 : Entry := ⟨((-122,-671,-610),(-305,610,-610),(854,122,-305)),2,1,0⟩
/-- Rotation entry 2598 in the panel certificates modulo 61. -/
noncomputable def e61x2598 : Entry := ⟨((-410,-815,-70),(-785,370,290),(230,-190,865)),2,0,4⟩
/-- Rotation entry 2599 in the panel certificates modulo 61. -/
noncomputable def e61x2599 : Entry := ⟨((335,-850,-50),(650,290,-575),(-550,-175,-710)),2,0,36⟩
/-- Rotation entry 2600 in the panel certificates modulo 61. -/
noncomputable def e61x2600 : Entry := ⟨((-335,-710,470),(830,-385,10),(-190,-430,-785)),2,0,41⟩
/-- Rotation entry 2601 in the panel certificates modulo 61. -/
noncomputable def e61x2601 : Entry := ⟨((-385,-830,10),(710,-335,-470),(-430,190,-785)),4,0,43⟩
/-- Rotation entry 2602 in the panel certificates modulo 61. -/
noncomputable def e61x2602 : Entry := ⟨((-531,-720,192),(-192,360,819),(720,-435,360)),0,2,2⟩
/-- Rotation entry 2603 in the panel certificates modulo 61. -/
noncomputable def e61x2603 : Entry := ⟨((-612,-675,84),(-216,300,837),(-645,540,-360)),0,2,22⟩
/-- Rotation entry 2604 in the panel certificates modulo 61. -/
noncomputable def e61x2604 : Entry := ⟨((360,-840,-45),(813,360,-216),(-216,-45,-888)),0,2,43⟩
/-- Rotation entry 2605 in the panel certificates modulo 61. -/
noncomputable def e61x2605 : Entry := ⟨((-165,-540,720),(-864,300,27),(-252,-675,-564)),0,3,5⟩
/-- Rotation entry 2606 in the panel certificates modulo 61. -/
noncomputable def e61x2606 : Entry := ⟨((99,-540,-732),(900,165,0),(-132,720,-549)),0,3,12⟩
/-- Rotation entry 2607 in the panel certificates modulo 61. -/
noncomputable def e61x2607 : Entry := ⟨((144,-435,-792),(840,360,-45),(333,-720,456)),0,3,41⟩
/-- Rotation entry 2608 in the panel certificates modulo 61. -/
noncomputable def e61x2608 : Entry := ⟨((-27,-720,-564),(864,165,-252),(300,-540,675)),0,3,49⟩
/-- Rotation entry 2609 in the panel certificates modulo 61. -/
noncomputable def e61x2609 : Entry := ⟨((180,-315,-840),(-861,180,-252),(-252,-840,261)),0,3,55⟩
/-- Rotation entry 2610 in the panel certificates modulo 61. -/
noncomputable def e61x2610 : Entry := ⟨((-641,-650,62),(370,-290,785),(538,-575,-466)),2,2,26⟩
/-- Rotation entry 2611 in the panel certificates modulo 61. -/
noncomputable def e61x2611 : Entry := ⟨((-161,-70,-898),(850,290,-175),(298,-865,14)),4,2,26⟩
/-- Rotation entry 2612 in the panel certificates modulo 61. -/
noncomputable def e61x2612 : Entry := ⟨((-430,-710,385),(742,-175,506),(319,-550,-658)),4,2,31⟩
/-- Rotation entry 2613 in the panel certificates modulo 61. -/
noncomputable def e61x2613 : Entry := ⟨((-655,-490,-410),(610,-305,-610),(190,-710,545)),2,0,39⟩
/-- Rotation entry 2614 in the panel certificates modulo 61. -/
noncomputable def e61x2614 : Entry := ⟨((305,-610,610),(710,-190,-545),(-490,-655,-410)),2,0,62⟩
/-- Rotation entry 2615 in the panel certificates modulo 61. -/
noncomputable def e61x2615 : Entry := ⟨((-645,-540,-360),(-648,564,315),(36,477,-780)),0,4,28⟩
/-- Rotation entry 2616 in the panel certificates modulo 61. -/
noncomputable def e61x2616 : Entry := ⟨((0,-900,165),(549,-132,-720),(-732,-99,-540)),0,4,29⟩
/-- Rotation entry 2617 in the panel certificates modulo 61. -/
noncomputable def e61x2617 : Entry := ⟨((-10,-910,95),(895,10,190),(-190,95,890)),1,0,8⟩
/-- Rotation entry 2618 in the panel certificates modulo 61. -/
noncomputable def e61x2618 : Entry := ⟨((720,-360,435),(192,819,360),(-531,-192,720)),0,4,9⟩
/-- Rotation entry 2619 in the panel certificates modulo 61. -/
noncomputable def e61x2619 : Entry := ⟨((165,-720,540),(0,549,732),(900,132,-99)),0,5,10⟩
/-- Rotation entry 2620 in the panel certificates modulo 61. -/
noncomputable def e61x2620 : Entry := ⟨((-815,70,-410),(190,865,-230),(-370,290,785)),1,0,25⟩
/-- Rotation entry 2621 in the panel certificates modulo 61. -/
noncomputable def e61x2621 : Entry := ⟨((-545,-710,190),(-410,490,655),(610,-305,610)),1,0,51⟩
/-- Rotation entry 2622 in the panel certificates modulo 61. -/
noncomputable def e61x2622 : Entry := ⟨((-132,-720,-549),(99,540,-732),(900,-165,0)),0,3,1⟩
/-- Rotation entry 2623 in the panel certificates modulo 61. -/
noncomputable def e61x2623 : Entry := ⟨((-864,-300,27),(-252,675,-564),(-165,540,720)),0,3,9⟩
/-- Rotation entry 2624 in the panel certificates modulo 61. -/
noncomputable def e61x2624 : Entry := ⟨((144,-840,333),(792,-45,-456),(435,360,720)),0,3,18⟩
/-- Rotation entry 2625 in the panel certificates modulo 61. -/
noncomputable def e61x2625 : Entry := ⟨((-819,-360,192),(-360,435,-720),(192,-720,-531)),0,3,23⟩
/-- Rotation entry 2626 in the panel certificates modulo 61. -/
noncomputable def e61x2626 : Entry := ⟨((-888,45,-216),(-216,-360,813),(45,-840,-360)),0,3,35⟩
/-- Rotation entry 2627 in the panel certificates modulo 61. -/
noncomputable def e61x2627 : Entry := ⟨((-813,360,-216),(-216,45,888),(-360,-840,-45)),0,3,42⟩
/-- Rotation entry 2628 in the panel certificates modulo 61. -/
noncomputable def e61x2628 : Entry := ⟨((-180,-315,840),(861,180,252),(-252,840,261)),0,3,44⟩
/-- Rotation entry 2629 in the panel certificates modulo 61. -/
noncomputable def e61x2629 : Entry := ⟨((564,-720,-27),(-252,-165,-864),(-675,-540,300)),0,3,50⟩
/-- Rotation entry 2630 in the panel certificates modulo 61. -/
noncomputable def e61x2630 : Entry := ⟨((-190,-895,-10),(-95,10,910),(-890,190,-95)),1,0,14⟩
/-- Rotation entry 2631 in the panel certificates modulo 61. -/
noncomputable def e61x2631 : Entry := ⟨((-650,-335,550),(-575,-50,-710),(290,-850,-175)),1,0,15⟩
/-- Rotation entry 2632 in the panel certificates modulo 61. -/
noncomputable def e61x2632 : Entry := ⟨((-850,290,-175),(335,650,-550),(-50,-575,-710)),1,0,23⟩
/-- Rotation entry 2633 in the panel certificates modulo 61. -/
noncomputable def e61x2633 : Entry := ⟨((-410,-230,-785),(-815,190,370),(-70,-865,290)),1,0,37⟩
/-- Rotation entry 2634 in the panel certificates modulo 61. -/
noncomputable def e61x2634 : Entry := ⟨((-370,290,785),(190,865,-230),(-815,70,-410)),1,0,25⟩
/-- Rotation entry 2635 in the panel certificates modulo 61. -/
noncomputable def e61x2635 : Entry := ⟨((-865,-70,290),(-190,815,-370),(230,410,785)),1,0,46⟩
/-- Rotation entry 2636 in the panel certificates modulo 61. -/
noncomputable def e61x2636 : Entry := ⟨((95,-910,10),(190,10,-895),(-890,-95,-190)),2,0,18⟩
/-- Rotation entry 2637 in the panel certificates modulo 61. -/
noncomputable def e61x2637 : Entry := ⟨((305,-610,610),(490,-410,-655),(-710,-545,-190)),2,0,38⟩
/-- Rotation entry 2638 in the panel certificates modulo 61. -/
noncomputable def e61x2638 : Entry := ⟨((-290,-575,650),(850,-50,335),(175,-710,-550)),2,0,42⟩
/-- Rotation entry 2639 in the panel certificates modulo 61. -/
noncomputable def e61x2639 : Entry := ⟨((-230,-410,785),(-190,815,370),(-865,-70,-290)),2,0,52⟩
/-- Rotation entry 2640 in the panel certificates modulo 61. -/
noncomputable def e61x2640 : Entry := ⟨((-27,-864,-300),(720,165,-540),(-564,252,-675)),0,4,14⟩
/-- Rotation entry 2641 in the panel certificates modulo 61. -/
noncomputable def e61x2641 : Entry := ⟨((-360,-645,540),(-84,612,675),(-837,216,-300)),0,4,18⟩
/-- Rotation entry 2642 in the panel certificates modulo 61. -/
noncomputable def e61x2642 : Entry := ⟨((-564,27,720),(252,864,165),(-675,300,-540)),0,4,33⟩
/-- Rotation entry 2643 in the panel certificates modulo 61. -/
noncomputable def e61x2643 : Entry := ⟨((-477,-564,-540),(780,-315,-360),(36,-648,645)),0,4,42⟩
/-- Rotation entry 2644 in the panel certificates modulo 61. -/
noncomputable def e61x2644 : Entry := ⟨((216,-888,-45),(-360,-45,-840),(-813,-216,360)),0,4,52⟩
/-- Rotation entry 2645 in the panel certificates modulo 61. -/
noncomputable def e61x2645 : Entry := ⟨((-45,360,840),(888,216,-45),(216,-813,360)),0,4,62⟩
/-- Rotation entry 2646 in the panel certificates modulo 61. -/
noncomputable def e61x2646 : Entry := ⟨((-315,-360,-780),(-780,468,99),(-360,-699,468)),0,5,51⟩
/-- Rotation entry 2647 in the panel certificates modulo 61. -/
noncomputable def e61x2647 : Entry := ⟨((-490,-751,182),(655,-518,-374),(410,-70,815)),1,5,10⟩
/-- Rotation entry 2648 in the panel certificates modulo 61. -/
noncomputable def e61x2648 : Entry := ⟨((-346,-847,10),(353,-154,-830),(770,-310,385)),2,4,10⟩
/-- Rotation entry 2649 in the panel certificates modulo 61. -/
noncomputable def e61x2649 : Entry := ⟨((734,-337,430),(290,-370,-785),(-463,-766,190)),2,4,17⟩
/-- Rotation entry 2650 in the panel certificates modulo 61. -/
noncomputable def e61x2650 : Entry := ⟨((122,854,305),(-610,305,-610),(671,122,-610)),1,4,0⟩
/-- Rotation entry 2651 in the panel certificates modulo 61. -/
noncomputable def e61x2651 : Entry := ⟨((-310,385,770),(-385,670,-490),(770,490,65)),3,0,18⟩
/-- Rotation entry 2652 in the panel certificates modulo 61. -/
noncomputable def e61x2652 : Entry := ⟨((-370,-290,785),(190,-865,-230),(815,70,410)),3,0,23⟩
/-- Rotation entry 2653 in the panel certificates modulo 61. -/
noncomputable def e61x2653 : Entry := ⟨((-70,910,65),(65,70,-910),(-910,-65,-70)),3,0,34⟩
/-- Rotation entry 2654 in the panel certificates modulo 61. -/
noncomputable def e61x2654 : Entry := ⟨((830,190,335),(385,-430,-710),(10,785,-470)),3,0,47⟩
/-- Rotation entry 2655 in the panel certificates modulo 61. -/
noncomputable def e61x2655 : Entry := ⟨((-360,-315,780),(-699,-360,-468),(-468,780,99)),0,3,38⟩
/-- Rotation entry 2656 in the panel certificates modulo 61. -/
noncomputable def e61x2656 : Entry := ⟨((648,645,36),(-315,360,-780),(-564,540,477)),0,3,40⟩
/-- Rotation entry 2657 in the panel certificates modulo 61. -/
noncomputable def e61x2657 : Entry := ⟨((-840,45,360),(-144,792,-435),(333,456,720)),0,4,40⟩
/-- Rotation entry 2658 in the panel certificates modulo 61. -/
noncomputable def e61x2658 : Entry := ⟨((300,216,837),(675,-612,-84),(540,645,-360)),0,6,9⟩
/-- Rotation entry 2659 in the panel certificates modulo 61. -/
noncomputable def e61x2659 : Entry := ⟨((850,290,175),(161,70,-898),(-298,865,14)),3,3,25⟩
/-- Rotation entry 2660 in the panel certificates modulo 61. -/
noncomputable def e61x2660 : Entry := ⟨((734,463,290),(430,-190,-785),(-337,766,-370)),3,4,53⟩
/-- Rotation entry 2661 in the panel certificates modulo 61. -/
noncomputable def e61x2661 : Entry := ⟨((-315,840,-180),(756,180,-483),(408,315,756)),0,3,57⟩
/-- Rotation entry 2662 in the panel certificates modulo 61. -/
noncomputable def e61x2662 : Entry := ⟨((780,360,315),(468,-699,-360),(99,468,-780)),0,4,57⟩
/-- Rotation entry 2663 in the panel certificates modulo 61. -/
noncomputable def e61x2663 : Entry := ⟨((180,861,252),(315,180,-840),(-840,252,-261)),0,6,43⟩
/-- Rotation entry 2664 in the panel certificates modulo 61. -/
noncomputable def e61x2664 : Entry := ⟨((314,223,830),(127,-886,190),(-850,-50,335)),3,4,43⟩
/-- Rotation entry 2665 in the panel certificates modulo 61. -/
noncomputable def e61x2665 : Entry := ⟨((-252,-261,840),(-180,-840,-315),(861,-252,180)),0,1,40⟩
/-- Rotation entry 2666 in the panel certificates modulo 61. -/
noncomputable def e61x2666 : Entry := ⟨((-549,0,732),(-720,-165,-540),(132,-900,99)),0,3,13⟩
/-- Rotation entry 2667 in the panel certificates modulo 61. -/
noncomputable def e61x2667 : Entry := ⟨((315,-360,780),(564,-540,-477),(-648,-645,-36)),0,3,40⟩
/-- Rotation entry 2668 in the panel certificates modulo 61. -/
noncomputable def e61x2668 : Entry := ⟨((854,122,305),(65,770,-490),(-322,479,710)),1,1,11⟩
/-- Rotation entry 2669 in the panel certificates modulo 61. -/
noncomputable def e61x2669 : Entry := ⟨((286,673,550),(577,286,-650),(-650,550,-335)),1,1,13⟩
/-- Rotation entry 2670 in the panel certificates modulo 61. -/
noncomputable def e61x2670 : Entry := ⟨((540,360,645),(-300,837,-216),(-675,-84,612)),0,6,3⟩
/-- Rotation entry 2671 in the panel certificates modulo 61. -/
noncomputable def e61x2671 : Entry := ⟨((0,-672,621),(-915,0,0),(0,621,672)),0,6,30⟩
/-- Rotation entry 2672 in the panel certificates modulo 61. -/
noncomputable def e61x2672 : Entry := ⟨((335,-550,650),(850,175,-290),(50,710,575)),1,0,21⟩
/-- Rotation entry 2673 in the panel certificates modulo 61. -/
noncomputable def e61x2673 : Entry := ⟨((910,-95,10),(95,890,-190),(10,190,895)),1,0,26⟩
/-- Rotation entry 2674 in the panel certificates modulo 61. -/
noncomputable def e61x2674 : Entry := ⟨((290,650,575),(-850,335,50),(-175,-550,710)),1,0,39⟩
/-- Rotation entry 2675 in the panel certificates modulo 61. -/
noncomputable def e61x2675 : Entry := ⟨((-430,-190,785),(-710,-335,-470),(385,-830,10)),1,0,42⟩
/-- Rotation entry 2676 in the panel certificates modulo 61. -/
noncomputable def e61x2676 : Entry := ⟨((0,0,915),(-819,408,0),(-408,-819,0)),0,1,12⟩
/-- Rotation entry 2677 in the panel certificates modulo 61. -/
noncomputable def e61x2677 : Entry := ⟨((-190,335,830),(-430,710,-385),(-785,-470,10)),1,0,34⟩
/-- Rotation entry 2678 in the panel certificates modulo 61. -/
noncomputable def e61x2678 : Entry := ⟨((435,-720,-360),(-792,-456,-45),(144,-333,840)),0,1,13⟩
/-- Rotation entry 2679 in the panel certificates modulo 61. -/
noncomputable def e61x2679 : Entry := ⟨((45,-840,-360),(-792,144,-435),(-456,-333,720)),0,1,35⟩
/-- Rotation entry 2680 in the panel certificates modulo 61. -/
noncomputable def e61x2680 : Entry := ⟨((888,-216,-45),(216,813,360),(-45,-360,840)),0,1,37⟩
/-- Rotation entry 2681 in the panel certificates modulo 61. -/
noncomputable def e61x2681 : Entry := ⟨((-540,-360,645),(-300,837,216),(675,84,612)),0,5,2⟩
/-- Rotation entry 2682 in the panel certificates modulo 61. -/
noncomputable def e61x2682 : Entry := ⟨((360,-837,84),(645,216,-612),(-540,-300,-675)),0,5,34⟩
/-- Rotation entry 2683 in the panel certificates modulo 61. -/
noncomputable def e61x2683 : Entry := ⟨((-190,-230,-865),(-370,-785,290),(815,-410,-70)),3,0,28⟩
/-- Rotation entry 2684 in the panel certificates modulo 61. -/
noncomputable def e61x2684 : Entry := ⟨((756,483,-180),(315,-180,840),(-408,756,315)),0,1,42⟩
/-- Rotation entry 2685 in the panel certificates modulo 61. -/
noncomputable def e61x2685 : Entry := ⟨((190,-370,-815),(865,290,70),(230,-785,410)),3,0,42⟩
/-- Rotation entry 2686 in the panel certificates modulo 61. -/
noncomputable def e61x2686 : Entry := ⟨((549,132,-720),(0,-900,-165),(732,-99,540)),0,1,30⟩
/-- Rotation entry 2687 in the panel certificates modulo 61. -/
noncomputable def e61x2687 : Entry := ⟨((780,315,-360),(477,-564,540),(-36,-648,-645)),0,1,53⟩
/-- Rotation entry 2688 in the panel certificates modulo 61. -/
noncomputable def e61x2688 : Entry := ⟨((756,408,-315),(180,315,840),(-483,756,-180)),0,1,54⟩
/-- Rotation entry 2689 in the panel certificates modulo 61. -/
noncomputable def e61x2689 : Entry := ⟨((840,-315,-180),(261,840,-252),(-252,-180,-861)),0,2,36⟩
/-- Rotation entry 2690 in the panel certificates modulo 61. -/
noncomputable def e61x2690 : Entry := ⟨((1,818,-410),(610,305,610),(682,-274,-545)),3,1,40⟩
/-- Rotation entry 2691 in the panel certificates modulo 61. -/
noncomputable def e61x2691 : Entry := ⟨((915,0,0),(0,-915,0),(0,0,-915)),0,0,0⟩
/-- Rotation entry 2692 in the panel certificates modulo 61. -/
noncomputable def e61x2692 : Entry := ⟨((610,-305,610),(305,-610,-610),(610,610,-305)),1,0,0⟩
/-- Rotation entry 2693 in the panel certificates modulo 61. -/
noncomputable def e61x2693 : Entry := ⟨((305,610,-610),(-610,610,305),(610,305,610)),3,0,0⟩
/-- Rotation entry 2694 in the panel certificates modulo 61. -/
noncomputable def e61x2694 : Entry := ⟨((549,732,0),(0,0,915),(732,-549,0)),0,1,0⟩
/-- Rotation entry 2695 in the panel certificates modulo 61. -/
noncomputable def e61x2695 : Entry := ⟨((549,0,-732),(-732,0,-549),(0,915,0)),0,3,0⟩
/-- Rotation entry 2696 in the panel certificates modulo 61. -/
noncomputable def e61x2696 : Entry := ⟨((610,305,-610),(-305,854,122),(610,122,671)),4,5,0⟩
/-- Rotation entry 2697 in the panel certificates modulo 61. -/
noncomputable def e61x2697 : Entry := ⟨((610,-122,671),(-610,305,610),(-305,-854,122)),2,6,0⟩
/-- Rotation entry 2698 in the panel certificates modulo 61. -/
noncomputable def e61x2698 : Entry := ⟨((610,305,610),(-610,-122,671),(305,-854,122)),3,6,0⟩
/-- Rotation entry 2699 in the panel certificates modulo 61. -/
noncomputable def e61x2699 : Entry := ⟨((305,-854,-122),(-610,-122,-671),(-610,-305,610)),4,5,0⟩
/-- Rotation entry 2700 in the panel certificates modulo 61. -/
noncomputable def e61x2700 : Entry := ⟨((305,-122,-854),(-610,-671,-122),(-610,610,-305)),4,6,0⟩
/-- Rotation entry 2701 in the panel certificates modulo 61. -/
noncomputable def e61x2701 : Entry := ⟨((0,-915,0),(-900,0,165),(-165,0,-900)),0,0,6⟩
/-- Rotation entry 2702 in the panel certificates modulo 61. -/
noncomputable def e61x2702 : Entry := ⟨((0,-915,0),(-900,0,-165),(165,0,-900)),0,0,7⟩
/-- Rotation entry 2703 in the panel certificates modulo 61. -/
noncomputable def e61x2703 : Entry := ⟨((540,645,-360),(-165,540,720),(720,-360,435)),0,0,9⟩
/-- Rotation entry 2704 in the panel certificates modulo 61. -/
noncomputable def e61x2704 : Entry := ⟨((720,435,360),(165,-720,540),(540,-360,-645)),0,0,10⟩
/-- Rotation entry 2705 in the panel certificates modulo 61. -/
noncomputable def e61x2705 : Entry := ⟨((435,-720,-360),(-360,-540,645),(-720,-165,-540)),0,0,13⟩
/-- Rotation entry 2706 in the panel certificates modulo 61. -/
noncomputable def e61x2706 : Entry := ⟨((-360,-540,-645),(-435,720,-360),(720,165,-540)),0,0,14⟩
/-- Rotation entry 2707 in the panel certificates modulo 61. -/
noncomputable def e61x2707 : Entry := ⟨((720,-540,-165),(435,360,720),(-360,-645,540)),0,0,18⟩
/-- Rotation entry 2708 in the panel certificates modulo 61. -/
noncomputable def e61x2708 : Entry := ⟨((360,-540,-645),(-720,165,-540),(435,720,-360)),0,0,19⟩
/-- Rotation entry 2709 in the panel certificates modulo 61. -/
noncomputable def e61x2709 : Entry := ⟨((360,720,-435),(540,165,720),(645,-540,-360)),0,0,21⟩
/-- Rotation entry 2710 in the panel certificates modulo 61. -/
noncomputable def e61x2710 : Entry := ⟨((540,165,-720),(-645,540,-360),(360,720,435)),0,0,22⟩
/-- Rotation entry 2711 in the panel certificates modulo 61. -/
noncomputable def e61x2711 : Entry := ⟨((540,675,-300),(675,-300,540),(300,-540,-675)),0,0,33⟩
/-- Rotation entry 2712 in the panel certificates modulo 61. -/
noncomputable def e61x2712 : Entry := ⟨((-360,-780,-315),(-45,360,-840),(840,-315,-180)),0,0,36⟩
/-- Rotation entry 2713 in the panel certificates modulo 61. -/
noncomputable def e61x2713 : Entry := ⟨((-45,-840,-360),(360,315,-780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 2714 in the panel certificates modulo 61. -/
noncomputable def e61x2714 : Entry := ⟨((315,-360,780),(-180,-840,-315),(840,-45,-360)),0,0,40⟩
/-- Rotation entry 2715 in the panel certificates modulo 61. -/
noncomputable def e61x2715 : Entry := ⟨((-315,180,-840),(360,840,45),(780,-315,-360)),0,0,42⟩
/-- Rotation entry 2716 in the panel certificates modulo 61. -/
noncomputable def e61x2716 : Entry := ⟨((840,45,360),(-315,-360,780),(180,-840,-315)),0,0,45⟩
/-- Rotation entry 2717 in the panel certificates modulo 61. -/
noncomputable def e61x2717 : Entry := ⟨((780,-360,315),(-315,-840,-180),(360,45,-840)),0,0,46⟩
/-- Rotation entry 2718 in the panel certificates modulo 61. -/
noncomputable def e61x2718 : Entry := ⟨((675,-540,300),(300,675,540),(-540,-300,675)),0,0,47⟩
/-- Rotation entry 2719 in the panel certificates modulo 61. -/
noncomputable def e61x2719 : Entry := ⟨((540,-675,-300),(-675,-300,-540),(300,540,-675)),0,0,48⟩
/-- Rotation entry 2720 in the panel certificates modulo 61. -/
noncomputable def e61x2720 : Entry := ⟨((300,-675,-540),(-675,-540,300),(-540,300,-675)),0,0,50⟩
/-- Rotation entry 2721 in the panel certificates modulo 61. -/
noncomputable def e61x2721 : Entry := ⟨((-315,-360,-780),(-180,840,-315),(840,45,-360)),0,0,51⟩
/-- Rotation entry 2722 in the panel certificates modulo 61. -/
noncomputable def e61x2722 : Entry := ⟨((315,-180,-840),(360,840,-45),(780,-315,360)),0,0,56⟩
/-- Rotation entry 2723 in the panel certificates modulo 61. -/
noncomputable def e61x2723 : Entry := ⟨((780,360,315),(-360,45,840),(315,-840,180)),0,0,57⟩
/-- Rotation entry 2724 in the panel certificates modulo 61. -/
noncomputable def e61x2724 : Entry := ⟨((315,-360,-780),(180,840,-315),(840,-45,360)),0,0,58⟩
/-- Rotation entry 2725 in the panel certificates modulo 61. -/
noncomputable def e61x2725 : Entry := ⟨((-175,290,-850),(-710,-575,-50),(550,-650,-335)),1,0,2⟩
/-- Rotation entry 2726 in the panel certificates modulo 61. -/
noncomputable def e61x2726 : Entry := ⟨((-175,-850,290),(-710,-50,-575),(550,-335,-650)),1,0,4⟩
/-- Rotation entry 2727 in the panel certificates modulo 61. -/
noncomputable def e61x2727 : Entry := ⟨((670,490,385),(385,-770,310),(490,-65,-770)),1,0,27⟩
/-- Rotation entry 2728 in the panel certificates modulo 61. -/
noncomputable def e61x2728 : Entry := ⟨((430,-710,385),(-190,335,830),(785,470,-10)),1,0,34⟩
/-- Rotation entry 2729 in the panel certificates modulo 61. -/
noncomputable def e61x2729 : Entry := ⟨((335,50,-850),(-550,710,-175),(650,575,290)),1,0,35⟩
/-- Rotation entry 2730 in the panel certificates modulo 61. -/
noncomputable def e61x2730 : Entry := ⟨((430,385,-710),(-190,830,335),(785,-10,470)),1,0,49⟩
/-- Rotation entry 2731 in the panel certificates modulo 61. -/
noncomputable def e61x2731 : Entry := ⟨((900,-132,99),(165,720,-540),(0,549,732)),0,5,3⟩
/-- Rotation entry 2732 in the panel certificates modulo 61. -/
noncomputable def e61x2732 : Entry := ⟨((675,-612,84),(-300,-216,837),(540,645,360)),0,5,8⟩
/-- Rotation entry 2733 in the panel certificates modulo 61. -/
noncomputable def e61x2733 : Entry := ⟨((540,-165,-720),(300,864,27),(-675,252,-564)),0,5,28⟩
/-- Rotation entry 2734 in the panel certificates modulo 61. -/
noncomputable def e61x2734 : Entry := ⟨((645,36,648),(-360,780,315),(540,477,-564)),0,5,37⟩
/-- Rotation entry 2735 in the panel certificates modulo 61. -/
noncomputable def e61x2735 : Entry := ⟨((315,-756,-408),(-840,-180,-315),(180,483,-756)),0,5,61⟩
/-- Rotation entry 2736 in the panel certificates modulo 61. -/
noncomputable def e61x2736 : Entry := ⟨((900,99,-132),(165,-540,720),(0,732,549)),0,6,8⟩
/-- Rotation entry 2737 in the panel certificates modulo 61. -/
noncomputable def e61x2737 : Entry := ⟨((540,-720,-165),(300,27,864),(-675,-564,252)),0,6,26⟩
/-- Rotation entry 2738 in the panel certificates modulo 61. -/
noncomputable def e61x2738 : Entry := ⟨((315,-408,-756),(-840,-315,-180),(180,-756,483)),0,6,37⟩
/-- Rotation entry 2739 in the panel certificates modulo 61. -/
noncomputable def e61x2739 : Entry := ⟨((645,648,36),(-360,315,780),(540,-564,477)),0,6,61⟩
/-- Rotation entry 2740 in the panel certificates modulo 61. -/
noncomputable def e61x2740 : Entry := ⟨((610,-305,-610),(305,-610,610),(-610,-610,-305)),2,0,0⟩
/-- Rotation entry 2741 in the panel certificates modulo 61. -/
noncomputable def e61x2741 : Entry := ⟨((0,-732,549),(-915,0,0),(0,-549,-732)),0,5,0⟩
/-- Rotation entry 2742 in the panel certificates modulo 61. -/
noncomputable def e61x2742 : Entry := ⟨((-610,610,305),(305,610,-610),(-610,-305,-610)),3,0,0⟩
/-- Rotation entry 2743 in the panel certificates modulo 61. -/
noncomputable def e61x2743 : Entry := ⟨((0,0,915),(549,732,0),(-732,549,0)),0,1,0⟩
/-- Rotation entry 2744 in the panel certificates modulo 61. -/
noncomputable def e61x2744 : Entry := ⟨((-915,0,0),(0,-732,549),(0,549,732)),0,5,0⟩
/-- Rotation entry 2745 in the panel certificates modulo 61. -/
noncomputable def e61x2745 : Entry := ⟨((-610,-610,305),(122,305,854),(-671,610,-122)),1,3,0⟩
/-- Rotation entry 2746 in the panel certificates modulo 61. -/
noncomputable def e61x2746 : Entry := ⟨((-610,305,-610),(122,854,305),(-671,-122,610)),1,4,0⟩
/-- Rotation entry 2747 in the panel certificates modulo 61. -/
noncomputable def e61x2747 : Entry := ⟨((-720,-360,435),(-165,-540,-720),(540,-645,360)),0,0,4⟩
/-- Rotation entry 2748 in the panel certificates modulo 61. -/
noncomputable def e61x2748 : Entry := ⟨((-900,0,165),(0,-915,0),(165,0,900)),0,0,6⟩
/-- Rotation entry 2749 in the panel certificates modulo 61. -/
noncomputable def e61x2749 : Entry := ⟨((-720,360,435),(-540,-645,-360),(165,-540,720)),0,0,8⟩
/-- Rotation entry 2750 in the panel certificates modulo 61. -/
noncomputable def e61x2750 : Entry := ⟨((-165,720,540),(540,-360,645),(720,435,-360)),0,0,11⟩
/-- Rotation entry 2751 in the panel certificates modulo 61. -/
noncomputable def e61x2751 : Entry := ⟨((-165,900,0),(-900,-165,0),(0,0,915)),0,0,12⟩
/-- Rotation entry 2752 in the panel certificates modulo 61. -/
noncomputable def e61x2752 : Entry := ⟨((-435,720,-360),(-360,-540,-645),(-720,-165,540)),0,0,14⟩
/-- Rotation entry 2753 in the panel certificates modulo 61. -/
noncomputable def e61x2753 : Entry := ⟨((-435,360,720),(-720,-540,-165),(360,-645,540)),0,0,15⟩
/-- Rotation entry 2754 in the panel certificates modulo 61. -/
noncomputable def e61x2754 : Entry := ⟨((540,165,720),(-360,-720,435),(-645,540,360)),0,0,21⟩
/-- Rotation entry 2755 in the panel certificates modulo 61. -/
noncomputable def e61x2755 : Entry := ⟨((-645,540,-360),(540,165,-720),(-360,-720,-435)),0,0,22⟩
/-- Rotation entry 2756 in the panel certificates modulo 61. -/
noncomputable def e61x2756 : Entry := ⟨((540,720,165),(-360,435,-720),(-645,360,540)),0,0,23⟩
/-- Rotation entry 2757 in the panel certificates modulo 61. -/
noncomputable def e61x2757 : Entry := ⟨((-540,165,-720),(-645,-540,360),(-360,720,435)),0,0,27⟩
/-- Rotation entry 2758 in the panel certificates modulo 61. -/
noncomputable def e61x2758 : Entry := ⟨((645,540,360),(-360,720,-435),(-540,165,720)),0,0,28⟩
/-- Rotation entry 2759 in the panel certificates modulo 61. -/
noncomputable def e61x2759 : Entry := ⟨((-540,300,675),(-675,-540,-300),(300,-675,540)),0,0,31⟩
/-- Rotation entry 2760 in the panel certificates modulo 61. -/
noncomputable def e61x2760 : Entry := ⟨((-540,675,-300),(-300,-540,-675),(-675,-300,540)),0,0,32⟩
/-- Rotation entry 2761 in the panel certificates modulo 61. -/
noncomputable def e61x2761 : Entry := ⟨((-675,540,300),(540,300,675),(300,675,-540)),0,0,34⟩
/-- Rotation entry 2762 in the panel certificates modulo 61. -/
noncomputable def e61x2762 : Entry := ⟨((-840,-360,45),(180,-315,840),(-315,780,360)),0,0,41⟩
/-- Rotation entry 2763 in the panel certificates modulo 61. -/
noncomputable def e61x2763 : Entry := ⟨((360,840,45),(-315,180,-840),(-780,315,360)),0,0,42⟩
/-- Rotation entry 2764 in the panel certificates modulo 61. -/
noncomputable def e61x2764 : Entry := ⟨((-315,-360,780),(840,45,360),(-180,840,315)),0,0,45⟩
/-- Rotation entry 2765 in the panel certificates modulo 61. -/
noncomputable def e61x2765 : Entry := ⟨((300,675,540),(675,-540,300),(540,300,-675)),0,0,47⟩
/-- Rotation entry 2766 in the panel certificates modulo 61. -/
noncomputable def e61x2766 : Entry := ⟨((-180,840,-315),(-315,-360,-780),(-840,-45,360)),0,0,51⟩
/-- Rotation entry 2767 in the panel certificates modulo 61. -/
noncomputable def e61x2767 : Entry := ⟨((360,840,-45),(315,-180,-840),(-780,315,-360)),0,0,56⟩
/-- Rotation entry 2768 in the panel certificates modulo 61. -/
noncomputable def e61x2768 : Entry := ⟨((-360,45,840),(780,360,315),(-315,840,-180)),0,0,57⟩
/-- Rotation entry 2769 in the panel certificates modulo 61. -/
noncomputable def e61x2769 : Entry := ⟨((-45,360,840),(-360,-780,315),(840,-315,180)),0,0,62⟩
/-- Rotation entry 2770 in the panel certificates modulo 61. -/
noncomputable def e61x2770 : Entry := ⟨((-10,-95,910),(895,-190,-10),(190,890,95)),4,0,10⟩
/-- Rotation entry 2771 in the panel certificates modulo 61. -/
noncomputable def e61x2771 : Entry := ⟨((95,910,10),(-890,95,-190),(-190,10,895)),4,0,16⟩
/-- Rotation entry 2772 in the panel certificates modulo 61. -/
noncomputable def e61x2772 : Entry := ⟨((-650,335,-550),(-290,-850,-175),(-575,50,710)),4,0,18⟩
/-- Rotation entry 2773 in the panel certificates modulo 61. -/
noncomputable def e61x2773 : Entry := ⟨((-650,-550,335),(-290,-175,-850),(-575,710,50)),4,0,20⟩
/-- Rotation entry 2774 in the panel certificates modulo 61. -/
noncomputable def e61x2774 : Entry := ⟨((190,785,-430),(-830,-10,-385),(-335,470,710)),4,0,40⟩
/-- Rotation entry 2775 in the panel certificates modulo 61. -/
noncomputable def e61x2775 : Entry := ⟨((190,-430,785),(-830,-385,-10),(-335,710,470)),4,0,54⟩
/-- Rotation entry 2776 in the panel certificates modulo 61. -/
noncomputable def e61x2776 : Entry := ⟨((-650,290,575),(-335,-850,50),(550,-175,710)),4,0,59⟩
/-- Rotation entry 2777 in the panel certificates modulo 61. -/
noncomputable def e61x2777 : Entry := ⟨((-792,-435,-144),(-45,360,-840),(-456,720,333)),0,3,36⟩
/-- Rotation entry 2778 in the panel certificates modulo 61. -/
noncomputable def e61x2778 : Entry := ⟨((-261,840,-252),(252,-180,-861),(840,315,180)),0,3,37⟩
/-- Rotation entry 2779 in the panel certificates modulo 61. -/
noncomputable def e61x2779 : Entry := ⟨((-564,720,27),(-252,-165,-864),(-675,-540,300)),0,3,50⟩
/-- Rotation entry 2780 in the panel certificates modulo 61. -/
noncomputable def e61x2780 : Entry := ⟨((-360,315,780),(699,-360,468),(-468,-780,99)),0,3,61⟩
/-- Rotation entry 2781 in the panel certificates modulo 61. -/
noncomputable def e61x2781 : Entry := ⟨((468,-99,780),(-699,-468,360),(-360,780,315)),0,4,37⟩
/-- Rotation entry 2782 in the panel certificates modulo 61. -/
noncomputable def e61x2782 : Entry := ⟨((-300,675,540),(-216,-612,645),(837,84,360)),0,4,50⟩
/-- Rotation entry 2783 in the panel certificates modulo 61. -/
noncomputable def e61x2783 : Entry := ⟨((-792,-144,-435),(-45,-840,360),(-456,333,720)),0,4,60⟩
/-- Rotation entry 2784 in the panel certificates modulo 61. -/
noncomputable def e61x2784 : Entry := ⟨((-261,-252,840),(252,-861,-180),(840,180,315)),0,4,61⟩
/-- Rotation entry 2785 in the panel certificates modulo 61. -/
noncomputable def e61x2785 : Entry := ⟨((-850,-335,-50),(127,-190,-886),(-314,830,-223)),4,3,46⟩
/-- Rotation entry 2786 in the panel certificates modulo 61. -/
noncomputable def e61x2786 : Entry := ⟨((-175,-710,550),(-278,-490,-721),(-854,305,122)),4,3,53⟩
/-- Rotation entry 2787 in the panel certificates modulo 61. -/
noncomputable def e61x2787 : Entry := ⟨((-175,550,-710),(-278,-721,-490),(-854,122,305)),4,4,46⟩
/-- Rotation entry 2788 in the panel certificates modulo 61. -/
noncomputable def e61x2788 : Entry := ⟨((-850,-50,-335),(127,-886,-190),(-314,-223,830)),4,4,53⟩
/-- Rotation entry 2789 in the panel certificates modulo 61. -/
noncomputable def e61x2789 : Entry := ⟨((-900,165,0),(165,900,0),(0,0,-915)),0,0,1⟩
/-- Rotation entry 2790 in the panel certificates modulo 61. -/
noncomputable def e61x2790 : Entry := ⟨((-720,435,360),(540,360,645),(165,720,-540)),0,0,3⟩
/-- Rotation entry 2791 in the panel certificates modulo 61. -/
noncomputable def e61x2791 : Entry := ⟨((-540,645,360),(-165,-540,720),(720,360,435)),0,0,5⟩
/-- Rotation entry 2792 in the panel certificates modulo 61. -/
noncomputable def e61x2792 : Entry := ⟨((-900,0,-165),(0,-915,0),(-165,0,900)),0,0,7⟩
/-- Rotation entry 2793 in the panel certificates modulo 61. -/
noncomputable def e61x2793 : Entry := ⟨((-720,165,-540),(360,-540,-645),(-435,-720,360)),0,0,19⟩
/-- Rotation entry 2794 in the panel certificates modulo 61. -/
noncomputable def e61x2794 : Entry := ⟨((-540,720,165),(645,360,540),(360,435,-720)),0,0,26⟩
/-- Rotation entry 2795 in the panel certificates modulo 61. -/
noncomputable def e61x2795 : Entry := ⟨((-675,-540,300),(300,-675,-540),(540,-300,675)),0,0,50⟩
/-- Rotation entry 2796 in the panel certificates modulo 61. -/
noncomputable def e61x2796 : Entry := ⟨((-315,-840,180),(360,45,840),(-780,360,315)),0,0,52⟩
/-- Rotation entry 2797 in the panel certificates modulo 61. -/
noncomputable def e61x2797 : Entry := ⟨((-360,780,315),(699,468,-360),(-468,99,-780)),0,4,37⟩
/-- Rotation entry 2798 in the panel certificates modulo 61. -/
noncomputable def e61x2798 : Entry := ⟨((-850,-335,-50),(-127,190,886),(-314,830,-223)),4,3,46⟩
/-- Rotation entry 2799 in the panel certificates modulo 61. -/
noncomputable def e61x2799 : Entry := ⟨((-175,-710,550),(278,490,721),(-854,305,122)),4,3,53⟩
/-- Rotation entry 2800 in the panel certificates modulo 61. -/
noncomputable def e61x2800 : Entry := ⟨((-360,645,540),(-435,360,-720),(-720,-540,165)),0,0,16⟩
/-- Rotation entry 2801 in the panel certificates modulo 61. -/
noncomputable def e61x2801 : Entry := ⟨((0,900,165),(915,0,0),(0,165,-900)),0,0,30⟩
/-- Rotation entry 2802 in the panel certificates modulo 61. -/
noncomputable def e61x2802 : Entry := ⟨((-840,-180,315),(360,-315,780),(-45,840,360)),0,0,35⟩
/-- Rotation entry 2803 in the panel certificates modulo 61. -/
noncomputable def e61x2803 : Entry := ⟨((-815,-190,-370),(410,-230,-785),(70,-865,290)),4,0,36⟩
/-- Rotation entry 2804 in the panel certificates modulo 61. -/
noncomputable def e61x2804 : Entry := ⟨((-815,-370,-190),(410,-785,-230),(70,290,-865)),4,0,60⟩
/-- Rotation entry 2805 in the panel certificates modulo 61. -/
noncomputable def e61x2805 : Entry := ⟨((-36,645,648),(780,360,-315),(477,-540,564)),0,3,39⟩
/-- Rotation entry 2806 in the panel certificates modulo 61. -/
noncomputable def e61x2806 : Entry := ⟨((-315,360,-780),(-648,-645,-36),(-564,540,477)),0,3,40⟩
/-- Rotation entry 2807 in the panel certificates modulo 61. -/
noncomputable def e61x2807 : Entry := ⟨((-813,-360,-216),(216,45,-888),(360,-840,45)),0,3,53⟩
/-- Rotation entry 2808 in the panel certificates modulo 61. -/
noncomputable def e61x2808 : Entry := ⟨((-780,315,-360),(-99,-780,-468),(468,360,-699)),0,3,56⟩
/-- Rotation entry 2809 in the panel certificates modulo 61. -/
noncomputable def e61x2809 : Entry := ⟨((-780,-360,315),(-99,-468,-780),(468,-699,360)),0,4,39⟩
/-- Rotation entry 2810 in the panel certificates modulo 61. -/
noncomputable def e61x2810 : Entry := ⟨((-813,-216,-360),(360,45,-840),(216,-888,45)),0,4,46⟩
/-- Rotation entry 2811 in the panel certificates modulo 61. -/
noncomputable def e61x2811 : Entry := ⟨((-315,-780,360),(-648,-36,-645),(-564,477,540)),0,4,54⟩
/-- Rotation entry 2812 in the panel certificates modulo 61. -/
noncomputable def e61x2812 : Entry := ⟨((-36,648,645),(780,-315,360),(477,564,-540)),0,4,56⟩
/-- Rotation entry 2813 in the panel certificates modulo 61. -/
noncomputable def e61x2813 : Entry := ⟨((122,610,-671),(-305,-610,-610),(-854,305,122)),4,3,0⟩
/-- Rotation entry 2814 in the panel certificates modulo 61. -/
noncomputable def e61x2814 : Entry := ⟨((190,815,-370),(230,-410,-785),(-865,70,-290)),4,0,39⟩
/-- Rotation entry 2815 in the panel certificates modulo 61. -/
noncomputable def e61x2815 : Entry := ⟨((122,-671,610),(-305,-610,-610),(-854,122,305)),4,4,0⟩
/-- Rotation entry 2816 in the panel certificates modulo 61. -/
noncomputable def e61x2816 : Entry := ⟨((190,-370,815),(230,-785,-410),(-865,-290,70)),4,0,56⟩
/-- Rotation entry 2817 in the panel certificates modulo 61. -/
noncomputable def e61x2817 : Entry := ⟨((-610,610,-305),(-610,-305,610),(305,610,610)),4,0,0⟩
/-- Rotation entry 2818 in the panel certificates modulo 61. -/
noncomputable def e61x2818 : Entry := ⟨((-815,-70,410),(-370,-290,-785),(-190,865,-230)),4,0,24⟩
/-- Rotation entry 2819 in the panel certificates modulo 61. -/
noncomputable def e61x2819 : Entry := ⟨((-335,830,-190),(-710,-385,-430),(470,10,-785)),4,0,50⟩
/-- Rotation entry 2820 in the panel certificates modulo 61. -/
noncomputable def e61x2820 : Entry := ⟨((-410,785,230),(-70,-290,865),(815,370,190)),4,0,60⟩
/-- Rotation entry 2821 in the panel certificates modulo 61. -/
noncomputable def e61x2821 : Entry := ⟨((-45,360,-840),(-360,-780,-315),(-840,315,180)),0,0,36⟩
/-- Rotation entry 2822 in the panel certificates modulo 61. -/
noncomputable def e61x2822 : Entry := ⟨((-710,-385,-430),(335,-830,190),(-470,-10,785)),4,0,50⟩
/-- Rotation entry 2823 in the panel certificates modulo 61. -/
noncomputable def e61x2823 : Entry := ⟨((165,-720,540),(720,435,360),(-540,360,645)),0,0,10⟩
/-- Rotation entry 2824 in the panel certificates modulo 61. -/
noncomputable def e61x2824 : Entry := ⟨((-815,410,-70),(-370,-785,-290),(-190,-230,865)),4,0,27⟩
/-- Rotation entry 2825 in the panel certificates modulo 61. -/
noncomputable def e61x2825 : Entry := ⟨((-335,-190,830),(-710,-430,-385),(470,-785,10)),4,0,33⟩
/-- Rotation entry 2826 in the panel certificates modulo 61. -/
noncomputable def e61x2826 : Entry := ⟨((-410,230,785),(-70,865,-290),(815,190,370)),4,0,36⟩
/-- Rotation entry 2827 in the panel certificates modulo 61. -/
noncomputable def e61x2827 : Entry := ⟨((-710,-430,-385),(335,190,-830),(-470,785,-10)),4,0,33⟩
/-- Rotation entry 2828 in the panel certificates modulo 61. -/
noncomputable def e61x2828 : Entry := ⟨((-315,-780,360),(840,-360,-45),(180,315,840)),0,0,54⟩
/-- Rotation entry 2829 in the panel certificates modulo 61. -/
noncomputable def e61x2829 : Entry := ⟨((-732,0,-549),(549,0,-732),(0,-915,0)),0,3,0⟩
/-- Rotation entry 2830 in the panel certificates modulo 61. -/
noncomputable def e61x2830 : Entry := ⟨((-610,671,122),(-305,-122,-854),(610,610,-305)),1,6,0⟩
/-- Rotation entry 2831 in the panel certificates modulo 61. -/
noncomputable def e61x2831 : Entry := ⟨((-305,122,854),(610,-610,305),(-610,-671,-122)),4,6,0⟩
/-- Rotation entry 2832 in the panel certificates modulo 61. -/
noncomputable def e61x2832 : Entry := ⟨((-610,122,671),(-305,-854,-122),(610,-305,610)),1,5,0⟩
/-- Rotation entry 2833 in the panel certificates modulo 61. -/
noncomputable def e61x2833 : Entry := ⟨((-305,854,122),(610,305,-610),(-610,-122,-671)),4,5,0⟩
/-- Rotation entry 2834 in the panel certificates modulo 61. -/
noncomputable def e61x2834 : Entry := ⟨((0,900,-165),(915,0,0),(0,-165,-900)),0,0,29⟩
/-- Rotation entry 2835 in the panel certificates modulo 61. -/
noncomputable def e61x2835 : Entry := ⟨((70,410,815),(-290,785,-370),(-865,-230,190)),4,0,13⟩
/-- Rotation entry 2836 in the panel certificates modulo 61. -/
noncomputable def e61x2836 : Entry := ⟨((-785,-10,470),(-430,385,-710),(190,830,335)),4,0,48⟩
/-- Rotation entry 2837 in the panel certificates modulo 61. -/
noncomputable def e61x2837 : Entry := ⟨((-840,-180,-315),(261,252,-840),(-252,861,180)),0,4,61⟩
/-- Rotation entry 2838 in the panel certificates modulo 61. -/
noncomputable def e61x2838 : Entry := ⟨((-490,670,385),(577,14,710),(-514,-623,430)),4,4,4⟩
/-- Rotation entry 2839 in the panel certificates modulo 61. -/
noncomputable def e61x2839 : Entry := ⟨((-854,122,-305),(122,-671,-610),(-305,-610,610)),3,4,0⟩
/-- Rotation entry 2840 in the panel certificates modulo 61. -/
noncomputable def e61x2840 : Entry := ⟨((-165,540,720),(540,645,-360),(-720,360,-435)),0,0,9⟩
/-- Rotation entry 2841 in the panel certificates modulo 61. -/
noncomputable def e61x2841 : Entry := ⟨((-675,-300,-540),(540,-675,-300),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 2842 in the panel certificates modulo 61. -/
noncomputable def e61x2842 : Entry := ⟨((-840,180,315),(360,315,780),(45,840,-360)),0,0,60⟩
/-- Rotation entry 2843 in the panel certificates modulo 61. -/
noncomputable def e61x2843 : Entry := ⟨((-10,895,190),(910,-10,95),(95,190,-890)),4,0,21⟩
/-- Rotation entry 2844 in the panel certificates modulo 61. -/
noncomputable def e61x2844 : Entry := ⟨((-610,-305,610),(655,-490,410),(190,710,545)),4,0,52⟩
/-- Rotation entry 2845 in the panel certificates modulo 61. -/
noncomputable def e61x2845 : Entry := ⟨((-470,710,335),(-10,385,-830),(785,430,190)),4,0,62⟩
/-- Rotation entry 2846 in the panel certificates modulo 61. -/
noncomputable def e61x2846 : Entry := ⟨((-645,360,540),(-216,-837,300),(-612,-84,-675)),0,4,23⟩
/-- Rotation entry 2847 in the panel certificates modulo 61. -/
noncomputable def e61x2847 : Entry := ⟨((45,840,360),(456,-333,720),(-792,-144,435)),0,4,38⟩
/-- Rotation entry 2848 in the panel certificates modulo 61. -/
noncomputable def e61x2848 : Entry := ⟨((-689,-598,-70),(10,95,-910),(-602,686,65)),4,4,10⟩
/-- Rotation entry 2849 in the panel certificates modulo 61. -/
noncomputable def e61x2849 : Entry := ⟨((-274,382,-785),(865,230,-190),(-118,799,430)),4,4,13⟩
/-- Rotation entry 2850 in the panel certificates modulo 61. -/
noncomputable def e61x2850 : Entry := ⟨((-610,305,-610),(-122,-854,-305),(-671,-122,610)),1,4,0⟩
/-- Rotation entry 2851 in the panel certificates modulo 61. -/
noncomputable def e61x2851 : Entry := ⟨((-360,720,-435),(645,540,360),(540,-165,-720)),0,0,28⟩
/-- Rotation entry 2852 in the panel certificates modulo 61. -/
noncomputable def e61x2852 : Entry := ⟨((-785,-10,470),(190,830,335),(-430,385,-710)),4,0,48⟩
/-- Rotation entry 2853 in the panel certificates modulo 61. -/
noncomputable def e61x2853 : Entry := ⟨((27,864,-300),(564,-252,-675),(720,165,540)),0,4,13⟩
/-- Rotation entry 2854 in the panel certificates modulo 61. -/
noncomputable def e61x2854 : Entry := ⟨((-732,-549,0),(-99,132,900),(-540,720,-165)),0,4,25⟩
/-- Rotation entry 2855 in the panel certificates modulo 61. -/
noncomputable def e61x2855 : Entry := ⟨((-813,-216,-360),(216,-888,45),(360,45,-840)),0,4,46⟩
/-- Rotation entry 2856 in the panel certificates modulo 61. -/
noncomputable def e61x2856 : Entry := ⟨((315,780,-360),(564,-477,-540),(-648,-36,-645)),0,4,54⟩
/-- Rotation entry 2857 in the panel certificates modulo 61. -/
noncomputable def e61x2857 : Entry := ⟨((-315,-180,-840),(-408,-756,315),(-756,483,180)),0,4,53⟩
/-- Rotation entry 2858 in the panel certificates modulo 61. -/
noncomputable def e61x2858 : Entry := ⟨((-84,837,-360),(612,-216,-645),(675,300,540)),0,4,48⟩
/-- Rotation entry 2859 in the panel certificates modulo 61. -/
noncomputable def e61x2859 : Entry := ⟨((70,815,410),(-290,-370,785),(-865,190,-230)),4,0,15⟩
/-- Rotation entry 2860 in the panel certificates modulo 61. -/
noncomputable def e61x2860 : Entry := ⟨((-785,470,-10),(-430,-710,385),(190,335,830)),4,0,31⟩
/-- Rotation entry 2861 in the panel certificates modulo 61. -/
noncomputable def e61x2861 : Entry := ⟨((-840,-315,-180),(261,-840,252),(-252,180,861)),0,3,37⟩
/-- Rotation entry 2862 in the panel certificates modulo 61. -/
noncomputable def e61x2862 : Entry := ⟨((-490,385,670),(577,710,14),(-514,430,-623)),4,3,2⟩
/-- Rotation entry 2863 in the panel certificates modulo 61. -/
noncomputable def e61x2863 : Entry := ⟨((-854,-305,122),(122,-610,-671),(-305,610,-610)),2,3,0⟩
/-- Rotation entry 2864 in the panel certificates modulo 61. -/
noncomputable def e61x2864 : Entry := ⟨((-900,-165,0),(-165,900,0),(0,0,-915)),0,0,12⟩
/-- Rotation entry 2865 in the panel certificates modulo 61. -/
noncomputable def e61x2865 : Entry := ⟨((-360,-540,645),(435,-720,-360),(720,165,540)),0,0,13⟩
/-- Rotation entry 2866 in the panel certificates modulo 61. -/
noncomputable def e61x2866 : Entry := ⟨((-360,435,720),(-645,360,-540),(-540,-720,165)),0,0,24⟩
/-- Rotation entry 2867 in the panel certificates modulo 61. -/
noncomputable def e61x2867 : Entry := ⟨((-315,-840,-180),(780,-360,315),(-360,-45,840)),0,0,46⟩
/-- Rotation entry 2868 in the panel certificates modulo 61. -/
noncomputable def e61x2868 : Entry := ⟨((-10,190,895),(910,95,-10),(95,-890,190)),4,0,23⟩
/-- Rotation entry 2869 in the panel certificates modulo 61. -/
noncomputable def e61x2869 : Entry := ⟨((-470,335,710),(-10,-830,385),(785,190,430)),4,0,35⟩
/-- Rotation entry 2870 in the panel certificates modulo 61. -/
noncomputable def e61x2870 : Entry := ⟨((-610,610,-305),(655,410,-490),(190,545,710)),4,0,42⟩
/-- Rotation entry 2871 in the panel certificates modulo 61. -/
noncomputable def e61x2871 : Entry := ⟨((-645,540,360),(-216,300,-837),(-612,-675,-84)),0,3,21⟩
/-- Rotation entry 2872 in the panel certificates modulo 61. -/
noncomputable def e61x2872 : Entry := ⟨((45,360,840),(456,720,-333),(-792,435,-144)),0,3,59⟩
/-- Rotation entry 2873 in the panel certificates modulo 61. -/
noncomputable def e61x2873 : Entry := ⟨((-689,-70,-598),(10,-910,95),(-602,65,686)),4,3,5⟩
/-- Rotation entry 2874 in the panel certificates modulo 61. -/
noncomputable def e61x2874 : Entry := ⟨((-274,-785,382),(865,-190,230),(-118,430,799)),4,3,15⟩
/-- Rotation entry 2875 in the panel certificates modulo 61. -/
noncomputable def e61x2875 : Entry := ⟨((-315,-840,-180),(-408,315,-756),(-756,180,483)),0,3,46⟩
/-- Rotation entry 2876 in the panel certificates modulo 61. -/
noncomputable def e61x2876 : Entry := ⟨((-84,-360,837),(612,-645,-216),(675,540,300)),0,3,31⟩
/-- Rotation entry 2877 in the panel certificates modulo 61. -/
noncomputable def e61x2877 : Entry := ⟨((-610,-610,305),(-122,-305,-854),(-671,610,-122)),1,3,0⟩
/-- Rotation entry 2878 in the panel certificates modulo 61. -/
noncomputable def e61x2878 : Entry := ⟨((540,165,720),(360,720,-435),(-645,540,360)),0,0,21⟩
/-- Rotation entry 2879 in the panel certificates modulo 61. -/
noncomputable def e61x2879 : Entry := ⟨((-645,-540,360),(-540,165,-720),(360,-720,-435)),0,0,27⟩
/-- Rotation entry 2880 in the panel certificates modulo 61. -/
noncomputable def e61x2880 : Entry := ⟨((-785,470,-10),(190,335,830),(-430,-710,385)),4,0,31⟩
/-- Rotation entry 2881 in the panel certificates modulo 61. -/
noncomputable def e61x2881 : Entry := ⟨((27,-300,864),(564,-675,-252),(720,540,165)),0,3,15⟩
/-- Rotation entry 2882 in the panel certificates modulo 61. -/
noncomputable def e61x2882 : Entry := ⟨((-540,-165,720),(-732,0,-549),(99,-900,-132)),0,3,22⟩
/-- Rotation entry 2883 in the panel certificates modulo 61. -/
noncomputable def e61x2883 : Entry := ⟨((-671,-610,122),(610,-610,305),(-122,305,854)),4,2,0⟩
/-- Rotation entry 2884 in the panel certificates modulo 61. -/
noncomputable def e61x2884 : Entry := ⟨((-165,-540,720),(-540,645,360),(-720,-360,-435)),0,0,5⟩
/-- Rotation entry 2885 in the panel certificates modulo 61. -/
noncomputable def e61x2885 : Entry := ⟨((-435,-720,-360),(720,-165,-540),(360,-540,645)),0,0,20⟩
/-- Rotation entry 2886 in the panel certificates modulo 61. -/
noncomputable def e61x2886 : Entry := ⟨((-360,45,-840),(780,360,-315),(315,-840,-180)),0,0,39⟩
/-- Rotation entry 2887 in the panel certificates modulo 61. -/
noncomputable def e61x2887 : Entry := ⟨((-180,-840,-315),(315,-360,780),(-840,45,360)),0,0,40⟩
/-- Rotation entry 2888 in the panel certificates modulo 61. -/
noncomputable def e61x2888 : Entry := ⟨((-575,-710,-50),(650,-550,335),(-290,175,850)),1,0,13⟩
/-- Rotation entry 2889 in the panel certificates modulo 61. -/
noncomputable def e61x2889 : Entry := ⟨((-50,-710,-575),(-335,550,-650),(-850,-175,290)),1,0,21⟩
/-- Rotation entry 2890 in the panel certificates modulo 61. -/
noncomputable def e61x2890 : Entry := ⟨((-50,-575,-710),(-335,-650,550),(-850,290,-175)),1,0,23⟩
/-- Rotation entry 2891 in the panel certificates modulo 61. -/
noncomputable def e61x2891 : Entry := ⟨((-610,-655,-190),(305,-490,710),(-610,410,545)),1,0,29⟩
/-- Rotation entry 2892 in the panel certificates modulo 61. -/
noncomputable def e61x2892 : Entry := ⟨((-610,-190,-655),(305,710,-490),(-610,545,410)),1,0,30⟩
/-- Rotation entry 2893 in the panel certificates modulo 61. -/
noncomputable def e61x2893 : Entry := ⟨((-815,190,370),(70,865,-290),(-410,-230,-785)),1,0,37⟩
/-- Rotation entry 2894 in the panel certificates modulo 61. -/
noncomputable def e61x2894 : Entry := ⟨((-470,-335,-710),(785,-190,-430),(10,-830,385)),1,0,38⟩
/-- Rotation entry 2895 in the panel certificates modulo 61. -/
noncomputable def e61x2895 : Entry := ⟨((-610,-305,610),(-610,610,-305),(-305,-610,-610)),4,0,0⟩
/-- Rotation entry 2896 in the panel certificates modulo 61. -/
noncomputable def e61x2896 : Entry := ⟨((-360,435,-720),(540,720,165),(645,-360,-540)),0,0,23⟩
/-- Rotation entry 2897 in the panel certificates modulo 61. -/
noncomputable def e61x2897 : Entry := ⟨((-645,360,-540),(-360,435,720),(540,720,-165)),0,0,24⟩
/-- Rotation entry 2898 in the panel certificates modulo 61. -/
noncomputable def e61x2898 : Entry := ⟨((-840,-360,-45),(-180,315,840),(-315,780,-360)),0,0,55⟩
/-- Rotation entry 2899 in the panel certificates modulo 61. -/
noncomputable def e61x2899 : Entry := ⟨((-490,-385,-670),(65,770,-490),(770,-310,-385)),1,0,11⟩
/-- Rotation entry 2900 in the panel certificates modulo 61. -/
noncomputable def e61x2900 : Entry := ⟨((-655,410,-490),(-190,545,710),(610,610,-305)),1,0,43⟩
/-- Rotation entry 2901 in the panel certificates modulo 61. -/
noncomputable def e61x2901 : Entry := ⟨((10,385,-830),(785,-430,-190),(-470,-710,-335)),1,0,59⟩
/-- Rotation entry 2902 in the panel certificates modulo 61. -/
noncomputable def e61x2902 : Entry := ⟨((-815,370,190),(70,-290,865),(-410,-785,-230)),1,0,61⟩
/-- Rotation entry 2903 in the panel certificates modulo 61. -/
noncomputable def e61x2903 : Entry := ⟨((-252,564,-675),(165,720,540),(-864,-27,300)),0,1,2⟩
/-- Rotation entry 2904 in the panel certificates modulo 61. -/
noncomputable def e61x2904 : Entry := ⟨((-531,192,-720),(-192,819,360),(720,360,-435)),0,1,4⟩
/-- Rotation entry 2905 in the panel certificates modulo 61. -/
noncomputable def e61x2905 : Entry := ⟨((180,315,-840),(483,-756,-180),(-756,-408,-315)),0,1,44⟩
/-- Rotation entry 2906 in the panel certificates modulo 61. -/
noncomputable def e61x2906 : Entry := ⟨((-252,-675,564),(165,540,720),(-864,300,-27)),0,2,4⟩
/-- Rotation entry 2907 in the panel certificates modulo 61. -/
noncomputable def e61x2907 : Entry := ⟨((180,-840,315),(483,-180,-756),(-756,-315,-408)),0,2,51⟩
/-- Rotation entry 2908 in the panel certificates modulo 61. -/
noncomputable def e61x2908 : Entry := ⟨((-165,-540,-720),(-720,-360,435),(-540,645,-360)),0,0,4⟩
/-- Rotation entry 2909 in the panel certificates modulo 61. -/
noncomputable def e61x2909 : Entry := ⟨((-190,-655,-610),(710,-490,305),(-545,-410,610)),1,0,12⟩
/-- Rotation entry 2910 in the panel certificates modulo 61. -/
noncomputable def e61x2910 : Entry := ⟨((-830,10,385),(-190,785,-430),(335,470,710)),1,0,45⟩
/-- Rotation entry 2911 in the panel certificates modulo 61. -/
noncomputable def e61x2911 : Entry := ⟨((-214,-385,-802),(-602,670,-161),(-655,-490,410)),1,2,57⟩
/-- Rotation entry 2912 in the panel certificates modulo 61. -/
noncomputable def e61x2912 : Entry := ⟨((-190,-610,-655),(710,305,-490),(-545,610,-410)),1,0,7⟩
/-- Rotation entry 2913 in the panel certificates modulo 61. -/
noncomputable def e61x2913 : Entry := ⟨((-830,385,10),(-190,-430,785),(335,710,470)),1,0,55⟩
/-- Rotation entry 2914 in the panel certificates modulo 61. -/
noncomputable def e61x2914 : Entry := ⟨((-360,840,45),(-216,-45,-888),(-813,-360,216)),0,2,43⟩
/-- Rotation entry 2915 in the panel certificates modulo 61. -/
noncomputable def e61x2915 : Entry := ⟨((-214,-802,-385),(-602,-161,670),(-655,410,-490)),1,1,43⟩
/-- Rotation entry 2916 in the panel certificates modulo 61. -/
noncomputable def e61x2916 : Entry := ⟨((305,-610,-610),(610,-305,610),(-610,-610,305)),1,0,0⟩
/-- Rotation entry 2917 in the panel certificates modulo 61. -/
noncomputable def e61x2917 : Entry := ⟨((-720,-540,-165),(-435,360,720),(-360,645,-540)),0,0,15⟩
/-- Rotation entry 2918 in the panel certificates modulo 61. -/
noncomputable def e61x2918 : Entry := ⟨((315,180,-840),(360,-840,-45),(-780,-315,-360)),0,0,43⟩
/-- Rotation entry 2919 in the panel certificates modulo 61. -/
noncomputable def e61x2919 : Entry := ⟨((-545,190,-710),(-410,655,490),(610,610,-305)),1,0,44⟩
/-- Rotation entry 2920 in the panel certificates modulo 61. -/
noncomputable def e61x2920 : Entry := ⟨((-720,-360,-435),(-192,819,-360),(531,-192,-720)),0,1,5⟩
/-- Rotation entry 2921 in the panel certificates modulo 61. -/
noncomputable def e61x2921 : Entry := ⟨((-333,840,-144),(-456,-45,792),(-720,-360,-435)),0,2,5⟩
/-- Rotation entry 2922 in the panel certificates modulo 61. -/
noncomputable def e61x2922 : Entry := ⟨((-898,-70,161),(175,-290,850),(14,-865,-298)),1,2,2⟩
/-- Rotation entry 2923 in the panel certificates modulo 61. -/
noncomputable def e61x2923 : Entry := ⟨((-45,-360,-840),(840,315,-180),(360,-780,315)),0,0,59⟩
/-- Rotation entry 2924 in the panel certificates modulo 61. -/
noncomputable def e61x2924 : Entry := ⟨((-10,-895,-190),(95,-190,890),(-910,-10,95)),1,0,28⟩
/-- Rotation entry 2925 in the panel certificates modulo 61. -/
noncomputable def e61x2925 : Entry := ⟨((-531,192,-720),(192,-819,-360),(720,360,-435)),0,1,4⟩
/-- Rotation entry 2926 in the panel certificates modulo 61. -/
noncomputable def e61x2926 : Entry := ⟨((192,531,-720),(360,-720,-435),(-819,-192,-360)),0,1,27⟩
/-- Rotation entry 2927 in the panel certificates modulo 61. -/
noncomputable def e61x2927 : Entry := ⟨((-540,165,-720),(-99,-900,-132),(732,0,-549)),0,2,27⟩
/-- Rotation entry 2928 in the panel certificates modulo 61. -/
noncomputable def e61x2928 : Entry := ⟨((-333,-144,840),(-456,792,-45),(-720,-435,-360)),0,1,10⟩
/-- Rotation entry 2929 in the panel certificates modulo 61. -/
noncomputable def e61x2929 : Entry := ⟨((-720,-435,-360),(-192,-360,819),(531,-720,-192)),0,2,10⟩
/-- Rotation entry 2930 in the panel certificates modulo 61. -/
noncomputable def e61x2930 : Entry := ⟨((-898,161,-70),(175,850,-290),(14,-298,-865)),1,1,4⟩
/-- Rotation entry 2931 in the panel certificates modulo 61. -/
noncomputable def e61x2931 : Entry := ⟨((0,-915,0),(915,0,0),(0,0,915)),0,0,0⟩
/-- Rotation entry 2932 in the panel certificates modulo 61. -/
noncomputable def e61x2932 : Entry := ⟨((-540,-720,165),(-99,-132,-900),(732,-549,0)),0,1,24⟩
/-- Rotation entry 2933 in the panel certificates modulo 61. -/
noncomputable def e61x2933 : Entry := ⟨((-531,-720,192),(192,-360,-819),(720,-435,360)),0,2,2⟩
/-- Rotation entry 2934 in the panel certificates modulo 61. -/
noncomputable def e61x2934 : Entry := ⟨((192,-720,531),(360,-435,-720),(-819,-360,-192)),0,2,24⟩
/-- Rotation entry 2935 in the panel certificates modulo 61. -/
noncomputable def e61x2935 : Entry := ⟨((0,0,-915),(-732,-549,0),(-549,732,0)),0,4,0⟩
/-- Rotation entry 2936 in the panel certificates modulo 61. -/
noncomputable def e61x2936 : Entry := ⟨((0,732,549),(0,-549,732),(915,0,0)),0,6,0⟩
/-- Rotation entry 2937 in the panel certificates modulo 61. -/
noncomputable def e61x2937 : Entry := ⟨((-305,610,610),(854,122,305),(122,671,-610)),1,1,0⟩
/-- Rotation entry 2938 in the panel certificates modulo 61. -/
noncomputable def e61x2938 : Entry := ⟨((-675,-540,-300),(-540,300,675),(-300,675,-540)),0,0,31⟩
/-- Rotation entry 2939 in the panel certificates modulo 61. -/
noncomputable def e61x2939 : Entry := ⟨((180,840,-315),(315,-360,-780),(-840,45,-360)),0,0,58⟩
/-- Rotation entry 2940 in the panel certificates modulo 61. -/
noncomputable def e61x2940 : Entry := ⟨((-710,-50,-575),(-175,-850,290),(-550,335,650)),1,0,4⟩
/-- Rotation entry 2941 in the panel certificates modulo 61. -/
noncomputable def e61x2941 : Entry := ⟨((-410,70,-815),(-785,-290,370),(-230,865,190)),1,0,10⟩
/-- Rotation entry 2942 in the panel certificates modulo 61. -/
noncomputable def e61x2942 : Entry := ⟨((-70,815,410),(290,-370,785),(-865,-190,230)),1,0,18⟩
/-- Rotation entry 2943 in the panel certificates modulo 61. -/
noncomputable def e61x2943 : Entry := ⟨((-70,410,815),(290,785,-370),(-865,230,-190)),1,0,20⟩
/-- Rotation entry 2944 in the panel certificates modulo 61. -/
noncomputable def e61x2944 : Entry := ⟨((-335,550,-650),(-50,-710,-575),(850,175,-290)),1,0,21⟩
/-- Rotation entry 2945 in the panel certificates modulo 61. -/
noncomputable def e61x2945 : Entry := ⟨((-410,655,490),(610,610,-305),(545,-190,710)),1,0,44⟩
/-- Rotation entry 2946 in the panel certificates modulo 61. -/
noncomputable def e61x2946 : Entry := ⟨((-910,65,-70),(-70,-910,65),(65,-70,-910)),1,0,50⟩
/-- Rotation entry 2947 in the panel certificates modulo 61. -/
noncomputable def e61x2947 : Entry := ⟨((-385,-10,830),(430,-785,190),(-710,-470,-335)),1,0,52⟩
/-- Rotation entry 2948 in the panel certificates modulo 61. -/
noncomputable def e61x2948 : Entry := ⟨((-815,370,190),(-410,-785,-230),(70,-290,865)),1,0,61⟩
/-- Rotation entry 2949 in the panel certificates modulo 61. -/
noncomputable def e61x2949 : Entry := ⟨((-290,785,-370),(70,410,815),(865,230,-190)),4,0,13⟩
/-- Rotation entry 2950 in the panel certificates modulo 61. -/
noncomputable def e61x2950 : Entry := ⟨((-335,50,-850),(650,-575,-290),(-550,-710,175)),4,0,38⟩
/-- Rotation entry 2951 in the panel certificates modulo 61. -/
noncomputable def e61x2951 : Entry := ⟨((-540,99,-732),(720,-132,-549),(-165,-900,0)),0,6,1⟩
/-- Rotation entry 2952 in the panel certificates modulo 61. -/
noncomputable def e61x2952 : Entry := ⟨((-540,645,-360),(675,612,84),(-300,216,837)),0,6,4⟩
/-- Rotation entry 2953 in the panel certificates modulo 61. -/
noncomputable def e61x2953 : Entry := ⟨((-675,84,-612),(-300,-837,216),(540,-360,-645)),0,6,10⟩
/-- Rotation entry 2954 in the panel certificates modulo 61. -/
noncomputable def e61x2954 : Entry := ⟨((315,564,648),(-360,-540,645),(-780,477,-36)),0,6,13⟩
/-- Rotation entry 2955 in the panel certificates modulo 61. -/
noncomputable def e61x2955 : Entry := ⟨((-840,-315,-180),(315,-408,-756),(-180,756,-483)),0,6,37⟩
/-- Rotation entry 2956 in the panel certificates modulo 61. -/
noncomputable def e61x2956 : Entry := ⟨((-840,180,-315),(-315,-756,408),(-180,483,756)),0,6,38⟩
/-- Rotation entry 2957 in the panel certificates modulo 61. -/
noncomputable def e61x2957 : Entry := ⟨((-315,840,180),(-180,-252,861),(-840,-261,-252)),0,6,39⟩
/-- Rotation entry 2958 in the panel certificates modulo 61. -/
noncomputable def e61x2958 : Entry := ⟨((-360,-699,-468),(315,360,-780),(-780,468,-99)),0,6,45⟩
/-- Rotation entry 2959 in the panel certificates modulo 61. -/
noncomputable def e61x2959 : Entry := ⟨((315,840,180),(180,-252,861),(-840,261,252)),0,6,46⟩
/-- Rotation entry 2960 in the panel certificates modulo 61. -/
noncomputable def e61x2960 : Entry := ⟨((-360,-45,-840),(-720,-456,333),(-435,792,144)),0,6,52⟩
/-- Rotation entry 2961 in the panel certificates modulo 61. -/
noncomputable def e61x2961 : Entry := ⟨((-360,315,780),(645,648,36),(-540,564,-477)),0,6,61⟩
/-- Rotation entry 2962 in the panel certificates modulo 61. -/
noncomputable def e61x2962 : Entry := ⟨((360,315,-780),(-45,-840,-360),(-840,180,-315)),0,0,38⟩
/-- Rotation entry 2963 in the panel certificates modulo 61. -/
noncomputable def e61x2963 : Entry := ⟨((-290,-175,-850),(575,-710,-50),(-650,-550,335)),4,0,20⟩
/-- Rotation entry 2964 in the panel certificates modulo 61. -/
noncomputable def e61x2964 : Entry := ⟨((95,190,-890),(-10,895,190),(-910,10,-95)),4,0,21⟩
/-- Rotation entry 2965 in the panel certificates modulo 61. -/
noncomputable def e61x2965 : Entry := ⟨((-175,710,-550),(290,575,650),(-850,50,335)),1,0,56⟩
/-- Rotation entry 2966 in the panel certificates modulo 61. -/
noncomputable def e61x2966 : Entry := ⟨((-305,-122,-854),(610,610,-305),(610,-671,-122)),1,6,0⟩
/-- Rotation entry 2967 in the panel certificates modulo 61. -/
noncomputable def e61x2967 : Entry := ⟨((-720,-360,-435),(-192,819,-360),(-531,192,720)),0,1,5⟩
/-- Rotation entry 2968 in the panel certificates modulo 61. -/
noncomputable def e61x2968 : Entry := ⟨((-305,610,610),(854,305,122),(122,-610,671)),1,2,0⟩
/-- Rotation entry 2969 in the panel certificates modulo 61. -/
noncomputable def e61x2969 : Entry := ⟨((-710,-575,-50),(-175,290,-850),(-550,650,335)),1,0,2⟩
/-- Rotation entry 2970 in the panel certificates modulo 61. -/
noncomputable def e61x2970 : Entry := ⟨((-335,-650,550),(-50,-575,-710),(850,-290,175)),1,0,23⟩
/-- Rotation entry 2971 in the panel certificates modulo 61. -/
noncomputable def e61x2971 : Entry := ⟨((-910,-70,65),(-70,65,-910),(65,-910,-70)),1,0,33⟩
/-- Rotation entry 2972 in the panel certificates modulo 61. -/
noncomputable def e61x2972 : Entry := ⟨((-550,710,-175),(335,50,-850),(-650,-575,-290)),1,0,35⟩
/-- Rotation entry 2973 in the panel certificates modulo 61. -/
noncomputable def e61x2973 : Entry := ⟨((-385,830,-10),(430,190,-785),(-710,-335,-470)),1,0,42⟩
/-- Rotation entry 2974 in the panel certificates modulo 61. -/
noncomputable def e61x2974 : Entry := ⟨((-410,490,655),(610,-305,610),(545,710,-190)),1,0,51⟩
/-- Rotation entry 2975 in the panel certificates modulo 61. -/
noncomputable def e61x2975 : Entry := ⟨((-190,610,655),(545,610,-410),(-710,305,-490)),4,0,6⟩
/-- Rotation entry 2976 in the panel certificates modulo 61. -/
noncomputable def e61x2976 : Entry := ⟨((-290,-370,785),(70,815,410),(865,-190,230)),4,0,15⟩
/-- Rotation entry 2977 in the panel certificates modulo 61. -/
noncomputable def e61x2977 : Entry := ⟨((50,-335,850),(575,-650,-290),(710,550,175)),4,0,51⟩
/-- Rotation entry 2978 in the panel certificates modulo 61. -/
noncomputable def e61x2978 : Entry := ⟨((-335,-850,50),(650,-290,-575),(-550,175,-710)),4,0,59⟩
/-- Rotation entry 2979 in the panel certificates modulo 61. -/
noncomputable def e61x2979 : Entry := ⟨((-540,-360,645),(675,84,612),(-300,837,216)),0,5,2⟩
/-- Rotation entry 2980 in the panel certificates modulo 61. -/
noncomputable def e61x2980 : Entry := ⟨((-675,-612,84),(-300,216,-837),(540,-645,-360)),0,5,5⟩
/-- Rotation entry 2981 in the panel certificates modulo 61. -/
noncomputable def e61x2981 : Entry := ⟨((-540,-732,99),(720,-549,-132),(-165,0,-900)),0,5,6⟩
/-- Rotation entry 2982 in the panel certificates modulo 61. -/
noncomputable def e61x2982 : Entry := ⟨((315,648,564),(-360,645,-540),(-780,-36,477)),0,5,15⟩
/-- Rotation entry 2983 in the panel certificates modulo 61. -/
noncomputable def e61x2983 : Entry := ⟨((-540,564,477),(645,648,-36),(-360,315,-780)),0,5,35⟩
/-- Rotation entry 2984 in the panel certificates modulo 61. -/
noncomputable def e61x2984 : Entry := ⟨((-360,780,315),(645,36,648),(-540,-477,564)),0,5,37⟩
/-- Rotation entry 2985 in the panel certificates modulo 61. -/
noncomputable def e61x2985 : Entry := ⟨((-360,-840,-45),(-720,333,-456),(-435,144,792)),0,5,42⟩
/-- Rotation entry 2986 in the panel certificates modulo 61. -/
noncomputable def e61x2986 : Entry := ⟨((315,180,840),(180,861,-252),(-840,252,261)),0,5,53⟩
/-- Rotation entry 2987 in the panel certificates modulo 61. -/
noncomputable def e61x2987 : Entry := ⟨((-360,-468,-699),(315,-780,360),(-780,-99,468)),0,5,55⟩
/-- Rotation entry 2988 in the panel certificates modulo 61. -/
noncomputable def e61x2988 : Entry := ⟨((-315,180,840),(-180,861,-252),(-840,-252,-261)),0,5,56⟩
/-- Rotation entry 2989 in the panel certificates modulo 61. -/
noncomputable def e61x2989 : Entry := ⟨((-840,-315,180),(-315,408,-756),(-180,756,483)),0,5,59⟩
/-- Rotation entry 2990 in the panel certificates modulo 61. -/
noncomputable def e61x2990 : Entry := ⟨((-840,-180,-315),(315,-756,-408),(-180,-483,756)),0,5,61⟩
/-- Rotation entry 2991 in the panel certificates modulo 61. -/
noncomputable def e61x2991 : Entry := ⟨((95,-890,190),(-10,190,895),(-910,-95,10)),4,0,23⟩
/-- Rotation entry 2992 in the panel certificates modulo 61. -/
noncomputable def e61x2992 : Entry := ⟨((-645,-36,-648),(540,477,-564),(360,-780,-315)),0,5,37⟩
/-- Rotation entry 2993 in the panel certificates modulo 61. -/
noncomputable def e61x2993 : Entry := ⟨((-710,-305,490),(-190,-610,-655),(545,-610,410)),1,0,7⟩
/-- Rotation entry 2994 in the panel certificates modulo 61. -/
noncomputable def e61x2994 : Entry := ⟨((-720,-435,-360),(-192,-360,819),(-531,720,192)),0,2,10⟩
/-- Rotation entry 2995 in the panel certificates modulo 61. -/
noncomputable def e61x2995 : Entry := ⟨((0,915,0),(732,0,-549),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 2996 in the panel certificates modulo 61. -/
noncomputable def e61x2996 : Entry := ⟨((165,900,0),(-900,165,0),(0,0,915)),0,0,1⟩
/-- Rotation entry 2997 in the panel certificates modulo 61. -/
noncomputable def e61x2997 : Entry := ⟨((435,360,720),(720,-540,-165),(360,645,-540)),0,0,18⟩
/-- Rotation entry 2998 in the panel certificates modulo 61. -/
noncomputable def e61x2998 : Entry := ⟨((840,315,180),(360,-780,-315),(45,360,-840)),0,0,37⟩
/-- Rotation entry 2999 in the panel certificates modulo 61. -/
noncomputable def e61x2999 : Entry := ⟨((780,360,-315),(-360,45,-840),(-315,840,180)),0,0,39⟩
/-- Rotation entry 3000 in the panel certificates modulo 61. -/
noncomputable def e61x3000 : Entry := ⟨((-180,-315,840),(840,-360,45),(315,780,360)),0,0,44⟩
/-- Rotation entry 3001 in the panel certificates modulo 61. -/
noncomputable def e61x3001 : Entry := ⟨((-180,315,840),(-840,-360,-45),(315,-780,360)),0,0,55⟩
/-- Rotation entry 3002 in the panel certificates modulo 61. -/
noncomputable def e61x3002 : Entry := ⟨((840,315,-180),(-45,-360,-840),(-360,780,-315)),0,0,59⟩
/-- Rotation entry 3003 in the panel certificates modulo 61. -/
noncomputable def e61x3003 : Entry := ⟨((360,315,780),(-840,180,315),(-45,-840,360)),0,0,60⟩
/-- Rotation entry 3004 in the panel certificates modulo 61. -/
noncomputable def e61x3004 : Entry := ⟨((-290,370,785),(865,190,230),(-70,815,-410)),2,0,17⟩
/-- Rotation entry 3005 in the panel certificates modulo 61. -/
noncomputable def e61x3005 : Entry := ⟨((95,890,190),(-910,95,10),(-10,-190,895)),2,0,25⟩
/-- Rotation entry 3006 in the panel certificates modulo 61. -/
noncomputable def e61x3006 : Entry := ⟨((910,-65,-70),(-65,70,-910),(70,910,65)),2,0,31⟩
/-- Rotation entry 3007 in the panel certificates modulo 61. -/
noncomputable def e61x3007 : Entry := ⟨((-490,410,655),(305,-610,610),(710,545,190)),2,0,38⟩
/-- Rotation entry 3008 in the panel certificates modulo 61. -/
noncomputable def e61x3008 : Entry := ⟨((335,710,-470),(830,-385,10),(-190,-430,-785)),2,0,41⟩
/-- Rotation entry 3009 in the panel certificates modulo 61. -/
noncomputable def e61x3009 : Entry := ⟨((-70,65,910),(65,-910,70),(910,70,65)),2,0,49⟩
/-- Rotation entry 3010 in the panel certificates modulo 61. -/
noncomputable def e61x3010 : Entry := ⟨((540,360,-645),(477,-780,-36),(564,315,648)),0,3,2⟩
/-- Rotation entry 3011 in the panel certificates modulo 61. -/
noncomputable def e61x3011 : Entry := ⟨((333,840,-144),(-456,45,-792),(-720,360,435)),0,3,8⟩
/-- Rotation entry 3012 in the panel certificates modulo 61. -/
noncomputable def e61x3012 : Entry := ⟨((-252,675,-564),(-864,-300,27),(165,-540,-720)),0,3,9⟩
/-- Rotation entry 3013 in the panel certificates modulo 61. -/
noncomputable def e61x3013 : Entry := ⟨((645,-360,540),(-648,-315,564),(36,780,477)),0,3,24⟩
/-- Rotation entry 3014 in the panel certificates modulo 61. -/
noncomputable def e61x3014 : Entry := ⟨((192,819,-360),(-531,-192,-720),(720,-360,-435)),0,4,8⟩
/-- Rotation entry 3015 in the panel certificates modulo 61. -/
noncomputable def e61x3015 : Entry := ⟨((216,837,300),(-612,-84,675),(-645,360,-540)),0,4,24⟩
/-- Rotation entry 3016 in the panel certificates modulo 61. -/
noncomputable def e61x3016 : Entry := ⟨((-315,-180,840),(756,-483,180),(408,756,315)),0,4,43⟩
/-- Rotation entry 3017 in the panel certificates modulo 61. -/
noncomputable def e61x3017 : Entry := ⟨((-300,837,216),(-540,-360,645),(-675,-84,-612)),0,5,2⟩
/-- Rotation entry 3018 in the panel certificates modulo 61. -/
noncomputable def e61x3018 : Entry := ⟨((-300,-216,837),(675,-612,84),(540,645,360)),0,5,8⟩
/-- Rotation entry 3019 in the panel certificates modulo 61. -/
noncomputable def e61x3019 : Entry := ⟨((900,99,132),(0,-732,549),(165,-540,-720)),0,5,9⟩
/-- Rotation entry 3020 in the panel certificates modulo 61. -/
noncomputable def e61x3020 : Entry := ⟨((540,720,-165),(300,-27,864),(675,-564,-252)),0,5,24⟩
/-- Rotation entry 3021 in the panel certificates modulo 61. -/
noncomputable def e61x3021 : Entry := ⟨((720,-435,360),(540,360,-645),(165,720,540)),0,0,2⟩
/-- Rotation entry 3022 in the panel certificates modulo 61. -/
noncomputable def e61x3022 : Entry := ⟨((430,385,710),(785,-10,-470),(-190,830,-335)),2,0,33⟩
/-- Rotation entry 3023 in the panel certificates modulo 61. -/
noncomputable def e61x3023 : Entry := ⟨((710,470,-335),(430,-785,-190),(385,10,830)),2,0,46⟩
/-- Rotation entry 3024 in the panel certificates modulo 61. -/
noncomputable def e61x3024 : Entry := ⟨((-190,545,-710),(655,-410,-490),(610,610,305)),2,0,53⟩
/-- Rotation entry 3025 in the panel certificates modulo 61. -/
noncomputable def e61x3025 : Entry := ⟨((540,645,360),(-477,-36,780),(564,-648,315)),0,1,8⟩
/-- Rotation entry 3026 in the panel certificates modulo 61. -/
noncomputable def e61x3026 : Entry := ⟨((477,36,780),(564,-648,-315),(-540,-645,360)),0,1,9⟩
/-- Rotation entry 3027 in the panel certificates modulo 61. -/
noncomputable def e61x3027 : Entry := ⟨((819,192,-360),(360,-720,435),(192,531,720)),0,1,28⟩
/-- Rotation entry 3028 in the panel certificates modulo 61. -/
noncomputable def e61x3028 : Entry := ⟨((-477,564,540),(-780,-315,-360),(36,648,-645)),0,1,43⟩
/-- Rotation entry 3029 in the panel certificates modulo 61. -/
noncomputable def e61x3029 : Entry := ⟨((813,-216,360),(360,-45,-840),(216,888,45)),0,1,57⟩
/-- Rotation entry 3030 in the panel certificates modulo 61. -/
noncomputable def e61x3030 : Entry := ⟨((864,300,-27),(165,-540,-720),(-252,675,-564)),0,3,9⟩
/-- Rotation entry 3031 in the panel certificates modulo 61. -/
noncomputable def e61x3031 : Entry := ⟨((99,900,-132),(-732,0,-549),(540,-165,-720)),0,3,28⟩
/-- Rotation entry 3032 in the panel certificates modulo 61. -/
noncomputable def e61x3032 : Entry := ⟨((840,360,-45),(333,-720,456),(144,-435,-792)),0,3,41⟩
/-- Rotation entry 3033 in the panel certificates modulo 61. -/
noncomputable def e61x3033 : Entry := ⟨((-468,360,699),(99,-780,468),(-780,-315,-360)),0,3,43⟩
/-- Rotation entry 3034 in the panel certificates modulo 61. -/
noncomputable def e61x3034 : Entry := ⟨((0,732,-549),(165,-540,-720),(900,99,132)),0,5,9⟩
/-- Rotation entry 3035 in the panel certificates modulo 61. -/
noncomputable def e61x3035 : Entry := ⟨((540,720,-165),(-300,27,-864),(675,-564,-252)),0,5,24⟩
/-- Rotation entry 3036 in the panel certificates modulo 61. -/
noncomputable def e61x3036 : Entry := ⟨((675,-252,564),(540,-165,-720),(300,864,27)),0,5,28⟩
/-- Rotation entry 3037 in the panel certificates modulo 61. -/
noncomputable def e61x3037 : Entry := ⟨((840,261,-252),(180,252,861),(-315,840,-180)),0,5,57⟩
/-- Rotation entry 3038 in the panel certificates modulo 61. -/
noncomputable def e61x3038 : Entry := ⟨((-242,694,545),(-50,-575,710),(-881,-158,-190)),2,1,24⟩
/-- Rotation entry 3039 in the panel certificates modulo 61. -/
noncomputable def e61x3039 : Entry := ⟨((-623,514,-430),(670,490,-385),(-14,577,710)),2,4,28⟩
/-- Rotation entry 3040 in the panel certificates modulo 61. -/
noncomputable def e61x3040 : Entry := ⟨((650,113,634),(-550,566,463),(335,710,-470)),2,5,41⟩
/-- Rotation entry 3041 in the panel certificates modulo 61. -/
noncomputable def e61x3041 : Entry := ⟨((840,180,315),(360,-315,-780),(-45,840,-360)),0,0,61⟩
/-- Rotation entry 3042 in the panel certificates modulo 61. -/
noncomputable def e61x3042 : Entry := ⟨((-10,470,-785),(-830,-335,-190),(-385,710,430)),2,0,32⟩
/-- Rotation entry 3043 in the panel certificates modulo 61. -/
noncomputable def e61x3043 : Entry := ⟨((650,290,-575),(335,-850,-50),(550,175,710)),2,0,36⟩
/-- Rotation entry 3044 in the panel certificates modulo 61. -/
noncomputable def e61x3044 : Entry := ⟨((370,190,815),(290,-865,70),(785,230,-410)),2,0,44⟩
/-- Rotation entry 3045 in the panel certificates modulo 61. -/
noncomputable def e61x3045 : Entry := ⟨((-65,910,-70),(-70,65,910),(-910,-70,-65)),2,0,49⟩
/-- Rotation entry 3046 in the panel certificates modulo 61. -/
noncomputable def e61x3046 : Entry := ⟨((230,410,-785),(-865,-70,-290),(-190,815,370)),2,0,52⟩
/-- Rotation entry 3047 in the panel certificates modulo 61. -/
noncomputable def e61x3047 : Entry := ⟨((710,-175,550),(575,290,-650),(-50,850,335)),2,0,55⟩
/-- Rotation entry 3048 in the panel certificates modulo 61. -/
noncomputable def e61x3048 : Entry := ⟨((-10,830,385),(-470,-335,710),(785,-190,430)),2,0,60⟩
/-- Rotation entry 3049 in the panel certificates modulo 61. -/
noncomputable def e61x3049 : Entry := ⟨((-720,192,531),(435,-360,720),(360,819,192)),0,5,16⟩
/-- Rotation entry 3050 in the panel certificates modulo 61. -/
noncomputable def e61x3050 : Entry := ⟨((720,333,-456),(-435,-144,-792),(360,-840,-45)),0,5,43⟩
/-- Rotation entry 3051 in the panel certificates modulo 61. -/
noncomputable def e61x3051 : Entry := ⟨((-529,722,190),(-722,-554,95),(-190,95,-890)),2,4,9⟩
/-- Rotation entry 3052 in the panel certificates modulo 61. -/
noncomputable def e61x3052 : Entry := ⟨((671,122,610),(-230,-785,410),(-578,454,545)),2,4,43⟩
/-- Rotation entry 3053 in the panel certificates modulo 61. -/
noncomputable def e61x3053 : Entry := ⟨((-720,540,-165),(-360,-645,-540),(-435,-360,720)),0,0,17⟩
/-- Rotation entry 3054 in the panel certificates modulo 61. -/
noncomputable def e61x3054 : Entry := ⟨((780,315,-360),(360,-840,45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 3055 in the panel certificates modulo 61. -/
noncomputable def e61x3055 : Entry := ⟨((-770,385,-310),(-490,-670,385),(-65,490,770)),2,0,8⟩
/-- Rotation entry 3056 in the panel certificates modulo 61. -/
noncomputable def e61x3056 : Entry := ⟨((99,468,-780),(-468,699,360),(780,360,315)),0,4,57⟩
/-- Rotation entry 3057 in the panel certificates modulo 61. -/
noncomputable def e61x3057 : Entry := ⟨((36,477,-780),(-645,-540,-360),(-648,564,315)),0,4,28⟩
/-- Rotation entry 3058 in the panel certificates modulo 61. -/
noncomputable def e61x3058 : Entry := ⟨((305,-610,610),(610,-305,-610),(610,610,305)),2,0,0⟩
/-- Rotation entry 3059 in the panel certificates modulo 61. -/
noncomputable def e61x3059 : Entry := ⟨((675,-300,540),(540,675,-300),(-300,540,675)),0,0,33⟩
/-- Rotation entry 3060 in the panel certificates modulo 61. -/
noncomputable def e61x3060 : Entry := ⟨((540,675,300),(-300,540,-675),(-675,300,540)),0,0,49⟩
/-- Rotation entry 3061 in the panel certificates modulo 61. -/
noncomputable def e61x3061 : Entry := ⟨((575,710,-50),(650,-550,-335),(290,-175,850)),2,0,14⟩
/-- Rotation entry 3062 in the panel certificates modulo 61. -/
noncomputable def e61x3062 : Entry := ⟨((575,650,-290),(-50,-335,-850),(710,-550,175)),2,0,40⟩
/-- Rotation entry 3063 in the panel certificates modulo 61. -/
noncomputable def e61x3063 : Entry := ⟨((830,-385,10),(-335,-710,470),(190,430,785)),2,0,41⟩
/-- Rotation entry 3064 in the panel certificates modulo 61. -/
noncomputable def e61x3064 : Entry := ⟨((549,732,0),(132,-99,-900),(-720,540,-165)),0,1,17⟩
/-- Rotation entry 3065 in the panel certificates modulo 61. -/
noncomputable def e61x3065 : Entry := ⟨((27,300,864),(720,-540,165),(-564,-675,252)),0,3,17⟩
/-- Rotation entry 3066 in the panel certificates modulo 61. -/
noncomputable def e61x3066 : Entry := ⟨((-837,216,300),(-84,612,-675),(360,645,540)),0,4,17⟩
/-- Rotation entry 3067 in the panel certificates modulo 61. -/
noncomputable def e61x3067 : Entry := ⟨((720,192,531),(360,-819,-192),(-435,-360,720)),0,5,17⟩
/-- Rotation entry 3068 in the panel certificates modulo 61. -/
noncomputable def e61x3068 : Entry := ⟨((-70,-406,817),(-865,290,70),(290,767,406)),2,5,43⟩
/-- Rotation entry 3069 in the panel certificates modulo 61. -/
noncomputable def e61x3069 : Entry := ⟨((305,710,490),(610,-545,410),(-610,-190,655)),2,0,29⟩
/-- Rotation entry 3070 in the panel certificates modulo 61. -/
noncomputable def e61x3070 : Entry := ⟨((780,315,360),(-99,780,-468),(-468,360,699)),0,3,43⟩
/-- Rotation entry 3071 in the panel certificates modulo 61. -/
noncomputable def e61x3071 : Entry := ⟨((671,122,610),(122,854,-305),(-610,305,610)),2,4,0⟩
/-- Rotation entry 3072 in the panel certificates modulo 61. -/
noncomputable def e61x3072 : Entry := ⟨((-305,-122,854),(-610,-610,-305),(610,-671,122)),2,5,0⟩
/-- Rotation entry 3073 in the panel certificates modulo 61. -/
noncomputable def e61x3073 : Entry := ⟨((-430,785,190),(710,470,-335),(-385,-10,-830)),2,0,46⟩
/-- Rotation entry 3074 in the panel certificates modulo 61. -/
noncomputable def e61x3074 : Entry := ⟨((-99,900,132),(-732,0,-549),(540,165,-720)),0,3,22⟩
/-- Rotation entry 3075 in the panel certificates modulo 61. -/
noncomputable def e61x3075 : Entry := ⟨((-550,566,463),(650,113,634),(335,710,-470)),2,5,41⟩
/-- Rotation entry 3076 in the panel certificates modulo 61. -/
noncomputable def e61x3076 : Entry := ⟨((792,435,144),(456,-720,-333),(-45,360,-840)),0,3,36⟩
/-- Rotation entry 3077 in the panel certificates modulo 61. -/
noncomputable def e61x3077 : Entry := ⟨((-645,36,648),(-360,-780,-315),(-540,477,-564)),0,5,36⟩
/-- Rotation entry 3078 in the panel certificates modulo 61. -/
noncomputable def e61x3078 : Entry := ⟨((374,815,-182),(518,-70,751),(-655,410,490)),2,3,53⟩
/-- Rotation entry 3079 in the panel certificates modulo 61. -/
noncomputable def e61x3079 : Entry := ⟨((122,305,854),(-610,-610,305),(671,-610,122)),1,3,0⟩
/-- Rotation entry 3080 in the panel certificates modulo 61. -/
noncomputable def e61x3080 : Entry := ⟨((655,610,190),(490,-305,-710),(-410,610,-545)),1,0,6⟩
/-- Rotation entry 3081 in the panel certificates modulo 61. -/
noncomputable def e61x3081 : Entry := ⟨((-710,175,550),(50,-850,335),(575,290,650)),1,0,41⟩
/-- Rotation entry 3082 in the panel certificates modulo 61. -/
noncomputable def e61x3082 : Entry := ⟨((-190,815,-370),(-865,-70,290),(-230,-410,-785)),1,0,46⟩
/-- Rotation entry 3083 in the panel certificates modulo 61. -/
noncomputable def e61x3083 : Entry := ⟨((-865,290,-70),(-190,-370,815),(230,785,410)),1,0,53⟩
/-- Rotation entry 3084 in the panel certificates modulo 61. -/
noncomputable def e61x3084 : Entry := ⟨((720,360,-435),(-456,-45,-792),(-333,840,144)),0,3,4⟩
/-- Rotation entry 3085 in the panel certificates modulo 61. -/
noncomputable def e61x3085 : Entry := ⟨((-435,360,-720),(792,45,-456),(144,840,333)),0,3,16⟩
/-- Rotation entry 3086 in the panel certificates modulo 61. -/
noncomputable def e61x3086 : Entry := ⟨((360,435,720),(819,-360,-192),(192,720,-531)),0,3,25⟩
/-- Rotation entry 3087 in the panel certificates modulo 61. -/
noncomputable def e61x3087 : Entry := ⟨((-99,780,-468),(780,315,360),(468,-360,-699)),0,3,43⟩
/-- Rotation entry 3088 in the panel certificates modulo 61. -/
noncomputable def e61x3088 : Entry := ⟨((-780,360,315),(-477,-540,-564),(36,645,-648)),0,3,52⟩
/-- Rotation entry 3089 in the panel certificates modulo 61. -/
noncomputable def e61x3089 : Entry := ⟨((-785,190,430),(-274,-865,-118),(-382,230,-799)),1,3,38⟩
/-- Rotation entry 3090 in the panel certificates modulo 61. -/
noncomputable def e61x3090 : Entry := ⟨((-1,410,818),(-610,-610,305),(-682,545,-274)),1,3,44⟩
/-- Rotation entry 3091 in the panel certificates modulo 61. -/
noncomputable def e61x3091 : Entry := ⟨((-190,545,710),(610,610,-305),(655,-410,490)),1,0,43⟩
/-- Rotation entry 3092 in the panel certificates modulo 61. -/
noncomputable def e61x3092 : Entry := ⟨((-410,655,490),(-545,190,-710),(-610,-610,305)),1,0,44⟩
/-- Rotation entry 3093 in the panel certificates modulo 61. -/
noncomputable def e61x3093 : Entry := ⟨((-310,-385,770),(770,-490,65),(385,670,490)),1,0,16⟩
/-- Rotation entry 3094 in the panel certificates modulo 61. -/
noncomputable def e61x3094 : Entry := ⟨((290,650,575),(-175,-550,710),(850,-335,-50)),1,0,39⟩
/-- Rotation entry 3095 in the panel certificates modulo 61. -/
noncomputable def e61x3095 : Entry := ⟨((-290,865,70),(370,190,-815),(-785,-230,-410)),1,0,54⟩
/-- Rotation entry 3096 in the panel certificates modulo 61. -/
noncomputable def e61x3096 : Entry := ⟨((-190,815,-370),(-865,-70,290),(230,410,785)),1,0,46⟩
/-- Rotation entry 3097 in the panel certificates modulo 61. -/
noncomputable def e61x3097 : Entry := ⟨((-385,710,-430),(-830,-335,190),(10,-470,-785)),1,0,48⟩
/-- Rotation entry 3098 in the panel certificates modulo 61. -/
noncomputable def e61x3098 : Entry := ⟨((-819,360,192),(360,435,720),(-192,-720,531)),0,3,25⟩
/-- Rotation entry 3099 in the panel certificates modulo 61. -/
noncomputable def e61x3099 : Entry := ⟨((-180,840,315),(756,315,-408),(-483,180,-756)),0,3,45⟩
/-- Rotation entry 3100 in the panel certificates modulo 61. -/
noncomputable def e61x3100 : Entry := ⟨((578,545,-454),(-230,-410,-785),(-671,610,-122)),1,3,46⟩
/-- Rotation entry 3101 in the panel certificates modulo 61. -/
noncomputable def e61x3101 : Entry := ⟨((305,610,610),(122,-671,610),(854,-122,-305)),4,4,0⟩
/-- Rotation entry 3102 in the panel certificates modulo 61. -/
noncomputable def e61x3102 : Entry := ⟨((785,230,410),(-370,-190,815),(-290,865,70)),1,0,54⟩
/-- Rotation entry 3103 in the panel certificates modulo 61. -/
noncomputable def e61x3103 : Entry := ⟨((-564,315,-648),(540,-360,-645),(477,780,-36)),0,3,10⟩
/-- Rotation entry 3104 in the panel certificates modulo 61. -/
noncomputable def e61x3104 : Entry := ⟨((732,0,-549),(0,915,0),(549,0,732)),0,2,0⟩
/-- Rotation entry 3105 in the panel certificates modulo 61. -/
noncomputable def e61x3105 : Entry := ⟨((915,0,0),(0,900,-165),(0,165,900)),0,0,29⟩
/-- Rotation entry 3106 in the panel certificates modulo 61. -/
noncomputable def e61x3106 : Entry := ⟨((575,-50,710),(650,-335,-550),(290,850,-175)),3,0,17⟩
/-- Rotation entry 3107 in the panel certificates modulo 61. -/
noncomputable def e61x3107 : Entry := ⟨((95,190,890),(-910,10,95),(-10,895,-190)),3,0,22⟩
/-- Rotation entry 3108 in the panel certificates modulo 61. -/
noncomputable def e61x3108 : Entry := ⟨((710,-335,470),(430,-190,-785),(385,830,10)),3,0,53⟩
/-- Rotation entry 3109 in the panel certificates modulo 61. -/
noncomputable def e61x3109 : Entry := ⟨((575,-290,650),(-50,-850,-335),(710,175,-550)),3,0,54⟩
/-- Rotation entry 3110 in the panel certificates modulo 61. -/
noncomputable def e61x3110 : Entry := ⟨((830,10,-385),(-335,470,-710),(190,785,430)),3,0,58⟩
/-- Rotation entry 3111 in the panel certificates modulo 61. -/
noncomputable def e61x3111 : Entry := ⟨((540,360,645),(-477,780,-36),(564,315,-648)),0,2,3⟩
/-- Rotation entry 3112 in the panel certificates modulo 61. -/
noncomputable def e61x3112 : Entry := ⟨((477,780,36),(564,-315,-648),(-540,360,-645)),0,2,11⟩
/-- Rotation entry 3113 in the panel certificates modulo 61. -/
noncomputable def e61x3113 : Entry := ⟨((549,0,732),(132,-900,-99),(-720,-165,540)),0,2,14⟩
/-- Rotation entry 3114 in the panel certificates modulo 61. -/
noncomputable def e61x3114 : Entry := ⟨((819,-360,192),(360,435,-720),(192,720,531)),0,2,26⟩
/-- Rotation entry 3115 in the panel certificates modulo 61. -/
noncomputable def e61x3115 : Entry := ⟨((192,-360,819),(-531,-720,-192),(720,-435,-360)),0,3,3⟩
/-- Rotation entry 3116 in the panel certificates modulo 61. -/
noncomputable def e61x3116 : Entry := ⟨((-531,720,-192),(-720,-435,360),(192,360,819)),0,3,11⟩
/-- Rotation entry 3117 in the panel certificates modulo 61. -/
noncomputable def e61x3117 : Entry := ⟨((-837,300,216),(-84,-675,612),(360,540,645)),0,3,14⟩
/-- Rotation entry 3118 in the panel certificates modulo 61. -/
noncomputable def e61x3118 : Entry := ⟨((333,-144,840),(720,-435,-360),(456,792,-45)),0,4,3⟩
/-- Rotation entry 3119 in the panel certificates modulo 61. -/
noncomputable def e61x3119 : Entry := ⟨((27,864,300),(720,165,-540),(-564,252,-675)),0,4,14⟩
/-- Rotation entry 3120 in the panel certificates modulo 61. -/
noncomputable def e61x3120 : Entry := ⟨((99,-132,900),(-732,-549,0),(540,-720,-165)),0,4,26⟩
/-- Rotation entry 3121 in the panel certificates modulo 61. -/
noncomputable def e61x3121 : Entry := ⟨((0,-549,732),(165,-720,-540),(900,132,99)),0,6,11⟩
/-- Rotation entry 3122 in the panel certificates modulo 61. -/
noncomputable def e61x3122 : Entry := ⟨((720,531,192),(360,-192,-819),(-435,720,-360)),0,6,14⟩
/-- Rotation entry 3123 in the panel certificates modulo 61. -/
noncomputable def e61x3123 : Entry := ⟨((675,564,-252),(540,-720,-165),(300,27,864)),0,6,26⟩
/-- Rotation entry 3124 in the panel certificates modulo 61. -/
noncomputable def e61x3124 : Entry := ⟨((305,490,710),(610,-655,190),(-610,-410,545)),3,0,30⟩
/-- Rotation entry 3125 in the panel certificates modulo 61. -/
noncomputable def e61x3125 : Entry := ⟨((-190,-710,545),(655,-490,-410),(610,305,610)),3,0,46⟩
/-- Rotation entry 3126 in the panel certificates modulo 61. -/
noncomputable def e61x3126 : Entry := ⟨((-468,699,360),(99,468,-780),(-780,-360,-315)),0,4,57⟩
/-- Rotation entry 3127 in the panel certificates modulo 61. -/
noncomputable def e61x3127 : Entry := ⟨((-70,817,-406),(-865,70,290),(290,406,767)),3,6,57⟩
/-- Rotation entry 3128 in the panel certificates modulo 61. -/
noncomputable def e61x3128 : Entry := ⟨((915,0,0),(0,900,165),(0,-165,900)),0,0,30⟩
/-- Rotation entry 3129 in the panel certificates modulo 61. -/
noncomputable def e61x3129 : Entry := ⟨((-290,785,370),(865,230,190),(-70,-410,815)),3,0,14⟩
/-- Rotation entry 3130 in the panel certificates modulo 61. -/
noncomputable def e61x3130 : Entry := ⟨((-477,540,564),(-780,-360,-315),(36,-645,648)),0,2,57⟩
/-- Rotation entry 3131 in the panel certificates modulo 61. -/
noncomputable def e61x3131 : Entry := ⟨((-623,-430,514),(670,-385,490),(-14,710,577)),3,3,26⟩
/-- Rotation entry 3132 in the panel certificates modulo 61. -/
noncomputable def e61x3132 : Entry := ⟨((-99,132,900),(-732,-549,0),(540,-720,165)),0,4,25⟩
/-- Rotation entry 3133 in the panel certificates modulo 61. -/
noncomputable def e61x3133 : Entry := ⟨((518,751,-70),(374,-182,815),(-655,490,410)),3,4,46⟩
/-- Rotation entry 3134 in the panel certificates modulo 61. -/
noncomputable def e61x3134 : Entry := ⟨((122,-305,854),(671,610,122),(-610,610,305)),3,3,0⟩
/-- Rotation entry 3135 in the panel certificates modulo 61. -/
noncomputable def e61x3135 : Entry := ⟨((430,710,385),(785,-470,-10),(-190,-335,830)),3,0,50⟩
/-- Rotation entry 3136 in the panel certificates modulo 61. -/
noncomputable def e61x3136 : Entry := ⟨((-645,648,36),(-360,-315,-780),(-540,-564,477)),0,6,60⟩
/-- Rotation entry 3137 in the panel certificates modulo 61. -/
noncomputable def e61x3137 : Entry := ⟨((-70,910,65),(65,70,-910),(910,65,70)),3,0,34⟩
/-- Rotation entry 3138 in the panel certificates modulo 61. -/
noncomputable def e61x3138 : Entry := ⟨((813,360,-216),(360,-840,-45),(216,45,888)),0,2,43⟩
/-- Rotation entry 3139 in the panel certificates modulo 61. -/
noncomputable def e61x3139 : Entry := ⟨((-612,675,-84),(645,540,-360),(216,300,837)),0,3,27⟩
/-- Rotation entry 3140 in the panel certificates modulo 61. -/
noncomputable def e61x3140 : Entry := ⟨((645,540,-360),(-648,564,-315),(36,477,780)),0,4,27⟩
/-- Rotation entry 3141 in the panel certificates modulo 61. -/
noncomputable def e61x3141 : Entry := ⟨((540,-165,720),(-300,-864,27),(675,-252,-564)),0,6,27⟩
/-- Rotation entry 3142 in the panel certificates modulo 61. -/
noncomputable def e61x3142 : Entry := ⟨((840,-252,261),(180,861,252),(-315,-180,840)),0,6,43⟩
/-- Rotation entry 3143 in the panel certificates modulo 61. -/
noncomputable def e61x3143 : Entry := ⟨((-242,545,694),(-50,710,-575),(-881,-190,-158)),3,2,27⟩
/-- Rotation entry 3144 in the panel certificates modulo 61. -/
noncomputable def e61x3144 : Entry := ⟨((645,360,540),(-540,720,165),(-360,-435,720)),0,0,26⟩
/-- Rotation entry 3145 in the panel certificates modulo 61. -/
noncomputable def e61x3145 : Entry := ⟨((360,-840,45),(780,315,-360),(315,180,840)),0,0,53⟩
/-- Rotation entry 3146 in the panel certificates modulo 61. -/
noncomputable def e61x3146 : Entry := ⟨((540,-645,360),(477,-36,-780),(564,648,315)),0,4,4⟩
/-- Rotation entry 3147 in the panel certificates modulo 61. -/
noncomputable def e61x3147 : Entry := ⟨((-300,216,837),(-540,645,-360),(-675,-612,-84)),0,6,4⟩
/-- Rotation entry 3148 in the panel certificates modulo 61. -/
noncomputable def e61x3148 : Entry := ⟨((540,-165,720),(300,864,-27),(675,-252,-564)),0,6,27⟩
/-- Rotation entry 3149 in the panel certificates modulo 61. -/
noncomputable def e61x3149 : Entry := ⟨((-65,-70,910),(-70,910,65),(-910,-65,-70)),3,0,34⟩
/-- Rotation entry 3150 in the panel certificates modulo 61. -/
noncomputable def e61x3150 : Entry := ⟨((-10,385,830),(-470,710,-335),(785,430,-190)),3,0,36⟩
/-- Rotation entry 3151 in the panel certificates modulo 61. -/
noncomputable def e61x3151 : Entry := ⟨((230,-785,410),(-865,-290,-70),(-190,370,815)),3,0,42⟩
/-- Rotation entry 3152 in the panel certificates modulo 61. -/
noncomputable def e61x3152 : Entry := ⟨((-10,-785,470),(-830,-190,-335),(-385,430,710)),3,0,47⟩
/-- Rotation entry 3153 in the panel certificates modulo 61. -/
noncomputable def e61x3153 : Entry := ⟨((370,815,190),(290,70,-865),(785,-410,230)),3,0,51⟩
/-- Rotation entry 3154 in the panel certificates modulo 61. -/
noncomputable def e61x3154 : Entry := ⟨((650,-575,290),(335,-50,-850),(550,710,175)),3,0,60⟩
/-- Rotation entry 3155 in the panel certificates modulo 61. -/
noncomputable def e61x3155 : Entry := ⟨((720,-165,540),(549,0,-732),(132,900,99)),0,3,19⟩
/-- Rotation entry 3156 in the panel certificates modulo 61. -/
noncomputable def e61x3156 : Entry := ⟨((216,300,837),(-612,675,-84),(-645,-540,360)),0,3,27⟩
/-- Rotation entry 3157 in the panel certificates modulo 61. -/
noncomputable def e61x3157 : Entry := ⟨((720,-456,333),(-435,-792,-144),(360,-45,-840)),0,6,57⟩
/-- Rotation entry 3158 in the panel certificates modulo 61. -/
noncomputable def e61x3158 : Entry := ⟨((-529,190,722),(-722,95,-554),(-190,-890,95)),3,3,11⟩
/-- Rotation entry 3159 in the panel certificates modulo 61. -/
noncomputable def e61x3159 : Entry := ⟨((671,610,122),(-230,410,-785),(578,-545,-454)),3,3,57⟩
/-- Rotation entry 3160 in the panel certificates modulo 61. -/
noncomputable def e61x3160 : Entry := ⟨((36,-780,477),(-645,-360,-540),(-648,315,564)),0,3,26⟩
/-- Rotation entry 3161 in the panel certificates modulo 61. -/
noncomputable def e61x3161 : Entry := ⟨((99,-780,468),(-468,360,699),(780,315,360)),0,3,43⟩
/-- Rotation entry 3162 in the panel certificates modulo 61. -/
noncomputable def e61x3162 : Entry := ⟨((-815,-410,70),(190,-230,865),(-370,785,290)),1,0,22⟩
/-- Rotation entry 3163 in the panel certificates modulo 61. -/
noncomputable def e61x3163 : Entry := ⟨((-190,-370,815),(-865,290,-70),(-230,-785,-410)),1,0,53⟩
/-- Rotation entry 3164 in the panel certificates modulo 61. -/
noncomputable def e61x3164 : Entry := ⟨((-190,710,545),(610,-305,610),(655,490,-410)),1,0,57⟩
/-- Rotation entry 3165 in the panel certificates modulo 61. -/
noncomputable def e61x3165 : Entry := ⟨((-435,-720,360),(792,-456,45),(144,333,840)),0,4,19⟩
/-- Rotation entry 3166 in the panel certificates modulo 61. -/
noncomputable def e61x3166 : Entry := ⟨((575,50,710),(650,335,-550),(-290,850,175)),1,0,15⟩
/-- Rotation entry 3167 in the panel certificates modulo 61. -/
noncomputable def e61x3167 : Entry := ⟨((-710,550,175),(50,335,-850),(575,650,290)),1,0,58⟩
/-- Rotation entry 3168 in the panel certificates modulo 61. -/
noncomputable def e61x3168 : Entry := ⟨((720,-435,360),(-456,-792,-45),(-333,144,840)),0,4,2⟩
/-- Rotation entry 3169 in the panel certificates modulo 61. -/
noncomputable def e61x3169 : Entry := ⟨((-780,315,360),(-477,-564,-540),(36,-648,645)),0,4,42⟩
/-- Rotation entry 3170 in the panel certificates modulo 61. -/
noncomputable def e61x3170 : Entry := ⟨((-99,-468,780),(780,360,315),(468,-699,-360)),0,4,57⟩
/-- Rotation entry 3171 in the panel certificates modulo 61. -/
noncomputable def e61x3171 : Entry := ⟨((-1,818,410),(-610,305,-610),(-682,-274,545)),1,4,51⟩
/-- Rotation entry 3172 in the panel certificates modulo 61. -/
noncomputable def e61x3172 : Entry := ⟨((-463,734,290),(190,430,-785),(-766,-337,-370)),1,4,55⟩
/-- Rotation entry 3173 in the panel certificates modulo 61. -/
noncomputable def e61x3173 : Entry := ⟨((785,410,230),(-370,815,-190),(-290,70,865)),1,0,40⟩
/-- Rotation entry 3174 in the panel certificates modulo 61. -/
noncomputable def e61x3174 : Entry := ⟨((290,575,650),(-175,710,-550),(850,-50,-335)),1,0,56⟩
/-- Rotation entry 3175 in the panel certificates modulo 61. -/
noncomputable def e61x3175 : Entry := ⟨((-564,-648,315),(540,-645,-360),(477,-36,780)),0,4,5⟩
/-- Rotation entry 3176 in the panel certificates modulo 61. -/
noncomputable def e61x3176 : Entry := ⟨((-360,780,-315),(-699,-468,-360),(-468,99,780)),0,4,59⟩
/-- Rotation entry 3177 in the panel certificates modulo 61. -/
noncomputable def e61x3177 : Entry := ⟨((-310,770,-385),(770,65,-490),(385,490,670)),1,0,19⟩
/-- Rotation entry 3178 in the panel certificates modulo 61. -/
noncomputable def e61x3178 : Entry := ⟨((-865,-70,290),(-190,815,-370),(-230,-410,-785)),1,0,46⟩
/-- Rotation entry 3179 in the panel certificates modulo 61. -/
noncomputable def e61x3179 : Entry := ⟨((-190,-370,815),(-865,290,-70),(230,785,410)),1,0,53⟩
/-- Rotation entry 3180 in the panel certificates modulo 61. -/
noncomputable def e61x3180 : Entry := ⟨((-385,-430,710),(-830,190,-335),(10,-785,-470)),1,0,31⟩
/-- Rotation entry 3181 in the panel certificates modulo 61. -/
noncomputable def e61x3181 : Entry := ⟨((-819,192,360),(360,720,435),(-192,531,-720)),0,4,22⟩
/-- Rotation entry 3182 in the panel certificates modulo 61. -/
noncomputable def e61x3182 : Entry := ⟨((-180,315,840),(756,-408,315),(-483,-756,180)),0,4,55⟩
/-- Rotation entry 3183 in the panel certificates modulo 61. -/
noncomputable def e61x3183 : Entry := ⟨((578,-454,545),(230,785,410),(-671,-122,610)),1,4,53⟩
/-- Rotation entry 3184 in the panel certificates modulo 61. -/
noncomputable def e61x3184 : Entry := ⟨((305,610,610),(122,610,-671),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 3185 in the panel certificates modulo 61. -/
noncomputable def e61x3185 : Entry := ⟨((-305,-610,-610),(122,610,-671),(854,-305,-122)),4,3,0⟩
/-- Rotation entry 3186 in the panel certificates modulo 61. -/
noncomputable def e61x3186 : Entry := ⟨((360,45,840),(-315,-840,180),(780,-360,-315)),0,0,52⟩
/-- Rotation entry 3187 in the panel certificates modulo 61. -/
noncomputable def e61x3187 : Entry := ⟨((-840,360,45),(-144,-435,792),(333,720,456)),0,3,54⟩
/-- Rotation entry 3188 in the panel certificates modulo 61. -/
noncomputable def e61x3188 : Entry := ⟨((-490,-670,-385),(770,-385,-310),(65,-490,770)),1,0,9⟩
/-- Rotation entry 3189 in the panel certificates modulo 61. -/
noncomputable def e61x3189 : Entry := ⟨((-490,-385,-670),(770,-310,-385),(65,770,-490)),1,0,11⟩
/-- Rotation entry 3190 in the panel certificates modulo 61. -/
noncomputable def e61x3190 : Entry := ⟨((-192,-531,720),(360,-720,-435),(-819,-192,-360)),0,1,27⟩
/-- Rotation entry 3191 in the panel certificates modulo 61. -/
noncomputable def e61x3191 : Entry := ⟨((-360,45,840),(-216,-888,-45),(-813,216,-360)),0,1,57⟩
/-- Rotation entry 3192 in the panel certificates modulo 61. -/
noncomputable def e61x3192 : Entry := ⟨((-192,720,-531),(360,-435,-720),(-819,-360,-192)),0,2,24⟩
/-- Rotation entry 3193 in the panel certificates modulo 61. -/
noncomputable def e61x3193 : Entry := ⟨((-694,158,575),(545,-190,710),(242,881,50)),1,1,44⟩
/-- Rotation entry 3194 in the panel certificates modulo 61. -/
noncomputable def e61x3194 : Entry := ⟨((-300,540,-675),(540,675,300),(675,-300,-540)),0,0,49⟩
/-- Rotation entry 3195 in the panel certificates modulo 61. -/
noncomputable def e61x3195 : Entry := ⟨((-890,-95,190),(95,-910,-10),(-190,-10,-895)),1,0,17⟩
/-- Rotation entry 3196 in the panel certificates modulo 61. -/
noncomputable def e61x3196 : Entry := ⟨((144,-333,-840),(435,-720,360),(-792,-456,45)),0,1,14⟩
/-- Rotation entry 3197 in the panel certificates modulo 61. -/
noncomputable def e61x3197 : Entry := ⟨((-675,-540,300),(612,-645,216),(-84,-360,-837)),0,2,50⟩
/-- Rotation entry 3198 in the panel certificates modulo 61. -/
noncomputable def e61x3198 : Entry := ⟨((-694,575,158),(545,710,-190),(242,50,881)),1,2,51⟩
/-- Rotation entry 3199 in the panel certificates modulo 61. -/
noncomputable def e61x3199 : Entry := ⟨((-890,190,-95),(95,-10,-910),(-190,-895,-10)),1,0,14⟩
/-- Rotation entry 3200 in the panel certificates modulo 61. -/
noncomputable def e61x3200 : Entry := ⟨((-675,300,-540),(612,216,-645),(-84,-837,-360)),0,1,33⟩
/-- Rotation entry 3201 in the panel certificates modulo 61. -/
noncomputable def e61x3201 : Entry := ⟨((144,-840,-333),(435,360,-720),(-792,45,-456)),0,2,17⟩
/-- Rotation entry 3202 in the panel certificates modulo 61. -/
noncomputable def e61x3202 : Entry := ⟨((-610,-122,671),(610,305,610),(-305,854,-122)),3,6,0⟩
/-- Rotation entry 3203 in the panel certificates modulo 61. -/
noncomputable def e61x3203 : Entry := ⟨((-710,490,-305),(-190,-655,-610),(545,410,-610)),1,0,12⟩
/-- Rotation entry 3204 in the panel certificates modulo 61. -/
noncomputable def e61x3204 : Entry := ⟨((-710,550,175),(-50,-335,850),(575,650,290)),1,0,58⟩
/-- Rotation entry 3205 in the panel certificates modulo 61. -/
noncomputable def e61x3205 : Entry := ⟨((-333,456,720),(144,792,-435),(-840,-45,-360)),0,1,45⟩
/-- Rotation entry 3206 in the panel certificates modulo 61. -/
noncomputable def e61x3206 : Entry := ⟨((-564,-540,-477),(648,-645,-36),(-315,-360,780)),0,2,45⟩
/-- Rotation entry 3207 in the panel certificates modulo 61. -/
noncomputable def e61x3207 : Entry := ⟨((-477,-540,564),(36,645,648),(-780,360,-315)),0,2,46⟩
/-- Rotation entry 3208 in the panel certificates modulo 61. -/
noncomputable def e61x3208 : Entry := ⟨((0,732,549),(165,540,-720),(-900,99,-132)),0,6,5⟩
/-- Rotation entry 3209 in the panel certificates modulo 61. -/
noncomputable def e61x3209 : Entry := ⟨((-360,-720,435),(45,456,792),(-840,333,-144)),0,6,21⟩
/-- Rotation entry 3210 in the panel certificates modulo 61. -/
noncomputable def e61x3210 : Entry := ⟨((-238,866,-175),(-241,-238,-850),(-850,-175,290)),1,1,21⟩
/-- Rotation entry 3211 in the panel certificates modulo 61. -/
noncomputable def e61x3211 : Entry := ⟨((-830,-302,-239),(190,-815,370),(-335,286,802)),1,6,46⟩
/-- Rotation entry 3212 in the panel certificates modulo 61. -/
noncomputable def e61x3212 : Entry := ⟨((-610,671,-122),(610,610,305),(-305,-122,854)),2,5,0⟩
/-- Rotation entry 3213 in the panel certificates modulo 61. -/
noncomputable def e61x3213 : Entry := ⟨((-710,175,550),(-50,850,-335),(575,290,650)),1,0,41⟩
/-- Rotation entry 3214 in the panel certificates modulo 61. -/
noncomputable def e61x3214 : Entry := ⟨((-477,564,-540),(36,648,645),(-780,-315,360)),0,1,53⟩
/-- Rotation entry 3215 in the panel certificates modulo 61. -/
noncomputable def e61x3215 : Entry := ⟨((-564,-477,-540),(648,-36,-645),(-315,780,-360)),0,1,55⟩
/-- Rotation entry 3216 in the panel certificates modulo 61. -/
noncomputable def e61x3216 : Entry := ⟨((-333,720,456),(144,-435,792),(-840,-360,-45)),0,2,55⟩
/-- Rotation entry 3217 in the panel certificates modulo 61. -/
noncomputable def e61x3217 : Entry := ⟨((0,549,732),(165,-720,540),(-900,-132,99)),0,5,10⟩
/-- Rotation entry 3218 in the panel certificates modulo 61. -/
noncomputable def e61x3218 : Entry := ⟨((-360,435,-720),(45,792,456),(-840,-144,333)),0,5,23⟩
/-- Rotation entry 3219 in the panel certificates modulo 61. -/
noncomputable def e61x3219 : Entry := ⟨((-238,-175,866),(-241,-850,-238),(-850,290,-175)),1,2,23⟩
/-- Rotation entry 3220 in the panel certificates modulo 61. -/
noncomputable def e61x3220 : Entry := ⟨((-830,-239,-302),(190,370,-815),(-335,802,286)),1,5,53⟩
/-- Rotation entry 3221 in the panel certificates modulo 61. -/
noncomputable def e61x3221 : Entry := ⟨((670,385,-490),(-490,770,-65),(385,310,770)),2,0,23⟩
/-- Rotation entry 3222 in the panel certificates modulo 61. -/
noncomputable def e61x3222 : Entry := ⟨((-564,648,315),(-540,-645,360),(477,36,780)),0,1,9⟩
/-- Rotation entry 3223 in the panel certificates modulo 61. -/
noncomputable def e61x3223 : Entry := ⟨((-360,645,540),(-837,-216,-300),(84,612,-675)),0,1,16⟩
/-- Rotation entry 3224 in the panel certificates modulo 61. -/
noncomputable def e61x3224 : Entry := ⟨((435,-360,720),(-720,192,531),(360,819,192)),0,5,16⟩
/-- Rotation entry 3225 in the panel certificates modulo 61. -/
noncomputable def e61x3225 : Entry := ⟨((766,337,-370),(-190,-430,-785),(463,-734,290)),2,4,41⟩
/-- Rotation entry 3226 in the panel certificates modulo 61. -/
noncomputable def e61x3226 : Entry := ⟨((780,99,-468),(315,-780,360),(360,468,699)),0,5,55⟩
/-- Rotation entry 3227 in the panel certificates modulo 61. -/
noncomputable def e61x3227 : Entry := ⟨((-850,290,175),(-335,-650,-550),(50,575,-710)),2,0,24⟩
/-- Rotation entry 3228 in the panel certificates modulo 61. -/
noncomputable def e61x3228 : Entry := ⟨((-70,290,865),(-410,-785,230),(815,-370,190)),2,0,35⟩
/-- Rotation entry 3229 in the panel certificates modulo 61. -/
noncomputable def e61x3229 : Entry := ⟨((564,-27,720),(675,-300,-540),(252,864,-165)),0,4,49⟩
/-- Rotation entry 3230 in the panel certificates modulo 61. -/
noncomputable def e61x3230 : Entry := ⟨((602,686,-65),(-689,598,-70),(-10,95,910)),2,1,2⟩
/-- Rotation entry 3231 in the panel certificates modulo 61. -/
noncomputable def e61x3231 : Entry := ⟨((-305,610,-610),(122,-610,-671),(-854,-305,122)),2,3,0⟩
/-- Rotation entry 3232 in the panel certificates modulo 61. -/
noncomputable def e61x3232 : Entry := ⟨((-10,830,385),(470,335,-710),(785,-190,430)),2,0,60⟩
/-- Rotation entry 3233 in the panel certificates modulo 61. -/
noncomputable def e61x3233 : Entry := ⟨((-699,468,-360),(-468,-99,780),(360,780,315)),0,1,36⟩
/-- Rotation entry 3234 in the panel certificates modulo 61. -/
noncomputable def e61x3234 : Entry := ⟨((564,648,315),(-477,36,780),(-540,645,-360)),0,4,4⟩
/-- Rotation entry 3235 in the panel certificates modulo 61. -/
noncomputable def e61x3235 : Entry := ⟨((-612,-84,675),(645,-360,540),(216,837,300)),0,4,24⟩
/-- Rotation entry 3236 in the panel certificates modulo 61. -/
noncomputable def e61x3236 : Entry := ⟨((610,-610,305),(-671,-610,122),(122,-305,-854)),4,2,0⟩
/-- Rotation entry 3237 in the panel certificates modulo 61. -/
noncomputable def e61x3237 : Entry := ⟨((-540,-645,-360),(-720,360,435),(-165,540,-720)),0,0,8⟩
/-- Rotation entry 3238 in the panel certificates modulo 61. -/
noncomputable def e61x3238 : Entry := ⟨((-300,-540,-675),(-540,675,-300),(675,300,-540)),0,0,32⟩
/-- Rotation entry 3239 in the panel certificates modulo 61. -/
noncomputable def e61x3239 : Entry := ⟨((360,-315,-780),(840,180,315),(45,-840,360)),0,0,61⟩
/-- Rotation entry 3240 in the panel certificates modulo 61. -/
noncomputable def e61x3240 : Entry := ⟨((895,-10,-190),(-10,910,-95),(-190,-95,-890)),4,0,5⟩
/-- Rotation entry 3241 in the panel certificates modulo 61. -/
noncomputable def e61x3241 : Entry := ⟨((895,-190,-10),(-10,-95,910),(-190,-890,-95)),4,0,10⟩
/-- Rotation entry 3242 in the panel certificates modulo 61. -/
noncomputable def e61x3242 : Entry := ⟨((-490,-65,-770),(385,770,-310),(670,-490,-385)),4,0,22⟩
/-- Rotation entry 3243 in the panel certificates modulo 61. -/
noncomputable def e61x3243 : Entry := ⟨((-370,-290,-785),(-815,-70,410),(190,-865,230)),4,0,24⟩
/-- Rotation entry 3244 in the panel certificates modulo 61. -/
noncomputable def e61x3244 : Entry := ⟨((-490,-770,-65),(385,-310,770),(670,-385,-490)),4,0,25⟩
/-- Rotation entry 3245 in the panel certificates modulo 61. -/
noncomputable def e61x3245 : Entry := ⟨((305,-710,490),(610,545,410),(610,-190,-655)),4,0,30⟩
/-- Rotation entry 3246 in the panel certificates modulo 61. -/
noncomputable def e61x3246 : Entry := ⟨((-430,-710,385),(-785,470,-10),(-190,-335,-830)),4,0,31⟩
/-- Rotation entry 3247 in the panel certificates modulo 61. -/
noncomputable def e61x3247 : Entry := ⟨((-335,50,-850),(-650,575,290),(-550,-710,175)),4,0,38⟩
/-- Rotation entry 3248 in the panel certificates modulo 61. -/
noncomputable def e61x3248 : Entry := ⟨((290,-650,-575),(850,335,50),(-175,550,-710)),4,0,46⟩
/-- Rotation entry 3249 in the panel certificates modulo 61. -/
noncomputable def e61x3249 : Entry := ⟨((-10,385,-830),(785,430,190),(470,-710,-335)),4,0,62⟩
/-- Rotation entry 3250 in the panel certificates modulo 61. -/
noncomputable def e61x3250 : Entry := ⟨((720,-360,435),(-531,-192,720),(-192,-819,-360)),0,4,9⟩
/-- Rotation entry 3251 in the panel certificates modulo 61. -/
noncomputable def e61x3251 : Entry := ⟨((165,-720,-540),(864,-27,300),(252,564,-675)),0,4,11⟩
/-- Rotation entry 3252 in the panel certificates modulo 61. -/
noncomputable def e61x3252 : Entry := ⟨((564,-252,-675),(27,864,-300),(-720,-165,-540)),0,4,13⟩
/-- Rotation entry 3253 in the panel certificates modulo 61. -/
noncomputable def e61x3253 : Entry := ⟨((549,-732,0),(720,540,-165),(-132,-99,-900)),0,4,16⟩
/-- Rotation entry 3254 in the panel certificates modulo 61. -/
noncomputable def e61x3254 : Entry := ⟨((-252,-864,-165),(-564,27,720),(675,-300,540)),0,4,33⟩
/-- Rotation entry 3255 in the panel certificates modulo 61. -/
noncomputable def e61x3255 : Entry := ⟨((216,-813,-360),(45,-360,840),(-888,-216,-45)),0,4,36⟩
/-- Rotation entry 3256 in the panel certificates modulo 61. -/
noncomputable def e61x3256 : Entry := ⟨((756,-483,180),(-315,-180,840),(-408,-756,-315)),0,4,43⟩
/-- Rotation entry 3257 in the panel certificates modulo 61. -/
noncomputable def e61x3257 : Entry := ⟨((180,-840,-315),(-861,-252,180),(252,-261,840)),0,4,45⟩
/-- Rotation entry 3258 in the panel certificates modulo 61. -/
noncomputable def e61x3258 : Entry := ⟨((612,-216,-645),(675,300,540),(84,-837,360)),0,4,48⟩
/-- Rotation entry 3259 in the panel certificates modulo 61. -/
noncomputable def e61x3259 : Entry := ⟨((675,-300,-540),(564,-27,720),(-252,-864,165)),0,4,49⟩
/-- Rotation entry 3260 in the panel certificates modulo 61. -/
noncomputable def e61x3260 : Entry := ⟨((-45,-840,360),(-792,-144,-435),(456,-333,-720)),0,4,60⟩
/-- Rotation entry 3261 in the panel certificates modulo 61. -/
noncomputable def e61x3261 : Entry := ⟨((540,-720,-165),(675,564,-252),(-300,-27,-864)),0,6,26⟩
/-- Rotation entry 3262 in the panel certificates modulo 61. -/
noncomputable def e61x3262 : Entry := ⟨((-435,-792,-144),(-720,456,-333),(-360,45,840)),0,6,57⟩
/-- Rotation entry 3263 in the panel certificates modulo 61. -/
noncomputable def e61x3263 : Entry := ⟨((610,-655,-190),(122,-146,895),(-671,-622,-10)),4,4,29⟩
/-- Rotation entry 3264 in the panel certificates modulo 61. -/
noncomputable def e61x3264 : Entry := ⟨((-699,-360,468),(-468,780,-99),(360,315,780)),0,2,60⟩
/-- Rotation entry 3265 in the panel certificates modulo 61. -/
noncomputable def e61x3265 : Entry := ⟨((-550,463,566),(650,634,113),(335,-470,710)),3,6,58⟩
/-- Rotation entry 3266 in the panel certificates modulo 61. -/
noncomputable def e61x3266 : Entry := ⟨((-490,-65,770),(-385,-770,-310),(670,-490,385)),3,0,21⟩
/-- Rotation entry 3267 in the panel certificates modulo 61. -/
noncomputable def e61x3267 : Entry := ⟨((-564,315,648),(-540,360,-645),(477,780,36)),0,2,11⟩
/-- Rotation entry 3268 in the panel certificates modulo 61. -/
noncomputable def e61x3268 : Entry := ⟨((-360,540,645),(-837,-300,-216),(84,-675,612)),0,2,19⟩
/-- Rotation entry 3269 in the panel certificates modulo 61. -/
noncomputable def e61x3269 : Entry := ⟨((435,720,-360),(-720,531,192),(360,192,819)),0,6,19⟩
/-- Rotation entry 3270 in the panel certificates modulo 61. -/
noncomputable def e61x3270 : Entry := ⟨((766,-370,337),(-190,-785,-430),(463,290,-734)),3,3,58⟩
/-- Rotation entry 3271 in the panel certificates modulo 61. -/
noncomputable def e61x3271 : Entry := ⟨((780,-468,99),(315,360,-780),(360,699,468)),0,6,45⟩
/-- Rotation entry 3272 in the panel certificates modulo 61. -/
noncomputable def e61x3272 : Entry := ⟨((602,-65,686),(-689,-70,598),(-10,910,95)),3,2,4⟩
/-- Rotation entry 3273 in the panel certificates modulo 61. -/
noncomputable def e61x3273 : Entry := ⟨((-10,385,830),(470,-710,335),(785,430,-190)),3,0,36⟩
/-- Rotation entry 3274 in the panel certificates modulo 61. -/
noncomputable def e61x3274 : Entry := ⟨((165,540,720),(-252,-675,564),(864,-300,27)),0,2,4⟩
/-- Rotation entry 3275 in the panel certificates modulo 61. -/
noncomputable def e61x3275 : Entry := ⟨((-335,650,550),(850,290,175),(-50,575,-710)),3,0,25⟩
/-- Rotation entry 3276 in the panel certificates modulo 61. -/
noncomputable def e61x3276 : Entry := ⟨((-850,175,290),(-335,-550,-650),(50,-710,575)),3,0,27⟩
/-- Rotation entry 3277 in the panel certificates modulo 61. -/
noncomputable def e61x3277 : Entry := ⟨((252,-165,864),(675,-540,-300),(564,720,-27)),0,3,34⟩
/-- Rotation entry 3278 in the panel certificates modulo 61. -/
noncomputable def e61x3278 : Entry := ⟨((671,610,122),(-230,410,-785),(-578,545,454)),3,3,57⟩
/-- Rotation entry 3279 in the panel certificates modulo 61. -/
noncomputable def e61x3279 : Entry := ⟨((564,315,648),(-477,780,36),(-540,-360,645)),0,3,2⟩
/-- Rotation entry 3280 in the panel certificates modulo 61. -/
noncomputable def e61x3280 : Entry := ⟨((252,675,564),(864,-300,-27),(165,540,-720)),0,3,5⟩
/-- Rotation entry 3281 in the panel certificates modulo 61. -/
noncomputable def e61x3281 : Entry := ⟨((132,900,99),(720,-165,540),(-549,0,732)),0,3,19⟩
/-- Rotation entry 3282 in the panel certificates modulo 61. -/
noncomputable def e61x3282 : Entry := ⟨((610,305,-610),(-671,122,-610),(122,-854,-305)),4,1,0⟩
/-- Rotation entry 3283 in the panel certificates modulo 61. -/
noncomputable def e61x3283 : Entry := ⟨((50,-575,-710),(335,-650,550),(-850,-290,175)),4,0,26⟩
/-- Rotation entry 3284 in the panel certificates modulo 61. -/
noncomputable def e61x3284 : Entry := ⟨((-370,-785,-290),(-815,410,-70),(190,230,-865)),4,0,27⟩
/-- Rotation entry 3285 in the panel certificates modulo 61. -/
noncomputable def e61x3285 : Entry := ⟨((305,490,-710),(610,410,545),(610,-655,-190)),4,0,29⟩
/-- Rotation entry 3286 in the panel certificates modulo 61. -/
noncomputable def e61x3286 : Entry := ⟨((-290,-70,-865),(-785,410,230),(370,815,-190)),4,0,45⟩
/-- Rotation entry 3287 in the panel certificates modulo 61. -/
noncomputable def e61x3287 : Entry := ⟨((290,-650,-575),(175,-550,710),(-850,-335,-50)),4,0,46⟩
/-- Rotation entry 3288 in the panel certificates modulo 61. -/
noncomputable def e61x3288 : Entry := ⟨((-430,385,-710),(-785,-10,470),(-190,-830,-335)),4,0,48⟩
/-- Rotation entry 3289 in the panel certificates modulo 61. -/
noncomputable def e61x3289 : Entry := ⟨((290,-575,-650),(850,50,335),(-175,-710,550)),4,0,53⟩
/-- Rotation entry 3290 in the panel certificates modulo 61. -/
noncomputable def e61x3290 : Entry := ⟨((-335,-850,50),(-650,290,575),(-550,175,-710)),4,0,59⟩
/-- Rotation entry 3291 in the panel certificates modulo 61. -/
noncomputable def e61x3291 : Entry := ⟨((165,-540,-720),(864,300,-27),(252,-675,564)),0,3,9⟩
/-- Rotation entry 3292 in the panel certificates modulo 61. -/
noncomputable def e61x3292 : Entry := ⟨((720,435,-360),(-531,720,-192),(-192,-360,-819)),0,3,11⟩
/-- Rotation entry 3293 in the panel certificates modulo 61. -/
noncomputable def e61x3293 : Entry := ⟨((564,-675,-252),(27,-300,864),(-720,-540,-165)),0,3,15⟩
/-- Rotation entry 3294 in the panel certificates modulo 61. -/
noncomputable def e61x3294 : Entry := ⟨((549,0,-732),(720,-165,540),(-132,-900,-99)),0,3,19⟩
/-- Rotation entry 3295 in the panel certificates modulo 61. -/
noncomputable def e61x3295 : Entry := ⟨((612,-645,-216),(675,540,300),(84,360,-837)),0,3,31⟩
/-- Rotation entry 3296 in the panel certificates modulo 61. -/
noncomputable def e61x3296 : Entry := ⟨((675,-540,-300),(252,-165,864),(-564,-720,27)),0,3,34⟩
/-- Rotation entry 3297 in the panel certificates modulo 61. -/
noncomputable def e61x3297 : Entry := ⟨((-45,360,-840),(-792,-435,-144),(456,-720,-333)),0,3,36⟩
/-- Rotation entry 3298 in the panel certificates modulo 61. -/
noncomputable def e61x3298 : Entry := ⟨((-252,-165,-864),(-564,720,27),(675,540,-300)),0,3,50⟩
/-- Rotation entry 3299 in the panel certificates modulo 61. -/
noncomputable def e61x3299 : Entry := ⟨((180,-315,-840),(-861,180,-252),(252,840,-261)),0,3,55⟩
/-- Rotation entry 3300 in the panel certificates modulo 61. -/
noncomputable def e61x3300 : Entry := ⟨((756,180,-483),(-315,840,-180),(-408,-315,-756)),0,3,57⟩
/-- Rotation entry 3301 in the panel certificates modulo 61. -/
noncomputable def e61x3301 : Entry := ⟨((216,-360,-813),(45,840,-360),(-888,-45,-216)),0,3,60⟩
/-- Rotation entry 3302 in the panel certificates modulo 61. -/
noncomputable def e61x3302 : Entry := ⟨((540,-165,-720),(675,-252,564),(-300,-864,-27)),0,5,28⟩
/-- Rotation entry 3303 in the panel certificates modulo 61. -/
noncomputable def e61x3303 : Entry := ⟨((-435,-144,-792),(-720,-333,456),(-360,840,45)),0,5,43⟩
/-- Rotation entry 3304 in the panel certificates modulo 61. -/
noncomputable def e61x3304 : Entry := ⟨((610,-190,-655),(122,895,-146),(-671,-10,-622)),4,3,30⟩
/-- Rotation entry 3305 in the panel certificates modulo 61. -/
noncomputable def e61x3305 : Entry := ⟨((915,0,0),(0,0,915),(0,915,0)),0,0,0⟩
/-- Rotation entry 3306 in the panel certificates modulo 61. -/
noncomputable def e61x3306 : Entry := ⟨((549,732,0),(-732,549,0),(0,0,-915)),0,1,0⟩
/-- Rotation entry 3307 in the panel certificates modulo 61. -/
noncomputable def e61x3307 : Entry := ⟨((732,549,0),(0,0,-915),(549,-732,0)),0,4,0⟩
/-- Rotation entry 3308 in the panel certificates modulo 61. -/
noncomputable def e61x3308 : Entry := ⟨((0,-549,732),(-915,0,0),(0,732,549)),0,6,0⟩
/-- Rotation entry 3309 in the panel certificates modulo 61. -/
noncomputable def e61x3309 : Entry := ⟨((-122,305,854),(-610,610,-305),(671,610,-122)),4,2,0⟩
/-- Rotation entry 3310 in the panel certificates modulo 61. -/
noncomputable def e61x3310 : Entry := ⟨((540,-645,360),(-165,-540,-720),(-720,-360,435)),0,0,4⟩
/-- Rotation entry 3311 in the panel certificates modulo 61. -/
noncomputable def e61x3311 : Entry := ⟨((720,165,540),(435,-720,-360),(-360,-540,645)),0,0,13⟩
/-- Rotation entry 3312 in the panel certificates modulo 61. -/
noncomputable def e61x3312 : Entry := ⟨((720,540,165),(-435,360,720),(-360,645,-540)),0,0,15⟩
/-- Rotation entry 3313 in the panel certificates modulo 61. -/
noncomputable def e61x3313 : Entry := ⟨((-360,645,540),(-435,360,-720),(720,540,-165)),0,0,16⟩
/-- Rotation entry 3314 in the panel certificates modulo 61. -/
noncomputable def e61x3314 : Entry := ⟨((360,645,540),(-720,540,-165),(435,360,-720)),0,0,17⟩
/-- Rotation entry 3315 in the panel certificates modulo 61. -/
noncomputable def e61x3315 : Entry := ⟨((435,360,720),(-360,-645,540),(-720,540,165)),0,0,18⟩
/-- Rotation entry 3316 in the panel certificates modulo 61. -/
noncomputable def e61x3316 : Entry := ⟨((915,0,0),(0,-165,-900),(0,-900,165)),0,0,29⟩
/-- Rotation entry 3317 in the panel certificates modulo 61. -/
noncomputable def e61x3317 : Entry := ⟨((915,0,0),(0,165,-900),(0,-900,-165)),0,0,30⟩
/-- Rotation entry 3318 in the panel certificates modulo 61. -/
noncomputable def e61x3318 : Entry := ⟨((300,540,675),(-675,-300,540),(-540,675,-300)),0,0,32⟩
/-- Rotation entry 3319 in the panel certificates modulo 61. -/
noncomputable def e61x3319 : Entry := ⟨((540,300,675),(-675,540,300),(300,675,-540)),0,0,34⟩
/-- Rotation entry 3320 in the panel certificates modulo 61. -/
noncomputable def e61x3320 : Entry := ⟨((-315,780,360),(-180,315,-840),(840,360,-45)),0,0,41⟩
/-- Rotation entry 3321 in the panel certificates modulo 61. -/
noncomputable def e61x3321 : Entry := ⟨((315,780,360),(180,315,-840),(840,-360,45)),0,0,44⟩
/-- Rotation entry 3322 in the panel certificates modulo 61. -/
noncomputable def e61x3322 : Entry := ⟨((315,840,180),(360,45,-840),(780,-360,315)),0,0,46⟩
/-- Rotation entry 3323 in the panel certificates modulo 61. -/
noncomputable def e61x3323 : Entry := ⟨((-300,675,540),(-540,300,-675),(675,540,-300)),0,0,50⟩
/-- Rotation entry 3324 in the panel certificates modulo 61. -/
noncomputable def e61x3324 : Entry := ⟨((315,-780,360),(-180,315,840),(840,360,45)),0,0,55⟩
/-- Rotation entry 3325 in the panel certificates modulo 61. -/
noncomputable def e61x3325 : Entry := ⟨((840,-45,360),(-180,-840,315),(-315,360,780)),0,0,58⟩
/-- Rotation entry 3326 in the panel certificates modulo 61. -/
noncomputable def e61x3326 : Entry := ⟨((360,-780,315),(-840,-315,180),(45,360,840)),0,0,59⟩
/-- Rotation entry 3327 in the panel certificates modulo 61. -/
noncomputable def e61x3327 : Entry := ⟨((-360,315,780),(-45,840,-360),(840,180,315)),0,0,61⟩
/-- Rotation entry 3328 in the panel certificates modulo 61. -/
noncomputable def e61x3328 : Entry := ⟨((-45,360,840),(360,780,-315),(840,-315,180)),0,0,62⟩
/-- Rotation entry 3329 in the panel certificates modulo 61. -/
noncomputable def e61x3329 : Entry := ⟨((-490,305,710),(410,-610,545),(655,610,190)),1,0,6⟩
/-- Rotation entry 3330 in the panel certificates modulo 61. -/
noncomputable def e61x3330 : Entry := ⟨((710,305,-490),(-545,610,-410),(190,610,655)),1,0,7⟩
/-- Rotation entry 3331 in the panel certificates modulo 61. -/
noncomputable def e61x3331 : Entry := ⟨((785,290,-370),(230,-865,-190),(410,-70,815)),1,0,10⟩
/-- Rotation entry 3332 in the panel certificates modulo 61. -/
noncomputable def e61x3332 : Entry := ⟨((95,-190,890),(-10,-895,-190),(-910,-10,95)),1,0,28⟩
/-- Rotation entry 3333 in the panel certificates modulo 61. -/
noncomputable def e61x3333 : Entry := ⟨((335,470,710),(190,-785,430),(-830,10,385)),1,0,45⟩
/-- Rotation entry 3334 in the panel certificates modulo 61. -/
noncomputable def e61x3334 : Entry := ⟨((865,-290,70),(-230,-785,-410),(190,370,-815)),1,0,53⟩
/-- Rotation entry 3335 in the panel certificates modulo 61. -/
noncomputable def e61x3335 : Entry := ⟨((564,315,-648),(-477,780,-36),(540,360,645)),0,2,3⟩
/-- Rotation entry 3336 in the panel certificates modulo 61. -/
noncomputable def e61x3336 : Entry := ⟨((333,840,144),(-720,360,-435),(456,-45,-792)),0,2,9⟩
/-- Rotation entry 3337 in the panel certificates modulo 61. -/
noncomputable def e61x3337 : Entry := ⟨((720,165,-540),(132,-900,-99),(549,0,732)),0,2,14⟩
/-- Rotation entry 3338 in the panel certificates modulo 61. -/
noncomputable def e61x3338 : Entry := ⟨((540,165,720),(-732,0,549),(99,-900,132)),0,2,21⟩
/-- Rotation entry 3339 in the panel certificates modulo 61. -/
noncomputable def e61x3339 : Entry := ⟨((645,-540,360),(-612,-675,84),(-216,300,837)),0,2,22⟩
/-- Rotation entry 3340 in the panel certificates modulo 61. -/
noncomputable def e61x3340 : Entry := ⟨((-645,360,540),(36,780,-477),(648,315,564)),0,2,23⟩
/-- Rotation entry 3341 in the panel certificates modulo 61. -/
noncomputable def e61x3341 : Entry := ⟨((-408,-315,756),(315,-840,-180),(756,180,483)),0,2,39⟩
/-- Rotation entry 3342 in the panel certificates modulo 61. -/
noncomputable def e61x3342 : Entry := ⟨((-252,165,864),(564,720,27),(675,-540,300)),0,2,47⟩
/-- Rotation entry 3343 in the panel certificates modulo 61. -/
noncomputable def e61x3343 : Entry := ⟨((315,840,-180),(-408,315,756),(756,-180,483)),0,2,52⟩
/-- Rotation entry 3344 in the panel certificates modulo 61. -/
noncomputable def e61x3344 : Entry := ⟨((360,45,840),(315,840,-180),(780,-360,-315)),0,0,52⟩
/-- Rotation entry 3345 in the panel certificates modulo 61. -/
noncomputable def e61x3345 : Entry := ⟨((770,-490,65),(-385,-670,-490),(-310,-385,770)),1,0,16⟩
/-- Rotation entry 3346 in the panel certificates modulo 61. -/
noncomputable def e61x3346 : Entry := ⟨((335,-550,650),(50,710,575),(850,175,-290)),1,0,21⟩
/-- Rotation entry 3347 in the panel certificates modulo 61. -/
noncomputable def e61x3347 : Entry := ⟨((335,650,-550),(-50,-575,-710),(850,-290,175)),1,0,23⟩
/-- Rotation entry 3348 in the panel certificates modulo 61. -/
noncomputable def e61x3348 : Entry := ⟨((910,-95,10),(-10,-190,-895),(-95,-890,190)),1,0,26⟩
/-- Rotation entry 3349 in the panel certificates modulo 61. -/
noncomputable def e61x3349 : Entry := ⟨((10,895,190),(-910,-10,95),(95,-190,890)),1,0,28⟩
/-- Rotation entry 3350 in the panel certificates modulo 61. -/
noncomputable def e61x3350 : Entry := ⟨((785,410,230),(-370,815,-190),(290,-70,-865)),1,0,40⟩
/-- Rotation entry 3351 in the panel certificates modulo 61. -/
noncomputable def e61x3351 : Entry := ⟨((575,290,650),(-710,175,550),(50,-850,335)),1,0,41⟩
/-- Rotation entry 3352 in the panel certificates modulo 61. -/
noncomputable def e61x3352 : Entry := ⟨((385,-710,430),(-830,-335,190),(10,-470,-785)),1,0,48⟩
/-- Rotation entry 3353 in the panel certificates modulo 61. -/
noncomputable def e61x3353 : Entry := ⟨((456,45,-792),(-333,840,-144),(720,360,435)),0,2,5⟩
/-- Rotation entry 3354 in the panel certificates modulo 61. -/
noncomputable def e61x3354 : Entry := ⟨((0,915,0),(621,0,-672),(672,0,621)),0,2,6⟩
/-- Rotation entry 3355 in the panel certificates modulo 61. -/
noncomputable def e61x3355 : Entry := ⟨((564,720,27),(252,-165,-864),(-675,540,-300)),0,2,47⟩
/-- Rotation entry 3356 in the panel certificates modulo 61. -/
noncomputable def e61x3356 : Entry := ⟨((675,540,-300),(-84,-360,-837),(612,-645,216)),0,2,50⟩
/-- Rotation entry 3357 in the panel certificates modulo 61. -/
noncomputable def e61x3357 : Entry := ⟨((720,-360,435),(540,645,-360),(165,-540,-720)),0,0,9⟩
/-- Rotation entry 3358 in the panel certificates modulo 61. -/
noncomputable def e61x3358 : Entry := ⟨((675,-540,300),(540,300,-675),(-300,-675,-540)),0,0,47⟩
/-- Rotation entry 3359 in the panel certificates modulo 61. -/
noncomputable def e61x3359 : Entry := ⟨((99,-900,132),(-732,0,549),(540,165,720)),0,2,21⟩
/-- Rotation entry 3360 in the panel certificates modulo 61. -/
noncomputable def e61x3360 : Entry := ⟨((699,360,-468),(-360,-315,-780),(468,-780,99)),0,2,60⟩
/-- Rotation entry 3361 in the panel certificates modulo 61. -/
noncomputable def e61x3361 : Entry := ⟨((241,850,238),(-850,290,-175),(-238,-175,866)),1,2,23⟩
/-- Rotation entry 3362 in the panel certificates modulo 61. -/
noncomputable def e61x3362 : Entry := ⟨((549,0,-732),(0,-915,0),(732,0,549)),0,3,0⟩
/-- Rotation entry 3363 in the panel certificates modulo 61. -/
noncomputable def e61x3363 : Entry := ⟨((122,-854,-305),(-610,-305,610),(671,-122,610)),4,1,0⟩
/-- Rotation entry 3364 in the panel certificates modulo 61. -/
noncomputable def e61x3364 : Entry := ⟨((540,360,-645),(-165,-720,-540),(720,-435,360)),0,0,2⟩
/-- Rotation entry 3365 in the panel certificates modulo 61. -/
noncomputable def e61x3365 : Entry := ⟨((-165,-720,540),(-540,-360,-645),(-720,435,360)),0,0,3⟩
/-- Rotation entry 3366 in the panel certificates modulo 61. -/
noncomputable def e61x3366 : Entry := ⟨((540,-645,-360),(-720,-360,-435),(-165,-540,720)),0,0,5⟩
/-- Rotation entry 3367 in the panel certificates modulo 61. -/
noncomputable def e61x3367 : Entry := ⟨((-360,-645,540),(435,360,720),(720,-540,-165)),0,0,18⟩
/-- Rotation entry 3368 in the panel certificates modulo 61. -/
noncomputable def e61x3368 : Entry := ⟨((645,-540,-360),(-540,-165,-720),(-360,-720,435)),0,0,21⟩
/-- Rotation entry 3369 in the panel certificates modulo 61. -/
noncomputable def e61x3369 : Entry := ⟨((645,-360,-540),(-360,435,-720),(-540,-720,-165)),0,0,23⟩
/-- Rotation entry 3370 in the panel certificates modulo 61. -/
noncomputable def e61x3370 : Entry := ⟨((540,-720,-165),(360,435,-720),(-645,-360,-540)),0,0,26⟩
/-- Rotation entry 3371 in the panel certificates modulo 61. -/
noncomputable def e61x3371 : Entry := ⟨((360,-45,840),(780,360,-315),(315,-840,-180)),0,0,39⟩
/-- Rotation entry 3372 in the panel certificates modulo 61. -/
noncomputable def e61x3372 : Entry := ⟨((-180,-840,-315),(-840,45,360),(315,-360,780)),0,0,40⟩
/-- Rotation entry 3373 in the panel certificates modulo 61. -/
noncomputable def e61x3373 : Entry := ⟨((540,-675,-300),(-675,-300,-540),(-300,-540,675)),0,0,48⟩
/-- Rotation entry 3374 in the panel certificates modulo 61. -/
noncomputable def e61x3374 : Entry := ⟨((780,315,-360),(-360,840,-45),(-315,-180,-840)),0,0,53⟩
/-- Rotation entry 3375 in the panel certificates modulo 61. -/
noncomputable def e61x3375 : Entry := ⟨((410,-610,545),(-490,305,710),(-655,-610,-190)),1,0,6⟩
/-- Rotation entry 3376 in the panel certificates modulo 61. -/
noncomputable def e61x3376 : Entry := ⟨((-65,-770,490),(770,-310,-385),(490,385,670)),1,0,11⟩
/-- Rotation entry 3377 in the panel certificates modulo 61. -/
noncomputable def e61x3377 : Entry := ⟨((-10,-895,-190),(95,-190,890),(910,10,-95)),1,0,28⟩
/-- Rotation entry 3378 in the panel certificates modulo 61. -/
noncomputable def e61x3378 : Entry := ⟨((335,-190,830),(-710,430,385),(470,785,-10)),1,0,32⟩
/-- Rotation entry 3379 in the panel certificates modulo 61. -/
noncomputable def e61x3379 : Entry := ⟨((710,-305,490),(-190,610,655),(545,610,-410)),4,0,6⟩
/-- Rotation entry 3380 in the panel certificates modulo 61. -/
noncomputable def e61x3380 : Entry := ⟨((655,-610,-190),(-410,-610,545),(-490,-305,-710)),4,0,7⟩
/-- Rotation entry 3381 in the panel certificates modulo 61. -/
noncomputable def e61x3381 : Entry := ⟨((-175,-290,850),(-710,575,50),(550,650,335)),4,0,11⟩
/-- Rotation entry 3382 in the panel certificates modulo 61. -/
noncomputable def e61x3382 : Entry := ⟨((770,-65,490),(-310,-770,385),(-385,490,670)),4,0,14⟩
/-- Rotation entry 3383 in the panel certificates modulo 61. -/
noncomputable def e61x3383 : Entry := ⟨((490,65,770),(385,770,-310),(670,-490,-385)),4,0,22⟩
/-- Rotation entry 3384 in the panel certificates modulo 61. -/
noncomputable def e61x3384 : Entry := ⟨((-335,-550,650),(-50,710,575),(850,-175,290)),4,0,28⟩
/-- Rotation entry 3385 in the panel certificates modulo 61. -/
noncomputable def e61x3385 : Entry := ⟨((785,190,430),(470,-335,-710),(10,830,-385)),4,0,35⟩
/-- Rotation entry 3386 in the panel certificates modulo 61. -/
noncomputable def e61x3386 : Entry := ⟨((435,-720,-360),(792,456,45),(144,-333,840)),0,1,13⟩
/-- Rotation entry 3387 in the panel certificates modulo 61. -/
noncomputable def e61x3387 : Entry := ⟨((645,-540,360),(36,-477,-780),(648,564,-315)),0,1,22⟩
/-- Rotation entry 3388 in the panel certificates modulo 61. -/
noncomputable def e61x3388 : Entry := ⟨((456,333,-720),(45,-840,-360),(792,-144,435)),0,1,35⟩
/-- Rotation entry 3389 in the panel certificates modulo 61. -/
noncomputable def e61x3389 : Entry := ⟨((27,-564,720),(-864,-252,-165),(-300,675,540)),0,1,50⟩
/-- Rotation entry 3390 in the panel certificates modulo 61. -/
noncomputable def e61x3390 : Entry := ⟨((837,-300,216),(-84,-675,-612),(360,540,-645)),0,2,13⟩
/-- Rotation entry 3391 in the panel certificates modulo 61. -/
noncomputable def e61x3391 : Entry := ⟨((360,-315,780),(-468,-780,-99),(699,-360,-468)),0,2,35⟩
/-- Rotation entry 3392 in the panel certificates modulo 61. -/
noncomputable def e61x3392 : Entry := ⟨((360,-192,819),(-435,720,360),(720,531,-192)),0,5,13⟩
/-- Rotation entry 3393 in the panel certificates modulo 61. -/
noncomputable def e61x3393 : Entry := ⟨((780,-477,-36),(315,564,-648),(-360,-540,-645)),0,5,14⟩
/-- Rotation entry 3394 in the panel certificates modulo 61. -/
noncomputable def e61x3394 : Entry := ⟨((840,-333,-144),(45,456,-792),(-360,-720,-435)),0,5,22⟩
/-- Rotation entry 3395 in the panel certificates modulo 61. -/
noncomputable def e61x3395 : Entry := ⟨((540,-300,675),(165,864,252),(720,27,-564)),0,5,50⟩
/-- Rotation entry 3396 in the panel certificates modulo 61. -/
noncomputable def e61x3396 : Entry := ⟨((840,45,360),(-315,-360,780),(-180,840,315)),0,0,45⟩
/-- Rotation entry 3397 in the panel certificates modulo 61. -/
noncomputable def e61x3397 : Entry := ⟨((305,-610,-610),(710,545,-190),(490,-410,655)),1,0,60⟩
/-- Rotation entry 3398 in the panel certificates modulo 61. -/
noncomputable def e61x3398 : Entry := ⟨((-70,-290,865),(-815,-370,-190),(410,-785,-230)),4,0,60⟩
/-- Rotation entry 3399 in the panel certificates modulo 61. -/
noncomputable def e61x3399 : Entry := ⟨((813,-216,-360),(-360,45,-840),(216,888,-45)),0,1,39⟩
/-- Rotation entry 3400 in the panel certificates modulo 61. -/
noncomputable def e61x3400 : Entry := ⟨((675,-252,564),(300,864,27),(-540,165,720)),0,5,28⟩
/-- Rotation entry 3401 in the panel certificates modulo 61. -/
noncomputable def e61x3401 : Entry := ⟨((645,612,216),(-540,675,-300),(-360,84,837)),0,5,32⟩
/-- Rotation entry 3402 in the panel certificates modulo 61. -/
noncomputable def e61x3402 : Entry := ⟨((720,-456,-333),(-435,-792,144),(-360,45,-840)),0,5,39⟩
/-- Rotation entry 3403 in the panel certificates modulo 61. -/
noncomputable def e61x3403 : Entry := ⟨((-290,175,850),(-650,550,-335),(575,710,50)),1,0,13⟩
/-- Rotation entry 3404 in the panel certificates modulo 61. -/
noncomputable def e61x3404 : Entry := ⟨((865,230,-190),(290,-785,370),(70,410,815)),4,0,13⟩
/-- Rotation entry 3405 in the panel certificates modulo 61. -/
noncomputable def e61x3405 : Entry := ⟨((890,-95,190),(190,-10,-895),(95,910,10)),4,0,16⟩
/-- Rotation entry 3406 in the panel certificates modulo 61. -/
noncomputable def e61x3406 : Entry := ⟨((95,-890,190),(-10,190,895),(910,95,-10)),4,0,23⟩
/-- Rotation entry 3407 in the panel certificates modulo 61. -/
noncomputable def e61x3407 : Entry := ⟨((850,290,-175),(50,-575,-710),(335,-650,550)),4,0,26⟩
/-- Rotation entry 3408 in the panel certificates modulo 61. -/
noncomputable def e61x3408 : Entry := ⟨((370,815,-190),(-290,-70,-865),(785,-410,-230)),4,0,45⟩
/-- Rotation entry 3409 in the panel certificates modulo 61. -/
noncomputable def e61x3409 : Entry := ⟨((165,0,900),(-720,549,132),(540,732,-99)),0,5,6⟩
/-- Rotation entry 3410 in the panel certificates modulo 61. -/
noncomputable def e61x3410 : Entry := ⟨((-165,0,900),(-540,732,-99),(-720,-549,-132)),0,5,7⟩
/-- Rotation entry 3411 in the panel certificates modulo 61. -/
noncomputable def e61x3411 : Entry := ⟨((435,792,-144),(-360,45,-840),(720,-456,-333)),0,5,39⟩
/-- Rotation entry 3412 in the panel certificates modulo 61. -/
noncomputable def e61x3412 : Entry := ⟨((180,-483,756),(-315,-756,-408),(-840,180,315)),0,5,60⟩
/-- Rotation entry 3413 in the panel certificates modulo 61. -/
noncomputable def e61x3413 : Entry := ⟨((720,549,132),(-540,732,-99),(165,0,-900)),0,5,7⟩
/-- Rotation entry 3414 in the panel certificates modulo 61. -/
noncomputable def e61x3414 : Entry := ⟨((82,385,826),(49,-830,382),(910,10,-95)),1,2,28⟩
/-- Rotation entry 3415 in the panel certificates modulo 61. -/
noncomputable def e61x3415 : Entry := ⟨((-65,70,910),(770,494,17),(490,-767,94)),1,5,50⟩
/-- Rotation entry 3416 in the panel certificates modulo 61. -/
noncomputable def e61x3416 : Entry := ⟨((-305,610,610),(122,671,-610),(854,122,305)),1,1,0⟩
/-- Rotation entry 3417 in the panel certificates modulo 61. -/
noncomputable def e61x3417 : Entry := ⟨((-610,-305,610),(122,-854,-305),(671,-122,610)),4,1,0⟩
/-- Rotation entry 3418 in the panel certificates modulo 61. -/
noncomputable def e61x3418 : Entry := ⟨((840,-45,-360),(45,-888,216),(360,216,813)),0,5,40⟩
/-- Rotation entry 3419 in the panel certificates modulo 61. -/
noncomputable def e61x3419 : Entry := ⟨((305,-610,610),(610,610,305),(610,-305,-610)),2,0,0⟩
/-- Rotation entry 3420 in the panel certificates modulo 61. -/
noncomputable def e61x3420 : Entry := ⟨((-435,-720,-360),(-720,165,540),(360,-540,645)),0,0,20⟩
/-- Rotation entry 3421 in the panel certificates modulo 61. -/
noncomputable def e61x3421 : Entry := ⟨((540,-165,720),(-360,720,435),(645,540,-360)),0,0,27⟩
/-- Rotation entry 3422 in the panel certificates modulo 61. -/
noncomputable def e61x3422 : Entry := ⟨((840,180,-315),(-45,840,360),(-360,315,-780)),0,0,35⟩
/-- Rotation entry 3423 in the panel certificates modulo 61. -/
noncomputable def e61x3423 : Entry := ⟨((-45,-840,-360),(-360,-315,780),(840,-180,315)),0,0,38⟩
/-- Rotation entry 3424 in the panel certificates modulo 61. -/
noncomputable def e61x3424 : Entry := ⟨((360,-840,-45),(-315,-180,840),(780,315,360)),0,0,43⟩
/-- Rotation entry 3425 in the panel certificates modulo 61. -/
noncomputable def e61x3425 : Entry := ⟨((180,-840,315),(-840,-45,360),(315,360,780)),0,0,51⟩
/-- Rotation entry 3426 in the panel certificates modulo 61. -/
noncomputable def e61x3426 : Entry := ⟨((770,-310,-385),(65,770,-490),(-490,-385,-670)),1,0,11⟩
/-- Rotation entry 3427 in the panel certificates modulo 61. -/
noncomputable def e61x3427 : Entry := ⟨((545,410,-610),(-190,-655,-610),(710,-490,305)),1,0,12⟩
/-- Rotation entry 3428 in the panel certificates modulo 61. -/
noncomputable def e61x3428 : Entry := ⟨((-190,-895,-10),(-890,190,-95),(95,-10,-910)),1,0,14⟩
/-- Rotation entry 3429 in the panel certificates modulo 61. -/
noncomputable def e61x3429 : Entry := ⟨((865,70,-290),(-190,815,-370),(-230,-410,-785)),1,0,46⟩
/-- Rotation entry 3430 in the panel certificates modulo 61. -/
noncomputable def e61x3430 : Entry := ⟨((650,290,575),(-335,850,-50),(550,175,-710)),1,0,62⟩
/-- Rotation entry 3431 in the panel certificates modulo 61. -/
noncomputable def e61x3431 : Entry := ⟨((819,0,-408),(0,915,0),(-408,0,-819)),0,2,7⟩
/-- Rotation entry 3432 in the panel certificates modulo 61. -/
noncomputable def e61x3432 : Entry := ⟨((792,-45,456),(-435,-360,720),(-144,840,333)),0,2,17⟩
/-- Rotation entry 3433 in the panel certificates modulo 61. -/
noncomputable def e61x3433 : Entry := ⟨((-27,-720,564),(-864,-165,-252),(-300,540,675)),0,2,33⟩
/-- Rotation entry 3434 in the panel certificates modulo 61. -/
noncomputable def e61x3434 : Entry := ⟨((360,-819,-192),(-720,-192,-531),(435,360,-720)),0,5,17⟩
/-- Rotation entry 3435 in the panel certificates modulo 61. -/
noncomputable def e61x3435 : Entry := ⟨((300,-27,864),(-675,564,252),(540,720,-165)),0,5,24⟩
/-- Rotation entry 3436 in the panel certificates modulo 61. -/
noncomputable def e61x3436 : Entry := ⟨((95,-598,686),(-10,689,602),(-910,-70,65)),1,5,33⟩
/-- Rotation entry 3437 in the panel certificates modulo 61. -/
noncomputable def e61x3437 : Entry := ⟨((305,-610,-610),(122,-610,671),(854,305,122)),1,2,0⟩
/-- Rotation entry 3438 in the panel certificates modulo 61. -/
noncomputable def e61x3438 : Entry := ⟨((610,610,-305),(-305,-122,-854),(610,-671,-122)),1,6,0⟩
/-- Rotation entry 3439 in the panel certificates modulo 61. -/
noncomputable def e61x3439 : Entry := ⟨((540,720,-165),(-645,360,-540),(360,-435,-720)),0,0,24⟩
/-- Rotation entry 3440 in the panel certificates modulo 61. -/
noncomputable def e61x3440 : Entry := ⟨((675,-300,540),(300,-540,-675),(-540,-675,300)),0,0,33⟩
/-- Rotation entry 3441 in the panel certificates modulo 61. -/
noncomputable def e61x3441 : Entry := ⟨((175,-710,550),(290,575,650),(850,-50,-335)),1,0,56⟩
/-- Rotation entry 3442 in the panel certificates modulo 61. -/
noncomputable def e61x3442 : Entry := ⟨((410,655,490),(-545,-190,710),(610,-610,305)),4,0,41⟩
/-- Rotation entry 3443 in the panel certificates modulo 61. -/
noncomputable def e61x3443 : Entry := ⟨((865,290,-70),(230,-785,-410),(-190,370,-815)),4,0,56⟩
/-- Rotation entry 3444 in the panel certificates modulo 61. -/
noncomputable def e61x3444 : Entry := ⟨((305,610,610),(-710,545,-190),(490,410,-655)),4,0,61⟩
/-- Rotation entry 3445 in the panel certificates modulo 61. -/
noncomputable def e61x3445 : Entry := ⟨((165,0,900),(-540,732,99),(-720,-549,132)),0,6,6⟩
/-- Rotation entry 3446 in the panel certificates modulo 61. -/
noncomputable def e61x3446 : Entry := ⟨((315,-360,780),(-360,699,468),(780,468,-99)),0,6,40⟩
/-- Rotation entry 3447 in the panel certificates modulo 61. -/
noncomputable def e61x3447 : Entry := ⟨((862,305,-34),(-241,610,-638),(190,-610,-655)),4,2,6⟩
/-- Rotation entry 3448 in the panel certificates modulo 61. -/
noncomputable def e61x3448 : Entry := ⟨((602,10,-689),(65,910,70),(686,-95,598)),4,2,32⟩
/-- Rotation entry 3449 in the panel certificates modulo 61. -/
noncomputable def e61x3449 : Entry := ⟨((578,-545,454),(-671,-610,122),(230,-410,-785)),4,2,39⟩
/-- Rotation entry 3450 in the panel certificates modulo 61. -/
noncomputable def e61x3450 : Entry := ⟨((190,-874,-193),(-865,-230,190),(230,-143,874)),4,6,13⟩
/-- Rotation entry 3451 in the panel certificates modulo 61. -/
noncomputable def e61x3451 : Entry := ⟨((830,-302,-239),(-335,-286,-802),(-190,-815,370)),4,6,39⟩
/-- Rotation entry 3452 in the panel certificates modulo 61. -/
noncomputable def e61x3452 : Entry := ⟨((190,-865,230),(-815,-70,410),(370,290,785)),4,0,24⟩
/-- Rotation entry 3453 in the panel certificates modulo 61. -/
noncomputable def e61x3453 : Entry := ⟨((-408,-315,756),(-315,840,180),(756,180,483)),0,2,39⟩
/-- Rotation entry 3454 in the panel certificates modulo 61. -/
noncomputable def e61x3454 : Entry := ⟨((890,95,-190),(95,-910,-10),(190,10,895)),1,0,17⟩
/-- Rotation entry 3455 in the panel certificates modulo 61. -/
noncomputable def e61x3455 : Entry := ⟨((385,-670,-490),(-770,-490,65),(310,-385,770)),4,0,17⟩
/-- Rotation entry 3456 in the panel certificates modulo 61. -/
noncomputable def e61x3456 : Entry := ⟨((-335,-190,830),(-470,785,-10),(710,430,385)),4,0,33⟩
/-- Rotation entry 3457 in the panel certificates modulo 61. -/
noncomputable def e61x3457 : Entry := ⟨((769,-158,-470),(190,895,10),(-458,106,-785)),1,1,14⟩
/-- Rotation entry 3458 in the panel certificates modulo 61. -/
noncomputable def e61x3458 : Entry := ⟨((0,0,915),(915,0,0),(0,-915,0)),0,0,0⟩
/-- Rotation entry 3459 in the panel certificates modulo 61. -/
noncomputable def e61x3459 : Entry := ⟨((-610,-305,-610),(305,610,-610),(-610,610,305)),3,0,0⟩
/-- Rotation entry 3460 in the panel certificates modulo 61. -/
noncomputable def e61x3460 : Entry := ⟨((305,610,610),(610,-610,305),(-610,-305,610)),4,0,0⟩
/-- Rotation entry 3461 in the panel certificates modulo 61. -/
noncomputable def e61x3461 : Entry := ⟨((-915,0,0),(0,-549,732),(0,-732,-549)),0,6,0⟩
/-- Rotation entry 3462 in the panel certificates modulo 61. -/
noncomputable def e61x3462 : Entry := ⟨((-671,-122,610),(610,-305,610),(-122,-854,-305)),1,4,0⟩
/-- Rotation entry 3463 in the panel certificates modulo 61. -/
noncomputable def e61x3463 : Entry := ⟨((-900,165,0),(0,0,915),(-165,-900,0)),0,0,1⟩
/-- Rotation entry 3464 in the panel certificates modulo 61. -/
noncomputable def e61x3464 : Entry := ⟨((0,0,915),(-900,-165,0),(-165,900,0)),0,0,12⟩
/-- Rotation entry 3465 in the panel certificates modulo 61. -/
noncomputable def e61x3465 : Entry := ⟨((-435,720,-360),(-360,-540,-645),(720,165,-540)),0,0,14⟩
/-- Rotation entry 3466 in the panel certificates modulo 61. -/
noncomputable def e61x3466 : Entry := ⟨((-435,360,720),(720,540,165),(360,-645,540)),0,0,15⟩
/-- Rotation entry 3467 in the panel certificates modulo 61. -/
noncomputable def e61x3467 : Entry := ⟨((-720,165,540),(-435,-720,-360),(-360,540,-645)),0,0,20⟩
/-- Rotation entry 3468 in the panel certificates modulo 61. -/
noncomputable def e61x3468 : Entry := ⟨((-360,435,-720),(645,-360,-540),(540,720,165)),0,0,23⟩
/-- Rotation entry 3469 in the panel certificates modulo 61. -/
noncomputable def e61x3469 : Entry := ⟨((-645,360,-540),(540,720,-165),(-360,435,720)),0,0,24⟩
/-- Rotation entry 3470 in the panel certificates modulo 61. -/
noncomputable def e61x3470 : Entry := ⟨((-360,720,-435),(540,-165,-720),(645,540,360)),0,0,28⟩
/-- Rotation entry 3471 in the panel certificates modulo 61. -/
noncomputable def e61x3471 : Entry := ⟨((-675,540,300),(540,300,675),(-300,-675,540)),0,0,34⟩
/-- Rotation entry 3472 in the panel certificates modulo 61. -/
noncomputable def e61x3472 : Entry := ⟨((-45,840,360),(840,180,-315),(360,-315,780)),0,0,35⟩
/-- Rotation entry 3473 in the panel certificates modulo 61. -/
noncomputable def e61x3473 : Entry := ⟨((-840,-315,-180),(360,-780,-315),(45,360,-840)),0,0,37⟩
/-- Rotation entry 3474 in the panel certificates modulo 61. -/
noncomputable def e61x3474 : Entry := ⟨((-840,45,360),(-180,-840,-315),(-315,360,-780)),0,0,40⟩
/-- Rotation entry 3475 in the panel certificates modulo 61. -/
noncomputable def e61x3475 : Entry := ⟨((-315,-180,840),(360,-840,-45),(-780,-315,-360)),0,0,43⟩
/-- Rotation entry 3476 in the panel certificates modulo 61. -/
noncomputable def e61x3476 : Entry := ⟨((-675,300,540),(-540,-675,-300),(-300,540,-675)),0,0,49⟩
/-- Rotation entry 3477 in the panel certificates modulo 61. -/
noncomputable def e61x3477 : Entry := ⟨((-840,-45,360),(180,-840,315),(-315,-360,-780)),0,0,51⟩
/-- Rotation entry 3478 in the panel certificates modulo 61. -/
noncomputable def e61x3478 : Entry := ⟨((315,840,-180),(360,45,840),(-780,360,315)),0,0,52⟩
/-- Rotation entry 3479 in the panel certificates modulo 61. -/
noncomputable def e61x3479 : Entry := ⟨((-360,840,-45),(780,315,-360),(315,180,840)),0,0,53⟩
/-- Rotation entry 3480 in the panel certificates modulo 61. -/
noncomputable def e61x3480 : Entry := ⟨((-315,180,840),(780,-315,360),(-360,-840,45)),0,0,56⟩
/-- Rotation entry 3481 in the panel certificates modulo 61. -/
noncomputable def e61x3481 : Entry := ⟨((-315,840,-180),(360,-45,-840),(780,360,315)),0,0,57⟩
/-- Rotation entry 3482 in the panel certificates modulo 61. -/
noncomputable def e61x3482 : Entry := ⟨((-895,-190,-10),(190,-890,-95),(-10,95,-910)),1,0,3⟩
/-- Rotation entry 3483 in the panel certificates modulo 61. -/
noncomputable def e61x3483 : Entry := ⟨((65,770,-490),(770,-310,-385),(490,385,670)),1,0,11⟩
/-- Rotation entry 3484 in the panel certificates modulo 61. -/
noncomputable def e61x3484 : Entry := ⟨((-650,550,-335),(290,-175,-850),(-575,-710,-50)),1,0,13⟩
/-- Rotation entry 3485 in the panel certificates modulo 61. -/
noncomputable def e61x3485 : Entry := ⟨((-610,410,545),(305,-490,710),(-610,-655,-190)),1,0,29⟩
/-- Rotation entry 3486 in the panel certificates modulo 61. -/
noncomputable def e61x3486 : Entry := ⟨((290,650,575),(850,-335,-50),(175,550,-710)),1,0,39⟩
/-- Rotation entry 3487 in the panel certificates modulo 61. -/
noncomputable def e61x3487 : Entry := ⟨((-333,840,-144),(456,45,-792),(-720,-360,-435)),0,2,5⟩
/-- Rotation entry 3488 in the panel certificates modulo 61. -/
noncomputable def e61x3488 : Entry := ⟨((-27,300,864),(564,-675,252),(720,540,-165)),0,2,16⟩
/-- Rotation entry 3489 in the panel certificates modulo 61. -/
noncomputable def e61x3489 : Entry := ⟨((-819,360,-192),(-192,-720,-531),(360,435,-720)),0,2,26⟩
/-- Rotation entry 3490 in the panel certificates modulo 61. -/
noncomputable def e61x3490 : Entry := ⟨((-840,315,180),(-252,-180,-861),(-261,-840,252)),0,2,36⟩
/-- Rotation entry 3491 in the panel certificates modulo 61. -/
noncomputable def e61x3491 : Entry := ⟨((180,315,840),(-861,-180,252),(-252,840,-261)),0,2,54⟩
/-- Rotation entry 3492 in the panel certificates modulo 61. -/
noncomputable def e61x3492 : Entry := ⟨((-300,837,216),(-675,-84,-612),(540,360,-645)),0,5,2⟩
/-- Rotation entry 3493 in the panel certificates modulo 61. -/
noncomputable def e61x3493 : Entry := ⟨((-435,360,-720),(-360,-819,-192),(-720,192,531)),0,5,16⟩
/-- Rotation entry 3494 in the panel certificates modulo 61. -/
noncomputable def e61x3494 : Entry := ⟨((-360,-435,720),(45,-792,-456),(-840,144,-333)),0,5,26⟩
/-- Rotation entry 3495 in the panel certificates modulo 61. -/
noncomputable def e61x3495 : Entry := ⟨((0,819,-408),(915,0,0),(0,-408,-819)),0,5,30⟩
/-- Rotation entry 3496 in the panel certificates modulo 61. -/
noncomputable def e61x3496 : Entry := ⟨((-540,-675,300),(-360,-84,-837),(-645,612,216)),0,5,33⟩
/-- Rotation entry 3497 in the panel certificates modulo 61. -/
noncomputable def e61x3497 : Entry := ⟨((165,864,252),(540,-300,675),(-720,-27,564)),0,5,50⟩
/-- Rotation entry 3498 in the panel certificates modulo 61. -/
noncomputable def e61x3498 : Entry := ⟨((315,780,-360),(780,-99,468),(-360,468,699)),0,5,54⟩
/-- Rotation entry 3499 in the panel certificates modulo 61. -/
noncomputable def e61x3499 : Entry := ⟨((-689,10,-602),(-70,-910,65),(-598,95,686)),1,2,50⟩
/-- Rotation entry 3500 in the panel certificates modulo 61. -/
noncomputable def e61x3500 : Entry := ⟨((-122,671,-610),(854,-122,-305),(305,610,610)),4,4,0⟩
/-- Rotation entry 3501 in the panel certificates modulo 61. -/
noncomputable def e61x3501 : Entry := ⟨((-305,854,122),(610,305,-610),(610,122,671)),4,5,0⟩
/-- Rotation entry 3502 in the panel certificates modulo 61. -/
noncomputable def e61x3502 : Entry := ⟨((-165,720,540),(-720,-435,360),(-540,360,-645)),0,0,11⟩
/-- Rotation entry 3503 in the panel certificates modulo 61. -/
noncomputable def e61x3503 : Entry := ⟨((-900,-165,0),(0,0,915),(165,-900,0)),0,0,12⟩
/-- Rotation entry 3504 in the panel certificates modulo 61. -/
noncomputable def e61x3504 : Entry := ⟨((-675,-300,-540),(540,-675,-300),(300,540,-675)),0,0,48⟩
/-- Rotation entry 3505 in the panel certificates modulo 61. -/
noncomputable def e61x3505 : Entry := ⟨((-180,315,840),(315,-780,360),(-840,-360,-45)),0,0,55⟩
/-- Rotation entry 3506 in the panel certificates modulo 61. -/
noncomputable def e61x3506 : Entry := ⟨((-45,840,-360),(-360,315,780),(-840,-180,-315)),0,0,61⟩
/-- Rotation entry 3507 in the panel certificates modulo 61. -/
noncomputable def e61x3507 : Entry := ⟨((50,710,575),(335,-550,650),(-850,-175,290)),1,0,21⟩
/-- Rotation entry 3508 in the panel certificates modulo 61. -/
noncomputable def e61x3508 : Entry := ⟨((-490,385,670),(770,310,385),(65,-770,490)),4,0,2⟩
/-- Rotation entry 3509 in the panel certificates modulo 61. -/
noncomputable def e61x3509 : Entry := ⟨((-290,785,-370),(-70,-410,-815),(-865,-230,190)),4,0,13⟩
/-- Rotation entry 3510 in the panel certificates modulo 61. -/
noncomputable def e61x3510 : Entry := ⟨((-610,190,655),(305,-710,490),(-610,-545,-410)),4,0,30⟩
/-- Rotation entry 3511 in the panel certificates modulo 61. -/
noncomputable def e61x3511 : Entry := ⟨((-865,70,-290),(-190,-815,370),(230,-410,-785)),4,0,39⟩
/-- Rotation entry 3512 in the panel certificates modulo 61. -/
noncomputable def e61x3512 : Entry := ⟨((50,850,-335),(575,-290,-650),(-710,-175,-550)),4,0,44⟩
/-- Rotation entry 3513 in the panel certificates modulo 61. -/
noncomputable def e61x3513 : Entry := ⟨((-545,710,-190),(-410,-490,-655),(610,305,-610)),4,0,58⟩
/-- Rotation entry 3514 in the panel certificates modulo 61. -/
noncomputable def e61x3514 : Entry := ⟨((-837,-300,-216),(360,-540,-645),(84,-675,612)),0,2,19⟩
/-- Rotation entry 3515 in the panel certificates modulo 61. -/
noncomputable def e61x3515 : Entry := ⟨((-732,0,549),(99,-900,132),(-540,-165,-720)),0,2,21⟩
/-- Rotation entry 3516 in the panel certificates modulo 61. -/
noncomputable def e61x3516 : Entry := ⟨((-732,-540,99),(549,-720,132),(0,-165,-900)),0,2,29⟩
/-- Rotation entry 3517 in the panel certificates modulo 61. -/
noncomputable def e61x3517 : Entry := ⟨((-837,360,84),(-216,-645,612),(300,540,675)),0,2,32⟩
/-- Rotation entry 3518 in the panel certificates modulo 61. -/
noncomputable def e61x3518 : Entry := ⟨((-864,-165,-252),(-27,-720,564),(300,-540,-675)),0,2,33⟩
/-- Rotation entry 3519 in the panel certificates modulo 61. -/
noncomputable def e61x3519 : Entry := ⟨((-315,840,180),(-408,-315,756),(-756,-180,-483)),0,2,39⟩
/-- Rotation entry 3520 in the panel certificates modulo 61. -/
noncomputable def e61x3520 : Entry := ⟨((-861,-180,252),(180,315,840),(252,-840,261)),0,2,54⟩
/-- Rotation entry 3521 in the panel certificates modulo 61. -/
noncomputable def e61x3521 : Entry := ⟨((0,819,-408),(0,408,819),(-915,0,0)),0,5,30⟩
/-- Rotation entry 3522 in the panel certificates modulo 61. -/
noncomputable def e61x3522 : Entry := ⟨((-360,45,-840),(435,792,-144),(-720,456,333)),0,5,39⟩
/-- Rotation entry 3523 in the panel certificates modulo 61. -/
noncomputable def e61x3523 : Entry := ⟨((-847,-10,-346),(-310,-385,770),(154,-830,-353)),1,2,16⟩
/-- Rotation entry 3524 in the panel certificates modulo 61. -/
noncomputable def e61x3524 : Entry := ⟨((-710,-575,-50),(-335,346,778),(-470,622,-479)),1,5,2⟩
/-- Rotation entry 3525 in the panel certificates modulo 61. -/
noncomputable def e61x3525 : Entry := ⟨((-850,-298,161),(290,-865,-70),(-175,14,-898)),1,5,54⟩
/-- Rotation entry 3526 in the panel certificates modulo 61. -/
noncomputable def e61x3526 : Entry := ⟨((95,910,10),(-598,70,-689),(-686,65,602)),4,2,16⟩
/-- Rotation entry 3527 in the panel certificates modulo 61. -/
noncomputable def e61x3527 : Entry := ⟨((305,854,122),(-610,122,671),(-610,305,-610)),1,5,0⟩
/-- Rotation entry 3528 in the panel certificates modulo 61. -/
noncomputable def e61x3528 : Entry := ⟨((-732,549,0),(549,732,0),(0,0,915)),0,1,0⟩
/-- Rotation entry 3529 in the panel certificates modulo 61. -/
noncomputable def e61x3529 : Entry := ⟨((0,0,-915),(732,549,0),(-549,732,0)),0,4,0⟩
/-- Rotation entry 3530 in the panel certificates modulo 61. -/
noncomputable def e61x3530 : Entry := ⟨((-165,-720,-540),(540,360,-645),(-720,435,-360)),0,0,2⟩
/-- Rotation entry 3531 in the panel certificates modulo 61. -/
noncomputable def e61x3531 : Entry := ⟨((-540,-360,-645),(-165,-720,540),(720,-435,-360)),0,0,3⟩
/-- Rotation entry 3532 in the panel certificates modulo 61. -/
noncomputable def e61x3532 : Entry := ⟨((-165,-540,-720),(540,-645,360),(720,360,-435)),0,0,4⟩
/-- Rotation entry 3533 in the panel certificates modulo 61. -/
noncomputable def e61x3533 : Entry := ⟨((-900,0,-165),(165,0,-900),(0,915,0)),0,0,7⟩
/-- Rotation entry 3534 in the panel certificates modulo 61. -/
noncomputable def e61x3534 : Entry := ⟨((-360,-540,-645),(-435,720,-360),(-720,-165,540)),0,0,14⟩
/-- Rotation entry 3535 in the panel certificates modulo 61. -/
noncomputable def e61x3535 : Entry := ⟨((-435,360,-720),(-360,645,540),(-720,-540,165)),0,0,16⟩
/-- Rotation entry 3536 in the panel certificates modulo 61. -/
noncomputable def e61x3536 : Entry := ⟨((-540,-165,-720),(645,-540,-360),(360,720,-435)),0,0,21⟩
/-- Rotation entry 3537 in the panel certificates modulo 61. -/
noncomputable def e61x3537 : Entry := ⟨((0,-165,-900),(915,0,0),(0,900,-165)),0,0,29⟩
/-- Rotation entry 3538 in the panel certificates modulo 61. -/
noncomputable def e61x3538 : Entry := ⟨((-675,-300,540),(300,540,675),(540,-675,300)),0,0,32⟩
/-- Rotation entry 3539 in the panel certificates modulo 61. -/
noncomputable def e61x3539 : Entry := ⟨((-180,315,-840),(-315,780,360),(-840,-360,45)),0,0,41⟩
/-- Rotation entry 3540 in the panel certificates modulo 61. -/
noncomputable def e61x3540 : Entry := ⟨((-540,-675,-300),(-675,300,540),(300,-540,675)),0,0,49⟩
/-- Rotation entry 3541 in the panel certificates modulo 61. -/
noncomputable def e61x3541 : Entry := ⟨((-315,-780,360),(840,-360,-45),(-180,-315,-840)),0,0,54⟩
/-- Rotation entry 3542 in the panel certificates modulo 61. -/
noncomputable def e61x3542 : Entry := ⟨((360,-45,-840),(-315,840,-180),(-780,-360,-315)),0,0,57⟩
/-- Rotation entry 3543 in the panel certificates modulo 61. -/
noncomputable def e61x3543 : Entry := ⟨((-180,-840,315),(840,-45,360),(315,-360,-780)),0,0,58⟩
/-- Rotation entry 3544 in the panel certificates modulo 61. -/
noncomputable def e61x3544 : Entry := ⟨((-840,-315,180),(360,-780,315),(-45,-360,-840)),0,0,59⟩
/-- Rotation entry 3545 in the panel certificates modulo 61. -/
noncomputable def e61x3545 : Entry := ⟨((70,-815,-410),(-290,370,-785),(-865,-190,230)),1,0,18⟩
/-- Rotation entry 3546 in the panel certificates modulo 61. -/
noncomputable def e61x3546 : Entry := ⟨((-50,-575,-710),(335,650,-550),(-850,290,-175)),1,0,23⟩
/-- Rotation entry 3547 in the panel certificates modulo 61. -/
noncomputable def e61x3547 : Entry := ⟨((-910,95,-10),(95,890,-190),(-10,-190,-895)),1,0,26⟩
/-- Rotation entry 3548 in the panel certificates modulo 61. -/
noncomputable def e61x3548 : Entry := ⟨((-410,-230,-785),(-70,-865,290),(815,-190,-370)),1,0,37⟩
/-- Rotation entry 3549 in the panel certificates modulo 61. -/
noncomputable def e61x3549 : Entry := ⟨((-710,385,430),(-335,-830,190),(-470,10,-785)),1,0,47⟩
/-- Rotation entry 3550 in the panel certificates modulo 61. -/
noncomputable def e61x3550 : Entry := ⟨((-895,-10,190),(-10,-910,-95),(-190,95,-890)),2,0,9⟩
/-- Rotation entry 3551 in the panel certificates modulo 61. -/
noncomputable def e61x3551 : Entry := ⟨((190,10,-895),(-95,910,-10),(-890,-95,-190)),2,0,18⟩
/-- Rotation entry 3552 in the panel certificates modulo 61. -/
noncomputable def e61x3552 : Entry := ⟨((-385,-310,-770),(670,385,-490),(-490,770,-65)),2,0,23⟩
/-- Rotation entry 3553 in the panel certificates modulo 61. -/
noncomputable def e61x3553 : Entry := ⟨((-815,70,410),(190,865,230),(370,-290,785)),2,0,26⟩
/-- Rotation entry 3554 in the panel certificates modulo 61. -/
noncomputable def e61x3554 : Entry := ⟨((-910,-10,-95),(-10,-895,190),(-95,190,890)),2,0,27⟩
/-- Rotation entry 3555 in the panel certificates modulo 61. -/
noncomputable def e61x3555 : Entry := ⟨((-710,-470,335),(385,10,830),(430,-785,-190)),2,0,46⟩
/-- Rotation entry 3556 in the panel certificates modulo 61. -/
noncomputable def e61x3556 : Entry := ⟨((-575,-290,650),(710,-175,550),(50,-850,-335)),2,0,55⟩
/-- Rotation entry 3557 in the panel certificates modulo 61. -/
noncomputable def e61x3557 : Entry := ⟨((-490,-655,-410),(305,-610,610),(710,-190,-545)),2,0,62⟩
/-- Rotation entry 3558 in the panel certificates modulo 61. -/
noncomputable def e61x3558 : Entry := ⟨((-720,360,-435),(333,840,144),(-456,45,792)),0,2,9⟩
/-- Rotation entry 3559 in the panel certificates modulo 61. -/
noncomputable def e61x3559 : Entry := ⟨((-612,-675,84),(645,-540,360),(216,-300,-837)),0,2,22⟩
/-- Rotation entry 3560 in the panel certificates modulo 61. -/
noncomputable def e61x3560 : Entry := ⟨((-732,0,549),(-99,-900,-132),(-540,165,-720)),0,2,27⟩
/-- Rotation entry 3561 in the panel certificates modulo 61. -/
noncomputable def e61x3561 : Entry := ⟨((-756,315,-408),(483,180,-756),(180,840,315)),0,2,40⟩
/-- Rotation entry 3562 in the panel certificates modulo 61. -/
noncomputable def e61x3562 : Entry := ⟨((-36,-645,-648),(780,-360,315),(477,540,-564)),0,2,46⟩
/-- Rotation entry 3563 in the panel certificates modulo 61. -/
noncomputable def e61x3563 : Entry := ⟨((45,-360,-840),(792,435,-144),(456,-720,333)),0,2,62⟩
/-- Rotation entry 3564 in the panel certificates modulo 61. -/
noncomputable def e61x3564 : Entry := ⟨((-900,-99,-132),(0,-732,549),(-165,540,720)),0,5,9⟩
/-- Rotation entry 3565 in the panel certificates modulo 61. -/
noncomputable def e61x3565 : Entry := ⟨((-840,333,144),(360,720,435),(45,456,-792)),0,5,22⟩
/-- Rotation entry 3566 in the panel certificates modulo 61. -/
noncomputable def e61x3566 : Entry := ⟨((-435,-792,144),(720,-456,-333),(360,-45,840)),0,5,39⟩
/-- Rotation entry 3567 in the panel certificates modulo 61. -/
noncomputable def e61x3567 : Entry := ⟨((45,-888,216),(840,-45,-360),(-360,-216,-813)),0,5,40⟩
/-- Rotation entry 3568 in the panel certificates modulo 61. -/
noncomputable def e61x3568 : Entry := ⟨((435,-792,144),(-360,-45,840),(-720,-456,-333)),0,5,46⟩
/-- Rotation entry 3569 in the panel certificates modulo 61. -/
noncomputable def e61x3569 : Entry := ⟨((-360,-468,-699),(780,99,-468),(315,-780,360)),0,5,55⟩
/-- Rotation entry 3570 in the panel certificates modulo 61. -/
noncomputable def e61x3570 : Entry := ⟨((-840,315,-180),(-315,-408,756),(-180,-756,-483)),0,5,62⟩
/-- Rotation entry 3571 in the panel certificates modulo 61. -/
noncomputable def e61x3571 : Entry := ⟨((180,315,-840),(315,780,360),(-840,360,-45)),0,0,44⟩
/-- Rotation entry 3572 in the panel certificates modulo 61. -/
noncomputable def e61x3572 : Entry := ⟨((-830,385,10),(190,430,-785),(335,710,470)),1,0,55⟩
/-- Rotation entry 3573 in the panel certificates modulo 61. -/
noncomputable def e61x3573 : Entry := ⟨((-360,-315,-780),(699,360,-468),(-468,780,-99)),0,2,60⟩
/-- Rotation entry 3574 in the panel certificates modulo 61. -/
noncomputable def e61x3574 : Entry := ⟨((-720,-435,360),(-165,720,540),(540,-360,645)),0,0,11⟩
/-- Rotation entry 3575 in the panel certificates modulo 61. -/
noncomputable def e61x3575 : Entry := ⟨((-610,305,-610),(655,490,-410),(-190,710,545)),1,0,57⟩
/-- Rotation entry 3576 in the panel certificates modulo 61. -/
noncomputable def e61x3576 : Entry := ⟨((-335,850,-50),(650,290,575),(-550,-175,710)),1,0,62⟩
/-- Rotation entry 3577 in the panel certificates modulo 61. -/
noncomputable def e61x3577 : Entry := ⟨((-36,-645,-648),(780,-360,315),(-477,-540,564)),0,2,46⟩
/-- Rotation entry 3578 in the panel certificates modulo 61. -/
noncomputable def e61x3578 : Entry := ⟨((-720,549,132),(165,0,900),(-540,-732,99)),0,5,6⟩
/-- Rotation entry 3579 in the panel certificates modulo 61. -/
noncomputable def e61x3579 : Entry := ⟨((-165,540,720),(0,-732,549),(-900,-99,-132)),0,5,9⟩
/-- Rotation entry 3580 in the panel certificates modulo 61. -/
noncomputable def e61x3580 : Entry := ⟨((-34,305,-862),(655,610,190),(-638,610,241)),1,2,6⟩
/-- Rotation entry 3581 in the panel certificates modulo 61. -/
noncomputable def e61x3581 : Entry := ⟨((0,165,-900),(915,0,0),(0,900,165)),0,0,30⟩
/-- Rotation entry 3582 in the panel certificates modulo 61. -/
noncomputable def e61x3582 : Entry := ⟨((360,45,-840),(315,840,180),(-780,360,-315)),0,0,46⟩
/-- Rotation entry 3583 in the panel certificates modulo 61. -/
noncomputable def e61x3583 : Entry := ⟨((70,-815,-410),(290,-370,785),(-865,-190,230)),1,0,18⟩
/-- Rotation entry 3584 in the panel certificates modulo 61. -/
noncomputable def e61x3584 : Entry := ⟨((-360,-84,-837),(540,675,-300),(645,-612,-216)),0,5,33⟩
/-- Rotation entry 3585 in the panel certificates modulo 61. -/
noncomputable def e61x3585 : Entry := ⟨((0,-549,-732),(0,-732,549),(915,0,0)),0,5,0⟩
/-- Rotation entry 3586 in the panel certificates modulo 61. -/
noncomputable def e61x3586 : Entry := ⟨((671,-610,-122),(122,305,-854),(-610,-610,-305)),2,2,0⟩
/-- Rotation entry 3587 in the panel certificates modulo 61. -/
noncomputable def e61x3587 : Entry := ⟨((-720,-360,-435),(540,-645,-360),(165,540,-720)),0,0,5⟩
/-- Rotation entry 3588 in the panel certificates modulo 61. -/
noncomputable def e61x3588 : Entry := ⟨((540,-165,-720),(-360,720,-435),(-645,-540,-360)),0,0,28⟩
/-- Rotation entry 3589 in the panel certificates modulo 61. -/
noncomputable def e61x3589 : Entry := ⟨((300,-540,-675),(675,-300,540),(540,675,-300)),0,0,33⟩
/-- Rotation entry 3590 in the panel certificates modulo 61. -/
noncomputable def e61x3590 : Entry := ⟨((-360,-840,-45),(780,-315,-360),(-315,180,-840)),0,0,42⟩
/-- Rotation entry 3591 in the panel certificates modulo 61. -/
noncomputable def e61x3591 : Entry := ⟨((-840,-360,-45),(-315,780,-360),(180,-315,-840)),0,0,55⟩
/-- Rotation entry 3592 in the panel certificates modulo 61. -/
noncomputable def e61x3592 : Entry := ⟨((610,-545,-410),(305,710,-490),(-610,-190,-655)),1,0,30⟩
/-- Rotation entry 3593 in the panel certificates modulo 61. -/
noncomputable def e61x3593 : Entry := ⟨((-610,-610,305),(545,-190,710),(410,-655,-490)),1,0,44⟩
/-- Rotation entry 3594 in the panel certificates modulo 61. -/
noncomputable def e61x3594 : Entry := ⟨((-792,435,144),(-45,-360,840),(-456,-720,-333)),0,2,37⟩
/-- Rotation entry 3595 in the panel certificates modulo 61. -/
noncomputable def e61x3595 : Entry := ⟨((-888,45,216),(-45,840,-360),(-216,-360,-813)),0,2,61⟩
/-- Rotation entry 3596 in the panel certificates modulo 61. -/
noncomputable def e61x3596 : Entry := ⟨((360,-720,-435),(840,333,144),(45,-456,792)),0,5,27⟩
/-- Rotation entry 3597 in the panel certificates modulo 61. -/
noncomputable def e61x3597 : Entry := ⟨((-645,-36,-648),(-360,780,315),(540,477,-564)),0,5,37⟩
/-- Rotation entry 3598 in the panel certificates modulo 61. -/
noncomputable def e61x3598 : Entry := ⟨((-840,-180,-315),(-180,-483,756),(315,-756,-408)),0,5,61⟩
/-- Rotation entry 3599 in the panel certificates modulo 61. -/
noncomputable def e61x3599 : Entry := ⟨((161,410,-802),(602,-655,-214),(-670,-490,-385)),1,2,27⟩
/-- Rotation entry 3600 in the panel certificates modulo 61. -/
noncomputable def e61x3600 : Entry := ⟨((-854,305,-122),(122,610,671),(-305,-610,610)),3,2,0⟩
/-- Rotation entry 3601 in the panel certificates modulo 61. -/
noncomputable def e61x3601 : Entry := ⟨((-610,-671,122),(610,-610,-305),(-305,122,-854)),3,5,0⟩
/-- Rotation entry 3602 in the panel certificates modulo 61. -/
noncomputable def e61x3602 : Entry := ⟨((-720,165,-540),(-360,540,645),(-435,-720,360)),0,0,19⟩
/-- Rotation entry 3603 in the panel certificates modulo 61. -/
noncomputable def e61x3603 : Entry := ⟨((-490,305,-710),(655,610,-190),(410,-610,-545)),2,0,7⟩
/-- Rotation entry 3604 in the panel certificates modulo 61. -/
noncomputable def e61x3604 : Entry := ⟨((-490,65,-770),(670,490,-385),(-385,770,310)),2,0,28⟩
/-- Rotation entry 3605 in the panel certificates modulo 61. -/
noncomputable def e61x3605 : Entry := ⟨((-385,710,430),(10,-470,785),(-830,-335,-190)),2,0,32⟩
/-- Rotation entry 3606 in the panel certificates modulo 61. -/
noncomputable def e61x3606 : Entry := ⟨((-710,-545,-190),(305,-610,610),(490,-410,-655)),2,0,38⟩
/-- Rotation entry 3607 in the panel certificates modulo 61. -/
noncomputable def e61x3607 : Entry := ⟨((-865,290,70),(230,785,-410),(190,370,815)),2,0,43⟩
/-- Rotation entry 3608 in the panel certificates modulo 61. -/
noncomputable def e61x3608 : Entry := ⟨((-430,-190,-785),(710,335,-470),(-385,830,10)),2,0,56⟩
/-- Rotation entry 3609 in the panel certificates modulo 61. -/
noncomputable def e61x3609 : Entry := ⟨((-549,0,-732),(720,165,-540),(132,-900,-99)),0,2,14⟩
/-- Rotation entry 3610 in the panel certificates modulo 61. -/
noncomputable def e61x3610 : Entry := ⟨((-840,-360,-45),(333,-720,-456),(-144,435,-792)),0,2,55⟩
/-- Rotation entry 3611 in the panel certificates modulo 61. -/
noncomputable def e61x3611 : Entry := ⟨((315,-360,-780),(648,645,-36),(-564,540,-477)),0,2,58⟩
/-- Rotation entry 3612 in the panel certificates modulo 61. -/
noncomputable def e61x3612 : Entry := ⟨((-370,290,-785),(538,-575,-466),(-641,-650,62)),2,2,26⟩
/-- Rotation entry 3613 in the panel certificates modulo 61. -/
noncomputable def e61x3613 : Entry := ⟨((-319,-550,658),(-430,710,385),(-742,-175,-506)),2,2,47⟩
/-- Rotation entry 3614 in the panel certificates modulo 61. -/
noncomputable def e61x3614 : Entry := ⟨((0,915,0),(-732,0,549),(-549,0,-732)),0,2,0⟩
/-- Rotation entry 3615 in the panel certificates modulo 61. -/
noncomputable def e61x3615 : Entry := ⟨((-785,190,-430),(-470,-335,710),(10,-830,-385)),2,0,60⟩
/-- Rotation entry 3616 in the panel certificates modulo 61. -/
noncomputable def e61x3616 : Entry := ⟨((-300,-540,-675),(-216,-645,612),(837,-360,-84)),0,2,32⟩
/-- Rotation entry 3617 in the panel certificates modulo 61. -/
noncomputable def e61x3617 : Entry := ⟨((-612,-645,-216),(675,-540,-300),(84,-360,837)),0,2,34⟩
/-- Rotation entry 3618 in the panel certificates modulo 61. -/
noncomputable def e61x3618 : Entry := ⟨((0,-732,549),(0,-549,-732),(-915,0,0)),0,5,0⟩
/-- Rotation entry 3619 in the panel certificates modulo 61. -/
noncomputable def e61x3619 : Entry := ⟨((-900,0,165),(-165,0,-900),(0,915,0)),0,0,6⟩
/-- Rotation entry 3620 in the panel certificates modulo 61. -/
noncomputable def e61x3620 : Entry := ⟨((-360,-720,-435),(-645,540,-360),(-540,-165,720)),0,0,22⟩
/-- Rotation entry 3621 in the panel certificates modulo 61. -/
noncomputable def e61x3621 : Entry := ⟨((-315,-360,780),(840,45,360),(180,-840,-315)),0,0,45⟩
/-- Rotation entry 3622 in the panel certificates modulo 61. -/
noncomputable def e61x3622 : Entry := ⟨((-540,300,-675),(-300,675,540),(-675,-540,300)),0,0,50⟩
/-- Rotation entry 3623 in the panel certificates modulo 61. -/
noncomputable def e61x3623 : Entry := ⟨((-190,95,-890),(-10,-910,-95),(-895,-10,190)),2,0,9⟩
/-- Rotation entry 3624 in the panel certificates modulo 61. -/
noncomputable def e61x3624 : Entry := ⟨((-65,-770,-490),(-490,-385,670),(-770,310,-385)),2,0,10⟩
/-- Rotation entry 3625 in the panel certificates modulo 61. -/
noncomputable def e61x3625 : Entry := ⟨((-910,-10,-95),(95,-190,-890),(10,895,-190)),2,0,27⟩
/-- Rotation entry 3626 in the panel certificates modulo 61. -/
noncomputable def e61x3626 : Entry := ⟨((-650,-290,575),(550,175,710),(-335,850,50)),2,0,36⟩
/-- Rotation entry 3627 in the panel certificates modulo 61. -/
noncomputable def e61x3627 : Entry := ⟨((-655,-490,-410),(-610,305,610),(-190,710,-545)),2,0,39⟩
/-- Rotation entry 3628 in the panel certificates modulo 61. -/
noncomputable def e61x3628 : Entry := ⟨((-290,-650,575),(175,550,710),(850,-335,50)),2,0,57⟩
/-- Rotation entry 3629 in the panel certificates modulo 61. -/
noncomputable def e61x3629 : Entry := ⟨((-549,132,-720),(0,900,165),(732,99,-540)),0,4,30⟩
/-- Rotation entry 3630 in the panel certificates modulo 61. -/
noncomputable def e61x3630 : Entry := ⟨((-165,0,-900),(-900,0,165),(0,-915,0)),0,0,6⟩
/-- Rotation entry 3631 in the panel certificates modulo 61. -/
noncomputable def e61x3631 : Entry := ⟨((-720,-435,-360),(-540,360,645),(165,-720,540)),0,0,10⟩
/-- Rotation entry 3632 in the panel certificates modulo 61. -/
noncomputable def e61x3632 : Entry := ⟨((305,-490,-710),(610,655,-190),(-610,410,-545)),2,0,30⟩
/-- Rotation entry 3633 in the panel certificates modulo 61. -/
noncomputable def e61x3633 : Entry := ⟨((-564,477,-540),(-648,-36,645),(-315,-780,-360)),0,4,44⟩
/-- Rotation entry 3634 in the panel certificates modulo 61. -/
noncomputable def e61x3634 : Entry := ⟨((-785,-230,410),(454,-578,545),(122,671,610)),2,1,44⟩
/-- Rotation entry 3635 in the panel certificates modulo 61. -/
noncomputable def e61x3635 : Entry := ⟨((-732,0,549),(0,915,0),(549,0,732)),0,2,0⟩
/-- Rotation entry 3636 in the panel certificates modulo 61. -/
noncomputable def e61x3636 : Entry := ⟨((-655,-490,-410),(-190,710,-545),(-610,305,610)),2,0,39⟩
/-- Rotation entry 3637 in the panel certificates modulo 61. -/
noncomputable def e61x3637 : Entry := ⟨((-132,-549,-720),(900,0,-165),(-99,732,-540)),0,4,6⟩
/-- Rotation entry 3638 in the panel certificates modulo 61. -/
noncomputable def e61x3638 : Entry := ⟨((-864,252,165),(300,675,540),(27,564,-720)),0,4,47⟩
/-- Rotation entry 3639 in the panel certificates modulo 61. -/
noncomputable def e61x3639 : Entry := ⟨((252,-861,-180),(840,180,315),(-261,-252,840)),0,4,61⟩
/-- Rotation entry 3640 in the panel certificates modulo 61. -/
noncomputable def e61x3640 : Entry := ⟨((-305,610,-610),(122,671,610),(-854,-122,305)),2,1,0⟩
/-- Rotation entry 3641 in the panel certificates modulo 61. -/
noncomputable def e61x3641 : Entry := ⟨((-50,-710,575),(850,175,290),(335,-550,-650)),2,0,22⟩
/-- Rotation entry 3642 in the panel certificates modulo 61. -/
noncomputable def e61x3642 : Entry := ⟨((165,-540,720),(720,-360,-435),(-540,-645,-360)),0,0,8⟩
/-- Rotation entry 3643 in the panel certificates modulo 61. -/
noncomputable def e61x3643 : Entry := ⟨((-410,-815,-70),(785,-370,-290),(-230,190,-865)),2,0,4⟩
/-- Rotation entry 3644 in the panel certificates modulo 61. -/
noncomputable def e61x3644 : Entry := ⟨((-770,310,-385),(-490,-385,670),(-65,-770,-490)),2,0,10⟩
/-- Rotation entry 3645 in the panel certificates modulo 61. -/
noncomputable def e61x3645 : Entry := ⟨((-70,-910,-65),(65,-70,910),(910,-65,-70)),2,0,31⟩
/-- Rotation entry 3646 in the panel certificates modulo 61. -/
noncomputable def e61x3646 : Entry := ⟨((-410,-230,785),(-70,-865,-290),(-815,190,-370)),2,0,59⟩
/-- Rotation entry 3647 in the panel certificates modulo 61. -/
noncomputable def e61x3647 : Entry := ⟨((550,-710,-175),(-335,-50,-850),(-650,-575,290)),2,0,61⟩
/-- Rotation entry 3648 in the panel certificates modulo 61. -/
noncomputable def e61x3648 : Entry := ⟨((-549,-132,-720),(0,900,-165),(732,-99,-540)),0,1,29⟩
/-- Rotation entry 3649 in the panel certificates modulo 61. -/
noncomputable def e61x3649 : Entry := ⟨((-468,-699,-360),(780,-360,-315),(99,-468,780)),0,1,52⟩
/-- Rotation entry 3650 in the panel certificates modulo 61. -/
noncomputable def e61x3650 : Entry := ⟨((-531,-192,720),(192,819,360),(720,-360,435)),0,4,9⟩
/-- Rotation entry 3651 in the panel certificates modulo 61. -/
noncomputable def e61x3651 : Entry := ⟨((540,-300,-675),(-300,675,-540),(-675,-540,-300)),0,0,31⟩
/-- Rotation entry 3652 in the panel certificates modulo 61. -/
noncomputable def e61x3652 : Entry := ⟨((-360,-45,-840),(-216,888,45),(-813,-216,360)),0,4,52⟩
/-- Rotation entry 3653 in the panel certificates modulo 61. -/
noncomputable def e61x3653 : Entry := ⟨((-610,305,-610),(-610,-610,305),(305,-610,-610)),1,0,0⟩
/-- Rotation entry 3654 in the panel certificates modulo 61. -/
noncomputable def e61x3654 : Entry := ⟨((305,610,610),(122,610,-671),(-854,305,122)),4,3,0⟩
/-- Rotation entry 3655 in the panel certificates modulo 61. -/
noncomputable def e61x3655 : Entry := ⟨((65,490,-770),(-770,-385,-310),(-490,670,385)),4,0,4⟩
/-- Rotation entry 3656 in the panel certificates modulo 61. -/
noncomputable def e61x3656 : Entry := ⟨((-815,-70,410),(190,-865,230),(-370,-290,-785)),4,0,24⟩
/-- Rotation entry 3657 in the panel certificates modulo 61. -/
noncomputable def e61x3657 : Entry := ⟨((-470,785,-10),(-335,-190,830),(-710,-430,-385)),4,0,33⟩
/-- Rotation entry 3658 in the panel certificates modulo 61. -/
noncomputable def e61x3658 : Entry := ⟨((-650,575,290),(335,-50,850),(550,710,-175)),4,0,38⟩
/-- Rotation entry 3659 in the panel certificates modulo 61. -/
noncomputable def e61x3659 : Entry := ⟨((-370,190,-815),(785,-230,-410),(290,865,70)),4,0,55⟩
/-- Rotation entry 3660 in the panel certificates modulo 61. -/
noncomputable def e61x3660 : Entry := ⟨((-252,675,-564),(165,-540,-720),(864,300,-27)),0,3,9⟩
/-- Rotation entry 3661 in the panel certificates modulo 61. -/
noncomputable def e61x3661 : Entry := ⟨((144,840,333),(435,-360,720),(-792,-45,456)),0,3,16⟩
/-- Rotation entry 3662 in the panel certificates modulo 61. -/
noncomputable def e61x3662 : Entry := ⟨((-435,-360,-720),(-792,45,456),(-144,840,-333)),0,3,18⟩
/-- Rotation entry 3663 in the panel certificates modulo 61. -/
noncomputable def e61x3663 : Entry := ⟨((-549,0,732),(132,900,99),(-720,165,-540)),0,3,19⟩
/-- Rotation entry 3664 in the panel certificates modulo 61. -/
noncomputable def e61x3664 : Entry := ⟨((-648,315,564),(36,-780,477),(645,360,540)),0,3,26⟩
/-- Rotation entry 3665 in the panel certificates modulo 61. -/
noncomputable def e61x3665 : Entry := ⟨((-300,-540,-675),(27,-720,564),(-864,165,252)),0,3,32⟩
/-- Rotation entry 3666 in the panel certificates modulo 61. -/
noncomputable def e61x3666 : Entry := ⟨((-780,315,-360),(-468,-360,699),(-99,-780,-468)),0,3,56⟩
/-- Rotation entry 3667 in the panel certificates modulo 61. -/
noncomputable def e61x3667 : Entry := ⟨((-360,-315,780),(-45,-840,-360),(-840,180,-315)),0,0,38⟩
/-- Rotation entry 3668 in the panel certificates modulo 61. -/
noncomputable def e61x3668 : Entry := ⟨((-175,850,-290),(-550,-335,-650),(-710,50,575)),4,0,9⟩
/-- Rotation entry 3669 in the panel certificates modulo 61. -/
noncomputable def e61x3669 : Entry := ⟨((-575,50,710),(650,-335,550),(-290,-850,-175)),4,0,18⟩
/-- Rotation entry 3670 in the panel certificates modulo 61. -/
noncomputable def e61x3670 : Entry := ⟨((-610,-410,-545),(610,-655,-190),(-305,-490,710)),4,0,29⟩
/-- Rotation entry 3671 in the panel certificates modulo 61. -/
noncomputable def e61x3671 : Entry := ⟨((-815,-190,-370),(-410,230,785),(-70,865,-290)),4,0,36⟩
/-- Rotation entry 3672 in the panel certificates modulo 61. -/
noncomputable def e61x3672 : Entry := ⟨((-865,-290,70),(-190,370,-815),(-230,785,410)),4,0,56⟩
/-- Rotation entry 3673 in the panel certificates modulo 61. -/
noncomputable def e61x3673 : Entry := ⟨((-780,-315,-360),(468,-360,-699),(-99,780,-468)),0,3,43⟩
/-- Rotation entry 3674 in the panel certificates modulo 61. -/
noncomputable def e61x3674 : Entry := ⟨((-305,-610,-610),(854,-305,-122),(122,610,-671)),4,3,0⟩
/-- Rotation entry 3675 in the panel certificates modulo 61. -/
noncomputable def e61x3675 : Entry := ⟨((-720,540,-165),(360,645,540),(-435,-360,720)),0,0,17⟩
/-- Rotation entry 3676 in the panel certificates modulo 61. -/
noncomputable def e61x3676 : Entry := ⟨((360,780,-315),(-45,360,840),(-840,315,-180)),0,0,62⟩
/-- Rotation entry 3677 in the panel certificates modulo 61. -/
noncomputable def e61x3677 : Entry := ⟨((65,490,-770),(-490,670,385),(-770,-385,-310)),4,0,4⟩
/-- Rotation entry 3678 in the panel certificates modulo 61. -/
noncomputable def e61x3678 : Entry := ⟨((-890,95,-190),(95,910,10),(-190,10,895)),4,0,16⟩
/-- Rotation entry 3679 in the panel certificates modulo 61. -/
noncomputable def e61x3679 : Entry := ⟨((385,770,-310),(490,65,770),(-670,490,385)),4,0,22⟩
/-- Rotation entry 3680 in the panel certificates modulo 61. -/
noncomputable def e61x3680 : Entry := ⟨((50,-575,-710),(850,290,-175),(-335,650,-550)),4,0,26⟩
/-- Rotation entry 3681 in the panel certificates modulo 61. -/
noncomputable def e61x3681 : Entry := ⟨((360,645,-540),(315,-648,-564),(-780,36,-477)),0,5,18⟩
/-- Rotation entry 3682 in the panel certificates modulo 61. -/
noncomputable def e61x3682 : Entry := ⟨((-540,675,-300),(645,612,216),(360,-84,-837)),0,5,32⟩
/-- Rotation entry 3683 in the panel certificates modulo 61. -/
noncomputable def e61x3683 : Entry := ⟨((-710,305,-490),(545,610,-410),(190,-610,-655)),4,0,6⟩
/-- Rotation entry 3684 in the panel certificates modulo 61. -/
noncomputable def e61x3684 : Entry := ⟨((-910,-65,70),(-70,910,-65),(65,70,910)),4,0,47⟩
/-- Rotation entry 3685 in the panel certificates modulo 61. -/
noncomputable def e61x3685 : Entry := ⟨((45,456,-792),(840,-333,-144),(360,720,435)),0,5,22⟩
/-- Rotation entry 3686 in the panel certificates modulo 61. -/
noncomputable def e61x3686 : Entry := ⟨((-360,840,45),(-720,-333,456),(-435,-144,-792)),0,5,43⟩
/-- Rotation entry 3687 in the panel certificates modulo 61. -/
noncomputable def e61x3687 : Entry := ⟨((180,-252,-861),(840,-261,252),(315,840,-180)),0,5,52⟩
/-- Rotation entry 3688 in the panel certificates modulo 61. -/
noncomputable def e61x3688 : Entry := ⟨((315,-180,-840),(840,252,261),(-180,861,-252)),0,5,56⟩
/-- Rotation entry 3689 in the panel certificates modulo 61. -/
noncomputable def e61x3689 : Entry := ⟨((-70,910,-65),(-910,-65,70),(-65,-70,-910)),4,0,47⟩
/-- Rotation entry 3690 in the panel certificates modulo 61. -/
noncomputable def e61x3690 : Entry := ⟨((-830,239,302),(190,-370,815),(-335,-802,-286)),4,5,56⟩
/-- Rotation entry 3691 in the panel certificates modulo 61. -/
noncomputable def e61x3691 : Entry := ⟨((-540,720,-165),(-645,-360,540),(-360,-435,-720)),0,0,25⟩
/-- Rotation entry 3692 in the panel certificates modulo 61. -/
noncomputable def e61x3692 : Entry := ⟨((-435,720,360),(360,-192,819),(-720,-531,192)),0,5,13⟩
/-- Rotation entry 3693 in the panel certificates modulo 61. -/
noncomputable def e61x3693 : Entry := ⟨((-122,-305,-854),(671,-610,122),(610,610,-305)),1,3,0⟩
/-- Rotation entry 3694 in the panel certificates modulo 61. -/
noncomputable def e61x3694 : Entry := ⟨((-710,575,50),(-175,-290,850),(-550,-650,-335)),4,0,11⟩
/-- Rotation entry 3695 in the panel certificates modulo 61. -/
noncomputable def e61x3695 : Entry := ⟨((-780,-468,-99),(-315,360,780),(360,-699,468)),0,5,58⟩
/-- Rotation entry 3696 in the panel certificates modulo 61. -/
noncomputable def e61x3696 : Entry := ⟨((-780,-477,-36),(315,-564,648),(360,-540,-645)),0,5,19⟩
/-- Rotation entry 3697 in the panel certificates modulo 61. -/
noncomputable def e61x3697 : Entry := ⟨((-710,-385,-430),(-175,-506,742),(-550,658,319)),4,5,50⟩
/-- Rotation entry 3698 in the panel certificates modulo 61. -/
noncomputable def e61x3698 : Entry := ⟨((-645,540,-360),(-360,-720,-435),(540,165,-720)),0,0,22⟩
/-- Rotation entry 3699 in the panel certificates modulo 61. -/
noncomputable def e61x3699 : Entry := ⟨((-290,370,-785),(70,-815,-410),(865,190,-230)),1,0,18⟩
/-- Rotation entry 3700 in the panel certificates modulo 61. -/
noncomputable def e61x3700 : Entry := ⟨((-865,-70,290),(-230,-410,-785),(190,-815,370)),1,0,46⟩
/-- Rotation entry 3701 in the panel certificates modulo 61. -/
noncomputable def e61x3701 : Entry := ⟨((-175,550,-710),(850,335,50),(-290,650,575)),4,0,46⟩
/-- Rotation entry 3702 in the panel certificates modulo 61. -/
noncomputable def e61x3702 : Entry := ⟨((-910,-65,70),(-65,-70,-910),(70,-910,65)),4,0,47⟩
/-- Rotation entry 3703 in the panel certificates modulo 61. -/
noncomputable def e61x3703 : Entry := ⟨((-216,645,-612),(837,360,84),(300,-540,-675)),0,3,33⟩
/-- Rotation entry 3704 in the panel certificates modulo 61. -/
noncomputable def e61x3704 : Entry := ⟨((-477,540,-564),(-36,645,648),(780,360,-315)),0,3,39⟩
/-- Rotation entry 3705 in the panel certificates modulo 61. -/
noncomputable def e61x3705 : Entry := ⟨((-333,-720,-456),(144,435,-792),(-840,360,45)),0,3,54⟩
/-- Rotation entry 3706 in the panel certificates modulo 61. -/
noncomputable def e61x3706 : Entry := ⟨((-99,-780,-468),(-468,-360,699),(-780,315,-360)),0,3,56⟩
/-- Rotation entry 3707 in the panel certificates modulo 61. -/
noncomputable def e61x3707 : Entry := ⟨((180,840,-315),(483,180,756),(-756,315,408)),0,3,58⟩
/-- Rotation entry 3708 in the panel certificates modulo 61. -/
noncomputable def e61x3708 : Entry := ⟨((-360,-435,720),(-45,792,456),(-840,144,-333)),0,5,26⟩
/-- Rotation entry 3709 in the panel certificates modulo 61. -/
noncomputable def e61x3709 : Entry := ⟨((-610,610,-305),(-122,305,854),(-671,-610,122)),4,2,0⟩
/-- Rotation entry 3710 in the panel certificates modulo 61. -/
noncomputable def e61x3710 : Entry := ⟨((-610,-610,305),(655,-410,490),(190,-545,-710)),1,0,43⟩
/-- Rotation entry 3711 in the panel certificates modulo 61. -/
noncomputable def e61x3711 : Entry := ⟨((-710,-470,-335),(-385,-10,830),(-430,785,-190)),1,0,52⟩
/-- Rotation entry 3712 in the panel certificates modulo 61. -/
noncomputable def e61x3712 : Entry := ⟨((-335,850,-50),(650,290,575),(550,175,-710)),1,0,62⟩
/-- Rotation entry 3713 in the panel certificates modulo 61. -/
noncomputable def e61x3713 : Entry := ⟨((-864,300,-27),(165,540,720),(252,675,-564)),0,2,4⟩
/-- Rotation entry 3714 in the panel certificates modulo 61. -/
noncomputable def e61x3714 : Entry := ⟨((-720,-360,435),(333,-840,-144),(456,45,792)),0,3,4⟩
/-- Rotation entry 3715 in the panel certificates modulo 61. -/
noncomputable def e61x3715 : Entry := ⟨((-408,0,819),(0,-915,0),(-819,0,-408)),0,3,6⟩
/-- Rotation entry 3716 in the panel certificates modulo 61. -/
noncomputable def e61x3716 : Entry := ⟨((-435,-360,-720),(144,-840,333),(792,-45,-456)),0,3,18⟩
/-- Rotation entry 3717 in the panel certificates modulo 61. -/
noncomputable def e61x3717 : Entry := ⟨((-99,900,132),(-540,-165,720),(-732,0,-549)),0,3,22⟩
/-- Rotation entry 3718 in the panel certificates modulo 61. -/
noncomputable def e61x3718 : Entry := ⟨((-756,180,483),(408,-315,756),(315,840,180)),0,3,46⟩
/-- Rotation entry 3719 in the panel certificates modulo 61. -/
noncomputable def e61x3719 : Entry := ⟨((-900,99,132),(0,-732,549),(165,540,720)),0,5,4⟩
/-- Rotation entry 3720 in the panel certificates modulo 61. -/
noncomputable def e61x3720 : Entry := ⟨((-554,-95,-722),(722,-190,-529),(-95,-890,190)),1,2,26⟩
/-- Rotation entry 3721 in the panel certificates modulo 61. -/
noncomputable def e61x3721 : Entry := ⟨((-622,-655,146),(10,190,895),(-671,610,-122)),1,3,26⟩
/-- Rotation entry 3722 in the panel certificates modulo 61. -/
noncomputable def e61x3722 : Entry := ⟨((-910,17,-94),(70,-494,-767),(-65,-770,490)),1,5,11⟩
/-- Rotation entry 3723 in the panel certificates modulo 61. -/
noncomputable def e61x3723 : Entry := ⟨((-190,-193,-874),(865,190,-230),(230,-874,143)),1,5,18⟩
/-- Rotation entry 3724 in the panel certificates modulo 61. -/
noncomputable def e61x3724 : Entry := ⟨((-910,65,-70),(70,910,-65),(-65,70,910)),1,0,50⟩
/-- Rotation entry 3725 in the panel certificates modulo 61. -/
noncomputable def e61x3725 : Entry := ⟨((-190,785,-430),(830,-10,-385),(-335,-470,-710)),1,0,45⟩
/-- Rotation entry 3726 in the panel certificates modulo 61. -/
noncomputable def e61x3726 : Entry := ⟨((-190,815,-370),(865,70,-290),(230,410,785)),1,0,46⟩
/-- Rotation entry 3727 in the panel certificates modulo 61. -/
noncomputable def e61x3727 : Entry := ⟨((-540,360,-645),(-300,-837,-216),(-675,84,612)),0,5,11⟩
/-- Rotation entry 3728 in the panel certificates modulo 61. -/
noncomputable def e61x3728 : Entry := ⟨((610,610,305),(305,-610,610),(-610,305,610)),2,0,0⟩
/-- Rotation entry 3729 in the panel certificates modulo 61. -/
noncomputable def e61x3729 : Entry := ⟨((540,645,-360),(720,-360,435),(-165,540,720)),0,0,9⟩
/-- Rotation entry 3730 in the panel certificates modulo 61. -/
noncomputable def e61x3730 : Entry := ⟨((-540,360,645),(-720,-435,-360),(-165,720,-540)),0,0,10⟩
/-- Rotation entry 3731 in the panel certificates modulo 61. -/
noncomputable def e61x3731 : Entry := ⟨((-360,540,645),(-720,165,-540),(435,720,-360)),0,0,19⟩
/-- Rotation entry 3732 in the panel certificates modulo 61. -/
noncomputable def e61x3732 : Entry := ⟨((-300,675,-540),(540,-300,-675),(675,540,300)),0,0,31⟩
/-- Rotation entry 3733 in the panel certificates modulo 61. -/
noncomputable def e61x3733 : Entry := ⟨((360,780,315),(840,-315,-180),(45,-360,840)),0,0,36⟩
/-- Rotation entry 3734 in the panel certificates modulo 61. -/
noncomputable def e61x3734 : Entry := ⟨((540,300,-675),(675,-540,300),(300,675,540)),0,0,47⟩
/-- Rotation entry 3735 in the panel certificates modulo 61. -/
noncomputable def e61x3735 : Entry := ⟨((360,315,780),(840,-180,-315),(-45,-840,360)),0,0,60⟩
/-- Rotation entry 3736 in the panel certificates modulo 61. -/
noncomputable def e61x3736 : Entry := ⟨((895,10,190),(-10,-910,95),(-190,95,890)),1,0,8⟩
/-- Rotation entry 3737 in the panel certificates modulo 61. -/
noncomputable def e61x3737 : Entry := ⟨((305,-490,710),(-610,410,545),(610,655,190)),1,0,29⟩
/-- Rotation entry 3738 in the panel certificates modulo 61. -/
noncomputable def e61x3738 : Entry := ⟨((305,710,-490),(610,-545,-410),(610,190,655)),1,0,30⟩
/-- Rotation entry 3739 in the panel certificates modulo 61. -/
noncomputable def e61x3739 : Entry := ⟨((545,710,-190),(-610,305,-610),(410,-490,-655)),1,0,51⟩
/-- Rotation entry 3740 in the panel certificates modulo 61. -/
noncomputable def e61x3740 : Entry := ⟨((165,540,720),(0,-732,549),(-900,99,132)),0,5,4⟩
/-- Rotation entry 3741 in the panel certificates modulo 61. -/
noncomputable def e61x3741 : Entry := ⟨((675,612,-84),(-300,216,-837),(540,-645,-360)),0,5,5⟩
/-- Rotation entry 3742 in the panel certificates modulo 61. -/
noncomputable def e61x3742 : Entry := ⟨((315,564,-648),(780,-477,-36),(360,540,645)),0,5,14⟩
/-- Rotation entry 3743 in the panel certificates modulo 61. -/
noncomputable def e61x3743 : Entry := ⟨((840,333,144),(360,-720,-435),(-45,456,-792)),0,5,27⟩
/-- Rotation entry 3744 in the panel certificates modulo 61. -/
noncomputable def e61x3744 : Entry := ⟨((165,-252,864),(720,564,27),(-540,675,300)),0,5,48⟩
/-- Rotation entry 3745 in the panel certificates modulo 61. -/
noncomputable def e61x3745 : Entry := ⟨((840,315,-180),(315,-408,756),(-180,756,483)),0,5,59⟩
/-- Rotation entry 3746 in the panel certificates modulo 61. -/
noncomputable def e61x3746 : Entry := ⟨((-315,-408,756),(-840,315,-180),(180,756,483)),0,5,62⟩
/-- Rotation entry 3747 in the panel certificates modulo 61. -/
noncomputable def e61x3747 : Entry := ⟨((-550,335,650),(710,50,575),(175,850,-290)),1,0,4⟩
/-- Rotation entry 3748 in the panel certificates modulo 61. -/
noncomputable def e61x3748 : Entry := ⟨((-490,770,65),(385,310,-770),(670,385,490)),1,0,24⟩
/-- Rotation entry 3749 in the panel certificates modulo 61. -/
noncomputable def e61x3749 : Entry := ⟨((-10,830,-385),(785,-190,-430),(470,335,710)),1,0,38⟩
/-- Rotation entry 3750 in the panel certificates modulo 61. -/
noncomputable def e61x3750 : Entry := ⟨((290,575,650),(175,-710,550),(-850,50,335)),1,0,56⟩
/-- Rotation entry 3751 in the panel certificates modulo 61. -/
noncomputable def e61x3751 : Entry := ⟨((165,720,-540),(0,-549,-732),(900,-132,99)),0,5,3⟩
/-- Rotation entry 3752 in the panel certificates modulo 61. -/
noncomputable def e61x3752 : Entry := ⟨((540,675,-300),(-360,-84,-837),(-645,612,216)),0,5,33⟩
/-- Rotation entry 3753 in the panel certificates modulo 61. -/
noncomputable def e61x3753 : Entry := ⟨((720,564,27),(-165,252,-864),(540,-675,-300)),0,5,48⟩
/-- Rotation entry 3754 in the panel certificates modulo 61. -/
noncomputable def e61x3754 : Entry := ⟨((-785,430,190),(-470,-710,-335),(-10,-385,830)),1,0,59⟩
/-- Rotation entry 3755 in the panel certificates modulo 61. -/
noncomputable def e61x3755 : Entry := ⟨((850,241,238),(290,-850,-175),(-175,-238,866)),1,5,15⟩
/-- Rotation entry 3756 in the panel certificates modulo 61. -/
noncomputable def e61x3756 : Entry := ⟨((175,-290,850),(550,-650,-335),(710,575,50)),1,0,2⟩
/-- Rotation entry 3757 in the panel certificates modulo 61. -/
noncomputable def e61x3757 : Entry := ⟨((230,865,-190),(-785,290,370),(410,70,815)),3,0,2⟩
/-- Rotation entry 3758 in the panel certificates modulo 61. -/
noncomputable def e61x3758 : Entry := ⟨((-95,890,190),(-10,190,-895),(910,95,10)),3,0,24⟩
/-- Rotation entry 3759 in the panel certificates modulo 61. -/
noncomputable def e61x3759 : Entry := ⟨((-830,335,190),(10,470,-785),(385,710,430)),3,0,33⟩
/-- Rotation entry 3760 in the panel certificates modulo 61. -/
noncomputable def e61x3760 : Entry := ⟨((815,370,-190),(-70,-290,-865),(-410,785,-230)),3,0,38⟩
/-- Rotation entry 3761 in the panel certificates modulo 61. -/
noncomputable def e61x3761 : Entry := ⟨((-290,-70,865),(-370,-815,-190),(-785,410,-230)),3,0,51⟩
/-- Rotation entry 3762 in the panel certificates modulo 61. -/
noncomputable def e61x3762 : Entry := ⟨((144,840,-333),(-792,-45,-456),(435,-360,-720)),0,2,15⟩
/-- Rotation entry 3763 in the panel certificates modulo 61. -/
noncomputable def e61x3763 : Entry := ⟨((0,165,900),(549,-720,132),(732,540,-99)),0,2,29⟩
/-- Rotation entry 3764 in the panel certificates modulo 61. -/
noncomputable def e61x3764 : Entry := ⟨((-45,840,-360),(-888,45,216),(216,360,813)),0,2,61⟩
/-- Rotation entry 3765 in the panel certificates modulo 61. -/
noncomputable def e61x3765 : Entry := ⟨((792,435,-144),(45,-360,-840),(-456,720,-333)),0,2,62⟩
/-- Rotation entry 3766 in the panel certificates modulo 61. -/
noncomputable def e61x3766 : Entry := ⟨((-360,720,435),(540,-165,720),(-645,-540,360)),0,0,27⟩
/-- Rotation entry 3767 in the panel certificates modulo 61. -/
noncomputable def e61x3767 : Entry := ⟨((70,-65,910),(494,770,17),(-767,490,94)),1,2,33⟩
/-- Rotation entry 3768 in the panel certificates modulo 61. -/
noncomputable def e61x3768 : Entry := ⟨((-610,305,-610),(545,710,-190),(-410,490,655)),1,0,51⟩
/-- Rotation entry 3769 in the panel certificates modulo 61. -/
noncomputable def e61x3769 : Entry := ⟨((190,785,430),(-335,470,-710),(830,10,-385)),3,0,58⟩
/-- Rotation entry 3770 in the panel certificates modulo 61. -/
noncomputable def e61x3770 : Entry := ⟨((-252,675,564),(864,300,27),(165,-540,720)),0,2,8⟩
/-- Rotation entry 3771 in the panel certificates modulo 61. -/
noncomputable def e61x3771 : Entry := ⟨((648,645,-36),(315,-360,-780),(564,-540,477)),0,2,58⟩
/-- Rotation entry 3772 in the panel certificates modulo 61. -/
noncomputable def e61x3772 : Entry := ⟨((-315,360,780),(-780,-468,-99),(-360,699,-468)),0,5,58⟩
/-- Rotation entry 3773 in the panel certificates modulo 61. -/
noncomputable def e61x3773 : Entry := ⟨((385,82,826),(-830,49,382),(10,910,-95)),1,5,8⟩
/-- Rotation entry 3774 in the panel certificates modulo 61. -/
noncomputable def e61x3774 : Entry := ⟨((-305,-610,610),(-854,122,-305),(-122,671,610)),3,4,0⟩
/-- Rotation entry 3775 in the panel certificates modulo 61. -/
noncomputable def e61x3775 : Entry := ⟨((-888,-45,216),(-216,360,-813),(45,840,360)),0,2,38⟩
/-- Rotation entry 3776 in the panel certificates modulo 61. -/
noncomputable def e61x3776 : Entry := ⟨((-610,655,-190),(-610,-410,545),(-305,-490,-710)),3,0,30⟩
/-- Rotation entry 3777 in the panel certificates modulo 61. -/
noncomputable def e61x3777 : Entry := ⟨((612,645,216),(675,-540,-300),(84,-360,837)),0,2,34⟩
/-- Rotation entry 3778 in the panel certificates modulo 61. -/
noncomputable def e61x3778 : Entry := ⟨((-333,144,840),(-456,-792,-45),(720,-435,360)),0,4,2⟩
/-- Rotation entry 3779 in the panel certificates modulo 61. -/
noncomputable def e61x3779 : Entry := ⟨((-540,645,360),(-477,36,-780),(564,648,-315)),0,4,5⟩
/-- Rotation entry 3780 in the panel certificates modulo 61. -/
noncomputable def e61x3780 : Entry := ⟨((-720,360,435),(-192,-819,360),(-531,-192,-720)),0,4,8⟩
/-- Rotation entry 3781 in the panel certificates modulo 61. -/
noncomputable def e61x3781 : Entry := ⟨((-675,300,-540),(564,-27,-720),(252,864,165)),0,4,33⟩
/-- Rotation entry 3782 in the panel certificates modulo 61. -/
noncomputable def e61x3782 : Entry := ⟨((333,456,-720),(-840,45,-360),(-144,792,435)),0,4,58⟩
/-- Rotation entry 3783 in the panel certificates modulo 61. -/
noncomputable def e61x3783 : Entry := ⟨((-216,813,-360),(45,-360,-840),(888,216,-45)),0,4,62⟩
/-- Rotation entry 3784 in the panel certificates modulo 61. -/
noncomputable def e61x3784 : Entry := ⟨((-770,-65,490),(-310,770,-385),(385,490,670)),1,0,19⟩
/-- Rotation entry 3785 in the panel certificates modulo 61. -/
noncomputable def e61x3785 : Entry := ⟨((610,610,-305),(-122,-305,-854),(-671,610,-122)),1,3,0⟩
/-- Rotation entry 3786 in the panel certificates modulo 61. -/
noncomputable def e61x3786 : Entry := ⟨((0,0,915),(-900,165,0),(165,900,0)),0,0,1⟩
/-- Rotation entry 3787 in the panel certificates modulo 61. -/
noncomputable def e61x3787 : Entry := ⟨((575,290,650),(50,-850,335),(-710,175,550)),1,0,41⟩
/-- Rotation entry 3788 in the panel certificates modulo 61. -/
noncomputable def e61x3788 : Entry := ⟨((290,865,-70),(-785,230,-410),(370,-190,-815)),3,0,41⟩
/-- Rotation entry 3789 in the panel certificates modulo 61. -/
noncomputable def e61x3789 : Entry := ⟨((655,410,490),(-190,-545,710),(-610,610,305)),3,0,56⟩
/-- Rotation entry 3790 in the panel certificates modulo 61. -/
noncomputable def e61x3790 : Entry := ⟨((-360,315,780),(699,-360,468),(468,780,-99)),0,3,61⟩
/-- Rotation entry 3791 in the panel certificates modulo 61. -/
noncomputable def e61x3791 : Entry := ⟨((-874,190,-193),(-230,-865,190),(-143,230,874)),3,3,2⟩
/-- Rotation entry 3792 in the panel certificates modulo 61. -/
noncomputable def e61x3792 : Entry := ⟨((-302,830,-239),(-815,-190,370),(-286,-335,-802)),3,3,62⟩
/-- Rotation entry 3793 in the panel certificates modulo 61. -/
noncomputable def e61x3793 : Entry := ⟨((10,602,-689),(910,65,70),(-95,686,598)),3,5,34⟩
/-- Rotation entry 3794 in the panel certificates modulo 61. -/
noncomputable def e61x3794 : Entry := ⟨((290,463,734),(785,190,-430),(370,-766,337)),3,5,61⟩
/-- Rotation entry 3795 in the panel certificates modulo 61. -/
noncomputable def e61x3795 : Entry := ⟨((132,99,900),(-720,-540,165),(-549,732,0)),0,4,16⟩
/-- Rotation entry 3796 in the panel certificates modulo 61. -/
noncomputable def e61x3796 : Entry := ⟨((-180,-483,756),(-840,-180,-315),(-315,756,408)),0,5,61⟩
/-- Rotation entry 3797 in the panel certificates modulo 61. -/
noncomputable def e61x3797 : Entry := ⟨((10,95,910),(-895,190,-10),(190,890,-95)),3,0,11⟩
/-- Rotation entry 3798 in the panel certificates modulo 61. -/
noncomputable def e61x3798 : Entry := ⟨((-385,310,770),(-490,-770,65),(-670,385,-490)),3,0,26⟩
/-- Rotation entry 3799 in the panel certificates modulo 61. -/
noncomputable def e61x3799 : Entry := ⟨((-158,769,-470),(895,190,10),(106,-458,-785)),1,4,3⟩
/-- Rotation entry 3800 in the panel certificates modulo 61. -/
noncomputable def e61x3800 : Entry := ⟨((70,865,-290),(815,-190,-370),(-410,-230,-785)),1,0,37⟩
/-- Rotation entry 3801 in the panel certificates modulo 61. -/
noncomputable def e61x3801 : Entry := ⟨((-290,865,70),(-785,-230,-410),(370,190,-815)),1,0,54⟩
/-- Rotation entry 3802 in the panel certificates modulo 61. -/
noncomputable def e61x3802 : Entry := ⟨((-45,792,456),(-360,-435,720),(840,-144,333)),0,5,26⟩
/-- Rotation entry 3803 in the panel certificates modulo 61. -/
noncomputable def e61x3803 : Entry := ⟨((360,-780,-315),(-840,-315,-180),(-45,-360,840)),0,0,37⟩
/-- Rotation entry 3804 in the panel certificates modulo 61. -/
noncomputable def e61x3804 : Entry := ⟨((550,-650,-335),(-175,290,-850),(-710,-575,-50)),1,0,2⟩
/-- Rotation entry 3805 in the panel certificates modulo 61. -/
noncomputable def e61x3805 : Entry := ⟨((-650,-575,-290),(-335,-50,850),(550,-710,175)),1,0,35⟩
/-- Rotation entry 3806 in the panel certificates modulo 61. -/
noncomputable def e61x3806 : Entry := ⟨((655,-410,490),(-610,-610,305),(-190,545,710)),1,0,43⟩
/-- Rotation entry 3807 in the panel certificates modulo 61. -/
noncomputable def e61x3807 : Entry := ⟨((-435,-360,720),(-792,45,-456),(144,-840,-333)),0,2,17⟩
/-- Rotation entry 3808 in the panel certificates modulo 61. -/
noncomputable def e61x3808 : Entry := ⟨((360,-435,-720),(-819,-360,-192),(192,-720,531)),0,2,24⟩
/-- Rotation entry 3809 in the panel certificates modulo 61. -/
noncomputable def e61x3809 : Entry := ⟨((-675,-540,300),(-84,-360,-837),(612,-645,216)),0,2,50⟩
/-- Rotation entry 3810 in the panel certificates modulo 61. -/
noncomputable def e61x3810 : Entry := ⟨((780,315,-360),(-99,780,468),(468,-360,699)),0,2,53⟩
/-- Rotation entry 3811 in the panel certificates modulo 61. -/
noncomputable def e61x3811 : Entry := ⟨((315,180,840),(-180,-861,252),(840,-252,-261)),0,5,53⟩
/-- Rotation entry 3812 in the panel certificates modulo 61. -/
noncomputable def e61x3812 : Entry := ⟨((315,-840,180),(-180,-252,-861),(-840,-261,252)),0,5,57⟩
/-- Rotation entry 3813 in the panel certificates modulo 61. -/
noncomputable def e61x3813 : Entry := ⟨((854,305,122),(122,-610,671),(305,-610,-610)),1,2,0⟩
/-- Rotation entry 3814 in the panel certificates modulo 61. -/
noncomputable def e61x3814 : Entry := ⟨((840,-45,-360),(315,-360,780),(-180,-840,-315)),0,0,40⟩
/-- Rotation entry 3815 in the panel certificates modulo 61. -/
noncomputable def e61x3815 : Entry := ⟨((780,-315,360),(-315,180,840),(360,840,-45)),0,0,56⟩
/-- Rotation entry 3816 in the panel certificates modulo 61. -/
noncomputable def e61x3816 : Entry := ⟨((710,50,575),(-550,335,650),(-175,-850,290)),1,0,4⟩
/-- Rotation entry 3817 in the panel certificates modulo 61. -/
noncomputable def e61x3817 : Entry := ⟨((190,-335,-830),(-785,-470,10),(430,-710,385)),1,0,34⟩
/-- Rotation entry 3818 in the panel certificates modulo 61. -/
noncomputable def e61x3818 : Entry := ⟨((785,-290,-370),(-410,-70,-815),(-230,-865,190)),3,0,2⟩
/-- Rotation entry 3819 in the panel certificates modulo 61. -/
noncomputable def e61x3819 : Entry := ⟨((385,-490,670),(310,770,385),(-770,65,490)),3,0,13⟩
/-- Rotation entry 3820 in the panel certificates modulo 61. -/
noncomputable def e61x3820 : Entry := ⟨((850,50,-335),(-290,575,-650),(-175,-710,-550)),3,0,43⟩
/-- Rotation entry 3821 in the panel certificates modulo 61. -/
noncomputable def e61x3821 : Entry := ⟨((-385,-830,-10),(-430,190,785),(710,-335,470)),3,0,53⟩
/-- Rotation entry 3822 in the panel certificates modulo 61. -/
noncomputable def e61x3822 : Entry := ⟨((0,-732,549),(165,540,720),(900,-99,-132)),0,5,4⟩
/-- Rotation entry 3823 in the panel certificates modulo 61. -/
noncomputable def e61x3823 : Entry := ⟨((-540,-732,99),(-720,549,132),(-165,0,-900)),0,5,6⟩
/-- Rotation entry 3824 in the panel certificates modulo 61. -/
noncomputable def e61x3824 : Entry := ⟨((-300,-837,-216),(-540,360,-645),(-675,84,612)),0,5,11⟩
/-- Rotation entry 3825 in the panel certificates modulo 61. -/
noncomputable def e61x3825 : Entry := ⟨((360,-837,84),(-645,-216,612),(540,300,675)),0,5,34⟩
/-- Rotation entry 3826 in the panel certificates modulo 61. -/
noncomputable def e61x3826 : Entry := ⟨((-165,-864,-252),(-720,-27,564),(-540,300,-675)),0,5,50⟩
/-- Rotation entry 3827 in the panel certificates modulo 61. -/
noncomputable def e61x3827 : Entry := ⟨((-180,-861,252),(315,180,840),(-840,252,261)),0,5,53⟩
/-- Rotation entry 3828 in the panel certificates modulo 61. -/
noncomputable def e61x3828 : Entry := ⟨((840,-315,180),(-315,-408,756),(-180,-756,-483)),0,5,62⟩
/-- Rotation entry 3829 in the panel certificates modulo 61. -/
noncomputable def e61x3829 : Entry := ⟨((-575,-710,-50),(346,-335,778),(622,-470,-479)),1,2,13⟩
/-- Rotation entry 3830 in the panel certificates modulo 61. -/
noncomputable def e61x3830 : Entry := ⟨((-298,-850,161),(-865,290,-70),(14,-175,-898)),1,2,53⟩
/-- Rotation entry 3831 in the panel certificates modulo 61. -/
noncomputable def e61x3831 : Entry := ⟨((-385,-310,770),(10,847,346),(830,-154,353)),1,5,24⟩
/-- Rotation entry 3832 in the panel certificates modulo 61. -/
noncomputable def e61x3832 : Entry := ⟨((65,-686,602),(-70,598,689),(-910,-95,-10)),3,5,24⟩
/-- Rotation entry 3833 in the panel certificates modulo 61. -/
noncomputable def e61x3833 : Entry := ⟨((610,305,610),(610,122,-671),(305,-854,122)),3,6,0⟩
/-- Rotation entry 3834 in the panel certificates modulo 61. -/
noncomputable def e61x3834 : Entry := ⟨((435,-720,-360),(720,165,540),(360,540,-645)),0,0,13⟩
/-- Rotation entry 3835 in the panel certificates modulo 61. -/
noncomputable def e61x3835 : Entry := ⟨((-70,-815,410),(-865,190,230),(-290,-370,-785)),3,0,16⟩
/-- Rotation entry 3836 in the panel certificates modulo 61. -/
noncomputable def e61x3836 : Entry := ⟨((490,65,-770),(-385,-770,-310),(670,-490,385)),3,0,21⟩
/-- Rotation entry 3837 in the panel certificates modulo 61. -/
noncomputable def e61x3837 : Entry := ⟨((830,385,-10),(-335,710,-470),(190,-430,-785)),3,0,44⟩
/-- Rotation entry 3838 in the panel certificates modulo 61. -/
noncomputable def e61x3838 : Entry := ⟨((575,-650,290),(-50,335,850),(710,550,-175)),3,0,45⟩
/-- Rotation entry 3839 in the panel certificates modulo 61. -/
noncomputable def e61x3839 : Entry := ⟨((0,-549,732),(900,132,99),(165,-720,-540)),0,6,11⟩
/-- Rotation entry 3840 in the panel certificates modulo 61. -/
noncomputable def e61x3840 : Entry := ⟨((315,-648,564),(-780,36,477),(360,645,540)),0,6,17⟩
/-- Rotation entry 3841 in the panel certificates modulo 61. -/
noncomputable def e61x3841 : Entry := ⟨((840,144,333),(-360,435,720),(-45,-792,456)),0,6,24⟩
/-- Rotation entry 3842 in the panel certificates modulo 61. -/
noncomputable def e61x3842 : Entry := ⟨((-360,-435,-720),(45,-792,456),(840,-144,-333)),0,6,25⟩
/-- Rotation entry 3843 in the panel certificates modulo 61. -/
noncomputable def e61x3843 : Entry := ⟨((675,-252,-564),(-540,165,-720),(300,864,-27)),0,6,27⟩
/-- Rotation entry 3844 in the panel certificates modulo 61. -/
noncomputable def e61x3844 : Entry := ⟨((-540,-300,-675),(-720,27,564),(165,-864,252)),0,6,34⟩
/-- Rotation entry 3845 in the panel certificates modulo 61. -/
noncomputable def e61x3845 : Entry := ⟨((315,-780,-360),(-360,-468,699),(-780,-99,-468)),0,6,41⟩
/-- Rotation entry 3846 in the panel certificates modulo 61. -/
noncomputable def e61x3846 : Entry := ⟨((165,0,-900),(-900,0,-165),(0,-915,0)),0,0,7⟩
/-- Rotation entry 3847 in the panel certificates modulo 61. -/
noncomputable def e61x3847 : Entry := ⟨((-410,-610,-545),(-655,610,-190),(-490,-305,710)),3,0,6⟩
/-- Rotation entry 3848 in the panel certificates modulo 61. -/
noncomputable def e61x3848 : Entry := ⟨((50,-575,710),(-335,650,550),(-850,-290,-175)),3,0,25⟩
/-- Rotation entry 3849 in the panel certificates modulo 61. -/
noncomputable def e61x3849 : Entry := ⟨((850,-175,-290),(-335,-550,-650),(50,-710,575)),3,0,27⟩
/-- Rotation entry 3850 in the panel certificates modulo 61. -/
noncomputable def e61x3850 : Entry := ⟨((-190,-815,-370),(230,-410,785),(865,-70,-290)),3,0,57⟩
/-- Rotation entry 3851 in the panel certificates modulo 61. -/
noncomputable def e61x3851 : Entry := ⟨((435,-720,360),(-720,-531,-192),(-360,192,819)),0,6,14⟩
/-- Rotation entry 3852 in the panel certificates modulo 61. -/
noncomputable def e61x3852 : Entry := ⟨((-315,-780,-360),(-360,468,-699),(780,-99,-468)),0,6,44⟩
/-- Rotation entry 3853 in the panel certificates modulo 61. -/
noncomputable def e61x3853 : Entry := ⟨((-575,50,-710),(290,850,-175),(650,-335,-550)),3,0,17⟩
/-- Rotation entry 3854 in the panel certificates modulo 61. -/
noncomputable def e61x3854 : Entry := ⟨((645,360,-540),(-648,315,-564),(36,-780,-477)),0,2,25⟩
/-- Rotation entry 3855 in the panel certificates modulo 61. -/
noncomputable def e61x3855 : Entry := ⟨((-99,-900,-132),(-732,0,549),(540,-165,720)),0,2,27⟩
/-- Rotation entry 3856 in the panel certificates modulo 61. -/
noncomputable def e61x3856 : Entry := ⟨((675,-540,-300),(612,645,216),(-84,360,-837)),0,2,34⟩
/-- Rotation entry 3857 in the panel certificates modulo 61. -/
noncomputable def e61x3857 : Entry := ⟨((27,-720,-564),(-864,165,-252),(300,540,-675)),0,2,48⟩
/-- Rotation entry 3858 in the panel certificates modulo 61. -/
noncomputable def e61x3858 : Entry := ⟨((-385,-710,-430),(-506,-175,742),(658,-550,319)),3,2,33⟩
/-- Rotation entry 3859 in the panel certificates modulo 61. -/
noncomputable def e61x3859 : Entry := ⟨((770,385,-310),(65,490,770),(490,-670,385)),3,0,5⟩
/-- Rotation entry 3860 in the panel certificates modulo 61. -/
noncomputable def e61x3860 : Entry := ⟨((840,-315,-180),(360,780,315),(-45,360,-840)),0,0,36⟩
/-- Rotation entry 3861 in the panel certificates modulo 61. -/
noncomputable def e61x3861 : Entry := ⟨((910,-70,-65),(-65,-910,70),(-70,-65,-910)),3,0,48⟩
/-- Rotation entry 3862 in the panel certificates modulo 61. -/
noncomputable def e61x3862 : Entry := ⟨((305,-710,-490),(610,545,-410),(-610,190,-655)),3,0,29⟩
/-- Rotation entry 3863 in the panel certificates modulo 61. -/
noncomputable def e61x3863 : Entry := ⟨((333,-840,144),(720,360,435),(456,45,-792)),0,2,5⟩
/-- Rotation entry 3864 in the panel certificates modulo 61. -/
noncomputable def e61x3864 : Entry := ⟨((-468,-780,-99),(360,-315,780),(-699,360,468)),0,2,35⟩
/-- Rotation entry 3865 in the panel certificates modulo 61. -/
noncomputable def e61x3865 : Entry := ⟨((-180,315,-840),(252,840,261),(861,-180,-252)),0,2,41⟩
/-- Rotation entry 3866 in the panel certificates modulo 61. -/
noncomputable def e61x3866 : Entry := ⟨((840,-360,45),(-333,-720,456),(-144,-435,-792)),0,2,44⟩
/-- Rotation entry 3867 in the panel certificates modulo 61. -/
noncomputable def e61x3867 : Entry := ⟨((239,-830,302),(-370,190,815),(-802,-335,-286)),3,2,41⟩
/-- Rotation entry 3868 in the panel certificates modulo 61. -/
noncomputable def e61x3868 : Entry := ⟨((610,-610,305),(305,610,610),(610,305,-610)),4,0,0⟩
/-- Rotation entry 3869 in the panel certificates modulo 61. -/
noncomputable def e61x3869 : Entry := ⟨((-531,-720,192),(720,-435,360),(192,-360,-819)),0,2,2⟩
/-- Rotation entry 3870 in the panel certificates modulo 61. -/
noncomputable def e61x3870 : Entry := ⟨((575,-710,50),(-290,-175,850),(-650,-550,-335)),3,0,19⟩
/-- Rotation entry 3871 in the panel certificates modulo 61. -/
noncomputable def e61x3871 : Entry := ⟨((710,-470,335),(430,785,190),(385,-10,-830)),3,0,39⟩
/-- Rotation entry 3872 in the panel certificates modulo 61. -/
noncomputable def e61x3872 : Entry := ⟨((-65,-910,70),(-70,-65,-910),(-910,70,65)),3,0,48⟩
/-- Rotation entry 3873 in the panel certificates modulo 61. -/
noncomputable def e61x3873 : Entry := ⟨((840,180,-315),(180,483,756),(315,-756,408)),0,6,35⟩
/-- Rotation entry 3874 in the panel certificates modulo 61. -/
noncomputable def e61x3874 : Entry := ⟨((370,-290,-785),(-815,70,-410),(190,865,-230)),1,0,25⟩
/-- Rotation entry 3875 in the panel certificates modulo 61. -/
noncomputable def e61x3875 : Entry := ⟨((815,-190,-370),(70,865,-290),(410,230,785)),1,0,37⟩
/-- Rotation entry 3876 in the panel certificates modulo 61. -/
noncomputable def e61x3876 : Entry := ⟨((50,-850,335),(575,290,650),(710,-175,-550)),1,0,41⟩
/-- Rotation entry 3877 in the panel certificates modulo 61. -/
noncomputable def e61x3877 : Entry := ⟨((-435,-360,720),(792,-45,456),(144,-840,-333)),0,2,17⟩
/-- Rotation entry 3878 in the panel certificates modulo 61. -/
noncomputable def e61x3878 : Entry := ⟨((-780,-99,-468),(-360,-468,699),(315,-780,-360)),0,6,41⟩
/-- Rotation entry 3879 in the panel certificates modulo 61. -/
noncomputable def e61x3879 : Entry := ⟨((645,-216,-612),(360,837,84),(-540,300,-675)),0,6,50⟩
/-- Rotation entry 3880 in the panel certificates modulo 61. -/
noncomputable def e61x3880 : Entry := ⟨((-720,-333,-456),(435,144,-792),(360,-840,45)),0,6,53⟩
/-- Rotation entry 3881 in the panel certificates modulo 61. -/
noncomputable def e61x3881 : Entry := ⟨((540,-477,-564),(645,-36,648),(360,780,-315)),0,6,62⟩
/-- Rotation entry 3882 in the panel certificates modulo 61. -/
noncomputable def e61x3882 : Entry := ⟨((65,-910,-70),(910,70,-65),(70,-65,910)),1,0,33⟩
/-- Rotation entry 3883 in the panel certificates modulo 61. -/
noncomputable def e61x3883 : Entry := ⟨((385,-830,10),(430,190,-785),(710,335,470)),1,0,42⟩
/-- Rotation entry 3884 in the panel certificates modulo 61. -/
noncomputable def e61x3884 : Entry := ⟨((850,-335,-50),(290,650,575),(175,550,-710)),1,0,39⟩
/-- Rotation entry 3885 in the panel certificates modulo 61. -/
noncomputable def e61x3885 : Entry := ⟨((-470,-710,-335),(-785,430,190),(10,385,-830)),1,0,59⟩
/-- Rotation entry 3886 in the panel certificates modulo 61. -/
noncomputable def e61x3886 : Entry := ⟨((549,-720,132),(0,165,900),(-732,-540,99)),0,2,29⟩
/-- Rotation entry 3887 in the panel certificates modulo 61. -/
noncomputable def e61x3887 : Entry := ⟨((-84,-360,-837),(675,540,-300),(-612,645,-216)),0,2,50⟩
/-- Rotation entry 3888 in the panel certificates modulo 61. -/
noncomputable def e61x3888 : Entry := ⟨((-675,-612,84),(-540,645,360),(-300,216,-837)),0,5,5⟩
/-- Rotation entry 3889 in the panel certificates modulo 61. -/
noncomputable def e61x3889 : Entry := ⟨((300,-864,-27),(-675,-252,564),(-540,-165,-720)),0,5,21⟩
/-- Rotation entry 3890 in the panel certificates modulo 61. -/
noncomputable def e61x3890 : Entry := ⟨((540,-720,165),(-300,-27,864),(675,564,252)),0,5,25⟩
/-- Rotation entry 3891 in the panel certificates modulo 61. -/
noncomputable def e61x3891 : Entry := ⟨((-315,-180,-840),(-840,252,261),(-180,-861,252)),0,5,53⟩
/-- Rotation entry 3892 in the panel certificates modulo 61. -/
noncomputable def e61x3892 : Entry := ⟨((900,-99,132),(165,540,-720),(0,-732,-549)),0,6,5⟩
/-- Rotation entry 3893 in the panel certificates modulo 61. -/
noncomputable def e61x3893 : Entry := ⟨((-435,-720,360),(360,192,819),(720,-531,-192)),0,6,19⟩
/-- Rotation entry 3894 in the panel certificates modulo 61. -/
noncomputable def e61x3894 : Entry := ⟨((-360,-720,435),(-840,333,-144),(45,456,792)),0,6,21⟩
/-- Rotation entry 3895 in the panel certificates modulo 61. -/
noncomputable def e61x3895 : Entry := ⟨((-360,-435,-720),(-840,144,333),(-45,792,-456)),0,6,25⟩
/-- Rotation entry 3896 in the panel certificates modulo 61. -/
noncomputable def e61x3896 : Entry := ⟨((0,-408,819),(-915,0,0),(0,-819,-408)),0,6,29⟩
/-- Rotation entry 3897 in the panel certificates modulo 61. -/
noncomputable def e61x3897 : Entry := ⟨((180,-756,483),(-315,408,756),(840,315,180)),0,6,37⟩
/-- Rotation entry 3898 in the panel certificates modulo 61. -/
noncomputable def e61x3898 : Entry := ⟨((17,-910,-94),(-494,70,-767),(-770,-65,490)),1,2,19⟩
/-- Rotation entry 3899 in the panel certificates modulo 61. -/
noncomputable def e61x3899 : Entry := ⟨((-193,-190,-874),(190,865,-230),(-874,230,143)),1,2,25⟩
/-- Rotation entry 3900 in the panel certificates modulo 61. -/
noncomputable def e61x3900 : Entry := ⟨((-95,-554,-722),(-190,722,-529),(-890,-95,190)),1,5,17⟩
/-- Rotation entry 3901 in the panel certificates modulo 61. -/
noncomputable def e61x3901 : Entry := ⟨((305,-34,-862),(610,655,190),(610,-638,241)),1,5,29⟩
/-- Rotation entry 3902 in the panel certificates modulo 61. -/
noncomputable def e61x3902 : Entry := ⟨((-655,-622,146),(190,10,895),(610,-671,-122)),1,6,17⟩
/-- Rotation entry 3903 in the panel certificates modulo 61. -/
noncomputable def e61x3903 : Entry := ⟨((785,-190,-430),(-10,830,-385),(-470,-335,-710)),1,0,38⟩
/-- Rotation entry 3904 in the panel certificates modulo 61. -/
noncomputable def e61x3904 : Entry := ⟨((95,-910,-10),(890,95,-190),(-190,-10,-895)),1,0,17⟩
/-- Rotation entry 3905 in the panel certificates modulo 61. -/
noncomputable def e61x3905 : Entry := ⟨((360,-540,-645),(-837,-300,-216),(84,-675,612)),0,2,19⟩
/-- Rotation entry 3906 in the panel certificates modulo 61. -/
noncomputable def e61x3906 : Entry := ⟨((-610,-610,305),(-610,305,-610),(-305,610,610)),1,0,0⟩
/-- Rotation entry 3907 in the panel certificates modulo 61. -/
noncomputable def e61x3907 : Entry := ⟨((-815,70,-410),(370,-290,-785),(-190,-865,230)),1,0,25⟩
/-- Rotation entry 3908 in the panel certificates modulo 61. -/
noncomputable def e61x3908 : Entry := ⟨((305,-610,-610),(490,655,-410),(710,-190,545)),1,0,36⟩
/-- Rotation entry 3909 in the panel certificates modulo 61. -/
noncomputable def e61x3909 : Entry := ⟨((850,-335,-50),(290,650,575),(-175,-550,710)),1,0,39⟩
/-- Rotation entry 3910 in the panel certificates modulo 61. -/
noncomputable def e61x3910 : Entry := ⟨((-645,-36,-648),(-360,780,315),(-540,-477,564)),0,5,37⟩
/-- Rotation entry 3911 in the panel certificates modulo 61. -/
noncomputable def e61x3911 : Entry := ⟨((-815,70,-410),(-370,290,785),(-190,-865,230)),1,0,25⟩
/-- Rotation entry 3912 in the panel certificates modulo 61. -/
noncomputable def e61x3912 : Entry := ⟨((-315,-360,-780),(360,699,-468),(780,-468,-99)),0,5,51⟩
/-- Rotation entry 3913 in the panel certificates modulo 61. -/
noncomputable def e61x3913 : Entry := ⟨((-575,-50,-710),(650,335,-550),(290,-850,-175)),1,0,15⟩
/-- Rotation entry 3914 in the panel certificates modulo 61. -/
noncomputable def e61x3914 : Entry := ⟨((0,-732,549),(-165,540,720),(900,99,132)),0,5,9⟩
/-- Rotation entry 3915 in the panel certificates modulo 61. -/
noncomputable def e61x3915 : Entry := ⟨((315,-756,-408),(180,483,-756),(840,180,315)),0,5,61⟩
/-- Rotation entry 3916 in the panel certificates modulo 61. -/
noncomputable def e61x3916 : Entry := ⟨((-230,-410,-785),(-865,-70,290),(-190,815,-370)),1,0,46⟩
/-- Rotation entry 3917 in the panel certificates modulo 61. -/
noncomputable def e61x3917 : Entry := ⟨((-10,-910,-95),(-895,-10,190),(190,-95,890)),2,0,9⟩
/-- Rotation entry 3918 in the panel certificates modulo 61. -/
noncomputable def e61x3918 : Entry := ⟨((10,190,-895),(910,-95,-10),(-95,-890,-190)),2,0,25⟩
/-- Rotation entry 3919 in the panel certificates modulo 61. -/
noncomputable def e61x3919 : Entry := ⟨((95,-190,-890),(-910,-10,-95),(-10,-895,190)),2,0,27⟩
/-- Rotation entry 3920 in the panel certificates modulo 61. -/
noncomputable def e61x3920 : Entry := ⟨((-290,-575,650),(-175,710,550),(-850,50,-335)),2,0,42⟩
/-- Rotation entry 3921 in the panel certificates modulo 61. -/
noncomputable def e61x3921 : Entry := ⟨((-710,-470,335),(-385,-10,-830),(430,-785,-190)),2,0,46⟩
/-- Rotation entry 3922 in the panel certificates modulo 61. -/
noncomputable def e61x3922 : Entry := ⟨((-468,-360,-699),(99,780,-468),(-780,315,360)),0,2,42⟩
/-- Rotation entry 3923 in the panel certificates modulo 61. -/
noncomputable def e61x3923 : Entry := ⟨((45,-840,360),(216,360,813),(888,-45,-216)),0,2,61⟩
/-- Rotation entry 3924 in the panel certificates modulo 61. -/
noncomputable def e61x3924 : Entry := ⟨((-671,-610,122),(-610,610,-305),(122,-305,-854)),4,2,0⟩
/-- Rotation entry 3925 in the panel certificates modulo 61. -/
noncomputable def e61x3925 : Entry := ⟨((65,-490,-770),(490,670,-385),(770,-385,310)),2,0,8⟩
/-- Rotation entry 3926 in the panel certificates modulo 61. -/
noncomputable def e61x3926 : Entry := ⟨((290,-865,70),(785,230,-410),(370,190,815)),2,0,44⟩
/-- Rotation entry 3927 in the panel certificates modulo 61. -/
noncomputable def e61x3927 : Entry := ⟨((-545,-710,-190),(-610,305,610),(-410,490,-655)),2,0,45⟩
/-- Rotation entry 3928 in the panel certificates modulo 61. -/
noncomputable def e61x3928 : Entry := ⟨((0,-549,-732),(165,720,-540),(-900,132,-99)),0,5,3⟩
/-- Rotation entry 3929 in the panel certificates modulo 61. -/
noncomputable def e61x3929 : Entry := ⟨((-360,315,-780),(645,648,-36),(540,-564,-477)),0,5,35⟩
/-- Rotation entry 3930 in the panel certificates modulo 61. -/
noncomputable def e61x3930 : Entry := ⟨((-360,-840,-45),(-720,333,-456),(435,-144,-792)),0,5,42⟩
/-- Rotation entry 3931 in the panel certificates modulo 61. -/
noncomputable def e61x3931 : Entry := ⟨((290,-370,-785),(-575,538,-466),(-650,-641,62)),2,5,17⟩
/-- Rotation entry 3932 in the panel certificates modulo 61. -/
noncomputable def e61x3932 : Entry := ⟨((-550,-319,658),(710,-430,385),(-175,-742,-506)),2,5,48⟩
/-- Rotation entry 3933 in the panel certificates modulo 61. -/
noncomputable def e61x3933 : Entry := ⟨((-850,50,-335),(-175,710,550),(-290,-575,650)),2,0,42⟩
/-- Rotation entry 3934 in the panel certificates modulo 61. -/
noncomputable def e61x3934 : Entry := ⟨((-645,-612,-216),(-540,675,-300),(-360,84,837)),0,5,32⟩
/-- Rotation entry 3935 in the panel certificates modulo 61. -/
noncomputable def e61x3935 : Entry := ⟨((-540,-300,-675),(-645,-216,612),(-360,837,-84)),0,5,34⟩
/-- Rotation entry 3936 in the panel certificates modulo 61. -/
noncomputable def e61x3936 : Entry := ⟨((-545,610,-410),(710,305,-490),(-190,-610,-655)),1,0,7⟩
/-- Rotation entry 3937 in the panel certificates modulo 61. -/
noncomputable def e61x3937 : Entry := ⟨((410,161,-802),(-655,602,-214),(-490,-670,-385)),1,5,9⟩
/-- Rotation entry 3938 in the panel certificates modulo 61. -/
noncomputable def e61x3938 : Entry := ⟨((-770,-65,-490),(-385,-490,670),(310,-770,-385)),2,0,20⟩
/-- Rotation entry 3939 in the panel certificates modulo 61. -/
noncomputable def e61x3939 : Entry := ⟨((132,-549,-720),(900,0,165),(99,732,-540)),0,1,7⟩
/-- Rotation entry 3940 in the panel certificates modulo 61. -/
noncomputable def e61x3940 : Entry := ⟨((-132,-549,720),(99,-732,-540),(-900,0,-165)),0,4,7⟩
/-- Rotation entry 3941 in the panel certificates modulo 61. -/
noncomputable def e61x3941 : Entry := ⟨((-861,252,-180),(180,840,315),(-252,-261,840)),0,1,40⟩
/-- Rotation entry 3942 in the panel certificates modulo 61. -/
noncomputable def e61x3942 : Entry := ⟨((252,-864,165),(675,300,540),(564,27,-720)),0,1,48⟩
/-- Rotation entry 3943 in the panel certificates modulo 61. -/
noncomputable def e61x3943 : Entry := ⟨((-710,-50,575),(175,850,290),(-550,335,-650)),2,0,5⟩
/-- Rotation entry 3944 in the panel certificates modulo 61. -/
noncomputable def e61x3944 : Entry := ⟨((386,-598,-575),(-598,239,-650),(-575,-650,290)),2,4,40⟩
/-- Rotation entry 3945 in the panel certificates modulo 61. -/
noncomputable def e61x3945 : Entry := ⟨((-230,-410,785),(-865,-70,-290),(190,-815,-370)),2,0,52⟩
/-- Rotation entry 3946 in the panel certificates modulo 61. -/
noncomputable def e61x3946 : Entry := ⟨((132,-549,720),(-99,-732,-540),(-900,0,165)),0,1,6⟩
/-- Rotation entry 3947 in the panel certificates modulo 61. -/
noncomputable def e61x3947 : Entry := ⟨((-192,-531,720),(819,192,360),(-360,720,435)),0,1,27⟩
/-- Rotation entry 3948 in the panel certificates modulo 61. -/
noncomputable def e61x3948 : Entry := ⟨((-699,-468,-360),(-360,780,-315),(-468,99,780)),0,4,59⟩
/-- Rotation entry 3949 in the panel certificates modulo 61. -/
noncomputable def e61x3949 : Entry := ⟨((-645,-360,540),(-540,720,-165),(360,435,720)),0,0,25⟩
/-- Rotation entry 3950 in the panel certificates modulo 61. -/
noncomputable def e61x3950 : Entry := ⟨((-10,470,785),(-385,710,-430),(830,335,-190)),1,0,48⟩
/-- Rotation entry 3951 in the panel certificates modulo 61. -/
noncomputable def e61x3951 : Entry := ⟨((785,-10,470),(-430,-385,710),(190,-830,-335)),1,0,49⟩
/-- Rotation entry 3952 in the panel certificates modulo 61. -/
noncomputable def e61x3952 : Entry := ⟨((-190,230,865),(-370,785,-290),(815,410,70)),2,0,21⟩
/-- Rotation entry 3953 in the panel certificates modulo 61. -/
noncomputable def e61x3953 : Entry := ⟨((850,175,290),(-50,-710,575),(-335,550,650)),2,0,22⟩
/-- Rotation entry 3954 in the panel certificates modulo 61. -/
noncomputable def e61x3954 : Entry := ⟨((65,-70,910),(-70,-910,-65),(-910,65,70)),2,0,31⟩
/-- Rotation entry 3955 in the panel certificates modulo 61. -/
noncomputable def e61x3955 : Entry := ⟨((785,470,10),(430,-710,-385),(190,-335,830)),2,0,47⟩
/-- Rotation entry 3956 in the panel certificates modulo 61. -/
noncomputable def e61x3956 : Entry := ⟨((-65,910,-70),(910,70,65),(-70,65,910)),2,0,49⟩
/-- Rotation entry 3957 in the panel certificates modulo 61. -/
noncomputable def e61x3957 : Entry := ⟨((165,540,720),(-864,300,-27),(-252,-675,564)),0,2,4⟩
/-- Rotation entry 3958 in the panel certificates modulo 61. -/
noncomputable def e61x3958 : Entry := ⟨((720,360,435),(333,-840,144),(-456,-45,792)),0,2,5⟩
/-- Rotation entry 3959 in the panel certificates modulo 61. -/
noncomputable def e61x3959 : Entry := ⟨((645,540,360),(612,-675,-84),(-216,-300,837)),0,2,28⟩
/-- Rotation entry 3960 in the panel certificates modulo 61. -/
noncomputable def e61x3960 : Entry := ⟨((-675,-252,564),(300,-864,-27),(540,165,720)),0,5,21⟩
/-- Rotation entry 3961 in the panel certificates modulo 61. -/
noncomputable def e61x3961 : Entry := ⟨((479,710,322),(770,-490,-65),(122,305,-854)),2,2,15⟩
/-- Rotation entry 3962 in the panel certificates modulo 61. -/
noncomputable def e61x3962 : Entry := ⟨((710,479,322),(-490,770,-65),(305,122,-854)),2,5,23⟩
/-- Rotation entry 3963 in the panel certificates modulo 61. -/
noncomputable def e61x3963 : Entry := ⟨((305,610,-610),(-610,-305,-610),(610,-610,-305)),3,0,0⟩
/-- Rotation entry 3964 in the panel certificates modulo 61. -/
noncomputable def e61x3964 : Entry := ⟨((720,-360,-435),(165,-540,720),(540,645,360)),0,0,8⟩
/-- Rotation entry 3965 in the panel certificates modulo 61. -/
noncomputable def e61x3965 : Entry := ⟨((840,-180,-315),(360,315,780),(45,840,-360)),0,0,60⟩
/-- Rotation entry 3966 in the panel certificates modulo 61. -/
noncomputable def e61x3966 : Entry := ⟨((490,-710,305),(-655,-190,610),(-410,-545,-610)),2,0,1⟩
/-- Rotation entry 3967 in the panel certificates modulo 61. -/
noncomputable def e61x3967 : Entry := ⟨((-290,-785,-370),(865,-230,-190),(-70,410,-815)),2,0,19⟩
/-- Rotation entry 3968 in the panel certificates modulo 61. -/
noncomputable def e61x3968 : Entry := ⟨((10,190,-895),(910,-95,-10),(95,890,190)),2,0,25⟩
/-- Rotation entry 3969 in the panel certificates modulo 61. -/
noncomputable def e61x3969 : Entry := ⟨((0,549,-732),(900,-132,-99),(-165,-720,-540)),0,6,2⟩
/-- Rotation entry 3970 in the panel certificates modulo 61. -/
noncomputable def e61x3970 : Entry := ⟨((165,-252,-864),(720,564,-27),(540,-675,300)),0,6,32⟩
/-- Rotation entry 3971 in the panel certificates modulo 61. -/
noncomputable def e61x3971 : Entry := ⟨((-310,-385,-770),(-385,-670,490),(770,-490,-65)),2,0,15⟩
/-- Rotation entry 3972 in the panel certificates modulo 61. -/
noncomputable def e61x3972 : Entry := ⟨((335,470,-710),(830,-10,385),(-190,785,430)),2,0,51⟩
/-- Rotation entry 3973 in the panel certificates modulo 61. -/
noncomputable def e61x3973 : Entry := ⟨((-70,-865,-290),(-410,-230,785),(815,-190,370)),2,0,59⟩
/-- Rotation entry 3974 in the panel certificates modulo 61. -/
noncomputable def e61x3974 : Entry := ⟨((-550,-335,-650),(-175,850,-290),(710,-50,-575)),4,0,9⟩
/-- Rotation entry 3975 in the panel certificates modulo 61. -/
noncomputable def e61x3975 : Entry := ⟨((895,-190,-10),(190,890,95),(10,95,-910)),4,0,10⟩
/-- Rotation entry 3976 in the panel certificates modulo 61. -/
noncomputable def e61x3976 : Entry := ⟨((655,-190,-610),(490,710,305),(-410,545,-610)),4,0,12⟩
/-- Rotation entry 3977 in the panel certificates modulo 61. -/
noncomputable def e61x3977 : Entry := ⟨((670,-385,-490),(385,-310,770),(490,770,65)),4,0,25⟩
/-- Rotation entry 3978 in the panel certificates modulo 61. -/
noncomputable def e61x3978 : Entry := ⟨((815,-410,70),(-370,-785,-290),(190,230,-865)),4,0,27⟩
/-- Rotation entry 3979 in the panel certificates modulo 61. -/
noncomputable def e61x3979 : Entry := ⟨((-190,-335,-830),(430,710,-385),(-785,470,-10)),4,0,31⟩
/-- Rotation entry 3980 in the panel certificates modulo 61. -/
noncomputable def e61x3980 : Entry := ⟨((-385,430,-710),(830,190,-335),(-10,-785,-470)),4,0,34⟩
/-- Rotation entry 3981 in the panel certificates modulo 61. -/
noncomputable def e61x3981 : Entry := ⟨((-290,-70,-865),(370,815,-190),(-785,410,230)),4,0,45⟩
/-- Rotation entry 3982 in the panel certificates modulo 61. -/
noncomputable def e61x3982 : Entry := ⟨((-710,-550,-175),(50,-335,850),(575,-650,-290)),4,0,51⟩
/-- Rotation entry 3983 in the panel certificates modulo 61. -/
noncomputable def e61x3983 : Entry := ⟨((-305,-610,-610),(-490,-410,655),(-710,545,-190)),4,0,61⟩
/-- Rotation entry 3984 in the panel certificates modulo 61. -/
noncomputable def e61x3984 : Entry := ⟨((-540,99,-732),(165,900,0),(-720,132,549)),0,6,1⟩
/-- Rotation entry 3985 in the panel certificates modulo 61. -/
noncomputable def e61x3985 : Entry := ⟨((435,-360,-720),(360,819,-192),(-720,192,-531)),0,6,15⟩
/-- Rotation entry 3986 in the panel certificates modulo 61. -/
noncomputable def e61x3986 : Entry := ⟨((675,-564,252),(540,720,165),(300,-27,-864)),0,6,23⟩
/-- Rotation entry 3987 in the panel certificates modulo 61. -/
noncomputable def e61x3987 : Entry := ⟨((435,-792,-144),(360,45,840),(-720,-456,333)),0,6,52⟩
/-- Rotation entry 3988 in the panel certificates modulo 61. -/
noncomputable def e61x3988 : Entry := ⟨((190,-895,-10),(95,10,910),(-890,-190,95)),4,0,19⟩
/-- Rotation entry 3989 in the panel certificates modulo 61. -/
noncomputable def e61x3989 : Entry := ⟨((-370,-815,190),(-785,410,230),(-290,-70,-865)),4,0,45⟩
/-- Rotation entry 3990 in the panel certificates modulo 61. -/
noncomputable def e61x3990 : Entry := ⟨((360,-780,315),(-645,-36,648),(-540,-477,-564)),0,6,59⟩
/-- Rotation entry 3991 in the panel certificates modulo 61. -/
noncomputable def e61x3991 : Entry := ⟨((50,-913,34),(335,50,850),(850,34,-337)),2,6,61⟩
/-- Rotation entry 3992 in the panel certificates modulo 61. -/
noncomputable def e61x3992 : Entry := ⟨((-610,-671,-122),(-305,122,854),(610,-610,305)),4,6,0⟩
/-- Rotation entry 3993 in the panel certificates modulo 61. -/
noncomputable def e61x3993 : Entry := ⟨((900,-99,132),(-165,-540,720),(0,-732,-549)),0,6,5⟩
/-- Rotation entry 3994 in the panel certificates modulo 61. -/
noncomputable def e61x3994 : Entry := ⟨((545,-190,-710),(610,610,305),(410,-655,490)),2,0,54⟩
/-- Rotation entry 3995 in the panel certificates modulo 61. -/
noncomputable def e61x3995 : Entry := ⟨((710,335,-470),(385,-830,-10),(-430,-190,-785)),2,0,56⟩
/-- Rotation entry 3996 in the panel certificates modulo 61. -/
noncomputable def e61x3996 : Entry := ⟨((0,408,-819),(-915,0,0),(0,-819,-408)),0,6,29⟩
/-- Rotation entry 3997 in the panel certificates modulo 61. -/
noncomputable def e61x3997 : Entry := ⟨((540,-675,-300),(645,612,-216),(360,-84,837)),0,6,48⟩
/-- Rotation entry 3998 in the panel certificates modulo 61. -/
noncomputable def e61x3998 : Entry := ⟨((-10,-895,190),(-910,-10,-95),(95,-190,-890)),2,0,27⟩
/-- Rotation entry 3999 in the panel certificates modulo 61. -/
noncomputable def e61x3999 : Entry := ⟨((190,193,-874),(865,190,230),(-230,874,143)),2,6,17⟩
/-- Rotation entry 4000 in the panel certificates modulo 61. -/
noncomputable def e61x4000 : Entry := ⟨((-305,-854,122),(-610,305,610),(610,-122,671)),2,6,0⟩
/-- Rotation entry 4001 in the panel certificates modulo 61. -/
noncomputable def e61x4001 : Entry := ⟨((360,435,-720),(540,-720,-165),(645,360,540)),0,0,26⟩
/-- Rotation entry 4002 in the panel certificates modulo 61. -/
noncomputable def e61x4002 : Entry := ⟨((-360,720,-435),(-540,165,720),(645,540,360)),0,0,28⟩
/-- Rotation entry 4003 in the panel certificates modulo 61. -/
noncomputable def e61x4003 : Entry := ⟨((-785,-290,-370),(-230,865,-190),(410,-70,-815)),2,0,11⟩
/-- Rotation entry 4004 in the panel certificates modulo 61. -/
noncomputable def e61x4004 : Entry := ⟨((-710,490,305),(-190,-655,610),(-545,-410,-610)),2,0,12⟩
/-- Rotation entry 4005 in the panel certificates modulo 61. -/
noncomputable def e61x4005 : Entry := ⟨((549,0,-732),(-132,900,-99),(-720,-165,-540)),0,3,13⟩
/-- Rotation entry 4006 in the panel certificates modulo 61. -/
noncomputable def e61x4006 : Entry := ⟨((-675,540,300),(564,720,-27),(-252,165,-864)),0,3,34⟩
/-- Rotation entry 4007 in the panel certificates modulo 61. -/
noncomputable def e61x4007 : Entry := ⟨((-410,-545,-610),(655,190,-610),(-490,710,-305)),2,0,1⟩
/-- Rotation entry 4008 in the panel certificates modulo 61. -/
noncomputable def e61x4008 : Entry := ⟨((-865,-70,-290),(-230,-410,785),(-190,815,370)),2,0,52⟩
/-- Rotation entry 4009 in the panel certificates modulo 61. -/
noncomputable def e61x4009 : Entry := ⟨((545,-410,-610),(710,490,305),(-190,655,-610)),3,0,1⟩
/-- Rotation entry 4010 in the panel certificates modulo 61. -/
noncomputable def e61x4010 : Entry := ⟨((-410,815,70),(-785,-370,-290),(230,190,-865)),3,0,9⟩
/-- Rotation entry 4011 in the panel certificates modulo 61. -/
noncomputable def e61x4011 : Entry := ⟨((-385,670,-490),(-310,385,770),(770,490,65)),3,0,18⟩
/-- Rotation entry 4012 in the panel certificates modulo 61. -/
noncomputable def e61x4012 : Entry := ⟨((-335,-550,-650),(850,-175,-290),(-50,710,-575)),3,0,27⟩
/-- Rotation entry 4013 in the panel certificates modulo 61. -/
noncomputable def e61x4013 : Entry := ⟨((-610,-305,-610),(-410,-490,655),(545,-710,-190)),3,0,40⟩
/-- Rotation entry 4014 in the panel certificates modulo 61. -/
noncomputable def e61x4014 : Entry := ⟨((305,610,-610),(710,190,545),(-490,655,410)),3,0,59⟩
/-- Rotation entry 4015 in the panel certificates modulo 61. -/
noncomputable def e61x4015 : Entry := ⟨((99,-540,-732),(900,165,0),(132,-720,549)),0,3,12⟩
/-- Rotation entry 4016 in the panel certificates modulo 61. -/
noncomputable def e61x4016 : Entry := ⟨((-564,675,252),(720,540,165),(-27,300,-864)),0,3,15⟩
/-- Rotation entry 4017 in the panel certificates modulo 61. -/
noncomputable def e61x4017 : Entry := ⟨((-315,360,-780),(564,-540,-477),(648,645,36)),0,3,40⟩
/-- Rotation entry 4018 in the panel certificates modulo 61. -/
noncomputable def e61x4018 : Entry := ⟨((-792,435,-144),(45,360,840),(-456,-720,333)),0,3,59⟩
/-- Rotation entry 4019 in the panel certificates modulo 61. -/
noncomputable def e61x4019 : Entry := ⟨((-815,-370,190),(410,-785,230),(-70,-290,-865)),3,0,38⟩
/-- Rotation entry 4020 in the panel certificates modulo 61. -/
noncomputable def e61x4020 : Entry := ⟨((-913,50,34),(50,335,850),(34,850,-337)),2,3,40⟩
/-- Rotation entry 4021 in the panel certificates modulo 61. -/
noncomputable def e61x4021 : Entry := ⟨((-895,190,-10),(10,95,910),(-190,-890,95)),3,0,11⟩
/-- Rotation entry 4022 in the panel certificates modulo 61. -/
noncomputable def e61x4022 : Entry := ⟨((430,-385,-710),(190,830,-335),(-785,-10,-470)),3,0,32⟩
/-- Rotation entry 4023 in the panel certificates modulo 61. -/
noncomputable def e61x4023 : Entry := ⟨((410,-70,-815),(230,-865,190),(785,290,370)),2,0,11⟩
/-- Rotation entry 4024 in the panel certificates modulo 61. -/
noncomputable def e61x4024 : Entry := ⟨((335,710,-470),(-830,385,-10),(-190,-430,-785)),2,0,41⟩
/-- Rotation entry 4025 in the panel certificates modulo 61. -/
noncomputable def e61x4025 : Entry := ⟨((-190,545,-710),(610,610,305),(-655,410,490)),2,0,53⟩
/-- Rotation entry 4026 in the panel certificates modulo 61. -/
noncomputable def e61x4026 : Entry := ⟨((408,0,-819),(0,-915,0),(-819,0,-408)),0,3,6⟩
/-- Rotation entry 4027 in the panel certificates modulo 61. -/
noncomputable def e61x4027 : Entry := ⟨((-675,540,-300),(612,645,-216),(-84,360,837)),0,3,47⟩
/-- Rotation entry 4028 in the panel certificates modulo 61. -/
noncomputable def e61x4028 : Entry := ⟨((430,-710,-385),(785,470,10),(-190,335,-830)),2,0,47⟩
/-- Rotation entry 4029 in the panel certificates modulo 61. -/
noncomputable def e61x4029 : Entry := ⟨((193,190,-874),(190,865,230),(874,-230,143)),2,3,26⟩
/-- Rotation entry 4030 in the panel certificates modulo 61. -/
noncomputable def e61x4030 : Entry := ⟨((-70,815,-410),(-290,370,785),(-865,-190,-230)),2,0,17⟩
/-- Rotation entry 4031 in the panel certificates modulo 61. -/
noncomputable def e61x4031 : Entry := ⟨((165,-900,0),(720,132,549),(540,99,-732)),0,6,12⟩
/-- Rotation entry 4032 in the panel certificates modulo 61. -/
noncomputable def e61x4032 : Entry := ⟨((-540,165,-720),(-675,252,564),(-300,-864,27)),0,6,27⟩
/-- Rotation entry 4033 in the panel certificates modulo 61. -/
noncomputable def e61x4033 : Entry := ⟨((430,623,-514),(-710,14,-577),(385,-670,-490)),4,6,17⟩
/-- Rotation entry 4034 in the panel certificates modulo 61. -/
noncomputable def e61x4034 : Entry := ⟨((99,540,-732),(132,720,549),(-900,165,0)),0,3,1⟩
/-- Rotation entry 4035 in the panel certificates modulo 61. -/
noncomputable def e61x4035 : Entry := ⟨((-252,165,-864),(564,720,-27),(-675,540,300)),0,3,34⟩
/-- Rotation entry 4036 in the panel certificates modulo 61. -/
noncomputable def e61x4036 : Entry := ⟨((-686,65,-602),(-95,-910,10),(-598,70,689)),3,3,15⟩
/-- Rotation entry 4037 in the panel certificates modulo 61. -/
noncomputable def e61x4037 : Entry := ⟨((-50,-335,850),(-575,-650,-290),(710,-550,-175)),1,0,58⟩
/-- Rotation entry 4038 in the panel certificates modulo 61. -/
noncomputable def e61x4038 : Entry := ⟨((190,-890,-95),(-895,-190,-10),(10,-95,910)),1,0,3⟩
/-- Rotation entry 4039 in the panel certificates modulo 61. -/
noncomputable def e61x4039 : Entry := ⟨((575,50,710),(-290,850,175),(650,335,-550)),1,0,15⟩
/-- Rotation entry 4040 in the panel certificates modulo 61. -/
noncomputable def e61x4040 : Entry := ⟨((290,-370,785),(70,-815,-410),(865,190,-230)),1,0,18⟩
/-- Rotation entry 4041 in the panel certificates modulo 61. -/
noncomputable def e61x4041 : Entry := ⟨((650,-335,550),(-575,50,710),(290,850,175)),4,0,18⟩
/-- Rotation entry 4042 in the panel certificates modulo 61. -/
noncomputable def e61x4042 : Entry := ⟨((335,-50,850),(-650,575,290),(-550,-710,175)),4,0,38⟩
/-- Rotation entry 4043 in the panel certificates modulo 61. -/
noncomputable def e61x4043 : Entry := ⟨((900,0,165),(132,-549,-720),(-99,-732,540)),0,1,7⟩
/-- Rotation entry 4044 in the panel certificates modulo 61. -/
noncomputable def e61x4044 : Entry := ⟨((-99,-132,900),(-540,-720,-165),(732,-549,0)),0,1,23⟩
/-- Rotation entry 4045 in the panel certificates modulo 61. -/
noncomputable def e61x4045 : Entry := ⟨((-144,-840,333),(-792,-45,-456),(435,-360,-720)),0,2,15⟩
/-- Rotation entry 4046 in the panel certificates modulo 61. -/
noncomputable def e61x4046 : Entry := ⟨((564,540,477),(315,360,-780),(648,-645,-36)),0,2,45⟩
/-- Rotation entry 4047 in the panel certificates modulo 61. -/
noncomputable def e61x4047 : Entry := ⟨((671,-610,122),(-122,-305,-854),(-610,-610,305)),1,3,0⟩
/-- Rotation entry 4048 in the panel certificates modulo 61. -/
noncomputable def e61x4048 : Entry := ⟨((190,-785,430),(335,470,710),(830,-10,-385)),1,0,45⟩
/-- Rotation entry 4049 in the panel certificates modulo 61. -/
noncomputable def e61x4049 : Entry := ⟨((545,-410,610),(-710,-490,305),(190,-655,-610)),4,0,1⟩
/-- Rotation entry 4050 in the panel certificates modulo 61. -/
noncomputable def e61x4050 : Entry := ⟨((-310,-770,385),(-770,65,-490),(385,-490,-670)),4,0,14⟩
/-- Rotation entry 4051 in the panel certificates modulo 61. -/
noncomputable def e61x4051 : Entry := ⟨((785,190,430),(10,830,-385),(470,-335,-710)),4,0,35⟩
/-- Rotation entry 4052 in the panel certificates modulo 61. -/
noncomputable def e61x4052 : Entry := ⟨((610,-610,305),(-410,-655,-490),(-545,-190,710)),4,0,41⟩
/-- Rotation entry 4053 in the panel certificates modulo 61. -/
noncomputable def e61x4053 : Entry := ⟨((850,335,50),(-175,550,-710),(290,-650,-575)),4,0,46⟩
/-- Rotation entry 4054 in the panel certificates modulo 61. -/
noncomputable def e61x4054 : Entry := ⟨((290,-575,-650),(-175,-710,550),(850,50,335)),4,0,53⟩
/-- Rotation entry 4055 in the panel certificates modulo 61. -/
noncomputable def e61x4055 : Entry := ⟨((785,430,190),(-470,710,335),(10,-385,830)),4,0,62⟩
/-- Rotation entry 4056 in the panel certificates modulo 61. -/
noncomputable def e61x4056 : Entry := ⟨((621,-672,0),(-672,-621,0),(0,0,915)),0,1,1⟩
/-- Rotation entry 4057 in the panel certificates modulo 61. -/
noncomputable def e61x4057 : Entry := ⟨((900,0,165),(-132,549,720),(-99,-732,540)),0,1,7⟩
/-- Rotation entry 4058 in the panel certificates modulo 61. -/
noncomputable def e61x4058 : Entry := ⟨((549,732,0),(-132,99,900),(720,-540,165)),0,1,17⟩
/-- Rotation entry 4059 in the panel certificates modulo 61. -/
noncomputable def e61x4059 : Entry := ⟨((720,-540,-165),(549,732,0),(-132,99,-900)),0,1,18⟩
/-- Rotation entry 4060 in the panel certificates modulo 61. -/
noncomputable def e61x4060 : Entry := ⟨((216,-612,645),(-837,84,360),(-300,-675,-540)),0,1,47⟩
/-- Rotation entry 4061 in the panel certificates modulo 61. -/
noncomputable def e61x4061 : Entry := ⟨((300,-675,-540),(-27,564,-720),(864,252,165)),0,1,50⟩
/-- Rotation entry 4062 in the panel certificates modulo 61. -/
noncomputable def e61x4062 : Entry := ⟨((477,-564,540),(36,648,645),(780,315,-360)),0,1,53⟩
/-- Rotation entry 4063 in the panel certificates modulo 61. -/
noncomputable def e61x4063 : Entry := ⟨((900,-165,0),(99,540,732),(132,720,-549)),0,2,1⟩
/-- Rotation entry 4064 in the panel certificates modulo 61. -/
noncomputable def e61x4064 : Entry := ⟨((540,-360,645),(477,780,36),(564,-315,-648)),0,2,11⟩
/-- Rotation entry 4065 in the panel certificates modulo 61. -/
noncomputable def e61x4065 : Entry := ⟨((864,165,252),(-300,540,675),(-27,-720,564)),0,2,33⟩
/-- Rotation entry 4066 in the panel certificates modulo 61. -/
noncomputable def e61x4066 : Entry := ⟨((192,360,819),(-720,-435,360),(531,-720,192)),0,3,11⟩
/-- Rotation entry 4067 in the panel certificates modulo 61. -/
noncomputable def e61x4067 : Entry := ⟨((483,-180,756),(-180,840,315),(-756,-315,408)),0,3,45⟩
/-- Rotation entry 4068 in the panel certificates modulo 61. -/
noncomputable def e61x4068 : Entry := ⟨((540,99,732),(-165,900,0),(-720,-132,549)),0,5,12⟩
/-- Rotation entry 4069 in the panel certificates modulo 61. -/
noncomputable def e61x4069 : Entry := ⟨((315,-648,-564),(360,645,-540),(780,-36,477)),0,5,18⟩
/-- Rotation entry 4070 in the panel certificates modulo 61. -/
noncomputable def e61x4070 : Entry := ⟨((315,-564,648),(-780,-477,-36),(-360,540,645)),0,5,19⟩
/-- Rotation entry 4071 in the panel certificates modulo 61. -/
noncomputable def e61x4071 : Entry := ⟨((-360,-813,216),(-45,-216,-888),(840,-360,45)),0,5,44⟩
/-- Rotation entry 4072 in the panel certificates modulo 61. -/
noncomputable def e61x4072 : Entry := ⟨((-45,-888,216),(360,-216,-813),(840,45,360)),0,5,45⟩
/-- Rotation entry 4073 in the panel certificates modulo 61. -/
noncomputable def e61x4073 : Entry := ⟨((165,-864,-252),(-720,27,-564),(-540,-300,675)),0,5,47⟩
/-- Rotation entry 4074 in the panel certificates modulo 61. -/
noncomputable def e61x4074 : Entry := ⟨((900,132,99),(0,549,-732),(-165,720,540)),0,6,11⟩
/-- Rotation entry 4075 in the panel certificates modulo 61. -/
noncomputable def e61x4075 : Entry := ⟨((-360,-540,645),(-315,-564,-648),(780,-477,36)),0,6,13⟩
/-- Rotation entry 4076 in the panel certificates modulo 61. -/
noncomputable def e61x4076 : Entry := ⟨((720,-531,-192),(-360,-192,-819),(435,720,-360)),0,6,19⟩
/-- Rotation entry 4077 in the panel certificates modulo 61. -/
noncomputable def e61x4077 : Entry := ⟨((360,-837,-84),(-540,-300,675),(645,216,612)),0,6,47⟩
/-- Rotation entry 4078 in the panel certificates modulo 61. -/
noncomputable def e61x4078 : Entry := ⟨((-38,-545,-734),(209,710,-538),(890,-190,95)),1,2,14⟩
/-- Rotation entry 4079 in the panel certificates modulo 61. -/
noncomputable def e61x4079 : Entry := ⟨((734,95,-538),(-38,-890,-209),(545,-190,710)),1,2,44⟩
/-- Rotation entry 4080 in the panel certificates modulo 61. -/
noncomputable def e61x4080 : Entry := ⟨((10,-689,-602),(-910,-70,65),(95,-598,686)),1,5,33⟩
/-- Rotation entry 4081 in the panel certificates modulo 61. -/
noncomputable def e61x4081 : Entry := ⟨((734,430,337),(-290,785,-370),(463,-190,-766)),4,2,13⟩
/-- Rotation entry 4082 in the panel certificates modulo 61. -/
noncomputable def e61x4082 : Entry := ⟨((910,65,-70),(-94,490,-767),(-17,770,494)),4,2,47⟩
/-- Rotation entry 4083 in the panel certificates modulo 61. -/
noncomputable def e61x4083 : Entry := ⟨((770,-122,-479),(-490,-305,-710),(65,-854,322)),4,6,7⟩
/-- Rotation entry 4084 in the panel certificates modulo 61. -/
noncomputable def e61x4084 : Entry := ⟨((144,-333,840),(-792,-456,-45),(-435,720,360)),0,1,13⟩
/-- Rotation entry 4085 in the panel certificates modulo 61. -/
noncomputable def e61x4085 : Entry := ⟨((854,-305,-122),(-305,-610,-610),(-122,-610,671)),4,3,0⟩
/-- Rotation entry 4086 in the panel certificates modulo 61. -/
noncomputable def e61x4086 : Entry := ⟨((910,70,-65),(65,-910,-70),(70,-65,910)),1,0,33⟩
/-- Rotation entry 4087 in the panel certificates modulo 61. -/
noncomputable def e61x4087 : Entry := ⟨((-216,-645,612),(-837,360,84),(-300,-540,-675)),0,2,32⟩
/-- Rotation entry 4088 in the panel certificates modulo 61. -/
noncomputable def e61x4088 : Entry := ⟨((-890,190,-95),(95,-10,-910),(190,895,10)),1,0,14⟩
/-- Rotation entry 4089 in the panel certificates modulo 61. -/
noncomputable def e61x4089 : Entry := ⟨((-610,-190,-655),(610,-545,-410),(-305,-710,490)),1,0,30⟩
/-- Rotation entry 4090 in the panel certificates modulo 61. -/
noncomputable def e61x4090 : Entry := ⟨((-335,-50,850),(-650,-575,-290),(-550,710,-175)),1,0,35⟩
/-- Rotation entry 4091 in the panel certificates modulo 61. -/
noncomputable def e61x4091 : Entry := ⟨((-710,175,550),(575,290,650),(-50,850,-335)),1,0,41⟩
/-- Rotation entry 4092 in the panel certificates modulo 61. -/
noncomputable def e61x4092 : Entry := ⟨((-710,575,50),(550,650,335),(175,290,-850)),4,0,11⟩
/-- Rotation entry 4093 in the panel certificates modulo 61. -/
noncomputable def e61x4093 : Entry := ⟨((-10,190,895),(95,-890,190),(-910,-95,10)),4,0,23⟩
/-- Rotation entry 4094 in the panel certificates modulo 61. -/
noncomputable def e61x4094 : Entry := ⟨((10,830,-385),(785,190,430),(-470,335,710)),4,0,35⟩
/-- Rotation entry 4095 in the panel certificates modulo 61. -/
noncomputable def e61x4095 : Entry := ⟨((-545,-190,710),(410,655,490),(-610,610,-305)),4,0,41⟩
/-- Rotation entry 4096 in the panel certificates modulo 61. -/
noncomputable def e61x4096 : Entry := ⟨((-837,-84,-360),(300,-675,-540),(216,612,-645)),0,4,50⟩
/-- Rotation entry 4097 in the panel certificates modulo 61. -/
noncomputable def e61x4097 : Entry := ⟨((-815,-374,-182),(410,-655,-490),(70,-518,751)),1,5,44⟩
/-- Rotation entry 4098 in the panel certificates modulo 61. -/
noncomputable def e61x4098 : Entry := ⟨((-545,-410,610),(710,-490,305),(190,655,610)),1,0,12⟩
/-- Rotation entry 4099 in the panel certificates modulo 61. -/
noncomputable def e61x4099 : Entry := ⟨((-830,-335,190),(385,-710,430),(-10,470,785)),1,0,48⟩
/-- Rotation entry 4100 in the panel certificates modulo 61. -/
noncomputable def e61x4100 : Entry := ⟨((-813,-360,216),(-216,-45,-888),(-360,840,45)),0,2,43⟩
/-- Rotation entry 4101 in the panel certificates modulo 61. -/
noncomputable def e61x4101 : Entry := ⟨((-165,900,0),(540,99,732),(720,132,-549)),0,5,12⟩
/-- Rotation entry 4102 in the panel certificates modulo 61. -/
noncomputable def e61x4102 : Entry := ⟨((0,-915,0),(549,0,-732),(-732,0,-549)),0,3,0⟩
/-- Rotation entry 4103 in the panel certificates modulo 61. -/
noncomputable def e61x4103 : Entry := ⟨((-710,-470,-335),(430,-785,190),(385,10,-830)),1,0,52⟩
/-- Rotation entry 4104 in the panel certificates modulo 61. -/
noncomputable def e61x4104 : Entry := ⟨((-815,370,190),(410,785,230),(70,-290,865)),1,0,61⟩
/-- Rotation entry 4105 in the panel certificates modulo 61. -/
noncomputable def e61x4105 : Entry := ⟨((-648,645,36),(564,540,477),(315,360,-780)),0,2,45⟩
/-- Rotation entry 4106 in the panel certificates modulo 61. -/
noncomputable def e61x4106 : Entry := ⟨((-360,-780,-315),(645,-36,-648),(-540,477,-564)),0,5,36⟩
/-- Rotation entry 4107 in the panel certificates modulo 61. -/
noncomputable def e61x4107 : Entry := ⟨((65,-910,-70),(910,70,-65),(-70,65,-910)),1,0,33⟩
/-- Rotation entry 4108 in the panel certificates modulo 61. -/
noncomputable def e61x4108 : Entry := ⟨((-410,-815,70),(230,-190,-865),(-785,370,-290)),1,0,5⟩
/-- Rotation entry 4109 in the panel certificates modulo 61. -/
noncomputable def e61x4109 : Entry := ⟨((-910,-10,95),(10,895,190),(-95,190,-890)),1,0,28⟩
/-- Rotation entry 4110 in the panel certificates modulo 61. -/
noncomputable def e61x4110 : Entry := ⟨((-888,-45,216),(-216,360,-813),(-45,-840,-360)),0,2,38⟩
/-- Rotation entry 4111 in the panel certificates modulo 61. -/
noncomputable def e61x4111 : Entry := ⟨((158,-895,-106),(-769,-190,458),(-470,10,-785)),1,2,47⟩
/-- Rotation entry 4112 in the panel certificates modulo 61. -/
noncomputable def e61x4112 : Entry := ⟨((-710,430,385),(335,-190,830),(-470,-785,10)),1,0,32⟩
/-- Rotation entry 4113 in the panel certificates modulo 61. -/
noncomputable def e61x4113 : Entry := ⟨((-785,-470,-10),(-190,335,-830),(430,-710,-385)),2,0,47⟩
/-- Rotation entry 4114 in the panel certificates modulo 61. -/
noncomputable def e61x4114 : Entry := ⟨((-864,-252,165),(-300,675,-540),(27,-564,-720)),0,1,31⟩
/-- Rotation entry 4115 in the panel certificates modulo 61. -/
noncomputable def e61x4115 : Entry := ⟨((-792,144,435),(456,333,720),(-45,840,-360)),0,1,61⟩
/-- Rotation entry 4116 in the panel certificates modulo 61. -/
noncomputable def e61x4116 : Entry := ⟨((-864,27,300),(252,564,675),(-165,720,-540)),0,4,10⟩
/-- Rotation entry 4117 in the panel certificates modulo 61. -/
noncomputable def e61x4117 : Entry := ⟨((-720,360,-435),(192,819,360),(531,192,-720)),0,4,9⟩
/-- Rotation entry 4118 in the panel certificates modulo 61. -/
noncomputable def e61x4118 : Entry := ⟨((-333,-720,456),(840,-360,45),(144,435,792)),0,2,44⟩
/-- Rotation entry 4119 in the panel certificates modulo 61. -/
noncomputable def e61x4119 : Entry := ⟨((-45,-360,-840),(888,-216,45),(-216,-813,360)),0,1,59⟩
/-- Rotation entry 4120 in the panel certificates modulo 61. -/
noncomputable def e61x4120 : Entry := ⟨((-650,550,-335),(-290,175,850),(-575,-710,-50)),1,0,13⟩
/-- Rotation entry 4121 in the panel certificates modulo 61. -/
noncomputable def e61x4121 : Entry := ⟨((-385,-670,-490),(770,-490,65),(310,385,-770)),1,0,16⟩
/-- Rotation entry 4122 in the panel certificates modulo 61. -/
noncomputable def e61x4122 : Entry := ⟨((-10,-190,-895),(910,-95,10),(95,890,-190)),1,0,26⟩
/-- Rotation entry 4123 in the panel certificates modulo 61. -/
noncomputable def e61x4123 : Entry := ⟨((-785,190,430),(470,335,710),(-10,830,-385)),1,0,38⟩
/-- Rotation entry 4124 in the panel certificates modulo 61. -/
noncomputable def e61x4124 : Entry := ⟨((-564,-315,-648),(-540,-360,645),(-477,780,36)),0,3,2⟩
/-- Rotation entry 4125 in the panel certificates modulo 61. -/
noncomputable def e61x4125 : Entry := ⟨((144,-435,-792),(840,360,-45),(-333,720,-456)),0,3,41⟩
/-- Rotation entry 4126 in the panel certificates modulo 61. -/
noncomputable def e61x4126 : Entry := ⟨((-360,540,645),(780,477,36),(-315,564,-648)),0,5,19⟩
/-- Rotation entry 4127 in the panel certificates modulo 61. -/
noncomputable def e61x4127 : Entry := ⟨((-850,-290,175),(238,-175,866),(-241,850,238)),4,3,26⟩
/-- Rotation entry 4128 in the panel certificates modulo 61. -/
noncomputable def e61x4128 : Entry := ⟨((-890,95,-190),(95,-554,-722),(-190,-722,529)),4,5,16⟩
/-- Rotation entry 4129 in the panel certificates modulo 61. -/
noncomputable def e61x4129 : Entry := ⟨((-456,720,333),(792,435,144),(-45,360,-840)),0,3,36⟩
/-- Rotation entry 4130 in the panel certificates modulo 61. -/
noncomputable def e61x4130 : Entry := ⟨((-780,-360,315),(477,-540,564),(36,-645,-648)),0,3,39⟩
/-- Rotation entry 4131 in the panel certificates modulo 61. -/
noncomputable def e61x4131 : Entry := ⟨((-780,-99,468),(-360,-468,-699),(-315,780,-360)),0,5,55⟩
/-- Rotation entry 4132 in the panel certificates modulo 61. -/
noncomputable def e61x4132 : Entry := ⟨((-238,175,-866),(-241,850,238),(-850,-290,175)),4,3,26⟩
/-- Rotation entry 4133 in the panel certificates modulo 61. -/
noncomputable def e61x4133 : Entry := ⟨((-470,710,335),(785,430,190),(10,-385,830)),4,0,62⟩
/-- Rotation entry 4134 in the panel certificates modulo 61. -/
noncomputable def e61x4134 : Entry := ⟨((-300,540,675),(216,-645,612),(-837,-360,-84)),0,3,33⟩
/-- Rotation entry 4135 in the panel certificates modulo 61. -/
noncomputable def e61x4135 : Entry := ⟨((-540,720,165),(732,549,0),(-99,132,-900)),0,4,26⟩
/-- Rotation entry 4136 in the panel certificates modulo 61. -/
noncomputable def e61x4136 : Entry := ⟨((-477,-564,540),(36,-648,-645),(-780,315,-360)),0,4,56⟩
/-- Rotation entry 4137 in the panel certificates modulo 61. -/
noncomputable def e61x4137 : Entry := ⟨((-840,45,-360),(333,456,-720),(144,-792,-435)),0,4,58⟩
/-- Rotation entry 4138 in the panel certificates modulo 61. -/
noncomputable def e61x4138 : Entry := ⟨((-865,-290,70),(298,-850,161),(14,175,898)),4,3,56⟩
/-- Rotation entry 4139 in the panel certificates modulo 61. -/
noncomputable def e61x4139 : Entry := ⟨((540,360,645),(-564,-315,648),(-477,780,-36)),0,2,3⟩
/-- Rotation entry 4140 in the panel certificates modulo 61. -/
noncomputable def e61x4140 : Entry := ⟨((612,675,-84),(216,-300,-837),(-645,540,-360)),0,2,22⟩
/-- Rotation entry 4141 in the panel certificates modulo 61. -/
noncomputable def e61x4141 : Entry := ⟨((300,540,-675),(864,-165,252),(-27,720,564)),0,2,48⟩
/-- Rotation entry 4142 in the panel certificates modulo 61. -/
noncomputable def e61x4142 : Entry := ⟨((-261,840,252),(-252,180,-861),(-840,-315,180)),0,2,59⟩
/-- Rotation entry 4143 in the panel certificates modulo 61. -/
noncomputable def e61x4143 : Entry := ⟨((50,575,710),(850,-290,175),(335,650,-550)),1,0,23⟩
/-- Rotation entry 4144 in the panel certificates modulo 61. -/
noncomputable def e61x4144 : Entry := ⟨((-370,290,785),(-815,70,-410),(190,865,-230)),1,0,25⟩
/-- Rotation entry 4145 in the panel certificates modulo 61. -/
noncomputable def e61x4145 : Entry := ⟨((-50,335,850),(575,-650,290),(-710,-550,175)),3,0,45⟩
/-- Rotation entry 4146 in the panel certificates modulo 61. -/
noncomputable def e61x4146 : Entry := ⟨((-132,-99,900),(-720,-540,-165),(-549,732,0)),0,4,15⟩
/-- Rotation entry 4147 in the panel certificates modulo 61. -/
noncomputable def e61x4147 : Entry := ⟨((0,900,165),(549,-132,720),(-732,-99,540)),0,4,30⟩
/-- Rotation entry 4148 in the panel certificates modulo 61. -/
noncomputable def e61x4148 : Entry := ⟨((-840,-144,333),(-45,-792,-456),(-360,435,-720)),0,5,23⟩
/-- Rotation entry 4149 in the panel certificates modulo 61. -/
noncomputable def e61x4149 : Entry := ⟨((286,650,577),(550,335,-650),(673,-550,286)),3,3,8⟩
/-- Rotation entry 4150 in the panel certificates modulo 61. -/
noncomputable def e61x4150 : Entry := ⟨((-122,770,-479),(-305,-490,-710),(-854,65,322)),3,3,30⟩
/-- Rotation entry 4151 in the panel certificates modulo 61. -/
noncomputable def e61x4151 : Entry := ⟨((216,360,813),(45,-840,360),(-888,45,216)),0,2,61⟩
/-- Rotation entry 4152 in the panel certificates modulo 61. -/
noncomputable def e61x4152 : Entry := ⟨((-456,720,-333),(-792,-435,144),(45,-360,-840)),0,2,62⟩
/-- Rotation entry 4153 in the panel certificates modulo 61. -/
noncomputable def e61x4153 : Entry := ⟨((732,549,0),(99,-132,900),(-540,720,165)),0,4,26⟩
/-- Rotation entry 4154 in the panel certificates modulo 61. -/
noncomputable def e61x4154 : Entry := ⟨((-770,-310,385),(65,-770,-490),(-490,385,-670)),3,0,3⟩
/-- Rotation entry 4155 in the panel certificates modulo 61. -/
noncomputable def e61x4155 : Entry := ⟨((-410,545,610),(-490,-710,305),(-655,190,-610)),3,0,12⟩
/-- Rotation entry 4156 in the panel certificates modulo 61. -/
noncomputable def e61x4156 : Entry := ⟨((335,850,50),(550,-175,-710),(-650,290,-575)),3,0,37⟩
/-- Rotation entry 4157 in the panel certificates modulo 61. -/
noncomputable def e61x4157 : Entry := ⟨((430,785,190),(710,-470,335),(-385,10,830)),3,0,39⟩
/-- Rotation entry 4158 in the panel certificates modulo 61. -/
noncomputable def e61x4158 : Entry := ⟨((-290,575,-650),(850,50,-335),(175,710,550)),3,0,43⟩
/-- Rotation entry 4159 in the panel certificates modulo 61. -/
noncomputable def e61x4159 : Entry := ⟨((-610,610,305),(-655,-410,-490),(-190,-545,710)),3,0,56⟩
/-- Rotation entry 4160 in the panel certificates modulo 61. -/
noncomputable def e61x4160 : Entry := ⟨((99,540,732),(900,-165,0),(-132,-720,549)),0,2,1⟩
/-- Rotation entry 4161 in the panel certificates modulo 61. -/
noncomputable def e61x4161 : Entry := ⟨((477,780,36),(540,-360,645),(-564,315,648)),0,2,11⟩
/-- Rotation entry 4162 in the panel certificates modulo 61. -/
noncomputable def e61x4162 : Entry := ⟨((-648,315,-564),(645,360,-540),(-36,780,477)),0,2,25⟩
/-- Rotation entry 4163 in the panel certificates modulo 61. -/
noncomputable def e61x4163 : Entry := ⟨((-864,165,-252),(27,-720,-564),(-300,-540,675)),0,2,48⟩
/-- Rotation entry 4164 in the panel certificates modulo 61. -/
noncomputable def e61x4164 : Entry := ⟨((-540,-360,645),(-564,-315,-648),(-477,780,36)),0,3,2⟩
/-- Rotation entry 4165 in the panel certificates modulo 61. -/
noncomputable def e61x4165 : Entry := ⟨((-531,720,-192),(-192,-360,-819),(720,435,-360)),0,3,11⟩
/-- Rotation entry 4166 in the panel certificates modulo 61. -/
noncomputable def e61x4166 : Entry := ⟨((132,900,99),(549,0,-732),(720,-165,540)),0,3,19⟩
/-- Rotation entry 4167 in the panel certificates modulo 61. -/
noncomputable def e61x4167 : Entry := ⟨((-837,360,-84),(-300,-540,675),(216,645,612)),0,3,48⟩
/-- Rotation entry 4168 in the panel certificates modulo 61. -/
noncomputable def e61x4168 : Entry := ⟨((252,165,864),(675,540,-300),(-564,720,27)),0,3,50⟩
/-- Rotation entry 4169 in the panel certificates modulo 61. -/
noncomputable def e61x4169 : Entry := ⟨((-672,621,0),(-621,-672,0),(0,0,915)),0,4,12⟩
/-- Rotation entry 4170 in the panel certificates modulo 61. -/
noncomputable def e61x4170 : Entry := ⟨((-540,720,-165),(732,549,0),(99,-132,-900)),0,4,25⟩
/-- Rotation entry 4171 in the panel certificates modulo 61. -/
noncomputable def e61x4171 : Entry := ⟨((-612,216,645),(84,-837,360),(-675,-300,-540)),0,4,48⟩
/-- Rotation entry 4172 in the panel certificates modulo 61. -/
noncomputable def e61x4172 : Entry := ⟨((-564,477,540),(648,36,645),(-315,-780,360)),0,4,54⟩
/-- Rotation entry 4173 in the panel certificates modulo 61. -/
noncomputable def e61x4173 : Entry := ⟨((540,564,477),(360,315,-780),(-645,648,-36)),0,5,38⟩
/-- Rotation entry 4174 in the panel certificates modulo 61. -/
noncomputable def e61x4174 : Entry := ⟨((360,192,819),(-435,-720,360),(-720,531,192)),0,6,19⟩
/-- Rotation entry 4175 in the panel certificates modulo 61. -/
noncomputable def e61x4175 : Entry := ⟨((-180,483,756),(840,-180,315),(-315,-756,408)),0,6,38⟩
/-- Rotation entry 4176 in the panel certificates modulo 61. -/
noncomputable def e61x4176 : Entry := ⟨((-545,-38,-734),(710,209,-538),(-190,890,95)),1,5,3⟩
/-- Rotation entry 4177 in the panel certificates modulo 61. -/
noncomputable def e61x4177 : Entry := ⟨((95,734,-538),(-890,-38,-209),(-190,545,710)),1,5,43⟩
/-- Rotation entry 4178 in the panel certificates modulo 61. -/
noncomputable def e61x4178 : Entry := ⟨((430,734,337),(785,-290,-370),(-190,463,-766)),3,5,2⟩
/-- Rotation entry 4179 in the panel certificates modulo 61. -/
noncomputable def e61x4179 : Entry := ⟨((65,910,-70),(490,-94,-767),(770,-17,494)),3,5,48⟩
/-- Rotation entry 4180 in the panel certificates modulo 61. -/
noncomputable def e61x4180 : Entry := ⟨((-645,-216,612),(360,-837,84),(-540,-300,-675)),0,5,34⟩
/-- Rotation entry 4181 in the panel certificates modulo 61. -/
noncomputable def e61x4181 : Entry := ⟨((-785,-470,10),(190,-335,-830),(-430,710,-385)),1,0,34⟩
/-- Rotation entry 4182 in the panel certificates modulo 61. -/
noncomputable def e61x4182 : Entry := ⟨((-410,-545,610),(-490,710,305),(655,190,610)),1,0,1⟩
/-- Rotation entry 4183 in the panel certificates modulo 61. -/
noncomputable def e61x4183 : Entry := ⟨((-335,-830,190),(-710,385,430),(470,-10,785)),1,0,47⟩
/-- Rotation entry 4184 in the panel certificates modulo 61. -/
noncomputable def e61x4184 : Entry := ⟨((-374,-815,-182),(-655,410,-490),(-518,70,751)),1,2,43⟩
/-- Rotation entry 4185 in the panel certificates modulo 61. -/
noncomputable def e61x4185 : Entry := ⟨((-190,-610,-655),(-545,610,-410),(-710,-305,490)),1,0,7⟩
/-- Rotation entry 4186 in the panel certificates modulo 61. -/
noncomputable def e61x4186 : Entry := ⟨((65,-770,-490),(-770,-310,385),(490,-385,670)),3,0,3⟩
/-- Rotation entry 4187 in the panel certificates modulo 61. -/
noncomputable def e61x4187 : Entry := ⟨((575,-710,50),(650,550,335),(290,175,-850)),3,0,19⟩
/-- Rotation entry 4188 in the panel certificates modulo 61. -/
noncomputable def e61x4188 : Entry := ⟨((-190,-545,710),(655,410,490),(610,-610,-305)),3,0,56⟩
/-- Rotation entry 4189 in the panel certificates modulo 61. -/
noncomputable def e61x4189 : Entry := ⟨((830,10,-385),(190,785,430),(335,-470,710)),3,0,58⟩
/-- Rotation entry 4190 in the panel certificates modulo 61. -/
noncomputable def e61x4190 : Entry := ⟨((-792,-456,45),(-144,333,840),(435,-720,360)),0,1,14⟩
/-- Rotation entry 4191 in the panel certificates modulo 61. -/
noncomputable def e61x4191 : Entry := ⟨((720,-540,165),(549,732,0),(132,-99,-900)),0,1,17⟩
/-- Rotation entry 4192 in the panel certificates modulo 61. -/
noncomputable def e61x4192 : Entry := ⟨((-540,-720,165),(-732,549,0),(99,132,900)),0,1,24⟩
/-- Rotation entry 4193 in the panel certificates modulo 61. -/
noncomputable def e61x4193 : Entry := ⟨((-192,-531,-720),(-819,-192,360),(360,-720,435)),0,1,28⟩
/-- Rotation entry 4194 in the panel certificates modulo 61. -/
noncomputable def e61x4194 : Entry := ⟨((-84,-837,-360),(-675,300,-540),(612,216,-645)),0,1,33⟩
/-- Rotation entry 4195 in the panel certificates modulo 61. -/
noncomputable def e61x4195 : Entry := ⟨((385,-670,490),(-310,385,770),(770,490,65)),3,0,18⟩
/-- Rotation entry 4196 in the panel certificates modulo 61. -/
noncomputable def e61x4196 : Entry := ⟨((-315,-564,-648),(-360,-540,645),(780,-477,36)),0,6,13⟩
/-- Rotation entry 4197 in the panel certificates modulo 61. -/
noncomputable def e61x4197 : Entry := ⟨((-435,144,-792),(360,840,-45),(720,-333,-456)),0,6,56⟩
/-- Rotation entry 4198 in the panel certificates modulo 61. -/
noncomputable def e61x4198 : Entry := ⟨((95,-890,-190),(-554,95,-722),(-722,-190,529)),3,2,24⟩
/-- Rotation entry 4199 in the panel certificates modulo 61. -/
noncomputable def e61x4199 : Entry := ⟨((550,-650,-335),(175,-290,850),(-710,-575,-50)),1,0,2⟩
/-- Rotation entry 4200 in the panel certificates modulo 61. -/
noncomputable def e61x4200 : Entry := ⟨((-10,-910,95),(895,10,190),(190,-95,-890)),1,0,8⟩
/-- Rotation entry 4201 in the panel certificates modulo 61. -/
noncomputable def e61x4201 : Entry := ⟨((-190,-10,-895),(-95,910,10),(890,95,-190)),1,0,17⟩
/-- Rotation entry 4202 in the panel certificates modulo 61. -/
noncomputable def e61x4202 : Entry := ⟨((385,310,-770),(-490,770,65),(-670,-385,-490)),1,0,24⟩
/-- Rotation entry 4203 in the panel certificates modulo 61. -/
noncomputable def e61x4203 : Entry := ⟨((430,-710,385),(-190,335,830),(-785,-470,10)),1,0,34⟩
/-- Rotation entry 4204 in the panel certificates modulo 61. -/
noncomputable def e61x4204 : Entry := ⟨((435,360,-720),(-720,-192,-531),(360,-819,-192)),0,5,17⟩
/-- Rotation entry 4205 in the panel certificates modulo 61. -/
noncomputable def e61x4205 : Entry := ⟨((-780,-360,-315),(-477,540,564),(36,-645,648)),0,2,57⟩
/-- Rotation entry 4206 in the panel certificates modulo 61. -/
noncomputable def e61x4206 : Entry := ⟨((-99,-780,468),(-468,-360,-699),(780,-315,-360)),0,2,42⟩
/-- Rotation entry 4207 in the panel certificates modulo 61. -/
noncomputable def e61x4207 : Entry := ⟨((-458,-785,106),(-769,470,158),(-190,-10,-895)),1,2,17⟩
/-- Rotation entry 4208 in the panel certificates modulo 61. -/
noncomputable def e61x4208 : Entry := ⟨((-577,-650,-286),(-650,335,550),(-286,550,-673)),3,2,17⟩
/-- Rotation entry 4209 in the panel certificates modulo 61. -/
noncomputable def e61x4209 : Entry := ⟨((710,-470,335),(430,785,190),(-385,10,830)),3,0,39⟩
/-- Rotation entry 4210 in the panel certificates modulo 61. -/
noncomputable def e61x4210 : Entry := ⟨((531,-192,-720),(720,360,435),(192,-819,360)),0,1,5⟩
/-- Rotation entry 4211 in the panel certificates modulo 61. -/
noncomputable def e61x4211 : Entry := ⟨((360,-720,-435),(819,192,360),(192,531,-720)),0,1,27⟩
/-- Rotation entry 4212 in the panel certificates modulo 61. -/
noncomputable def e61x4212 : Entry := ⟨((45,-840,-360),(456,333,-720),(-792,144,-435)),0,1,35⟩
/-- Rotation entry 4213 in the panel certificates modulo 61. -/
noncomputable def e61x4213 : Entry := ⟨((-564,-477,540),(-648,36,-645),(315,-780,-360)),0,1,41⟩
/-- Rotation entry 4214 in the panel certificates modulo 61. -/
noncomputable def e61x4214 : Entry := ⟨((720,-456,333),(435,792,144),(360,-45,-840)),0,6,57⟩
/-- Rotation entry 4215 in the panel certificates modulo 61. -/
noncomputable def e61x4215 : Entry := ⟨((370,-815,190),(785,410,230),(-290,70,865)),1,0,40⟩
/-- Rotation entry 4216 in the panel certificates modulo 61. -/
noncomputable def e61x4216 : Entry := ⟨((-785,-230,-410),(-290,865,70),(-370,-190,815)),1,0,54⟩
/-- Rotation entry 4217 in the panel certificates modulo 61. -/
noncomputable def e61x4217 : Entry := ⟨((-564,-315,648),(540,360,645),(477,-780,36)),0,2,3⟩
/-- Rotation entry 4218 in the panel certificates modulo 61. -/
noncomputable def e61x4218 : Entry := ⟨((483,-180,-756),(-756,-315,-408),(180,-840,315)),0,2,51⟩
/-- Rotation entry 4219 in the panel certificates modulo 61. -/
noncomputable def e61x4219 : Entry := ⟨((-756,-315,-408),(-483,180,756),(-180,840,-315)),0,2,51⟩
/-- Rotation entry 4220 in the panel certificates modulo 61. -/
noncomputable def e61x4220 : Entry := ⟨((0,-732,549),(-900,-99,-132),(165,-540,-720)),0,5,9⟩
/-- Rotation entry 4221 in the panel certificates modulo 61. -/
noncomputable def e61x4221 : Entry := ⟨((-815,-410,70),(-190,230,-865),(370,-785,-290)),1,0,22⟩
/-- Rotation entry 4222 in the panel certificates modulo 61. -/
noncomputable def e61x4222 : Entry := ⟨((-45,-888,216),(360,-216,-813),(-840,-45,-360)),0,5,45⟩
/-- Rotation entry 4223 in the panel certificates modulo 61. -/
noncomputable def e61x4223 : Entry := ⟨((-886,50,-223),(-190,335,830),(-127,-850,314)),1,2,34⟩
/-- Rotation entry 4224 in the panel certificates modulo 61. -/
noncomputable def e61x4224 : Entry := ⟨((-470,-785,-10),(335,-190,-830),(-710,430,-385)),2,0,48⟩
/-- Rotation entry 4225 in the panel certificates modulo 61. -/
noncomputable def e61x4225 : Entry := ⟨((27,-864,300),(564,252,675),(720,-165,-540)),0,1,20⟩
/-- Rotation entry 4226 in the panel certificates modulo 61. -/
noncomputable def e61x4226 : Entry := ⟨((-84,-837,360),(612,216,645),(675,-300,-540)),0,1,49⟩
/-- Rotation entry 4227 in the panel certificates modulo 61. -/
noncomputable def e61x4227 : Entry := ⟨((564,-648,-315),(-477,-36,-780),(-540,-645,360)),0,1,9⟩
/-- Rotation entry 4228 in the panel certificates modulo 61. -/
noncomputable def e61x4228 : Entry := ⟨((840,-360,-45),(-315,-780,360),(180,315,840)),0,0,54⟩
/-- Rotation entry 4229 in the panel certificates modulo 61. -/
noncomputable def e61x4229 : Entry := ⟨((-10,-385,830),(-470,-710,-335),(-785,430,190)),1,0,59⟩
/-- Rotation entry 4230 in the panel certificates modulo 61. -/
noncomputable def e61x4230 : Entry := ⟨((655,610,-190),(-490,305,-710),(-410,610,545)),2,0,7⟩
/-- Rotation entry 4231 in the panel certificates modulo 61. -/
noncomputable def e61x4231 : Entry := ⟨((610,655,-190),(305,-490,-710),(610,-410,545)),2,0,30⟩
/-- Rotation entry 4232 in the panel certificates modulo 61. -/
noncomputable def e61x4232 : Entry := ⟨((710,-175,550),(-575,-290,650),(-50,850,335)),2,0,55⟩
/-- Rotation entry 4233 in the panel certificates modulo 61. -/
noncomputable def e61x4233 : Entry := ⟨((333,840,144),(456,-45,-792),(-720,360,-435)),0,2,9⟩
/-- Rotation entry 4234 in the panel certificates modulo 61. -/
noncomputable def e61x4234 : Entry := ⟨((-333,720,456),(144,-435,792),(840,360,45)),0,2,55⟩
/-- Rotation entry 4235 in the panel certificates modulo 61. -/
noncomputable def e61x4235 : Entry := ⟨((840,333,144),(-45,456,-792),(360,-720,-435)),0,5,27⟩
/-- Rotation entry 4236 in the panel certificates modulo 61. -/
noncomputable def e61x4236 : Entry := ⟨((720,-333,456),(-435,144,792),(360,840,45)),0,5,42⟩
/-- Rotation entry 4237 in the panel certificates modulo 61. -/
noncomputable def e61x4237 : Entry := ⟨((-242,385,794),(-770,310,-385),(-431,-770,242)),2,2,10⟩
/-- Rotation entry 4238 in the panel certificates modulo 61. -/
noncomputable def e61x4238 : Entry := ⟨((463,-290,734),(766,370,-337),(-190,785,430)),2,2,51⟩
/-- Rotation entry 4239 in the panel certificates modulo 61. -/
noncomputable def e61x4239 : Entry := ⟨((385,-242,794),(310,-770,-385),(-770,-431,242)),2,5,20⟩
/-- Rotation entry 4240 in the panel certificates modulo 61. -/
noncomputable def e61x4240 : Entry := ⟨((490,670,385),(770,-385,-310),(65,-490,770)),1,0,9⟩
/-- Rotation entry 4241 in the panel certificates modulo 61. -/
noncomputable def e61x4241 : Entry := ⟨((670,490,385),(-385,770,-310),(-490,65,770)),1,0,27⟩
/-- Rotation entry 4242 in the panel certificates modulo 61. -/
noncomputable def e61x4242 : Entry := ⟨((-10,785,470),(-385,-430,710),(-830,190,-335)),1,0,31⟩
/-- Rotation entry 4243 in the panel certificates modulo 61. -/
noncomputable def e61x4243 : Entry := ⟨((122,671,610),(-305,610,-610),(854,122,-305)),2,1,0⟩
end Sun273568.Panels
