/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs
public import LeanPool.SunFourSquareCubic.A273568Field29

/-! # Rotation certificate entries -/

@[expose] public section

namespace Sun273568.Triples

open Sun273568.Field

/-- Rotation entry 0 in the three-prime certificates modulo 29. -/
def o29_0 : Panels.Entry := ⟨((145,290,290),(-290,-145,290),(290,-290,145)),4,0,0⟩
/-- Rotation entry 1 in the three-prime certificates modulo 29. -/
def o29_1 : Panels.Entry := ⟨((261,348,0),(-348,261,0),(0,0,435)),0,1,0⟩
/-- Rotation entry 2 in the three-prime certificates modulo 29. -/
def o29_2 : Panels.Entry := ⟨((435,0,0),(0,-261,-348),(0,-348,261)),0,5,0⟩
/-- Rotation entry 3 in the three-prime certificates modulo 29. -/
def o29_3 : Panels.Entry := ⟨((165,180,360),(-180,-315,240),(360,-240,-45)),0,0,18⟩
/-- Rotation entry 4 in the three-prime certificates modulo 29. -/
def o29_4 : Panels.Entry := ⟨((315,-240,180),(-240,-45,360),(180,360,165)),0,0,22⟩
/-- Rotation entry 5 in the three-prime certificates modulo 29. -/
def o29_5 : Panels.Entry := ⟨((95,410,110),(-290,145,-290),(310,10,-305)),1,0,8⟩
/-- Rotation entry 6 in the three-prime certificates modulo 29. -/
def o29_6 : Panels.Entry := ⟨((175,310,250),(-350,250,-65),(190,175,-350)),1,0,16⟩
/-- Rotation entry 7 in the three-prime certificates modulo 29. -/
def o29_7 : Panels.Entry := ⟨((385,-170,110),(70,-110,-415),(190,385,-70)),2,0,8⟩
/-- Rotation entry 8 in the three-prime certificates modulo 29. -/
def o29_8 : Panels.Entry := ⟨((65,410,130),(10,130,-415),(430,-65,-10)),2,0,25⟩
/-- Rotation entry 9 in the three-prime certificates modulo 29. -/
def o29_9 : Panels.Entry := ⟨((415,-130,10),(-130,-410,65),(-10,-65,-430)),3,0,12⟩
/-- Rotation entry 10 in the three-prime certificates modulo 29. -/
def o29_10 : Panels.Entry := ⟨((261,0,348),(-240,-315,180),(-252,300,189)),0,2,10⟩
/-- Rotation entry 11 in the three-prime certificates modulo 29. -/
def o29_11 : Panels.Entry := ⟨((429,0,-72),(-72,0,-429),(0,-435,0)),0,3,2⟩
/-- Rotation entry 12 in the three-prime certificates modulo 29. -/
def o29_12 : Panels.Entry := ⟨((387,-180,84),(-84,-315,-288),(180,240,-315)),0,3,13⟩
/-- Rotation entry 13 in the three-prime certificates modulo 29. -/
def o29_13 : Panels.Entry := ⟨((189,348,-180),(252,-261,-240),(300,0,315)),0,4,3⟩
/-- Rotation entry 14 in the three-prime certificates modulo 29. -/
def o29_14 : Panels.Entry := ⟨((219,108,360),(-360,180,165),(108,381,-180)),0,4,9⟩
/-- Rotation entry 15 in the three-prime certificates modulo 29. -/
def o29_15 : Panels.Entry := ⟨((243,-24,360),(-360,-45,240),(-24,432,45)),0,4,14⟩
/-- Rotation entry 16 in the three-prime certificates modulo 29. -/
def o29_16 : Panels.Entry := ⟨((315,180,240),(-288,84,315),(-84,387,-180)),0,4,26⟩
/-- Rotation entry 17 in the three-prime certificates modulo 29. -/
def o29_17 : Panels.Entry := ⟨((45,144,408),(-240,-333,144),(360,-240,45)),0,6,17⟩
/-- Rotation entry 18 in the three-prime certificates modulo 29. -/
def o29_18 : Panels.Entry := ⟨((315,180,-240),(-300,189,-252),(0,348,261)),0,6,25⟩
/-- Rotation entry 19 in the three-prime certificates modulo 29. -/
def o29_19 : Panels.Entry := ⟨((315,240,180),(-300,252,189),(0,261,-348)),0,6,28⟩
/-- Rotation entry 20 in the three-prime certificates modulo 29. -/
def o29_20 : Panels.Entry := ⟨((95,110,410),(-46,-415,122),(422,-70,-79)),1,2,11⟩
/-- Rotation entry 21 in the three-prime certificates modulo 29. -/
def o29_21 : Panels.Entry := ⟨((415,-110,70),(-122,-410,79),(46,-95,-422)),1,2,15⟩
/-- Rotation entry 22 in the three-prime certificates modulo 29. -/
def o29_22 : Panels.Entry := ⟨((289,310,-98),(-130,-10,-415),(-298,305,86)),1,2,17⟩
/-- Rotation entry 23 in the three-prime certificates modulo 29. -/
def o29_23 : Panels.Entry := ⟨((257,-130,326),(-350,-65,250),(26,410,143)),1,2,19⟩
/-- Rotation entry 24 in the three-prime certificates modulo 29. -/
def o29_24 : Panels.Entry := ⟨((367,130,-194),(-206,10,-383),(-110,415,70)),1,2,23⟩
/-- Rotation entry 25 in the three-prime certificates modulo 29. -/
def o29_25 : Panels.Entry := ⟨((65,410,-130),(-338,130,241),(266,65,338)),1,2,26⟩
/-- Rotation entry 26 in the three-prime certificates modulo 29. -/
def o29_26 : Panels.Entry := ⟨((383,-70,194),(-10,-415,-130),(206,110,-367)),1,2,28⟩
/-- Rotation entry 27 in the three-prime certificates modulo 29. -/
def o29_27 : Panels.Entry := ⟨((431,-10,-58),(-58,-145,-406),(-10,410,-145)),1,3,4⟩
/-- Rotation entry 28 in the three-prime certificates modulo 29. -/
def o29_28 : Panels.Entry := ⟨((367,-110,-206),(-130,-415,-10),(194,-70,383)),1,3,14⟩
/-- Rotation entry 29 in the three-prime certificates modulo 29. -/
def o29_29 : Panels.Entry := ⟨((175,394,58),(-310,95,290),(250,-158,319)),1,6,4⟩
/-- Rotation entry 30 in the three-prime certificates modulo 29. -/
def o29_30 : Panels.Entry := ⟨((415,70,-110),(10,-383,-206),(130,-194,367)),1,6,13⟩
/-- Rotation entry 31 in the three-prime certificates modulo 29. -/
def o29_31 : Panels.Entry := ⟨((175,190,350),(-386,175,98),(-98,-350,239)),2,3,23⟩
/-- Rotation entry 32 in the three-prime certificates modulo 29. -/
def o29_32 : Panels.Entry := ⟨((143,326,250),(-410,130,65),(-26,-257,350)),2,4,13⟩
/-- Rotation entry 33 in the three-prime certificates modulo 29. -/
def o29_33 : Panels.Entry := ⟨((161,70,398),(-350,-190,175),(-202,385,14)),3,2,6⟩
/-- Rotation entry 34 in the three-prime certificates modulo 29. -/
def o29_34 : Panels.Entry := ⟨((95,310,290),(-394,175,-58),(158,250,-319)),3,3,4⟩
/-- Rotation entry 35 in the three-prime certificates modulo 29. -/
def o29_35 : Panels.Entry := ⟨((383,10,206),(70,-415,-110),(-194,-130,367)),3,3,11⟩
/-- Rotation entry 36 in the three-prime certificates modulo 29. -/
def o29_36 : Panels.Entry := ⟨((143,250,326),(-26,350,-257),(410,-65,-130)),3,3,15⟩
/-- Rotation entry 37 in the three-prime certificates modulo 29. -/
def o29_37 : Panels.Entry := ⟨((191,262,290),(-310,-95,290),(-238,334,-145)),3,4,1⟩
/-- Rotation entry 38 in the three-prime certificates modulo 29. -/
def o29_38 : Panels.Entry := ⟨((415,-46,-122),(-110,95,-410),(70,422,79)),3,6,14⟩
/-- Rotation entry 39 in the three-prime certificates modulo 29. -/
def o29_39 : Panels.Entry := ⟨((435,0,0),(0,0,-435),(0,435,0)),0,0,0⟩
/-- Rotation entry 40 in the three-prime certificates modulo 29. -/
def o29_40 : Panels.Entry := ⟨((319,-290,-58),(-58,-145,406),(-290,-290,-145)),2,2,0⟩
/-- Rotation entry 41 in the three-prime certificates modulo 29. -/
def o29_41 : Panels.Entry := ⟨((315,0,300),(0,435,0),(300,0,-315)),0,0,2⟩
/-- Rotation entry 42 in the three-prime certificates modulo 29. -/
def o29_42 : Panels.Entry := ⟨((45,-240,-360),(-360,180,-165),(240,315,-180)),0,0,10⟩
/-- Rotation entry 43 in the three-prime certificates modulo 29. -/
def o29_43 : Panels.Entry := ⟨((385,190,70),(-170,385,-110),(110,-70,-415)),1,0,21⟩
/-- Rotation entry 44 in the three-prime certificates modulo 29. -/
def o29_44 : Panels.Entry := ⟨((145,-290,-290),(10,-305,310),(410,110,95)),1,0,25⟩
/-- Rotation entry 45 in the three-prime certificates modulo 29. -/
def o29_45 : Panels.Entry := ⟨((415,-110,-70),(110,170,385),(-70,-385,190)),2,0,16⟩
/-- Rotation entry 46 in the three-prime certificates modulo 29. -/
def o29_46 : Panels.Entry := ⟨((385,190,-70),(-110,70,-415),(170,-385,-110)),2,0,22⟩
/-- Rotation entry 47 in the three-prime certificates modulo 29. -/
def o29_47 : Panels.Entry := ⟨((175,-350,-190),(-310,-250,175),(-250,65,-350)),2,0,28⟩
/-- Rotation entry 48 in the three-prime certificates modulo 29. -/
def o29_48 : Panels.Entry := ⟨((65,-350,-250),(-250,175,-310),(350,190,-175)),3,0,6⟩
/-- Rotation entry 49 in the three-prime certificates modulo 29. -/
def o29_49 : Panels.Entry := ⟨((385,170,-110),(-190,385,-70),(70,110,415)),3,0,9⟩
/-- Rotation entry 50 in the three-prime certificates modulo 29. -/
def o29_50 : Panels.Entry := ⟨((385,110,-170),(-70,415,110),(190,-70,385)),3,0,11⟩
/-- Rotation entry 51 in the three-prime certificates modulo 29. -/
def o29_51 : Panels.Entry := ⟨((189,252,-300),(-180,-240,-315),(348,-261,0)),0,1,14⟩
/-- Rotation entry 52 in the three-prime certificates modulo 29. -/
def o29_52 : Panels.Entry := ⟨((261,-252,-240),(-348,-189,-180),(0,-300,315)),0,1,29⟩
/-- Rotation entry 53 in the three-prime certificates modulo 29. -/
def o29_53 : Panels.Entry := ⟨((261,-240,252),(0,315,300),(348,180,-189)),0,3,29⟩
/-- Rotation entry 54 in the three-prime certificates modulo 29. -/
def o29_54 : Panels.Entry := ⟨((165,180,-360),(-396,3,-180),(72,-396,-165)),0,4,17⟩
/-- Rotation entry 55 in the three-prime certificates modulo 29. -/
def o29_55 : Panels.Entry := ⟨((381,-108,180),(-108,219,360),(180,360,-165)),0,4,21⟩
/-- Rotation entry 56 in the three-prime certificates modulo 29. -/
def o29_56 : Panels.Entry := ⟨((165,-72,-396),(-360,165,-180),(-180,-396,-3)),0,5,5⟩
/-- Rotation entry 57 in the three-prime certificates modulo 29. -/
def o29_57 : Panels.Entry := ⟨((315,84,-288),(-180,387,-84),(240,180,315)),0,5,6⟩
/-- Rotation entry 58 in the three-prime certificates modulo 29. -/
def o29_58 : Panels.Entry := ⟨((45,-24,-432),(-360,-243,-24),(240,-360,45)),0,5,25⟩
/-- Rotation entry 59 in the three-prime certificates modulo 29. -/
def o29_59 : Panels.Entry := ⟨((315,180,240),(0,-348,261),(300,-189,-252)),0,5,26⟩
/-- Rotation entry 60 in the three-prime certificates modulo 29. -/
def o29_60 : Panels.Entry := ⟨((45,24,-432),(-240,-360,-45),(360,-243,24)),0,6,23⟩
/-- Rotation entry 61 in the three-prime certificates modulo 29. -/
def o29_61 : Panels.Entry := ⟨((305,-310,-10),(-86,-98,415),(-298,-289,-130)),1,1,20⟩
/-- Rotation entry 62 in the three-prime certificates modulo 29. -/
def o29_62 : Panels.Entry := ⟨((145,-290,-290),(-238,191,-310),(334,262,-95)),1,1,22⟩
/-- Rotation entry 63 in the three-prime certificates modulo 29. -/
def o29_63 : Panels.Entry := ⟨((353,254,-10),(46,-47,430),(250,-350,-65)),1,1,24⟩
/-- Rotation entry 64 in the three-prime certificates modulo 29. -/
def o29_64 : Panels.Entry := ⟨((287,-190,266),(190,385,70),(266,-70,-337)),1,2,7⟩
/-- Rotation entry 65 in the three-prime certificates modulo 29. -/
def o29_65 : Panels.Entry := ⟨((145,-290,-290),(-254,-305,178),(322,-110,271)),1,2,22⟩
/-- Rotation entry 66 in the three-prime certificates modulo 29. -/
def o29_66 : Panels.Entry := ⟨((415,10,130),(-98,310,289),(86,305,-298)),1,3,9⟩
/-- Rotation entry 67 in the three-prime certificates modulo 29. -/
def o29_67 : Panels.Entry := ⟨((415,130,10),(-98,289,310),(-86,298,-305)),1,4,6⟩
/-- Rotation entry 68 in the three-prime certificates modulo 29. -/
def o29_68 : Panels.Entry := ⟨((175,-350,190),(-14,202,385),(398,161,-70)),1,4,27⟩
/-- Rotation entry 69 in the three-prime certificates modulo 29. -/
def o29_69 : Panels.Entry := ⟨((-47,-254,-350),(-46,353,-250),(430,10,-65)),1,4,28⟩
/-- Rotation entry 70 in the three-prime certificates modulo 29. -/
def o29_70 : Panels.Entry := ⟨((415,70,-110),(-10,383,206),(130,-194,367)),1,6,13⟩
/-- Rotation entry 71 in the three-prime certificates modulo 29. -/
def o29_71 : Panels.Entry := ⟨((415,-122,46),(-70,-79,422),(110,410,95)),1,6,18⟩
/-- Rotation entry 72 in the three-prime certificates modulo 29. -/
def o29_72 : Panels.Entry := ⟨((305,-166,-262),(-310,-175,-250),(-10,362,-241)),1,6,24⟩
/-- Rotation entry 73 in the three-prime certificates modulo 29. -/
def o29_73 : Panels.Entry := ⟨((415,130,-10),(-86,298,305),(98,-289,310)),2,4,5⟩
/-- Rotation entry 74 in the three-prime certificates modulo 29. -/
def o29_74 : Panels.Entry := ⟨((145,-410,-10),(-406,-142,-65),(58,31,-430)),2,4,30⟩
/-- Rotation entry 75 in the three-prime certificates modulo 29. -/
def o29_75 : Panels.Entry := ⟨((385,58,194),(110,290,-305),(170,-319,-242)),2,5,3⟩
/-- Rotation entry 76 in the three-prime certificates modulo 29. -/
def o29_76 : Panels.Entry := ⟨((305,86,298),(10,415,-130),(310,-98,-289)),2,5,27⟩
/-- Rotation entry 77 in the three-prime certificates modulo 29. -/
def o29_77 : Panels.Entry := ⟨((305,-110,290),(-254,-322,145),(178,-271,-290)),3,1,1⟩
/-- Rotation entry 78 in the three-prime certificates modulo 29. -/
def o29_78 : Panels.Entry := ⟨((289,-298,130),(-98,86,415),(310,305,10)),3,1,5⟩
/-- Rotation entry 79 in the three-prime certificates modulo 29. -/
def o29_79 : Panels.Entry := ⟨((385,-70,190),(-14,398,175),(202,161,-350)),3,1,25⟩
/-- Rotation entry 80 in the three-prime certificates modulo 29. -/
def o29_80 : Panels.Entry := ⟨((353,250,-46),(10,65,430),(254,-350,47)),3,2,12⟩
/-- Rotation entry 81 in the three-prime certificates modulo 29. -/
def o29_81 : Panels.Entry := ⟨((305,10,-310),(-298,130,-289),(86,415,98)),3,2,16⟩
/-- Rotation entry 82 in the three-prime certificates modulo 29. -/
def o29_82 : Panels.Entry := ⟨((161,-350,-202),(-398,-175,-14),(-70,190,-385)),3,2,19⟩
/-- Rotation entry 83 in the three-prime certificates modulo 29. -/
def o29_83 : Panels.Entry := ⟨((65,10,-430),(142,410,31),(406,-145,58)),3,2,20⟩
/-- Rotation entry 84 in the three-prime certificates modulo 29. -/
def o29_84 : Panels.Entry := ⟨((383,70,194),(-206,110,367),(10,-415,130)),3,2,22⟩
/-- Rotation entry 85 in the three-prime certificates modulo 29. -/
def o29_85 : Panels.Entry := ⟨((241,-130,-338),(-338,65,-266),(130,410,-65)),3,3,12⟩
/-- Rotation entry 86 in the three-prime certificates modulo 29. -/
def o29_86 : Panels.Entry := ⟨((193,110,-374),(110,385,170),(374,-170,143)),3,3,19⟩
/-- Rotation entry 87 in the three-prime certificates modulo 29. -/
def o29_87 : Panels.Entry := ⟨((79,-70,-422),(-122,-415,46),(410,-110,95)),3,3,23⟩
/-- Rotation entry 88 in the three-prime certificates modulo 29. -/
def o29_88 : Panels.Entry := ⟨((305,-290,110),(-194,-58,385),(-242,-319,-170)),3,4,3⟩
/-- Rotation entry 89 in the three-prime certificates modulo 29. -/
def o29_89 : Panels.Entry := ⟨((175,-394,58),(250,158,319),(310,95,-290)),3,5,1⟩
/-- Rotation entry 90 in the three-prime certificates modulo 29. -/
def o29_90 : Panels.Entry := ⟨((415,-10,130),(-110,206,367),(70,383,-194)),3,6,7⟩
/-- Rotation entry 91 in the three-prime certificates modulo 29. -/
def o29_91 : Panels.Entry := ⟨((415,110,70),(-130,367,194),(10,206,-383)),3,6,17⟩
/-- Rotation entry 92 in the three-prime certificates modulo 29. -/
def o29_92 : Panels.Entry := ⟨((145,-322,-254),(-290,-271,178),(290,-110,305)),3,6,30⟩
/-- Rotation entry 93 in the three-prime certificates modulo 29. -/
def o29_93 : Panels.Entry := ⟨((305,-110,-290),(-242,170,-319),(194,385,58)),4,3,1⟩
/-- Rotation entry 94 in the three-prime certificates modulo 29. -/
def o29_94 : Panels.Entry := ⟨((257,-350,-26),(-326,-250,143),(-130,-65,-410)),4,3,8⟩
/-- Rotation entry 95 in the three-prime certificates modulo 29. -/
def o29_95 : Panels.Entry := ⟨((383,70,-194),(-206,110,-367),(-10,415,130)),4,3,21⟩
/-- Rotation entry 96 in the three-prime certificates modulo 29. -/
def o29_96 : Panels.Entry := ⟨((145,-406,-58),(-410,-145,-10),(-10,58,-431)),4,5,3⟩
/-- Rotation entry 97 in the three-prime certificates modulo 29. -/
def o29_97 : Panels.Entry := ⟨((415,-10,-130),(70,383,194),(-110,206,-367)),4,5,8⟩
/-- Rotation entry 98 in the three-prime certificates modulo 29. -/
def o29_98 : Panels.Entry := ⟨((385,-202,14),(-190,-350,175),(70,161,398)),4,5,14⟩
/-- Rotation entry 99 in the three-prime certificates modulo 29. -/
def o29_99 : Panels.Entry := ⟨((65,130,-410),(-250,-326,-143),(350,-257,-26)),4,5,21⟩
/-- Rotation entry 100 in the three-prime certificates modulo 29. -/
def o29_100 : Panels.Entry := ⟨((145,-58,-406),(-10,430,-65),(410,31,142)),4,6,8⟩
/-- Rotation entry 101 in the three-prime certificates modulo 29. -/
def o29_101 : Panels.Entry := ⟨((305,166,262),(-10,-362,241),(310,-175,-250)),4,6,25⟩
/-- Rotation entry 102 in the three-prime certificates modulo 29. -/
def o29_102 : Panels.Entry := ⟨((415,98,86),(10,-310,305),(130,-289,-298)),4,6,27⟩
/-- Rotation entry 103 in the three-prime certificates modulo 29. -/
def o29_103 : Panels.Entry := ⟨((261,0,348),(0,-435,0),(348,0,-261)),0,2,0⟩
/-- Rotation entry 104 in the three-prime certificates modulo 29. -/
def o29_104 : Panels.Entry := ⟨((319,-290,58),(58,145,406),(-290,-290,145)),1,3,0⟩
/-- Rotation entry 105 in the three-prime certificates modulo 29. -/
def o29_105 : Panels.Entry := ⟨((319,-58,-290),(-290,-145,-290),(58,-406,145)),3,1,0⟩
/-- Rotation entry 106 in the three-prime certificates modulo 29. -/
def o29_106 : Panels.Entry := ⟨((319,-58,290),(58,-406,-145),(290,145,-290)),4,1,0⟩
/-- Rotation entry 107 in the three-prime certificates modulo 29. -/
def o29_107 : Panels.Entry := ⟨((315,-300,0),(0,0,435),(-300,-315,0)),0,0,4⟩
/-- Rotation entry 108 in the three-prime certificates modulo 29. -/
def o29_108 : Panels.Entry := ⟨((165,-180,-360),(-360,-240,-45),(-180,315,-240)),0,0,15⟩
/-- Rotation entry 109 in the three-prime certificates modulo 29. -/
def o29_109 : Panels.Entry := ⟨((315,-240,-180),(-180,-360,165),(240,45,360)),0,0,21⟩
/-- Rotation entry 110 in the three-prime certificates modulo 29. -/
def o29_110 : Panels.Entry := ⟨((315,180,-240),(-240,360,-45),(-180,-165,-360)),0,0,25⟩
/-- Rotation entry 111 in the three-prime certificates modulo 29. -/
def o29_111 : Panels.Entry := ⟨((385,-170,-110),(-70,110,-415),(-190,-385,-70)),1,0,7⟩
/-- Rotation entry 112 in the three-prime certificates modulo 29. -/
def o29_112 : Panels.Entry := ⟨((305,-10,-310),(-110,-410,-95),(290,-145,290)),1,0,18⟩
/-- Rotation entry 113 in the three-prime certificates modulo 29. -/
def o29_113 : Panels.Entry := ⟨((175,190,-350),(-250,350,65),(310,175,250)),1,0,24⟩
/-- Rotation entry 114 in the three-prime certificates modulo 29. -/
def o29_114 : Panels.Entry := ⟨((145,-410,10),(-290,-95,310),(290,110,305)),1,0,29⟩
/-- Rotation entry 115 in the three-prime certificates modulo 29. -/
def o29_115 : Panels.Entry := ⟨((415,-10,130),(-10,430,65),(-130,-65,410)),3,0,7⟩
/-- Rotation entry 116 in the three-prime certificates modulo 29. -/
def o29_116 : Panels.Entry := ⟨((305,310,-10),(-290,290,145),(110,-95,410)),3,0,14⟩
/-- Rotation entry 117 in the three-prime certificates modulo 29. -/
def o29_117 : Panels.Entry := ⟨((415,110,-70),(-110,170,-385),(-70,385,190)),4,0,18⟩
/-- Rotation entry 118 in the three-prime certificates modulo 29. -/
def o29_118 : Panels.Entry := ⟨((189,-348,-180),(-300,0,-315),(-252,-261,240)),0,1,3⟩
/-- Rotation entry 119 in the three-prime certificates modulo 29. -/
def o29_119 : Panels.Entry := ⟨((261,0,-348),(-240,-315,-180),(252,-300,189)),0,3,9⟩
/-- Rotation entry 120 in the three-prime certificates modulo 29. -/
def o29_120 : Panels.Entry := ⟨((189,300,-252),(-348,0,-261),(180,-315,-240)),0,3,16⟩
/-- Rotation entry 121 in the three-prime certificates modulo 29. -/
def o29_121 : Panels.Entry := ⟨((381,180,-108),(-108,360,219),(-180,165,-360)),0,3,23⟩
/-- Rotation entry 122 in the three-prime certificates modulo 29. -/
def o29_122 : Panels.Entry := ⟨((261,-348,0),(-252,-189,-300),(240,180,-315)),0,4,5⟩
/-- Rotation entry 123 in the three-prime certificates modulo 29. -/
def o29_123 : Panels.Entry := ⟨((45,240,-360),(144,333,240),(408,-144,-45)),0,4,8⟩
/-- Rotation entry 124 in the three-prime certificates modulo 29. -/
def o29_124 : Panels.Entry := ⟨((333,-144,-240),(-240,45,-360),(-144,-408,45)),0,4,27⟩
/-- Rotation entry 125 in the three-prime certificates modulo 29. -/
def o29_125 : Panels.Entry := ⟨((315,300,0),(-240,252,261),(180,-189,348)),0,5,1⟩
/-- Rotation entry 126 in the three-prime certificates modulo 29. -/
def o29_126 : Panels.Entry := ⟨((165,360,-180),(180,108,381),(360,-219,-108)),0,6,19⟩
/-- Rotation entry 127 in the three-prime certificates modulo 29. -/
def o29_127 : Panels.Entry := ⟨((435,0,0),(0,429,-72),(0,72,429)),0,6,29⟩
/-- Rotation entry 128 in the three-prime certificates modulo 29. -/
def o29_128 : Panels.Entry := ⟨((175,250,310),(-58,-319,290),(394,-158,-95)),1,1,19⟩
/-- Rotation entry 129 in the three-prime certificates modulo 29. -/
def o29_129 : Panels.Entry := ⟨((415,46,-122),(110,95,410),(-70,422,-79)),1,5,20⟩
/-- Rotation entry 130 in the three-prime certificates modulo 29. -/
def o29_130 : Panels.Entry := ⟨((385,-14,202),(-190,-175,350),(-70,398,161)),1,6,16⟩
/-- Rotation entry 131 in the three-prime certificates modulo 29. -/
def o29_131 : Panels.Entry := ⟨((367,-206,110),(-194,-383,-70),(130,10,-415)),2,4,18⟩
/-- Rotation entry 132 in the three-prime certificates modulo 29. -/
def o29_132 : Panels.Entry := ⟨((241,262,-250),(10,-305,-310),(362,-166,175)),2,4,26⟩
/-- Rotation entry 133 in the three-prime certificates modulo 29. -/
def o29_133 : Panels.Entry := ⟨((175,-362,-166),(-250,-241,262),(310,10,305)),2,5,7⟩
/-- Rotation entry 134 in the three-prime certificates modulo 29. -/
def o29_134 : Panels.Entry := ⟨((175,-14,398),(-190,-385,70),(350,-202,-161)),2,5,8⟩
/-- Rotation entry 135 in the three-prime certificates modulo 29. -/
def o29_135 : Panels.Entry := ⟨((145,-254,-322),(-290,-305,110),(-290,178,-271)),2,5,29⟩
/-- Rotation entry 136 in the three-prime certificates modulo 29. -/
def o29_136 : Panels.Entry := ⟨((319,170,-242),(-58,385,194),(290,-110,305)),3,3,30⟩
/-- Rotation entry 137 in the three-prime certificates modulo 29. -/
def o29_137 : Panels.Entry := ⟨((415,-130,10),(-110,-367,-206),(-70,-194,383)),3,5,12⟩
/-- Rotation entry 138 in the three-prime certificates modulo 29. -/
def o29_138 : Panels.Entry := ⟨((305,-242,194),(-110,170,385),(-290,-319,58)),3,5,17⟩
/-- Rotation entry 139 in the three-prime certificates modulo 29. -/
def o29_139 : Panels.Entry := ⟨((271,290,-178),(-110,290,305),(322,-145,254)),4,3,3⟩
/-- Rotation entry 140 in the three-prime certificates modulo 29. -/
def o29_140 : Panels.Entry := ⟨((241,-10,362),(-262,-305,166),(250,-310,-175)),4,3,7⟩
/-- Rotation entry 141 in the three-prime certificates modulo 29. -/
def o29_141 : Panels.Entry := ⟨((305,310,10),(-262,250,241),(166,-175,362)),4,3,13⟩
/-- Rotation entry 142 in the three-prime certificates modulo 29. -/
def o29_142 : Panels.Entry := ⟨((289,98,-310),(-298,-86,-305),(-130,415,10)),4,4,19⟩
/-- Rotation entry 143 in the three-prime certificates modulo 29. -/
def o29_143 : Panels.Entry := ⟨((305,-254,178),(-290,-145,290),(110,322,271)),4,5,9⟩
/-- Rotation entry 144 in the three-prime certificates modulo 29. -/
def o29_144 : Panels.Entry := ⟨((385,-190,-70),(-70,-266,337),(190,287,266)),4,5,28⟩
/-- Rotation entry 145 in the three-prime certificates modulo 29. -/
def o29_145 : Panels.Entry := ⟨((175,362,-166),(-310,10,-305),(250,-241,-262)),4,6,9⟩
/-- Rotation entry 146 in the three-prime certificates modulo 29. -/
def o29_146 : Panels.Entry := ⟨((385,110,170),(-170,374,143),(-110,-193,374)),4,6,12⟩
/-- Rotation entry 147 in the three-prime certificates modulo 29. -/
def o29_147 : Panels.Entry := ⟨((385,-70,-190),(-190,-266,-287),(-70,337,-266)),4,6,26⟩
/-- Rotation entry 148 in the three-prime certificates modulo 29. -/
def o29_148 : Panels.Entry := ⟨((-145,-406,-58),(-290,145,-290),(290,-58,-319)),1,5,0⟩
/-- Rotation entry 149 in the three-prime certificates modulo 29. -/
def o29_149 : Panels.Entry := ⟨((-45,-360,-240),(-240,-180,315),(360,-165,180)),0,0,5⟩
/-- Rotation entry 150 in the three-prime certificates modulo 29. -/
def o29_150 : Panels.Entry := ⟨((-45,240,-360),(240,315,180),(360,-180,-165)),0,0,9⟩
/-- Rotation entry 151 in the three-prime certificates modulo 29. -/
def o29_151 : Panels.Entry := ⟨((435,0,0),(0,300,-315),(0,-315,-300)),0,0,29⟩
/-- Rotation entry 152 in the three-prime certificates modulo 29. -/
def o29_152 : Panels.Entry := ⟨((-95,-110,-410),(-290,-290,145),(310,-305,10)),1,0,11⟩
/-- Rotation entry 153 in the three-prime certificates modulo 29. -/
def o29_153 : Panels.Entry := ⟨((175,-350,190),(-250,65,350),(-310,-250,-175)),1,0,27⟩
/-- Rotation entry 154 in the three-prime certificates modulo 29. -/
def o29_154 : Panels.Entry := ⟨((145,10,-410),(-290,310,-95),(-290,-305,-110)),1,0,30⟩
/-- Rotation entry 155 in the three-prime certificates modulo 29. -/
def o29_155 : Panels.Entry := ⟨((387,-84,-180),(180,315,240),(84,-288,315)),0,1,17⟩
/-- Rotation entry 156 in the three-prime certificates modulo 29. -/
def o29_156 : Panels.Entry := ⟨((45,-360,-240),(-432,-24,-45),(-24,-243,360)),0,4,12⟩
/-- Rotation entry 157 in the three-prime certificates modulo 29. -/
def o29_157 : Panels.Entry := ⟨((189,-252,-300),(180,-240,315),(348,261,0)),0,4,20⟩
/-- Rotation entry 158 in the three-prime certificates modulo 29. -/
def o29_158 : Panels.Entry := ⟨((-3,-396,-180),(-396,-72,165),(-180,165,-360)),0,4,23⟩
/-- Rotation entry 159 in the three-prime certificates modulo 29. -/
def o29_159 : Panels.Entry := ⟨((45,-408,-144),(-240,-144,333),(-360,45,-240)),0,5,19⟩
/-- Rotation entry 160 in the three-prime certificates modulo 29. -/
def o29_160 : Panels.Entry := ⟨((315,240,-180),(0,261,348),(-300,252,-189)),0,5,27⟩
/-- Rotation entry 161 in the three-prime certificates modulo 29. -/
def o29_161 : Panels.Entry := ⟨((435,0,0),(0,432,-51),(0,-51,-432)),0,6,30⟩
/-- Rotation entry 162 in the three-prime certificates modulo 29. -/
def o29_162 : Panels.Entry := ⟨((241,-362,10),(-250,-175,-310),(-262,-166,305)),1,1,12⟩
/-- Rotation entry 163 in the three-prime certificates modulo 29. -/
def o29_163 : Panels.Entry := ⟨((-145,-58,-406),(-10,431,-58),(410,-10,-145)),1,6,1⟩
/-- Rotation entry 164 in the three-prime certificates modulo 29. -/
def o29_164 : Panels.Entry := ⟨((415,130,10),(110,-367,206),(70,-194,-383)),1,6,6⟩
/-- Rotation entry 165 in the three-prime certificates modulo 29. -/
def o29_165 : Panels.Entry := ⟨((-161,-350,-202),(70,190,-385),(398,-175,-14)),2,3,14⟩
/-- Rotation entry 166 in the three-prime certificates modulo 29. -/
def o29_166 : Panels.Entry := ⟨((385,70,-190),(202,-161,350),(14,398,175)),2,4,24⟩
/-- Rotation entry 167 in the three-prime certificates modulo 29. -/
def o29_167 : Panels.Entry := ⟨((305,-178,-254),(-110,271,-322),(290,290,145)),2,5,12⟩
/-- Rotation entry 168 in the three-prime certificates modulo 29. -/
def o29_168 : Panels.Entry := ⟨((175,-98,386),(-350,-239,98),(190,-350,-175)),2,5,20⟩
/-- Rotation entry 169 in the three-prime certificates modulo 29. -/
def o29_169 : Panels.Entry := ⟨((305,194,-242),(290,-58,319),(110,-385,-170)),2,6,14⟩
/-- Rotation entry 170 in the three-prime certificates modulo 29. -/
def o29_170 : Panels.Entry := ⟨((65,142,-406),(-10,-410,-145),(430,-31,58)),3,6,1⟩
/-- Rotation entry 171 in the three-prime certificates modulo 29. -/
def o29_171 : Panels.Entry := ⟨((145,-290,290),(58,-290,-319),(406,145,-58)),2,3,0⟩
/-- Rotation entry 172 in the three-prime certificates modulo 29. -/
def o29_172 : Panels.Entry := ⟨((175,-310,250),(-190,175,350),(-350,-250,-65)),3,0,18⟩
/-- Rotation entry 173 in the three-prime certificates modulo 29. -/
def o29_173 : Panels.Entry := ⟨((175,-190,-350),(250,350,-65),(-310,175,-250)),3,0,26⟩
/-- Rotation entry 174 in the three-prime certificates modulo 29. -/
def o29_174 : Panels.Entry := ⟨((-165,72,-396),(-180,-396,3),(360,-165,-180)),0,6,6⟩
/-- Rotation entry 175 in the three-prime certificates modulo 29. -/
def o29_175 : Panels.Entry := ⟨((95,-46,-422),(-110,415,-70),(-410,-122,-79)),2,6,24⟩
/-- Rotation entry 176 in the three-prime certificates modulo 29. -/
def o29_176 : Panels.Entry := ⟨((385,-202,-14),(190,350,175),(70,161,-398)),3,6,13⟩
/-- Rotation entry 177 in the three-prime certificates modulo 29. -/
def o29_177 : Panels.Entry := ⟨((161,-350,202),(398,175,-14),(70,-190,-385)),4,3,20⟩
/-- Rotation entry 178 in the three-prime certificates modulo 29. -/
def o29_178 : Panels.Entry := ⟨((-145,-290,-290),(-334,-95,262),(238,-310,191)),4,3,24⟩
/-- Rotation entry 179 in the three-prime certificates modulo 29. -/
def o29_179 : Panels.Entry := ⟨((145,290,290),(-58,319,-290),(406,-58,-145)),4,4,0⟩
/-- Rotation entry 180 in the three-prime certificates modulo 29. -/
def o29_180 : Panels.Entry := ⟨((-65,-250,-350),(250,-310,175),(350,175,-190)),3,0,8⟩
/-- Rotation entry 181 in the three-prime certificates modulo 29. -/
def o29_181 : Panels.Entry := ⟨((305,310,10),(-110,95,410),(-290,290,-145)),4,0,13⟩
/-- Rotation entry 182 in the three-prime certificates modulo 29. -/
def o29_182 : Panels.Entry := ⟨((3,-396,-180),(396,-72,165),(180,165,-360)),0,1,26⟩
/-- Rotation entry 183 in the three-prime certificates modulo 29. -/
def o29_183 : Panels.Entry := ⟨((145,334,-238),(-290,262,191),(290,95,310)),2,5,30⟩
/-- Rotation entry 184 in the three-prime certificates modulo 29. -/
def o29_184 : Panels.Entry := ⟨((415,86,98),(-10,-305,310),(-130,298,289)),4,5,24⟩
/-- Rotation entry 185 in the three-prime certificates modulo 29. -/
def o29_185 : Panels.Entry := ⟨((95,418,-74),(-110,-49,-418),(410,-110,-95)),4,6,24⟩
/-- Rotation entry 186 in the three-prime certificates modulo 29. -/
def o29_186 : Panels.Entry := ⟨((315,-180,-240),(180,-165,360),(-240,-360,-45)),0,0,23⟩
/-- Rotation entry 187 in the three-prime certificates modulo 29. -/
def o29_187 : Panels.Entry := ⟨((175,250,310),(-190,350,-175),(350,65,-250)),1,0,19⟩
/-- Rotation entry 188 in the three-prime certificates modulo 29. -/
def o29_188 : Panels.Entry := ⟨((145,10,-410),(-290,-305,-110),(-290,310,-95)),1,0,30⟩
/-- Rotation entry 189 in the three-prime certificates modulo 29. -/
def o29_189 : Panels.Entry := ⟨((415,-70,-110),(70,-190,385),(-110,-385,-170)),3,0,19⟩
/-- Rotation entry 190 in the three-prime certificates modulo 29. -/
def o29_190 : Panels.Entry := ⟨((95,-110,-410),(290,-290,145),(310,305,-10)),4,0,6⟩
/-- Rotation entry 191 in the three-prime certificates modulo 29. -/
def o29_191 : Panels.Entry := ⟨((315,0,-300),(180,348,189),(-240,261,-252)),0,5,3⟩
/-- Rotation entry 192 in the three-prime certificates modulo 29. -/
def o29_192 : Panels.Entry := ⟨((315,300,0),(-180,189,348),(-240,252,-261)),0,6,1⟩
/-- Rotation entry 193 in the three-prime certificates modulo 29. -/
def o29_193 : Panels.Entry := ⟨((385,70,-190),(-70,-337,-266),(-190,266,-287)),2,5,24⟩
/-- Rotation entry 194 in the three-prime certificates modulo 29. -/
def o29_194 : Panels.Entry := ⟨((-45,-408,-144),(240,-144,333),(360,45,-240)),0,5,14⟩
/-- Rotation entry 195 in the three-prime certificates modulo 29. -/
def o29_195 : Panels.Entry := ⟨((65,350,-250),(-430,47,-46),(10,-254,-353)),1,6,12⟩
/-- Rotation entry 196 in the three-prime certificates modulo 29. -/
def o29_196 : Panels.Entry := ⟨((-65,-10,-430),(130,-415,-10),(410,130,-65)),4,0,19⟩
/-- Rotation entry 197 in the three-prime certificates modulo 29. -/
def o29_197 : Panels.Entry := ⟨((175,-190,-350),(-14,-385,202),(-398,-70,-161)),3,3,26⟩
/-- Rotation entry 198 in the three-prime certificates modulo 29. -/
def o29_198 : Panels.Entry := ⟨((145,290,-290),(-58,319,290),(-406,58,-145)),3,4,0⟩
/-- Rotation entry 199 in the three-prime certificates modulo 29. -/
def o29_199 : Panels.Entry := ⟨((165,360,-180),(-180,240,315),(-360,45,-240)),0,0,19⟩
/-- Rotation entry 200 in the three-prime certificates modulo 29. -/
def o29_200 : Panels.Entry := ⟨((-145,-290,-290),(-406,58,145),(-58,319,-290)),4,4,0⟩
/-- Rotation entry 201 in the three-prime certificates modulo 29. -/
def o29_201 : Panels.Entry := ⟨((315,-300,0),(300,315,0),(0,0,-435)),0,0,4⟩
/-- Rotation entry 202 in the three-prime certificates modulo 29. -/
def o29_202 : Panels.Entry := ⟨((315,-240,-180),(240,45,360),(-180,-360,165)),0,0,21⟩
/-- Rotation entry 203 in the three-prime certificates modulo 29. -/
def o29_203 : Panels.Entry := ⟨((315,-180,-240),(180,-165,360),(240,360,45)),0,0,23⟩
/-- Rotation entry 204 in the three-prime certificates modulo 29. -/
def o29_204 : Panels.Entry := ⟨((-65,-410,130),(-430,65,-10),(-10,-130,-415)),1,0,26⟩
/-- Rotation entry 205 in the three-prime certificates modulo 29. -/
def o29_205 : Panels.Entry := ⟨((-145,10,-410),(290,310,-95),(290,-305,-110)),4,0,30⟩
/-- Rotation entry 206 in the three-prime certificates modulo 29. -/
def o29_206 : Panels.Entry := ⟨((219,-108,-360),(360,180,165),(-108,381,-180)),0,1,8⟩
/-- Rotation entry 207 in the three-prime certificates modulo 29. -/
def o29_207 : Panels.Entry := ⟨((3,-180,-396),(-180,360,-165),(-396,-165,72)),0,2,28⟩
/-- Rotation entry 208 in the three-prime certificates modulo 29. -/
def o29_208 : Panels.Entry := ⟨((-165,-360,-180),(-396,180,3),(72,165,-396)),0,3,20⟩
/-- Rotation entry 209 in the three-prime certificates modulo 29. -/
def o29_209 : Panels.Entry := ⟨((165,-396,72),(-180,-3,396),(-360,-180,-165)),0,5,8⟩
/-- Rotation entry 210 in the three-prime certificates modulo 29. -/
def o29_210 : Panels.Entry := ⟨((-45,-432,24),(360,-24,243),(240,-45,-360)),0,5,28⟩
/-- Rotation entry 211 in the three-prime certificates modulo 29. -/
def o29_211 : Panels.Entry := ⟨((353,-250,-46),(254,350,47),(10,-65,430)),1,2,6⟩
/-- Rotation entry 212 in the three-prime certificates modulo 29. -/
def o29_212 : Panels.Entry := ⟨((-95,-410,-110),(74,95,-418),(418,-110,49)),1,2,8⟩
/-- Rotation entry 213 in the three-prime certificates modulo 29. -/
def o29_213 : Panels.Entry := ⟨((271,322,-110),(-290,145,-290),(178,-254,-305)),1,4,18⟩
/-- Rotation entry 214 in the three-prime certificates modulo 29. -/
def o29_214 : Panels.Entry := ⟨((-175,-250,-310),(166,262,-305),(362,-241,-10)),1,4,19⟩
/-- Rotation entry 215 in the three-prime certificates modulo 29. -/
def o29_215 : Panels.Entry := ⟨((175,-310,250),(58,290,319),(394,95,-158)),3,2,18⟩
/-- Rotation entry 216 in the three-prime certificates modulo 29. -/
def o29_216 : Panels.Entry := ⟨((-175,-386,98),(-350,98,-239),(190,-175,-350)),3,6,18⟩
/-- Rotation entry 217 in the three-prime certificates modulo 29. -/
def o29_217 : Panels.Entry := ⟨((415,-130,-10),(86,298,-305),(-98,-289,-310)),4,1,11⟩
/-- Rotation entry 218 in the three-prime certificates modulo 29. -/
def o29_218 : Panels.Entry := ⟨((-79,-122,-410),(70,-415,110),(422,46,-95)),4,1,12⟩
/-- Rotation entry 219 in the three-prime certificates modulo 29. -/
def o29_219 : Panels.Entry := ⟨((49,-418,110),(-418,-74,-95),(110,-95,-410)),4,1,13⟩
/-- Rotation entry 220 in the three-prime certificates modulo 29. -/
def o29_220 : Panels.Entry := ⟨((175,-310,-250),(-166,-305,262),(362,10,241)),4,2,17⟩
/-- Rotation entry 221 in the three-prime certificates modulo 29. -/
def o29_221 : Panels.Entry := ⟨((-193,-110,-374),(-110,-385,170),(374,-170,-143)),4,2,20⟩
/-- Rotation entry 222 in the three-prime certificates modulo 29. -/
def o29_222 : Panels.Entry := ⟨((415,110,-70),(-130,367,-194),(-10,-206,-383)),4,5,18⟩
/-- Rotation entry 223 in the three-prime certificates modulo 29. -/
def o29_223 : Panels.Entry := ⟨((95,-310,-290),(110,305,-290),(-410,10,-145)),2,0,1⟩
/-- Rotation entry 224 in the three-prime certificates modulo 29. -/
def o29_224 : Panels.Entry := ⟨((51,-432,0),(0,0,435),(-432,-51,0)),0,1,1⟩
/-- Rotation entry 225 in the three-prime certificates modulo 29. -/
def o29_225 : Panels.Entry := ⟨((243,24,360),(24,432,-45),(360,-45,-240)),0,1,20⟩
/-- Rotation entry 226 in the three-prime certificates modulo 29. -/
def o29_226 : Panels.Entry := ⟨((165,-360,180),(-72,165,396),(-396,-180,3)),0,3,14⟩
/-- Rotation entry 227 in the three-prime certificates modulo 29. -/
def o29_227 : Panels.Entry := ⟨((257,326,-130),(-26,-143,-410),(350,-250,65)),1,1,16⟩
/-- Rotation entry 228 in the three-prime certificates modulo 29. -/
def o29_228 : Panels.Entry := ⟨((161,-70,398),(202,385,-14),(350,-190,-175)),1,2,12⟩
/-- Rotation entry 229 in the three-prime certificates modulo 29. -/
def o29_229 : Panels.Entry := ⟨((431,-58,-10),(10,145,-410),(-58,-406,-145)),1,4,3⟩
/-- Rotation entry 230 in the three-prime certificates modulo 29. -/
def o29_230 : Panels.Entry := ⟨((65,-130,-410),(-266,-338,65),(-338,241,-130)),2,1,27⟩
/-- Rotation entry 231 in the three-prime certificates modulo 29. -/
def o29_231 : Panels.Entry := ⟨((175,250,-310),(-362,241,-10),(-166,-262,-305)),2,4,20⟩
/-- Rotation entry 232 in the three-prime certificates modulo 29. -/
def o29_232 : Panels.Entry := ⟨((-95,-334,262),(290,145,290),(310,-238,-191)),3,6,16⟩
/-- Rotation entry 233 in the three-prime certificates modulo 29. -/
def o29_233 : Panels.Entry := ⟨((333,-240,-144),(240,360,-45),(-144,45,-408)),0,3,24⟩
/-- Rotation entry 234 in the three-prime certificates modulo 29. -/
def o29_234 : Panels.Entry := ⟨((385,-190,70),(190,287,-266),(70,266,337)),3,6,27⟩
/-- Rotation entry 235 in the three-prime certificates modulo 29. -/
def o29_235 : Panels.Entry := ⟨((-145,-290,-290),(-290,290,-145),(-290,-145,290)),4,0,0⟩
/-- Rotation entry 236 in the three-prime certificates modulo 29. -/
def o29_236 : Panels.Entry := ⟨((-319,-290,-58),(58,-145,406),(290,-290,-145)),3,3,0⟩
/-- Rotation entry 237 in the three-prime certificates modulo 29. -/
def o29_237 : Panels.Entry := ⟨((315,-84,-288),(240,-180,315),(180,387,84)),0,6,12⟩
/-- Rotation entry 238 in the three-prime certificates modulo 29. -/
def o29_238 : Panels.Entry := ⟨((-45,24,-432),(-240,360,45),(-360,-243,24)),0,6,26⟩
/-- Rotation entry 239 in the three-prime certificates modulo 29. -/
def o29_239 : Panels.Entry := ⟨((-65,10,-430),(-142,410,31),(-406,-145,58)),2,3,13⟩
/-- Rotation entry 240 in the three-prime certificates modulo 29. -/
def o29_240 : Panels.Entry := ⟨((65,266,-338),(410,65,130),(130,-338,-241)),2,6,18⟩
/-- Rotation entry 241 in the three-prime certificates modulo 29. -/
def o29_241 : Panels.Entry := ⟨((-165,-360,180),(72,165,396),(396,-180,3)),0,2,19⟩
/-- Rotation entry 242 in the three-prime certificates modulo 29. -/
def o29_242 : Panels.Entry := ⟨((95,110,-410),(422,-70,79),(-46,-415,-122)),2,3,12⟩
/-- Rotation entry 243 in the three-prime certificates modulo 29. -/
def o29_243 : Panels.Entry := ⟨((239,-98,-350),(350,175,190),(98,-386,175)),4,1,7⟩
/-- Rotation entry 244 in the three-prime certificates modulo 29. -/
def o29_244 : Panels.Entry := ⟨((45,-360,-240),(240,-180,315),(-360,-165,180)),0,0,12⟩
/-- Rotation entry 245 in the three-prime certificates modulo 29. -/
def o29_245 : Panels.Entry := ⟨((-257,-130,-326),(-350,65,250),(26,-410,143)),3,2,13⟩
/-- Rotation entry 246 in the three-prime certificates modulo 29. -/
def o29_246 : Panels.Entry := ⟨((51,-432,0),(432,51,0),(0,0,-435)),0,1,1⟩
/-- Rotation entry 247 in the three-prime certificates modulo 29. -/
def o29_247 : Panels.Entry := ⟨((243,-360,24),(360,240,-45),(-24,-45,-432)),0,2,16⟩
/-- Rotation entry 248 in the three-prime certificates modulo 29. -/
def o29_248 : Panels.Entry := ⟨((-165,-180,-360),(-360,-108,219),(-180,381,-108)),0,6,18⟩
/-- Rotation entry 249 in the three-prime certificates modulo 29. -/
def o29_249 : Panels.Entry := ⟨((-65,130,-410),(-338,241,130),(-266,-338,-65)),1,1,28⟩
/-- Rotation entry 250 in the three-prime certificates modulo 29. -/
def o29_250 : Panels.Entry := ⟨((65,-130,-410),(266,338,-65),(-338,241,-130)),2,1,27⟩
/-- Rotation entry 251 in the three-prime certificates modulo 29. -/
def o29_251 : Panels.Entry := ⟨((319,-158,-250),(-58,-394,175),(290,95,310)),2,1,30⟩
/-- Rotation entry 252 in the three-prime certificates modulo 29. -/
def o29_252 : Panels.Entry := ⟨((175,250,-310),(-362,241,-10),(166,262,305)),2,4,20⟩
/-- Rotation entry 253 in the three-prime certificates modulo 29. -/
def o29_253 : Panels.Entry := ⟨((-79,-422,70),(-122,-46,-415),(410,-95,-110)),4,1,27⟩
/-- Rotation entry 254 in the three-prime certificates modulo 29. -/
def o29_254 : Panels.Entry := ⟨((-145,290,-290),(-290,-290,-145),(290,-145,-290)),2,0,0⟩
/-- Rotation entry 255 in the three-prime certificates modulo 29. -/
def o29_255 : Panels.Entry := ⟨((145,-290,-290),(290,290,-145),(290,-145,290)),1,0,0⟩
/-- Rotation entry 256 in the three-prime certificates modulo 29. -/
def o29_256 : Panels.Entry := ⟨((-315,-300,0),(0,0,435),(300,-315,0)),0,0,1⟩
/-- Rotation entry 257 in the three-prime certificates modulo 29. -/
def o29_257 : Panels.Entry := ⟨((415,-10,-130),(130,65,410),(10,-430,65)),4,0,8⟩
/-- Rotation entry 258 in the three-prime certificates modulo 29. -/
def o29_258 : Panels.Entry := ⟨((175,350,-190),(250,65,350),(310,-250,-175)),4,0,22⟩
/-- Rotation entry 259 in the three-prime certificates modulo 29. -/
def o29_259 : Panels.Entry := ⟨((381,-108,-180),(108,-219,360),(-180,-360,-165)),0,4,22⟩
/-- Rotation entry 260 in the three-prime certificates modulo 29. -/
def o29_260 : Panels.Entry := ⟨((145,-410,10),(-58,-31,-430),(406,142,-65)),1,4,29⟩
/-- Rotation entry 261 in the three-prime certificates modulo 29. -/
def o29_261 : Panels.Entry := ⟨((385,-194,58),(-110,-305,-290),(170,242,-319)),1,5,1⟩
/-- Rotation entry 262 in the three-prime certificates modulo 29. -/
def o29_262 : Panels.Entry := ⟨((31,58,-430),(-142,-406,-65),(410,-145,10)),2,1,3⟩
/-- Rotation entry 263 in the three-prime certificates modulo 29. -/
def o29_263 : Panels.Entry := ⟨((145,290,-290),(-322,-110,-271),(254,-305,-178)),3,2,28⟩
/-- Rotation entry 264 in the three-prime certificates modulo 29. -/
def o29_264 : Panels.Entry := ⟨((337,266,-70),(-70,190,385),(-266,287,-190)),4,1,20⟩
/-- Rotation entry 265 in the three-prime certificates modulo 29. -/
def o29_265 : Panels.Entry := ⟨((385,-70,-190),(14,-398,175),(202,161,350)),4,1,26⟩
/-- Rotation entry 266 in the three-prime certificates modulo 29. -/
def o29_266 : Panels.Entry := ⟨((65,410,-130),(-350,-26,-257),(250,-143,-326)),1,6,26⟩
/-- Rotation entry 267 in the three-prime certificates modulo 29. -/
def o29_267 : Panels.Entry := ⟨((65,250,-350),(-410,143,26),(130,326,257)),4,6,7⟩
/-- Rotation entry 268 in the three-prime certificates modulo 29. -/
def o29_268 : Panels.Entry := ⟨((65,-10,-430),(-130,-415,-10),(-410,130,-65)),1,0,14⟩
/-- Rotation entry 269 in the three-prime certificates modulo 29. -/
def o29_269 : Panels.Entry := ⟨((-165,360,-180),(180,240,315),(360,45,-240)),0,0,14⟩
/-- Rotation entry 270 in the three-prime certificates modulo 29. -/
def o29_270 : Panels.Entry := ⟨((305,-110,-290),(178,-271,290),(254,322,145)),4,1,1⟩
/-- Rotation entry 271 in the three-prime certificates modulo 29. -/
def o29_271 : Panels.Entry := ⟨((175,-310,-250),(394,95,158),(-58,-290,319)),4,3,17⟩
/-- Rotation entry 272 in the three-prime certificates modulo 29. -/
def o29_272 : Panels.Entry := ⟨((271,110,322),(-178,-305,254),(290,-290,-145)),3,3,14⟩
/-- Rotation entry 273 in the three-prime certificates modulo 29. -/
def o29_273 : Panels.Entry := ⟨((-95,-394,-158),(310,-175,250),(290,58,-319)),3,6,26⟩
/-- Rotation entry 274 in the three-prime certificates modulo 29. -/
def o29_274 : Panels.Entry := ⟨((95,410,-110),(310,10,305),(290,-145,-290)),2,0,7⟩
/-- Rotation entry 275 in the three-prime certificates modulo 29. -/
def o29_275 : Panels.Entry := ⟨((-65,-430,10),(-130,10,-415),(410,-65,-130)),3,0,15⟩
/-- Rotation entry 276 in the three-prime certificates modulo 29. -/
def o29_276 : Panels.Entry := ⟨((333,144,-240),(-240,-45,-360),(144,-408,-45)),0,1,21⟩
/-- Rotation entry 277 in the three-prime certificates modulo 29. -/
def o29_277 : Panels.Entry := ⟨((315,-180,240),(84,387,180),(-288,-84,315)),0,1,24⟩
/-- Rotation entry 278 in the three-prime certificates modulo 29. -/
def o29_278 : Panels.Entry := ⟨((-3,-180,-396),(180,360,-165),(396,-165,72)),0,3,21⟩
/-- Rotation entry 279 in the three-prime certificates modulo 29. -/
def o29_279 : Panels.Entry := ⟨((381,-180,-108),(180,165,360),(108,360,-219)),0,3,25⟩
/-- Rotation entry 280 in the three-prime certificates modulo 29. -/
def o29_280 : Panels.Entry := ⟨((-165,-396,72),(180,-3,396),(360,-180,-165)),0,5,9⟩
/-- Rotation entry 281 in the three-prime certificates modulo 29. -/
def o29_281 : Panels.Entry := ⟨((45,-432,24),(-360,-24,243),(-240,-45,-360)),0,5,21⟩
/-- Rotation entry 282 in the three-prime certificates modulo 29. -/
def o29_282 : Panels.Entry := ⟨((95,-262,334),(-290,-290,-145),(310,-191,-238)),2,5,19⟩
/-- Rotation entry 283 in the three-prime certificates modulo 29. -/
def o29_283 : Panels.Entry := ⟨((415,46,122),(-70,422,79),(-110,-95,410)),2,6,19⟩
/-- Rotation entry 284 in the three-prime certificates modulo 29. -/
def o29_284 : Panels.Entry := ⟨((305,-290,110),(-178,-290,-271),(-254,-145,322)),3,3,3⟩
/-- Rotation entry 285 in the three-prime certificates modulo 29. -/
def o29_285 : Panels.Entry := ⟨((143,-374,170),(-170,110,385),(-374,-193,-110)),3,4,25⟩
/-- Rotation entry 286 in the three-prime certificates modulo 29. -/
def o29_286 : Panels.Entry := ⟨((415,122,46),(70,-79,-422),(110,-410,95)),3,5,16⟩
/-- Rotation entry 287 in the three-prime certificates modulo 29. -/
def o29_287 : Panels.Entry := ⟨((415,-70,-110),(130,194,367),(10,383,-206)),3,5,19⟩
/-- Rotation entry 288 in the three-prime certificates modulo 29. -/
def o29_288 : Panels.Entry := ⟨((143,-26,-410),(250,350,65),(326,-257,130)),4,1,25⟩
/-- Rotation entry 289 in the three-prime certificates modulo 29. -/
def o29_289 : Panels.Entry := ⟨((385,-190,-70),(202,350,161),(-14,-175,398)),4,2,28⟩
/-- Rotation entry 290 in the three-prime certificates modulo 29. -/
def o29_290 : Panels.Entry := ⟨((305,-86,298),(-310,-98,289),(-10,415,130)),4,6,21⟩
/-- Rotation entry 291 in the three-prime certificates modulo 29. -/
def o29_291 : Panels.Entry := ⟨((145,-290,290),(-406,-145,58),(-58,290,319)),2,3,0⟩
/-- Rotation entry 292 in the three-prime certificates modulo 29. -/
def o29_292 : Panels.Entry := ⟨((-165,-360,-180),(-396,180,3),(-72,-165,396)),0,3,20⟩
/-- Rotation entry 293 in the three-prime certificates modulo 29. -/
def o29_293 : Panels.Entry := ⟨((175,-398,14),(350,161,202),(-190,-70,385)),2,6,6⟩
/-- Rotation entry 294 in the three-prime certificates modulo 29. -/
def o29_294 : Panels.Entry := ⟨((95,-334,262),(-290,145,290),(-310,-238,-191)),2,6,17⟩
/-- Rotation entry 295 in the three-prime certificates modulo 29. -/
def o29_295 : Panels.Entry := ⟨((-193,-374,-110),(-374,143,170),(110,-170,385)),4,1,18⟩
/-- Rotation entry 296 in the three-prime certificates modulo 29. -/
def o29_296 : Panels.Entry := ⟨((143,-326,250),(-26,257,350),(-410,-130,65)),4,1,19⟩
/-- Rotation entry 297 in the three-prime certificates modulo 29. -/
def o29_297 : Panels.Entry := ⟨((47,-350,-254),(-46,250,-353),(-430,-65,10)),4,2,23⟩
/-- Rotation entry 298 in the three-prime certificates modulo 29. -/
def o29_298 : Panels.Entry := ⟨((-305,-310,-10),(86,-98,415),(298,-289,-130)),4,4,13⟩
/-- Rotation entry 299 in the three-prime certificates modulo 29. -/
def o29_299 : Panels.Entry := ⟨((-315,-180,-240),(-180,-165,360),(240,-360,-45)),0,0,26⟩
/-- Rotation entry 300 in the three-prime certificates modulo 29. -/
def o29_300 : Panels.Entry := ⟨((-145,-406,58),(-410,145,-10),(10,58,431)),2,6,3⟩
/-- Rotation entry 301 in the three-prime certificates modulo 29. -/
def o29_301 : Panels.Entry := ⟨((65,-410,-130),(250,143,-326),(350,-26,257)),3,5,24⟩
/-- Rotation entry 302 in the three-prime certificates modulo 29. -/
def o29_302 : Panels.Entry := ⟨((319,290,-58),(-290,290,-145),(-58,145,406)),4,2,0⟩
/-- Rotation entry 303 in the three-prime certificates modulo 29. -/
def o29_303 : Panels.Entry := ⟨((305,110,290),(10,-410,145),(310,-95,-290)),1,0,4⟩
/-- Rotation entry 304 in the three-prime certificates modulo 29. -/
def o29_304 : Panels.Entry := ⟨((243,360,24),(-360,240,45),(24,-45,432)),0,2,18⟩
/-- Rotation entry 305 in the three-prime certificates modulo 29. -/
def o29_305 : Panels.Entry := ⟨((381,-108,-180),(-180,-360,-165),(108,-219,360)),0,4,22⟩
/-- Rotation entry 306 in the three-prime certificates modulo 29. -/
def o29_306 : Panels.Entry := ⟨((305,290,110),(-254,145,322),(-178,290,-271)),1,3,3⟩
/-- Rotation entry 307 in the three-prime certificates modulo 29. -/
def o29_307 : Panels.Entry := ⟨((415,130,-10),(98,-289,310),(-86,298,305)),2,4,5⟩
/-- Rotation entry 308 in the three-prime certificates modulo 29. -/
def o29_308 : Panels.Entry := ⟨((47,254,-350),(46,-353,-250),(430,10,65)),2,4,27⟩
/-- Rotation entry 309 in the three-prime certificates modulo 29. -/
def o29_309 : Panels.Entry := ⟨((385,-110,170),(-170,-374,143),(110,-193,-374)),2,5,6⟩
/-- Rotation entry 310 in the three-prime certificates modulo 29. -/
def o29_310 : Panels.Entry := ⟨((385,-14,-202),(70,-398,161),(-190,-175,-350)),2,5,15⟩
/-- Rotation entry 311 in the three-prime certificates modulo 29. -/
def o29_311 : Panels.Entry := ⟨((241,-10,-362),(-262,-305,-166),(-250,310,-175)),3,2,8⟩
/-- Rotation entry 312 in the three-prime certificates modulo 29. -/
def o29_312 : Panels.Entry := ⟨((289,-310,-98),(130,-10,415),(298,305,-86)),3,2,15⟩
/-- Rotation entry 313 in the three-prime certificates modulo 29. -/
def o29_313 : Panels.Entry := ⟨((145,410,10),(-406,145,-58),(58,-10,-431)),3,2,30⟩
/-- Rotation entry 314 in the three-prime certificates modulo 29. -/
def o29_314 : Panels.Entry := ⟨((287,-266,-190),(-190,70,-385),(266,337,-70)),3,4,11⟩
/-- Rotation entry 315 in the three-prime certificates modulo 29. -/
def o29_315 : Panels.Entry := ⟨((353,10,-254),(46,-430,47),(-250,-65,-350)),4,3,22⟩
/-- Rotation entry 316 in the three-prime certificates modulo 29. -/
def o29_316 : Panels.Entry := ⟨((305,-290,-110),(-194,-58,-385),(242,319,-170)),4,4,2⟩
/-- Rotation entry 317 in the three-prime certificates modulo 29. -/
def o29_317 : Panels.Entry := ⟨((-65,350,-250),(-130,-257,-326),(410,-26,-143)),4,5,5⟩
/-- Rotation entry 318 in the three-prime certificates modulo 29. -/
def o29_318 : Panels.Entry := ⟨((415,-130,-10),(-70,-194,-383),(110,367,-206)),4,6,11⟩
/-- Rotation entry 319 in the three-prime certificates modulo 29. -/
def o29_319 : Panels.Entry := ⟨((45,360,-240),(-360,165,180),(-240,-180,-315)),0,0,6⟩
/-- Rotation entry 320 in the three-prime certificates modulo 29. -/
def o29_320 : Panels.Entry := ⟨((45,240,-360),(-240,315,180),(-360,-180,-165)),0,0,8⟩
/-- Rotation entry 321 in the three-prime certificates modulo 29. -/
def o29_321 : Panels.Entry := ⟨((315,240,180),(288,-315,-84),(84,180,-387)),0,3,28⟩
/-- Rotation entry 322 in the three-prime certificates modulo 29. -/
def o29_322 : Panels.Entry := ⟨((261,-348,0),(252,189,300),(240,180,-315)),0,4,5⟩
/-- Rotation entry 323 in the three-prime certificates modulo 29. -/
def o29_323 : Panels.Entry := ⟨((-45,360,-240),(-432,-24,45),(-24,-243,-360)),0,4,11⟩
/-- Rotation entry 324 in the three-prime certificates modulo 29. -/
def o29_324 : Panels.Entry := ⟨((435,0,0),(0,-429,-72),(0,72,-429)),0,5,30⟩
/-- Rotation entry 325 in the three-prime certificates modulo 29. -/
def o29_325 : Panels.Entry := ⟨((-95,310,-290),(-394,-175,-58),(158,-250,-319)),1,3,1⟩
/-- Rotation entry 326 in the three-prime certificates modulo 29. -/
def o29_326 : Panels.Entry := ⟨((191,-310,-238),(262,-95,334),(290,290,-145)),1,3,11⟩
/-- Rotation entry 327 in the three-prime certificates modulo 29. -/
def o29_327 : Panels.Entry := ⟨((65,250,-350),(250,-310,-175),(350,175,190)),4,0,7⟩
/-- Rotation entry 328 in the three-prime certificates modulo 29. -/
def o29_328 : Panels.Entry := ⟨((415,-70,110),(70,-190,-385),(110,385,-170)),4,0,20⟩
/-- Rotation entry 329 in the three-prime certificates modulo 29. -/
def o29_329 : Panels.Entry := ⟨((315,-240,180),(84,-180,-387),(288,315,-84)),0,3,22⟩
/-- Rotation entry 330 in the three-prime certificates modulo 29. -/
def o29_330 : Panels.Entry := ⟨((65,10,-430),(350,-254,47),(250,353,46)),3,6,20⟩
/-- Rotation entry 331 in the three-prime certificates modulo 29. -/
def o29_331 : Panels.Entry := ⟨((-145,406,-58),(290,145,290),(290,58,-319)),3,6,0⟩
/-- Rotation entry 332 in the three-prime certificates modulo 29. -/
def o29_332 : Panels.Entry := ⟨((383,-10,206),(194,-130,-367),(70,415,-110)),1,3,5⟩
/-- Rotation entry 333 in the three-prime certificates modulo 29. -/
def o29_333 : Panels.Entry := ⟨((-143,250,-326),(-410,-65,130),(-26,-350,-257)),1,3,17⟩
/-- Rotation entry 334 in the three-prime certificates modulo 29. -/
def o29_334 : Panels.Entry := ⟨((95,74,-418),(110,-418,-49),(-410,-95,-110)),1,5,22⟩
/-- Rotation entry 335 in the three-prime certificates modulo 29. -/
def o29_335 : Panels.Entry := ⟨((-145,-254,-322),(290,-305,110),(290,178,-271)),3,5,29⟩
/-- Rotation entry 336 in the three-prime certificates modulo 29. -/
def o29_336 : Panels.Entry := ⟨((287,-266,190),(266,337,70),(190,-70,-385)),4,4,12⟩
/-- Rotation entry 337 in the three-prime certificates modulo 29. -/
def o29_337 : Panels.Entry := ⟨((-161,398,-70),(-350,-175,-190),(202,14,-385)),4,4,7⟩
/-- Rotation entry 338 in the three-prime certificates modulo 29. -/
def o29_338 : Panels.Entry := ⟨((175,398,14),(-190,70,385),(-350,161,-202)),4,5,12⟩
/-- Rotation entry 339 in the three-prime certificates modulo 29. -/
def o29_339 : Panels.Entry := ⟨((-145,58,-406),(-290,-319,58),(-290,290,145)),3,5,0⟩
/-- Rotation entry 340 in the three-prime certificates modulo 29. -/
def o29_340 : Panels.Entry := ⟨((-95,290,-310),(-110,290,305),(-410,-145,-10)),4,0,3⟩
/-- Rotation entry 341 in the three-prime certificates modulo 29. -/
def o29_341 : Panels.Entry := ⟨((241,250,262),(-362,175,166),(10,310,-305)),1,3,22⟩
/-- Rotation entry 342 in the three-prime certificates modulo 29. -/
def o29_342 : Panels.Entry := ⟨((-175,-58,-394),(-250,-319,158),(310,-290,-95)),1,5,3⟩
/-- Rotation entry 343 in the three-prime certificates modulo 29. -/
def o29_343 : Panels.Entry := ⟨((95,290,-310),(110,290,305),(410,-145,-10)),1,0,2⟩
/-- Rotation entry 344 in the three-prime certificates modulo 29. -/
def o29_344 : Panels.Entry := ⟨((-145,10,-410),(290,-305,-110),(290,310,-95)),4,0,30⟩
/-- Rotation entry 345 in the three-prime certificates modulo 29. -/
def o29_345 : Panels.Entry := ⟨((429,0,-72),(72,0,429),(0,-435,0)),0,3,2⟩
/-- Rotation entry 346 in the three-prime certificates modulo 29. -/
def o29_346 : Panels.Entry := ⟨((-175,350,-190),(-14,202,385),(398,161,-70)),1,4,27⟩
/-- Rotation entry 347 in the three-prime certificates modulo 29. -/
def o29_347 : Panels.Entry := ⟨((-175,398,14),(190,70,385),(350,161,-202)),1,5,5⟩
/-- Rotation entry 348 in the three-prime certificates modulo 29. -/
def o29_348 : Panels.Entry := ⟨((175,166,-362),(-310,305,-10),(-250,-262,-241)),1,5,11⟩
/-- Rotation entry 349 in the three-prime certificates modulo 29. -/
def o29_349 : Panels.Entry := ⟨((-95,110,-410),(-422,-70,79),(-46,415,122)),3,2,5⟩
/-- Rotation entry 350 in the three-prime certificates modulo 29. -/
def o29_350 : Panels.Entry := ⟨((-95,158,-394),(-310,250,175),(290,319,58)),4,6,22⟩
/-- Rotation entry 351 in the three-prime certificates modulo 29. -/
def o29_351 : Panels.Entry := ⟨((319,-170,-242),(-290,-110,-305),(-58,-385,194)),1,3,29⟩
/-- Rotation entry 352 in the three-prime certificates modulo 29. -/
def o29_352 : Panels.Entry := ⟨((-145,410,-10),(-406,-142,65),(-58,-31,-430)),1,4,29⟩
/-- Rotation entry 353 in the three-prime certificates modulo 29. -/
def o29_353 : Panels.Entry := ⟨((65,266,338),(130,-338,241),(410,65,-130)),1,5,17⟩
/-- Rotation entry 354 in the three-prime certificates modulo 29. -/
def o29_354 : Panels.Entry := ⟨((-175,350,-190),(-250,65,350),(-310,-250,-175)),1,0,27⟩
/-- Rotation entry 355 in the three-prime certificates modulo 29. -/
def o29_355 : Panels.Entry := ⟨((175,386,98),(190,-175,350),(-350,98,239)),4,5,17⟩
/-- Rotation entry 356 in the three-prime certificates modulo 29. -/
def o29_356 : Panels.Entry := ⟨((145,406,-58),(-290,145,290),(-290,58,-319)),2,6,0⟩
/-- Rotation entry 357 in the three-prime certificates modulo 29. -/
def o29_357 : Panels.Entry := ⟨((175,310,-250),(190,175,350),(350,-250,-65)),2,0,15⟩
/-- Rotation entry 358 in the three-prime certificates modulo 29. -/
def o29_358 : Panels.Entry := ⟨((305,10,310),(-290,-145,290),(-110,410,95)),4,0,15⟩
/-- Rotation entry 359 in the three-prime certificates modulo 29. -/
def o29_359 : Panels.Entry := ⟨((315,288,-84),(-180,84,-387),(-240,315,180)),0,6,8⟩
/-- Rotation entry 360 in the three-prime certificates modulo 29. -/
def o29_360 : Panels.Entry := ⟨((165,360,180),(-360,45,240),(180,-240,315)),0,0,20⟩
/-- Rotation entry 361 in the three-prime certificates modulo 29. -/
def o29_361 : Panels.Entry := ⟨((-65,350,250),(-250,175,-310),(350,190,-175)),3,0,6⟩
/-- Rotation entry 362 in the three-prime certificates modulo 29. -/
def o29_362 : Panels.Entry := ⟨((219,108,-360),(108,381,180),(360,-180,165)),0,4,10⟩
/-- Rotation entry 363 in the three-prime certificates modulo 29. -/
def o29_363 : Panels.Entry := ⟨((387,84,-180),(180,-315,240),(-84,-288,-315)),0,4,15⟩
/-- Rotation entry 364 in the three-prime certificates modulo 29. -/
def o29_364 : Panels.Entry := ⟨((165,396,72),(180,-3,-396),(360,-180,165)),0,6,10⟩
/-- Rotation entry 365 in the three-prime certificates modulo 29. -/
def o29_365 : Panels.Entry := ⟨((145,290,-290),(-238,-191,-310),(-334,262,95)),3,4,28⟩
/-- Rotation entry 366 in the three-prime certificates modulo 29. -/
def o29_366 : Panels.Entry := ⟨((45,360,240),(-408,-45,144),(144,-240,333)),0,3,5⟩
/-- Rotation entry 367 in the three-prime certificates modulo 29. -/
def o29_367 : Panels.Entry := ⟨((3,396,-180),(-396,-72,-165),(180,-165,-360)),0,4,24⟩
/-- Rotation entry 368 in the three-prime certificates modulo 29. -/
def o29_368 : Panels.Entry := ⟨((385,-190,70),(-14,-175,-398),(-202,-350,161)),3,3,27⟩
/-- Rotation entry 369 in the three-prime certificates modulo 29. -/
def o29_369 : Panels.Entry := ⟨((31,-410,142),(58,145,406),(430,10,-65)),1,3,28⟩
/-- Rotation entry 370 in the three-prime certificates modulo 29. -/
def o29_370 : Panels.Entry := ⟨((-145,290,290),(290,-145,290),(-290,-290,145)),1,0,0⟩
/-- Rotation entry 371 in the three-prime certificates modulo 29. -/
def o29_371 : Panels.Entry := ⟨((-261,348,0),(348,261,0),(0,0,435)),0,4,0⟩
/-- Rotation entry 372 in the three-prime certificates modulo 29. -/
def o29_372 : Panels.Entry := ⟨((-435,0,0),(0,-261,-348),(0,-348,261)),0,5,0⟩
/-- Rotation entry 373 in the three-prime certificates modulo 29. -/
def o29_373 : Panels.Entry := ⟨((-165,180,360),(180,-315,240),(-360,-240,-45)),0,0,15⟩
/-- Rotation entry 374 in the three-prime certificates modulo 29. -/
def o29_374 : Panels.Entry := ⟨((-315,-240,180),(240,-45,360),(-180,360,165)),0,0,27⟩
/-- Rotation entry 375 in the three-prime certificates modulo 29. -/
def o29_375 : Panels.Entry := ⟨((-415,-130,10),(130,-410,65),(10,-65,-430)),2,0,5⟩
/-- Rotation entry 376 in the three-prime certificates modulo 29. -/
def o29_376 : Panels.Entry := ⟨((-385,-170,110),(-70,-110,-415),(-190,385,-70)),3,0,9⟩
/-- Rotation entry 377 in the three-prime certificates modulo 29. -/
def o29_377 : Panels.Entry := ⟨((-65,410,130),(-10,130,-415),(-430,-65,-10)),3,0,24⟩
/-- Rotation entry 378 in the three-prime certificates modulo 29. -/
def o29_378 : Panels.Entry := ⟨((-95,410,110),(290,145,-290),(-310,10,-305)),4,0,9⟩
/-- Rotation entry 379 in the three-prime certificates modulo 29. -/
def o29_379 : Panels.Entry := ⟨((-175,310,250),(350,250,-65),(-190,175,-350)),4,0,17⟩
/-- Rotation entry 380 in the three-prime certificates modulo 29. -/
def o29_380 : Panels.Entry := ⟨((-189,348,-180),(-252,-261,-240),(-300,0,315)),0,1,2⟩
/-- Rotation entry 381 in the three-prime certificates modulo 29. -/
def o29_381 : Panels.Entry := ⟨((-219,108,360),(360,180,165),(-108,381,-180)),0,1,8⟩
/-- Rotation entry 382 in the three-prime certificates modulo 29. -/
def o29_382 : Panels.Entry := ⟨((-243,-24,360),(360,-45,240),(24,432,45)),0,1,19⟩
/-- Rotation entry 383 in the three-prime certificates modulo 29. -/
def o29_383 : Panels.Entry := ⟨((-315,180,240),(288,84,315),(84,387,-180)),0,1,23⟩
/-- Rotation entry 384 in the three-prime certificates modulo 29. -/
def o29_384 : Panels.Entry := ⟨((-429,0,-72),(72,0,-429),(0,-435,0)),0,2,3⟩
/-- Rotation entry 385 in the three-prime certificates modulo 29. -/
def o29_385 : Panels.Entry := ⟨((-387,-180,84),(84,-315,-288),(-180,240,-315)),0,2,20⟩
/-- Rotation entry 386 in the three-prime certificates modulo 29. -/
def o29_386 : Panels.Entry := ⟨((-261,0,348),(240,-315,180),(252,300,189)),0,3,7⟩
/-- Rotation entry 387 in the three-prime certificates modulo 29. -/
def o29_387 : Panels.Entry := ⟨((-45,144,408),(240,-333,144),(-360,-240,45)),0,6,16⟩
/-- Rotation entry 388 in the three-prime certificates modulo 29. -/
def o29_388 : Panels.Entry := ⟨((-315,240,180),(300,252,189),(0,261,-348)),0,6,21⟩
/-- Rotation entry 389 in the three-prime certificates modulo 29. -/
def o29_389 : Panels.Entry := ⟨((-315,180,-240),(300,189,-252),(0,348,261)),0,6,24⟩
/-- Rotation entry 390 in the three-prime certificates modulo 29. -/
def o29_390 : Panels.Entry := ⟨((-191,262,290),(310,-95,290),(238,334,-145)),2,1,4⟩
/-- Rotation entry 391 in the three-prime certificates modulo 29. -/
def o29_391 : Panels.Entry := ⟨((-95,310,290),(394,175,-58),(-158,250,-319)),2,2,1⟩
/-- Rotation entry 392 in the three-prime certificates modulo 29. -/
def o29_392 : Panels.Entry := ⟨((-383,10,206),(-70,-415,-110),(194,-130,367)),2,2,6⟩
/-- Rotation entry 393 in the three-prime certificates modulo 29. -/
def o29_393 : Panels.Entry := ⟨((-143,250,326),(26,350,-257),(-410,-65,-130)),2,2,18⟩
/-- Rotation entry 394 in the three-prime certificates modulo 29. -/
def o29_394 : Panels.Entry := ⟨((-161,70,398),(350,-190,175),(202,385,14)),2,3,11⟩
/-- Rotation entry 395 in the three-prime certificates modulo 29. -/
def o29_395 : Panels.Entry := ⟨((-415,-46,-122),(110,95,-410),(-70,422,79)),2,6,19⟩
/-- Rotation entry 396 in the three-prime certificates modulo 29. -/
def o29_396 : Panels.Entry := ⟨((-143,326,250),(410,130,65),(26,-257,350)),3,1,20⟩
/-- Rotation entry 397 in the three-prime certificates modulo 29. -/
def o29_397 : Panels.Entry := ⟨((-175,190,350),(386,175,98),(98,-350,239)),3,2,26⟩
/-- Rotation entry 398 in the three-prime certificates modulo 29. -/
def o29_398 : Panels.Entry := ⟨((-431,-10,-58),(58,-145,-406),(10,410,-145)),4,2,1⟩
/-- Rotation entry 399 in the three-prime certificates modulo 29. -/
def o29_399 : Panels.Entry := ⟨((-367,-110,-206),(130,-415,-10),(-194,-70,383)),4,2,19⟩
/-- Rotation entry 400 in the three-prime certificates modulo 29. -/
def o29_400 : Panels.Entry := ⟨((-95,110,410),(46,-415,122),(-422,-70,-79)),4,3,6⟩
/-- Rotation entry 401 in the three-prime certificates modulo 29. -/
def o29_401 : Panels.Entry := ⟨((-257,-130,326),(350,-65,250),(-26,410,143)),4,3,14⟩
/-- Rotation entry 402 in the three-prime certificates modulo 29. -/
def o29_402 : Panels.Entry := ⟨((-289,310,-98),(130,-10,-415),(298,305,86)),4,3,16⟩
/-- Rotation entry 403 in the three-prime certificates modulo 29. -/
def o29_403 : Panels.Entry := ⟨((-415,-110,70),(122,-410,79),(-46,-95,-422)),4,3,18⟩
/-- Rotation entry 404 in the three-prime certificates modulo 29. -/
def o29_404 : Panels.Entry := ⟨((-383,-70,194),(10,-415,-130),(-206,110,-367)),4,3,21⟩
/-- Rotation entry 405 in the three-prime certificates modulo 29. -/
def o29_405 : Panels.Entry := ⟨((-65,410,-130),(338,130,241),(-266,65,338)),4,3,23⟩
/-- Rotation entry 406 in the three-prime certificates modulo 29. -/
def o29_406 : Panels.Entry := ⟨((-367,130,-194),(206,10,-383),(110,415,70)),4,3,26⟩
/-- Rotation entry 407 in the three-prime certificates modulo 29. -/
def o29_407 : Panels.Entry := ⟨((-175,394,58),(310,95,290),(-250,-158,319)),4,6,1⟩
/-- Rotation entry 408 in the three-prime certificates modulo 29. -/
def o29_408 : Panels.Entry := ⟨((-415,70,-110),(-10,-383,-206),(-130,-194,367)),4,6,20⟩
/-- Rotation entry 409 in the three-prime certificates modulo 29. -/
def o29_409 : Panels.Entry := ⟨((-435,0,0),(0,0,-435),(0,435,0)),0,0,0⟩
/-- Rotation entry 410 in the three-prime certificates modulo 29. -/
def o29_410 : Panels.Entry := ⟨((-315,0,300),(0,435,0),(-300,0,-315)),0,0,3⟩
/-- Rotation entry 411 in the three-prime certificates modulo 29. -/
def o29_411 : Panels.Entry := ⟨((-45,-240,-360),(360,180,-165),(-240,315,-180)),0,0,7⟩
/-- Rotation entry 412 in the three-prime certificates modulo 29. -/
def o29_412 : Panels.Entry := ⟨((-385,110,-170),(70,415,110),(-190,-70,385)),2,0,6⟩
/-- Rotation entry 413 in the three-prime certificates modulo 29. -/
def o29_413 : Panels.Entry := ⟨((-385,170,-110),(190,385,-70),(-70,110,415)),2,0,8⟩
/-- Rotation entry 414 in the three-prime certificates modulo 29. -/
def o29_414 : Panels.Entry := ⟨((-65,-350,-250),(250,175,-310),(-350,190,-175)),2,0,11⟩
/-- Rotation entry 415 in the three-prime certificates modulo 29. -/
def o29_415 : Panels.Entry := ⟨((-415,-110,-70),(-110,170,385),(70,-385,190)),3,0,17⟩
/-- Rotation entry 416 in the three-prime certificates modulo 29. -/
def o29_416 : Panels.Entry := ⟨((-175,-350,-190),(310,-250,175),(250,65,-350)),3,0,21⟩
/-- Rotation entry 417 in the three-prime certificates modulo 29. -/
def o29_417 : Panels.Entry := ⟨((-385,190,-70),(110,70,-415),(-170,-385,-110)),3,0,27⟩
/-- Rotation entry 418 in the three-prime certificates modulo 29. -/
def o29_418 : Panels.Entry := ⟨((-145,-290,-290),(-10,-305,310),(-410,110,95)),4,0,24⟩
/-- Rotation entry 419 in the three-prime certificates modulo 29. -/
def o29_419 : Panels.Entry := ⟨((-385,190,70),(170,385,-110),(-110,-70,-415)),4,0,28⟩
/-- Rotation entry 420 in the three-prime certificates modulo 29. -/
def o29_420 : Panels.Entry := ⟨((-165,180,-360),(396,3,-180),(-72,-396,-165)),0,1,16⟩
/-- Rotation entry 421 in the three-prime certificates modulo 29. -/
def o29_421 : Panels.Entry := ⟨((-381,-108,180),(108,219,360),(-180,360,-165)),0,1,28⟩
/-- Rotation entry 422 in the three-prime certificates modulo 29. -/
def o29_422 : Panels.Entry := ⟨((-261,-240,252),(0,315,300),(-348,180,-189)),0,2,29⟩
/-- Rotation entry 423 in the three-prime certificates modulo 29. -/
def o29_423 : Panels.Entry := ⟨((-189,252,-300),(180,-240,-315),(-348,-261,0)),0,4,19⟩
/-- Rotation entry 424 in the three-prime certificates modulo 29. -/
def o29_424 : Panels.Entry := ⟨((-261,-252,-240),(348,-189,-180),(0,-300,315)),0,4,29⟩
/-- Rotation entry 425 in the three-prime certificates modulo 29. -/
def o29_425 : Panels.Entry := ⟨((-315,84,-288),(180,387,-84),(-240,180,315)),0,5,11⟩
/-- Rotation entry 426 in the three-prime certificates modulo 29. -/
def o29_426 : Panels.Entry := ⟨((-165,-72,-396),(360,165,-180),(180,-396,-3)),0,5,12⟩
/-- Rotation entry 427 in the three-prime certificates modulo 29. -/
def o29_427 : Panels.Entry := ⟨((-315,180,240),(0,-348,261),(-300,-189,-252)),0,5,23⟩
/-- Rotation entry 428 in the three-prime certificates modulo 29. -/
def o29_428 : Panels.Entry := ⟨((-45,-24,-432),(360,-243,-24),(-240,-360,45)),0,5,24⟩
/-- Rotation entry 429 in the three-prime certificates modulo 29. -/
def o29_429 : Panels.Entry := ⟨((-45,24,-432),(240,-360,-45),(-360,-243,24)),0,6,26⟩
/-- Rotation entry 430 in the three-prime certificates modulo 29. -/
def o29_430 : Panels.Entry := ⟨((-305,-110,-290),(242,170,-319),(-194,385,58)),1,2,4⟩
/-- Rotation entry 431 in the three-prime certificates modulo 29. -/
def o29_431 : Panels.Entry := ⟨((-257,-350,-26),(326,-250,143),(130,-65,-410)),1,2,9⟩
/-- Rotation entry 432 in the three-prime certificates modulo 29. -/
def o29_432 : Panels.Entry := ⟨((-383,70,-194),(206,110,-367),(10,415,130)),1,2,28⟩
/-- Rotation entry 433 in the three-prime certificates modulo 29. -/
def o29_433 : Panels.Entry := ⟨((-145,-406,-58),(410,-145,-10),(10,58,-431)),1,5,2⟩
/-- Rotation entry 434 in the three-prime certificates modulo 29. -/
def o29_434 : Panels.Entry := ⟨((-415,-10,-130),(-70,383,194),(110,206,-367)),1,5,9⟩
/-- Rotation entry 435 in the three-prime certificates modulo 29. -/
def o29_435 : Panels.Entry := ⟨((-385,-202,14),(190,-350,175),(-70,161,398)),1,5,19⟩
/-- Rotation entry 436 in the three-prime certificates modulo 29. -/
def o29_436 : Panels.Entry := ⟨((-65,130,-410),(250,-326,-143),(-350,-257,-26)),1,5,28⟩
/-- Rotation entry 437 in the three-prime certificates modulo 29. -/
def o29_437 : Panels.Entry := ⟨((-145,-58,-406),(10,430,-65),(-410,31,142)),1,6,9⟩
/-- Rotation entry 438 in the three-prime certificates modulo 29. -/
def o29_438 : Panels.Entry := ⟨((-415,98,86),(-10,-310,305),(-130,-289,-298)),1,6,22⟩
/-- Rotation entry 439 in the three-prime certificates modulo 29. -/
def o29_439 : Panels.Entry := ⟨((-305,166,262),(10,-362,241),(-310,-175,-250)),1,6,24⟩
/-- Rotation entry 440 in the three-prime certificates modulo 29. -/
def o29_440 : Panels.Entry := ⟨((-305,-290,110),(194,-58,385),(242,-319,-170)),2,1,2⟩
/-- Rotation entry 441 in the three-prime certificates modulo 29. -/
def o29_441 : Panels.Entry := ⟨((-241,-130,-338),(338,65,-266),(-130,410,-65)),2,2,5⟩
/-- Rotation entry 442 in the three-prime certificates modulo 29. -/
def o29_442 : Panels.Entry := ⟨((-193,110,-374),(-110,385,170),(-374,-170,143)),2,2,14⟩
/-- Rotation entry 443 in the three-prime certificates modulo 29. -/
def o29_443 : Panels.Entry := ⟨((-79,-70,-422),(122,-415,46),(-410,-110,95)),2,2,26⟩
/-- Rotation entry 444 in the three-prime certificates modulo 29. -/
def o29_444 : Panels.Entry := ⟨((-353,250,-46),(-10,65,430),(-254,-350,47)),2,3,5⟩
/-- Rotation entry 445 in the three-prime certificates modulo 29. -/
def o29_445 : Panels.Entry := ⟨((-161,-350,-202),(398,-175,-14),(70,190,-385)),2,3,14⟩
/-- Rotation entry 446 in the three-prime certificates modulo 29. -/
def o29_446 : Panels.Entry := ⟨((-305,10,-310),(298,130,-289),(-86,415,98)),2,3,17⟩
/-- Rotation entry 447 in the three-prime certificates modulo 29. -/
def o29_447 : Panels.Entry := ⟨((-383,70,194),(206,110,367),(-10,-415,130)),2,3,27⟩
/-- Rotation entry 448 in the three-prime certificates modulo 29. -/
def o29_448 : Panels.Entry := ⟨((-305,-110,290),(254,-322,145),(-178,-271,-290)),2,4,4⟩
/-- Rotation entry 449 in the three-prime certificates modulo 29. -/
def o29_449 : Panels.Entry := ⟨((-289,-298,130),(98,86,415),(-310,305,10)),2,4,12⟩
/-- Rotation entry 450 in the three-prime certificates modulo 29. -/
def o29_450 : Panels.Entry := ⟨((-385,-70,190),(14,398,175),(-202,161,-350)),2,4,24⟩
/-- Rotation entry 451 in the three-prime certificates modulo 29. -/
def o29_451 : Panels.Entry := ⟨((-175,-394,58),(-250,158,319),(-310,95,-290)),2,5,4⟩
/-- Rotation entry 452 in the three-prime certificates modulo 29. -/
def o29_452 : Panels.Entry := ⟨((-415,-10,130),(110,206,367),(-70,383,-194)),2,6,10⟩
/-- Rotation entry 453 in the three-prime certificates modulo 29. -/
def o29_453 : Panels.Entry := ⟨((-415,110,70),(130,367,194),(-10,206,-383)),2,6,16⟩
/-- Rotation entry 454 in the three-prime certificates modulo 29. -/
def o29_454 : Panels.Entry := ⟨((-145,-322,-254),(290,-271,178),(-290,-110,305)),2,6,30⟩
/-- Rotation entry 455 in the three-prime certificates modulo 29. -/
def o29_455 : Panels.Entry := ⟨((-415,130,-10),(86,298,305),(-98,-289,310)),3,1,12⟩
/-- Rotation entry 456 in the three-prime certificates modulo 29. -/
def o29_456 : Panels.Entry := ⟨((-145,-410,-10),(406,-142,-65),(-58,31,-430)),3,1,30⟩
/-- Rotation entry 457 in the three-prime certificates modulo 29. -/
def o29_457 : Panels.Entry := ⟨((-385,58,194),(-110,290,-305),(-170,-319,-242)),3,5,2⟩
/-- Rotation entry 458 in the three-prime certificates modulo 29. -/
def o29_458 : Panels.Entry := ⟨((-305,86,298),(-10,415,-130),(-310,-98,-289)),3,5,22⟩
/-- Rotation entry 459 in the three-prime certificates modulo 29. -/
def o29_459 : Panels.Entry := ⟨((-415,130,10),(98,289,310),(86,298,-305)),4,1,11⟩
/-- Rotation entry 460 in the three-prime certificates modulo 29. -/
def o29_460 : Panels.Entry := ⟨((47,-254,-350),(46,353,-250),(-430,10,-65)),4,1,21⟩
/-- Rotation entry 461 in the three-prime certificates modulo 29. -/
def o29_461 : Panels.Entry := ⟨((-175,-350,190),(14,202,385),(-398,161,-70)),4,1,22⟩
/-- Rotation entry 462 in the three-prime certificates modulo 29. -/
def o29_462 : Panels.Entry := ⟨((-415,10,130),(98,310,289),(-86,305,-298)),4,2,8⟩
/-- Rotation entry 463 in the three-prime certificates modulo 29. -/
def o29_463 : Panels.Entry := ⟨((-287,-190,266),(-190,385,70),(-266,-70,-337)),4,3,10⟩
/-- Rotation entry 464 in the three-prime certificates modulo 29. -/
def o29_464 : Panels.Entry := ⟨((-145,-290,-290),(254,-305,178),(-322,-110,271)),4,3,27⟩
/-- Rotation entry 465 in the three-prime certificates modulo 29. -/
def o29_465 : Panels.Entry := ⟨((-353,254,-10),(-46,-47,430),(-250,-350,-65)),4,4,25⟩
/-- Rotation entry 466 in the three-prime certificates modulo 29. -/
def o29_466 : Panels.Entry := ⟨((-145,-290,-290),(238,191,-310),(-334,262,-95)),4,4,27⟩
/-- Rotation entry 467 in the three-prime certificates modulo 29. -/
def o29_467 : Panels.Entry := ⟨((-415,-122,46),(70,-79,422),(-110,410,95)),4,6,15⟩
/-- Rotation entry 468 in the three-prime certificates modulo 29. -/
def o29_468 : Panels.Entry := ⟨((-415,70,-110),(10,383,206),(-130,-194,367)),4,6,20⟩
/-- Rotation entry 469 in the three-prime certificates modulo 29. -/
def o29_469 : Panels.Entry := ⟨((-305,-166,-262),(310,-175,-250),(10,362,-241)),4,6,25⟩
/-- Rotation entry 470 in the three-prime certificates modulo 29. -/
def o29_470 : Panels.Entry := ⟨((-261,0,348),(0,-435,0),(-348,0,-261)),0,3,0⟩
/-- Rotation entry 471 in the three-prime certificates modulo 29. -/
def o29_471 : Panels.Entry := ⟨((-319,-58,290),(-58,-406,-145),(-290,145,-290)),1,4,0⟩
/-- Rotation entry 472 in the three-prime certificates modulo 29. -/
def o29_472 : Panels.Entry := ⟨((-319,-58,-290),(290,-145,-290),(-58,-406,145)),2,4,0⟩
/-- Rotation entry 473 in the three-prime certificates modulo 29. -/
def o29_473 : Panels.Entry := ⟨((-319,-290,58),(-58,145,406),(290,-290,145)),4,2,0⟩
/-- Rotation entry 474 in the three-prime certificates modulo 29. -/
def o29_474 : Panels.Entry := ⟨((-165,-180,-360),(360,-240,-45),(180,315,-240)),0,0,18⟩
/-- Rotation entry 475 in the three-prime certificates modulo 29. -/
def o29_475 : Panels.Entry := ⟨((-315,180,-240),(240,360,-45),(180,-165,-360)),0,0,24⟩
/-- Rotation entry 476 in the three-prime certificates modulo 29. -/
def o29_476 : Panels.Entry := ⟨((-315,-240,-180),(180,-360,165),(-240,45,360)),0,0,28⟩
/-- Rotation entry 477 in the three-prime certificates modulo 29. -/
def o29_477 : Panels.Entry := ⟨((-415,110,-70),(110,170,-385),(70,385,190)),1,0,15⟩
/-- Rotation entry 478 in the three-prime certificates modulo 29. -/
def o29_478 : Panels.Entry := ⟨((-415,-10,130),(10,430,65),(130,-65,410)),2,0,10⟩
/-- Rotation entry 479 in the three-prime certificates modulo 29. -/
def o29_479 : Panels.Entry := ⟨((-305,310,-10),(290,290,145),(-110,-95,410)),2,0,19⟩
/-- Rotation entry 480 in the three-prime certificates modulo 29. -/
def o29_480 : Panels.Entry := ⟨((-385,-170,-110),(70,110,-415),(190,-385,-70)),4,0,10⟩
/-- Rotation entry 481 in the three-prime certificates modulo 29. -/
def o29_481 : Panels.Entry := ⟨((-305,-10,-310),(110,-410,-95),(-290,-145,290)),4,0,15⟩
/-- Rotation entry 482 in the three-prime certificates modulo 29. -/
def o29_482 : Panels.Entry := ⟨((-175,190,-350),(250,350,65),(-310,175,250)),4,0,25⟩
/-- Rotation entry 483 in the three-prime certificates modulo 29. -/
def o29_483 : Panels.Entry := ⟨((-145,-410,10),(290,-95,310),(-290,110,305)),4,0,29⟩
/-- Rotation entry 484 in the three-prime certificates modulo 29. -/
def o29_484 : Panels.Entry := ⟨((-45,240,-360),(-144,333,240),(-408,-144,-45)),0,1,9⟩
/-- Rotation entry 485 in the three-prime certificates modulo 29. -/
def o29_485 : Panels.Entry := ⟨((-261,-348,0),(252,-189,-300),(-240,180,-315)),0,1,12⟩
/-- Rotation entry 486 in the three-prime certificates modulo 29. -/
def o29_486 : Panels.Entry := ⟨((-333,-144,-240),(240,45,-360),(144,-408,45)),0,1,22⟩
/-- Rotation entry 487 in the three-prime certificates modulo 29. -/
def o29_487 : Panels.Entry := ⟨((-261,0,-348),(240,-315,-180),(-252,-300,189)),0,2,8⟩
/-- Rotation entry 488 in the three-prime certificates modulo 29. -/
def o29_488 : Panels.Entry := ⟨((-189,300,-252),(348,0,-261),(-180,-315,-240)),0,2,17⟩
/-- Rotation entry 489 in the three-prime certificates modulo 29. -/
def o29_489 : Panels.Entry := ⟨((-381,180,-108),(108,360,219),(180,165,-360)),0,2,26⟩
/-- Rotation entry 490 in the three-prime certificates modulo 29. -/
def o29_490 : Panels.Entry := ⟨((-189,-348,-180),(300,0,-315),(252,-261,240)),0,4,2⟩
/-- Rotation entry 491 in the three-prime certificates modulo 29. -/
def o29_491 : Panels.Entry := ⟨((-315,300,0),(240,252,261),(-180,-189,348)),0,5,4⟩
/-- Rotation entry 492 in the three-prime certificates modulo 29. -/
def o29_492 : Panels.Entry := ⟨((-165,360,-180),(-180,108,381),(-360,-219,-108)),0,6,14⟩
/-- Rotation entry 493 in the three-prime certificates modulo 29. -/
def o29_493 : Panels.Entry := ⟨((-435,0,0),(0,429,-72),(0,72,429)),0,6,29⟩
/-- Rotation entry 494 in the three-prime certificates modulo 29. -/
def o29_494 : Panels.Entry := ⟨((-289,98,-310),(298,-86,-305),(130,415,10)),1,1,14⟩
/-- Rotation entry 495 in the three-prime certificates modulo 29. -/
def o29_495 : Panels.Entry := ⟨((-271,290,-178),(110,290,305),(-322,-145,254)),1,2,2⟩
/-- Rotation entry 496 in the three-prime certificates modulo 29. -/
def o29_496 : Panels.Entry := ⟨((-241,-10,362),(262,-305,166),(-250,-310,-175)),1,2,10⟩
/-- Rotation entry 497 in the three-prime certificates modulo 29. -/
def o29_497 : Panels.Entry := ⟨((-305,310,10),(262,250,241),(-166,-175,362)),1,2,20⟩
/-- Rotation entry 498 in the three-prime certificates modulo 29. -/
def o29_498 : Panels.Entry := ⟨((-305,-254,178),(290,-145,290),(-110,322,271)),1,5,8⟩
/-- Rotation entry 499 in the three-prime certificates modulo 29. -/
def o29_499 : Panels.Entry := ⟨((-385,-190,-70),(70,-266,337),(-190,287,266)),1,5,21⟩
/-- Rotation entry 500 in the three-prime certificates modulo 29. -/
def o29_500 : Panels.Entry := ⟨((-385,110,170),(170,374,143),(110,-193,374)),1,6,5⟩
/-- Rotation entry 501 in the three-prime certificates modulo 29. -/
def o29_501 : Panels.Entry := ⟨((-175,362,-166),(310,10,-305),(-250,-241,-262)),1,6,8⟩
/-- Rotation entry 502 in the three-prime certificates modulo 29. -/
def o29_502 : Panels.Entry := ⟨((-385,-70,-190),(190,-266,-287),(70,337,-266)),1,6,23⟩
/-- Rotation entry 503 in the three-prime certificates modulo 29. -/
def o29_503 : Panels.Entry := ⟨((-319,170,-242),(58,385,194),(-290,-110,305)),2,2,30⟩
/-- Rotation entry 504 in the three-prime certificates modulo 29. -/
def o29_504 : Panels.Entry := ⟨((-415,-130,10),(110,-367,-206),(70,-194,383)),2,5,5⟩
/-- Rotation entry 505 in the three-prime certificates modulo 29. -/
def o29_505 : Panels.Entry := ⟨((-305,-242,194),(110,170,385),(290,-319,58)),2,5,16⟩
/-- Rotation entry 506 in the three-prime certificates modulo 29. -/
def o29_506 : Panels.Entry := ⟨((-367,-206,110),(194,-383,-70),(-130,10,-415)),3,1,15⟩
/-- Rotation entry 507 in the three-prime certificates modulo 29. -/
def o29_507 : Panels.Entry := ⟨((-241,262,-250),(-10,-305,-310),(-362,-166,175)),3,1,23⟩
/-- Rotation entry 508 in the three-prime certificates modulo 29. -/
def o29_508 : Panels.Entry := ⟨((-175,-14,398),(190,-385,70),(-350,-202,-161)),3,5,9⟩
/-- Rotation entry 509 in the three-prime certificates modulo 29. -/
def o29_509 : Panels.Entry := ⟨((-175,-362,-166),(250,-241,262),(-310,10,305)),3,5,10⟩
/-- Rotation entry 510 in the three-prime certificates modulo 29. -/
def o29_510 : Panels.Entry := ⟨((-175,250,310),(58,-319,290),(-394,-158,-95)),4,4,14⟩
/-- Rotation entry 511 in the three-prime certificates modulo 29. -/
def o29_511 : Panels.Entry := ⟨((-415,46,-122),(-110,95,410),(70,422,-79)),4,5,13⟩
/-- Rotation entry 512 in the three-prime certificates modulo 29. -/
def o29_512 : Panels.Entry := ⟨((-385,-14,202),(190,-175,350),(70,398,161)),4,6,17⟩
/-- Rotation entry 513 in the three-prime certificates modulo 29. -/
def o29_513 : Panels.Entry := ⟨((145,-406,-58),(290,145,-290),(-290,-58,-319)),4,5,0⟩
/-- Rotation entry 514 in the three-prime certificates modulo 29. -/
def o29_514 : Panels.Entry := ⟨((-435,0,0),(0,300,-315),(0,-315,-300)),0,0,29⟩
/-- Rotation entry 515 in the three-prime certificates modulo 29. -/
def o29_515 : Panels.Entry := ⟨((95,-110,-410),(290,-290,145),(-310,-305,10)),4,0,6⟩
/-- Rotation entry 516 in the three-prime certificates modulo 29. -/
def o29_516 : Panels.Entry := ⟨((-175,-350,190),(250,65,350),(310,-250,-175)),4,0,22⟩
/-- Rotation entry 517 in the three-prime certificates modulo 29. -/
def o29_517 : Panels.Entry := ⟨((-45,-360,-240),(432,-24,-45),(24,-243,360)),0,1,5⟩
/-- Rotation entry 518 in the three-prime certificates modulo 29. -/
def o29_518 : Panels.Entry := ⟨((-189,-252,-300),(-180,-240,315),(-348,261,0)),0,1,13⟩
/-- Rotation entry 519 in the three-prime certificates modulo 29. -/
def o29_519 : Panels.Entry := ⟨((-387,-84,-180),(-180,315,240),(-84,-288,315)),0,4,16⟩
/-- Rotation entry 520 in the three-prime certificates modulo 29. -/
def o29_520 : Panels.Entry := ⟨((-315,240,-180),(0,261,348),(300,252,-189)),0,5,22⟩
/-- Rotation entry 521 in the three-prime certificates modulo 29. -/
def o29_521 : Panels.Entry := ⟨((-435,0,0),(0,432,-51),(0,-51,-432)),0,6,30⟩
/-- Rotation entry 522 in the three-prime certificates modulo 29. -/
def o29_522 : Panels.Entry := ⟨((-65,142,-406),(10,-410,-145),(-430,-31,58)),2,6,4⟩
/-- Rotation entry 523 in the three-prime certificates modulo 29. -/
def o29_523 : Panels.Entry := ⟨((-385,70,-190),(-202,-161,350),(-14,398,175)),3,1,25⟩
/-- Rotation entry 524 in the three-prime certificates modulo 29. -/
def o29_524 : Panels.Entry := ⟨((161,-350,-202),(-70,190,-385),(-398,-175,-14)),3,2,19⟩
/-- Rotation entry 525 in the three-prime certificates modulo 29. -/
def o29_525 : Panels.Entry := ⟨((-305,-178,-254),(110,271,-322),(-290,290,145)),3,5,5⟩
/-- Rotation entry 526 in the three-prime certificates modulo 29. -/
def o29_526 : Panels.Entry := ⟨((-175,-98,386),(350,-239,98),(-190,-350,-175)),3,5,13⟩
/-- Rotation entry 527 in the three-prime certificates modulo 29. -/
def o29_527 : Panels.Entry := ⟨((-305,194,-242),(-290,-58,319),(-110,-385,-170)),3,6,19⟩
/-- Rotation entry 528 in the three-prime certificates modulo 29. -/
def o29_528 : Panels.Entry := ⟨((-241,-362,10),(250,-175,-310),(262,-166,305)),4,4,5⟩
/-- Rotation entry 529 in the three-prime certificates modulo 29. -/
def o29_529 : Panels.Entry := ⟨((145,-58,-406),(10,431,-58),(-410,-10,-145)),4,6,4⟩
/-- Rotation entry 530 in the three-prime certificates modulo 29. -/
def o29_530 : Panels.Entry := ⟨((-415,130,10),(-110,-367,206),(-70,-194,-383)),4,6,11⟩
/-- Rotation entry 531 in the three-prime certificates modulo 29. -/
def o29_531 : Panels.Entry := ⟨((-145,-290,290),(-58,-290,-319),(-406,145,-58)),3,2,0⟩
/-- Rotation entry 532 in the three-prime certificates modulo 29. -/
def o29_532 : Panels.Entry := ⟨((-175,-310,250),(190,175,350),(350,-250,-65)),2,0,15⟩
/-- Rotation entry 533 in the three-prime certificates modulo 29. -/
def o29_533 : Panels.Entry := ⟨((-175,-190,-350),(-250,350,-65),(310,175,-250)),2,0,23⟩
/-- Rotation entry 534 in the three-prime certificates modulo 29. -/
def o29_534 : Panels.Entry := ⟨((165,72,-396),(180,-396,3),(-360,-165,-180)),0,6,11⟩
/-- Rotation entry 535 in the three-prime certificates modulo 29. -/
def o29_535 : Panels.Entry := ⟨((-161,-350,202),(-398,175,-14),(-70,-190,-385)),1,2,13⟩
/-- Rotation entry 536 in the three-prime certificates modulo 29. -/
def o29_536 : Panels.Entry := ⟨((145,-290,-290),(334,-95,262),(-238,-310,191)),1,2,25⟩
/-- Rotation entry 537 in the three-prime certificates modulo 29. -/
def o29_537 : Panels.Entry := ⟨((-385,-202,-14),(-190,350,175),(-70,161,-398)),2,6,20⟩
/-- Rotation entry 538 in the three-prime certificates modulo 29. -/
def o29_538 : Panels.Entry := ⟨((-95,-46,-422),(110,415,-70),(410,-122,-79)),3,6,25⟩
/-- Rotation entry 539 in the three-prime certificates modulo 29. -/
def o29_539 : Panels.Entry := ⟨((-145,290,290),(58,319,-290),(-406,-58,-145)),1,1,0⟩
/-- Rotation entry 540 in the three-prime certificates modulo 29. -/
def o29_540 : Panels.Entry := ⟨((-305,310,10),(110,95,410),(290,290,-145)),1,0,20⟩
/-- Rotation entry 541 in the three-prime certificates modulo 29. -/
def o29_541 : Panels.Entry := ⟨((65,-250,-350),(-250,-310,175),(-350,175,-190)),2,0,9⟩
/-- Rotation entry 542 in the three-prime certificates modulo 29. -/
def o29_542 : Panels.Entry := ⟨((-415,86,98),(10,-305,310),(130,298,289)),1,5,25⟩
/-- Rotation entry 543 in the three-prime certificates modulo 29. -/
def o29_543 : Panels.Entry := ⟨((-95,418,-74),(110,-49,-418),(-410,-110,-95)),1,6,25⟩
/-- Rotation entry 544 in the three-prime certificates modulo 29. -/
def o29_544 : Panels.Entry := ⟨((-145,334,-238),(290,262,191),(-290,95,310)),3,5,30⟩
/-- Rotation entry 545 in the three-prime certificates modulo 29. -/
def o29_545 : Panels.Entry := ⟨((-95,-110,-410),(-290,-290,145),(-310,305,-10)),1,0,11⟩
/-- Rotation entry 546 in the three-prime certificates modulo 29. -/
def o29_546 : Panels.Entry := ⟨((-415,-70,-110),(-70,-190,385),(110,-385,-170)),2,0,14⟩
/-- Rotation entry 547 in the three-prime certificates modulo 29. -/
def o29_547 : Panels.Entry := ⟨((-175,250,310),(190,350,-175),(-350,65,-250)),4,0,14⟩
/-- Rotation entry 548 in the three-prime certificates modulo 29. -/
def o29_548 : Panels.Entry := ⟨((-315,0,-300),(-180,348,189),(240,261,-252)),0,5,2⟩
/-- Rotation entry 549 in the three-prime certificates modulo 29. -/
def o29_549 : Panels.Entry := ⟨((-315,300,0),(180,189,348),(240,252,-261)),0,6,4⟩
/-- Rotation entry 550 in the three-prime certificates modulo 29. -/
def o29_550 : Panels.Entry := ⟨((-385,70,-190),(70,-337,-266),(190,266,-287)),3,5,25⟩
/-- Rotation entry 551 in the three-prime certificates modulo 29. -/
def o29_551 : Panels.Entry := ⟨((-65,350,-250),(430,47,-46),(-10,-254,-353)),4,6,5⟩
/-- Rotation entry 552 in the three-prime certificates modulo 29. -/
def o29_552 : Panels.Entry := ⟨((-175,-190,-350),(14,-385,202),(398,-70,-161)),2,2,23⟩
/-- Rotation entry 553 in the three-prime certificates modulo 29. -/
def o29_553 : Panels.Entry := ⟨((-145,290,-290),(58,319,290),(406,58,-145)),2,1,0⟩
/-- Rotation entry 554 in the three-prime certificates modulo 29. -/
def o29_554 : Panels.Entry := ⟨((145,-290,-290),(406,58,145),(58,319,-290)),1,1,0⟩
/-- Rotation entry 555 in the three-prime certificates modulo 29. -/
def o29_555 : Panels.Entry := ⟨((-315,-300,0),(-300,315,0),(0,0,-435)),0,0,1⟩
/-- Rotation entry 556 in the three-prime certificates modulo 29. -/
def o29_556 : Panels.Entry := ⟨((-315,-180,-240),(-180,-165,360),(-240,360,45)),0,0,26⟩
/-- Rotation entry 557 in the three-prime certificates modulo 29. -/
def o29_557 : Panels.Entry := ⟨((-315,-240,-180),(-240,45,360),(180,-360,165)),0,0,28⟩
/-- Rotation entry 558 in the three-prime certificates modulo 29. -/
def o29_558 : Panels.Entry := ⟨((65,-410,130),(430,65,-10),(10,-130,-415)),4,0,23⟩
/-- Rotation entry 559 in the three-prime certificates modulo 29. -/
def o29_559 : Panels.Entry := ⟨((165,-360,-180),(396,180,3),(-72,165,-396)),0,2,13⟩
/-- Rotation entry 560 in the three-prime certificates modulo 29. -/
def o29_560 : Panels.Entry := ⟨((-219,-108,-360),(-360,180,165),(108,381,-180)),0,4,9⟩
/-- Rotation entry 561 in the three-prime certificates modulo 29. -/
def o29_561 : Panels.Entry := ⟨((193,-110,-374),(110,-385,170),(-374,-170,-143)),1,3,13⟩
/-- Rotation entry 562 in the three-prime certificates modulo 29. -/
def o29_562 : Panels.Entry := ⟨((-175,-310,-250),(166,-305,262),(-362,10,241)),1,3,16⟩
/-- Rotation entry 563 in the three-prime certificates modulo 29. -/
def o29_563 : Panels.Entry := ⟨((79,-122,-410),(-70,-415,110),(-422,46,-95)),1,4,5⟩
/-- Rotation entry 564 in the three-prime certificates modulo 29. -/
def o29_564 : Panels.Entry := ⟨((-415,-130,-10),(-86,298,-305),(98,-289,-310)),1,4,6⟩
/-- Rotation entry 565 in the three-prime certificates modulo 29. -/
def o29_565 : Panels.Entry := ⟨((-49,-418,110),(418,-74,-95),(-110,-95,-410)),1,4,20⟩
/-- Rotation entry 566 in the three-prime certificates modulo 29. -/
def o29_566 : Panels.Entry := ⟨((-415,110,-70),(130,367,-194),(10,-206,-383)),1,5,15⟩
/-- Rotation entry 567 in the three-prime certificates modulo 29. -/
def o29_567 : Panels.Entry := ⟨((-241,-10,-362),(-262,305,166),(250,310,-175)),2,3,9⟩
/-- Rotation entry 568 in the three-prime certificates modulo 29. -/
def o29_568 : Panels.Entry := ⟨((-175,-310,250),(-58,290,319),(-394,95,-158)),2,3,15⟩
/-- Rotation entry 569 in the three-prime certificates modulo 29. -/
def o29_569 : Panels.Entry := ⟨((175,-386,98),(350,98,-239),(-190,-175,-350)),2,6,15⟩
/-- Rotation entry 570 in the three-prime certificates modulo 29. -/
def o29_570 : Panels.Entry := ⟨((175,-250,-310),(-166,262,-305),(-362,-241,-10)),4,1,14⟩
/-- Rotation entry 571 in the three-prime certificates modulo 29. -/
def o29_571 : Panels.Entry := ⟨((-271,322,-110),(290,145,-290),(-178,-254,-305)),4,1,15⟩
/-- Rotation entry 572 in the three-prime certificates modulo 29. -/
def o29_572 : Panels.Entry := ⟨((-353,-250,-46),(-254,350,47),(-10,-65,430)),4,3,11⟩
/-- Rotation entry 573 in the three-prime certificates modulo 29. -/
def o29_573 : Panels.Entry := ⟨((-95,-310,-290),(-110,305,-290),(410,10,-145)),3,0,4⟩
/-- Rotation entry 574 in the three-prime certificates modulo 29. -/
def o29_574 : Panels.Entry := ⟨((-51,-432,0),(0,0,435),(432,-51,0)),0,4,4⟩
/-- Rotation entry 575 in the three-prime certificates modulo 29. -/
def o29_575 : Panels.Entry := ⟨((-243,24,360),(-24,432,-45),(-360,-45,-240)),0,4,13⟩
/-- Rotation entry 576 in the three-prime certificates modulo 29. -/
def o29_576 : Panels.Entry := ⟨((79,-422,70),(122,-46,-415),(-410,-95,-110)),1,4,22⟩
/-- Rotation entry 577 in the three-prime certificates modulo 29. -/
def o29_577 : Panels.Entry := ⟨((-175,250,-310),(362,241,-10),(166,-262,-305)),3,1,13⟩
/-- Rotation entry 578 in the three-prime certificates modulo 29. -/
def o29_578 : Panels.Entry := ⟨((-431,-58,-10),(-10,145,-410),(58,-406,-145)),4,1,2⟩
/-- Rotation entry 579 in the three-prime certificates modulo 29. -/
def o29_579 : Panels.Entry := ⟨((-161,-70,398),(-202,385,-14),(-350,-190,-175)),4,3,5⟩
/-- Rotation entry 580 in the three-prime certificates modulo 29. -/
def o29_580 : Panels.Entry := ⟨((-257,326,-130),(26,-143,-410),(-350,-250,65)),4,4,17⟩
/-- Rotation entry 581 in the three-prime certificates modulo 29. -/
def o29_581 : Panels.Entry := ⟨((-333,-240,-144),(-240,360,-45),(144,45,-408)),0,2,25⟩
/-- Rotation entry 582 in the three-prime certificates modulo 29. -/
def o29_582 : Panels.Entry := ⟨((-385,-190,70),(-190,287,-266),(-70,266,337)),2,6,22⟩
/-- Rotation entry 583 in the three-prime certificates modulo 29. -/
def o29_583 : Panels.Entry := ⟨((-315,-84,-288),(-240,-180,315),(-180,387,84)),0,6,5⟩
/-- Rotation entry 584 in the three-prime certificates modulo 29. -/
def o29_584 : Panels.Entry := ⟨((45,24,-432),(240,360,45),(360,-243,24)),0,6,23⟩
/-- Rotation entry 585 in the three-prime certificates modulo 29. -/
def o29_585 : Panels.Entry := ⟨((-65,266,-338),(-410,65,130),(-130,-338,-241)),3,6,15⟩
/-- Rotation entry 586 in the three-prime certificates modulo 29. -/
def o29_586 : Panels.Entry := ⟨((-239,-98,-350),(-350,175,190),(-98,-386,175)),1,4,10⟩
/-- Rotation entry 587 in the three-prime certificates modulo 29. -/
def o29_587 : Panels.Entry := ⟨((257,-130,-326),(350,65,250),(-26,-410,143)),2,3,20⟩
/-- Rotation entry 588 in the three-prime certificates modulo 29. -/
def o29_588 : Panels.Entry := ⟨((-243,-360,24),(-360,240,-45),(24,-45,-432)),0,3,17⟩
/-- Rotation entry 589 in the three-prime certificates modulo 29. -/
def o29_589 : Panels.Entry := ⟨((-51,-432,0),(-432,51,0),(0,0,-435)),0,4,4⟩
/-- Rotation entry 590 in the three-prime certificates modulo 29. -/
def o29_590 : Panels.Entry := ⟨((165,-180,-360),(360,-108,219),(180,381,-108)),0,6,15⟩
/-- Rotation entry 591 in the three-prime certificates modulo 29. -/
def o29_591 : Panels.Entry := ⟨((-175,250,-310),(362,241,-10),(-166,262,305)),3,1,13⟩
/-- Rotation entry 592 in the three-prime certificates modulo 29. -/
def o29_592 : Panels.Entry := ⟨((-65,-130,-410),(-266,338,-65),(338,241,-130)),3,4,22⟩
/-- Rotation entry 593 in the three-prime certificates modulo 29. -/
def o29_593 : Panels.Entry := ⟨((-319,-158,-250),(58,-394,175),(-290,95,310)),3,4,30⟩
/-- Rotation entry 594 in the three-prime certificates modulo 29. -/
def o29_594 : Panels.Entry := ⟨((65,130,-410),(338,241,130),(266,-338,-65)),4,4,21⟩
/-- Rotation entry 595 in the three-prime certificates modulo 29. -/
def o29_595 : Panels.Entry := ⟨((145,290,-290),(290,-290,-145),(-290,-145,-290)),3,0,0⟩
/-- Rotation entry 596 in the three-prime certificates modulo 29. -/
def o29_596 : Panels.Entry := ⟨((-415,-10,-130),(-130,65,410),(-10,-430,65)),1,0,9⟩
/-- Rotation entry 597 in the three-prime certificates modulo 29. -/
def o29_597 : Panels.Entry := ⟨((-381,-108,-180),(-108,-219,360),(180,-360,-165)),0,1,27⟩
/-- Rotation entry 598 in the three-prime certificates modulo 29. -/
def o29_598 : Panels.Entry := ⟨((-385,-190,-70),(-202,350,161),(14,-175,398)),1,3,21⟩
/-- Rotation entry 599 in the three-prime certificates modulo 29. -/
def o29_599 : Panels.Entry := ⟨((-337,266,-70),(70,190,385),(266,287,-190)),1,4,13⟩
/-- Rotation entry 600 in the three-prime certificates modulo 29. -/
def o29_600 : Panels.Entry := ⟨((-385,-70,-190),(-14,-398,175),(-202,161,350)),1,4,23⟩
/-- Rotation entry 601 in the three-prime certificates modulo 29. -/
def o29_601 : Panels.Entry := ⟨((-145,290,-290),(322,-110,-271),(-254,-305,-178)),2,3,21⟩
/-- Rotation entry 602 in the three-prime certificates modulo 29. -/
def o29_602 : Panels.Entry := ⟨((-31,58,-430),(142,-406,-65),(-410,-145,10)),3,4,2⟩
/-- Rotation entry 603 in the three-prime certificates modulo 29. -/
def o29_603 : Panels.Entry := ⟨((-65,-130,-410),(266,-338,65),(338,241,-130)),3,4,22⟩
/-- Rotation entry 604 in the three-prime certificates modulo 29. -/
def o29_604 : Panels.Entry := ⟨((-145,-410,10),(58,-31,-430),(-406,142,-65)),4,1,29⟩
/-- Rotation entry 605 in the three-prime certificates modulo 29. -/
def o29_605 : Panels.Entry := ⟨((-385,-194,58),(110,-305,-290),(-170,242,-319)),4,5,4⟩
/-- Rotation entry 606 in the three-prime certificates modulo 29. -/
def o29_606 : Panels.Entry := ⟨((-65,250,-350),(410,143,26),(-130,326,257)),1,6,10⟩
/-- Rotation entry 607 in the three-prime certificates modulo 29. -/
def o29_607 : Panels.Entry := ⟨((-305,-110,-290),(-178,-271,290),(-254,322,145)),1,4,4⟩
/-- Rotation entry 608 in the three-prime certificates modulo 29. -/
def o29_608 : Panels.Entry := ⟨((-175,-310,-250),(-394,95,158),(58,-290,319)),1,2,16⟩
/-- Rotation entry 609 in the three-prime certificates modulo 29. -/
def o29_609 : Panels.Entry := ⟨((-271,110,322),(178,-305,254),(-290,-290,-145)),2,2,19⟩
/-- Rotation entry 610 in the three-prime certificates modulo 29. -/
def o29_610 : Panels.Entry := ⟨((95,-394,-158),(-310,-175,250),(-290,58,-319)),2,6,23⟩
/-- Rotation entry 611 in the three-prime certificates modulo 29. -/
def o29_611 : Panels.Entry := ⟨((-95,410,-110),(-310,10,305),(-290,-145,-290)),3,0,10⟩
/-- Rotation entry 612 in the three-prime certificates modulo 29. -/
def o29_612 : Panels.Entry := ⟨((65,-430,10),(130,10,-415),(-410,-65,-130)),2,0,18⟩
/-- Rotation entry 613 in the three-prime certificates modulo 29. -/
def o29_613 : Panels.Entry := ⟨((-381,-180,-108),(-180,165,360),(-108,360,-219)),0,2,24⟩
/-- Rotation entry 614 in the three-prime certificates modulo 29. -/
def o29_614 : Panels.Entry := ⟨((-315,-180,240),(-84,387,180),(288,-84,315)),0,4,25⟩
/-- Rotation entry 615 in the three-prime certificates modulo 29. -/
def o29_615 : Panels.Entry := ⟨((-333,144,-240),(240,-45,-360),(-144,-408,-45)),0,4,28⟩
/-- Rotation entry 616 in the three-prime certificates modulo 29. -/
def o29_616 : Panels.Entry := ⟨((-143,-26,-410),(-250,350,65),(-326,-257,130)),1,4,24⟩
/-- Rotation entry 617 in the three-prime certificates modulo 29. -/
def o29_617 : Panels.Entry := ⟨((-305,-86,298),(310,-98,289),(10,415,130)),1,6,28⟩
/-- Rotation entry 618 in the three-prime certificates modulo 29. -/
def o29_618 : Panels.Entry := ⟨((-143,-374,170),(170,110,385),(374,-193,-110)),2,1,24⟩
/-- Rotation entry 619 in the three-prime certificates modulo 29. -/
def o29_619 : Panels.Entry := ⟨((-305,-290,110),(178,-290,-271),(254,-145,322)),2,2,2⟩
/-- Rotation entry 620 in the three-prime certificates modulo 29. -/
def o29_620 : Panels.Entry := ⟨((-415,-70,-110),(-130,194,367),(-10,383,-206)),2,5,14⟩
/-- Rotation entry 621 in the three-prime certificates modulo 29. -/
def o29_621 : Panels.Entry := ⟨((-415,122,46),(-70,-79,-422),(-110,-410,95)),2,5,17⟩
/-- Rotation entry 622 in the three-prime certificates modulo 29. -/
def o29_622 : Panels.Entry := ⟨((-95,-262,334),(290,-290,-145),(-310,-191,-238)),3,5,14⟩
/-- Rotation entry 623 in the three-prime certificates modulo 29. -/
def o29_623 : Panels.Entry := ⟨((-415,46,122),(70,422,79),(110,-95,410)),3,6,14⟩
/-- Rotation entry 624 in the three-prime certificates modulo 29. -/
def o29_624 : Panels.Entry := ⟨((-145,-290,290),(406,-145,58),(58,290,319)),3,2,0⟩
/-- Rotation entry 625 in the three-prime certificates modulo 29. -/
def o29_625 : Panels.Entry := ⟨((165,-360,-180),(396,180,3),(72,-165,396)),0,2,13⟩
/-- Rotation entry 626 in the three-prime certificates modulo 29. -/
def o29_626 : Panels.Entry := ⟨((-47,-350,-254),(46,250,-353),(430,-65,10)),1,3,26⟩
/-- Rotation entry 627 in the three-prime certificates modulo 29. -/
def o29_627 : Panels.Entry := ⟨((-143,-326,250),(26,257,350),(410,-130,65)),1,4,14⟩
/-- Rotation entry 628 in the three-prime certificates modulo 29. -/
def o29_628 : Panels.Entry := ⟨((193,-374,-110),(374,143,170),(-110,-170,385)),1,4,15⟩
/-- Rotation entry 629 in the three-prime certificates modulo 29. -/
def o29_629 : Panels.Entry := ⟨((-175,-398,14),(-350,161,202),(190,-70,385)),3,6,11⟩
/-- Rotation entry 630 in the three-prime certificates modulo 29. -/
def o29_630 : Panels.Entry := ⟨((-65,-410,-130),(-250,143,-326),(-350,-26,257)),2,5,25⟩
/-- Rotation entry 631 in the three-prime certificates modulo 29. -/
def o29_631 : Panels.Entry := ⟨((145,-406,58),(410,145,-10),(-10,58,431)),3,6,2⟩
/-- Rotation entry 632 in the three-prime certificates modulo 29. -/
def o29_632 : Panels.Entry := ⟨((-319,290,-58),(290,290,-145),(58,145,406)),1,3,0⟩
/-- Rotation entry 633 in the three-prime certificates modulo 29. -/
def o29_633 : Panels.Entry := ⟨((-305,110,290),(-10,-410,145),(-310,-95,-290)),4,0,1⟩
/-- Rotation entry 634 in the three-prime certificates modulo 29. -/
def o29_634 : Panels.Entry := ⟨((-381,-108,-180),(180,-360,-165),(-108,-219,360)),0,1,27⟩
/-- Rotation entry 635 in the three-prime certificates modulo 29. -/
def o29_635 : Panels.Entry := ⟨((-243,360,24),(360,240,45),(-24,-45,432)),0,3,15⟩
/-- Rotation entry 636 in the three-prime certificates modulo 29. -/
def o29_636 : Panels.Entry := ⟨((-305,-290,-110),(194,-58,-385),(-242,319,-170)),1,1,3⟩
/-- Rotation entry 637 in the three-prime certificates modulo 29. -/
def o29_637 : Panels.Entry := ⟨((-353,10,-254),(-46,-430,47),(250,-65,-350)),1,2,27⟩
/-- Rotation entry 638 in the three-prime certificates modulo 29. -/
def o29_638 : Panels.Entry := ⟨((65,350,-250),(130,-257,-326),(-410,-26,-143)),1,5,12⟩
/-- Rotation entry 639 in the three-prime certificates modulo 29. -/
def o29_639 : Panels.Entry := ⟨((-415,-130,-10),(70,-194,-383),(-110,367,-206)),1,6,6⟩
/-- Rotation entry 640 in the three-prime certificates modulo 29. -/
def o29_640 : Panels.Entry := ⟨((-287,-266,-190),(190,70,-385),(-266,337,-70)),2,1,6⟩
/-- Rotation entry 641 in the three-prime certificates modulo 29. -/
def o29_641 : Panels.Entry := ⟨((-241,-10,-362),(262,-305,-166),(250,310,-175)),2,3,9⟩
/-- Rotation entry 642 in the three-prime certificates modulo 29. -/
def o29_642 : Panels.Entry := ⟨((-289,-310,-98),(-130,-10,415),(-298,305,-86)),2,3,18⟩
/-- Rotation entry 643 in the three-prime certificates modulo 29. -/
def o29_643 : Panels.Entry := ⟨((-145,410,10),(406,145,-58),(-58,-10,-431)),2,3,30⟩
/-- Rotation entry 644 in the three-prime certificates modulo 29. -/
def o29_644 : Panels.Entry := ⟨((-415,130,-10),(-98,-289,310),(86,298,305)),3,1,12⟩
/-- Rotation entry 645 in the three-prime certificates modulo 29. -/
def o29_645 : Panels.Entry := ⟨((-47,254,-350),(-46,-353,-250),(-430,10,65)),3,1,22⟩
/-- Rotation entry 646 in the three-prime certificates modulo 29. -/
def o29_646 : Panels.Entry := ⟨((-385,-110,170),(170,-374,143),(-110,-193,-374)),3,5,11⟩
/-- Rotation entry 647 in the three-prime certificates modulo 29. -/
def o29_647 : Panels.Entry := ⟨((-385,-14,-202),(-70,-398,161),(190,-175,-350)),3,5,18⟩
/-- Rotation entry 648 in the three-prime certificates modulo 29. -/
def o29_648 : Panels.Entry := ⟨((-305,290,110),(254,145,322),(178,290,-271)),4,2,2⟩
/-- Rotation entry 649 in the three-prime certificates modulo 29. -/
def o29_649 : Panels.Entry := ⟨((-65,410,-130),(350,-26,-257),(-250,-143,-326)),4,6,23⟩
/-- Rotation entry 650 in the three-prime certificates modulo 29. -/
def o29_650 : Panels.Entry := ⟨((-45,360,-240),(360,165,180),(240,-180,-315)),0,0,11⟩
/-- Rotation entry 651 in the three-prime certificates modulo 29. -/
def o29_651 : Panels.Entry := ⟨((45,360,-240),(432,-24,45),(24,-243,-360)),0,1,6⟩
/-- Rotation entry 652 in the three-prime certificates modulo 29. -/
def o29_652 : Panels.Entry := ⟨((-261,-348,0),(-252,189,300),(-240,180,-315)),0,1,12⟩
/-- Rotation entry 653 in the three-prime certificates modulo 29. -/
def o29_653 : Panels.Entry := ⟨((-315,240,180),(-288,-315,-84),(-84,180,-387)),0,2,21⟩
/-- Rotation entry 654 in the three-prime certificates modulo 29. -/
def o29_654 : Panels.Entry := ⟨((-435,0,0),(0,-429,-72),(0,72,-429)),0,5,30⟩
/-- Rotation entry 655 in the three-prime certificates modulo 29. -/
def o29_655 : Panels.Entry := ⟨((95,310,-290),(394,-175,-58),(-158,-250,-319)),4,2,4⟩
/-- Rotation entry 656 in the three-prime certificates modulo 29. -/
def o29_656 : Panels.Entry := ⟨((-191,-310,-238),(-262,-95,334),(-290,290,-145)),4,2,6⟩
/-- Rotation entry 657 in the three-prime certificates modulo 29. -/
def o29_657 : Panels.Entry := ⟨((-65,250,-350),(-250,-310,-175),(-350,175,190)),1,0,10⟩
/-- Rotation entry 658 in the three-prime certificates modulo 29. -/
def o29_658 : Panels.Entry := ⟨((-415,-70,110),(-70,-190,-385),(-110,385,-170)),1,0,13⟩
/-- Rotation entry 659 in the three-prime certificates modulo 29. -/
def o29_659 : Panels.Entry := ⟨((-315,-240,180),(-84,-180,-387),(-288,315,-84)),0,2,27⟩
/-- Rotation entry 660 in the three-prime certificates modulo 29. -/
def o29_660 : Panels.Entry := ⟨((-65,10,-430),(-350,-254,47),(-250,353,46)),2,6,13⟩
/-- Rotation entry 661 in the three-prime certificates modulo 29. -/
def o29_661 : Panels.Entry := ⟨((-383,-10,206),(-194,-130,-367),(-70,415,-110)),4,2,12⟩
/-- Rotation entry 662 in the three-prime certificates modulo 29. -/
def o29_662 : Panels.Entry := ⟨((143,250,-326),(410,-65,130),(26,-350,-257)),4,2,16⟩
/-- Rotation entry 663 in the three-prime certificates modulo 29. -/
def o29_663 : Panels.Entry := ⟨((-287,-266,190),(-266,337,70),(-190,-70,-385)),1,1,5⟩
/-- Rotation entry 664 in the three-prime certificates modulo 29. -/
def o29_664 : Panels.Entry := ⟨((-95,74,-418),(-110,-418,-49),(410,-95,-110)),4,5,27⟩
/-- Rotation entry 665 in the three-prime certificates modulo 29. -/
def o29_665 : Panels.Entry := ⟨((161,398,-70),(350,-175,-190),(-202,14,-385)),1,1,10⟩
/-- Rotation entry 666 in the three-prime certificates modulo 29. -/
def o29_666 : Panels.Entry := ⟨((145,58,-406),(290,-319,58),(290,290,145)),2,5,0⟩
/-- Rotation entry 667 in the three-prime certificates modulo 29. -/
def o29_667 : Panels.Entry := ⟨((-241,250,262),(362,175,166),(-10,310,-305)),4,2,27⟩
/-- Rotation entry 668 in the three-prime certificates modulo 29. -/
def o29_668 : Panels.Entry := ⟨((175,-58,-394),(250,-319,158),(-310,-290,-95)),4,5,2⟩
/-- Rotation entry 669 in the three-prime certificates modulo 29. -/
def o29_669 : Panels.Entry := ⟨((-429,0,-72),(-72,0,429),(0,-435,0)),0,2,3⟩
/-- Rotation entry 670 in the three-prime certificates modulo 29. -/
def o29_670 : Panels.Entry := ⟨((95,158,-394),(310,250,175),(-290,319,58)),1,6,27⟩
/-- Rotation entry 671 in the three-prime certificates modulo 29. -/
def o29_671 : Panels.Entry := ⟨((95,110,-410),(422,-70,79),(46,415,122)),2,3,12⟩
/-- Rotation entry 672 in the three-prime certificates modulo 29. -/
def o29_672 : Panels.Entry := ⟨((175,350,-190),(14,202,385),(-398,161,-70)),4,1,22⟩
/-- Rotation entry 673 in the three-prime certificates modulo 29. -/
def o29_673 : Panels.Entry := ⟨((-175,166,-362),(310,305,-10),(250,-262,-241)),4,5,6⟩
/-- Rotation entry 674 in the three-prime certificates modulo 29. -/
def o29_674 : Panels.Entry := ⟨((-319,-170,-242),(290,-110,-305),(58,-385,194)),4,2,29⟩
/-- Rotation entry 675 in the three-prime certificates modulo 29. -/
def o29_675 : Panels.Entry := ⟨((-175,386,98),(-190,-175,350),(350,98,239)),1,5,16⟩
/-- Rotation entry 676 in the three-prime certificates modulo 29. -/
def o29_676 : Panels.Entry := ⟨((145,410,-10),(406,-142,65),(58,-31,-430)),4,1,29⟩
/-- Rotation entry 677 in the three-prime certificates modulo 29. -/
def o29_677 : Panels.Entry := ⟨((-305,10,310),(290,-145,290),(110,410,95)),1,0,18⟩
/-- Rotation entry 678 in the three-prime certificates modulo 29. -/
def o29_678 : Panels.Entry := ⟨((-175,310,-250),(-190,175,350),(-350,-250,-65)),3,0,18⟩
/-- Rotation entry 679 in the three-prime certificates modulo 29. -/
def o29_679 : Panels.Entry := ⟨((-315,288,-84),(180,84,-387),(240,315,180)),0,6,9⟩
/-- Rotation entry 680 in the three-prime certificates modulo 29. -/
def o29_680 : Panels.Entry := ⟨((-383,10,206),(194,-130,367),(-70,-415,-110)),2,2,6⟩
/-- Rotation entry 681 in the three-prime certificates modulo 29. -/
def o29_681 : Panels.Entry := ⟨((-165,360,180),(360,45,240),(-180,-240,315)),0,0,13⟩
/-- Rotation entry 682 in the three-prime certificates modulo 29. -/
def o29_682 : Panels.Entry := ⟨((65,350,250),(250,175,-310),(-350,190,-175)),2,0,11⟩
/-- Rotation entry 683 in the three-prime certificates modulo 29. -/
def o29_683 : Panels.Entry := ⟨((-219,108,-360),(-108,381,180),(-360,-180,165)),0,1,7⟩
/-- Rotation entry 684 in the three-prime certificates modulo 29. -/
def o29_684 : Panels.Entry := ⟨((-387,84,-180),(-180,-315,240),(84,-288,-315)),0,1,18⟩
/-- Rotation entry 685 in the three-prime certificates modulo 29. -/
def o29_685 : Panels.Entry := ⟨((-165,396,72),(-180,-3,-396),(-360,-180,165)),0,6,7⟩
/-- Rotation entry 686 in the three-prime certificates modulo 29. -/
def o29_686 : Panels.Entry := ⟨((-145,290,-290),(238,-191,-310),(334,262,95)),2,1,21⟩
/-- Rotation entry 687 in the three-prime certificates modulo 29. -/
def o29_687 : Panels.Entry := ⟨((-45,360,240),(408,-45,144),(-144,-240,333)),0,2,12⟩
/-- Rotation entry 688 in the three-prime certificates modulo 29. -/
def o29_688 : Panels.Entry := ⟨((-3,396,-180),(396,-72,-165),(-180,-165,-360)),0,1,25⟩
/-- Rotation entry 689 in the three-prime certificates modulo 29. -/
def o29_689 : Panels.Entry := ⟨((-385,-190,70),(14,-175,-398),(202,-350,161)),2,2,22⟩
/-- Rotation entry 690 in the three-prime certificates modulo 29. -/
def o29_690 : Panels.Entry := ⟨((175,310,250),(350,-250,65),(190,175,-350)),1,0,16⟩
/-- Rotation entry 691 in the three-prime certificates modulo 29. -/
def o29_691 : Panels.Entry := ⟨((-65,430,10),(-410,-65,130),(130,10,415)),1,0,17⟩
/-- Rotation entry 692 in the three-prime certificates modulo 29. -/
def o29_692 : Panels.Entry := ⟨((385,190,70),(170,-385,110),(110,-70,-415)),1,0,21⟩
/-- Rotation entry 693 in the three-prime certificates modulo 29. -/
def o29_693 : Panels.Entry := ⟨((145,290,290),(-410,110,95),(10,305,-310)),4,0,24⟩
/-- Rotation entry 694 in the three-prime certificates modulo 29. -/
def o29_694 : Panels.Entry := ⟨((243,24,-360),(360,-45,240),(24,432,45)),0,1,19⟩
/-- Rotation entry 695 in the three-prime certificates modulo 29. -/
def o29_695 : Panels.Entry := ⟨((-45,360,240),(408,-45,144),(144,240,-333)),0,2,12⟩
/-- Rotation entry 696 in the three-prime certificates modulo 29. -/
def o29_696 : Panels.Entry := ⟨((45,360,240),(-408,-45,144),(-144,240,-333)),0,3,5⟩
/-- Rotation entry 697 in the three-prime certificates modulo 29. -/
def o29_697 : Panels.Entry := ⟨((315,240,-180),(300,-252,189),(0,-261,-348)),0,5,27⟩
/-- Rotation entry 698 in the three-prime certificates modulo 29. -/
def o29_698 : Panels.Entry := ⟨((95,410,110),(46,-122,415),(422,-79,-70)),1,1,8⟩
/-- Rotation entry 699 in the three-prime certificates modulo 29. -/
def o29_699 : Panels.Entry := ⟨((-161,202,-350),(-398,-14,175),(70,385,190)),1,1,15⟩
/-- Rotation entry 700 in the three-prime certificates modulo 29. -/
def o29_700 : Panels.Entry := ⟨((143,374,170),(-170,-110,385),(374,-193,110)),1,1,23⟩
/-- Rotation entry 701 in the three-prime certificates modulo 29. -/
def o29_701 : Panels.Entry := ⟨((31,430,58),(-410,10,145),(142,-65,406)),1,2,1⟩
/-- Rotation entry 702 in the three-prime certificates modulo 29. -/
def o29_702 : Panels.Entry := ⟨((-145,290,290),(322,-110,271),(254,305,-178)),1,2,22⟩
/-- Rotation entry 703 in the three-prime certificates modulo 29. -/
def o29_703 : Panels.Entry := ⟨((415,10,130),(98,-310,-289),(86,305,-298)),1,3,9⟩
/-- Rotation entry 704 in the three-prime certificates modulo 29. -/
def o29_704 : Panels.Entry := ⟨((305,254,-178),(110,-322,-271),(290,-145,290)),1,5,8⟩
/-- Rotation entry 705 in the three-prime certificates modulo 29. -/
def o29_705 : Panels.Entry := ⟨((65,338,266),(-410,130,-65),(130,241,-338)),1,6,14⟩
/-- Rotation entry 706 in the three-prime certificates modulo 29. -/
def o29_706 : Panels.Entry := ⟨((-305,290,110),(-254,-145,-322),(178,290,-271)),4,2,2⟩
/-- Rotation entry 707 in the three-prime certificates modulo 29. -/
def o29_707 : Panels.Entry := ⟨((-95,290,-310),(-262,-290,-191),(-334,145,238)),4,2,3⟩
/-- Rotation entry 708 in the three-prime certificates modulo 29. -/
def o29_708 : Panels.Entry := ⟨((95,310,-290),(-158,-250,-319),(394,-175,-58)),4,2,4⟩
/-- Rotation entry 709 in the three-prime certificates modulo 29. -/
def o29_709 : Panels.Entry := ⟨((319,290,-58),(158,-95,394),(-250,310,175)),4,2,7⟩
/-- Rotation entry 710 in the three-prime certificates modulo 29. -/
def o29_710 : Panels.Entry := ⟨((271,110,-322),(290,-290,145),(178,305,254)),4,2,13⟩
/-- Rotation entry 711 in the three-prime certificates modulo 29. -/
def o29_711 : Panels.Entry := ⟨((145,290,290),(-322,-110,271),(-254,305,-178)),4,3,27⟩
/-- Rotation entry 712 in the three-prime certificates modulo 29. -/
def o29_712 : Panels.Entry := ⟨((219,360,-108),(360,-165,180),(108,-180,-381)),0,2,5⟩
/-- Rotation entry 713 in the three-prime certificates modulo 29. -/
def o29_713 : Panels.Entry := ⟨((-219,360,-108),(-360,-165,180),(-108,-180,-381)),0,3,12⟩
/-- Rotation entry 714 in the three-prime certificates modulo 29. -/
def o29_714 : Panels.Entry := ⟨((-315,84,-288),(-240,180,315),(180,387,-84)),0,5,11⟩
/-- Rotation entry 715 in the three-prime certificates modulo 29. -/
def o29_715 : Panels.Entry := ⟨((95,290,-310),(262,-290,-191),(334,145,238)),1,3,2⟩
/-- Rotation entry 716 in the three-prime certificates modulo 29. -/
def o29_716 : Panels.Entry := ⟨((47,254,350),(-430,-10,65),(-46,353,-250)),1,4,28⟩
/-- Rotation entry 717 in the three-prime certificates modulo 29. -/
def o29_717 : Panels.Entry := ⟨((385,58,-194),(170,-319,242),(-110,-290,-305)),1,6,2⟩
/-- Rotation entry 718 in the three-prime certificates modulo 29. -/
def o29_718 : Panels.Entry := ⟨((-319,58,-290),(242,-194,-305),(170,385,-110)),4,1,28⟩
/-- Rotation entry 719 in the three-prime certificates modulo 29. -/
def o29_719 : Panels.Entry := ⟨((-175,190,-350),(-398,-70,161),(14,385,202)),4,2,25⟩
/-- Rotation entry 720 in the three-prime certificates modulo 29. -/
def o29_720 : Panels.Entry := ⟨((-145,334,238),(-290,95,-310),(290,262,-191)),4,6,29⟩
/-- Rotation entry 721 in the three-prime certificates modulo 29. -/
def o29_721 : Panels.Entry := ⟨((-145,290,290),(410,110,95),(-10,305,-310)),1,0,25⟩
/-- Rotation entry 722 in the three-prime certificates modulo 29. -/
def o29_722 : Panels.Entry := ⟨((-261,0,-348),(-252,-300,189),(240,-315,-180)),0,2,8⟩
/-- Rotation entry 723 in the three-prime certificates modulo 29. -/
def o29_723 : Panels.Entry := ⟨((145,410,-10),(290,-110,-305),(290,-95,310)),4,0,29⟩
/-- Rotation entry 724 in the three-prime certificates modulo 29. -/
def o29_724 : Panels.Entry := ⟨((-145,410,-10),(-290,-110,-305),(-290,-95,310)),1,0,29⟩
/-- Rotation entry 725 in the three-prime certificates modulo 29. -/
def o29_725 : Panels.Entry := ⟨((-305,254,-178),(-110,-322,-271),(-290,-145,290)),4,5,9⟩
/-- Rotation entry 726 in the three-prime certificates modulo 29. -/
def o29_726 : Panels.Entry := ⟨((261,348,0),(240,-180,-315),(252,-189,300)),0,1,11⟩
/-- Rotation entry 727 in the three-prime certificates modulo 29. -/
def o29_727 : Panels.Entry := ⟨((289,130,298),(-310,-10,305),(-98,415,-86)),1,3,8⟩
/-- Rotation entry 728 in the three-prime certificates modulo 29. -/
def o29_728 : Panels.Entry := ⟨((-241,338,-130),(-338,-266,-65),(-130,65,410)),1,4,9⟩
/-- Rotation entry 729 in the three-prime certificates modulo 29. -/
def o29_729 : Panels.Entry := ⟨((143,326,-250),(410,-130,65),(-26,-257,-350)),1,4,14⟩
/-- Rotation entry 730 in the three-prime certificates modulo 29. -/
def o29_730 : Panels.Entry := ⟨((-305,178,-254),(-110,271,322),(290,290,-145)),1,6,11⟩
/-- Rotation entry 731 in the three-prime certificates modulo 29. -/
def o29_731 : Panels.Entry := ⟨((161,202,-350),(398,-14,175),(-70,385,190)),4,4,18⟩
/-- Rotation entry 732 in the three-prime certificates modulo 29. -/
def o29_732 : Panels.Entry := ⟨((65,406,142),(-430,58,31),(10,-145,410)),4,6,2⟩
/-- Rotation entry 733 in the three-prime certificates modulo 29. -/
def o29_733 : Panels.Entry := ⟨((-45,144,-408),(-240,333,144),(360,240,45)),0,5,15⟩
/-- Rotation entry 734 in the three-prime certificates modulo 29. -/
def o29_734 : Panels.Entry := ⟨((-289,130,298),(310,-10,305),(98,415,-86)),4,2,9⟩
/-- Rotation entry 735 in the three-prime certificates modulo 29. -/
def o29_735 : Panels.Entry := ⟨((65,430,10),(410,-65,130),(-130,10,415)),4,0,16⟩
/-- Rotation entry 736 in the three-prime certificates modulo 29. -/
def o29_736 : Panels.Entry := ⟨((-175,310,250),(-350,-250,65),(-190,175,-350)),4,0,17⟩
/-- Rotation entry 737 in the three-prime certificates modulo 29. -/
def o29_737 : Panels.Entry := ⟨((-385,190,70),(-170,-385,110),(-110,-70,-415)),4,0,28⟩
/-- Rotation entry 738 in the three-prime certificates modulo 29. -/
def o29_738 : Panels.Entry := ⟨((-243,24,-360),(-360,-45,240),(-24,432,45)),0,4,14⟩
/-- Rotation entry 739 in the three-prime certificates modulo 29. -/
def o29_739 : Panels.Entry := ⟨((-315,240,-180),(-300,-252,189),(0,-261,-348)),0,5,22⟩
/-- Rotation entry 740 in the three-prime certificates modulo 29. -/
def o29_740 : Panels.Entry := ⟨((-95,310,-290),(158,-250,-319),(-394,-175,-58)),1,3,1⟩
/-- Rotation entry 741 in the three-prime certificates modulo 29. -/
def o29_741 : Panels.Entry := ⟨((305,290,110),(254,-145,-322),(-178,290,-271)),1,3,3⟩
/-- Rotation entry 742 in the three-prime certificates modulo 29. -/
def o29_742 : Panels.Entry := ⟨((-319,290,-58),(-158,-95,394),(250,310,175)),1,3,10⟩
/-- Rotation entry 743 in the three-prime certificates modulo 29. -/
def o29_743 : Panels.Entry := ⟨((-271,110,-322),(-290,-290,145),(-178,305,254)),1,3,20⟩
/-- Rotation entry 744 in the three-prime certificates modulo 29. -/
def o29_744 : Panels.Entry := ⟨((-415,10,130),(-98,-310,-289),(-86,305,-298)),4,2,8⟩
/-- Rotation entry 745 in the three-prime certificates modulo 29. -/
def o29_745 : Panels.Entry := ⟨((-31,430,58),(410,10,145),(-142,-65,406)),4,3,4⟩
/-- Rotation entry 746 in the three-prime certificates modulo 29. -/
def o29_746 : Panels.Entry := ⟨((-95,410,110),(-46,-122,415),(-422,-79,-70)),4,4,9⟩
/-- Rotation entry 747 in the three-prime certificates modulo 29. -/
def o29_747 : Panels.Entry := ⟨((-143,374,170),(170,-110,385),(-374,-193,110)),4,4,26⟩
/-- Rotation entry 748 in the three-prime certificates modulo 29. -/
def o29_748 : Panels.Entry := ⟨((-65,338,266),(410,130,-65),(-130,241,-338)),4,6,19⟩
/-- Rotation entry 749 in the three-prime certificates modulo 29. -/
def o29_749 : Panels.Entry := ⟨((-261,348,0),(-240,-180,-315),(-252,-189,300)),0,4,6⟩
/-- Rotation entry 750 in the three-prime certificates modulo 29. -/
def o29_750 : Panels.Entry := ⟨((315,84,-288),(240,180,315),(-180,387,-84)),0,5,6⟩
/-- Rotation entry 751 in the three-prime certificates modulo 29. -/
def o29_751 : Panels.Entry := ⟨((-65,406,142),(430,58,31),(-10,-145,410)),1,6,3⟩
/-- Rotation entry 752 in the three-prime certificates modulo 29. -/
def o29_752 : Panels.Entry := ⟨((-143,326,-250),(-410,-130,65),(26,-257,-350)),4,1,19⟩
/-- Rotation entry 753 in the three-prime certificates modulo 29. -/
def o29_753 : Panels.Entry := ⟨((-47,254,350),(430,-10,65),(46,353,-250)),4,1,21⟩
/-- Rotation entry 754 in the three-prime certificates modulo 29. -/
def o29_754 : Panels.Entry := ⟨((305,178,-254),(110,271,322),(-290,290,-145)),4,6,6⟩
/-- Rotation entry 755 in the three-prime certificates modulo 29. -/
def o29_755 : Panels.Entry := ⟨((45,144,-408),(240,333,144),(-360,240,45)),0,5,18⟩
/-- Rotation entry 756 in the three-prime certificates modulo 29. -/
def o29_756 : Panels.Entry := ⟨((319,58,-290),(-242,-194,-305),(-170,385,-110)),1,4,21⟩
/-- Rotation entry 757 in the three-prime certificates modulo 29. -/
def o29_757 : Panels.Entry := ⟨((175,190,-350),(398,-70,161),(-14,385,202)),1,3,24⟩
/-- Rotation entry 758 in the three-prime certificates modulo 29. -/
def o29_758 : Panels.Entry := ⟨((-385,58,-194),(-170,-319,242),(110,-290,-305)),4,6,3⟩
/-- Rotation entry 759 in the three-prime certificates modulo 29. -/
def o29_759 : Panels.Entry := ⟨((261,0,-348),(252,-300,189),(-240,-315,-180)),0,3,9⟩
/-- Rotation entry 760 in the three-prime certificates modulo 29. -/
def o29_760 : Panels.Entry := ⟨((145,334,238),(290,95,-310),(-290,262,-191)),1,6,29⟩
/-- Rotation entry 761 in the three-prime certificates modulo 29. -/
def o29_761 : Panels.Entry := ⟨((305,-310,10),(110,95,-410),(290,290,145)),2,0,19⟩
/-- Rotation entry 762 in the three-prime certificates modulo 29. -/
def o29_762 : Panels.Entry := ⟨((-175,-250,310),(-190,350,175),(350,65,250)),2,0,20⟩
/-- Rotation entry 763 in the three-prime certificates modulo 29. -/
def o29_763 : Panels.Entry := ⟨((175,-250,310),(190,350,175),(-350,65,250)),3,0,13⟩
/-- Rotation entry 764 in the three-prime certificates modulo 29. -/
def o29_764 : Panels.Entry := ⟨((45,-240,360),(-24,360,243),(-432,-45,24)),0,2,9⟩
/-- Rotation entry 765 in the three-prime certificates modulo 29. -/
def o29_765 : Panels.Entry := ⟨((261,-240,-252),(348,180,189),(0,-315,300)),0,2,30⟩
/-- Rotation entry 766 in the three-prime certificates modulo 29. -/
def o29_766 : Panels.Entry := ⟨((45,-360,240),(144,240,333),(-408,45,144)),0,3,11⟩
/-- Rotation entry 767 in the three-prime certificates modulo 29. -/
def o29_767 : Panels.Entry := ⟨((381,-180,-108),(180,165,360),(-108,-360,219)),0,3,25⟩
/-- Rotation entry 768 in the three-prime certificates modulo 29. -/
def o29_768 : Panels.Entry := ⟨((3,-180,396),(-180,360,165),(396,165,72)),0,3,27⟩
/-- Rotation entry 769 in the three-prime certificates modulo 29. -/
def o29_769 : Panels.Entry := ⟨((385,-170,110),(194,242,-305),(-58,-319,-290)),2,1,8⟩
/-- Rotation entry 770 in the three-prime certificates modulo 29. -/
def o29_770 : Panels.Entry := ⟨((-95,-110,410),(-418,-49,-110),(74,-418,-95)),2,1,12⟩
/-- Rotation entry 771 in the three-prime certificates modulo 29. -/
def o29_771 : Panels.Entry := ⟨((145,-290,290),(322,271,110),(-254,178,305)),2,1,26⟩
/-- Rotation entry 772 in the three-prime certificates modulo 29. -/
def o29_772 : Panels.Entry := ⟨((193,-110,374),(-110,385,170),(-374,-170,143)),2,2,14⟩
/-- Rotation entry 773 in the three-prime certificates modulo 29. -/
def o29_773 : Panels.Entry := ⟨((31,-410,-142),(-430,-10,-65),(-58,-145,406)),2,2,27⟩
/-- Rotation entry 774 in the three-prime certificates modulo 29. -/
def o29_774 : Panels.Entry := ⟨((145,10,410),(-406,65,142),(-58,-430,31)),2,2,29⟩
/-- Rotation entry 775 in the three-prime certificates modulo 29. -/
def o29_775 : Panels.Entry := ⟨((385,-110,170),(170,374,-143),(110,-193,-374)),2,5,6⟩
/-- Rotation entry 776 in the three-prime certificates modulo 29. -/
def o29_776 : Panels.Entry := ⟨((-145,-406,58),(-410,142,-31),(10,-65,-430)),2,6,5⟩
/-- Rotation entry 777 in the three-prime certificates modulo 29. -/
def o29_777 : Panels.Entry := ⟨((-65,-350,-250),(410,26,-143),(130,-257,326)),2,6,11⟩
/-- Rotation entry 778 in the three-prime certificates modulo 29. -/
def o29_778 : Panels.Entry := ⟨((95,-394,-158),(-290,58,-319),(-310,-175,250)),2,6,23⟩
/-- Rotation entry 779 in the three-prime certificates modulo 29. -/
def o29_779 : Panels.Entry := ⟨((239,-98,350),(-98,386,175),(-350,-175,190)),3,1,8⟩
/-- Rotation entry 780 in the three-prime certificates modulo 29. -/
def o29_780 : Panels.Entry := ⟨((257,-350,26),(130,65,-410),(326,250,143)),3,2,7⟩
/-- Rotation entry 781 in the three-prime certificates modulo 29. -/
def o29_781 : Panels.Entry := ⟨((-65,-430,10),(-406,58,-145),(-142,31,410)),3,4,15⟩
/-- Rotation entry 782 in the three-prime certificates modulo 29. -/
def o29_782 : Panels.Entry := ⟨((-145,-290,290),(-322,271,110),(254,178,305)),3,4,23⟩
/-- Rotation entry 783 in the three-prime certificates modulo 29. -/
def o29_783 : Panels.Entry := ⟨((145,-58,406),(-410,-31,142),(10,-430,-65)),3,5,7⟩
/-- Rotation entry 784 in the three-prime certificates modulo 29. -/
def o29_784 : Panels.Entry := ⟨((65,-350,-250),(-410,26,-143),(-130,-257,326)),3,6,6⟩
/-- Rotation entry 785 in the three-prime certificates modulo 29. -/
def o29_785 : Panels.Entry := ⟨((-95,-394,-158),(290,58,-319),(310,-175,250)),3,6,26⟩
/-- Rotation entry 786 in the three-prime certificates modulo 29. -/
def o29_786 : Panels.Entry := ⟨((175,-250,-310),(362,241,10),(166,-262,305)),4,1,14⟩
/-- Rotation entry 787 in the three-prime certificates modulo 29. -/
def o29_787 : Panels.Entry := ⟨((191,-290,262),(-238,145,334),(310,290,95)),4,3,2⟩
/-- Rotation entry 788 in the three-prime certificates modulo 29. -/
def o29_788 : Panels.Entry := ⟨((95,-410,-110),(-74,95,-418),(-418,-110,49)),4,3,9⟩
/-- Rotation entry 789 in the three-prime certificates modulo 29. -/
def o29_789 : Panels.Entry := ⟨((-65,-130,410),(338,241,130),(266,-338,-65)),4,4,21⟩
/-- Rotation entry 790 in the three-prime certificates modulo 29. -/
def o29_790 : Panels.Entry := ⟨((165,-180,360),(360,240,-45),(-180,315,240)),0,0,16⟩
/-- Rotation entry 791 in the three-prime certificates modulo 29. -/
def o29_791 : Panels.Entry := ⟨((-165,-180,360),(-360,240,-45),(180,315,240)),0,0,17⟩
/-- Rotation entry 792 in the three-prime certificates modulo 29. -/
def o29_792 : Panels.Entry := ⟨((65,-10,430),(130,415,-10),(410,-130,-65)),2,0,13⟩
/-- Rotation entry 793 in the three-prime certificates modulo 29. -/
def o29_793 : Panels.Entry := ⟨((95,-110,410),(-310,-305,-10),(290,-290,-145)),3,0,5⟩
/-- Rotation entry 794 in the three-prime certificates modulo 29. -/
def o29_794 : Panels.Entry := ⟨((-145,-290,290),(-410,95,-110),(-10,310,305)),3,0,28⟩
/-- Rotation entry 795 in the three-prime certificates modulo 29. -/
def o29_795 : Panels.Entry := ⟨((65,-350,250),(-350,-190,-175),(-250,175,310)),4,0,5⟩
/-- Rotation entry 796 in the three-prime certificates modulo 29. -/
def o29_796 : Panels.Entry := ⟨((-45,-360,240),(-408,-45,-144),(144,-240,-333)),0,2,6⟩
/-- Rotation entry 797 in the three-prime certificates modulo 29. -/
def o29_797 : Panels.Entry := ⟨((51,0,432),(0,435,0),(432,0,-51)),0,3,3⟩
/-- Rotation entry 798 in the three-prime certificates modulo 29. -/
def o29_798 : Panels.Entry := ⟨((-45,-240,360),(-24,-360,-243),(432,-45,24)),0,3,8⟩
/-- Rotation entry 799 in the three-prime certificates modulo 29. -/
def o29_799 : Panels.Entry := ⟨((165,-360,180),(72,-165,-396),(-396,-180,3)),0,3,14⟩
/-- Rotation entry 800 in the three-prime certificates modulo 29. -/
def o29_800 : Panels.Entry := ⟨((-261,-252,240),(0,-300,-315),(348,-189,180)),0,4,30⟩
/-- Rotation entry 801 in the three-prime certificates modulo 29. -/
def o29_801 : Panels.Entry := ⟨((367,-194,-130),(-206,-383,-10),(110,-70,415)),2,1,22⟩
/-- Rotation entry 802 in the three-prime certificates modulo 29. -/
def o29_802 : Panels.Entry := ⟨((-239,-98,350),(98,386,175),(350,-175,190)),2,4,9⟩
/-- Rotation entry 803 in the three-prime certificates modulo 29. -/
def o29_803 : Panels.Entry := ⟨((95,-410,110),(-418,-110,-49),(74,-95,-418)),3,2,10⟩
/-- Rotation entry 804 in the three-prime certificates modulo 29. -/
def o29_804 : Panels.Entry := ⟨((239,-350,98),(-350,-190,175),(-98,-175,-386)),3,3,6⟩
/-- Rotation entry 805 in the three-prime certificates modulo 29. -/
def o29_805 : Panels.Entry := ⟨((289,-130,298),(310,-10,-305),(98,415,86)),3,3,10⟩
/-- Rotation entry 806 in the three-prime certificates modulo 29. -/
def o29_806 : Panels.Entry := ⟨((-193,-110,374),(110,385,170),(374,-170,143)),3,3,19⟩
/-- Rotation entry 807 in the three-prime certificates modulo 29. -/
def o29_807 : Panels.Entry := ⟨((31,-142,410),(-58,406,145),(-430,-65,10)),4,1,23⟩
/-- Rotation entry 808 in the three-prime certificates modulo 29. -/
def o29_808 : Panels.Entry := ⟨((-79,-422,70),(-410,95,110),(122,46,415)),4,1,27⟩
/-- Rotation entry 809 in the three-prime certificates modulo 29. -/
def o29_809 : Panels.Entry := ⟨((305,254,178),(290,-145,-290),(110,-322,271)),2,6,7⟩
/-- Rotation entry 810 in the three-prime certificates modulo 29. -/
def o29_810 : Panels.Entry := ⟨((145,-406,58),(410,142,-31),(-10,-65,-430)),3,6,12⟩
/-- Rotation entry 811 in the three-prime certificates modulo 29. -/
def o29_811 : Panels.Entry := ⟨((-65,-10,430),(-130,415,-10),(-410,-130,-65)),3,0,20⟩
/-- Rotation entry 812 in the three-prime certificates modulo 29. -/
def o29_812 : Panels.Entry := ⟨((65,-410,-130),(338,130,-241),(-266,65,-338)),3,2,24⟩
/-- Rotation entry 813 in the three-prime certificates modulo 29. -/
def o29_813 : Panels.Entry := ⟨((-381,-180,-108),(-180,165,360),(108,-360,219)),0,2,24⟩
/-- Rotation entry 814 in the three-prime certificates modulo 29. -/
def o29_814 : Panels.Entry := ⟨((95,290,310),(-410,145,-10),(-110,-290,305)),2,0,3⟩
/-- Rotation entry 815 in the three-prime certificates modulo 29. -/
def o29_815 : Panels.Entry := ⟨((-191,-262,290),(238,-334,-145),(310,95,290)),4,4,1⟩
/-- Rotation entry 816 in the three-prime certificates modulo 29. -/
def o29_816 : Panels.Entry := ⟨((-145,58,406),(-10,430,-65),(410,31,142)),4,6,8⟩
/-- Rotation entry 817 in the three-prime certificates modulo 29. -/
def o29_817 : Panels.Entry := ⟨((305,-10,310),(290,-145,-290),(-110,-410,95)),2,0,17⟩
/-- Rotation entry 818 in the three-prime certificates modulo 29. -/
def o29_818 : Panels.Entry := ⟨((175,-350,-190),(310,250,-175),(-250,65,-350)),2,0,28⟩
/-- Rotation entry 819 in the three-prime certificates modulo 29. -/
def o29_819 : Panels.Entry := ⟨((-145,-290,290),(10,-310,-305),(410,-95,110)),3,0,28⟩
/-- Rotation entry 820 in the three-prime certificates modulo 29. -/
def o29_820 : Panels.Entry := ⟨((45,-240,-360),(-432,-45,-24),(24,-360,243)),0,3,10⟩
/-- Rotation entry 821 in the three-prime certificates modulo 29. -/
def o29_821 : Panels.Entry := ⟨((143,-410,26),(-250,-65,350),(-326,-130,-257)),3,3,21⟩
/-- Rotation entry 822 in the three-prime certificates modulo 29. -/
def o29_822 : Panels.Entry := ⟨((-175,-350,-190),(-310,250,-175),(250,65,-350)),3,0,21⟩
/-- Rotation entry 823 in the three-prime certificates modulo 29. -/
def o29_823 : Panels.Entry := ⟨((415,86,-98),(-130,298,-289),(10,305,310)),3,6,23⟩
/-- Rotation entry 824 in the three-prime certificates modulo 29. -/
def o29_824 : Panels.Entry := ⟨((95,-46,-422),(410,122,79),(110,-415,70)),2,6,24⟩
/-- Rotation entry 825 in the three-prime certificates modulo 29. -/
def o29_825 : Panels.Entry := ⟨((385,170,-110),(58,-319,-290),(194,-242,305)),3,4,9⟩
/-- Rotation entry 826 in the three-prime certificates modulo 29. -/
def o29_826 : Panels.Entry := ⟨((289,-310,98),(-298,-305,-86),(130,-10,-415)),4,3,16⟩
/-- Rotation entry 827 in the three-prime certificates modulo 29. -/
def o29_827 : Panels.Entry := ⟨((-95,-290,-310),(-262,290,-191),(334,145,-238)),2,2,3⟩
/-- Rotation entry 828 in the three-prime certificates modulo 29. -/
def o29_828 : Panels.Entry := ⟨((45,144,408),(240,333,-144),(360,-240,45)),0,6,17⟩
/-- Rotation entry 829 in the three-prime certificates modulo 29. -/
def o29_829 : Panels.Entry := ⟨((-305,-310,10),(-298,289,-130),(86,-98,-415)),3,4,14⟩
/-- Rotation entry 830 in the three-prime certificates modulo 29. -/
def o29_830 : Panels.Entry := ⟨((415,10,-130),(130,-65,410),(-10,-430,-65)),2,0,10⟩
/-- Rotation entry 831 in the three-prime certificates modulo 29. -/
def o29_831 : Panels.Entry := ⟨((65,-350,250),(350,190,175),(-250,175,310)),4,0,5⟩
/-- Rotation entry 832 in the three-prime certificates modulo 29. -/
def o29_832 : Panels.Entry := ⟨((189,-348,180),(-300,0,315),(252,261,240)),0,1,2⟩
/-- Rotation entry 833 in the three-prime certificates modulo 29. -/
def o29_833 : Panels.Entry := ⟨((-45,-240,360),(24,360,243),(432,-45,24)),0,3,8⟩
/-- Rotation entry 834 in the three-prime certificates modulo 29. -/
def o29_834 : Panels.Entry := ⟨((-261,-240,-252),(-348,180,189),(0,-315,300)),0,3,30⟩
/-- Rotation entry 835 in the three-prime certificates modulo 29. -/
def o29_835 : Panels.Entry := ⟨((-95,-410,110),(74,95,418),(-418,110,49)),2,3,7⟩
/-- Rotation entry 836 in the three-prime certificates modulo 29. -/
def o29_836 : Panels.Entry := ⟨((145,-254,-322),(-290,178,-271),(-290,-305,110)),2,5,29⟩
/-- Rotation entry 837 in the three-prime certificates modulo 29. -/
def o29_837 : Panels.Entry := ⟨((-65,-250,-350),(130,326,-257),(410,-143,26)),3,5,8⟩
/-- Rotation entry 838 in the three-prime certificates modulo 29. -/
def o29_838 : Panels.Entry := ⟨((-385,-170,110),(-194,242,-305),(58,-319,-290)),3,4,9⟩
/-- Rotation entry 839 in the three-prime certificates modulo 29. -/
def o29_839 : Panels.Entry := ⟨((65,-250,-350),(-130,326,-257),(-410,-143,26)),2,5,9⟩
/-- Rotation entry 840 in the three-prime certificates modulo 29. -/
def o29_840 : Panels.Entry := ⟨((-145,-58,406),(410,-31,142),(-10,-430,-65)),2,5,10⟩
/-- Rotation entry 841 in the three-prime certificates modulo 29. -/
def o29_841 : Panels.Entry := ⟨((-145,-334,238),(-290,-95,-310),(-290,262,191)),2,5,30⟩
/-- Rotation entry 842 in the three-prime certificates modulo 29. -/
def o29_842 : Panels.Entry := ⟨((95,-410,110),(-74,95,418),(418,110,49)),3,2,10⟩
/-- Rotation entry 843 in the three-prime certificates modulo 29. -/
def o29_843 : Panels.Entry := ⟨((-305,-310,10),(-110,95,-410),(-290,290,145)),3,0,14⟩
/-- Rotation entry 844 in the three-prime certificates modulo 29. -/
def o29_844 : Panels.Entry := ⟨((-189,-348,180),(300,0,315),(-252,261,240)),0,4,3⟩
/-- Rotation entry 845 in the three-prime certificates modulo 29. -/
def o29_845 : Panels.Entry := ⟨((-257,-326,-130),(-350,250,65),(-26,-143,410)),2,1,15⟩
/-- Rotation entry 846 in the three-prime certificates modulo 29. -/
def o29_846 : Panels.Entry := ⟨((367,130,194),(206,-10,-383),(110,-415,70)),2,3,24⟩
/-- Rotation entry 847 in the three-prime certificates modulo 29. -/
def o29_847 : Panels.Entry := ⟨((145,-410,-10),(406,145,-58),(-58,-10,-431)),2,3,30⟩
/-- Rotation entry 848 in the three-prime certificates modulo 29. -/
def o29_848 : Panels.Entry := ⟨((305,-110,290),(178,-271,-290),(-254,-322,145)),3,1,1⟩
/-- Rotation entry 849 in the three-prime certificates modulo 29. -/
def o29_849 : Panels.Entry := ⟨((-31,-410,-142),(430,-10,-65),(58,-145,406)),3,3,22⟩
/-- Rotation entry 850 in the three-prime certificates modulo 29. -/
def o29_850 : Panels.Entry := ⟨((95,-110,410),(418,-49,-110),(-74,-418,-95)),3,4,5⟩
/-- Rotation entry 851 in the three-prime certificates modulo 29. -/
def o29_851 : Panels.Entry := ⟨((257,-326,-130),(350,250,65),(26,-143,410)),3,4,18⟩
/-- Rotation entry 852 in the three-prime certificates modulo 29. -/
def o29_852 : Panels.Entry := ⟨((-305,110,290),(-310,-95,-290),(-10,-410,145)),4,0,1⟩
/-- Rotation entry 853 in the three-prime certificates modulo 29. -/
def o29_853 : Panels.Entry := ⟨((165,-72,396),(360,-165,-180),(180,396,-3)),0,6,6⟩
/-- Rotation entry 854 in the three-prime certificates modulo 29. -/
def o29_854 : Panels.Entry := ⟨((383,-206,-10),(-70,-110,-415),(194,367,-130)),3,1,9⟩
/-- Rotation entry 855 in the three-prime certificates modulo 29. -/
def o29_855 : Panels.Entry := ⟨((-319,-170,242),(-290,110,-305),(-58,385,194)),3,3,30⟩
/-- Rotation entry 856 in the three-prime certificates modulo 29. -/
def o29_856 : Panels.Entry := ⟨((261,-252,240),(0,-300,-315),(-348,-189,180)),0,1,30⟩
/-- Rotation entry 857 in the three-prime certificates modulo 29. -/
def o29_857 : Panels.Entry := ⟨((-385,-110,-170),(-194,305,242),(-58,-290,319)),4,3,12⟩
/-- Rotation entry 858 in the three-prime certificates modulo 29. -/
def o29_858 : Panels.Entry := ⟨((385,-110,-170),(70,415,-110),(-190,-70,-385)),1,0,5⟩
/-- Rotation entry 859 in the three-prime certificates modulo 29. -/
def o29_859 : Panels.Entry := ⟨((189,-180,-348),(300,315,0),(252,-240,261)),0,2,4⟩
/-- Rotation entry 860 in the three-prime certificates modulo 29. -/
def o29_860 : Panels.Entry := ⟨((353,-46,-250),(254,47,350),(-10,-430,65)),1,1,9⟩
/-- Rotation entry 861 in the three-prime certificates modulo 29. -/
def o29_861 : Panels.Entry := ⟨((-95,-410,-110),(-418,110,-49),(-74,-95,418)),1,2,8⟩
/-- Rotation entry 862 in the three-prime certificates modulo 29. -/
def o29_862 : Panels.Entry := ⟨((319,-242,-170),(290,305,110),(-58,194,-385)),1,4,30⟩
/-- Rotation entry 863 in the three-prime certificates modulo 29. -/
def o29_863 : Panels.Entry := ⟨((49,-110,-418),(110,410,-95),(418,-95,74)),2,2,17⟩
/-- Rotation entry 864 in the three-prime certificates modulo 29. -/
def o29_864 : Panels.Entry := ⟨((353,-10,-254),(250,-65,350),(-46,-430,-47)),2,3,28⟩
/-- Rotation entry 865 in the three-prime certificates modulo 29. -/
def o29_865 : Panels.Entry := ⟨((289,-310,-98),(298,305,-86),(130,-10,415)),3,2,15⟩
/-- Rotation entry 866 in the three-prime certificates modulo 29. -/
def o29_866 : Panels.Entry := ⟨((-161,-202,-350),(-70,385,-190),(398,-14,-175)),3,4,17⟩
/-- Rotation entry 867 in the three-prime certificates modulo 29. -/
def o29_867 : Panels.Entry := ⟨((315,0,-300),(180,348,189),(240,-261,252)),0,5,3⟩
/-- Rotation entry 868 in the three-prime certificates modulo 29. -/
def o29_868 : Panels.Entry := ⟨((47,-430,46),(-350,-65,-250),(-254,10,353)),2,2,20⟩
/-- Rotation entry 869 in the three-prime certificates modulo 29. -/
def o29_869 : Panels.Entry := ⟨((175,-98,386),(350,239,-98),(190,-350,-175)),2,5,20⟩
/-- Rotation entry 870 in the three-prime certificates modulo 29. -/
def o29_870 : Panels.Entry := ⟨((-65,-266,338),(410,65,130),(130,-338,-241)),2,6,18⟩
/-- Rotation entry 871 in the three-prime certificates modulo 29. -/
def o29_871 : Panels.Entry := ⟨((-145,-410,-10),(-406,145,-58),(58,-10,-431)),3,2,30⟩
/-- Rotation entry 872 in the three-prime certificates modulo 29. -/
def o29_872 : Panels.Entry := ⟨((-31,-410,142),(-58,145,406),(-430,10,-65)),4,2,21⟩
/-- Rotation entry 873 in the three-prime certificates modulo 29. -/
def o29_873 : Panels.Entry := ⟨((-305,-298,86),(-10,130,415),(310,-289,98)),4,5,23⟩
/-- Rotation entry 874 in the three-prime certificates modulo 29. -/
def o29_874 : Panels.Entry := ⟨((415,98,86),(-10,310,-305),(130,-289,-298)),4,6,27⟩
/-- Rotation entry 875 in the three-prime certificates modulo 29. -/
def o29_875 : Panels.Entry := ⟨((287,190,266),(-266,-70,337),(190,-385,70)),3,2,9⟩
/-- Rotation entry 876 in the three-prime certificates modulo 29. -/
def o29_876 : Panels.Entry := ⟨((-257,-26,-350),(-326,-143,250),(130,-410,-65)),1,1,6⟩
/-- Rotation entry 877 in the three-prime certificates modulo 29. -/
def o29_877 : Panels.Entry := ⟨((191,-238,-310),(-262,-334,95),(-290,145,-290)),1,4,8⟩
/-- Rotation entry 878 in the three-prime certificates modulo 29. -/
def o29_878 : Panels.Entry := ⟨((385,58,-194),(-170,319,-242),(-110,-290,-305)),1,6,2⟩
/-- Rotation entry 879 in the three-prime certificates modulo 29. -/
def o29_879 : Panels.Entry := ⟨((305,-310,10),(298,289,-130),(-86,-98,-415)),2,1,19⟩
/-- Rotation entry 880 in the three-prime certificates modulo 29. -/
def o29_880 : Panels.Entry := ⟨((-319,-58,-290),(-158,394,95),(-250,-175,310)),2,4,11⟩
/-- Rotation entry 881 in the three-prime certificates modulo 29. -/
def o29_881 : Panels.Entry := ⟨((-95,-46,-422),(-410,122,79),(-110,-415,70)),3,6,25⟩
/-- Rotation entry 882 in the three-prime certificates modulo 29. -/
def o29_882 : Panels.Entry := ⟨((-45,-240,-360),(432,-45,-24),(-24,-360,243)),0,2,7⟩
/-- Rotation entry 883 in the three-prime certificates modulo 29. -/
def o29_883 : Panels.Entry := ⟨((239,98,-350),(350,-175,190),(-98,-386,-175)),2,4,9⟩
/-- Rotation entry 884 in the three-prime certificates modulo 29. -/
def o29_884 : Panels.Entry := ⟨((-65,-338,266),(-410,130,65),(130,241,338)),2,5,13⟩
/-- Rotation entry 885 in the three-prime certificates modulo 29. -/
def o29_885 : Panels.Entry := ⟨((-385,-110,-170),(-70,415,-110),(190,-70,-385)),4,0,12⟩
/-- Rotation entry 886 in the three-prime certificates modulo 29. -/
def o29_886 : Panels.Entry := ⟨((-189,-180,-348),(-300,315,0),(-252,-240,261)),0,3,1⟩
/-- Rotation entry 887 in the three-prime certificates modulo 29. -/
def o29_887 : Panels.Entry := ⟨((45,-360,240),(408,-45,-144),(-144,-240,-333)),0,3,11⟩
/-- Rotation entry 888 in the three-prime certificates modulo 29. -/
def o29_888 : Panels.Entry := ⟨((79,-422,70),(410,95,110),(-122,46,415)),1,4,22⟩
/-- Rotation entry 889 in the three-prime certificates modulo 29. -/
def o29_889 : Panels.Entry := ⟨((161,-202,-350),(70,385,-190),(-398,-14,-175)),2,1,16⟩
/-- Rotation entry 890 in the three-prime certificates modulo 29. -/
def o29_890 : Panels.Entry := ⟨((-289,-310,-98),(-298,305,-86),(-130,-10,415)),2,3,18⟩
/-- Rotation entry 891 in the three-prime certificates modulo 29. -/
def o29_891 : Panels.Entry := ⟨((-353,-10,-254),(-250,-65,350),(46,-430,-47)),3,2,21⟩
/-- Rotation entry 892 in the three-prime certificates modulo 29. -/
def o29_892 : Panels.Entry := ⟨((95,-290,-310),(262,290,-191),(-334,145,-238)),3,3,2⟩
/-- Rotation entry 893 in the three-prime certificates modulo 29. -/
def o29_893 : Panels.Entry := ⟨((-49,-110,-418),(-110,410,-95),(-418,-95,74)),3,3,16⟩
/-- Rotation entry 894 in the three-prime certificates modulo 29. -/
def o29_894 : Panels.Entry := ⟨((-385,-110,170),(-170,374,-143),(-110,-193,-374)),3,5,11⟩
/-- Rotation entry 895 in the three-prime certificates modulo 29. -/
def o29_895 : Panels.Entry := ⟨((-319,-242,-170),(-290,305,110),(58,194,-385)),4,1,30⟩
/-- Rotation entry 896 in the three-prime certificates modulo 29. -/
def o29_896 : Panels.Entry := ⟨((95,-410,-110),(418,110,-49),(74,-95,418)),4,3,9⟩
/-- Rotation entry 897 in the three-prime certificates modulo 29. -/
def o29_897 : Panels.Entry := ⟨((-353,-46,-250),(-254,47,350),(10,-430,65)),4,4,8⟩
/-- Rotation entry 898 in the three-prime certificates modulo 29. -/
def o29_898 : Panels.Entry := ⟨((-47,-430,46),(350,-65,-250),(254,10,353)),3,3,13⟩
/-- Rotation entry 899 in the three-prime certificates modulo 29. -/
def o29_899 : Panels.Entry := ⟨((-175,-98,386),(-350,239,-98),(-190,-350,-175)),3,5,13⟩
/-- Rotation entry 900 in the three-prime certificates modulo 29. -/
def o29_900 : Panels.Entry := ⟨((-239,98,-350),(-350,-175,190),(98,-386,-175)),3,1,8⟩
/-- Rotation entry 901 in the three-prime certificates modulo 29. -/
def o29_901 : Panels.Entry := ⟨((65,-338,266),(410,130,65),(-130,241,338)),3,5,20⟩
/-- Rotation entry 902 in the three-prime certificates modulo 29. -/
def o29_902 : Panels.Entry := ⟨((319,-58,-290),(158,394,95),(250,-175,310)),3,1,6⟩
/-- Rotation entry 903 in the three-prime certificates modulo 29. -/
def o29_903 : Panels.Entry := ⟨((-191,-238,-310),(262,-334,95),(290,145,-290)),4,1,9⟩
/-- Rotation entry 904 in the three-prime certificates modulo 29. -/
def o29_904 : Panels.Entry := ⟨((257,-26,-350),(326,-143,250),(-130,-410,-65)),4,4,11⟩
/-- Rotation entry 905 in the three-prime certificates modulo 29. -/
def o29_905 : Panels.Entry := ⟨((-385,58,-194),(170,319,-242),(110,-290,-305)),4,6,3⟩
/-- Rotation entry 906 in the three-prime certificates modulo 29. -/
def o29_906 : Panels.Entry := ⟨((-315,0,-300),(-180,348,189),(-240,-261,252)),0,5,2⟩
/-- Rotation entry 907 in the three-prime certificates modulo 29. -/
def o29_907 : Panels.Entry := ⟨((-175,-250,-310),(-362,241,10),(-166,-262,305)),1,4,19⟩
/-- Rotation entry 908 in the three-prime certificates modulo 29. -/
def o29_908 : Panels.Entry := ⟨((305,-298,86),(10,130,415),(-310,-289,98)),1,5,26⟩
/-- Rotation entry 909 in the three-prime certificates modulo 29. -/
def o29_909 : Panels.Entry := ⟨((-415,98,86),(10,310,-305),(-130,-289,-298)),1,6,22⟩
/-- Rotation entry 910 in the three-prime certificates modulo 29. -/
def o29_910 : Panels.Entry := ⟨((65,-266,338),(-410,65,130),(-130,-338,-241)),3,6,15⟩
/-- Rotation entry 911 in the three-prime certificates modulo 29. -/
def o29_911 : Panels.Entry := ⟨((-65,-410,-130),(-338,130,-241),(266,65,-338)),2,3,25⟩
/-- Rotation entry 912 in the three-prime certificates modulo 29. -/
def o29_912 : Panels.Entry := ⟨((-287,190,266),(266,-70,337),(-190,-385,70)),2,3,8⟩
/-- Rotation entry 913 in the three-prime certificates modulo 29. -/
def o29_913 : Panels.Entry := ⟨((145,-290,290),(-10,-310,-305),(-410,-95,110)),2,0,21⟩
/-- Rotation entry 914 in the three-prime certificates modulo 29. -/
def o29_914 : Panels.Entry := ⟨((-45,-360,240),(-144,240,333),(408,45,144)),0,2,6⟩
/-- Rotation entry 915 in the three-prime certificates modulo 29. -/
def o29_915 : Panels.Entry := ⟨((-3,-180,396),(180,360,165),(-396,165,72)),0,2,22⟩
/-- Rotation entry 916 in the three-prime certificates modulo 29. -/
def o29_916 : Panels.Entry := ⟨((65,-130,410),(-338,241,130),(-266,-338,-65)),1,1,28⟩
/-- Rotation entry 917 in the three-prime certificates modulo 29. -/
def o29_917 : Panels.Entry := ⟨((-191,-290,262),(238,145,334),(-310,290,95)),1,2,3⟩
/-- Rotation entry 918 in the three-prime certificates modulo 29. -/
def o29_918 : Panels.Entry := ⟨((65,-430,10),(406,58,-145),(142,31,410)),2,1,18⟩
/-- Rotation entry 919 in the three-prime certificates modulo 29. -/
def o29_919 : Panels.Entry := ⟨((-257,-350,26),(-130,65,-410),(-326,250,143)),2,3,10⟩
/-- Rotation entry 920 in the three-prime certificates modulo 29. -/
def o29_920 : Panels.Entry := ⟨((-145,10,410),(406,65,142),(58,-430,31)),3,3,29⟩
/-- Rotation entry 921 in the three-prime certificates modulo 29. -/
def o29_921 : Panels.Entry := ⟨((-65,-350,250),(350,-190,-175),(250,175,310)),1,0,12⟩
/-- Rotation entry 922 in the three-prime certificates modulo 29. -/
def o29_922 : Panels.Entry := ⟨((145,-290,290),(410,95,-110),(10,310,305)),2,0,21⟩
/-- Rotation entry 923 in the three-prime certificates modulo 29. -/
def o29_923 : Panels.Entry := ⟨((-51,0,432),(0,435,0),(-432,0,-51)),0,2,2⟩
/-- Rotation entry 924 in the three-prime certificates modulo 29. -/
def o29_924 : Panels.Entry := ⟨((-165,-360,180),(-72,-165,-396),(396,-180,3)),0,2,19⟩
/-- Rotation entry 925 in the three-prime certificates modulo 29. -/
def o29_925 : Panels.Entry := ⟨((415,-110,70),(46,-95,-422),(-122,-410,79)),1,2,15⟩
/-- Rotation entry 926 in the three-prime certificates modulo 29. -/
def o29_926 : Panels.Entry := ⟨((145,58,406),(10,430,-65),(-410,31,142)),1,6,9⟩
/-- Rotation entry 927 in the three-prime certificates modulo 29. -/
def o29_927 : Panels.Entry := ⟨((-95,-410,110),(418,-110,-49),(-74,-95,-418)),2,3,7⟩
/-- Rotation entry 928 in the three-prime certificates modulo 29. -/
def o29_928 : Panels.Entry := ⟨((-305,-110,290),(-178,-271,-290),(254,-322,145)),2,4,4⟩
/-- Rotation entry 929 in the three-prime certificates modulo 29. -/
def o29_929 : Panels.Entry := ⟨((-367,130,194),(-206,-10,-383),(-110,-415,70)),3,2,25⟩
/-- Rotation entry 930 in the three-prime certificates modulo 29. -/
def o29_930 : Panels.Entry := ⟨((385,-110,-170),(194,305,242),(58,-290,319)),1,2,5⟩
/-- Rotation entry 931 in the three-prime certificates modulo 29. -/
def o29_931 : Panels.Entry := ⟨((-305,254,178),(-290,-145,-290),(-110,-322,271)),3,6,10⟩
/-- Rotation entry 932 in the three-prime certificates modulo 29. -/
def o29_932 : Panels.Entry := ⟨((-367,-194,-130),(206,-383,-10),(-110,-70,415)),3,4,27⟩
/-- Rotation entry 933 in the three-prime certificates modulo 29. -/
def o29_933 : Panels.Entry := ⟨((305,110,290),(310,-95,-290),(10,-410,145)),1,0,4⟩
/-- Rotation entry 934 in the three-prime certificates modulo 29. -/
def o29_934 : Panels.Entry := ⟨((-165,-72,396),(-360,-165,-180),(-180,396,-3)),0,6,11⟩
/-- Rotation entry 935 in the three-prime certificates modulo 29. -/
def o29_935 : Panels.Entry := ⟨((319,-170,242),(290,110,-305),(58,385,194)),2,2,30⟩
/-- Rotation entry 936 in the three-prime certificates modulo 29. -/
def o29_936 : Panels.Entry := ⟨((-383,-206,-10),(70,-110,-415),(-194,367,-130)),2,4,8⟩
/-- Rotation entry 937 in the three-prime certificates modulo 29. -/
def o29_937 : Panels.Entry := ⟨((-239,-350,98),(350,-190,175),(98,-175,-386)),2,2,11⟩
/-- Rotation entry 938 in the three-prime certificates modulo 29. -/
def o29_938 : Panels.Entry := ⟨((-65,-350,250),(-350,190,175),(250,175,310)),1,0,12⟩
/-- Rotation entry 939 in the three-prime certificates modulo 29. -/
def o29_939 : Panels.Entry := ⟨((-305,-10,310),(-290,-145,-290),(110,-410,95)),3,0,16⟩
/-- Rotation entry 940 in the three-prime certificates modulo 29. -/
def o29_940 : Panels.Entry := ⟨((-31,-142,410),(58,406,145),(430,-65,10)),1,4,26⟩
/-- Rotation entry 941 in the three-prime certificates modulo 29. -/
def o29_941 : Panels.Entry := ⟨((-415,10,-130),(-130,-65,410),(10,-430,-65)),3,0,7⟩
/-- Rotation entry 942 in the three-prime certificates modulo 29. -/
def o29_942 : Panels.Entry := ⟨((-143,-410,26),(250,-65,350),(326,-130,-257)),2,2,28⟩
/-- Rotation entry 943 in the three-prime certificates modulo 29. -/
def o29_943 : Panels.Entry := ⟨((-45,144,408),(-240,333,-144),(-360,-240,45)),0,6,16⟩
/-- Rotation entry 944 in the three-prime certificates modulo 29. -/
def o29_944 : Panels.Entry := ⟨((-415,86,-98),(130,298,-289),(-10,305,310)),2,6,26⟩
/-- Rotation entry 945 in the three-prime certificates modulo 29. -/
def o29_945 : Panels.Entry := ⟨((-65,10,430),(142,-410,31),(-406,-145,-58)),1,2,14⟩
/-- Rotation entry 946 in the three-prime certificates modulo 29. -/
def o29_946 : Panels.Entry := ⟨((-289,-310,98),(298,-305,-86),(-130,-10,-415)),1,2,17⟩
/-- Rotation entry 947 in the three-prime certificates modulo 29. -/
def o29_947 : Panels.Entry := ⟨((-385,170,-110),(-58,-319,-290),(-194,-242,305)),2,1,8⟩
/-- Rotation entry 948 in the three-prime certificates modulo 29. -/
def o29_948 : Panels.Entry := ⟨((-95,-110,410),(310,-305,-10),(-290,-290,-145)),2,0,12⟩
/-- Rotation entry 949 in the three-prime certificates modulo 29. -/
def o29_949 : Panels.Entry := ⟨((45,-240,360),(24,-360,-243),(-432,-45,24)),0,2,9⟩
/-- Rotation entry 950 in the three-prime certificates modulo 29. -/
def o29_950 : Panels.Entry := ⟨((-289,-130,298),(-310,-10,-305),(-98,415,86)),2,2,7⟩
/-- Rotation entry 951 in the three-prime certificates modulo 29. -/
def o29_951 : Panels.Entry := ⟨((-95,290,310),(410,145,-10),(110,-290,305)),3,0,2⟩
/-- Rotation entry 952 in the three-prime certificates modulo 29. -/
def o29_952 : Panels.Entry := ⟨((191,-262,290),(-238,-334,-145),(-310,95,290)),1,1,4⟩
/-- Rotation entry 953 in the three-prime certificates modulo 29. -/
def o29_953 : Panels.Entry := ⟨((-45,240,360),(-360,180,-165),(240,315,-180)),0,0,10⟩
/-- Rotation entry 954 in the three-prime certificates modulo 29. -/
def o29_954 : Panels.Entry := ⟨((95,-310,290),(-410,10,145),(110,305,290)),1,0,1⟩
/-- Rotation entry 955 in the three-prime certificates modulo 29. -/
def o29_955 : Panels.Entry := ⟨((385,70,190),(110,-415,-70),(-170,-110,385)),1,0,23⟩
/-- Rotation entry 956 in the three-prime certificates modulo 29. -/
def o29_956 : Panels.Entry := ⟨((65,-10,430),(-130,-415,10),(410,-130,-65)),2,0,13⟩
/-- Rotation entry 957 in the three-prime certificates modulo 29. -/
def o29_957 : Panels.Entry := ⟨((65,410,130),(-430,65,10),(-10,-130,415)),2,0,25⟩
/-- Rotation entry 958 in the three-prime certificates modulo 29. -/
def o29_958 : Panels.Entry := ⟨((387,180,84),(-84,315,-288),(-180,240,315)),0,3,19⟩
/-- Rotation entry 959 in the three-prime certificates modulo 29. -/
def o29_959 : Panels.Entry := ⟨((-165,360,180),(-360,-219,108),(180,-108,381)),0,5,13⟩
/-- Rotation entry 960 in the three-prime certificates modulo 29. -/
def o29_960 : Panels.Entry := ⟨((-45,24,432),(-360,-243,-24),(240,-360,45)),0,5,25⟩
/-- Rotation entry 961 in the three-prime certificates modulo 29. -/
def o29_961 : Panels.Entry := ⟨((315,0,300),(240,-261,-252),(180,348,-189)),0,6,2⟩
/-- Rotation entry 962 in the three-prime certificates modulo 29. -/
def o29_962 : Panels.Entry := ⟨((-165,180,360),(-180,-381,108),(360,-108,219)),0,6,15⟩
/-- Rotation entry 963 in the three-prime certificates modulo 29. -/
def o29_963 : Panels.Entry := ⟨((45,432,24),(360,-24,-243),(240,-45,360)),0,6,27⟩
/-- Rotation entry 964 in the three-prime certificates modulo 29. -/
def o29_964 : Panels.Entry := ⟨((-241,-130,338),(130,-410,-65),(338,65,266)),1,3,6⟩
/-- Rotation entry 965 in the three-prime certificates modulo 29. -/
def o29_965 : Panels.Entry := ⟨((-145,-10,410),(-58,-430,-31),(406,-65,142)),1,3,30⟩
/-- Rotation entry 966 in the three-prime certificates modulo 29. -/
def o29_966 : Panels.Entry := ⟨((145,406,58),(410,-142,-31),(10,-65,430)),1,5,6⟩
/-- Rotation entry 967 in the three-prime certificates modulo 29. -/
def o29_967 : Panels.Entry := ⟨((-95,262,334),(-310,191,-238),(290,290,-145)),1,6,20⟩
/-- Rotation entry 968 in the three-prime certificates modulo 29. -/
def o29_968 : Panels.Entry := ⟨((383,206,10),(-194,367,-130),(-70,110,415)),2,4,8⟩
/-- Rotation entry 969 in the three-prime certificates modulo 29. -/
def o29_969 : Panels.Entry := ⟨((319,58,290),(170,-385,-110),(242,194,-305)),2,4,22⟩
/-- Rotation entry 970 in the three-prime certificates modulo 29. -/
def o29_970 : Panels.Entry := ⟨((385,58,194),(110,290,-305),(-170,319,242)),2,5,3⟩
/-- Rotation entry 971 in the three-prime certificates modulo 29. -/
def o29_971 : Panels.Entry := ⟨((95,422,46),(-410,79,122),(110,-70,415)),2,5,22⟩
/-- Rotation entry 972 in the three-prime certificates modulo 29. -/
def o29_972 : Panels.Entry := ⟨((305,86,298),(310,-98,-289),(10,415,-130)),2,5,27⟩
/-- Rotation entry 973 in the three-prime certificates modulo 29. -/
def o29_973 : Panels.Entry := ⟨((241,-250,262),(362,175,-166),(-10,310,305)),3,3,28⟩
/-- Rotation entry 974 in the three-prime certificates modulo 29. -/
def o29_974 : Panels.Entry := ⟨((31,-58,430),(142,-406,-65),(-410,-145,10)),3,4,2⟩
/-- Rotation entry 975 in the three-prime certificates modulo 29. -/
def o29_975 : Panels.Entry := ⟨((175,-250,310),(-394,-158,95),(-58,319,290)),3,4,13⟩
/-- Rotation entry 976 in the three-prime certificates modulo 29. -/
def o29_976 : Panels.Entry := ⟨((319,158,250),(290,-95,-310),(58,-394,175)),3,4,30⟩
/-- Rotation entry 977 in the three-prime certificates modulo 29. -/
def o29_977 : Panels.Entry := ⟨((-95,74,418),(-410,95,-110),(-110,-418,49)),3,6,28⟩
/-- Rotation entry 978 in the three-prime certificates modulo 29. -/
def o29_978 : Panels.Entry := ⟨((95,334,262),(-310,238,-191),(290,145,-290)),4,5,15⟩
/-- Rotation entry 979 in the three-prime certificates modulo 29. -/
def o29_979 : Panels.Entry := ⟨((-65,-130,410),(-250,-326,-143),(350,-257,-26)),4,5,21⟩
/-- Rotation entry 980 in the three-prime certificates modulo 29. -/
def o29_980 : Panels.Entry := ⟨((385,110,170),(170,-374,-143),(-110,-193,374)),4,6,12⟩
/-- Rotation entry 981 in the three-prime certificates modulo 29. -/
def o29_981 : Panels.Entry := ⟨((145,406,-58),(-290,58,-319),(-290,145,290)),2,6,0⟩
/-- Rotation entry 982 in the three-prime certificates modulo 29. -/
def o29_982 : Panels.Entry := ⟨((-145,406,-58),(290,58,-319),(290,145,290)),3,6,0⟩
/-- Rotation entry 983 in the three-prime certificates modulo 29. -/
def o29_983 : Panels.Entry := ⟨((-385,170,110),(-190,-385,-70),(70,-110,415)),1,0,7⟩
/-- Rotation entry 984 in the three-prime certificates modulo 29. -/
def o29_984 : Panels.Entry := ⟨((-65,-10,430),(130,-415,10),(-410,-130,-65)),3,0,20⟩
/-- Rotation entry 985 in the three-prime certificates modulo 29. -/
def o29_985 : Panels.Entry := ⟨((65,130,410),(10,-415,130),(-430,10,65)),3,0,22⟩
/-- Rotation entry 986 in the three-prime certificates modulo 29. -/
def o29_986 : Panels.Entry := ⟨((-65,410,130),(430,65,10),(10,-130,415)),3,0,24⟩
/-- Rotation entry 987 in the three-prime certificates modulo 29. -/
def o29_987 : Panels.Entry := ⟨((-385,70,190),(-110,-415,-70),(170,-110,385)),4,0,26⟩
/-- Rotation entry 988 in the three-prime certificates modulo 29. -/
def o29_988 : Panels.Entry := ⟨((261,240,252),(0,315,-300),(-348,180,189)),0,3,30⟩
/-- Rotation entry 989 in the three-prime certificates modulo 29. -/
def o29_989 : Panels.Entry := ⟨((45,24,432),(360,-243,-24),(-240,-360,45)),0,5,24⟩
/-- Rotation entry 990 in the three-prime certificates modulo 29. -/
def o29_990 : Panels.Entry := ⟨((-45,432,24),(-360,-24,-243),(-240,-45,360)),0,6,22⟩
/-- Rotation entry 991 in the three-prime certificates modulo 29. -/
def o29_991 : Panels.Entry := ⟨((65,-130,410),(250,-326,-143),(-350,-257,-26)),1,5,28⟩
/-- Rotation entry 992 in the three-prime certificates modulo 29. -/
def o29_992 : Panels.Entry := ⟨((-65,406,-142),(-430,-58,31),(10,145,410)),2,5,2⟩
/-- Rotation entry 993 in the three-prime certificates modulo 29. -/
def o29_993 : Panels.Entry := ⟨((-241,130,338),(-338,65,-266),(130,410,-65)),3,3,12⟩
/-- Rotation entry 994 in the three-prime certificates modulo 29. -/
def o29_994 : Panels.Entry := ⟨((319,290,58),(242,-305,194),(-170,110,385)),3,3,25⟩
/-- Rotation entry 995 in the three-prime certificates modulo 29. -/
def o29_995 : Panels.Entry := ⟨((-287,266,190),(-190,70,-385),(266,337,-70)),3,4,11⟩
/-- Rotation entry 996 in the three-prime certificates modulo 29. -/
def o29_996 : Panels.Entry := ⟨((-385,58,194),(-110,290,-305),(170,319,242)),3,5,2⟩
/-- Rotation entry 997 in the three-prime certificates modulo 29. -/
def o29_997 : Panels.Entry := ⟨((65,406,-142),(430,-58,31),(-10,145,410)),3,5,3⟩
/-- Rotation entry 998 in the three-prime certificates modulo 29. -/
def o29_998 : Panels.Entry := ⟨((65,430,-10),(-350,47,-254),(-250,46,353)),3,5,15⟩
/-- Rotation entry 999 in the three-prime certificates modulo 29. -/
def o29_999 : Panels.Entry := ⟨((175,-190,350),(386,175,-98),(-98,350,239)),4,3,25⟩
/-- Rotation entry 1000 in the three-prime certificates modulo 29. -/
def o29_1000 : Panels.Entry := ⟨((-145,406,58),(10,65,-430),(410,142,31)),4,5,11⟩
/-- Rotation entry 1001 in the three-prime certificates modulo 29. -/
def o29_1001 : Panels.Entry := ⟨((-305,194,242),(-290,-58,-319),(110,385,-170)),4,5,20⟩
/-- Rotation entry 1002 in the three-prime certificates modulo 29. -/
def o29_1002 : Panels.Entry := ⟨((95,262,334),(310,191,-238),(-290,290,-145)),4,6,13⟩
/-- Rotation entry 1003 in the three-prime certificates modulo 29. -/
def o29_1003 : Panels.Entry := ⟨((-315,0,300),(-240,-261,-252),(-180,348,-189)),0,6,3⟩
/-- Rotation entry 1004 in the three-prime certificates modulo 29. -/
def o29_1004 : Panels.Entry := ⟨((-385,110,170),(-170,-374,-143),(110,-193,374)),1,6,5⟩
/-- Rotation entry 1005 in the three-prime certificates modulo 29. -/
def o29_1005 : Panels.Entry := ⟨((45,240,360),(360,180,-165),(-240,315,-180)),0,0,7⟩
/-- Rotation entry 1006 in the three-prime certificates modulo 29. -/
def o29_1006 : Panels.Entry := ⟨((-189,-300,252),(180,-315,-240),(348,0,261)),0,3,16⟩
/-- Rotation entry 1007 in the three-prime certificates modulo 29. -/
def o29_1007 : Panels.Entry := ⟨((165,360,180),(360,-219,108),(-180,-108,381)),0,5,20⟩
/-- Rotation entry 1008 in the three-prime certificates modulo 29. -/
def o29_1008 : Panels.Entry := ⟨((-319,170,242),(-58,-385,194),(290,110,305)),1,3,29⟩
/-- Rotation entry 1009 in the three-prime certificates modulo 29. -/
def o29_1009 : Panels.Entry := ⟨((-95,310,290),(334,238,-145),(262,-191,290)),2,4,1⟩
/-- Rotation entry 1010 in the three-prime certificates modulo 29. -/
def o29_1010 : Panels.Entry := ⟨((-65,430,-10),(350,47,-254),(250,46,353)),2,5,18⟩
/-- Rotation entry 1011 in the three-prime certificates modulo 29. -/
def o29_1011 : Panels.Entry := ⟨((175,166,362),(310,-305,-10),(250,262,-241)),2,6,12⟩
/-- Rotation entry 1012 in the three-prime certificates modulo 29. -/
def o29_1012 : Panels.Entry := ⟨((145,322,254),(290,110,-305),(290,-271,178)),2,6,30⟩
/-- Rotation entry 1013 in the three-prime certificates modulo 29. -/
def o29_1013 : Panels.Entry := ⟨((31,410,142),(430,-10,-65),(58,-145,406)),3,3,22⟩
/-- Rotation entry 1014 in the three-prime certificates modulo 29. -/
def o29_1014 : Panels.Entry := ⟨((-305,86,298),(-310,-98,-289),(-10,415,-130)),3,5,22⟩
/-- Rotation entry 1015 in the three-prime certificates modulo 29. -/
def o29_1015 : Panels.Entry := ⟨((145,-334,238),(290,-95,-310),(290,262,191)),3,5,30⟩
/-- Rotation entry 1016 in the three-prime certificates modulo 29. -/
def o29_1016 : Panels.Entry := ⟨((191,-290,262),(310,290,95),(-238,145,334)),4,3,2⟩
/-- Rotation entry 1017 in the three-prime certificates modulo 29. -/
def o29_1017 : Panels.Entry := ⟨((-145,406,58),(-410,-142,-31),(-10,-65,430)),4,5,11⟩
/-- Rotation entry 1018 in the three-prime certificates modulo 29. -/
def o29_1018 : Panels.Entry := ⟨((-95,334,262),(310,238,-191),(-290,145,-290)),1,5,18⟩
/-- Rotation entry 1019 in the three-prime certificates modulo 29. -/
def o29_1019 : Panels.Entry := ⟨((-65,-410,130),(-430,65,-10),(10,130,415)),1,0,26⟩
/-- Rotation entry 1020 in the three-prime certificates modulo 29. -/
def o29_1020 : Panels.Entry := ⟨((-95,-310,290),(410,10,145),(-110,305,290)),4,0,4⟩
/-- Rotation entry 1021 in the three-prime certificates modulo 29. -/
def o29_1021 : Panels.Entry := ⟨((65,-410,130),(430,65,-10),(-10,130,415)),4,0,23⟩
/-- Rotation entry 1022 in the three-prime certificates modulo 29. -/
def o29_1022 : Panels.Entry := ⟨((-165,72,396),(180,396,3),(-360,165,-180)),0,5,5⟩
/-- Rotation entry 1023 in the three-prime certificates modulo 29. -/
def o29_1023 : Panels.Entry := ⟨((-337,266,70),(-266,-287,-190),(-70,-190,385)),2,4,14⟩
/-- Rotation entry 1024 in the three-prime certificates modulo 29. -/
def o29_1024 : Panels.Entry := ⟨((-145,10,410),(-58,430,-31),(-406,-65,-142)),3,3,29⟩
/-- Rotation entry 1025 in the three-prime certificates modulo 29. -/
def o29_1025 : Panels.Entry := ⟨((-305,242,194),(-110,170,-385),(290,319,58)),4,6,18⟩
/-- Rotation entry 1026 in the three-prime certificates modulo 29. -/
def o29_1026 : Panels.Entry := ⟨((165,180,360),(180,-381,108),(-360,-108,219)),0,6,18⟩
/-- Rotation entry 1027 in the three-prime certificates modulo 29. -/
def o29_1027 : Panels.Entry := ⟨((-45,240,360),(-432,-45,-24),(24,-360,243)),0,3,10⟩
/-- Rotation entry 1028 in the three-prime certificates modulo 29. -/
def o29_1028 : Panels.Entry := ⟨((165,72,396),(-180,396,3),(360,165,-180)),0,5,12⟩
/-- Rotation entry 1029 in the three-prime certificates modulo 29. -/
def o29_1029 : Panels.Entry := ⟨((-145,290,290),(334,262,-95),(238,-191,310)),1,1,22⟩
/-- Rotation entry 1030 in the three-prime certificates modulo 29. -/
def o29_1030 : Panels.Entry := ⟨((-145,-10,410),(-58,431,-10),(406,58,145)),1,1,30⟩
/-- Rotation entry 1031 in the three-prime certificates modulo 29. -/
def o29_1031 : Panels.Entry := ⟨((-191,-290,262),(-310,290,95),(238,145,334)),1,2,3⟩
/-- Rotation entry 1032 in the three-prime certificates modulo 29. -/
def o29_1032 : Panels.Entry := ⟨((161,-70,398),(202,385,-14),(-350,190,175)),1,2,12⟩
/-- Rotation entry 1033 in the three-prime certificates modulo 29. -/
def o29_1033 : Panels.Entry := ⟨((-175,-190,350),(-386,175,-98),(98,350,239)),1,2,24⟩
/-- Rotation entry 1034 in the three-prime certificates modulo 29. -/
def o29_1034 : Panels.Entry := ⟨((-241,-130,338),(-130,410,65),(338,65,266)),1,3,6⟩
/-- Rotation entry 1035 in the three-prime certificates modulo 29. -/
def o29_1035 : Panels.Entry := ⟨((289,130,298),(-98,415,-86),(-310,-10,305)),1,3,8⟩
/-- Rotation entry 1036 in the three-prime certificates modulo 29. -/
def o29_1036 : Panels.Entry := ⟨((-337,-70,266),(-70,-385,-190),(266,-190,287)),1,3,15⟩
/-- Rotation entry 1037 in the three-prime certificates modulo 29. -/
def o29_1037 : Panels.Entry := ⟨((385,-194,58),(-110,-305,-290),(-170,-242,319)),1,5,1⟩
/-- Rotation entry 1038 in the three-prime certificates modulo 29. -/
def o29_1038 : Panels.Entry := ⟨((-65,142,406),(-10,410,-145),(430,31,58)),1,5,4⟩
/-- Rotation entry 1039 in the three-prime certificates modulo 29. -/
def o29_1039 : Panels.Entry := ⟨((145,58,406),(-10,431,-58),(410,-10,-145)),1,6,1⟩
/-- Rotation entry 1040 in the three-prime certificates modulo 29. -/
def o29_1040 : Panels.Entry := ⟨((145,-290,290),(254,-178,-305),(-322,-271,-110)),2,1,26⟩
/-- Rotation entry 1041 in the three-prime certificates modulo 29. -/
def o29_1041 : Panels.Entry := ⟨((367,-110,206),(194,-70,-383),(-130,-415,10)),2,2,13⟩
/-- Rotation entry 1042 in the three-prime certificates modulo 29. -/
def o29_1042 : Panels.Entry := ⟨((289,-298,130),(98,-86,-415),(310,305,10)),3,1,5⟩
/-- Rotation entry 1043 in the three-prime certificates modulo 29. -/
def o29_1043 : Panels.Entry := ⟨((305,178,254),(-290,290,145),(-110,-271,322)),3,5,5⟩
/-- Rotation entry 1044 in the three-prime certificates modulo 29. -/
def o29_1044 : Panels.Entry := ⟨((385,-70,190),(190,266,-287),(-70,337,266)),3,5,25⟩
/-- Rotation entry 1045 in the three-prime certificates modulo 29. -/
def o29_1045 : Panels.Entry := ⟨((415,-70,110),(-46,-422,-95),(-122,-79,410)),4,4,20⟩
/-- Rotation entry 1046 in the three-prime certificates modulo 29. -/
def o29_1046 : Panels.Entry := ⟨((145,290,290),(-334,262,-95),(-238,-191,310)),4,4,27⟩
/-- Rotation entry 1047 in the three-prime certificates modulo 29. -/
def o29_1047 : Panels.Entry := ⟨((65,142,406),(10,410,-145),(-430,31,58)),4,5,1⟩
/-- Rotation entry 1048 in the three-prime certificates modulo 29. -/
def o29_1048 : Panels.Entry := ⟨((45,240,360),(432,-45,-24),(-24,-360,243)),0,2,7⟩
/-- Rotation entry 1049 in the three-prime certificates modulo 29. -/
def o29_1049 : Panels.Entry := ⟨((95,110,410),(-418,-49,110),(-74,418,-95)),1,1,11⟩
/-- Rotation entry 1050 in the three-prime certificates modulo 29. -/
def o29_1050 : Panels.Entry := ⟨((-143,-374,170),(-170,-110,-385),(374,-193,-110)),2,1,24⟩
/-- Rotation entry 1051 in the three-prime certificates modulo 29. -/
def o29_1051 : Panels.Entry := ⟨((241,130,338),(338,65,-266),(-130,410,-65)),2,2,5⟩
/-- Rotation entry 1052 in the three-prime certificates modulo 29. -/
def o29_1052 : Panels.Entry := ⟨((337,70,266),(266,-190,-287),(-70,-385,190)),2,2,16⟩
/-- Rotation entry 1053 in the three-prime certificates modulo 29. -/
def o29_1053 : Panels.Entry := ⟨((145,10,410),(58,430,-31),(406,-65,-142)),2,2,29⟩
/-- Rotation entry 1054 in the three-prime certificates modulo 29. -/
def o29_1054 : Panels.Entry := ⟨((95,310,290),(-334,238,-145),(-262,-191,290)),3,1,4⟩
/-- Rotation entry 1055 in the three-prime certificates modulo 29. -/
def o29_1055 : Panels.Entry := ⟨((337,266,70),(266,-287,-190),(70,-190,385)),3,1,19⟩
/-- Rotation entry 1056 in the three-prime certificates modulo 29. -/
def o29_1056 : Panels.Entry := ⟨((175,350,190),(-398,161,70),(-14,-202,385)),3,1,21⟩
/-- Rotation entry 1057 in the three-prime certificates modulo 29. -/
def o29_1057 : Panels.Entry := ⟨((337,-70,266),(70,-385,-190),(-266,-190,287)),4,2,18⟩
/-- Rotation entry 1058 in the three-prime certificates modulo 29. -/
def o29_1058 : Panels.Entry := ⟨((175,-190,350),(386,175,-98),(98,-350,-239)),4,3,25⟩
/-- Rotation entry 1059 in the three-prime certificates modulo 29. -/
def o29_1059 : Panels.Entry := ⟨((-65,-250,350),(-10,-353,-254),(-430,46,-47)),4,5,7⟩
/-- Rotation entry 1060 in the three-prime certificates modulo 29. -/
def o29_1060 : Panels.Entry := ⟨((-145,58,406),(10,431,-58),(-410,-10,-145)),4,6,4⟩
/-- Rotation entry 1061 in the three-prime certificates modulo 29. -/
def o29_1061 : Panels.Entry := ⟨((-65,130,410),(-350,-257,26),(-250,326,-143)),2,6,27⟩
/-- Rotation entry 1062 in the three-prime certificates modulo 29. -/
def o29_1062 : Panels.Entry := ⟨((387,-84,180),(84,-288,-315),(180,315,-240)),0,1,18⟩
/-- Rotation entry 1063 in the three-prime certificates modulo 29. -/
def o29_1063 : Panels.Entry := ⟨((333,144,240),(-144,408,-45),(240,45,-360)),0,1,22⟩
/-- Rotation entry 1064 in the three-prime certificates modulo 29. -/
def o29_1064 : Panels.Entry := ⟨((415,70,110),(122,-79,-410),(-46,422,-95)),2,1,14⟩
/-- Rotation entry 1065 in the three-prime certificates modulo 29. -/
def o29_1065 : Panels.Entry := ⟨((287,266,190),(190,70,-385),(-266,337,-70)),2,1,6⟩
/-- Rotation entry 1066 in the three-prime certificates modulo 29. -/
def o29_1066 : Panels.Entry := ⟨((-175,350,190),(398,161,70),(14,-202,385)),2,4,28⟩
/-- Rotation entry 1067 in the three-prime certificates modulo 29. -/
def o29_1067 : Panels.Entry := ⟨((-385,-70,190),(-190,266,-287),(70,337,266)),2,5,24⟩
/-- Rotation entry 1068 in the three-prime certificates modulo 29. -/
def o29_1068 : Panels.Entry := ⟨((65,130,410),(350,-257,26),(250,326,-143)),3,6,22⟩
/-- Rotation entry 1069 in the three-prime certificates modulo 29. -/
def o29_1069 : Panels.Entry := ⟨((-145,-58,406),(290,290,145),(-290,319,-58)),2,5,0⟩
/-- Rotation entry 1070 in the three-prime certificates modulo 29. -/
def o29_1070 : Panels.Entry := ⟨((145,-58,406),(-290,290,145),(290,319,-58)),3,5,0⟩
/-- Rotation entry 1071 in the three-prime certificates modulo 29. -/
def o29_1071 : Panels.Entry := ⟨((-415,-70,110),(46,-422,-95),(122,-79,410)),1,1,13⟩
/-- Rotation entry 1072 in the three-prime certificates modulo 29. -/
def o29_1072 : Panels.Entry := ⟨((-305,10,310),(-262,-241,-250),(-166,362,-175)),1,1,18⟩
/-- Rotation entry 1073 in the three-prime certificates modulo 29. -/
def o29_1073 : Panels.Entry := ⟨((241,-130,338),(130,410,65),(-338,65,266)),4,2,11⟩
/-- Rotation entry 1074 in the three-prime certificates modulo 29. -/
def o29_1074 : Panels.Entry := ⟨((319,58,290),(-170,385,110),(242,194,-305)),2,4,22⟩
/-- Rotation entry 1075 in the three-prime certificates modulo 29. -/
def o29_1075 : Panels.Entry := ⟨((-289,-298,130),(-98,-86,-415),(-310,305,10)),2,4,12⟩
/-- Rotation entry 1076 in the three-prime certificates modulo 29. -/
def o29_1076 : Panels.Entry := ⟨((-261,240,252),(0,315,-300),(348,180,189)),0,2,30⟩
/-- Rotation entry 1077 in the three-prime certificates modulo 29. -/
def o29_1077 : Panels.Entry := ⟨((-415,-110,70),(-46,-95,-422),(122,-410,79)),4,3,18⟩
/-- Rotation entry 1078 in the three-prime certificates modulo 29. -/
def o29_1078 : Panels.Entry := ⟨((79,-410,-122),(-422,-95,46),(70,-110,415)),1,3,7⟩
/-- Rotation entry 1079 in the three-prime certificates modulo 29. -/
def o29_1079 : Panels.Entry := ⟨((257,-350,-26),(-130,-65,-410),(-326,-250,143)),4,3,8⟩
/-- Rotation entry 1080 in the three-prime certificates modulo 29. -/
def o29_1080 : Panels.Entry := ⟨((-305,-310,-10),(298,-289,-130),(86,-98,415)),4,4,13⟩
/-- Rotation entry 1081 in the three-prime certificates modulo 29. -/
def o29_1081 : Panels.Entry := ⟨((95,-310,290),(-262,191,290),(-334,-238,-145)),1,4,1⟩
/-- Rotation entry 1082 in the three-prime certificates modulo 29. -/
def o29_1082 : Panels.Entry := ⟨((383,194,70),(206,-367,-110),(-10,-130,415)),2,1,25⟩
/-- Rotation entry 1083 in the three-prime certificates modulo 29. -/
def o29_1083 : Panels.Entry := ⟨((-145,-238,334),(290,-310,-95),(-290,-191,-262)),2,6,29⟩
/-- Rotation entry 1084 in the three-prime certificates modulo 29. -/
def o29_1084 : Panels.Entry := ⟨((145,-238,334),(-290,-310,-95),(290,-191,-262)),3,6,29⟩
/-- Rotation entry 1085 in the three-prime certificates modulo 29. -/
def o29_1085 : Panels.Entry := ⟨((385,170,110),(190,-385,-70),(-70,-110,415)),4,0,10⟩
/-- Rotation entry 1086 in the three-prime certificates modulo 29. -/
def o29_1086 : Panels.Entry := ⟨((-387,180,84),(84,315,-288),(180,240,315)),0,2,14⟩
/-- Rotation entry 1087 in the three-prime certificates modulo 29. -/
def o29_1087 : Panels.Entry := ⟨((-31,-58,430),(-142,-406,-65),(410,-145,10)),2,1,3⟩
/-- Rotation entry 1088 in the three-prime certificates modulo 29. -/
def o29_1088 : Panels.Entry := ⟨((-175,-250,310),(394,-158,95),(58,319,290)),2,1,20⟩
/-- Rotation entry 1089 in the three-prime certificates modulo 29. -/
def o29_1089 : Panels.Entry := ⟨((-319,158,250),(-290,-95,-310),(-58,-394,175)),2,1,30⟩
/-- Rotation entry 1090 in the three-prime certificates modulo 29. -/
def o29_1090 : Panels.Entry := ⟨((-241,-250,262),(-362,175,-166),(10,310,305)),2,2,21⟩
/-- Rotation entry 1091 in the three-prime certificates modulo 29. -/
def o29_1091 : Panels.Entry := ⟨((95,74,418),(410,95,-110),(110,-418,49)),2,6,21⟩
/-- Rotation entry 1092 in the three-prime certificates modulo 29. -/
def o29_1092 : Panels.Entry := ⟨((-383,206,10),(194,367,-130),(70,110,415)),3,1,9⟩
/-- Rotation entry 1093 in the three-prime certificates modulo 29. -/
def o29_1093 : Panels.Entry := ⟨((-319,58,290),(-170,-385,-110),(-242,194,-305)),3,1,27⟩
/-- Rotation entry 1094 in the three-prime certificates modulo 29. -/
def o29_1094 : Panels.Entry := ⟨((-95,422,46),(410,79,122),(-110,-70,415)),3,5,27⟩
/-- Rotation entry 1095 in the three-prime certificates modulo 29. -/
def o29_1095 : Panels.Entry := ⟨((241,-130,338),(-130,-410,-65),(-338,65,266)),4,2,11⟩
/-- Rotation entry 1096 in the three-prime certificates modulo 29. -/
def o29_1096 : Panels.Entry := ⟨((145,-10,410),(58,-430,-31),(-406,-65,142)),4,2,30⟩
/-- Rotation entry 1097 in the three-prime certificates modulo 29. -/
def o29_1097 : Panels.Entry := ⟨((-65,130,410),(-10,-415,130),(430,10,65)),2,0,27⟩
/-- Rotation entry 1098 in the three-prime certificates modulo 29. -/
def o29_1098 : Panels.Entry := ⟨((145,406,58),(-10,65,-430),(-410,142,31)),1,5,6⟩
/-- Rotation entry 1099 in the three-prime certificates modulo 29. -/
def o29_1099 : Panels.Entry := ⟨((305,194,242),(290,-58,-319),(-110,385,-170)),1,5,13⟩
/-- Rotation entry 1100 in the three-prime certificates modulo 29. -/
def o29_1100 : Panels.Entry := ⟨((-319,290,58),(-242,-305,194),(170,110,385)),2,2,24⟩
/-- Rotation entry 1101 in the three-prime certificates modulo 29. -/
def o29_1101 : Panels.Entry := ⟨((189,-300,252),(-180,-315,-240),(-348,0,261)),0,2,17⟩
/-- Rotation entry 1102 in the three-prime certificates modulo 29. -/
def o29_1102 : Panels.Entry := ⟨((-31,410,142),(-430,-10,-65),(-58,-145,406)),2,2,27⟩
/-- Rotation entry 1103 in the three-prime certificates modulo 29. -/
def o29_1103 : Panels.Entry := ⟨((-175,166,362),(-310,-305,-10),(-250,262,-241)),3,6,5⟩
/-- Rotation entry 1104 in the three-prime certificates modulo 29. -/
def o29_1104 : Panels.Entry := ⟨((-145,322,254),(-290,110,-305),(-290,-271,178)),3,6,30⟩
/-- Rotation entry 1105 in the three-prime certificates modulo 29. -/
def o29_1105 : Panels.Entry := ⟨((319,170,242),(58,-385,194),(-290,110,305)),4,2,29⟩
/-- Rotation entry 1106 in the three-prime certificates modulo 29. -/
def o29_1106 : Panels.Entry := ⟨((305,242,194),(110,170,-385),(-290,319,58)),1,6,15⟩
/-- Rotation entry 1107 in the three-prime certificates modulo 29. -/
def o29_1107 : Panels.Entry := ⟨((-305,178,254),(290,290,145),(110,-271,322)),2,5,12⟩
/-- Rotation entry 1108 in the three-prime certificates modulo 29. -/
def o29_1108 : Panels.Entry := ⟨((-367,-110,206),(-194,-70,-383),(130,-415,10)),3,3,20⟩
/-- Rotation entry 1109 in the three-prime certificates modulo 29. -/
def o29_1109 : Panels.Entry := ⟨((-145,-290,290),(-254,-178,-305),(322,-271,-110)),3,4,23⟩
/-- Rotation entry 1110 in the three-prime certificates modulo 29. -/
def o29_1110 : Panels.Entry := ⟨((-289,130,298),(98,415,-86),(310,-10,305)),4,2,9⟩
/-- Rotation entry 1111 in the three-prime certificates modulo 29. -/
def o29_1111 : Panels.Entry := ⟨((-161,-70,398),(-202,385,-14),(350,190,175)),4,3,5⟩
/-- Rotation entry 1112 in the three-prime certificates modulo 29. -/
def o29_1112 : Panels.Entry := ⟨((145,-10,410),(58,431,-10),(-406,58,145)),4,4,30⟩
/-- Rotation entry 1113 in the three-prime certificates modulo 29. -/
def o29_1113 : Panels.Entry := ⟨((-385,-194,58),(110,-305,-290),(170,-242,319)),4,5,4⟩
/-- Rotation entry 1114 in the three-prime certificates modulo 29. -/
def o29_1114 : Panels.Entry := ⟨((-175,-190,350),(-386,175,-98),(-98,-350,-239)),1,2,24⟩
/-- Rotation entry 1115 in the three-prime certificates modulo 29. -/
def o29_1115 : Panels.Entry := ⟨((65,-250,350),(10,-353,-254),(430,46,-47)),1,5,10⟩
/-- Rotation entry 1116 in the three-prime certificates modulo 29. -/
def o29_1116 : Panels.Entry := ⟨((-337,70,266),(-266,-190,-287),(70,-385,190)),3,3,17⟩
/-- Rotation entry 1117 in the three-prime certificates modulo 29. -/
def o29_1117 : Panels.Entry := ⟨((143,-374,170),(170,-110,-385),(-374,-193,-110)),3,4,25⟩
/-- Rotation entry 1118 in the three-prime certificates modulo 29. -/
def o29_1118 : Panels.Entry := ⟨((-95,110,410),(418,-49,110),(74,418,-95)),4,4,6⟩
/-- Rotation entry 1119 in the three-prime certificates modulo 29. -/
def o29_1119 : Panels.Entry := ⟨((305,10,310),(262,-241,-250),(166,362,-175)),4,4,15⟩
/-- Rotation entry 1120 in the three-prime certificates modulo 29. -/
def o29_1120 : Panels.Entry := ⟨((-333,144,240),(144,408,-45),(-240,45,-360)),0,4,27⟩
/-- Rotation entry 1121 in the three-prime certificates modulo 29. -/
def o29_1121 : Panels.Entry := ⟨((-319,58,290),(170,385,110),(-242,194,-305)),3,1,27⟩
/-- Rotation entry 1122 in the three-prime certificates modulo 29. -/
def o29_1122 : Panels.Entry := ⟨((-387,-84,180),(-84,-288,-315),(-180,315,-240)),0,4,15⟩
/-- Rotation entry 1123 in the three-prime certificates modulo 29. -/
def o29_1123 : Panels.Entry := ⟨((-415,70,110),(-122,-79,-410),(46,422,-95)),3,4,19⟩
/-- Rotation entry 1124 in the three-prime certificates modulo 29. -/
def o29_1124 : Panels.Entry := ⟨((305,-310,-10),(-298,-289,-130),(-86,-98,415)),1,1,20⟩
/-- Rotation entry 1125 in the three-prime certificates modulo 29. -/
def o29_1125 : Panels.Entry := ⟨((-257,-350,-26),(130,-65,-410),(326,-250,143)),1,2,9⟩
/-- Rotation entry 1126 in the three-prime certificates modulo 29. -/
def o29_1126 : Panels.Entry := ⟨((-79,-410,-122),(422,-95,46),(-70,-110,415)),4,2,10⟩
/-- Rotation entry 1127 in the three-prime certificates modulo 29. -/
def o29_1127 : Panels.Entry := ⟨((-383,194,70),(-206,-367,-110),(10,-130,415)),3,4,24⟩
/-- Rotation entry 1128 in the three-prime certificates modulo 29. -/
def o29_1128 : Panels.Entry := ⟨((-95,-310,290),(262,191,290),(334,-238,-145)),4,1,4⟩
/-- Rotation entry 1129 in the three-prime certificates modulo 29. -/
def o29_1129 : Panels.Entry := ⟨((45,408,-144),(360,45,240),(240,-144,-333)),0,6,13⟩
/-- Rotation entry 1130 in the three-prime certificates modulo 29. -/
def o29_1130 : Panels.Entry := ⟨((319,250,-158),(290,-310,95),(-58,-175,-394)),1,2,30⟩
/-- Rotation entry 1131 in the three-prime certificates modulo 29. -/
def o29_1131 : Panels.Entry := ⟨((-271,110,-322),(-290,-290,145),(178,-305,-254)),1,3,20⟩
/-- Rotation entry 1132 in the three-prime certificates modulo 29. -/
def o29_1132 : Panels.Entry := ⟨((-145,254,-322),(-290,178,271),(290,305,110)),1,6,30⟩
/-- Rotation entry 1133 in the three-prime certificates modulo 29. -/
def o29_1133 : Panels.Entry := ⟨((193,374,-110),(374,-143,170),(110,-170,-385)),3,1,17⟩
/-- Rotation entry 1134 in the three-prime certificates modulo 29. -/
def o29_1134 : Panels.Entry := ⟨((305,10,-310),(298,-130,289),(86,415,98)),3,2,16⟩
/-- Rotation entry 1135 in the three-prime certificates modulo 29. -/
def o29_1135 : Panels.Entry := ⟨((-49,418,-110),(-418,-74,-95),(110,-95,-410)),4,1,13⟩
/-- Rotation entry 1136 in the three-prime certificates modulo 29. -/
def o29_1136 : Panels.Entry := ⟨((-305,290,-110),(-10,145,410),(310,290,-95)),3,0,3⟩
/-- Rotation entry 1137 in the three-prime certificates modulo 29. -/
def o29_1137 : Panels.Entry := ⟨((-45,408,-144),(-360,45,240),(-240,-144,-333)),0,6,20⟩
/-- Rotation entry 1138 in the three-prime certificates modulo 29. -/
def o29_1138 : Panels.Entry := ⟨((-305,110,-290),(-310,-95,290),(10,410,145)),3,0,1⟩
/-- Rotation entry 1139 in the three-prime certificates modulo 29. -/
def o29_1139 : Panels.Entry := ⟨((305,86,-298),(-10,-415,-130),(310,-98,289)),1,6,28⟩
/-- Rotation entry 1140 in the three-prime certificates modulo 29. -/
def o29_1140 : Panels.Entry := ⟨((191,310,-238),(290,-290,-145),(262,95,334)),3,3,5⟩
/-- Rotation entry 1141 in the three-prime certificates modulo 29. -/
def o29_1141 : Panels.Entry := ⟨((95,-290,-310),(-334,145,-238),(262,290,-191)),3,3,2⟩
/-- Rotation entry 1142 in the three-prime certificates modulo 29. -/
def o29_1142 : Panels.Entry := ⟨((31,410,-142),(430,-10,65),(-58,145,406)),4,2,21⟩
/-- Rotation entry 1143 in the three-prime certificates modulo 29. -/
def o29_1143 : Panels.Entry := ⟨((145,-10,-410),(290,310,95),(-290,305,-110)),3,0,29⟩
/-- Rotation entry 1144 in the three-prime certificates modulo 29. -/
def o29_1144 : Panels.Entry := ⟨((-79,70,-422),(410,-110,-95),(-122,-415,-46)),4,2,24⟩
/-- Rotation entry 1145 in the three-prime certificates modulo 29. -/
def o29_1145 : Panels.Entry := ⟨((65,430,10),(-350,47,254),(250,-46,353)),4,6,16⟩
/-- Rotation entry 1146 in the three-prime certificates modulo 29. -/
def o29_1146 : Panels.Entry := ⟨((-315,-288,-84),(240,-315,180),(180,-84,-387)),0,5,7⟩
/-- Rotation entry 1147 in the three-prime certificates modulo 29. -/
def o29_1147 : Panels.Entry := ⟨((-145,-10,-410),(-290,310,95),(290,305,-110)),2,0,29⟩
/-- Rotation entry 1148 in the three-prime certificates modulo 29. -/
def o29_1148 : Panels.Entry := ⟨((-189,252,-300),(-348,-261,0),(180,-240,-315)),0,4,19⟩
/-- Rotation entry 1149 in the three-prime certificates modulo 29. -/
def o29_1149 : Panels.Entry := ⟨((315,-288,-84),(-240,-315,180),(-180,-84,-387)),0,5,10⟩
/-- Rotation entry 1150 in the three-prime certificates modulo 29. -/
def o29_1150 : Panels.Entry := ⟨((-31,-58,-430),(-410,145,10),(142,406,-65)),1,1,2⟩
/-- Rotation entry 1151 in the three-prime certificates modulo 29. -/
def o29_1151 : Panels.Entry := ⟨((367,-206,-110),(130,10,415),(194,383,-70)),1,4,17⟩
/-- Rotation entry 1152 in the three-prime certificates modulo 29. -/
def o29_1152 : Panels.Entry := ⟨((-145,-238,-334),(-290,-191,262),(290,-310,95)),1,5,30⟩
/-- Rotation entry 1153 in the three-prime certificates modulo 29. -/
def o29_1153 : Panels.Entry := ⟨((385,110,-170),(-194,305,-242),(-58,-290,-319)),3,2,11⟩
/-- Rotation entry 1154 in the three-prime certificates modulo 29. -/
def o29_1154 : Panels.Entry := ⟨((-189,-180,-348),(252,240,-261),(300,-315,0)),0,3,1⟩
/-- Rotation entry 1155 in the three-prime certificates modulo 29. -/
def o29_1155 : Panels.Entry := ⟨((47,46,-430),(350,250,65),(-254,353,10)),3,1,18⟩
/-- Rotation entry 1156 in the three-prime certificates modulo 29. -/
def o29_1156 : Panels.Entry := ⟨((-175,310,-250),(58,290,319),(394,95,-158)),3,2,18⟩
/-- Rotation entry 1157 in the three-prime certificates modulo 29. -/
def o29_1157 : Panels.Entry := ⟨((-143,-410,-26),(-326,130,-257),(250,-65,-350)),1,3,27⟩
/-- Rotation entry 1158 in the three-prime certificates modulo 29. -/
def o29_1158 : Panels.Entry := ⟨((-175,58,-394),(-310,-290,95),(-250,319,158)),3,6,3⟩
/-- Rotation entry 1159 in the three-prime certificates modulo 29. -/
def o29_1159 : Panels.Entry := ⟨((305,-290,-110),(-310,-290,-95),(10,-145,410)),4,0,2⟩
/-- Rotation entry 1160 in the three-prime certificates modulo 29. -/
def o29_1160 : Panels.Entry := ⟨((-241,-338,-130),(338,-266,65),(130,65,-410)),3,1,7⟩
/-- Rotation entry 1161 in the three-prime certificates modulo 29. -/
def o29_1161 : Panels.Entry := ⟨((175,-98,-386),(-350,-239,-98),(-190,350,-175)),1,6,19⟩
/-- Rotation entry 1162 in the three-prime certificates modulo 29. -/
def o29_1162 : Panels.Entry := ⟨((189,252,-300),(348,-261,0),(-180,-240,-315)),0,1,14⟩
/-- Rotation entry 1163 in the three-prime certificates modulo 29. -/
def o29_1163 : Panels.Entry := ⟨((95,74,-418),(410,95,110),(-110,418,49)),1,5,22⟩
/-- Rotation entry 1164 in the three-prime certificates modulo 29. -/
def o29_1164 : Panels.Entry := ⟨((191,238,-310),(290,145,290),(-262,334,95)),3,1,10⟩
/-- Rotation entry 1165 in the three-prime certificates modulo 29. -/
def o29_1165 : Panels.Entry := ⟨((145,-238,-334),(290,-191,262),(-290,-310,95)),4,5,30⟩
/-- Rotation entry 1166 in the three-prime certificates modulo 29. -/
def o29_1166 : Panels.Entry := ⟨((-305,110,-290),(-242,170,319),(-194,-385,58)),3,2,1⟩
/-- Rotation entry 1167 in the three-prime certificates modulo 29. -/
def o29_1167 : Panels.Entry := ⟨((-415,10,-130),(70,383,-194),(110,-206,-367)),3,6,7⟩
/-- Rotation entry 1168 in the three-prime certificates modulo 29. -/
def o29_1168 : Panels.Entry := ⟨((49,418,-110),(418,-74,-95),(-110,-95,-410)),1,4,20⟩
/-- Rotation entry 1169 in the three-prime certificates modulo 29. -/
def o29_1169 : Panels.Entry := ⟨((-305,10,-310),(-298,-130,289),(-86,415,98)),2,3,17⟩
/-- Rotation entry 1170 in the three-prime certificates modulo 29. -/
def o29_1170 : Panels.Entry := ⟨((-193,374,-110),(-374,-143,170),(-110,-170,-385)),2,4,16⟩
/-- Rotation entry 1171 in the three-prime certificates modulo 29. -/
def o29_1171 : Panels.Entry := ⟨((271,110,-322),(290,-290,145),(-178,-305,-254)),4,2,13⟩
/-- Rotation entry 1172 in the three-prime certificates modulo 29. -/
def o29_1172 : Panels.Entry := ⟨((-319,250,-158),(-290,-310,95),(58,-175,-394)),4,3,30⟩
/-- Rotation entry 1173 in the three-prime certificates modulo 29. -/
def o29_1173 : Panels.Entry := ⟨((305,290,-110),(10,145,410),(-310,290,-95)),2,0,2⟩
/-- Rotation entry 1174 in the three-prime certificates modulo 29. -/
def o29_1174 : Panels.Entry := ⟨((305,110,-290),(310,-95,290),(-10,410,145)),2,0,4⟩
/-- Rotation entry 1175 in the three-prime certificates modulo 29. -/
def o29_1175 : Panels.Entry := ⟨((-191,310,-238),(-290,-290,-145),(-262,95,334)),2,2,12⟩
/-- Rotation entry 1176 in the three-prime certificates modulo 29. -/
def o29_1176 : Panels.Entry := ⟨((79,70,-422),(-410,-110,-95),(122,-415,-46)),1,3,25⟩
/-- Rotation entry 1177 in the three-prime certificates modulo 29. -/
def o29_1177 : Panels.Entry := ⟨((-31,410,-142),(-430,-10,65),(58,145,406)),1,3,28⟩
/-- Rotation entry 1178 in the three-prime certificates modulo 29. -/
def o29_1178 : Panels.Entry := ⟨((-65,430,10),(350,47,254),(-250,-46,353)),1,6,17⟩
/-- Rotation entry 1179 in the three-prime certificates modulo 29. -/
def o29_1179 : Panels.Entry := ⟨((-95,-290,-310),(334,145,-238),(-262,290,-191)),2,2,3⟩
/-- Rotation entry 1180 in the three-prime certificates modulo 29. -/
def o29_1180 : Panels.Entry := ⟨((-305,86,-298),(10,-415,-130),(-310,-98,289)),4,6,21⟩
/-- Rotation entry 1181 in the three-prime certificates modulo 29. -/
def o29_1181 : Panels.Entry := ⟨((-385,110,-170),(194,305,-242),(58,-290,-319)),2,3,6⟩
/-- Rotation entry 1182 in the three-prime certificates modulo 29. -/
def o29_1182 : Panels.Entry := ⟨((-367,-206,-110),(-130,10,415),(-194,383,-70)),4,1,16⟩
/-- Rotation entry 1183 in the three-prime certificates modulo 29. -/
def o29_1183 : Panels.Entry := ⟨((31,-58,-430),(410,145,10),(-142,406,-65)),4,4,3⟩
/-- Rotation entry 1184 in the three-prime certificates modulo 29. -/
def o29_1184 : Panels.Entry := ⟨((-191,238,-310),(-290,145,290),(262,334,95)),2,4,7⟩
/-- Rotation entry 1185 in the three-prime certificates modulo 29. -/
def o29_1185 : Panels.Entry := ⟨((-47,46,-430),(-350,250,65),(254,353,10)),2,4,15⟩
/-- Rotation entry 1186 in the three-prime certificates modulo 29. -/
def o29_1186 : Panels.Entry := ⟨((-95,74,-418),(-410,95,110),(110,418,49)),4,5,27⟩
/-- Rotation entry 1187 in the three-prime certificates modulo 29. -/
def o29_1187 : Panels.Entry := ⟨((175,58,-394),(310,-290,95),(250,319,158)),2,6,2⟩
/-- Rotation entry 1188 in the three-prime certificates modulo 29. -/
def o29_1188 : Panels.Entry := ⟨((305,110,-290),(242,170,319),(194,-385,58)),2,3,4⟩
/-- Rotation entry 1189 in the three-prime certificates modulo 29. -/
def o29_1189 : Panels.Entry := ⟨((415,10,-130),(-70,383,-194),(-110,-206,-367)),2,6,10⟩
/-- Rotation entry 1190 in the three-prime certificates modulo 29. -/
def o29_1190 : Panels.Entry := ⟨((175,310,-250),(-58,290,319),(-394,95,-158)),2,3,15⟩
/-- Rotation entry 1191 in the three-prime certificates modulo 29. -/
def o29_1191 : Panels.Entry := ⟨((241,-338,-130),(-338,-266,65),(-130,65,-410)),2,4,10⟩
/-- Rotation entry 1192 in the three-prime certificates modulo 29. -/
def o29_1192 : Panels.Entry := ⟨((143,-410,-26),(326,130,-257),(-250,-65,-350)),4,2,22⟩
/-- Rotation entry 1193 in the three-prime certificates modulo 29. -/
def o29_1193 : Panels.Entry := ⟨((-305,-290,-110),(310,-290,-95),(-10,-145,410)),1,0,3⟩
/-- Rotation entry 1194 in the three-prime certificates modulo 29. -/
def o29_1194 : Panels.Entry := ⟨((189,-180,-348),(-252,240,-261),(-300,-315,0)),0,2,4⟩
/-- Rotation entry 1195 in the three-prime certificates modulo 29. -/
def o29_1195 : Panels.Entry := ⟨((-175,-98,-386),(350,-239,-98),(190,350,-175)),4,6,14⟩
/-- Rotation entry 1196 in the three-prime certificates modulo 29. -/
def o29_1196 : Panels.Entry := ⟨((319,-290,-58),(-58,-145,406),(290,290,145)),2,2,0⟩
/-- Rotation entry 1197 in the three-prime certificates modulo 29. -/
def o29_1197 : Panels.Entry := ⟨((319,-58,-290),(-58,406,-145),(290,145,290)),3,1,0⟩
/-- Rotation entry 1198 in the three-prime certificates modulo 29. -/
def o29_1198 : Panels.Entry := ⟨((435,0,0),(0,-315,-300),(0,300,-315)),0,0,29⟩
/-- Rotation entry 1199 in the three-prime certificates modulo 29. -/
def o29_1199 : Panels.Entry := ⟨((435,0,0),(0,-300,-315),(0,-315,300)),0,0,30⟩
/-- Rotation entry 1200 in the three-prime certificates modulo 29. -/
def o29_1200 : Panels.Entry := ⟨((415,70,-110),(-70,-190,-385),(-110,385,-170)),1,0,13⟩
/-- Rotation entry 1201 in the three-prime certificates modulo 29. -/
def o29_1201 : Panels.Entry := ⟨((415,-110,70),(-70,-385,-190),(-110,-170,385)),1,0,15⟩
/-- Rotation entry 1202 in the three-prime certificates modulo 29. -/
def o29_1202 : Panels.Entry := ⟨((415,10,-130),(-10,-430,-65),(130,-65,410)),2,0,10⟩
/-- Rotation entry 1203 in the three-prime certificates modulo 29. -/
def o29_1203 : Panels.Entry := ⟨((385,70,-190),(-170,-110,-385),(-110,415,-70)),2,0,24⟩
/-- Rotation entry 1204 in the three-prime certificates modulo 29. -/
def o29_1204 : Panels.Entry := ⟨((415,-130,10),(-10,-65,-430),(130,410,-65)),3,0,12⟩
/-- Rotation entry 1205 in the three-prime certificates modulo 29. -/
def o29_1205 : Panels.Entry := ⟨((385,-190,70),(-170,-385,-110),(-110,-70,415)),3,0,27⟩
/-- Rotation entry 1206 in the three-prime certificates modulo 29. -/
def o29_1206 : Panels.Entry := ⟨((415,-10,-130),(-130,-65,-410),(10,-430,65)),4,0,8⟩
/-- Rotation entry 1207 in the three-prime certificates modulo 29. -/
def o29_1207 : Panels.Entry := ⟨((415,-130,-10),(-130,-410,-65),(10,65,-430)),4,0,11⟩
/-- Rotation entry 1208 in the three-prime certificates modulo 29. -/
def o29_1208 : Panels.Entry := ⟨((415,110,-70),(-110,170,-385),(70,-385,-190)),4,0,18⟩
/-- Rotation entry 1209 in the three-prime certificates modulo 29. -/
def o29_1209 : Panels.Entry := ⟨((415,-70,110),(-110,-385,170),(70,-190,-385)),4,0,20⟩
/-- Rotation entry 1210 in the three-prime certificates modulo 29. -/
def o29_1210 : Panels.Entry := ⟨((333,144,-240),(144,-408,-45),(240,45,360)),0,1,21⟩
/-- Rotation entry 1211 in the three-prime certificates modulo 29. -/
def o29_1211 : Panels.Entry := ⟨((333,-240,144),(144,-45,-408),(240,360,45)),0,2,23⟩
/-- Rotation entry 1212 in the three-prime certificates modulo 29. -/
def o29_1212 : Panels.Entry := ⟨((45,360,240),(-144,240,-333),(408,45,-144)),0,3,5⟩
/-- Rotation entry 1213 in the three-prime certificates modulo 29. -/
def o29_1213 : Panels.Entry := ⟨((387,-180,84),(-180,-240,315),(84,315,288)),0,3,13⟩
/-- Rotation entry 1214 in the three-prime certificates modulo 29. -/
def o29_1214 : Panels.Entry := ⟨((45,240,360),(-144,-333,240),(408,-144,45)),0,4,7⟩
/-- Rotation entry 1215 in the three-prime certificates modulo 29. -/
def o29_1215 : Panels.Entry := ⟨((387,84,-180),(-180,315,-240),(84,288,315)),0,4,15⟩
/-- Rotation entry 1216 in the three-prime certificates modulo 29. -/
def o29_1216 : Panels.Entry := ⟨((315,288,84),(-240,315,-180),(180,-84,-387)),0,5,7⟩
/-- Rotation entry 1217 in the three-prime certificates modulo 29. -/
def o29_1217 : Panels.Entry := ⟨((315,240,-180),(0,-261,-348),(300,-252,189)),0,5,27⟩
/-- Rotation entry 1218 in the three-prime certificates modulo 29. -/
def o29_1218 : Panels.Entry := ⟨((315,84,288),(-240,-180,315),(180,-387,-84)),0,6,5⟩
/-- Rotation entry 1219 in the three-prime certificates modulo 29. -/
def o29_1219 : Panels.Entry := ⟨((315,-180,240),(0,-348,-261),(300,189,-252)),0,6,24⟩
/-- Rotation entry 1220 in the three-prime certificates modulo 29. -/
def o29_1220 : Panels.Entry := ⟨((271,-110,322),(-290,-290,145),(-178,305,254)),1,3,20⟩
/-- Rotation entry 1221 in the three-prime certificates modulo 29. -/
def o29_1221 : Panels.Entry := ⟨((271,322,-110),(-290,145,-290),(-178,254,305)),1,4,18⟩
/-- Rotation entry 1222 in the three-prime certificates modulo 29. -/
def o29_1222 : Panels.Entry := ⟨((287,266,190),(-190,-70,385),(-266,337,-70)),2,1,6⟩
/-- Rotation entry 1223 in the three-prime certificates modulo 29. -/
def o29_1223 : Panels.Entry := ⟨((257,326,130),(-350,250,65),(-26,-143,410)),2,1,15⟩
/-- Rotation entry 1224 in the three-prime certificates modulo 29. -/
def o29_1224 : Panels.Entry := ⟨((305,-10,310),(-262,-241,250),(-166,362,175)),2,1,17⟩
/-- Rotation entry 1225 in the three-prime certificates modulo 29. -/
def o29_1225 : Panels.Entry := ⟨((143,326,250),(-410,130,65),(26,257,-350)),2,4,13⟩
/-- Rotation entry 1226 in the three-prime certificates modulo 29. -/
def o29_1226 : Panels.Entry := ⟨((385,190,-70),(70,-266,-337),(-190,287,-266)),2,6,22⟩
/-- Rotation entry 1227 in the three-prime certificates modulo 29. -/
def o29_1227 : Panels.Entry := ⟨((287,190,266),(-190,385,-70),(-266,-70,337)),3,2,9⟩
/-- Rotation entry 1228 in the three-prime certificates modulo 29. -/
def o29_1228 : Panels.Entry := ⟨((257,130,326),(-350,65,250),(-26,410,-143)),3,2,13⟩
/-- Rotation entry 1229 in the three-prime certificates modulo 29. -/
def o29_1229 : Panels.Entry := ⟨((305,310,-10),(-262,250,-241),(-166,175,362)),3,2,14⟩
/-- Rotation entry 1230 in the three-prime certificates modulo 29. -/
def o29_1230 : Panels.Entry := ⟨((143,250,326),(-410,65,130),(26,-350,257)),3,3,15⟩
/-- Rotation entry 1231 in the three-prime certificates modulo 29. -/
def o29_1231 : Panels.Entry := ⟨((385,-70,190),(70,-337,-266),(-190,-266,287)),3,5,25⟩
/-- Rotation entry 1232 in the three-prime certificates modulo 29. -/
def o29_1232 : Panels.Entry := ⟨((79,122,410),(-70,415,-110),(422,46,-95)),4,1,12⟩
/-- Rotation entry 1233 in the three-prime certificates modulo 29. -/
def o29_1233 : Panels.Entry := ⟨((319,-58,290),(-170,-385,110),(-242,194,305)),4,1,28⟩
/-- Rotation entry 1234 in the three-prime certificates modulo 29. -/
def o29_1234 : Panels.Entry := ⟨((79,410,122),(-70,-110,415),(422,-95,46)),4,2,10⟩
/-- Rotation entry 1235 in the three-prime certificates modulo 29. -/
def o29_1235 : Panels.Entry := ⟨((319,290,-58),(-170,110,-385),(-242,305,194)),4,2,26⟩
/-- Rotation entry 1236 in the three-prime certificates modulo 29. -/
def o29_1236 : Panels.Entry := ⟨((385,-202,14),(-70,-161,-398),(190,350,-175)),4,5,14⟩
/-- Rotation entry 1237 in the three-prime certificates modulo 29. -/
def o29_1237 : Panels.Entry := ⟨((-65,266,338),(-130,-338,241),(410,-65,130)),4,5,16⟩
/-- Rotation entry 1238 in the three-prime certificates modulo 29. -/
def o29_1238 : Panels.Entry := ⟨((95,394,-158),(-310,175,250),(290,58,319)),4,5,25⟩
/-- Rotation entry 1239 in the three-prime certificates modulo 29. -/
def o29_1239 : Panels.Entry := ⟨((385,14,-202),(-70,-398,-161),(190,-175,350)),4,6,17⟩
/-- Rotation entry 1240 in the three-prime certificates modulo 29. -/
def o29_1240 : Panels.Entry := ⟨((-65,338,266),(-130,241,-338),(410,130,-65)),4,6,19⟩
/-- Rotation entry 1241 in the three-prime certificates modulo 29. -/
def o29_1241 : Panels.Entry := ⟨((95,-158,394),(-310,250,175),(290,319,58)),4,6,22⟩
/-- Rotation entry 1242 in the three-prime certificates modulo 29. -/
def o29_1242 : Panels.Entry := ⟨((261,348,0),(0,0,-435),(-348,261,0)),0,1,0⟩
/-- Rotation entry 1243 in the three-prime certificates modulo 29. -/
def o29_1243 : Panels.Entry := ⟨((261,0,348),(0,-435,0),(-348,0,261)),0,2,0⟩
/-- Rotation entry 1244 in the three-prime certificates modulo 29. -/
def o29_1244 : Panels.Entry := ⟨((145,406,-58),(290,-145,-290),(290,-58,319)),2,6,0⟩
/-- Rotation entry 1245 in the three-prime certificates modulo 29. -/
def o29_1245 : Panels.Entry := ⟨((145,-58,406),(290,-290,-145),(290,319,-58)),3,5,0⟩
/-- Rotation entry 1246 in the three-prime certificates modulo 29. -/
def o29_1246 : Panels.Entry := ⟨((145,290,290),(58,290,-319),(-406,145,58)),4,3,0⟩
/-- Rotation entry 1247 in the three-prime certificates modulo 29. -/
def o29_1247 : Panels.Entry := ⟨((145,290,290),(58,-319,290),(-406,58,145)),4,4,0⟩
/-- Rotation entry 1248 in the three-prime certificates modulo 29. -/
def o29_1248 : Panels.Entry := ⟨((95,410,110),(-290,145,-290),(-310,-10,305)),1,0,8⟩
/-- Rotation entry 1249 in the three-prime certificates modulo 29. -/
def o29_1249 : Panels.Entry := ⟨((95,110,410),(-290,-290,145),(-310,305,-10)),1,0,11⟩
/-- Rotation entry 1250 in the three-prime certificates modulo 29. -/
def o29_1250 : Panels.Entry := ⟨((-145,290,290),(-410,-95,-110),(10,310,-305)),1,0,22⟩
/-- Rotation entry 1251 in the three-prime certificates modulo 29. -/
def o29_1251 : Panels.Entry := ⟨((-145,290,290),(-410,-110,-95),(10,-305,310)),1,0,25⟩
/-- Rotation entry 1252 in the three-prime certificates modulo 29. -/
def o29_1252 : Panels.Entry := ⟨((305,290,-110),(-310,290,-95),(-10,-145,-410)),2,0,2⟩
/-- Rotation entry 1253 in the three-prime certificates modulo 29. -/
def o29_1253 : Panels.Entry := ⟨((415,70,110),(-70,-190,385),(110,-385,-170)),2,0,14⟩
/-- Rotation entry 1254 in the three-prime certificates modulo 29. -/
def o29_1254 : Panels.Entry := ⟨((305,-110,290),(-310,-95,290),(-10,-410,-145)),3,0,1⟩
/-- Rotation entry 1255 in the three-prime certificates modulo 29. -/
def o29_1255 : Panels.Entry := ⟨((415,110,70),(-70,385,-190),(110,-170,-385)),3,0,17⟩
/-- Rotation entry 1256 in the three-prime certificates modulo 29. -/
def o29_1256 : Panels.Entry := ⟨((-95,110,410),(290,-290,145),(310,305,-10)),4,0,6⟩
/-- Rotation entry 1257 in the three-prime certificates modulo 29. -/
def o29_1257 : Panels.Entry := ⟨((-95,410,110),(290,145,-290),(310,-10,305)),4,0,9⟩
/-- Rotation entry 1258 in the three-prime certificates modulo 29. -/
def o29_1258 : Panels.Entry := ⟨((385,170,110),(190,-385,-70),(70,110,-415)),4,0,10⟩
/-- Rotation entry 1259 in the three-prime certificates modulo 29. -/
def o29_1259 : Panels.Entry := ⟨((385,110,170),(190,-70,-385),(70,-415,110)),4,0,12⟩
/-- Rotation entry 1260 in the three-prime certificates modulo 29. -/
def o29_1260 : Panels.Entry := ⟨((165,360,180),(72,165,-396),(396,-180,-3)),0,3,20⟩
/-- Rotation entry 1261 in the three-prime certificates modulo 29. -/
def o29_1261 : Panels.Entry := ⟨((315,-240,180),(-84,180,387),(288,315,-84)),0,3,22⟩
/-- Rotation entry 1262 in the three-prime certificates modulo 29. -/
def o29_1262 : Panels.Entry := ⟨((165,180,360),(72,-396,165),(396,-3,-180)),0,4,18⟩
/-- Rotation entry 1263 in the three-prime certificates modulo 29. -/
def o29_1263 : Panels.Entry := ⟨((315,180,-240),(-84,387,180),(288,-84,315)),0,4,25⟩
/-- Rotation entry 1264 in the three-prime certificates modulo 29. -/
def o29_1264 : Panels.Entry := ⟨((315,180,240),(300,-189,-252),(0,-348,261)),0,5,26⟩
/-- Rotation entry 1265 in the three-prime certificates modulo 29. -/
def o29_1265 : Panels.Entry := ⟨((315,240,180),(300,-252,-189),(0,261,-348)),0,6,28⟩
/-- Rotation entry 1266 in the three-prime certificates modulo 29. -/
def o29_1266 : Panels.Entry := ⟨((305,290,110),(-178,290,-271),(254,-145,-322)),1,3,3⟩
/-- Rotation entry 1267 in the three-prime certificates modulo 29. -/
def o29_1267 : Panels.Entry := ⟨((415,10,130),(-86,-305,298),(-98,310,289)),1,3,9⟩
/-- Rotation entry 1268 in the three-prime certificates modulo 29. -/
def o29_1268 : Panels.Entry := ⟨((49,-110,418),(-110,-410,-95),(418,-95,-74)),1,3,18⟩
/-- Rotation entry 1269 in the three-prime certificates modulo 29. -/
def o29_1269 : Panels.Entry := ⟨((-47,430,46),(-254,10,-353),(-350,-65,250)),1,3,19⟩
/-- Rotation entry 1270 in the three-prime certificates modulo 29. -/
def o29_1270 : Panels.Entry := ⟨((143,410,26),(-326,130,-257),(-250,65,350)),1,3,27⟩
/-- Rotation entry 1271 in the three-prime certificates modulo 29. -/
def o29_1271 : Panels.Entry := ⟨((305,110,290),(-178,-271,290),(254,-322,-145)),1,4,4⟩
/-- Rotation entry 1272 in the three-prime certificates modulo 29. -/
def o29_1272 : Panels.Entry := ⟨((415,130,10),(-86,298,-305),(-98,289,310)),1,4,6⟩
/-- Rotation entry 1273 in the three-prime certificates modulo 29. -/
def o29_1273 : Panels.Entry := ⟨((-47,46,430),(-254,-353,10),(-350,250,-65)),1,4,16⟩
/-- Rotation entry 1274 in the three-prime certificates modulo 29. -/
def o29_1274 : Panels.Entry := ⟨((49,418,-110),(-110,-95,-410),(418,-74,-95)),1,4,20⟩
/-- Rotation entry 1275 in the three-prime certificates modulo 29. -/
def o29_1275 : Panels.Entry := ⟨((143,26,410),(-326,-257,130),(-250,350,65)),1,4,24⟩
/-- Rotation entry 1276 in the three-prime certificates modulo 29. -/
def o29_1276 : Panels.Entry := ⟨((415,10,130),(110,206,-367),(-70,383,194)),1,5,9⟩
/-- Rotation entry 1277 in the three-prime certificates modulo 29. -/
def o29_1277 : Panels.Entry := ⟨((65,350,-250),(130,-257,-326),(410,26,143)),1,5,12⟩
/-- Rotation entry 1278 in the three-prime certificates modulo 29. -/
def o29_1278 : Panels.Entry := ⟨((-175,386,98),(190,175,-350),(350,98,239)),1,5,16⟩
/-- Rotation entry 1279 in the three-prime certificates modulo 29. -/
def o29_1279 : Panels.Entry := ⟨((415,130,10),(110,-367,206),(-70,194,383)),1,6,6⟩
/-- Rotation entry 1280 in the three-prime certificates modulo 29. -/
def o29_1280 : Panels.Entry := ⟨((65,-250,350),(130,-326,-257),(410,143,26)),1,6,10⟩
/-- Rotation entry 1281 in the three-prime certificates modulo 29. -/
def o29_1281 : Panels.Entry := ⟨((-175,98,386),(190,-350,175),(350,239,98)),1,6,19⟩
/-- Rotation entry 1282 in the three-prime certificates modulo 29. -/
def o29_1282 : Panels.Entry := ⟨((385,-110,170),(58,-290,-319),(-194,-305,242)),2,3,6⟩
/-- Rotation entry 1283 in the three-prime certificates modulo 29. -/
def o29_1283 : Panels.Entry := ⟨((-95,310,290),(-334,-238,145),(262,-191,290)),2,4,1⟩
/-- Rotation entry 1284 in the three-prime certificates modulo 29. -/
def o29_1284 : Panels.Entry := ⟨((415,130,-10),(86,-298,-305),(98,-289,310)),2,4,5⟩
/-- Rotation entry 1285 in the three-prime certificates modulo 29. -/
def o29_1285 : Panels.Entry := ⟨((383,206,10),(194,-367,130),(-70,110,415)),2,4,8⟩
/-- Rotation entry 1286 in the three-prime certificates modulo 29. -/
def o29_1286 : Panels.Entry := ⟨((49,418,110),(-418,74,-95),(-110,-95,410)),2,4,19⟩
/-- Rotation entry 1287 in the three-prime certificates modulo 29. -/
def o29_1287 : Panels.Entry := ⟨((415,-98,86),(130,289,-298),(10,310,305)),2,5,21⟩
/-- Rotation entry 1288 in the three-prime certificates modulo 29. -/
def o29_1288 : Panels.Entry := ⟨((-95,290,310),(-334,145,-238),(262,290,-191)),3,3,2⟩
/-- Rotation entry 1289 in the three-prime certificates modulo 29. -/
def o29_1289 : Panels.Entry := ⟨((415,-10,130),(86,-305,-298),(98,310,-289)),3,3,7⟩
/-- Rotation entry 1290 in the three-prime certificates modulo 29. -/
def o29_1290 : Panels.Entry := ⟨((383,10,206),(194,130,-367),(-70,415,110)),3,3,11⟩
/-- Rotation entry 1291 in the three-prime certificates modulo 29. -/
def o29_1291 : Panels.Entry := ⟨((49,110,418),(-418,-95,74),(-110,410,-95)),3,3,16⟩
/-- Rotation entry 1292 in the three-prime certificates modulo 29. -/
def o29_1292 : Panels.Entry := ⟨((385,170,-110),(58,-319,-290),(-194,242,-305)),3,4,9⟩
/-- Rotation entry 1293 in the three-prime certificates modulo 29. -/
def o29_1293 : Panels.Entry := ⟨((415,86,-98),(130,-298,289),(10,305,310)),3,6,23⟩
/-- Rotation entry 1294 in the three-prime certificates modulo 29. -/
def o29_1294 : Panels.Entry := ⟨((-261,0,348),(0,-435,0),(348,0,261)),0,3,0⟩
/-- Rotation entry 1295 in the three-prime certificates modulo 29. -/
def o29_1295 : Panels.Entry := ⟨((-261,348,0),(0,0,-435),(348,261,0)),0,4,0⟩
/-- Rotation entry 1296 in the three-prime certificates modulo 29. -/
def o29_1296 : Panels.Entry := ⟨((-315,180,240),(0,348,-261),(300,189,252)),0,5,23⟩
/-- Rotation entry 1297 in the three-prime certificates modulo 29. -/
def o29_1297 : Panels.Entry := ⟨((-315,240,180),(0,-261,348),(300,252,189)),0,6,21⟩
/-- Rotation entry 1298 in the three-prime certificates modulo 29. -/
def o29_1298 : Panels.Entry := ⟨((175,58,394),(-310,290,95),(-250,-319,158)),1,5,3⟩
/-- Rotation entry 1299 in the three-prime certificates modulo 29. -/
def o29_1299 : Panels.Entry := ⟨((175,394,58),(-310,95,290),(-250,158,-319)),1,6,4⟩
/-- Rotation entry 1300 in the three-prime certificates modulo 29. -/
def o29_1300 : Panels.Entry := ⟨((-175,58,394),(-310,-290,-95),(250,-319,158)),4,5,2⟩
/-- Rotation entry 1301 in the three-prime certificates modulo 29. -/
def o29_1301 : Panels.Entry := ⟨((435,0,0),(0,-348,261),(0,-261,-348)),0,5,0⟩
/-- Rotation entry 1302 in the three-prime certificates modulo 29. -/
def o29_1302 : Panels.Entry := ⟨((435,0,0),(0,261,-348),(0,-348,-261)),0,6,0⟩
/-- Rotation entry 1303 in the three-prime certificates modulo 29. -/
def o29_1303 : Panels.Entry := ⟨((319,58,290),(290,-145,-290),(58,406,-145)),2,4,0⟩
/-- Rotation entry 1304 in the three-prime certificates modulo 29. -/
def o29_1304 : Panels.Entry := ⟨((319,290,58),(290,-290,-145),(58,-145,406)),3,3,0⟩
/-- Rotation entry 1305 in the three-prime certificates modulo 29. -/
def o29_1305 : Panels.Entry := ⟨((305,110,-290),(-10,410,145),(310,-95,290)),2,0,4⟩
/-- Rotation entry 1306 in the three-prime certificates modulo 29. -/
def o29_1306 : Panels.Entry := ⟨((385,-110,170),(-190,-70,385),(-70,-415,-110)),2,0,6⟩
/-- Rotation entry 1307 in the three-prime certificates modulo 29. -/
def o29_1307 : Panels.Entry := ⟨((145,-290,290),(-10,-310,-305),(410,95,-110)),2,0,21⟩
/-- Rotation entry 1308 in the three-prime certificates modulo 29. -/
def o29_1308 : Panels.Entry := ⟨((305,-290,110),(-10,145,410),(310,290,-95)),3,0,3⟩
/-- Rotation entry 1309 in the three-prime certificates modulo 29. -/
def o29_1309 : Panels.Entry := ⟨((385,170,-110),(-190,385,-70),(-70,-110,-415)),3,0,9⟩
/-- Rotation entry 1310 in the three-prime certificates modulo 29. -/
def o29_1310 : Panels.Entry := ⟨((145,290,-290),(-10,-305,-310),(410,-110,95)),3,0,23⟩
/-- Rotation entry 1311 in the three-prime certificates modulo 29. -/
def o29_1311 : Panels.Entry := ⟨((165,360,180),(-72,-165,396),(396,-180,-3)),0,3,20⟩
/-- Rotation entry 1312 in the three-prime certificates modulo 29. -/
def o29_1312 : Panels.Entry := ⟨((381,-180,-108),(-180,-165,-360),(-108,-360,219)),0,3,25⟩
/-- Rotation entry 1313 in the three-prime certificates modulo 29. -/
def o29_1313 : Panels.Entry := ⟨((165,180,360),(-72,396,-165),(396,-3,-180)),0,4,18⟩
/-- Rotation entry 1314 in the three-prime certificates modulo 29. -/
def o29_1314 : Panels.Entry := ⟨((381,-108,-180),(-180,-360,-165),(-108,219,-360)),0,4,22⟩
/-- Rotation entry 1315 in the three-prime certificates modulo 29. -/
def o29_1315 : Panels.Entry := ⟨((257,326,-130),(26,143,410),(350,-250,65)),1,1,16⟩
/-- Rotation entry 1316 in the three-prime certificates modulo 29. -/
def o29_1316 : Panels.Entry := ⟨((257,-130,326),(26,410,143),(350,65,-250)),1,2,19⟩
/-- Rotation entry 1317 in the three-prime certificates modulo 29. -/
def o29_1317 : Panels.Entry := ⟨((385,190,70),(-202,350,161),(-14,175,-398)),1,3,21⟩
/-- Rotation entry 1318 in the three-prime certificates modulo 29. -/
def o29_1318 : Panels.Entry := ⟨((175,190,-350),(14,-385,-202),(398,-70,161)),1,3,24⟩
/-- Rotation entry 1319 in the three-prime certificates modulo 29. -/
def o29_1319 : Panels.Entry := ⟨((385,70,190),(-202,161,350),(-14,-398,175)),1,4,23⟩
/-- Rotation entry 1320 in the three-prime certificates modulo 29. -/
def o29_1320 : Panels.Entry := ⟨((175,-350,190),(14,-202,-385),(398,161,-70)),1,4,27⟩
/-- Rotation entry 1321 in the three-prime certificates modulo 29. -/
def o29_1321 : Panels.Entry := ⟨((305,-310,10),(-86,-98,-415),(298,289,-130)),2,1,19⟩
/-- Rotation entry 1322 in the three-prime certificates modulo 29. -/
def o29_1322 : Panels.Entry := ⟨((145,-290,290),(254,-178,-305),(322,271,110)),2,1,26⟩
/-- Rotation entry 1323 in the three-prime certificates modulo 29. -/
def o29_1323 : Panels.Entry := ⟨((271,-290,-178),(110,290,-305),(322,145,254)),2,3,3⟩
/-- Rotation entry 1324 in the three-prime certificates modulo 29. -/
def o29_1324 : Panels.Entry := ⟨((353,-10,-254),(-250,65,-350),(-46,-430,-47)),2,3,28⟩
/-- Rotation entry 1325 in the three-prime certificates modulo 29. -/
def o29_1325 : Panels.Entry := ⟨((239,98,-350),(-98,-386,-175),(350,-175,190)),2,4,9⟩
/-- Rotation entry 1326 in the three-prime certificates modulo 29. -/
def o29_1326 : Panels.Entry := ⟨((319,58,290),(-158,394,95),(250,175,-310)),2,4,11⟩
/-- Rotation entry 1327 in the three-prime certificates modulo 29. -/
def o29_1327 : Panels.Entry := ⟨((337,-266,-70),(-266,-287,-190),(70,190,-385)),2,4,14⟩
/-- Rotation entry 1328 in the three-prime certificates modulo 29. -/
def o29_1328 : Panels.Entry := ⟨((305,10,-310),(-86,-415,-98),(298,-130,289)),3,2,16⟩
/-- Rotation entry 1329 in the three-prime certificates modulo 29. -/
def o29_1329 : Panels.Entry := ⟨((145,290,-290),(254,-305,-178),(322,110,271)),3,2,28⟩
/-- Rotation entry 1330 in the three-prime certificates modulo 29. -/
def o29_1330 : Panels.Entry := ⟨((239,-350,98),(-98,-175,-386),(350,190,-175)),3,3,6⟩
/-- Rotation entry 1331 in the three-prime certificates modulo 29. -/
def o29_1331 : Panels.Entry := ⟨((319,290,58),(-158,95,394),(250,-310,175)),3,3,8⟩
/-- Rotation entry 1332 in the three-prime certificates modulo 29. -/
def o29_1332 : Panels.Entry := ⟨((337,-70,-266),(-266,-190,-287),(70,-385,190)),3,3,17⟩
/-- Rotation entry 1333 in the three-prime certificates modulo 29. -/
def o29_1333 : Panels.Entry := ⟨((271,-178,-290),(110,-305,290),(322,254,145)),3,4,4⟩
/-- Rotation entry 1334 in the three-prime certificates modulo 29. -/
def o29_1334 : Panels.Entry := ⟨((353,-254,-10),(-250,-350,65),(-46,-47,-430)),3,4,26⟩
/-- Rotation entry 1335 in the three-prime certificates modulo 29. -/
def o29_1335 : Panels.Entry := ⟨((431,58,10),(58,-406,-145),(10,-145,410)),4,1,2⟩
/-- Rotation entry 1336 in the three-prime certificates modulo 29. -/
def o29_1336 : Panels.Entry := ⟨((431,10,58),(58,-145,-406),(10,410,-145)),4,2,1⟩
/-- Rotation entry 1337 in the three-prime certificates modulo 29. -/
def o29_1337 : Panels.Entry := ⟨((241,-10,362),(-250,310,175),(262,305,-166)),4,3,7⟩
/-- Rotation entry 1338 in the three-prime certificates modulo 29. -/
def o29_1338 : Panels.Entry := ⟨((287,190,-266),(-266,-70,-337),(-190,385,70)),4,3,10⟩
/-- Rotation entry 1339 in the three-prime certificates modulo 29. -/
def o29_1339 : Panels.Entry := ⟨((241,362,-10),(-250,175,310),(262,-166,305)),4,4,5⟩
/-- Rotation entry 1340 in the three-prime certificates modulo 29. -/
def o29_1340 : Panels.Entry := ⟨((287,-266,190),(-266,-337,-70),(-190,70,385)),4,4,12⟩
/-- Rotation entry 1341 in the three-prime certificates modulo 29. -/
def o29_1341 : Panels.Entry := ⟨((45,240,-360),(-240,315,180),(360,180,165)),0,0,8⟩
/-- Rotation entry 1342 in the three-prime certificates modulo 29. -/
def o29_1342 : Panels.Entry := ⟨((45,-360,240),(-240,180,315),(360,165,180)),0,0,11⟩
/-- Rotation entry 1343 in the three-prime certificates modulo 29. -/
def o29_1343 : Panels.Entry := ⟨((65,430,10),(-410,65,-130),(-130,10,415)),4,0,16⟩
/-- Rotation entry 1344 in the three-prime certificates modulo 29. -/
def o29_1344 : Panels.Entry := ⟨((65,10,430),(-410,-130,65),(-130,415,10)),4,0,19⟩
/-- Rotation entry 1345 in the three-prime certificates modulo 29. -/
def o29_1345 : Panels.Entry := ⟨((3,180,396),(180,360,-165),(396,-165,72)),0,3,21⟩
/-- Rotation entry 1346 in the three-prime certificates modulo 29. -/
def o29_1346 : Panels.Entry := ⟨((3,396,180),(180,-165,360),(396,72,-165)),0,4,23⟩
/-- Rotation entry 1347 in the three-prime certificates modulo 29. -/
def o29_1347 : Panels.Entry := ⟨((333,-240,-144),(-144,45,-408),(-240,-360,45)),0,3,24⟩
/-- Rotation entry 1348 in the three-prime certificates modulo 29. -/
def o29_1348 : Panels.Entry := ⟨((-3,180,-396),(-180,360,165),(396,165,72)),0,3,27⟩
/-- Rotation entry 1349 in the three-prime certificates modulo 29. -/
def o29_1349 : Panels.Entry := ⟨((315,0,-300),(-300,0,-315),(0,-435,0)),0,0,3⟩
/-- Rotation entry 1350 in the three-prime certificates modulo 29. -/
def o29_1350 : Panels.Entry := ⟨((315,-300,0),(-300,-315,0),(0,0,-435)),0,0,4⟩
/-- Rotation entry 1351 in the three-prime certificates modulo 29. -/
def o29_1351 : Panels.Entry := ⟨((315,-240,-180),(-180,-360,165),(-240,-45,-360)),0,0,21⟩
/-- Rotation entry 1352 in the three-prime certificates modulo 29. -/
def o29_1352 : Panels.Entry := ⟨((315,-180,-240),(-180,165,-360),(-240,-360,-45)),0,0,23⟩
/-- Rotation entry 1353 in the three-prime certificates modulo 29. -/
def o29_1353 : Panels.Entry := ⟨((95,-310,-290),(-110,-305,290),(410,-10,145)),2,0,1⟩
/-- Rotation entry 1354 in the three-prime certificates modulo 29. -/
def o29_1354 : Panels.Entry := ⟨((175,-350,-190),(-310,-250,175),(250,-65,350)),2,0,28⟩
/-- Rotation entry 1355 in the three-prime certificates modulo 29. -/
def o29_1355 : Panels.Entry := ⟨((95,-290,-310),(-110,290,-305),(410,145,-10)),3,0,2⟩
/-- Rotation entry 1356 in the three-prime certificates modulo 29. -/
def o29_1356 : Panels.Entry := ⟨((175,-190,-350),(-310,175,-250),(250,350,-65)),3,0,26⟩
/-- Rotation entry 1357 in the three-prime certificates modulo 29. -/
def o29_1357 : Panels.Entry := ⟨((45,360,-240),(24,-243,-360),(432,-24,45)),0,1,6⟩
/-- Rotation entry 1358 in the three-prime certificates modulo 29. -/
def o29_1358 : Panels.Entry := ⟨((261,348,0),(-252,189,300),(-240,180,-315)),0,1,12⟩
/-- Rotation entry 1359 in the three-prime certificates modulo 29. -/
def o29_1359 : Panels.Entry := ⟨((45,-240,360),(24,-360,-243),(432,45,-24)),0,2,9⟩
/-- Rotation entry 1360 in the three-prime certificates modulo 29. -/
def o29_1360 : Panels.Entry := ⟨((261,0,348),(-252,300,189),(-240,-315,180)),0,2,10⟩
/-- Rotation entry 1361 in the three-prime certificates modulo 29. -/
def o29_1361 : Panels.Entry := ⟨((45,-240,-360),(-24,360,-243),(432,45,24)),0,3,10⟩
/-- Rotation entry 1362 in the three-prime certificates modulo 29. -/
def o29_1362 : Panels.Entry := ⟨((45,-360,-240),(-24,-243,360),(432,24,45)),0,4,12⟩
/-- Rotation entry 1363 in the three-prime certificates modulo 29. -/
def o29_1363 : Panels.Entry := ⟨((333,-144,-240),(-144,-408,45),(-240,45,-360)),0,4,27⟩
/-- Rotation entry 1364 in the three-prime certificates modulo 29. -/
def o29_1364 : Panels.Entry := ⟨((161,-202,-350),(-70,-385,190),(398,14,175)),2,1,16⟩
/-- Rotation entry 1365 in the three-prime certificates modulo 29. -/
def o29_1365 : Panels.Entry := ⟨((383,-70,-194),(-10,-415,130),(-206,-110,-367)),2,3,27⟩
/-- Rotation entry 1366 in the three-prime certificates modulo 29. -/
def o29_1366 : Panels.Entry := ⟨((161,-350,-202),(-70,190,-385),(398,175,14)),3,2,19⟩
/-- Rotation entry 1367 in the three-prime certificates modulo 29. -/
def o29_1367 : Panels.Entry := ⟨((383,-194,-70),(-10,130,-415),(-206,-367,-110)),3,4,24⟩
/-- Rotation entry 1368 in the three-prime certificates modulo 29. -/
def o29_1368 : Panels.Entry := ⟨((239,-98,-350),(-350,-175,-190),(98,-386,175)),4,1,7⟩
/-- Rotation entry 1369 in the three-prime certificates modulo 29. -/
def o29_1369 : Panels.Entry := ⟨((385,-70,-190),(14,-398,175),(-202,-161,-350)),4,1,26⟩
/-- Rotation entry 1370 in the three-prime certificates modulo 29. -/
def o29_1370 : Panels.Entry := ⟨((239,-350,-98),(-350,-190,-175),(98,175,-386)),4,2,5⟩
/-- Rotation entry 1371 in the three-prime certificates modulo 29. -/
def o29_1371 : Panels.Entry := ⟨((385,-190,-70),(14,175,-398),(-202,-350,-161)),4,2,28⟩
/-- Rotation entry 1372 in the three-prime certificates modulo 29. -/
def o29_1372 : Panels.Entry := ⟨((305,-110,-290),(-242,170,-319),(-194,-385,-58)),4,3,1⟩
/-- Rotation entry 1373 in the three-prime certificates modulo 29. -/
def o29_1373 : Panels.Entry := ⟨((385,110,170),(-58,-290,319),(194,-305,-242)),4,3,12⟩
/-- Rotation entry 1374 in the three-prime certificates modulo 29. -/
def o29_1374 : Panels.Entry := ⟨((305,-290,-110),(-242,-319,170),(-194,-58,-385)),4,4,2⟩
/-- Rotation entry 1375 in the three-prime certificates modulo 29. -/
def o29_1375 : Panels.Entry := ⟨((385,170,110),(-58,319,-290),(194,-242,-305)),4,4,10⟩
/-- Rotation entry 1376 in the three-prime certificates modulo 29. -/
def o29_1376 : Panels.Entry := ⟨((145,-290,290),(-406,-145,58),(58,-290,-319)),2,3,0⟩
/-- Rotation entry 1377 in the three-prime certificates modulo 29. -/
def o29_1377 : Panels.Entry := ⟨((145,290,-290),(-406,58,-145),(58,-319,-290)),3,4,0⟩
/-- Rotation entry 1378 in the three-prime certificates modulo 29. -/
def o29_1378 : Panels.Entry := ⟨((-3,-396,180),(-180,165,360),(396,72,165)),0,4,24⟩
/-- Rotation entry 1379 in the three-prime certificates modulo 29. -/
def o29_1379 : Panels.Entry := ⟨((145,-290,-290),(-334,-262,95),(238,-191,310)),1,1,22⟩
/-- Rotation entry 1380 in the three-prime certificates modulo 29. -/
def o29_1380 : Panels.Entry := ⟨((145,-290,-290),(-334,95,-262),(238,310,-191)),1,2,25⟩
/-- Rotation entry 1381 in the three-prime certificates modulo 29. -/
def o29_1381 : Panels.Entry := ⟨((175,-310,-250),(-394,-95,-158),(58,290,-319)),4,3,17⟩
/-- Rotation entry 1382 in the three-prime certificates modulo 29. -/
def o29_1382 : Panels.Entry := ⟨((175,-250,-310),(-394,-158,-95),(58,-319,290)),4,4,14⟩
/-- Rotation entry 1383 in the three-prime certificates modulo 29. -/
def o29_1383 : Panels.Entry := ⟨((-95,310,-290),(158,-250,-319),(394,175,58)),1,3,1⟩
/-- Rotation entry 1384 in the three-prime certificates modulo 29. -/
def o29_1384 : Panels.Entry := ⟨((319,58,-290),(-158,394,-95),(-250,-175,-310)),1,4,12⟩
/-- Rotation entry 1385 in the three-prime certificates modulo 29. -/
def o29_1385 : Panels.Entry := ⟨((-95,-290,310),(158,-319,-250),(394,58,175)),1,4,2⟩
/-- Rotation entry 1386 in the three-prime certificates modulo 29. -/
def o29_1386 : Panels.Entry := ⟨((319,-290,58),(-158,-95,394),(-250,-310,-175)),1,3,10⟩
/-- Rotation entry 1387 in the three-prime certificates modulo 29. -/
def o29_1387 : Panels.Entry := ⟨((3,396,-180),(-396,-72,-165),(-180,165,360)),0,4,24⟩
/-- Rotation entry 1388 in the three-prime certificates modulo 29. -/
def o29_1388 : Panels.Entry := ⟨((315,0,-300),(-240,-261,-252),(-180,348,-189)),0,6,3⟩
/-- Rotation entry 1389 in the three-prime certificates modulo 29. -/
def o29_1389 : Panels.Entry := ⟨((45,408,-144),(-360,-45,-240),(240,-144,-333)),0,6,13⟩
/-- Rotation entry 1390 in the three-prime certificates modulo 29. -/
def o29_1390 : Panels.Entry := ⟨((315,240,180),(0,-261,348),(-300,252,189)),0,6,28⟩
/-- Rotation entry 1391 in the three-prime certificates modulo 29. -/
def o29_1391 : Panels.Entry := ⟨((79,70,-422),(122,-415,-46),(410,110,95)),1,3,25⟩
/-- Rotation entry 1392 in the three-prime certificates modulo 29. -/
def o29_1392 : Panels.Entry := ⟨((271,290,-178),(110,-290,-305),(-322,145,-254)),4,3,3⟩
/-- Rotation entry 1393 in the three-prime certificates modulo 29. -/
def o29_1393 : Panels.Entry := ⟨((175,98,386),(-190,-350,175),(-350,239,98)),4,6,14⟩
/-- Rotation entry 1394 in the three-prime certificates modulo 29. -/
def o29_1394 : Panels.Entry := ⟨((385,-70,-190),(-190,-266,-287),(70,-337,266)),4,6,26⟩
/-- Rotation entry 1395 in the three-prime certificates modulo 29. -/
def o29_1395 : Panels.Entry := ⟨((95,290,-310),(410,-145,-10),(110,290,305)),1,0,2⟩
/-- Rotation entry 1396 in the three-prime certificates modulo 29. -/
def o29_1396 : Panels.Entry := ⟨((95,422,-46),(110,-70,-415),(-410,79,-122)),1,6,21⟩
/-- Rotation entry 1397 in the three-prime certificates modulo 29. -/
def o29_1397 : Panels.Entry := ⟨((3,-180,396),(-396,-165,-72),(-180,360,165)),0,3,27⟩
/-- Rotation entry 1398 in the three-prime certificates modulo 29. -/
def o29_1398 : Panels.Entry := ⟨((315,-300,0),(-240,-252,-261),(-180,-189,348)),0,5,4⟩
/-- Rotation entry 1399 in the three-prime certificates modulo 29. -/
def o29_1399 : Panels.Entry := ⟨((45,-144,408),(-360,-240,-45),(240,-333,-144)),0,5,15⟩
/-- Rotation entry 1400 in the three-prime certificates modulo 29. -/
def o29_1400 : Panels.Entry := ⟨((315,180,240),(0,348,-261),(-300,189,252)),0,5,26⟩
/-- Rotation entry 1401 in the three-prime certificates modulo 29. -/
def o29_1401 : Panels.Entry := ⟨((79,-422,70),(122,-46,-415),(410,95,110)),1,4,22⟩
/-- Rotation entry 1402 in the three-prime certificates modulo 29. -/
def o29_1402 : Panels.Entry := ⟨((271,-178,290),(110,-305,-290),(-322,-254,145)),4,4,4⟩
/-- Rotation entry 1403 in the three-prime certificates modulo 29. -/
def o29_1403 : Panels.Entry := ⟨((175,386,98),(-190,175,-350),(-350,98,239)),4,5,17⟩
/-- Rotation entry 1404 in the three-prime certificates modulo 29. -/
def o29_1404 : Panels.Entry := ⟨((385,-190,-70),(-190,-287,-266),(70,266,-337)),4,5,28⟩
/-- Rotation entry 1405 in the three-prime certificates modulo 29. -/
def o29_1405 : Panels.Entry := ⟨((95,-310,290),(410,-10,-145),(110,305,290)),1,0,1⟩
/-- Rotation entry 1406 in the three-prime certificates modulo 29. -/
def o29_1406 : Panels.Entry := ⟨((95,-310,290),(-110,-305,-290),(-410,10,145)),1,0,1⟩
/-- Rotation entry 1407 in the three-prime certificates modulo 29. -/
def o29_1407 : Panels.Entry := ⟨((95,-46,422),(110,-415,-70),(-410,-122,79)),1,5,23⟩
/-- Rotation entry 1408 in the three-prime certificates modulo 29. -/
def o29_1408 : Panels.Entry := ⟨((65,-250,-350),(-350,175,-190),(250,310,-175)),2,0,9⟩
/-- Rotation entry 1409 in the three-prime certificates modulo 29. -/
def o29_1409 : Panels.Entry := ⟨((415,10,-130),(10,430,65),(130,-65,410)),2,0,10⟩
/-- Rotation entry 1410 in the three-prime certificates modulo 29. -/
def o29_1410 : Panels.Entry := ⟨((65,-350,-250),(-350,-190,175),(250,-175,310)),3,0,6⟩
/-- Rotation entry 1411 in the three-prime certificates modulo 29. -/
def o29_1411 : Panels.Entry := ⟨((415,-130,10),(10,65,430),(130,410,-65)),3,0,12⟩
/-- Rotation entry 1412 in the three-prime certificates modulo 29. -/
def o29_1412 : Panels.Entry := ⟨((381,108,-180),(108,219,360),(180,-360,165)),0,1,28⟩
/-- Rotation entry 1413 in the three-prime certificates modulo 29. -/
def o29_1413 : Panels.Entry := ⟨((381,-180,108),(108,360,219),(180,165,-360)),0,2,26⟩
/-- Rotation entry 1414 in the three-prime certificates modulo 29. -/
def o29_1414 : Panels.Entry := ⟨((189,-300,-252),(-348,0,-261),(-180,-315,240)),0,3,18⟩
/-- Rotation entry 1415 in the three-prime certificates modulo 29. -/
def o29_1415 : Panels.Entry := ⟨((189,-252,-300),(-348,-261,0),(-180,240,-315)),0,4,20⟩
/-- Rotation entry 1416 in the three-prime certificates modulo 29. -/
def o29_1416 : Panels.Entry := ⟨((165,-72,-396),(-360,165,-180),(180,396,3)),0,5,5⟩
/-- Rotation entry 1417 in the three-prime certificates modulo 29. -/
def o29_1417 : Panels.Entry := ⟨((165,-396,-72),(-360,-180,165),(180,3,396)),0,6,7⟩
/-- Rotation entry 1418 in the three-prime certificates modulo 29. -/
def o29_1418 : Panels.Entry := ⟨((65,-142,-406),(10,-410,145),(430,31,58)),1,5,4⟩
/-- Rotation entry 1419 in the three-prime certificates modulo 29. -/
def o29_1419 : Panels.Entry := ⟨((65,-406,-142),(10,145,-410),(430,58,31)),1,6,3⟩
/-- Rotation entry 1420 in the three-prime certificates modulo 29. -/
def o29_1420 : Panels.Entry := ⟨((383,194,70),(10,130,-415),(206,-367,-110)),2,1,25⟩
/-- Rotation entry 1421 in the three-prime certificates modulo 29. -/
def o29_1421 : Panels.Entry := ⟨((65,-130,-410),(-266,-338,65),(338,-241,130)),2,1,27⟩
/-- Rotation entry 1422 in the three-prime certificates modulo 29. -/
def o29_1422 : Panels.Entry := ⟨((319,-158,-250),(-290,-95,-310),(58,394,-175)),2,1,30⟩
/-- Rotation entry 1423 in the three-prime certificates modulo 29. -/
def o29_1423 : Panels.Entry := ⟨((289,130,-298),(-310,-10,-305),(98,-415,-86)),2,2,7⟩
/-- Rotation entry 1424 in the three-prime certificates modulo 29. -/
def o29_1424 : Panels.Entry := ⟨((143,-250,-326),(26,350,-257),(410,65,130)),2,2,18⟩
/-- Rotation entry 1425 in the three-prime certificates modulo 29. -/
def o29_1425 : Panels.Entry := ⟨((385,190,-70),(-202,350,-161),(14,-175,-398)),2,2,22⟩
/-- Rotation entry 1426 in the three-prime certificates modulo 29. -/
def o29_1426 : Panels.Entry := ⟨((431,-58,10),(10,145,410),(58,406,-145)),2,4,2⟩
/-- Rotation entry 1427 in the three-prime certificates modulo 29. -/
def o29_1427 : Panels.Entry := ⟨((367,-206,110),(-130,-10,415),(-194,-383,-70)),2,4,18⟩
/-- Rotation entry 1428 in the three-prime certificates modulo 29. -/
def o29_1428 : Panels.Entry := ⟨((305,-178,-254),(-110,271,-322),(-290,-290,-145)),2,5,12⟩
/-- Rotation entry 1429 in the three-prime certificates modulo 29. -/
def o29_1429 : Panels.Entry := ⟨((175,58,-394),(-250,-319,-158),(310,-290,95)),2,6,2⟩
/-- Rotation entry 1430 in the three-prime certificates modulo 29. -/
def o29_1430 : Panels.Entry := ⟨((385,-170,110),(110,374,193),(170,143,-374)),2,6,8⟩
/-- Rotation entry 1431 in the three-prime certificates modulo 29. -/
def o29_1431 : Panels.Entry := ⟨((175,-386,98),(-190,-175,-350),(350,98,-239)),2,6,15⟩
/-- Rotation entry 1432 in the three-prime certificates modulo 29. -/
def o29_1432 : Panels.Entry := ⟨((289,-298,130),(-310,-305,-10),(98,-86,-415)),3,1,5⟩
/-- Rotation entry 1433 in the three-prime certificates modulo 29. -/
def o29_1433 : Panels.Entry := ⟨((143,-326,-250),(26,-257,350),(410,130,65)),3,1,20⟩
/-- Rotation entry 1434 in the three-prime certificates modulo 29. -/
def o29_1434 : Panels.Entry := ⟨((385,-70,190),(-202,-161,350),(14,-398,-175)),3,1,25⟩
/-- Rotation entry 1435 in the three-prime certificates modulo 29. -/
def o29_1435 : Panels.Entry := ⟨((383,70,194),(10,-415,130),(206,-110,-367)),3,2,22⟩
/-- Rotation entry 1436 in the three-prime certificates modulo 29. -/
def o29_1436 : Panels.Entry := ⟨((65,-410,-130),(-266,65,-338),(338,130,-241)),3,2,24⟩
/-- Rotation entry 1437 in the three-prime certificates modulo 29. -/
def o29_1437 : Panels.Entry := ⟨((319,-250,-158),(-290,-310,-95),(58,-175,394)),3,2,29⟩
/-- Rotation entry 1438 in the three-prime certificates modulo 29. -/
def o29_1438 : Panels.Entry := ⟨((431,10,-58),(10,410,145),(58,-145,406)),3,3,1⟩
/-- Rotation entry 1439 in the three-prime certificates modulo 29. -/
def o29_1439 : Panels.Entry := ⟨((367,110,-206),(-130,415,-10),(-194,-70,-383)),3,3,20⟩
/-- Rotation entry 1440 in the three-prime certificates modulo 29. -/
def o29_1440 : Panels.Entry := ⟨((175,-394,58),(-250,-158,-319),(310,95,-290)),3,5,1⟩
/-- Rotation entry 1441 in the three-prime certificates modulo 29. -/
def o29_1441 : Panels.Entry := ⟨((385,110,-170),(110,193,374),(170,-374,143)),3,5,11⟩
/-- Rotation entry 1442 in the three-prime certificates modulo 29. -/
def o29_1442 : Panels.Entry := ⟨((175,98,-386),(-190,-350,-175),(350,-239,98)),3,5,13⟩
/-- Rotation entry 1443 in the three-prime certificates modulo 29. -/
def o29_1443 : Panels.Entry := ⟨((305,-254,-178),(-110,-322,271),(-290,-145,-290)),3,6,10⟩
/-- Rotation entry 1444 in the three-prime certificates modulo 29. -/
def o29_1444 : Panels.Entry := ⟨((257,-350,-26),(-326,-250,143),(130,65,410)),4,3,8⟩
/-- Rotation entry 1445 in the three-prime certificates modulo 29. -/
def o29_1445 : Panels.Entry := ⟨((353,250,46),(-10,-65,430),(254,-350,-47)),4,3,11⟩
/-- Rotation entry 1446 in the three-prime certificates modulo 29. -/
def o29_1446 : Panels.Entry := ⟨((353,46,250),(-10,430,-65),(254,-47,-350)),4,4,8⟩
/-- Rotation entry 1447 in the three-prime certificates modulo 29. -/
def o29_1447 : Panels.Entry := ⟨((257,-26,-350),(-326,143,-250),(130,410,65)),4,4,11⟩
/-- Rotation entry 1448 in the three-prime certificates modulo 29. -/
def o29_1448 : Panels.Entry := ⟨((415,86,98),(-130,298,289),(-10,-305,310)),4,5,24⟩
/-- Rotation entry 1449 in the three-prime certificates modulo 29. -/
def o29_1449 : Panels.Entry := ⟨((415,98,86),(-130,289,298),(-10,310,-305)),4,6,27⟩
/-- Rotation entry 1450 in the three-prime certificates modulo 29. -/
def o29_1450 : Panels.Entry := ⟨((145,-290,-290),(-290,145,-290),(-290,-290,145)),1,0,0⟩
/-- Rotation entry 1451 in the three-prime certificates modulo 29. -/
def o29_1451 : Panels.Entry := ⟨((145,58,-406),(-290,319,-58),(290,290,145)),2,5,0⟩
/-- Rotation entry 1452 in the three-prime certificates modulo 29. -/
def o29_1452 : Panels.Entry := ⟨((145,-406,58),(-290,-58,319),(290,145,290)),3,6,0⟩
/-- Rotation entry 1453 in the three-prime certificates modulo 29. -/
def o29_1453 : Panels.Entry := ⟨((165,-360,-180),(180,240,-315),(360,45,240)),0,0,13⟩
/-- Rotation entry 1454 in the three-prime certificates modulo 29. -/
def o29_1454 : Panels.Entry := ⟨((165,-180,-360),(180,-315,240),(360,240,45)),0,0,15⟩
/-- Rotation entry 1455 in the three-prime certificates modulo 29. -/
def o29_1455 : Panels.Entry := ⟨((261,240,252),(0,315,-300),(348,-180,-189)),0,3,30⟩
/-- Rotation entry 1456 in the three-prime certificates modulo 29. -/
def o29_1456 : Panels.Entry := ⟨((261,252,240),(0,-300,315),(348,-189,-180)),0,4,29⟩
/-- Rotation entry 1457 in the three-prime certificates modulo 29. -/
def o29_1457 : Panels.Entry := ⟨((415,-130,-10),(10,65,-430),(-130,-410,-65)),4,0,11⟩
/-- Rotation entry 1458 in the three-prime certificates modulo 29. -/
def o29_1458 : Panels.Entry := ⟨((145,410,-10),(-290,110,305),(290,-95,310)),4,0,29⟩
/-- Rotation entry 1459 in the three-prime certificates modulo 29. -/
def o29_1459 : Panels.Entry := ⟨((145,-10,410),(-290,305,110),(290,310,-95)),4,0,30⟩
/-- Rotation entry 1460 in the three-prime certificates modulo 29. -/
def o29_1460 : Panels.Entry := ⟨((305,310,-10),(-166,175,362),(-262,250,-241)),3,2,14⟩
/-- Rotation entry 1461 in the three-prime certificates modulo 29. -/
def o29_1461 : Panels.Entry := ⟨((165,360,-180),(-360,219,108),(-180,-108,-381)),0,6,19⟩
/-- Rotation entry 1462 in the three-prime certificates modulo 29. -/
def o29_1462 : Panels.Entry := ⟨((165,-180,360),(-360,108,219),(-180,-381,-108)),0,5,16⟩
/-- Rotation entry 1463 in the three-prime certificates modulo 29. -/
def o29_1463 : Panels.Entry := ⟨((65,-350,250),(350,190,175),(250,-175,-310)),4,0,5⟩
/-- Rotation entry 1464 in the three-prime certificates modulo 29. -/
def o29_1464 : Panels.Entry := ⟨((65,250,-350),(350,175,190),(250,-310,-175)),4,0,7⟩
/-- Rotation entry 1465 in the three-prime certificates modulo 29. -/
def o29_1465 : Panels.Entry := ⟨((305,-10,310),(-166,362,175),(-262,-241,250)),2,1,17⟩
/-- Rotation entry 1466 in the three-prime certificates modulo 29. -/
def o29_1466 : Panels.Entry := ⟨((415,-110,-70),(110,170,385),(70,385,-190)),2,0,16⟩
/-- Rotation entry 1467 in the three-prime certificates modulo 29. -/
def o29_1467 : Panels.Entry := ⟨((145,238,-334),(-290,310,95),(-290,-191,-262)),2,6,29⟩
/-- Rotation entry 1468 in the three-prime certificates modulo 29. -/
def o29_1468 : Panels.Entry := ⟨((145,410,-10),(-58,10,-431),(406,-145,-58)),4,3,29⟩
/-- Rotation entry 1469 in the three-prime certificates modulo 29. -/
def o29_1469 : Panels.Entry := ⟨((145,-10,410),(-58,-431,10),(406,-58,-145)),4,4,30⟩
/-- Rotation entry 1470 in the three-prime certificates modulo 29. -/
def o29_1470 : Panels.Entry := ⟨((165,360,-180),(360,-45,240),(180,-240,-315)),0,0,19⟩
/-- Rotation entry 1471 in the three-prime certificates modulo 29. -/
def o29_1471 : Panels.Entry := ⟨((415,-70,-110),(110,385,170),(70,-190,385)),3,0,19⟩
/-- Rotation entry 1472 in the three-prime certificates modulo 29. -/
def o29_1472 : Panels.Entry := ⟨((145,-334,238),(-290,95,310),(-290,-262,-191)),3,5,30⟩
/-- Rotation entry 1473 in the three-prime certificates modulo 29. -/
def o29_1473 : Panels.Entry := ⟨((165,-180,360),(360,240,-45),(180,-315,-240)),0,0,16⟩
/-- Rotation entry 1474 in the three-prime certificates modulo 29. -/
def o29_1474 : Panels.Entry := ⟨((-45,-360,-240),(-360,165,-180),(-240,-180,315)),0,0,5⟩
/-- Rotation entry 1475 in the three-prime certificates modulo 29. -/
def o29_1475 : Panels.Entry := ⟨((-45,-240,-360),(-360,-180,165),(-240,315,-180)),0,0,7⟩
/-- Rotation entry 1476 in the three-prime certificates modulo 29. -/
def o29_1476 : Panels.Entry := ⟨((315,-180,240),(240,360,-45),(180,-165,-360)),0,0,24⟩
/-- Rotation entry 1477 in the three-prime certificates modulo 29. -/
def o29_1477 : Panels.Entry := ⟨((315,240,-180),(240,-45,360),(180,-360,-165)),0,0,27⟩
/-- Rotation entry 1478 in the three-prime certificates modulo 29. -/
def o29_1478 : Panels.Entry := ⟨((-145,-10,-410),(-290,-305,110),(290,-310,-95)),2,0,29⟩
/-- Rotation entry 1479 in the three-prime certificates modulo 29. -/
def o29_1479 : Panels.Entry := ⟨((-145,-410,-10),(-290,110,-305),(290,-95,-310)),3,0,30⟩
/-- Rotation entry 1480 in the three-prime certificates modulo 29. -/
def o29_1480 : Panels.Entry := ⟨((189,300,-252),(348,0,261),(180,-315,-240)),0,3,16⟩
/-- Rotation entry 1481 in the three-prime certificates modulo 29. -/
def o29_1481 : Panels.Entry := ⟨((189,-252,300),(348,261,0),(180,-240,-315)),0,4,19⟩
/-- Rotation entry 1482 in the three-prime certificates modulo 29. -/
def o29_1482 : Panels.Entry := ⟨((-271,-322,-110),(-178,254,-305),(290,-145,-290)),2,4,17⟩
/-- Rotation entry 1483 in the three-prime certificates modulo 29. -/
def o29_1483 : Panels.Entry := ⟨((-271,-110,-322),(-178,-305,254),(290,-290,-145)),3,3,14⟩
/-- Rotation entry 1484 in the three-prime certificates modulo 29. -/
def o29_1484 : Panels.Entry := ⟨((261,0,-348),(348,0,261),(0,435,0)),0,3,0⟩
/-- Rotation entry 1485 in the three-prime certificates modulo 29. -/
def o29_1485 : Panels.Entry := ⟨((261,-348,0),(348,261,0),(0,0,435)),0,4,0⟩
/-- Rotation entry 1486 in the three-prime certificates modulo 29. -/
def o29_1486 : Panels.Entry := ⟨((-145,-290,-290),(290,145,-290),(290,-290,145)),4,0,0⟩
/-- Rotation entry 1487 in the three-prime certificates modulo 29. -/
def o29_1487 : Panels.Entry := ⟨((-145,-290,-290),(290,-290,145),(290,145,-290)),4,0,0⟩
/-- Rotation entry 1488 in the three-prime certificates modulo 29. -/
def o29_1488 : Panels.Entry := ⟨((175,310,-250),(-350,250,65),(-190,-175,-350)),2,0,15⟩
/-- Rotation entry 1489 in the three-prime certificates modulo 29. -/
def o29_1489 : Panels.Entry := ⟨((-95,110,-410),(-310,-305,-10),(290,-290,-145)),3,0,5⟩
/-- Rotation entry 1490 in the three-prime certificates modulo 29. -/
def o29_1490 : Panels.Entry := ⟨((315,300,0),(-180,189,348),(240,-252,261)),0,6,1⟩
/-- Rotation entry 1491 in the three-prime certificates modulo 29. -/
def o29_1491 : Panels.Entry := ⟨((165,-180,-360),(-180,-381,108),(-360,108,-219)),0,6,15⟩
/-- Rotation entry 1492 in the three-prime certificates modulo 29. -/
def o29_1492 : Panels.Entry := ⟨((45,-144,-408),(-360,-240,45),(-240,333,-144)),0,6,16⟩
/-- Rotation entry 1493 in the three-prime certificates modulo 29. -/
def o29_1493 : Panels.Entry := ⟨((145,-10,-410),(-58,430,-31),(-406,-65,-142)),3,3,29⟩
/-- Rotation entry 1494 in the three-prime certificates modulo 29. -/
def o29_1494 : Panels.Entry := ⟨((319,170,-242),(-58,385,194),(-290,110,-305)),3,3,30⟩
/-- Rotation entry 1495 in the three-prime certificates modulo 29. -/
def o29_1495 : Panels.Entry := ⟨((-79,-122,-410),(-422,-46,95),(-70,415,-110)),4,1,12⟩
/-- Rotation entry 1496 in the three-prime certificates modulo 29. -/
def o29_1496 : Panels.Entry := ⟨((175,350,-190),(-98,239,350),(386,-98,175)),4,4,22⟩
/-- Rotation entry 1497 in the three-prime certificates modulo 29. -/
def o29_1497 : Panels.Entry := ⟨((-45,24,-432),(240,-360,-45),(360,243,-24)),0,6,26⟩
/-- Rotation entry 1498 in the three-prime certificates modulo 29. -/
def o29_1498 : Panels.Entry := ⟨((289,-98,-310),(-130,-415,10),(298,-86,305)),2,1,13⟩
/-- Rotation entry 1499 in the three-prime certificates modulo 29. -/
def o29_1499 : Panels.Entry := ⟨((145,-410,-10),(-58,-31,430),(-406,-142,-65)),2,4,30⟩
/-- Rotation entry 1500 in the three-prime certificates modulo 29. -/
def o29_1500 : Panels.Entry := ⟨((289,-310,-98),(-130,10,-415),(298,305,-86)),3,2,15⟩
/-- Rotation entry 1501 in the three-prime certificates modulo 29. -/
def o29_1501 : Panels.Entry := ⟨((-95,-410,110),(-310,-10,-305),(290,-145,-290)),2,0,7⟩
/-- Rotation entry 1502 in the three-prime certificates modulo 29. -/
def o29_1502 : Panels.Entry := ⟨((175,-250,310),(-350,65,250),(-190,-350,-175)),3,0,13⟩
/-- Rotation entry 1503 in the three-prime certificates modulo 29. -/
def o29_1503 : Panels.Entry := ⟨((315,0,300),(-180,348,189),(240,261,-252)),0,5,2⟩
/-- Rotation entry 1504 in the three-prime certificates modulo 29. -/
def o29_1504 : Panels.Entry := ⟨((165,-360,-180),(-180,108,-381),(-360,-219,108)),0,5,13⟩
/-- Rotation entry 1505 in the three-prime certificates modulo 29. -/
def o29_1505 : Panels.Entry := ⟨((45,-408,-144),(-360,45,-240),(-240,-144,333)),0,5,19⟩
/-- Rotation entry 1506 in the three-prime certificates modulo 29. -/
def o29_1506 : Panels.Entry := ⟨((319,-242,170),(-58,194,385),(-290,-305,110)),2,4,29⟩
/-- Rotation entry 1507 in the three-prime certificates modulo 29. -/
def o29_1507 : Panels.Entry := ⟨((-79,-410,-122),(-422,95,-46),(-70,-110,415)),4,2,10⟩
/-- Rotation entry 1508 in the three-prime certificates modulo 29. -/
def o29_1508 : Panels.Entry := ⟨((175,-190,350),(-98,350,239),(386,175,-98)),4,3,25⟩
/-- Rotation entry 1509 in the three-prime certificates modulo 29. -/
def o29_1509 : Panels.Entry := ⟨((-45,-432,24),(240,-45,-360),(360,-24,243)),0,5,28⟩
/-- Rotation entry 1510 in the three-prime certificates modulo 29. -/
def o29_1510 : Panels.Entry := ⟨((65,130,-410),(-10,415,130),(430,-10,65)),4,0,21⟩
/-- Rotation entry 1511 in the three-prime certificates modulo 29. -/
def o29_1511 : Panels.Entry := ⟨((429,72,0),(0,0,435),(72,-429,0)),0,1,4⟩
/-- Rotation entry 1512 in the three-prime certificates modulo 29. -/
def o29_1512 : Panels.Entry := ⟨((189,-180,-348),(-252,240,-261),(300,315,0)),0,2,4⟩
/-- Rotation entry 1513 in the three-prime certificates modulo 29. -/
def o29_1513 : Panels.Entry := ⟨((261,240,-252),(-348,180,-189),(0,315,300)),0,2,29⟩
/-- Rotation entry 1514 in the three-prime certificates modulo 29. -/
def o29_1514 : Panels.Entry := ⟨((161,350,-202),(-398,175,-14),(70,190,385)),1,2,13⟩
/-- Rotation entry 1515 in the three-prime certificates modulo 29. -/
def o29_1515 : Panels.Entry := ⟨((-49,110,-418),(-110,-410,-95),(418,-95,-74)),1,3,18⟩
/-- Rotation entry 1516 in the three-prime certificates modulo 29. -/
def o29_1516 : Panels.Entry := ⟨((241,250,262),(-10,-310,305),(362,-175,-166)),1,3,22⟩
/-- Rotation entry 1517 in the three-prime certificates modulo 29. -/
def o29_1517 : Panels.Entry := ⟨((271,322,-110),(-178,254,305),(-290,145,-290)),1,4,18⟩
/-- Rotation entry 1518 in the three-prime certificates modulo 29. -/
def o29_1518 : Panels.Entry := ⟨((143,374,-170),(-374,193,110),(-170,-110,-385)),2,1,24⟩
/-- Rotation entry 1519 in the three-prime certificates modulo 29. -/
def o29_1519 : Panels.Entry := ⟨((367,130,194),(110,-415,70),(206,-10,-383)),2,3,24⟩
/-- Rotation entry 1520 in the three-prime certificates modulo 29. -/
def o29_1520 : Panels.Entry := ⟨((305,-262,166),(10,241,362),(310,250,-175)),2,6,28⟩
/-- Rotation entry 1521 in the three-prime certificates modulo 29. -/
def o29_1521 : Panels.Entry := ⟨((383,-206,-10),(70,110,415),(194,367,-130)),3,1,9⟩
/-- Rotation entry 1522 in the three-prime certificates modulo 29. -/
def o29_1522 : Panels.Entry := ⟨((415,110,70),(-46,-95,422),(122,-410,-79)),3,2,17⟩
/-- Rotation entry 1523 in the three-prime certificates modulo 29. -/
def o29_1523 : Panels.Entry := ⟨((191,310,-238),(-290,290,145),(-262,-95,-334)),3,3,5⟩
/-- Rotation entry 1524 in the three-prime certificates modulo 29. -/
def o29_1524 : Panels.Entry := ⟨((175,-166,-362),(250,-262,241),(310,305,10)),3,6,5⟩
/-- Rotation entry 1525 in the three-prime certificates modulo 29. -/
def o29_1525 : Panels.Entry := ⟨((431,10,58),(-10,-410,145),(-58,145,406)),4,2,1⟩
/-- Rotation entry 1526 in the three-prime certificates modulo 29. -/
def o29_1526 : Panels.Entry := ⟨((337,-70,266),(-70,385,190),(266,190,-287)),4,2,18⟩
/-- Rotation entry 1527 in the three-prime certificates modulo 29. -/
def o29_1527 : Panels.Entry := ⟨((353,10,-254),(-250,-65,-350),(46,-430,47)),4,3,22⟩
/-- Rotation entry 1528 in the three-prime certificates modulo 29. -/
def o29_1528 : Panels.Entry := ⟨((65,430,10),(-250,46,-353),(350,-47,-254)),4,6,16⟩
/-- Rotation entry 1529 in the three-prime certificates modulo 29. -/
def o29_1529 : Panels.Entry := ⟨((-165,180,-360),(-180,315,240),(360,240,-45)),0,0,16⟩
/-- Rotation entry 1530 in the three-prime certificates modulo 29. -/
def o29_1530 : Panels.Entry := ⟨((95,290,-310),(-110,-290,-305),(-410,145,10)),1,0,2⟩
/-- Rotation entry 1531 in the three-prime certificates modulo 29. -/
def o29_1531 : Panels.Entry := ⟨((305,-10,-310),(290,-145,290),(110,410,95)),1,0,18⟩
/-- Rotation entry 1532 in the three-prime certificates modulo 29. -/
def o29_1532 : Panels.Entry := ⟨((-145,290,-290),(-10,-310,-305),(410,95,-110)),2,0,21⟩
/-- Rotation entry 1533 in the three-prime certificates modulo 29. -/
def o29_1533 : Panels.Entry := ⟨((145,290,-290),(10,-310,-305),(-410,95,-110)),3,0,28⟩
/-- Rotation entry 1534 in the three-prime certificates modulo 29. -/
def o29_1534 : Panels.Entry := ⟨((243,24,-360),(-24,-432,-45),(-360,45,-240)),0,1,19⟩
/-- Rotation entry 1535 in the three-prime certificates modulo 29. -/
def o29_1535 : Panels.Entry := ⟨((-189,252,-300),(-180,240,315),(348,261,0)),0,4,19⟩
/-- Rotation entry 1536 in the three-prime certificates modulo 29. -/
def o29_1536 : Panels.Entry := ⟨((-45,432,24),(-240,-45,360),(360,24,243)),0,6,22⟩
/-- Rotation entry 1537 in the three-prime certificates modulo 29. -/
def o29_1537 : Panels.Entry := ⟨((161,398,-70),(-202,14,-385),(-350,175,190)),1,1,10⟩
/-- Rotation entry 1538 in the three-prime certificates modulo 29. -/
def o29_1538 : Panels.Entry := ⟨((367,130,-194),(110,-415,-70),(-206,10,-383)),1,2,23⟩
/-- Rotation entry 1539 in the three-prime certificates modulo 29. -/
def o29_1539 : Panels.Entry := ⟨((-47,430,46),(-350,-65,250),(-254,10,-353)),1,3,19⟩
/-- Rotation entry 1540 in the three-prime certificates modulo 29. -/
def o29_1540 : Panels.Entry := ⟨((95,410,-110),(-422,79,-70),(-46,122,415)),2,1,7⟩
/-- Rotation entry 1541 in the three-prime certificates modulo 29. -/
def o29_1541 : Panels.Entry := ⟨((-65,430,-10),(-142,-31,-410),(406,58,-145)),2,1,18⟩
/-- Rotation entry 1542 in the three-prime certificates modulo 29. -/
def o29_1542 : Panels.Entry := ⟨((161,-70,-398),(350,-190,175),(202,385,14)),2,3,11⟩
/-- Rotation entry 1543 in the three-prime certificates modulo 29. -/
def o29_1543 : Panels.Entry := ⟨((-95,334,-262),(-290,145,290),(310,238,191)),2,6,17⟩
/-- Rotation entry 1544 in the three-prime certificates modulo 29. -/
def o29_1544 : Panels.Entry := ⟨((-175,250,-310),(-166,262,305),(362,241,-10)),3,1,13⟩
/-- Rotation entry 1545 in the three-prime certificates modulo 29. -/
def o29_1545 : Panels.Entry := ⟨((47,430,46),(350,-65,250),(254,10,-353)),4,2,14⟩
/-- Rotation entry 1546 in the three-prime certificates modulo 29. -/
def o29_1546 : Panels.Entry := ⟨((319,290,-58),(170,-110,385),(-242,305,194)),4,2,26⟩
/-- Rotation entry 1547 in the three-prime certificates modulo 29. -/
def o29_1547 : Panels.Entry := ⟨((-191,290,-262),(-238,145,334),(310,290,95)),4,3,2⟩
/-- Rotation entry 1548 in the three-prime certificates modulo 29. -/
def o29_1548 : Panels.Entry := ⟨((-95,410,110),(310,-10,305),(290,145,-290)),4,0,9⟩
/-- Rotation entry 1549 in the three-prime certificates modulo 29. -/
def o29_1549 : Panels.Entry := ⟨((-45,240,-360),(-240,-315,-180),(-360,180,165)),0,0,9⟩
/-- Rotation entry 1550 in the three-prime certificates modulo 29. -/
def o29_1550 : Panels.Entry := ⟨((-145,290,290),(-58,290,-319),(406,145,58)),1,2,0⟩
/-- Rotation entry 1551 in the three-prime certificates modulo 29. -/
def o29_1551 : Panels.Entry := ⟨((-145,406,-58),(-290,-145,-290),(-290,-58,319)),3,6,0⟩
/-- Rotation entry 1552 in the three-prime certificates modulo 29. -/
def o29_1552 : Panels.Entry := ⟨((319,58,-290),(290,-145,290),(-58,-406,-145)),1,4,0⟩
/-- Rotation entry 1553 in the three-prime certificates modulo 29. -/
def o29_1553 : Panels.Entry := ⟨((-145,-58,-406),(-290,319,58),(290,290,-145)),1,6,0⟩
/-- Rotation entry 1554 in the three-prime certificates modulo 29. -/
def o29_1554 : Panels.Entry := ⟨((65,-10,-430),(410,-130,65),(130,415,10)),1,0,14⟩
/-- Rotation entry 1555 in the three-prime certificates modulo 29. -/
def o29_1555 : Panels.Entry := ⟨((-65,130,-410),(10,415,130),(430,10,-65)),1,0,28⟩
/-- Rotation entry 1556 in the three-prime certificates modulo 29. -/
def o29_1556 : Panels.Entry := ⟨((65,10,-430),(-410,-130,-65),(130,-415,10)),3,0,20⟩
/-- Rotation entry 1557 in the three-prime certificates modulo 29. -/
def o29_1557 : Panels.Entry := ⟨((-219,108,-360),(108,-381,-180),(360,180,-165)),0,1,7⟩
/-- Rotation entry 1558 in the three-prime certificates modulo 29. -/
def o29_1558 : Panels.Entry := ⟨((-45,360,-240),(-408,45,144),(-144,-240,-333)),0,3,11⟩
/-- Rotation entry 1559 in the three-prime certificates modulo 29. -/
def o29_1559 : Panels.Entry := ⟨((45,24,-432),(-240,-360,-45),(-360,243,-24)),0,6,23⟩
/-- Rotation entry 1560 in the three-prime certificates modulo 29. -/
def o29_1560 : Panels.Entry := ⟨((-175,350,-190),(98,239,350),(386,98,-175)),1,1,27⟩
/-- Rotation entry 1561 in the three-prime certificates modulo 29. -/
def o29_1561 : Panels.Entry := ⟨((-145,290,-290),(254,-178,-305),(322,271,110)),2,1,26⟩
/-- Rotation entry 1562 in the three-prime certificates modulo 29. -/
def o29_1562 : Panels.Entry := ⟨((239,-350,98),(98,175,386),(350,190,-175)),3,3,6⟩
/-- Rotation entry 1563 in the three-prime certificates modulo 29. -/
def o29_1563 : Panels.Entry := ⟨((415,-46,-122),(-110,95,-410),(-70,-422,-79)),3,6,14⟩
/-- Rotation entry 1564 in the three-prime certificates modulo 29. -/
def o29_1564 : Panels.Entry := ⟨((305,-290,-110),(254,145,322),(178,290,-271)),4,2,2⟩
/-- Rotation entry 1565 in the three-prime certificates modulo 29. -/
def o29_1565 : Panels.Entry := ⟨((-65,410,-130),(-266,65,338),(-338,-130,-241)),4,3,23⟩
/-- Rotation entry 1566 in the three-prime certificates modulo 29. -/
def o29_1566 : Panels.Entry := ⟨((305,-242,-194),(-290,-319,-58),(110,-170,385)),4,6,18⟩
/-- Rotation entry 1567 in the three-prime certificates modulo 29. -/
def o29_1567 : Panels.Entry := ⟨((189,180,-348),(300,-315,0),(-252,-240,-261)),0,2,1⟩
/-- Rotation entry 1568 in the three-prime certificates modulo 29. -/
def o29_1568 : Panels.Entry := ⟨((-95,-110,-410),(-46,-415,122),(422,-70,-79)),1,2,11⟩
/-- Rotation entry 1569 in the three-prime certificates modulo 29. -/
def o29_1569 : Panels.Entry := ⟨((79,122,-410),(70,-415,-110),(-422,-46,-95)),3,1,11⟩
/-- Rotation entry 1570 in the three-prime certificates modulo 29. -/
def o29_1570 : Panels.Entry := ⟨((-175,310,250),(-362,-10,-241),(166,305,-262)),4,2,17⟩
/-- Rotation entry 1571 in the three-prime certificates modulo 29. -/
def o29_1571 : Panels.Entry := ⟨((51,0,-432),(-432,0,-51),(0,-435,0)),0,2,2⟩
/-- Rotation entry 1572 in the three-prime certificates modulo 29. -/
def o29_1572 : Panels.Entry := ⟨((-165,360,-180),(-360,-45,240),(-180,-240,-315)),0,0,14⟩
/-- Rotation entry 1573 in the three-prime certificates modulo 29. -/
def o29_1573 : Panels.Entry := ⟨((315,180,-240),(-84,387,180),(-288,84,-315)),0,4,25⟩
/-- Rotation entry 1574 in the three-prime certificates modulo 29. -/
def o29_1574 : Panels.Entry := ⟨((175,166,362),(-250,-262,241),(-310,305,10)),2,6,12⟩
/-- Rotation entry 1575 in the three-prime certificates modulo 29. -/
def o29_1575 : Panels.Entry := ⟨((367,110,206),(130,-415,-10),(-194,-70,383)),4,2,19⟩
/-- Rotation entry 1576 in the three-prime certificates modulo 29. -/
def o29_1576 : Panels.Entry := ⟨((-65,410,-130),(250,143,326),(350,-26,-257)),4,6,23⟩
/-- Rotation entry 1577 in the three-prime certificates modulo 29. -/
def o29_1577 : Panels.Entry := ⟨((95,-262,-334),(310,-191,238),(290,290,-145)),1,6,20⟩
/-- Rotation entry 1578 in the three-prime certificates modulo 29. -/
def o29_1578 : Panels.Entry := ⟨((-191,310,238),(-262,95,-334),(290,290,-145)),1,3,11⟩
/-- Rotation entry 1579 in the three-prime certificates modulo 29. -/
def o29_1579 : Panels.Entry := ⟨((145,-290,-290),(-290,-290,145),(-290,145,-290)),1,0,0⟩
/-- Rotation entry 1580 in the three-prime certificates modulo 29. -/
def o29_1580 : Panels.Entry := ⟨((45,-240,-360),(360,-180,165),(240,315,-180)),0,0,10⟩
/-- Rotation entry 1581 in the three-prime certificates modulo 29. -/
def o29_1581 : Panels.Entry := ⟨((65,-130,-410),(-430,-10,-65),(10,415,-130)),2,0,27⟩
/-- Rotation entry 1582 in the three-prime certificates modulo 29. -/
def o29_1582 : Panels.Entry := ⟨((-219,108,-360),(-108,381,180),(360,180,-165)),0,1,7⟩
/-- Rotation entry 1583 in the three-prime certificates modulo 29. -/
def o29_1583 : Panels.Entry := ⟨((261,0,-348),(240,-315,180),(-252,-300,-189)),0,3,7⟩
/-- Rotation entry 1584 in the three-prime certificates modulo 29. -/
def o29_1584 : Panels.Entry := ⟨((-165,-180,-360),(180,-381,108),(360,108,-219)),0,6,18⟩
/-- Rotation entry 1585 in the three-prime certificates modulo 29. -/
def o29_1585 : Panels.Entry := ⟨((353,254,10),(250,-350,65),(46,-47,-430)),2,1,23⟩
/-- Rotation entry 1586 in the three-prime certificates modulo 29. -/
def o29_1586 : Panels.Entry := ⟨((-79,122,-410),(-70,-415,-110),(422,-46,-95)),2,4,6⟩
/-- Rotation entry 1587 in the three-prime certificates modulo 29. -/
def o29_1587 : Panels.Entry := ⟨((145,238,-334),(-290,-191,-262),(-290,310,95)),2,6,29⟩
/-- Rotation entry 1588 in the three-prime certificates modulo 29. -/
def o29_1588 : Panels.Entry := ⟨((143,-170,-374),(374,-110,193),(170,385,-110)),4,3,28⟩
/-- Rotation entry 1589 in the three-prime certificates modulo 29. -/
def o29_1589 : Panels.Entry := ⟨((189,252,-300),(180,240,315),(-348,261,0)),0,1,14⟩
/-- Rotation entry 1590 in the three-prime certificates modulo 29. -/
def o29_1590 : Panels.Entry := ⟨((-47,254,-350),(-430,10,65),(46,353,250)),3,1,22⟩
/-- Rotation entry 1591 in the three-prime certificates modulo 29. -/
def o29_1591 : Panels.Entry := ⟨((-145,290,-290),(-406,-145,58),(58,-290,-319)),2,3,0⟩
/-- Rotation entry 1592 in the three-prime certificates modulo 29. -/
def o29_1592 : Panels.Entry := ⟨((47,46,-430),(-254,353,10),(-350,-250,-65)),3,1,18⟩
/-- Rotation entry 1593 in the three-prime certificates modulo 29. -/
def o29_1593 : Panels.Entry := ⟨((333,-240,-144),(144,-45,408),(-240,-360,45)),0,3,24⟩
/-- Rotation entry 1594 in the three-prime certificates modulo 29. -/
def o29_1594 : Panels.Entry := ⟨((165,180,-360),(180,315,240),(-360,240,-45)),0,0,17⟩
/-- Rotation entry 1595 in the three-prime certificates modulo 29. -/
def o29_1595 : Panels.Entry := ⟨((45,360,-240),(408,45,144),(144,-240,-333)),0,2,6⟩
/-- Rotation entry 1596 in the three-prime certificates modulo 29. -/
def o29_1596 : Panels.Entry := ⟨((319,242,170),(58,194,-385),(290,-305,-110)),4,1,30⟩
/-- Rotation entry 1597 in the three-prime certificates modulo 29. -/
def o29_1597 : Panels.Entry := ⟨((145,10,-410),(290,-310,95),(290,305,110)),1,0,30⟩
/-- Rotation entry 1598 in the three-prime certificates modulo 29. -/
def o29_1598 : Panels.Entry := ⟨((-65,-10,-430),(-410,-130,65),(-130,415,10)),4,0,19⟩
/-- Rotation entry 1599 in the three-prime certificates modulo 29. -/
def o29_1599 : Panels.Entry := ⟨((333,144,-240),(240,45,360),(144,-408,-45)),0,1,21⟩
/-- Rotation entry 1600 in the three-prime certificates modulo 29. -/
def o29_1600 : Panels.Entry := ⟨((-45,-144,-408),(360,-240,45),(240,333,-144)),0,6,17⟩
/-- Rotation entry 1601 in the three-prime certificates modulo 29. -/
def o29_1601 : Panels.Entry := ⟨((305,290,-110),(194,-58,385),(242,-319,-170)),2,1,2⟩
/-- Rotation entry 1602 in the three-prime certificates modulo 29. -/
def o29_1602 : Panels.Entry := ⟨((65,266,-338),(-130,338,241),(-410,-65,-130)),2,6,18⟩
/-- Rotation entry 1603 in the three-prime certificates modulo 29. -/
def o29_1603 : Panels.Entry := ⟨((145,410,10),(-406,145,-58),(-58,10,431)),3,2,30⟩
/-- Rotation entry 1604 in the three-prime certificates modulo 29. -/
def o29_1604 : Panels.Entry := ⟨((353,-254,10),(-250,-350,-65),(46,47,-430)),4,4,25⟩
/-- Rotation entry 1605 in the three-prime certificates modulo 29. -/
def o29_1605 : Panels.Entry := ⟨((-79,70,-422),(-122,-415,-46),(-410,110,95)),4,2,24⟩
/-- Rotation entry 1606 in the three-prime certificates modulo 29. -/
def o29_1606 : Panels.Entry := ⟨((-189,300,-252),(-348,0,261),(-180,-315,-240)),0,2,17⟩
/-- Rotation entry 1607 in the three-prime certificates modulo 29. -/
def o29_1607 : Panels.Entry := ⟨((95,110,-410),(310,-305,-10),(-290,-290,-145)),2,0,12⟩
/-- Rotation entry 1608 in the three-prime certificates modulo 29. -/
def o29_1608 : Panels.Entry := ⟨((435,0,0),(0,-51,-432),(0,432,-51)),0,6,30⟩
/-- Rotation entry 1609 in the three-prime certificates modulo 29. -/
def o29_1609 : Panels.Entry := ⟨((-175,190,-350),(-310,175,250),(-250,-350,-65)),4,0,25⟩
/-- Rotation entry 1610 in the three-prime certificates modulo 29. -/
def o29_1610 : Panels.Entry := ⟨((145,10,410),(58,-431,-10),(406,58,-145)),2,1,29⟩
/-- Rotation entry 1611 in the three-prime certificates modulo 29. -/
def o29_1611 : Panels.Entry := ⟨((305,10,-310),(110,-410,95),(-290,-145,-290)),3,0,16⟩
/-- Rotation entry 1612 in the three-prime certificates modulo 29. -/
def o29_1612 : Panels.Entry := ⟨((219,108,-360),(-108,-381,-180),(-360,180,-165)),0,4,10⟩
/-- Rotation entry 1613 in the three-prime certificates modulo 29. -/
def o29_1613 : Panels.Entry := ⟨((289,98,-310),(130,-415,-10),(-298,-86,-305)),4,4,19⟩
/-- Rotation entry 1614 in the three-prime certificates modulo 29. -/
def o29_1614 : Panels.Entry := ⟨((145,290,290),(322,-271,110),(254,178,-305)),4,4,24⟩
/-- Rotation entry 1615 in the three-prime certificates modulo 29. -/
def o29_1615 : Panels.Entry := ⟨((165,-360,180),(-180,108,381),(360,219,108)),0,6,14⟩
/-- Rotation entry 1616 in the three-prime certificates modulo 29. -/
def o29_1616 : Panels.Entry := ⟨((47,430,46),(254,10,-353),(350,-65,250)),4,2,14⟩
/-- Rotation entry 1617 in the three-prime certificates modulo 29. -/
def o29_1617 : Panels.Entry := ⟨((243,360,24),(24,-45,432),(-360,240,45)),0,2,18⟩
/-- Rotation entry 1618 in the three-prime certificates modulo 29. -/
def o29_1618 : Panels.Entry := ⟨((-143,-26,-410),(-250,350,65),(326,257,-130)),1,4,24⟩
/-- Rotation entry 1619 in the three-prime certificates modulo 29. -/
def o29_1619 : Panels.Entry := ⟨((383,206,-10),(-70,110,-415),(-194,367,130)),1,4,7⟩
/-- Rotation entry 1620 in the three-prime certificates modulo 29. -/
def o29_1620 : Panels.Entry := ⟨((385,202,14),(-70,161,-398),(-190,350,175)),2,6,20⟩
/-- Rotation entry 1621 in the three-prime certificates modulo 29. -/
def o29_1621 : Panels.Entry := ⟨((175,-310,250),(166,305,262),(362,10,-241)),3,3,18⟩
/-- Rotation entry 1622 in the three-prime certificates modulo 29. -/
def o29_1622 : Panels.Entry := ⟨((-95,-110,-410),(-74,418,-95),(418,49,-110)),1,1,11⟩
/-- Rotation entry 1623 in the three-prime certificates modulo 29. -/
def o29_1623 : Panels.Entry := ⟨((219,-360,-108),(-360,-165,-180),(-108,-180,381)),0,2,11⟩
/-- Rotation entry 1624 in the three-prime certificates modulo 29. -/
def o29_1624 : Panels.Entry := ⟨((65,-410,130),(-10,130,415),(430,65,-10)),4,0,23⟩
/-- Rotation entry 1625 in the three-prime certificates modulo 29. -/
def o29_1625 : Panels.Entry := ⟨((189,-348,-180),(-252,-261,240),(300,0,315)),0,1,3⟩
/-- Rotation entry 1626 in the three-prime certificates modulo 29. -/
def o29_1626 : Panels.Entry := ⟨((261,-252,240),(-348,-189,180),(0,300,315)),0,1,30⟩
/-- Rotation entry 1627 in the three-prime certificates modulo 29. -/
def o29_1627 : Panels.Entry := ⟨((429,0,72),(0,435,0),(72,0,-429)),0,2,3⟩
/-- Rotation entry 1628 in the three-prime certificates modulo 29. -/
def o29_1628 : Panels.Entry := ⟨((161,-202,350),(-398,-14,175),(70,385,190)),1,1,15⟩
/-- Rotation entry 1629 in the three-prime certificates modulo 29. -/
def o29_1629 : Panels.Entry := ⟨((271,-110,322),(-178,305,254),(-290,-290,145)),1,3,20⟩
/-- Rotation entry 1630 in the three-prime certificates modulo 29. -/
def o29_1630 : Panels.Entry := ⟨((-49,-418,110),(-110,-95,-410),(418,-74,-95)),1,4,20⟩
/-- Rotation entry 1631 in the three-prime certificates modulo 29. -/
def o29_1631 : Panels.Entry := ⟨((241,262,250),(-10,305,-310),(362,-166,-175)),1,4,25⟩
/-- Rotation entry 1632 in the three-prime certificates modulo 29. -/
def o29_1632 : Panels.Entry := ⟨((415,70,110),(-46,422,-95),(122,-79,-410)),2,1,14⟩
/-- Rotation entry 1633 in the three-prime certificates modulo 29. -/
def o29_1633 : Panels.Entry := ⟨((383,-10,-206),(70,415,110),(194,-130,367)),2,2,6⟩
/-- Rotation entry 1634 in the three-prime certificates modulo 29. -/
def o29_1634 : Panels.Entry := ⟨((191,-238,310),(-290,145,290),(-262,-334,-95)),2,4,7⟩
/-- Rotation entry 1635 in the three-prime certificates modulo 29. -/
def o29_1635 : Panels.Entry := ⟨((175,-362,-166),(250,241,-262),(310,10,305)),2,5,7⟩
/-- Rotation entry 1636 in the three-prime certificates modulo 29. -/
def o29_1636 : Panels.Entry := ⟨((143,-170,374),(-374,110,193),(170,385,110)),3,2,27⟩
/-- Rotation entry 1637 in the three-prime certificates modulo 29. -/
def o29_1637 : Panels.Entry := ⟨((367,194,130),(110,70,-415),(206,-383,-10)),3,4,27⟩
/-- Rotation entry 1638 in the three-prime certificates modulo 29. -/
def o29_1638 : Panels.Entry := ⟨((305,166,-262),(10,362,241),(310,-175,250)),3,5,26⟩
/-- Rotation entry 1639 in the three-prime certificates modulo 29. -/
def o29_1639 : Panels.Entry := ⟨((431,58,10),(-10,145,-410),(-58,406,145)),4,1,2⟩
/-- Rotation entry 1640 in the three-prime certificates modulo 29. -/
def o29_1640 : Panels.Entry := ⟨((337,266,-70),(-70,190,385),(266,-287,190)),4,1,20⟩
/-- Rotation entry 1641 in the three-prime certificates modulo 29. -/
def o29_1641 : Panels.Entry := ⟨((65,10,430),(-250,-353,46),(350,-254,-47)),4,5,19⟩
/-- Rotation entry 1642 in the three-prime certificates modulo 29. -/
def o29_1642 : Panels.Entry := ⟨((-165,-360,180),(-180,240,315),(360,-45,240)),0,0,19⟩
/-- Rotation entry 1643 in the three-prime certificates modulo 29. -/
def o29_1643 : Panels.Entry := ⟨((305,-310,-10),(290,290,-145),(110,95,410)),1,0,20⟩
/-- Rotation entry 1644 in the three-prime certificates modulo 29. -/
def o29_1644 : Panels.Entry := ⟨((145,-290,290),(10,-305,-310),(-410,-110,95)),2,0,26⟩
/-- Rotation entry 1645 in the three-prime certificates modulo 29. -/
def o29_1645 : Panels.Entry := ⟨((-145,-290,290),(-10,-305,-310),(410,-110,95)),3,0,23⟩
/-- Rotation entry 1646 in the three-prime certificates modulo 29. -/
def o29_1646 : Panels.Entry := ⟨((243,-360,24),(-24,-45,-432),(-360,-240,45)),0,2,16⟩
/-- Rotation entry 1647 in the three-prime certificates modulo 29. -/
def o29_1647 : Panels.Entry := ⟨((-189,-300,252),(-180,315,240),(348,0,261)),0,3,16⟩
/-- Rotation entry 1648 in the three-prime certificates modulo 29. -/
def o29_1648 : Panels.Entry := ⟨((-45,24,432),(-240,360,-45),(360,243,24)),0,5,25⟩
/-- Rotation entry 1649 in the three-prime certificates modulo 29. -/
def o29_1649 : Panels.Entry := ⟨((367,-194,130),(110,-70,-415),(-206,-383,10)),1,1,21⟩
/-- Rotation entry 1650 in the three-prime certificates modulo 29. -/
def o29_1650 : Panels.Entry := ⟨((161,-70,398),(-202,-385,14),(-350,190,175)),1,2,12⟩
/-- Rotation entry 1651 in the three-prime certificates modulo 29. -/
def o29_1651 : Panels.Entry := ⟨((-47,46,430),(-350,250,-65),(-254,-353,10)),1,4,16⟩
/-- Rotation entry 1652 in the three-prime certificates modulo 29. -/
def o29_1652 : Panels.Entry := ⟨((95,-110,410),(-422,-70,79),(-46,415,122)),3,2,5⟩
/-- Rotation entry 1653 in the three-prime certificates modulo 29. -/
def o29_1653 : Panels.Entry := ⟨((-65,-10,430),(-406,145,-58),(142,410,31)),3,2,20⟩
/-- Rotation entry 1654 in the three-prime certificates modulo 29. -/
def o29_1654 : Panels.Entry := ⟨((161,-398,-70),(350,175,-190),(202,14,385)),3,4,8⟩
/-- Rotation entry 1655 in the three-prime certificates modulo 29. -/
def o29_1655 : Panels.Entry := ⟨((-95,-262,334),(-290,290,145),(310,191,238)),3,5,14⟩
/-- Rotation entry 1656 in the three-prime certificates modulo 29. -/
def o29_1656 : Panels.Entry := ⟨((47,46,430),(350,250,-65),(254,-353,10)),4,1,17⟩
/-- Rotation entry 1657 in the three-prime certificates modulo 29. -/
def o29_1657 : Panels.Entry := ⟨((-191,-262,290),(-238,334,145),(310,95,290)),4,4,1⟩
/-- Rotation entry 1658 in the three-prime certificates modulo 29. -/
def o29_1658 : Panels.Entry := ⟨((-95,110,410),(310,305,-10),(290,-290,145)),4,0,6⟩
/-- Rotation entry 1659 in the three-prime certificates modulo 29. -/
def o29_1659 : Panels.Entry := ⟨((-45,-360,240),(-240,-180,-315),(-360,165,180)),0,0,6⟩
/-- Rotation entry 1660 in the three-prime certificates modulo 29. -/
def o29_1660 : Panels.Entry := ⟨((-145,290,290),(-58,-319,290),(406,58,145)),1,1,0⟩
/-- Rotation entry 1661 in the three-prime certificates modulo 29. -/
def o29_1661 : Panels.Entry := ⟨((-145,-58,406),(-290,-290,-145),(-290,319,-58)),2,5,0⟩
/-- Rotation entry 1662 in the three-prime certificates modulo 29. -/
def o29_1662 : Panels.Entry := ⟨((319,-290,58),(290,290,-145),(-58,-145,-406)),1,3,0⟩
/-- Rotation entry 1663 in the three-prime certificates modulo 29. -/
def o29_1663 : Panels.Entry := ⟨((-145,-406,-58),(-290,58,319),(290,-145,290)),1,5,0⟩
/-- Rotation entry 1664 in the three-prime certificates modulo 29. -/
def o29_1664 : Panels.Entry := ⟨((65,-430,-10),(410,65,-130),(130,10,415)),1,0,17⟩
/-- Rotation entry 1665 in the three-prime certificates modulo 29. -/
def o29_1665 : Panels.Entry := ⟨((-65,-410,130),(10,130,415),(430,-65,10)),1,0,26⟩
/-- Rotation entry 1666 in the three-prime certificates modulo 29. -/
def o29_1666 : Panels.Entry := ⟨((65,-430,10),(-410,-65,-130),(130,10,-415)),2,0,18⟩
/-- Rotation entry 1667 in the three-prime certificates modulo 29. -/
def o29_1667 : Panels.Entry := ⟨((-219,-360,108),(108,-180,-381),(360,-165,180)),0,2,5⟩
/-- Rotation entry 1668 in the three-prime certificates modulo 29. -/
def o29_1668 : Panels.Entry := ⟨((-45,-240,360),(-408,144,45),(-144,-333,-240)),0,4,8⟩
/-- Rotation entry 1669 in the three-prime certificates modulo 29. -/
def o29_1669 : Panels.Entry := ⟨((45,-432,24),(-240,-45,-360),(-360,-24,243)),0,5,21⟩
/-- Rotation entry 1670 in the three-prime certificates modulo 29. -/
def o29_1670 : Panels.Entry := ⟨((-175,-190,350),(98,350,239),(386,-175,98)),1,2,24⟩
/-- Rotation entry 1671 in the three-prime certificates modulo 29. -/
def o29_1671 : Panels.Entry := ⟨((239,98,-350),(98,386,175),(350,-175,190)),2,4,9⟩
/-- Rotation entry 1672 in the three-prime certificates modulo 29. -/
def o29_1672 : Panels.Entry := ⟨((415,-122,-46),(-110,-410,95),(-70,-79,-422)),2,5,17⟩
/-- Rotation entry 1673 in the three-prime certificates modulo 29. -/
def o29_1673 : Panels.Entry := ⟨((-145,-290,290),(254,-305,-178),(322,110,271)),3,2,28⟩
/-- Rotation entry 1674 in the three-prime certificates modulo 29. -/
def o29_1674 : Panels.Entry := ⟨((305,-110,-290),(254,322,145),(178,-271,290)),4,1,1⟩
/-- Rotation entry 1675 in the three-prime certificates modulo 29. -/
def o29_1675 : Panels.Entry := ⟨((-65,-130,410),(-266,338,65),(-338,-241,-130)),4,4,21⟩
/-- Rotation entry 1676 in the three-prime certificates modulo 29. -/
def o29_1676 : Panels.Entry := ⟨((305,-194,-242),(-290,-58,-319),(110,385,-170)),4,5,20⟩
/-- Rotation entry 1677 in the three-prime certificates modulo 29. -/
def o29_1677 : Panels.Entry := ⟨((189,-348,180),(300,0,-315),(-252,-261,-240)),0,1,2⟩
/-- Rotation entry 1678 in the three-prime certificates modulo 29. -/
def o29_1678 : Panels.Entry := ⟨((-95,-410,-110),(-46,122,-415),(422,-79,-70)),1,1,8⟩
/-- Rotation entry 1679 in the three-prime certificates modulo 29. -/
def o29_1679 : Panels.Entry := ⟨((79,-410,122),(70,-110,-415),(-422,-95,-46)),2,2,8⟩
/-- Rotation entry 1680 in the three-prime certificates modulo 29. -/
def o29_1680 : Panels.Entry := ⟨((315,-240,180),(-84,180,387),(-288,-315,84)),0,3,22⟩
/-- Rotation entry 1681 in the three-prime certificates modulo 29. -/
def o29_1681 : Panels.Entry := ⟨((175,362,166),(-250,241,-262),(-310,10,305)),3,5,10⟩
/-- Rotation entry 1682 in the three-prime certificates modulo 29. -/
def o29_1682 : Panels.Entry := ⟨((367,206,110),(130,-10,-415),(-194,383,-70)),4,1,16⟩
/-- Rotation entry 1683 in the three-prime certificates modulo 29. -/
def o29_1683 : Panels.Entry := ⟨((-65,-130,410),(250,326,143),(350,-257,-26)),4,5,21⟩
/-- Rotation entry 1684 in the three-prime certificates modulo 29. -/
def o29_1684 : Panels.Entry := ⟨((95,-334,-262),(310,238,-191),(290,-145,290)),1,5,18⟩
/-- Rotation entry 1685 in the three-prime certificates modulo 29. -/
def o29_1685 : Panels.Entry := ⟨((-191,238,310),(-262,-334,95),(290,-145,290)),1,4,8⟩
/-- Rotation entry 1686 in the three-prime certificates modulo 29. -/
def o29_1686 : Panels.Entry := ⟨((-175,250,310),(-362,-241,-10),(166,-262,305)),4,1,14⟩
/-- Rotation entry 1687 in the three-prime certificates modulo 29. -/
def o29_1687 : Panels.Entry := ⟨((51,-432,0),(-432,-51,0),(0,0,-435)),0,1,1⟩
/-- Rotation entry 1688 in the three-prime certificates modulo 29. -/
def o29_1688 : Panels.Entry := ⟨((-165,-180,360),(-360,240,-45),(-180,-315,-240)),0,0,17⟩
/-- Rotation entry 1689 in the three-prime certificates modulo 29. -/
def o29_1689 : Panels.Entry := ⟨((45,-360,-240),(360,165,-180),(240,-180,315)),0,0,12⟩
/-- Rotation entry 1690 in the three-prime certificates modulo 29. -/
def o29_1690 : Panels.Entry := ⟨((65,-410,-130),(-430,-65,-10),(10,-130,415)),3,0,24⟩
/-- Rotation entry 1691 in the three-prime certificates modulo 29. -/
def o29_1691 : Panels.Entry := ⟨((-219,-360,108),(-108,180,381),(360,-165,180)),0,2,5⟩
/-- Rotation entry 1692 in the three-prime certificates modulo 29. -/
def o29_1692 : Panels.Entry := ⟨((261,-348,0),(240,180,-315),(-252,-189,-300)),0,4,5⟩
/-- Rotation entry 1693 in the three-prime certificates modulo 29. -/
def o29_1693 : Panels.Entry := ⟨((-165,-360,-180),(180,108,-381),(360,-219,108)),0,5,20⟩
/-- Rotation entry 1694 in the three-prime certificates modulo 29. -/
def o29_1694 : Panels.Entry := ⟨((353,10,254),(250,65,-350),(46,-430,-47)),3,2,21⟩
/-- Rotation entry 1695 in the three-prime certificates modulo 29. -/
def o29_1695 : Panels.Entry := ⟨((-79,-410,122),(-70,-110,-415),(422,-95,-46)),3,3,9⟩
/-- Rotation entry 1696 in the three-prime certificates modulo 29. -/
def o29_1696 : Panels.Entry := ⟨((143,-374,-170),(374,193,-110),(170,-110,385)),4,4,26⟩
/-- Rotation entry 1697 in the three-prime certificates modulo 29. -/
def o29_1697 : Panels.Entry := ⟨((189,-300,252),(180,315,240),(-348,0,261)),0,2,17⟩
/-- Rotation entry 1698 in the three-prime certificates modulo 29. -/
def o29_1698 : Panels.Entry := ⟨((-175,-310,250),(-166,305,262),(362,-10,241)),2,2,15⟩
/-- Rotation entry 1699 in the three-prime certificates modulo 29. -/
def o29_1699 : Panels.Entry := ⟨((-47,-350,254),(-430,65,10),(46,250,353)),2,2,25⟩
/-- Rotation entry 1700 in the three-prime certificates modulo 29. -/
def o29_1700 : Panels.Entry := ⟨((-65,-10,430),(-142,-410,-31),(406,-145,58)),3,2,20⟩
/-- Rotation entry 1701 in the three-prime certificates modulo 29. -/
def o29_1701 : Panels.Entry := ⟨((333,-144,-240),(144,408,-45),(-240,45,-360)),0,4,27⟩
/-- Rotation entry 1702 in the three-prime certificates modulo 29. -/
def o29_1702 : Panels.Entry := ⟨((-145,-290,290),(-406,58,-145),(58,-319,-290)),3,4,0⟩
/-- Rotation entry 1703 in the three-prime certificates modulo 29. -/
def o29_1703 : Panels.Entry := ⟨((47,-430,46),(-254,10,353),(-350,-65,-250)),2,2,20⟩
/-- Rotation entry 1704 in the three-prime certificates modulo 29. -/
def o29_1704 : Panels.Entry := ⟨((45,-240,360),(408,144,45),(144,-333,-240)),0,1,9⟩
/-- Rotation entry 1705 in the three-prime certificates modulo 29. -/
def o29_1705 : Panels.Entry := ⟨((319,170,242),(58,-385,194),(290,-110,-305)),4,2,29⟩
/-- Rotation entry 1706 in the three-prime certificates modulo 29. -/
def o29_1706 : Panels.Entry := ⟨((145,410,10),(58,-10,-431),(406,-145,58)),3,2,30⟩
/-- Rotation entry 1707 in the three-prime certificates modulo 29. -/
def o29_1707 : Panels.Entry := ⟨((305,-310,10),(110,95,-410),(-290,-290,-145)),2,0,19⟩
/-- Rotation entry 1708 in the three-prime certificates modulo 29. -/
def o29_1708 : Panels.Entry := ⟨((219,-360,108),(-108,-180,-381),(-360,-165,180)),0,3,12⟩
/-- Rotation entry 1709 in the three-prime certificates modulo 29. -/
def o29_1709 : Panels.Entry := ⟨((289,-310,98),(130,-10,-415),(-298,-305,-86)),4,3,16⟩
/-- Rotation entry 1710 in the three-prime certificates modulo 29. -/
def o29_1710 : Panels.Entry := ⟨((145,290,290),(322,110,-271),(254,-305,178)),4,3,27⟩
/-- Rotation entry 1711 in the three-prime certificates modulo 29. -/
def o29_1711 : Panels.Entry := ⟨((47,46,430),(254,-353,10),(350,250,-65)),4,1,17⟩
/-- Rotation entry 1712 in the three-prime certificates modulo 29. -/
def o29_1712 : Panels.Entry := ⟨((165,180,-360),(-180,381,108),(360,108,219)),0,5,17⟩
/-- Rotation entry 1713 in the three-prime certificates modulo 29. -/
def o29_1713 : Panels.Entry := ⟨((175,250,-310),(166,262,305),(362,-241,10)),2,4,20⟩
/-- Rotation entry 1714 in the three-prime certificates modulo 29. -/
def o29_1714 : Panels.Entry := ⟨((385,14,202),(-70,-398,161),(-190,175,350)),3,5,18⟩
/-- Rotation entry 1715 in the three-prime certificates modulo 29. -/
def o29_1715 : Panels.Entry := ⟨((219,-108,-360),(-360,-180,-165),(-108,381,-180)),0,1,8⟩
/-- Rotation entry 1716 in the three-prime certificates modulo 29. -/
def o29_1716 : Panels.Entry := ⟨((243,24,360),(24,432,-45),(-360,45,240)),0,1,20⟩
/-- Rotation entry 1717 in the three-prime certificates modulo 29. -/
def o29_1717 : Panels.Entry := ⟨((-95,-410,-110),(-74,-95,418),(418,-110,49)),1,2,8⟩
/-- Rotation entry 1718 in the three-prime certificates modulo 29. -/
def o29_1718 : Panels.Entry := ⟨((-143,-410,-26),(-250,65,350),(326,-130,257)),1,3,27⟩
/-- Rotation entry 1719 in the three-prime certificates modulo 29. -/
def o29_1719 : Panels.Entry := ⟨((383,-10,206),(-70,-415,110),(-194,130,367)),1,3,5⟩
/-- Rotation entry 1720 in the three-prime certificates modulo 29. -/
def o29_1720 : Panels.Entry := ⟨((145,-410,10),(290,95,-310),(290,110,305)),1,0,29⟩
/-- Rotation entry 1721 in the three-prime certificates modulo 29. -/
def o29_1721 : Panels.Entry := ⟨((-65,-430,-10),(-410,65,-130),(-130,10,415)),4,0,16⟩
/-- Rotation entry 1722 in the three-prime certificates modulo 29. -/
def o29_1722 : Panels.Entry := ⟨((-45,-408,-144),(360,45,-240),(240,-144,333)),0,5,14⟩
/-- Rotation entry 1723 in the three-prime certificates modulo 29. -/
def o29_1723 : Panels.Entry := ⟨((367,-194,130),(206,383,-10),(-110,70,415)),1,1,21⟩
/-- Rotation entry 1724 in the three-prime certificates modulo 29. -/
def o29_1724 : Panels.Entry := ⟨((145,10,410),(-406,-58,145),(-58,431,10)),2,1,29⟩
/-- Rotation entry 1725 in the three-prime certificates modulo 29. -/
def o29_1725 : Panels.Entry := ⟨((305,-110,290),(194,385,-58),(242,-170,-319)),3,2,1⟩
/-- Rotation entry 1726 in the three-prime certificates modulo 29. -/
def o29_1726 : Panels.Entry := ⟨((65,-338,266),(-130,241,338),(-410,-130,-65)),3,5,20⟩
/-- Rotation entry 1727 in the three-prime certificates modulo 29. -/
def o29_1727 : Panels.Entry := ⟨((-79,-422,70),(-122,-46,-415),(-410,95,110)),4,1,27⟩
/-- Rotation entry 1728 in the three-prime certificates modulo 29. -/
def o29_1728 : Panels.Entry := ⟨((-189,-252,300),(-348,261,0),(-180,-240,-315)),0,1,14⟩
/-- Rotation entry 1729 in the three-prime certificates modulo 29. -/
def o29_1729 : Panels.Entry := ⟨((95,-410,110),(310,-10,-305),(-290,-145,-290)),3,0,10⟩
/-- Rotation entry 1730 in the three-prime certificates modulo 29. -/
def o29_1730 : Panels.Entry := ⟨((435,0,0),(0,-432,-51),(0,-51,432)),0,5,29⟩
/-- Rotation entry 1731 in the three-prime certificates modulo 29. -/
def o29_1731 : Panels.Entry := ⟨((-175,-350,190),(-310,250,175),(-250,-65,-350)),4,0,22⟩
/-- Rotation entry 1732 in the three-prime certificates modulo 29. -/
def o29_1732 : Panels.Entry := ⟨((-319,-58,-290),(58,406,-145),(-290,145,290)),2,4,0⟩
/-- Rotation entry 1733 in the three-prime certificates modulo 29. -/
def o29_1733 : Panels.Entry := ⟨((-319,-290,-58),(58,-145,406),(-290,290,145)),3,3,0⟩
/-- Rotation entry 1734 in the three-prime certificates modulo 29. -/
def o29_1734 : Panels.Entry := ⟨((-435,0,0),(0,-315,-300),(0,300,-315)),0,0,29⟩
/-- Rotation entry 1735 in the three-prime certificates modulo 29. -/
def o29_1735 : Panels.Entry := ⟨((-435,0,0),(0,-300,-315),(0,-315,300)),0,0,30⟩
/-- Rotation entry 1736 in the three-prime certificates modulo 29. -/
def o29_1736 : Panels.Entry := ⟨((-415,-130,-10),(130,-410,-65),(-10,65,-430)),1,0,6⟩
/-- Rotation entry 1737 in the three-prime certificates modulo 29. -/
def o29_1737 : Panels.Entry := ⟨((-415,-10,-130),(130,-65,-410),(-10,-430,65)),1,0,9⟩
/-- Rotation entry 1738 in the three-prime certificates modulo 29. -/
def o29_1738 : Panels.Entry := ⟨((-415,-70,110),(110,-385,170),(-70,-190,-385)),1,0,13⟩
/-- Rotation entry 1739 in the three-prime certificates modulo 29. -/
def o29_1739 : Panels.Entry := ⟨((-415,110,-70),(110,170,-385),(-70,-385,-190)),1,0,15⟩
/-- Rotation entry 1740 in the three-prime certificates modulo 29. -/
def o29_1740 : Panels.Entry := ⟨((-415,-130,10),(10,-65,-430),(-130,410,-65)),2,0,5⟩
/-- Rotation entry 1741 in the three-prime certificates modulo 29. -/
def o29_1741 : Panels.Entry := ⟨((-385,-190,70),(170,-385,-110),(110,-70,415)),2,0,22⟩
/-- Rotation entry 1742 in the three-prime certificates modulo 29. -/
def o29_1742 : Panels.Entry := ⟨((-415,10,-130),(10,-430,-65),(-130,-65,410)),3,0,7⟩
/-- Rotation entry 1743 in the three-prime certificates modulo 29. -/
def o29_1743 : Panels.Entry := ⟨((-385,70,-190),(170,-110,-385),(110,415,-70)),3,0,25⟩
/-- Rotation entry 1744 in the three-prime certificates modulo 29. -/
def o29_1744 : Panels.Entry := ⟨((-415,-110,70),(70,-385,-190),(110,-170,385)),4,0,18⟩
/-- Rotation entry 1745 in the three-prime certificates modulo 29. -/
def o29_1745 : Panels.Entry := ⟨((-415,70,-110),(70,-190,-385),(110,385,-170)),4,0,20⟩
/-- Rotation entry 1746 in the three-prime certificates modulo 29. -/
def o29_1746 : Panels.Entry := ⟨((-45,240,360),(144,-333,240),(-408,-144,45)),0,1,10⟩
/-- Rotation entry 1747 in the three-prime certificates modulo 29. -/
def o29_1747 : Panels.Entry := ⟨((-387,84,-180),(180,315,-240),(-84,288,315)),0,1,18⟩
/-- Rotation entry 1748 in the three-prime certificates modulo 29. -/
def o29_1748 : Panels.Entry := ⟨((-45,360,240),(144,240,-333),(-408,45,-144)),0,2,12⟩
/-- Rotation entry 1749 in the three-prime certificates modulo 29. -/
def o29_1749 : Panels.Entry := ⟨((-387,-180,84),(180,-240,315),(-84,315,288)),0,2,20⟩
/-- Rotation entry 1750 in the three-prime certificates modulo 29. -/
def o29_1750 : Panels.Entry := ⟨((-333,-240,144),(-144,-45,-408),(-240,360,45)),0,3,26⟩
/-- Rotation entry 1751 in the three-prime certificates modulo 29. -/
def o29_1751 : Panels.Entry := ⟨((-333,144,-240),(-144,-408,-45),(-240,45,360)),0,4,28⟩
/-- Rotation entry 1752 in the three-prime certificates modulo 29. -/
def o29_1752 : Panels.Entry := ⟨((-315,288,84),(240,315,-180),(-180,-84,-387)),0,5,10⟩
/-- Rotation entry 1753 in the three-prime certificates modulo 29. -/
def o29_1753 : Panels.Entry := ⟨((-315,240,-180),(0,-261,-348),(-300,-252,189)),0,5,22⟩
/-- Rotation entry 1754 in the three-prime certificates modulo 29. -/
def o29_1754 : Panels.Entry := ⟨((-315,84,288),(240,-180,315),(-180,-387,-84)),0,6,12⟩
/-- Rotation entry 1755 in the three-prime certificates modulo 29. -/
def o29_1755 : Panels.Entry := ⟨((-315,-180,240),(0,-348,-261),(-300,189,-252)),0,6,25⟩
/-- Rotation entry 1756 in the three-prime certificates modulo 29. -/
def o29_1756 : Panels.Entry := ⟨((-79,410,122),(70,-110,415),(-422,-95,46)),1,3,7⟩
/-- Rotation entry 1757 in the three-prime certificates modulo 29. -/
def o29_1757 : Panels.Entry := ⟨((-319,290,-58),(170,110,-385),(242,305,194)),1,3,23⟩
/-- Rotation entry 1758 in the three-prime certificates modulo 29. -/
def o29_1758 : Panels.Entry := ⟨((-79,122,410),(70,415,-110),(-422,46,-95)),1,4,5⟩
/-- Rotation entry 1759 in the three-prime certificates modulo 29. -/
def o29_1759 : Panels.Entry := ⟨((-319,-58,290),(170,-385,110),(242,194,305)),1,4,21⟩
/-- Rotation entry 1760 in the three-prime certificates modulo 29. -/
def o29_1760 : Panels.Entry := ⟨((65,266,338),(130,-338,241),(-410,-65,130)),1,5,17⟩
/-- Rotation entry 1761 in the three-prime certificates modulo 29. -/
def o29_1761 : Panels.Entry := ⟨((-385,-202,14),(70,-161,-398),(-190,350,-175)),1,5,19⟩
/-- Rotation entry 1762 in the three-prime certificates modulo 29. -/
def o29_1762 : Panels.Entry := ⟨((-95,394,-158),(310,175,250),(-290,58,319)),1,5,24⟩
/-- Rotation entry 1763 in the three-prime certificates modulo 29. -/
def o29_1763 : Panels.Entry := ⟨((65,338,266),(130,241,-338),(-410,130,-65)),1,6,14⟩
/-- Rotation entry 1764 in the three-prime certificates modulo 29. -/
def o29_1764 : Panels.Entry := ⟨((-385,14,-202),(70,-398,-161),(-190,-175,350)),1,6,16⟩
/-- Rotation entry 1765 in the three-prime certificates modulo 29. -/
def o29_1765 : Panels.Entry := ⟨((-95,-158,394),(310,250,175),(-290,319,58)),1,6,27⟩
/-- Rotation entry 1766 in the three-prime certificates modulo 29. -/
def o29_1766 : Panels.Entry := ⟨((-143,250,326),(410,65,130),(-26,-350,257)),2,2,18⟩
/-- Rotation entry 1767 in the three-prime certificates modulo 29. -/
def o29_1767 : Panels.Entry := ⟨((-287,190,266),(190,385,-70),(266,-70,337)),2,3,8⟩
/-- Rotation entry 1768 in the three-prime certificates modulo 29. -/
def o29_1768 : Panels.Entry := ⟨((-305,310,-10),(262,250,-241),(166,175,362)),2,3,19⟩
/-- Rotation entry 1769 in the three-prime certificates modulo 29. -/
def o29_1769 : Panels.Entry := ⟨((-257,130,326),(350,65,250),(26,410,-143)),2,3,20⟩
/-- Rotation entry 1770 in the three-prime certificates modulo 29. -/
def o29_1770 : Panels.Entry := ⟨((-385,-70,190),(-70,-337,-266),(190,-266,287)),2,5,24⟩
/-- Rotation entry 1771 in the three-prime certificates modulo 29. -/
def o29_1771 : Panels.Entry := ⟨((-143,326,250),(410,130,65),(-26,257,-350)),3,1,20⟩
/-- Rotation entry 1772 in the three-prime certificates modulo 29. -/
def o29_1772 : Panels.Entry := ⟨((-287,266,190),(190,-70,385),(266,337,-70)),3,4,11⟩
/-- Rotation entry 1773 in the three-prime certificates modulo 29. -/
def o29_1773 : Panels.Entry := ⟨((-305,-10,310),(262,-241,250),(166,362,175)),3,4,16⟩
/-- Rotation entry 1774 in the three-prime certificates modulo 29. -/
def o29_1774 : Panels.Entry := ⟨((-257,326,130),(350,250,65),(26,-143,410)),3,4,18⟩
/-- Rotation entry 1775 in the three-prime certificates modulo 29. -/
def o29_1775 : Panels.Entry := ⟨((-385,190,-70),(-70,-266,-337),(190,287,-266)),3,6,27⟩
/-- Rotation entry 1776 in the three-prime certificates modulo 29. -/
def o29_1776 : Panels.Entry := ⟨((-271,322,-110),(290,145,-290),(178,254,305)),4,1,15⟩
/-- Rotation entry 1777 in the three-prime certificates modulo 29. -/
def o29_1777 : Panels.Entry := ⟨((-271,-110,322),(290,-290,145),(178,305,254)),4,2,13⟩
/-- Rotation entry 1778 in the three-prime certificates modulo 29. -/
def o29_1778 : Panels.Entry := ⟨((-385,110,170),(-190,-70,-385),(-70,-415,110)),1,0,5⟩
/-- Rotation entry 1779 in the three-prime certificates modulo 29. -/
def o29_1779 : Panels.Entry := ⟨((-385,170,110),(-190,-385,-70),(-70,110,-415)),1,0,7⟩
/-- Rotation entry 1780 in the three-prime certificates modulo 29. -/
def o29_1780 : Panels.Entry := ⟨((-305,-110,290),(310,-95,290),(10,-410,-145)),2,0,4⟩
/-- Rotation entry 1781 in the three-prime certificates modulo 29. -/
def o29_1781 : Panels.Entry := ⟨((-415,110,70),(70,385,-190),(-110,-170,-385)),2,0,16⟩
/-- Rotation entry 1782 in the three-prime certificates modulo 29. -/
def o29_1782 : Panels.Entry := ⟨((-305,290,-110),(310,290,-95),(10,-145,-410)),3,0,3⟩
/-- Rotation entry 1783 in the three-prime certificates modulo 29. -/
def o29_1783 : Panels.Entry := ⟨((-415,70,110),(70,-190,385),(-110,-385,-170)),3,0,19⟩
/-- Rotation entry 1784 in the three-prime certificates modulo 29. -/
def o29_1784 : Panels.Entry := ⟨((145,290,290),(410,-110,-95),(-10,-305,310)),4,0,24⟩
/-- Rotation entry 1785 in the three-prime certificates modulo 29. -/
def o29_1785 : Panels.Entry := ⟨((145,290,290),(410,-95,-110),(-10,310,-305)),4,0,27⟩
/-- Rotation entry 1786 in the three-prime certificates modulo 29. -/
def o29_1786 : Panels.Entry := ⟨((-165,180,360),(-72,-396,165),(-396,-3,-180)),0,1,15⟩
/-- Rotation entry 1787 in the three-prime certificates modulo 29. -/
def o29_1787 : Panels.Entry := ⟨((-315,180,-240),(84,387,180),(-288,-84,315)),0,1,24⟩
/-- Rotation entry 1788 in the three-prime certificates modulo 29. -/
def o29_1788 : Panels.Entry := ⟨((-165,360,180),(-72,165,-396),(-396,-180,-3)),0,2,13⟩
/-- Rotation entry 1789 in the three-prime certificates modulo 29. -/
def o29_1789 : Panels.Entry := ⟨((-315,-240,180),(84,180,387),(-288,315,-84)),0,2,27⟩
/-- Rotation entry 1790 in the three-prime certificates modulo 29. -/
def o29_1790 : Panels.Entry := ⟨((-315,180,240),(-300,-189,-252),(0,-348,261)),0,5,23⟩
/-- Rotation entry 1791 in the three-prime certificates modulo 29. -/
def o29_1791 : Panels.Entry := ⟨((-315,240,180),(-300,-252,-189),(0,261,-348)),0,6,21⟩
/-- Rotation entry 1792 in the three-prime certificates modulo 29. -/
def o29_1792 : Panels.Entry := ⟨((-385,170,-110),(-58,-319,-290),(194,242,-305)),2,1,8⟩
/-- Rotation entry 1793 in the three-prime certificates modulo 29. -/
def o29_1793 : Panels.Entry := ⟨((95,290,310),(334,145,-238),(-262,290,-191)),2,2,3⟩
/-- Rotation entry 1794 in the three-prime certificates modulo 29. -/
def o29_1794 : Panels.Entry := ⟨((-383,10,206),(-194,130,-367),(70,415,110)),2,2,6⟩
/-- Rotation entry 1795 in the three-prime certificates modulo 29. -/
def o29_1795 : Panels.Entry := ⟨((-415,-10,130),(-86,-305,-298),(-98,310,-289)),2,2,10⟩
/-- Rotation entry 1796 in the three-prime certificates modulo 29. -/
def o29_1796 : Panels.Entry := ⟨((-49,110,418),(418,-95,74),(110,410,-95)),2,2,17⟩
/-- Rotation entry 1797 in the three-prime certificates modulo 29. -/
def o29_1797 : Panels.Entry := ⟨((-415,86,-98),(-130,-298,289),(-10,305,310)),2,6,26⟩
/-- Rotation entry 1798 in the three-prime certificates modulo 29. -/
def o29_1798 : Panels.Entry := ⟨((95,310,290),(334,-238,145),(-262,-191,290)),3,1,4⟩
/-- Rotation entry 1799 in the three-prime certificates modulo 29. -/
def o29_1799 : Panels.Entry := ⟨((-383,206,10),(-194,-367,130),(70,110,415)),3,1,9⟩
/-- Rotation entry 1800 in the three-prime certificates modulo 29. -/
def o29_1800 : Panels.Entry := ⟨((-415,130,-10),(-86,-298,-305),(-98,-289,310)),3,1,12⟩
/-- Rotation entry 1801 in the three-prime certificates modulo 29. -/
def o29_1801 : Panels.Entry := ⟨((-49,418,110),(418,74,-95),(110,-95,410)),3,1,14⟩
/-- Rotation entry 1802 in the three-prime certificates modulo 29. -/
def o29_1802 : Panels.Entry := ⟨((-385,-110,170),(-58,-290,-319),(194,-305,242)),3,2,11⟩
/-- Rotation entry 1803 in the three-prime certificates modulo 29. -/
def o29_1803 : Panels.Entry := ⟨((-415,-98,86),(-130,289,-298),(-10,310,305)),3,5,28⟩
/-- Rotation entry 1804 in the three-prime certificates modulo 29. -/
def o29_1804 : Panels.Entry := ⟨((-305,110,290),(178,-271,290),(-254,-322,-145)),4,1,1⟩
/-- Rotation entry 1805 in the three-prime certificates modulo 29. -/
def o29_1805 : Panels.Entry := ⟨((-415,130,10),(86,298,-305),(98,289,310)),4,1,11⟩
/-- Rotation entry 1806 in the three-prime certificates modulo 29. -/
def o29_1806 : Panels.Entry := ⟨((-49,418,-110),(110,-95,-410),(-418,-74,-95)),4,1,13⟩
/-- Rotation entry 1807 in the three-prime certificates modulo 29. -/
def o29_1807 : Panels.Entry := ⟨((-143,26,410),(326,-257,130),(250,350,65)),4,1,25⟩
/-- Rotation entry 1808 in the three-prime certificates modulo 29. -/
def o29_1808 : Panels.Entry := ⟨((-305,290,110),(178,290,-271),(-254,-145,-322)),4,2,2⟩
/-- Rotation entry 1809 in the three-prime certificates modulo 29. -/
def o29_1809 : Panels.Entry := ⟨((-415,10,130),(86,-305,298),(98,310,289)),4,2,8⟩
/-- Rotation entry 1810 in the three-prime certificates modulo 29. -/
def o29_1810 : Panels.Entry := ⟨((-49,-110,418),(110,-410,-95),(-418,-95,-74)),4,2,15⟩
/-- Rotation entry 1811 in the three-prime certificates modulo 29. -/
def o29_1811 : Panels.Entry := ⟨((-143,410,26),(326,130,-257),(250,65,350)),4,2,22⟩
/-- Rotation entry 1812 in the three-prime certificates modulo 29. -/
def o29_1812 : Panels.Entry := ⟨((-65,350,-250),(-130,-257,-326),(-410,26,143)),4,5,5⟩
/-- Rotation entry 1813 in the three-prime certificates modulo 29. -/
def o29_1813 : Panels.Entry := ⟨((-415,10,130),(-110,206,-367),(70,383,194)),4,5,8⟩
/-- Rotation entry 1814 in the three-prime certificates modulo 29. -/
def o29_1814 : Panels.Entry := ⟨((-65,-250,350),(-130,-326,-257),(-410,143,26)),4,6,7⟩
/-- Rotation entry 1815 in the three-prime certificates modulo 29. -/
def o29_1815 : Panels.Entry := ⟨((-415,130,10),(-110,-367,206),(70,194,383)),4,6,11⟩
/-- Rotation entry 1816 in the three-prime certificates modulo 29. -/
def o29_1816 : Panels.Entry := ⟨((145,406,58),(-10,-58,431),(-410,145,10)),1,5,2⟩
/-- Rotation entry 1817 in the three-prime certificates modulo 29. -/
def o29_1817 : Panels.Entry := ⟨((175,58,394),(310,-290,-95),(-250,-319,158)),1,5,3⟩
/-- Rotation entry 1818 in the three-prime certificates modulo 29. -/
def o29_1818 : Panels.Entry := ⟨((145,58,406),(-10,431,-58),(-410,10,145)),1,6,1⟩
/-- Rotation entry 1819 in the three-prime certificates modulo 29. -/
def o29_1819 : Panels.Entry := ⟨((-435,0,0),(0,-348,261),(0,-261,-348)),0,5,0⟩
/-- Rotation entry 1820 in the three-prime certificates modulo 29. -/
def o29_1820 : Panels.Entry := ⟨((-435,0,0),(0,261,-348),(0,-348,-261)),0,6,0⟩
/-- Rotation entry 1821 in the three-prime certificates modulo 29. -/
def o29_1821 : Panels.Entry := ⟨((-319,290,58),(-290,-290,-145),(-58,-145,406)),2,2,0⟩
/-- Rotation entry 1822 in the three-prime certificates modulo 29. -/
def o29_1822 : Panels.Entry := ⟨((-319,58,290),(-290,-145,-290),(-58,406,-145)),3,1,0⟩
/-- Rotation entry 1823 in the three-prime certificates modulo 29. -/
def o29_1823 : Panels.Entry := ⟨((-305,-290,110),(10,145,410),(-310,290,-95)),2,0,2⟩
/-- Rotation entry 1824 in the three-prime certificates modulo 29. -/
def o29_1824 : Panels.Entry := ⟨((-385,170,-110),(190,385,-70),(70,-110,-415)),2,0,8⟩
/-- Rotation entry 1825 in the three-prime certificates modulo 29. -/
def o29_1825 : Panels.Entry := ⟨((-145,290,-290),(10,-305,-310),(-410,-110,95)),2,0,26⟩
/-- Rotation entry 1826 in the three-prime certificates modulo 29. -/
def o29_1826 : Panels.Entry := ⟨((-305,110,-290),(10,410,145),(-310,-95,290)),3,0,1⟩
/-- Rotation entry 1827 in the three-prime certificates modulo 29. -/
def o29_1827 : Panels.Entry := ⟨((-385,-110,170),(190,-70,385),(70,-415,-110)),3,0,11⟩
/-- Rotation entry 1828 in the three-prime certificates modulo 29. -/
def o29_1828 : Panels.Entry := ⟨((-145,-290,290),(10,-310,-305),(-410,95,-110)),3,0,28⟩
/-- Rotation entry 1829 in the three-prime certificates modulo 29. -/
def o29_1829 : Panels.Entry := ⟨((-165,180,360),(72,396,-165),(-396,-3,-180)),0,1,15⟩
/-- Rotation entry 1830 in the three-prime certificates modulo 29. -/
def o29_1830 : Panels.Entry := ⟨((-381,-108,-180),(180,-360,-165),(108,219,-360)),0,1,27⟩
/-- Rotation entry 1831 in the three-prime certificates modulo 29. -/
def o29_1831 : Panels.Entry := ⟨((-165,360,180),(72,-165,396),(-396,-180,-3)),0,2,13⟩
/-- Rotation entry 1832 in the three-prime certificates modulo 29. -/
def o29_1832 : Panels.Entry := ⟨((-381,-180,-108),(180,-165,-360),(108,-360,219)),0,2,24⟩
/-- Rotation entry 1833 in the three-prime certificates modulo 29. -/
def o29_1833 : Panels.Entry := ⟨((-287,-266,190),(266,-337,-70),(190,70,385)),1,1,5⟩
/-- Rotation entry 1834 in the three-prime certificates modulo 29. -/
def o29_1834 : Panels.Entry := ⟨((-241,362,-10),(250,175,310),(-262,-166,305)),1,1,12⟩
/-- Rotation entry 1835 in the three-prime certificates modulo 29. -/
def o29_1835 : Panels.Entry := ⟨((-287,190,-266),(266,-70,-337),(190,385,70)),1,2,7⟩
/-- Rotation entry 1836 in the three-prime certificates modulo 29. -/
def o29_1836 : Panels.Entry := ⟨((-241,-10,362),(250,310,175),(-262,305,-166)),1,2,10⟩
/-- Rotation entry 1837 in the three-prime certificates modulo 29. -/
def o29_1837 : Panels.Entry := ⟨((-431,10,58),(-58,-145,-406),(-10,410,-145)),1,3,4⟩
/-- Rotation entry 1838 in the three-prime certificates modulo 29. -/
def o29_1838 : Panels.Entry := ⟨((-431,58,10),(-58,-406,-145),(-10,-145,410)),1,4,3⟩
/-- Rotation entry 1839 in the three-prime certificates modulo 29. -/
def o29_1839 : Panels.Entry := ⟨((-271,-178,-290),(-110,-305,290),(-322,254,145)),2,1,1⟩
/-- Rotation entry 1840 in the three-prime certificates modulo 29. -/
def o29_1840 : Panels.Entry := ⟨((-353,-254,-10),(250,-350,65),(46,-47,-430)),2,1,23⟩
/-- Rotation entry 1841 in the three-prime certificates modulo 29. -/
def o29_1841 : Panels.Entry := ⟨((-319,290,58),(158,95,394),(-250,-310,175)),2,2,9⟩
/-- Rotation entry 1842 in the three-prime certificates modulo 29. -/
def o29_1842 : Panels.Entry := ⟨((-239,-350,98),(98,-175,-386),(-350,190,-175)),2,2,11⟩
/-- Rotation entry 1843 in the three-prime certificates modulo 29. -/
def o29_1843 : Panels.Entry := ⟨((-337,-70,-266),(266,-190,-287),(-70,-385,190)),2,2,16⟩
/-- Rotation entry 1844 in the three-prime certificates modulo 29. -/
def o29_1844 : Panels.Entry := ⟨((-305,10,-310),(86,-415,-98),(-298,-130,289)),2,3,17⟩
/-- Rotation entry 1845 in the three-prime certificates modulo 29. -/
def o29_1845 : Panels.Entry := ⟨((-145,290,-290),(-254,-305,-178),(-322,110,271)),2,3,21⟩
/-- Rotation entry 1846 in the three-prime certificates modulo 29. -/
def o29_1846 : Panels.Entry := ⟨((-319,58,290),(158,394,95),(-250,175,-310)),3,1,6⟩
/-- Rotation entry 1847 in the three-prime certificates modulo 29. -/
def o29_1847 : Panels.Entry := ⟨((-239,98,-350),(98,-386,-175),(-350,-175,190)),3,1,8⟩
/-- Rotation entry 1848 in the three-prime certificates modulo 29. -/
def o29_1848 : Panels.Entry := ⟨((-337,-266,-70),(266,-287,-190),(-70,190,-385)),3,1,19⟩
/-- Rotation entry 1849 in the three-prime certificates modulo 29. -/
def o29_1849 : Panels.Entry := ⟨((-271,-290,-178),(-110,290,-305),(-322,145,254)),3,2,2⟩
/-- Rotation entry 1850 in the three-prime certificates modulo 29. -/
def o29_1850 : Panels.Entry := ⟨((-353,-10,-254),(250,65,-350),(46,-430,-47)),3,2,21⟩
/-- Rotation entry 1851 in the three-prime certificates modulo 29. -/
def o29_1851 : Panels.Entry := ⟨((-305,-310,10),(86,-98,-415),(-298,289,-130)),3,4,14⟩
/-- Rotation entry 1852 in the three-prime certificates modulo 29. -/
def o29_1852 : Panels.Entry := ⟨((-145,-290,290),(-254,-178,-305),(-322,271,110)),3,4,23⟩
/-- Rotation entry 1853 in the three-prime certificates modulo 29. -/
def o29_1853 : Panels.Entry := ⟨((-175,-350,190),(-14,-202,-385),(-398,161,-70)),4,1,22⟩
/-- Rotation entry 1854 in the three-prime certificates modulo 29. -/
def o29_1854 : Panels.Entry := ⟨((-385,70,190),(202,161,350),(14,-398,175)),4,1,26⟩
/-- Rotation entry 1855 in the three-prime certificates modulo 29. -/
def o29_1855 : Panels.Entry := ⟨((-175,190,-350),(-14,-385,-202),(-398,-70,161)),4,2,25⟩
/-- Rotation entry 1856 in the three-prime certificates modulo 29. -/
def o29_1856 : Panels.Entry := ⟨((-385,190,70),(202,350,161),(14,175,-398)),4,2,28⟩
/-- Rotation entry 1857 in the three-prime certificates modulo 29. -/
def o29_1857 : Panels.Entry := ⟨((-257,-130,326),(-26,410,143),(-350,65,-250)),4,3,14⟩
/-- Rotation entry 1858 in the three-prime certificates modulo 29. -/
def o29_1858 : Panels.Entry := ⟨((-257,326,-130),(-26,143,410),(-350,-250,65)),4,4,17⟩
/-- Rotation entry 1859 in the three-prime certificates modulo 29. -/
def o29_1859 : Panels.Entry := ⟨((-45,-360,240),(240,180,315),(-360,165,180)),0,0,6⟩
/-- Rotation entry 1860 in the three-prime certificates modulo 29. -/
def o29_1860 : Panels.Entry := ⟨((-45,240,-360),(240,315,180),(-360,180,165)),0,0,9⟩
/-- Rotation entry 1861 in the three-prime certificates modulo 29. -/
def o29_1861 : Panels.Entry := ⟨((-65,10,430),(410,-130,65),(130,415,10)),1,0,14⟩
/-- Rotation entry 1862 in the three-prime certificates modulo 29. -/
def o29_1862 : Panels.Entry := ⟨((-65,430,10),(410,65,-130),(130,10,415)),1,0,17⟩
/-- Rotation entry 1863 in the three-prime certificates modulo 29. -/
def o29_1863 : Panels.Entry := ⟨((-3,396,180),(-180,-165,360),(-396,72,-165)),0,1,26⟩
/-- Rotation entry 1864 in the three-prime certificates modulo 29. -/
def o29_1864 : Panels.Entry := ⟨((-3,180,396),(-180,360,-165),(-396,-165,72)),0,2,28⟩
/-- Rotation entry 1865 in the three-prime certificates modulo 29. -/
def o29_1865 : Panels.Entry := ⟨((-333,-144,-240),(144,-408,45),(240,45,-360)),0,1,22⟩
/-- Rotation entry 1866 in the three-prime certificates modulo 29. -/
def o29_1866 : Panels.Entry := ⟨((3,-396,180),(180,165,360),(-396,72,165)),0,1,25⟩
/-- Rotation entry 1867 in the three-prime certificates modulo 29. -/
def o29_1867 : Panels.Entry := ⟨((-315,-300,0),(300,-315,0),(0,0,-435)),0,0,1⟩
/-- Rotation entry 1868 in the three-prime certificates modulo 29. -/
def o29_1868 : Panels.Entry := ⟨((-315,0,-300),(300,0,-315),(0,-435,0)),0,0,2⟩
/-- Rotation entry 1869 in the three-prime certificates modulo 29. -/
def o29_1869 : Panels.Entry := ⟨((-315,-180,-240),(180,165,-360),(240,-360,-45)),0,0,26⟩
/-- Rotation entry 1870 in the three-prime certificates modulo 29. -/
def o29_1870 : Panels.Entry := ⟨((-315,-240,-180),(180,-360,165),(240,-45,-360)),0,0,28⟩
/-- Rotation entry 1871 in the three-prime certificates modulo 29. -/
def o29_1871 : Panels.Entry := ⟨((-95,-290,-310),(110,290,-305),(-410,145,-10)),2,0,3⟩
/-- Rotation entry 1872 in the three-prime certificates modulo 29. -/
def o29_1872 : Panels.Entry := ⟨((-175,-190,-350),(310,175,-250),(-250,350,-65)),2,0,23⟩
/-- Rotation entry 1873 in the three-prime certificates modulo 29. -/
def o29_1873 : Panels.Entry := ⟨((-95,-310,-290),(110,-305,290),(-410,-10,145)),3,0,4⟩
/-- Rotation entry 1874 in the three-prime certificates modulo 29. -/
def o29_1874 : Panels.Entry := ⟨((-175,-350,-190),(310,-250,175),(-250,-65,350)),3,0,21⟩
/-- Rotation entry 1875 in the three-prime certificates modulo 29. -/
def o29_1875 : Panels.Entry := ⟨((-45,-360,-240),(24,-243,360),(-432,24,45)),0,1,5⟩
/-- Rotation entry 1876 in the three-prime certificates modulo 29. -/
def o29_1876 : Panels.Entry := ⟨((-45,-240,-360),(24,360,-243),(-432,45,24)),0,2,7⟩
/-- Rotation entry 1877 in the three-prime certificates modulo 29. -/
def o29_1877 : Panels.Entry := ⟨((-333,-240,-144),(144,45,-408),(240,-360,45)),0,2,25⟩
/-- Rotation entry 1878 in the three-prime certificates modulo 29. -/
def o29_1878 : Panels.Entry := ⟨((-261,0,348),(252,300,189),(240,-315,180)),0,3,7⟩
/-- Rotation entry 1879 in the three-prime certificates modulo 29. -/
def o29_1879 : Panels.Entry := ⟨((-45,-240,360),(-24,-360,-243),(-432,45,-24)),0,3,8⟩
/-- Rotation entry 1880 in the three-prime certificates modulo 29. -/
def o29_1880 : Panels.Entry := ⟨((-261,348,0),(252,189,300),(240,180,-315)),0,4,5⟩
/-- Rotation entry 1881 in the three-prime certificates modulo 29. -/
def o29_1881 : Panels.Entry := ⟨((-45,360,-240),(-24,-243,-360),(-432,-24,45)),0,4,11⟩
/-- Rotation entry 1882 in the three-prime certificates modulo 29. -/
def o29_1882 : Panels.Entry := ⟨((-305,-290,-110),(242,-319,170),(194,-58,-385)),1,1,3⟩
/-- Rotation entry 1883 in the three-prime certificates modulo 29. -/
def o29_1883 : Panels.Entry := ⟨((-385,170,110),(58,319,-290),(-194,-242,-305)),1,1,7⟩
/-- Rotation entry 1884 in the three-prime certificates modulo 29. -/
def o29_1884 : Panels.Entry := ⟨((-305,-110,-290),(242,170,-319),(194,-385,-58)),1,2,4⟩
/-- Rotation entry 1885 in the three-prime certificates modulo 29. -/
def o29_1885 : Panels.Entry := ⟨((-385,110,170),(58,-290,319),(-194,-305,-242)),1,2,5⟩
/-- Rotation entry 1886 in the three-prime certificates modulo 29. -/
def o29_1886 : Panels.Entry := ⟨((-239,-350,-98),(350,-190,-175),(-98,175,-386)),1,3,12⟩
/-- Rotation entry 1887 in the three-prime certificates modulo 29. -/
def o29_1887 : Panels.Entry := ⟨((-367,110,206),(-130,-415,-10),(194,-70,383)),1,3,14⟩
/-- Rotation entry 1888 in the three-prime certificates modulo 29. -/
def o29_1888 : Panels.Entry := ⟨((-385,-190,-70),(-14,175,-398),(202,-350,-161)),1,3,21⟩
/-- Rotation entry 1889 in the three-prime certificates modulo 29. -/
def o29_1889 : Panels.Entry := ⟨((-239,-98,-350),(350,-175,-190),(-98,-386,175)),1,4,10⟩
/-- Rotation entry 1890 in the three-prime certificates modulo 29. -/
def o29_1890 : Panels.Entry := ⟨((-367,206,110),(-130,-10,-415),(194,383,-70)),1,4,17⟩
/-- Rotation entry 1891 in the three-prime certificates modulo 29. -/
def o29_1891 : Panels.Entry := ⟨((-385,-70,-190),(-14,-398,175),(202,-161,-350)),1,4,23⟩
/-- Rotation entry 1892 in the three-prime certificates modulo 29. -/
def o29_1892 : Panels.Entry := ⟨((-383,-194,-70),(10,130,-415),(206,-367,-110)),2,1,25⟩
/-- Rotation entry 1893 in the three-prime certificates modulo 29. -/
def o29_1893 : Panels.Entry := ⟨((-383,-70,-194),(10,-415,130),(206,-110,-367)),3,2,22⟩
/-- Rotation entry 1894 in the three-prime certificates modulo 29. -/
def o29_1894 : Panels.Entry := ⟨((-145,290,-290),(406,58,-145),(-58,-319,-290)),2,1,0⟩
/-- Rotation entry 1895 in the three-prime certificates modulo 29. -/
def o29_1895 : Panels.Entry := ⟨((-145,-290,290),(406,-145,58),(-58,-290,-319)),3,2,0⟩
/-- Rotation entry 1896 in the three-prime certificates modulo 29. -/
def o29_1896 : Panels.Entry := ⟨((3,180,-396),(180,360,165),(-396,165,72)),0,2,22⟩
/-- Rotation entry 1897 in the three-prime certificates modulo 29. -/
def o29_1897 : Panels.Entry := ⟨((-175,-250,-310),(394,-158,-95),(-58,-319,290)),1,1,19⟩
/-- Rotation entry 1898 in the three-prime certificates modulo 29. -/
def o29_1898 : Panels.Entry := ⟨((-175,-310,-250),(394,-95,-158),(-58,290,-319)),1,2,16⟩
/-- Rotation entry 1899 in the three-prime certificates modulo 29. -/
def o29_1899 : Panels.Entry := ⟨((-145,-290,-290),(334,95,-262),(-238,310,-191)),4,3,24⟩
/-- Rotation entry 1900 in the three-prime certificates modulo 29. -/
def o29_1900 : Panels.Entry := ⟨((-145,-290,-290),(334,-262,95),(-238,-191,310)),4,4,27⟩
/-- Rotation entry 1901 in the three-prime certificates modulo 29. -/
def o29_1901 : Panels.Entry := ⟨((95,310,-290),(-158,-250,-319),(-394,175,58)),4,2,4⟩
/-- Rotation entry 1902 in the three-prime certificates modulo 29. -/
def o29_1902 : Panels.Entry := ⟨((-319,58,-290),(158,394,-95),(250,-175,-310)),4,1,5⟩
/-- Rotation entry 1903 in the three-prime certificates modulo 29. -/
def o29_1903 : Panels.Entry := ⟨((95,-290,310),(-158,-319,-250),(-394,58,175)),4,1,3⟩
/-- Rotation entry 1904 in the three-prime certificates modulo 29. -/
def o29_1904 : Panels.Entry := ⟨((-319,-290,58),(158,-95,394),(250,-310,-175)),4,2,7⟩
/-- Rotation entry 1905 in the three-prime certificates modulo 29. -/
def o29_1905 : Panels.Entry := ⟨((-3,396,-180),(396,-72,-165),(180,165,360)),0,1,25⟩
/-- Rotation entry 1906 in the three-prime certificates modulo 29. -/
def o29_1906 : Panels.Entry := ⟨((-315,0,-300),(240,-261,-252),(180,348,-189)),0,6,2⟩
/-- Rotation entry 1907 in the three-prime certificates modulo 29. -/
def o29_1907 : Panels.Entry := ⟨((-45,408,-144),(360,-45,-240),(-240,-144,-333)),0,6,20⟩
/-- Rotation entry 1908 in the three-prime certificates modulo 29. -/
def o29_1908 : Panels.Entry := ⟨((-271,290,-178),(-110,-290,-305),(322,145,-254)),1,2,2⟩
/-- Rotation entry 1909 in the three-prime certificates modulo 29. -/
def o29_1909 : Panels.Entry := ⟨((-385,-70,-190),(190,-266,-287),(-70,-337,266)),1,6,23⟩
/-- Rotation entry 1910 in the three-prime certificates modulo 29. -/
def o29_1910 : Panels.Entry := ⟨((-175,394,58),(310,95,290),(250,158,-319)),4,6,1⟩
/-- Rotation entry 1911 in the three-prime certificates modulo 29. -/
def o29_1911 : Panels.Entry := ⟨((-95,290,-310),(-410,-145,-10),(-110,290,305)),4,0,3⟩
/-- Rotation entry 1912 in the three-prime certificates modulo 29. -/
def o29_1912 : Panels.Entry := ⟨((-95,422,-46),(-110,-70,-415),(410,79,-122)),4,6,28⟩
/-- Rotation entry 1913 in the three-prime certificates modulo 29. -/
def o29_1913 : Panels.Entry := ⟨((-3,-180,396),(396,-165,-72),(180,360,165)),0,2,22⟩
/-- Rotation entry 1914 in the three-prime certificates modulo 29. -/
def o29_1914 : Panels.Entry := ⟨((-315,-300,0),(240,-252,-261),(180,-189,348)),0,5,1⟩
/-- Rotation entry 1915 in the three-prime certificates modulo 29. -/
def o29_1915 : Panels.Entry := ⟨((-45,-144,408),(360,-240,-45),(-240,-333,-144)),0,5,18⟩
/-- Rotation entry 1916 in the three-prime certificates modulo 29. -/
def o29_1916 : Panels.Entry := ⟨((-271,-178,290),(-110,-305,-290),(322,-254,145)),1,1,1⟩
/-- Rotation entry 1917 in the three-prime certificates modulo 29. -/
def o29_1917 : Panels.Entry := ⟨((-385,-190,-70),(190,-287,-266),(-70,266,-337)),1,5,21⟩
/-- Rotation entry 1918 in the three-prime certificates modulo 29. -/
def o29_1918 : Panels.Entry := ⟨((-175,58,394),(310,290,95),(250,-319,158)),4,5,2⟩
/-- Rotation entry 1919 in the three-prime certificates modulo 29. -/
def o29_1919 : Panels.Entry := ⟨((-95,-310,290),(-410,-10,-145),(-110,305,290)),4,0,4⟩
/-- Rotation entry 1920 in the three-prime certificates modulo 29. -/
def o29_1920 : Panels.Entry := ⟨((-95,-310,290),(110,-305,-290),(410,10,145)),4,0,4⟩
/-- Rotation entry 1921 in the three-prime certificates modulo 29. -/
def o29_1921 : Panels.Entry := ⟨((-95,-46,422),(-110,-415,-70),(410,-122,79)),4,5,26⟩
/-- Rotation entry 1922 in the three-prime certificates modulo 29. -/
def o29_1922 : Panels.Entry := ⟨((-415,-130,10),(-10,65,430),(-130,410,-65)),2,0,5⟩
/-- Rotation entry 1923 in the three-prime certificates modulo 29. -/
def o29_1923 : Panels.Entry := ⟨((-65,-350,-250),(350,-190,175),(-250,-175,310)),2,0,11⟩
/-- Rotation entry 1924 in the three-prime certificates modulo 29. -/
def o29_1924 : Panels.Entry := ⟨((-415,10,-130),(-10,430,65),(-130,-65,410)),3,0,7⟩
/-- Rotation entry 1925 in the three-prime certificates modulo 29. -/
def o29_1925 : Panels.Entry := ⟨((-65,-250,-350),(350,175,-190),(-250,310,-175)),3,0,8⟩
/-- Rotation entry 1926 in the three-prime certificates modulo 29. -/
def o29_1926 : Panels.Entry := ⟨((-189,-252,-300),(348,-261,0),(180,240,-315)),0,1,13⟩
/-- Rotation entry 1927 in the three-prime certificates modulo 29. -/
def o29_1927 : Panels.Entry := ⟨((-189,-300,-252),(348,0,-261),(180,-315,240)),0,2,15⟩
/-- Rotation entry 1928 in the three-prime certificates modulo 29. -/
def o29_1928 : Panels.Entry := ⟨((-381,-180,108),(-108,360,219),(-180,165,-360)),0,3,23⟩
/-- Rotation entry 1929 in the three-prime certificates modulo 29. -/
def o29_1929 : Panels.Entry := ⟨((-381,108,-180),(-108,219,360),(-180,-360,165)),0,4,21⟩
/-- Rotation entry 1930 in the three-prime certificates modulo 29. -/
def o29_1930 : Panels.Entry := ⟨((-165,-72,-396),(360,165,-180),(-180,396,3)),0,5,12⟩
/-- Rotation entry 1931 in the three-prime certificates modulo 29. -/
def o29_1931 : Panels.Entry := ⟨((-165,-396,-72),(360,-180,165),(-180,3,396)),0,6,10⟩
/-- Rotation entry 1932 in the three-prime certificates modulo 29. -/
def o29_1932 : Panels.Entry := ⟨((-257,-26,-350),(326,143,-250),(-130,410,65)),1,1,6⟩
/-- Rotation entry 1933 in the three-prime certificates modulo 29. -/
def o29_1933 : Panels.Entry := ⟨((-353,46,250),(10,430,-65),(-254,-47,-350)),1,1,9⟩
/-- Rotation entry 1934 in the three-prime certificates modulo 29. -/
def o29_1934 : Panels.Entry := ⟨((-353,250,46),(10,-65,430),(-254,-350,-47)),1,2,6⟩
/-- Rotation entry 1935 in the three-prime certificates modulo 29. -/
def o29_1935 : Panels.Entry := ⟨((-257,-350,-26),(326,-250,143),(-130,65,410)),1,2,9⟩
/-- Rotation entry 1936 in the three-prime certificates modulo 29. -/
def o29_1936 : Panels.Entry := ⟨((-415,86,98),(130,298,289),(10,-305,310)),1,5,25⟩
/-- Rotation entry 1937 in the three-prime certificates modulo 29. -/
def o29_1937 : Panels.Entry := ⟨((-415,98,86),(130,289,298),(10,310,-305)),1,6,22⟩
/-- Rotation entry 1938 in the three-prime certificates modulo 29. -/
def o29_1938 : Panels.Entry := ⟨((-431,10,-58),(-10,410,145),(-58,-145,406)),2,2,4⟩
/-- Rotation entry 1939 in the three-prime certificates modulo 29. -/
def o29_1939 : Panels.Entry := ⟨((-367,110,-206),(130,415,-10),(194,-70,-383)),2,2,13⟩
/-- Rotation entry 1940 in the three-prime certificates modulo 29. -/
def o29_1940 : Panels.Entry := ⟨((-65,-410,-130),(266,65,-338),(-338,130,-241)),2,3,25⟩
/-- Rotation entry 1941 in the three-prime certificates modulo 29. -/
def o29_1941 : Panels.Entry := ⟨((-383,70,194),(-10,-415,130),(-206,-110,-367)),2,3,27⟩
/-- Rotation entry 1942 in the three-prime certificates modulo 29. -/
def o29_1942 : Panels.Entry := ⟨((-319,-250,-158),(290,-310,-95),(-58,-175,394)),2,3,29⟩
/-- Rotation entry 1943 in the three-prime certificates modulo 29. -/
def o29_1943 : Panels.Entry := ⟨((-289,-298,130),(310,-305,-10),(-98,-86,-415)),2,4,12⟩
/-- Rotation entry 1944 in the three-prime certificates modulo 29. -/
def o29_1944 : Panels.Entry := ⟨((-143,-326,-250),(-26,-257,350),(-410,130,65)),2,4,13⟩
/-- Rotation entry 1945 in the three-prime certificates modulo 29. -/
def o29_1945 : Panels.Entry := ⟨((-385,-70,190),(202,-161,350),(-14,-398,-175)),2,4,24⟩
/-- Rotation entry 1946 in the three-prime certificates modulo 29. -/
def o29_1946 : Panels.Entry := ⟨((-175,-394,58),(250,-158,-319),(-310,95,-290)),2,5,4⟩
/-- Rotation entry 1947 in the three-prime certificates modulo 29. -/
def o29_1947 : Panels.Entry := ⟨((-385,110,-170),(-110,193,374),(-170,-374,143)),2,5,6⟩
/-- Rotation entry 1948 in the three-prime certificates modulo 29. -/
def o29_1948 : Panels.Entry := ⟨((-175,98,-386),(190,-350,-175),(-350,-239,98)),2,5,20⟩
/-- Rotation entry 1949 in the three-prime certificates modulo 29. -/
def o29_1949 : Panels.Entry := ⟨((-305,-254,-178),(110,-322,271),(290,-145,-290)),2,6,7⟩
/-- Rotation entry 1950 in the three-prime certificates modulo 29. -/
def o29_1950 : Panels.Entry := ⟨((-431,-58,10),(-10,145,410),(-58,406,-145)),3,1,3⟩
/-- Rotation entry 1951 in the three-prime certificates modulo 29. -/
def o29_1951 : Panels.Entry := ⟨((-367,-206,110),(130,-10,415),(194,-383,-70)),3,1,15⟩
/-- Rotation entry 1952 in the three-prime certificates modulo 29. -/
def o29_1952 : Panels.Entry := ⟨((-289,130,-298),(310,-10,-305),(-98,-415,-86)),3,3,10⟩
/-- Rotation entry 1953 in the three-prime certificates modulo 29. -/
def o29_1953 : Panels.Entry := ⟨((-143,-250,-326),(-26,350,-257),(-410,65,130)),3,3,15⟩
/-- Rotation entry 1954 in the three-prime certificates modulo 29. -/
def o29_1954 : Panels.Entry := ⟨((-385,190,-70),(202,350,-161),(-14,-175,-398)),3,3,27⟩
/-- Rotation entry 1955 in the three-prime certificates modulo 29. -/
def o29_1955 : Panels.Entry := ⟨((-65,-130,-410),(266,-338,65),(-338,-241,130)),3,4,22⟩
/-- Rotation entry 1956 in the three-prime certificates modulo 29. -/
def o29_1956 : Panels.Entry := ⟨((-383,194,70),(-10,130,-415),(-206,-367,-110)),3,4,24⟩
/-- Rotation entry 1957 in the three-prime certificates modulo 29. -/
def o29_1957 : Panels.Entry := ⟨((-319,-158,-250),(290,-95,-310),(-58,394,-175)),3,4,30⟩
/-- Rotation entry 1958 in the three-prime certificates modulo 29. -/
def o29_1958 : Panels.Entry := ⟨((-305,-178,-254),(110,271,-322),(290,-290,-145)),3,5,5⟩
/-- Rotation entry 1959 in the three-prime certificates modulo 29. -/
def o29_1959 : Panels.Entry := ⟨((-175,58,-394),(250,-319,-158),(-310,-290,95)),3,6,3⟩
/-- Rotation entry 1960 in the three-prime certificates modulo 29. -/
def o29_1960 : Panels.Entry := ⟨((-385,-170,110),(-110,374,193),(-170,143,-374)),3,6,9⟩
/-- Rotation entry 1961 in the three-prime certificates modulo 29. -/
def o29_1961 : Panels.Entry := ⟨((-175,-386,98),(190,-175,-350),(-350,98,-239)),3,6,18⟩
/-- Rotation entry 1962 in the three-prime certificates modulo 29. -/
def o29_1962 : Panels.Entry := ⟨((-65,-142,-406),(-10,-410,145),(-430,31,58)),4,5,1⟩
/-- Rotation entry 1963 in the three-prime certificates modulo 29. -/
def o29_1963 : Panels.Entry := ⟨((-65,-406,-142),(-10,145,-410),(-430,58,31)),4,6,2⟩
/-- Rotation entry 1964 in the three-prime certificates modulo 29. -/
def o29_1964 : Panels.Entry := ⟨((-145,-406,58),(290,-58,319),(-290,145,290)),2,6,0⟩
/-- Rotation entry 1965 in the three-prime certificates modulo 29. -/
def o29_1965 : Panels.Entry := ⟨((-145,58,-406),(290,319,-58),(-290,290,145)),3,5,0⟩
/-- Rotation entry 1966 in the three-prime certificates modulo 29. -/
def o29_1966 : Panels.Entry := ⟨((-165,-180,-360),(-180,-315,240),(-360,240,45)),0,0,18⟩
/-- Rotation entry 1967 in the three-prime certificates modulo 29. -/
def o29_1967 : Panels.Entry := ⟨((-165,-360,-180),(-180,240,-315),(-360,45,240)),0,0,20⟩
/-- Rotation entry 1968 in the three-prime certificates modulo 29. -/
def o29_1968 : Panels.Entry := ⟨((-261,252,240),(0,-300,315),(-348,-189,-180)),0,1,29⟩
/-- Rotation entry 1969 in the three-prime certificates modulo 29. -/
def o29_1969 : Panels.Entry := ⟨((-261,240,252),(0,315,-300),(-348,-180,-189)),0,2,30⟩
/-- Rotation entry 1970 in the three-prime certificates modulo 29. -/
def o29_1970 : Panels.Entry := ⟨((-161,-350,-202),(70,190,-385),(-398,175,14)),2,3,14⟩
/-- Rotation entry 1971 in the three-prime certificates modulo 29. -/
def o29_1971 : Panels.Entry := ⟨((-161,-202,-350),(70,-385,190),(-398,14,175)),3,4,17⟩
/-- Rotation entry 1972 in the three-prime certificates modulo 29. -/
def o29_1972 : Panels.Entry := ⟨((-415,-130,-10),(-10,65,-430),(130,-410,-65)),1,0,6⟩
/-- Rotation entry 1973 in the three-prime certificates modulo 29. -/
def o29_1973 : Panels.Entry := ⟨((-145,410,-10),(290,110,305),(-290,-95,310)),1,0,29⟩
/-- Rotation entry 1974 in the three-prime certificates modulo 29. -/
def o29_1974 : Panels.Entry := ⟨((-145,-10,410),(290,305,110),(-290,310,-95)),1,0,30⟩
/-- Rotation entry 1975 in the three-prime certificates modulo 29. -/
def o29_1975 : Panels.Entry := ⟨((-165,360,-180),(360,219,108),(180,-108,-381)),0,6,14⟩
/-- Rotation entry 1976 in the three-prime certificates modulo 29. -/
def o29_1976 : Panels.Entry := ⟨((-165,-180,360),(360,108,219),(180,-381,-108)),0,5,17⟩
/-- Rotation entry 1977 in the three-prime certificates modulo 29. -/
def o29_1977 : Panels.Entry := ⟨((-65,250,-350),(-350,175,190),(-250,-310,-175)),1,0,10⟩
/-- Rotation entry 1978 in the three-prime certificates modulo 29. -/
def o29_1978 : Panels.Entry := ⟨((-65,-350,250),(-350,190,175),(-250,-175,-310)),1,0,12⟩
/-- Rotation entry 1979 in the three-prime certificates modulo 29. -/
def o29_1979 : Panels.Entry := ⟨((-305,310,-10),(166,175,362),(262,250,-241)),2,3,19⟩
/-- Rotation entry 1980 in the three-prime certificates modulo 29. -/
def o29_1980 : Panels.Entry := ⟨((-305,-10,310),(166,362,175),(262,-241,250)),3,4,16⟩
/-- Rotation entry 1981 in the three-prime certificates modulo 29. -/
def o29_1981 : Panels.Entry := ⟨((-415,-110,-70),(-110,170,385),(-70,385,-190)),3,0,17⟩
/-- Rotation entry 1982 in the three-prime certificates modulo 29. -/
def o29_1982 : Panels.Entry := ⟨((-145,-10,410),(58,-431,10),(-406,-58,-145)),1,1,30⟩
/-- Rotation entry 1983 in the three-prime certificates modulo 29. -/
def o29_1983 : Panels.Entry := ⟨((-145,410,-10),(58,10,-431),(-406,-145,-58)),1,2,29⟩
/-- Rotation entry 1984 in the three-prime certificates modulo 29. -/
def o29_1984 : Panels.Entry := ⟨((-145,238,-334),(290,310,95),(290,-191,-262)),3,6,29⟩
/-- Rotation entry 1985 in the three-prime certificates modulo 29. -/
def o29_1985 : Panels.Entry := ⟨((-415,-70,-110),(-110,385,170),(-70,-190,385)),2,0,14⟩
/-- Rotation entry 1986 in the three-prime certificates modulo 29. -/
def o29_1986 : Panels.Entry := ⟨((-145,-334,238),(290,95,310),(290,-262,-191)),2,5,30⟩
/-- Rotation entry 1987 in the three-prime certificates modulo 29. -/
def o29_1987 : Panels.Entry := ⟨((-315,240,-180),(-240,-45,360),(-180,-360,-165)),0,0,22⟩
/-- Rotation entry 1988 in the three-prime certificates modulo 29. -/
def o29_1988 : Panels.Entry := ⟨((-315,-180,240),(-240,360,-45),(-180,-165,-360)),0,0,25⟩
/-- Rotation entry 1989 in the three-prime certificates modulo 29. -/
def o29_1989 : Panels.Entry := ⟨((145,-410,-10),(290,110,-305),(-290,-95,-310)),2,0,30⟩
/-- Rotation entry 1990 in the three-prime certificates modulo 29. -/
def o29_1990 : Panels.Entry := ⟨((145,-10,-410),(290,-305,110),(-290,-310,-95)),3,0,29⟩
/-- Rotation entry 1991 in the three-prime certificates modulo 29. -/
def o29_1991 : Panels.Entry := ⟨((271,-110,-322),(178,-305,254),(-290,-290,-145)),2,2,19⟩
/-- Rotation entry 1992 in the three-prime certificates modulo 29. -/
def o29_1992 : Panels.Entry := ⟨((271,-322,-110),(178,254,-305),(-290,-145,-290)),3,1,16⟩
/-- Rotation entry 1993 in the three-prime certificates modulo 29. -/
def o29_1993 : Panels.Entry := ⟨((-261,-348,0),(-348,261,0),(0,0,435)),0,1,0⟩
/-- Rotation entry 1994 in the three-prime certificates modulo 29. -/
def o29_1994 : Panels.Entry := ⟨((-261,0,-348),(-348,0,261),(0,435,0)),0,2,0⟩
/-- Rotation entry 1995 in the three-prime certificates modulo 29. -/
def o29_1995 : Panels.Entry := ⟨((-175,310,-250),(350,250,65),(190,-175,-350)),3,0,18⟩
/-- Rotation entry 1996 in the three-prime certificates modulo 29. -/
def o29_1996 : Panels.Entry := ⟨((-315,300,0),(180,189,348),(-240,-252,261)),0,6,4⟩
/-- Rotation entry 1997 in the three-prime certificates modulo 29. -/
def o29_1997 : Panels.Entry := ⟨((-175,350,-190),(98,239,350),(-386,-98,175)),1,1,27⟩
/-- Rotation entry 1998 in the three-prime certificates modulo 29. -/
def o29_1998 : Panels.Entry := ⟨((79,-122,-410),(422,-46,95),(70,415,-110)),1,4,5⟩
/-- Rotation entry 1999 in the three-prime certificates modulo 29. -/
def o29_1999 : Panels.Entry := ⟨((-145,-10,-410),(58,430,-31),(406,-65,-142)),2,2,29⟩
/-- Rotation entry 2000 in the three-prime certificates modulo 29. -/
def o29_2000 : Panels.Entry := ⟨((-319,170,-242),(58,385,194),(290,110,-305)),2,2,30⟩
/-- Rotation entry 2001 in the three-prime certificates modulo 29. -/
def o29_2001 : Panels.Entry := ⟨((-289,-98,-310),(130,-415,10),(-298,-86,305)),3,4,20⟩
/-- Rotation entry 2002 in the three-prime certificates modulo 29. -/
def o29_2002 : Panels.Entry := ⟨((-145,-410,-10),(58,-31,430),(406,-142,-65)),3,1,30⟩
/-- Rotation entry 2003 in the three-prime certificates modulo 29. -/
def o29_2003 : Panels.Entry := ⟨((-289,-310,-98),(130,10,-415),(-298,305,-86)),2,3,18⟩
/-- Rotation entry 2004 in the three-prime certificates modulo 29. -/
def o29_2004 : Panels.Entry := ⟨((-175,-250,310),(350,65,250),(190,-350,-175)),2,0,20⟩
/-- Rotation entry 2005 in the three-prime certificates modulo 29. -/
def o29_2005 : Panels.Entry := ⟨((-315,0,300),(180,348,189),(-240,261,-252)),0,5,3⟩
/-- Rotation entry 2006 in the three-prime certificates modulo 29. -/
def o29_2006 : Panels.Entry := ⟨((-175,-190,350),(98,350,239),(-386,175,-98)),1,2,24⟩
/-- Rotation entry 2007 in the three-prime certificates modulo 29. -/
def o29_2007 : Panels.Entry := ⟨((79,-410,-122),(422,95,-46),(70,-110,415)),1,3,7⟩
/-- Rotation entry 2008 in the three-prime certificates modulo 29. -/
def o29_2008 : Panels.Entry := ⟨((-319,-242,170),(58,194,385),(290,-305,110)),3,1,29⟩
/-- Rotation entry 2009 in the three-prime certificates modulo 29. -/
def o29_2009 : Panels.Entry := ⟨((-65,130,-410),(10,415,130),(-430,-10,65)),1,0,28⟩
/-- Rotation entry 2010 in the three-prime certificates modulo 29. -/
def o29_2010 : Panels.Entry := ⟨((-189,-180,-348),(252,240,-261),(-300,315,0)),0,3,1⟩
/-- Rotation entry 2011 in the three-prime certificates modulo 29. -/
def o29_2011 : Panels.Entry := ⟨((-261,240,-252),(348,180,-189),(0,315,300)),0,3,29⟩
/-- Rotation entry 2012 in the three-prime certificates modulo 29. -/
def o29_2012 : Panels.Entry := ⟨((-429,72,0),(0,0,435),(-72,-429,0)),0,4,1⟩
/-- Rotation entry 2013 in the three-prime certificates modulo 29. -/
def o29_2013 : Panels.Entry := ⟨((-353,10,-254),(250,-65,-350),(-46,-430,47)),1,2,27⟩
/-- Rotation entry 2014 in the three-prime certificates modulo 29. -/
def o29_2014 : Panels.Entry := ⟨((-431,10,58),(10,-410,145),(58,145,406)),1,3,4⟩
/-- Rotation entry 2015 in the three-prime certificates modulo 29. -/
def o29_2015 : Panels.Entry := ⟨((-337,-70,266),(70,385,190),(-266,190,-287)),1,3,15⟩
/-- Rotation entry 2016 in the three-prime certificates modulo 29. -/
def o29_2016 : Panels.Entry := ⟨((-65,430,10),(250,46,-353),(-350,-47,-254)),1,6,17⟩
/-- Rotation entry 2017 in the three-prime certificates modulo 29. -/
def o29_2017 : Panels.Entry := ⟨((-191,310,-238),(290,290,145),(262,-95,-334)),2,2,12⟩
/-- Rotation entry 2018 in the three-prime certificates modulo 29. -/
def o29_2018 : Panels.Entry := ⟨((-415,110,70),(46,-95,422),(-122,-410,-79)),2,3,16⟩
/-- Rotation entry 2019 in the three-prime certificates modulo 29. -/
def o29_2019 : Panels.Entry := ⟨((-383,-206,-10),(-70,110,415),(-194,367,-130)),2,4,8⟩
/-- Rotation entry 2020 in the three-prime certificates modulo 29. -/
def o29_2020 : Panels.Entry := ⟨((-175,-166,-362),(-250,-262,241),(-310,305,10)),2,6,12⟩
/-- Rotation entry 2021 in the three-prime certificates modulo 29. -/
def o29_2021 : Panels.Entry := ⟨((-367,130,194),(-110,-415,70),(-206,-10,-383)),3,2,25⟩
/-- Rotation entry 2022 in the three-prime certificates modulo 29. -/
def o29_2022 : Panels.Entry := ⟨((-143,374,-170),(374,193,110),(170,-110,-385)),3,4,25⟩
/-- Rotation entry 2023 in the three-prime certificates modulo 29. -/
def o29_2023 : Panels.Entry := ⟨((-305,-262,166),(-10,241,362),(-310,250,-175)),3,6,21⟩
/-- Rotation entry 2024 in the three-prime certificates modulo 29. -/
def o29_2024 : Panels.Entry := ⟨((-271,322,-110),(178,254,305),(290,145,-290)),4,1,15⟩
/-- Rotation entry 2025 in the three-prime certificates modulo 29. -/
def o29_2025 : Panels.Entry := ⟨((49,110,-418),(110,-410,-95),(-418,-95,-74)),4,2,15⟩
/-- Rotation entry 2026 in the three-prime certificates modulo 29. -/
def o29_2026 : Panels.Entry := ⟨((-241,250,262),(10,-310,305),(-362,-175,-166)),4,2,27⟩
/-- Rotation entry 2027 in the three-prime certificates modulo 29. -/
def o29_2027 : Panels.Entry := ⟨((-161,350,-202),(398,175,-14),(-70,190,385)),4,3,20⟩
/-- Rotation entry 2028 in the three-prime certificates modulo 29. -/
def o29_2028 : Panels.Entry := ⟨((-95,290,-310),(110,-290,-305),(410,145,10)),4,0,3⟩
/-- Rotation entry 2029 in the three-prime certificates modulo 29. -/
def o29_2029 : Panels.Entry := ⟨((-305,-10,-310),(-290,-145,290),(-110,410,95)),4,0,15⟩
/-- Rotation entry 2030 in the three-prime certificates modulo 29. -/
def o29_2030 : Panels.Entry := ⟨((-243,24,-360),(24,-432,-45),(360,45,-240)),0,4,14⟩
/-- Rotation entry 2031 in the three-prime certificates modulo 29. -/
def o29_2031 : Panels.Entry := ⟨((45,432,24),(240,-45,360),(-360,24,243)),0,6,27⟩
/-- Rotation entry 2032 in the three-prime certificates modulo 29. -/
def o29_2032 : Panels.Entry := ⟨((191,290,-262),(238,145,334),(-310,290,95)),1,2,3⟩
/-- Rotation entry 2033 in the three-prime certificates modulo 29. -/
def o29_2033 : Panels.Entry := ⟨((-319,290,-58),(-170,-110,385),(242,305,194)),1,3,23⟩
/-- Rotation entry 2034 in the three-prime certificates modulo 29. -/
def o29_2034 : Panels.Entry := ⟨((-161,-70,-398),(-350,-190,175),(-202,385,14)),3,2,6⟩
/-- Rotation entry 2035 in the three-prime certificates modulo 29. -/
def o29_2035 : Panels.Entry := ⟨((-95,410,-110),(422,79,-70),(46,122,415)),3,4,10⟩
/-- Rotation entry 2036 in the three-prime certificates modulo 29. -/
def o29_2036 : Panels.Entry := ⟨((65,430,-10),(142,-31,-410),(-406,58,-145)),3,4,15⟩
/-- Rotation entry 2037 in the three-prime certificates modulo 29. -/
def o29_2037 : Panels.Entry := ⟨((95,334,-262),(290,145,290),(-310,238,191)),3,6,16⟩
/-- Rotation entry 2038 in the three-prime certificates modulo 29. -/
def o29_2038 : Panels.Entry := ⟨((-367,130,-194),(-110,-415,-70),(206,10,-383)),4,3,26⟩
/-- Rotation entry 2039 in the three-prime certificates modulo 29. -/
def o29_2039 : Panels.Entry := ⟨((-161,398,-70),(202,14,-385),(350,175,190)),4,4,7⟩
/-- Rotation entry 2040 in the three-prime certificates modulo 29. -/
def o29_2040 : Panels.Entry := ⟨((95,410,110),(-310,-10,305),(-290,145,-290)),1,0,8⟩
/-- Rotation entry 2041 in the three-prime certificates modulo 29. -/
def o29_2041 : Panels.Entry := ⟨((45,240,-360),(240,-315,-180),(360,180,165)),0,0,8⟩
/-- Rotation entry 2042 in the three-prime certificates modulo 29. -/
def o29_2042 : Panels.Entry := ⟨((-319,58,-290),(-290,-145,290),(58,-406,-145)),4,1,0⟩
/-- Rotation entry 2043 in the three-prime certificates modulo 29. -/
def o29_2043 : Panels.Entry := ⟨((145,-58,-406),(290,319,58),(-290,290,-145)),4,6,0⟩
/-- Rotation entry 2044 in the three-prime certificates modulo 29. -/
def o29_2044 : Panels.Entry := ⟨((-65,10,-430),(410,-130,-65),(-130,-415,10)),2,0,13⟩
/-- Rotation entry 2045 in the three-prime certificates modulo 29. -/
def o29_2045 : Panels.Entry := ⟨((65,130,-410),(-10,415,130),(-430,10,-65)),4,0,21⟩
/-- Rotation entry 2046 in the three-prime certificates modulo 29. -/
def o29_2046 : Panels.Entry := ⟨((65,410,-130),(266,65,338),(338,-130,-241)),1,2,26⟩
/-- Rotation entry 2047 in the three-prime certificates modulo 29. -/
def o29_2047 : Panels.Entry := ⟨((-305,-290,-110),(-254,145,322),(-178,290,-271)),1,3,3⟩
/-- Rotation entry 2048 in the three-prime certificates modulo 29. -/
def o29_2048 : Panels.Entry := ⟨((-305,-242,-194),(290,-319,-58),(-110,-170,385)),1,6,15⟩
/-- Rotation entry 2049 in the three-prime certificates modulo 29. -/
def o29_2049 : Panels.Entry := ⟨((-239,-350,98),(-98,175,386),(-350,190,-175)),2,2,11⟩
/-- Rotation entry 2050 in the three-prime certificates modulo 29. -/
def o29_2050 : Panels.Entry := ⟨((-415,-46,-122),(110,95,-410),(70,-422,-79)),2,6,19⟩
/-- Rotation entry 2051 in the three-prime certificates modulo 29. -/
def o29_2051 : Panels.Entry := ⟨((145,290,-290),(-254,-178,-305),(-322,271,110)),3,4,23⟩
/-- Rotation entry 2052 in the three-prime certificates modulo 29. -/
def o29_2052 : Panels.Entry := ⟨((175,350,-190),(-98,239,350),(-386,98,-175)),4,4,22⟩
/-- Rotation entry 2053 in the three-prime certificates modulo 29. -/
def o29_2053 : Panels.Entry := ⟨((-189,180,-348),(-300,-315,0),(252,-240,-261)),0,3,4⟩
/-- Rotation entry 2054 in the three-prime certificates modulo 29. -/
def o29_2054 : Panels.Entry := ⟨((95,-110,-410),(46,-415,122),(-422,-70,-79)),4,3,6⟩
/-- Rotation entry 2055 in the three-prime certificates modulo 29. -/
def o29_2055 : Panels.Entry := ⟨((175,310,250),(362,-10,-241),(-166,305,-262)),1,3,16⟩
/-- Rotation entry 2056 in the three-prime certificates modulo 29. -/
def o29_2056 : Panels.Entry := ⟨((-51,0,-432),(432,0,-51),(0,-435,0)),0,3,3⟩
/-- Rotation entry 2057 in the three-prime certificates modulo 29. -/
def o29_2057 : Panels.Entry := ⟨((-315,180,-240),(84,387,180),(288,84,-315)),0,1,24⟩
/-- Rotation entry 2058 in the three-prime certificates modulo 29. -/
def o29_2058 : Panels.Entry := ⟨((65,410,-130),(-250,143,326),(-350,-26,-257)),1,6,26⟩
/-- Rotation entry 2059 in the three-prime certificates modulo 29. -/
def o29_2059 : Panels.Entry := ⟨((-175,166,362),(250,-262,241),(310,305,10)),3,6,5⟩
/-- Rotation entry 2060 in the three-prime certificates modulo 29. -/
def o29_2060 : Panels.Entry := ⟨((-95,-262,-334),(-310,-191,238),(-290,290,-145)),4,6,13⟩
/-- Rotation entry 2061 in the three-prime certificates modulo 29. -/
def o29_2061 : Panels.Entry := ⟨((191,310,238),(262,95,-334),(-290,290,-145)),4,2,6⟩
/-- Rotation entry 2062 in the three-prime certificates modulo 29. -/
def o29_2062 : Panels.Entry := ⟨((-65,-130,-410),(430,-10,-65),(-10,415,-130)),3,0,22⟩
/-- Rotation entry 2063 in the three-prime certificates modulo 29. -/
def o29_2063 : Panels.Entry := ⟨((-261,0,-348),(-240,-315,180),(252,-300,-189)),0,2,10⟩
/-- Rotation entry 2064 in the three-prime certificates modulo 29. -/
def o29_2064 : Panels.Entry := ⟨((219,108,-360),(108,381,180),(-360,180,-165)),0,4,10⟩
/-- Rotation entry 2065 in the three-prime certificates modulo 29. -/
def o29_2065 : Panels.Entry := ⟨((-143,-170,-374),(-374,-110,193),(-170,385,-110)),1,2,21⟩
/-- Rotation entry 2066 in the three-prime certificates modulo 29. -/
def o29_2066 : Panels.Entry := ⟨((-353,254,10),(-250,-350,65),(-46,-47,-430)),3,4,26⟩
/-- Rotation entry 2067 in the three-prime certificates modulo 29. -/
def o29_2067 : Panels.Entry := ⟨((-145,238,-334),(290,-191,-262),(290,310,95)),3,6,29⟩
/-- Rotation entry 2068 in the three-prime certificates modulo 29. -/
def o29_2068 : Panels.Entry := ⟨((175,250,-310),(166,262,305),(-362,241,-10)),2,4,20⟩
/-- Rotation entry 2069 in the three-prime certificates modulo 29. -/
def o29_2069 : Panels.Entry := ⟨((47,254,-350),(430,10,65),(-46,353,250)),2,4,27⟩
/-- Rotation entry 2070 in the three-prime certificates modulo 29. -/
def o29_2070 : Panels.Entry := ⟨((145,290,-290),(406,-145,58),(-58,-290,-319)),3,2,0⟩
/-- Rotation entry 2071 in the three-prime certificates modulo 29. -/
def o29_2071 : Panels.Entry := ⟨((-47,46,-430),(254,353,10),(350,-250,-65)),2,4,15⟩
/-- Rotation entry 2072 in the three-prime certificates modulo 29. -/
def o29_2072 : Panels.Entry := ⟨((-333,-240,-144),(-144,-45,408),(240,-360,45)),0,2,25⟩
/-- Rotation entry 2073 in the three-prime certificates modulo 29. -/
def o29_2073 : Panels.Entry := ⟨((-319,242,170),(-58,194,-385),(-290,-305,-110)),1,4,30⟩
/-- Rotation entry 2074 in the three-prime certificates modulo 29. -/
def o29_2074 : Panels.Entry := ⟨((-145,10,-410),(-290,-310,95),(-290,305,110)),4,0,30⟩
/-- Rotation entry 2075 in the three-prime certificates modulo 29. -/
def o29_2075 : Panels.Entry := ⟨((-333,144,-240),(-240,45,360),(-144,-408,-45)),0,4,28⟩
/-- Rotation entry 2076 in the three-prime certificates modulo 29. -/
def o29_2076 : Panels.Entry := ⟨((-353,-254,10),(250,-350,-65),(-46,47,-430)),1,1,24⟩
/-- Rotation entry 2077 in the three-prime certificates modulo 29. -/
def o29_2077 : Panels.Entry := ⟨((-145,410,10),(406,145,-58),(58,10,431)),2,3,30⟩
/-- Rotation entry 2078 in the three-prime certificates modulo 29. -/
def o29_2078 : Panels.Entry := ⟨((-65,266,-338),(130,338,241),(410,-65,-130)),3,6,15⟩
/-- Rotation entry 2079 in the three-prime certificates modulo 29. -/
def o29_2079 : Panels.Entry := ⟨((-435,0,0),(0,-51,-432),(0,432,-51)),0,6,30⟩
/-- Rotation entry 2080 in the three-prime certificates modulo 29. -/
def o29_2080 : Panels.Entry := ⟨((175,190,-350),(310,175,250),(250,-350,-65)),1,0,24⟩
/-- Rotation entry 2081 in the three-prime certificates modulo 29. -/
def o29_2081 : Panels.Entry := ⟨((-145,10,410),(-58,-431,-10),(-406,58,-145)),3,4,29⟩
/-- Rotation entry 2082 in the three-prime certificates modulo 29. -/
def o29_2082 : Panels.Entry := ⟨((-305,10,-310),(-110,-410,95),(290,-145,-290)),2,0,17⟩
/-- Rotation entry 2083 in the three-prime certificates modulo 29. -/
def o29_2083 : Panels.Entry := ⟨((-289,98,-310),(-130,-415,-10),(298,-86,-305)),1,1,14⟩
/-- Rotation entry 2084 in the three-prime certificates modulo 29. -/
def o29_2084 : Panels.Entry := ⟨((-145,290,290),(-322,-271,110),(-254,178,-305)),1,1,25⟩
/-- Rotation entry 2085 in the three-prime certificates modulo 29. -/
def o29_2085 : Panels.Entry := ⟨((-165,-360,180),(180,108,381),(-360,219,108)),0,6,19⟩
/-- Rotation entry 2086 in the three-prime certificates modulo 29. -/
def o29_2086 : Panels.Entry := ⟨((-243,360,24),(-24,-45,432),(360,240,45)),0,3,15⟩
/-- Rotation entry 2087 in the three-prime certificates modulo 29. -/
def o29_2087 : Panels.Entry := ⟨((-383,206,-10),(70,110,-415),(194,367,130)),4,1,10⟩
/-- Rotation entry 2088 in the three-prime certificates modulo 29. -/
def o29_2088 : Panels.Entry := ⟨((-175,-310,250),(-166,305,262),(-362,10,-241)),2,2,15⟩
/-- Rotation entry 2089 in the three-prime certificates modulo 29. -/
def o29_2089 : Panels.Entry := ⟨((-385,202,14),(70,161,-398),(190,350,175)),3,6,13⟩
/-- Rotation entry 2090 in the three-prime certificates modulo 29. -/
def o29_2090 : Panels.Entry := ⟨((95,-110,-410),(74,418,-95),(-418,49,-110)),4,4,6⟩
/-- Rotation entry 2091 in the three-prime certificates modulo 29. -/
def o29_2091 : Panels.Entry := ⟨((-219,-360,-108),(360,-165,-180),(108,-180,381)),0,3,6⟩
/-- Rotation entry 2092 in the three-prime certificates modulo 29. -/
def o29_2092 : Panels.Entry := ⟨((-65,-410,130),(10,130,415),(-430,65,-10)),1,0,26⟩
/-- Rotation entry 2093 in the three-prime certificates modulo 29. -/
def o29_2093 : Panels.Entry := ⟨((-429,0,72),(0,435,0),(-72,0,-429)),0,3,2⟩
/-- Rotation entry 2094 in the three-prime certificates modulo 29. -/
def o29_2094 : Panels.Entry := ⟨((-189,-348,-180),(252,-261,240),(-300,0,315)),0,4,2⟩
/-- Rotation entry 2095 in the three-prime certificates modulo 29. -/
def o29_2095 : Panels.Entry := ⟨((-261,-252,240),(348,-189,180),(0,300,315)),0,4,30⟩
/-- Rotation entry 2096 in the three-prime certificates modulo 29. -/
def o29_2096 : Panels.Entry := ⟨((-431,58,10),(10,145,-410),(58,406,145)),1,4,3⟩
/-- Rotation entry 2097 in the three-prime certificates modulo 29. -/
def o29_2097 : Panels.Entry := ⟨((-337,266,-70),(70,190,385),(-266,-287,190)),1,4,13⟩
/-- Rotation entry 2098 in the three-prime certificates modulo 29. -/
def o29_2098 : Panels.Entry := ⟨((-65,10,430),(250,-353,46),(-350,-254,-47)),1,5,14⟩
/-- Rotation entry 2099 in the three-prime certificates modulo 29. -/
def o29_2099 : Panels.Entry := ⟨((-367,194,130),(-110,70,-415),(-206,-383,-10)),2,1,22⟩
/-- Rotation entry 2100 in the three-prime certificates modulo 29. -/
def o29_2100 : Panels.Entry := ⟨((-143,-170,374),(374,110,193),(-170,385,110)),2,3,22⟩
/-- Rotation entry 2101 in the three-prime certificates modulo 29. -/
def o29_2101 : Panels.Entry := ⟨((-305,166,-262),(-10,362,241),(-310,-175,250)),2,5,23⟩
/-- Rotation entry 2102 in the three-prime certificates modulo 29. -/
def o29_2102 : Panels.Entry := ⟨((-191,-238,310),(290,145,290),(262,-334,-95)),3,1,10⟩
/-- Rotation entry 2103 in the three-prime certificates modulo 29. -/
def o29_2103 : Panels.Entry := ⟨((-383,-10,-206),(-70,415,110),(-194,-130,367)),3,3,11⟩
/-- Rotation entry 2104 in the three-prime certificates modulo 29. -/
def o29_2104 : Panels.Entry := ⟨((-415,70,110),(46,422,-95),(-122,-79,-410)),3,4,19⟩
/-- Rotation entry 2105 in the three-prime certificates modulo 29. -/
def o29_2105 : Panels.Entry := ⟨((-175,-362,-166),(-250,241,-262),(-310,10,305)),3,5,10⟩
/-- Rotation entry 2106 in the three-prime certificates modulo 29. -/
def o29_2106 : Panels.Entry := ⟨((49,-418,110),(110,-95,-410),(-418,-74,-95)),4,1,13⟩
/-- Rotation entry 2107 in the three-prime certificates modulo 29. -/
def o29_2107 : Panels.Entry := ⟨((-241,262,250),(10,305,-310),(-362,-166,-175)),4,1,24⟩
/-- Rotation entry 2108 in the three-prime certificates modulo 29. -/
def o29_2108 : Panels.Entry := ⟨((-271,-110,322),(178,305,254),(290,-290,145)),4,2,13⟩
/-- Rotation entry 2109 in the three-prime certificates modulo 29. -/
def o29_2109 : Panels.Entry := ⟨((-161,-202,350),(398,-14,175),(-70,385,190)),4,4,18⟩
/-- Rotation entry 2110 in the three-prime certificates modulo 29. -/
def o29_2110 : Panels.Entry := ⟨((165,-360,180),(180,240,315),(-360,-45,240)),0,0,14⟩
/-- Rotation entry 2111 in the three-prime certificates modulo 29. -/
def o29_2111 : Panels.Entry := ⟨((-305,-310,-10),(-290,290,-145),(-110,95,410)),4,0,13⟩
/-- Rotation entry 2112 in the three-prime certificates modulo 29. -/
def o29_2112 : Panels.Entry := ⟨((-243,-360,24),(24,-45,-432),(360,-240,45)),0,3,17⟩
/-- Rotation entry 2113 in the three-prime certificates modulo 29. -/
def o29_2113 : Panels.Entry := ⟨((45,24,432),(240,360,-45),(-360,243,24)),0,5,24⟩
/-- Rotation entry 2114 in the three-prime certificates modulo 29. -/
def o29_2114 : Panels.Entry := ⟨((191,-262,290),(238,334,145),(-310,95,290)),1,1,4⟩
/-- Rotation entry 2115 in the three-prime certificates modulo 29. -/
def o29_2115 : Panels.Entry := ⟨((-161,-398,-70),(-350,175,-190),(-202,14,385)),2,1,9⟩
/-- Rotation entry 2116 in the three-prime certificates modulo 29. -/
def o29_2116 : Panels.Entry := ⟨((-95,-110,410),(422,-70,79),(46,415,122)),2,3,12⟩
/-- Rotation entry 2117 in the three-prime certificates modulo 29. -/
def o29_2117 : Panels.Entry := ⟨((65,-10,430),(406,145,-58),(-142,410,31)),2,3,13⟩
/-- Rotation entry 2118 in the three-prime certificates modulo 29. -/
def o29_2118 : Panels.Entry := ⟨((95,-262,334),(290,290,145),(-310,191,238)),2,5,19⟩
/-- Rotation entry 2119 in the three-prime certificates modulo 29. -/
def o29_2119 : Panels.Entry := ⟨((175,-310,250),(166,305,262),(-362,-10,241)),3,3,18⟩
/-- Rotation entry 2120 in the three-prime certificates modulo 29. -/
def o29_2120 : Panels.Entry := ⟨((-161,-70,398),(202,-385,14),(350,190,175)),4,3,5⟩
/-- Rotation entry 2121 in the three-prime certificates modulo 29. -/
def o29_2121 : Panels.Entry := ⟨((-367,-194,130),(-110,-70,-415),(206,-383,10)),4,4,28⟩
/-- Rotation entry 2122 in the three-prime certificates modulo 29. -/
def o29_2122 : Panels.Entry := ⟨((95,110,410),(-310,305,-10),(-290,-290,145)),1,0,11⟩
/-- Rotation entry 2123 in the three-prime certificates modulo 29. -/
def o29_2123 : Panels.Entry := ⟨((45,-360,240),(240,-180,-315),(360,165,180)),0,0,11⟩
/-- Rotation entry 2124 in the three-prime certificates modulo 29. -/
def o29_2124 : Panels.Entry := ⟨((-319,-290,58),(-290,290,-145),(58,-145,-406)),4,2,0⟩
/-- Rotation entry 2125 in the three-prime certificates modulo 29. -/
def o29_2125 : Panels.Entry := ⟨((145,-406,-58),(290,58,319),(-290,-145,290)),4,5,0⟩
/-- Rotation entry 2126 in the three-prime certificates modulo 29. -/
def o29_2126 : Panels.Entry := ⟨((-65,-430,10),(410,-65,-130),(-130,10,-415)),3,0,15⟩
/-- Rotation entry 2127 in the three-prime certificates modulo 29. -/
def o29_2127 : Panels.Entry := ⟨((65,-410,130),(-10,130,415),(-430,-65,10)),4,0,23⟩
/-- Rotation entry 2128 in the three-prime certificates modulo 29. -/
def o29_2128 : Panels.Entry := ⟨((65,-130,410),(266,338,65),(338,-241,-130)),1,1,28⟩
/-- Rotation entry 2129 in the three-prime certificates modulo 29. -/
def o29_2129 : Panels.Entry := ⟨((-305,-110,-290),(-254,322,145),(-178,-271,290)),1,4,4⟩
/-- Rotation entry 2130 in the three-prime certificates modulo 29. -/
def o29_2130 : Panels.Entry := ⟨((-305,-194,-242),(290,-58,-319),(-110,385,-170)),1,5,13⟩
/-- Rotation entry 2131 in the three-prime certificates modulo 29. -/
def o29_2131 : Panels.Entry := ⟨((145,-290,290),(-254,-305,-178),(-322,110,271)),2,3,21⟩
/-- Rotation entry 2132 in the three-prime certificates modulo 29. -/
def o29_2132 : Panels.Entry := ⟨((-239,98,-350),(-98,386,175),(-350,-175,190)),3,1,8⟩
/-- Rotation entry 2133 in the three-prime certificates modulo 29. -/
def o29_2133 : Panels.Entry := ⟨((-415,-122,-46),(110,-410,95),(70,-79,-422)),3,5,16⟩
/-- Rotation entry 2134 in the three-prime certificates modulo 29. -/
def o29_2134 : Panels.Entry := ⟨((175,-190,350),(-98,350,239),(-386,-175,98)),4,3,25⟩
/-- Rotation entry 2135 in the three-prime certificates modulo 29. -/
def o29_2135 : Panels.Entry := ⟨((-189,-348,180),(-300,0,-315),(252,-261,-240)),0,4,3⟩
/-- Rotation entry 2136 in the three-prime certificates modulo 29. -/
def o29_2136 : Panels.Entry := ⟨((95,-410,-110),(46,122,-415),(-422,-79,-70)),4,4,9⟩
/-- Rotation entry 2137 in the three-prime certificates modulo 29. -/
def o29_2137 : Panels.Entry := ⟨((-315,-240,180),(84,180,387),(288,-315,84)),0,2,27⟩
/-- Rotation entry 2138 in the three-prime certificates modulo 29. -/
def o29_2138 : Panels.Entry := ⟨((65,-130,410),(-250,326,143),(-350,-257,-26)),1,5,28⟩
/-- Rotation entry 2139 in the three-prime certificates modulo 29. -/
def o29_2139 : Panels.Entry := ⟨((-175,362,166),(250,241,-262),(310,10,305)),2,5,7⟩
/-- Rotation entry 2140 in the three-prime certificates modulo 29. -/
def o29_2140 : Panels.Entry := ⟨((-95,-334,-262),(-310,238,-191),(-290,-145,290)),4,5,15⟩
/-- Rotation entry 2141 in the three-prime certificates modulo 29. -/
def o29_2141 : Panels.Entry := ⟨((191,238,310),(262,-334,95),(-290,-145,290)),4,1,9⟩
/-- Rotation entry 2142 in the three-prime certificates modulo 29. -/
def o29_2142 : Panels.Entry := ⟨((175,250,310),(362,-241,-10),(-166,-262,305)),1,4,19⟩
/-- Rotation entry 2143 in the three-prime certificates modulo 29. -/
def o29_2143 : Panels.Entry := ⟨((-51,-432,0),(432,-51,0),(0,0,-435)),0,4,4⟩
/-- Rotation entry 2144 in the three-prime certificates modulo 29. -/
def o29_2144 : Panels.Entry := ⟨((-65,-410,-130),(430,-65,-10),(-10,-130,415)),2,0,25⟩
/-- Rotation entry 2145 in the three-prime certificates modulo 29. -/
def o29_2145 : Panels.Entry := ⟨((-261,-348,0),(-240,180,-315),(252,-189,-300)),0,1,12⟩
/-- Rotation entry 2146 in the three-prime certificates modulo 29. -/
def o29_2146 : Panels.Entry := ⟨((219,-360,108),(108,180,381),(-360,-165,180)),0,3,12⟩
/-- Rotation entry 2147 in the three-prime certificates modulo 29. -/
def o29_2147 : Panels.Entry := ⟨((-143,-374,-170),(-374,193,-110),(-170,-110,385)),1,1,23⟩
/-- Rotation entry 2148 in the three-prime certificates modulo 29. -/
def o29_2148 : Panels.Entry := ⟨((-353,10,254),(-250,65,-350),(-46,-430,-47)),2,3,28⟩
/-- Rotation entry 2149 in the three-prime certificates modulo 29. -/
def o29_2149 : Panels.Entry := ⟨((65,-10,430),(142,-410,-31),(-406,-145,58)),2,3,13⟩
/-- Rotation entry 2150 in the three-prime certificates modulo 29. -/
def o29_2150 : Panels.Entry := ⟨((47,-350,254),(430,65,10),(-46,250,353)),3,3,24⟩
/-- Rotation entry 2151 in the three-prime certificates modulo 29. -/
def o29_2151 : Panels.Entry := ⟨((-333,-144,-240),(-144,408,-45),(240,45,-360)),0,1,22⟩
/-- Rotation entry 2152 in the three-prime certificates modulo 29. -/
def o29_2152 : Panels.Entry := ⟨((145,-290,290),(406,58,-145),(-58,-319,-290)),2,1,0⟩
/-- Rotation entry 2153 in the three-prime certificates modulo 29. -/
def o29_2153 : Panels.Entry := ⟨((-47,-430,46),(254,10,353),(350,-65,-250)),3,3,13⟩
/-- Rotation entry 2154 in the three-prime certificates modulo 29. -/
def o29_2154 : Panels.Entry := ⟨((-319,170,242),(-58,-385,194),(-290,-110,-305)),1,3,29⟩
/-- Rotation entry 2155 in the three-prime certificates modulo 29. -/
def o29_2155 : Panels.Entry := ⟨((-145,410,10),(-58,-10,-431),(-406,-145,58)),2,3,30⟩
/-- Rotation entry 2156 in the three-prime certificates modulo 29. -/
def o29_2156 : Panels.Entry := ⟨((-305,-310,10),(-110,95,-410),(290,-290,-145)),3,0,14⟩
/-- Rotation entry 2157 in the three-prime certificates modulo 29. -/
def o29_2157 : Panels.Entry := ⟨((-289,-310,98),(-130,-10,-415),(298,-305,-86)),1,2,17⟩
/-- Rotation entry 2158 in the three-prime certificates modulo 29. -/
def o29_2158 : Panels.Entry := ⟨((-145,290,290),(-322,110,-271),(-254,-305,178)),1,2,22⟩
/-- Rotation entry 2159 in the three-prime certificates modulo 29. -/
def o29_2159 : Panels.Entry := ⟨((-165,180,-360),(180,381,108),(-360,108,219)),0,5,16⟩
/-- Rotation entry 2160 in the three-prime certificates modulo 29. -/
def o29_2160 : Panels.Entry := ⟨((-385,14,202),(70,-398,161),(190,175,350)),2,5,15⟩
/-- Rotation entry 2161 in the three-prime certificates modulo 29. -/
def o29_2161 : Panels.Entry := ⟨((-175,250,-310),(-166,262,305),(-362,-241,10)),3,1,13⟩
/-- Rotation entry 2162 in the three-prime certificates modulo 29. -/
def o29_2162 : Panels.Entry := ⟨((-219,-108,-360),(360,-180,-165),(108,381,-180)),0,4,9⟩
/-- Rotation entry 2163 in the three-prime certificates modulo 29. -/
def o29_2163 : Panels.Entry := ⟨((-243,24,360),(-24,432,-45),(360,45,240)),0,4,13⟩
/-- Rotation entry 2164 in the three-prime certificates modulo 29. -/
def o29_2164 : Panels.Entry := ⟨((95,-410,-110),(74,-95,418),(-418,-110,49)),4,3,9⟩
/-- Rotation entry 2165 in the three-prime certificates modulo 29. -/
def o29_2165 : Panels.Entry := ⟨((-383,-10,206),(70,-415,110),(194,130,367)),4,2,12⟩
/-- Rotation entry 2166 in the three-prime certificates modulo 29. -/
def o29_2166 : Panels.Entry := ⟨((-145,-410,10),(-290,95,-310),(-290,110,305)),4,0,29⟩
/-- Rotation entry 2167 in the three-prime certificates modulo 29. -/
def o29_2167 : Panels.Entry := ⟨((-65,-338,266),(130,241,338),(410,-130,-65)),2,5,13⟩
/-- Rotation entry 2168 in the three-prime certificates modulo 29. -/
def o29_2168 : Panels.Entry := ⟨((-145,10,410),(406,-58,145),(58,431,10)),3,4,29⟩
/-- Rotation entry 2169 in the three-prime certificates modulo 29. -/
def o29_2169 : Panels.Entry := ⟨((-367,-194,130),(-206,383,-10),(110,70,415)),4,4,28⟩
/-- Rotation entry 2170 in the three-prime certificates modulo 29. -/
def o29_2170 : Panels.Entry := ⟨((-435,0,0),(0,-432,-51),(0,-51,432)),0,5,29⟩
/-- Rotation entry 2171 in the three-prime certificates modulo 29. -/
def o29_2171 : Panels.Entry := ⟨((175,-350,190),(310,250,175),(250,-65,-350)),1,0,27⟩
/-- Rotation entry 2172 in the three-prime certificates modulo 29. -/
def o29_2172 : Panels.Entry := ⟨((175,310,250),(350,-250,65),(-190,-175,350)),1,0,16⟩
/-- Rotation entry 2173 in the three-prime certificates modulo 29. -/
def o29_2173 : Panels.Entry := ⟨((-175,250,310),(-350,65,-250),(190,350,-175)),4,0,14⟩
/-- Rotation entry 2174 in the three-prime certificates modulo 29. -/
def o29_2174 : Panels.Entry := ⟨((-189,348,180),(-252,-261,240),(300,0,315)),0,1,3⟩
/-- Rotation entry 2175 in the three-prime certificates modulo 29. -/
def o29_2175 : Panels.Entry := ⟨((-189,180,348),(-252,240,-261),(300,315,0)),0,2,4⟩
/-- Rotation entry 2176 in the three-prime certificates modulo 29. -/
def o29_2176 : Panels.Entry := ⟨((165,396,-72),(360,-180,-165),(-180,3,-396)),0,5,9⟩
/-- Rotation entry 2177 in the three-prime certificates modulo 29. -/
def o29_2177 : Panels.Entry := ⟨((-315,288,-84),(-180,-84,387),(240,315,180)),0,6,9⟩
/-- Rotation entry 2178 in the three-prime certificates modulo 29. -/
def o29_2178 : Panels.Entry := ⟨((289,130,298),(310,10,-305),(-98,415,-86)),1,3,8⟩
/-- Rotation entry 2179 in the three-prime certificates modulo 29. -/
def o29_2179 : Panels.Entry := ⟨((-175,398,14),(-190,-70,-385),(350,161,-202)),1,5,5⟩
/-- Rotation entry 2180 in the three-prime certificates modulo 29. -/
def o29_2180 : Panels.Entry := ⟨((305,194,242),(110,-385,170),(290,-58,-319)),1,5,13⟩
/-- Rotation entry 2181 in the three-prime certificates modulo 29. -/
def o29_2181 : Panels.Entry := ⟨((353,-46,250),(-254,-47,350),(10,430,65)),2,1,10⟩
/-- Rotation entry 2182 in the three-prime certificates modulo 29. -/
def o29_2182 : Panels.Entry := ⟨((241,250,-262),(362,-175,166),(10,310,305)),2,2,21⟩
/-- Rotation entry 2183 in the three-prime certificates modulo 29. -/
def o29_2183 : Panels.Entry := ⟨((257,350,-26),(-130,65,-410),(326,-250,-143)),2,3,10⟩
/-- Rotation entry 2184 in the three-prime certificates modulo 29. -/
def o29_2184 : Panels.Entry := ⟨((-65,350,250),(-430,-47,-46),(-10,-254,353)),3,5,6⟩
/-- Rotation entry 2185 in the three-prime certificates modulo 29. -/
def o29_2185 : Panels.Entry := ⟨((-65,410,130),(-350,26,-257),(250,143,-326)),3,5,24⟩
/-- Rotation entry 2186 in the three-prime certificates modulo 29. -/
def o29_2186 : Panels.Entry := ⟨((79,422,-70),(-122,-46,-415),(-410,95,110)),4,1,27⟩
/-- Rotation entry 2187 in the three-prime certificates modulo 29. -/
def o29_2187 : Panels.Entry := ⟨((-241,250,262),(10,-310,305),(362,175,166)),4,2,27⟩
/-- Rotation entry 2188 in the three-prime certificates modulo 29. -/
def o29_2188 : Panels.Entry := ⟨((-145,406,58),(-410,-145,-10),(-10,58,-431)),4,5,3⟩
/-- Rotation entry 2189 in the three-prime certificates modulo 29. -/
def o29_2189 : Panels.Entry := ⟨((175,398,14),(190,-70,-385),(-350,161,-202)),4,5,12⟩
/-- Rotation entry 2190 in the three-prime certificates modulo 29. -/
def o29_2190 : Panels.Entry := ⟨((-175,394,58),(-310,-95,-290),(250,158,-319)),4,6,1⟩
/-- Rotation entry 2191 in the three-prime certificates modulo 29. -/
def o29_2191 : Panels.Entry := ⟨((-95,422,-46),(-410,-79,122),(110,70,415)),4,6,28⟩
/-- Rotation entry 2192 in the three-prime certificates modulo 29. -/
def o29_2192 : Panels.Entry := ⟨((-175,310,250),(-350,-250,65),(190,-175,350)),4,0,17⟩
/-- Rotation entry 2193 in the three-prime certificates modulo 29. -/
def o29_2193 : Panels.Entry := ⟨((-315,300,0),(-240,-252,261),(180,189,348)),0,6,4⟩
/-- Rotation entry 2194 in the three-prime certificates modulo 29. -/
def o29_2194 : Panels.Entry := ⟨((305,242,194),(110,170,-385),(290,-319,-58)),1,6,15⟩
/-- Rotation entry 2195 in the three-prime certificates modulo 29. -/
def o29_2195 : Panels.Entry := ⟨((415,110,-70),(-10,-206,-383),(-130,367,-194)),4,5,18⟩
/-- Rotation entry 2196 in the three-prime certificates modulo 29. -/
def o29_2196 : Panels.Entry := ⟨((415,-70,110),(-10,-383,-206),(-130,-194,367)),4,6,20⟩
/-- Rotation entry 2197 in the three-prime certificates modulo 29. -/
def o29_2197 : Panels.Entry := ⟨((315,0,300),(240,261,-252),(-180,348,189)),0,5,2⟩
/-- Rotation entry 2198 in the three-prime certificates modulo 29. -/
def o29_2198 : Panels.Entry := ⟨((385,190,70),(70,-266,337),(190,-287,-266)),1,5,21⟩
/-- Rotation entry 2199 in the three-prime certificates modulo 29. -/
def o29_2199 : Panels.Entry := ⟨((65,350,-250),(-130,257,326),(410,26,143)),1,5,12⟩
/-- Rotation entry 2200 in the three-prime certificates modulo 29. -/
def o29_2200 : Panels.Entry := ⟨((65,410,130),(-350,-26,257),(-250,143,-326)),2,5,25⟩
/-- Rotation entry 2201 in the three-prime certificates modulo 29. -/
def o29_2201 : Panels.Entry := ⟨((415,122,-46),(70,-79,422),(-110,410,95)),4,6,15⟩
/-- Rotation entry 2202 in the three-prime certificates modulo 29. -/
def o29_2202 : Panels.Entry := ⟨((429,72,0),(0,0,435),(-72,429,0)),0,1,4⟩
/-- Rotation entry 2203 in the three-prime certificates modulo 29. -/
def o29_2203 : Panels.Entry := ⟨((367,130,-194),(206,-10,383),(-110,415,70)),1,2,23⟩
/-- Rotation entry 2204 in the three-prime certificates modulo 29. -/
def o29_2204 : Panels.Entry := ⟨((65,350,250),(430,-47,-46),(10,-254,353)),2,5,11⟩
/-- Rotation entry 2205 in the three-prime certificates modulo 29. -/
def o29_2205 : Panels.Entry := ⟨((-175,310,-250),(-58,-290,-319),(394,95,-158)),3,2,18⟩
/-- Rotation entry 2206 in the three-prime certificates modulo 29. -/
def o29_2206 : Panels.Entry := ⟨((305,166,-262),(310,-175,250),(10,362,241)),3,5,26⟩
/-- Rotation entry 2207 in the three-prime certificates modulo 29. -/
def o29_2207 : Panels.Entry := ⟨((-289,130,298),(-310,10,-305),(98,415,-86)),4,2,9⟩
/-- Rotation entry 2208 in the three-prime certificates modulo 29. -/
def o29_2208 : Panels.Entry := ⟨((45,360,240),(-144,240,-333),(-408,-45,144)),0,3,5⟩
/-- Rotation entry 2209 in the three-prime certificates modulo 29. -/
def o29_2209 : Panels.Entry := ⟨((-415,122,-46),(-70,-79,422),(110,410,95)),1,6,18⟩
/-- Rotation entry 2210 in the three-prime certificates modulo 29. -/
def o29_2210 : Panels.Entry := ⟨((305,310,10),(-166,175,-362),(262,-250,-241)),4,3,13⟩
/-- Rotation entry 2211 in the three-prime certificates modulo 29. -/
def o29_2211 : Panels.Entry := ⟨((-319,250,-158),(-58,175,394),(290,310,-95)),4,3,30⟩
/-- Rotation entry 2212 in the three-prime certificates modulo 29. -/
def o29_2212 : Panels.Entry := ⟨((189,180,348),(252,240,-261),(-300,315,0)),0,3,1⟩
/-- Rotation entry 2213 in the three-prime certificates modulo 29. -/
def o29_2213 : Panels.Entry := ⟨((-415,110,-70),(10,-206,-383),(130,367,-194)),1,5,15⟩
/-- Rotation entry 2214 in the three-prime certificates modulo 29. -/
def o29_2214 : Panels.Entry := ⟨((-305,166,-262),(-310,-175,250),(-10,362,241)),2,5,23⟩
/-- Rotation entry 2215 in the three-prime certificates modulo 29. -/
def o29_2215 : Panels.Entry := ⟨((-305,86,298),(310,98,289),(-10,415,-130)),3,5,22⟩
/-- Rotation entry 2216 in the three-prime certificates modulo 29. -/
def o29_2216 : Panels.Entry := ⟨((305,310,10),(166,-175,362),(262,-250,-241)),4,3,13⟩
/-- Rotation entry 2217 in the three-prime certificates modulo 29. -/
def o29_2217 : Panels.Entry := ⟨((-367,130,-194),(-206,-10,383),(110,415,70)),4,3,26⟩
/-- Rotation entry 2218 in the three-prime certificates modulo 29. -/
def o29_2218 : Panels.Entry := ⟨((-305,310,10),(-166,-175,362),(-262,-250,-241)),1,2,20⟩
/-- Rotation entry 2219 in the three-prime certificates modulo 29. -/
def o29_2219 : Panels.Entry := ⟨((319,250,-158),(58,175,394),(-290,310,-95)),1,2,30⟩
/-- Rotation entry 2220 in the three-prime certificates modulo 29. -/
def o29_2220 : Panels.Entry := ⟨((-257,350,-26),(130,65,-410),(-326,-250,-143)),3,2,7⟩
/-- Rotation entry 2221 in the three-prime certificates modulo 29. -/
def o29_2221 : Panels.Entry := ⟨((-315,0,300),(-240,261,-252),(180,348,189)),0,5,3⟩
/-- Rotation entry 2222 in the three-prime certificates modulo 29. -/
def o29_2222 : Panels.Entry := ⟨((-305,194,242),(-110,-385,170),(-290,-58,-319)),4,5,20⟩
/-- Rotation entry 2223 in the three-prime certificates modulo 29. -/
def o29_2223 : Panels.Entry := ⟨((-175,14,398),(-190,-385,-70),(350,-202,161)),1,6,7⟩
/-- Rotation entry 2224 in the three-prime certificates modulo 29. -/
def o29_2224 : Panels.Entry := ⟨((-305,242,194),(-110,170,-385),(-290,-319,-58)),4,6,18⟩
/-- Rotation entry 2225 in the three-prime certificates modulo 29. -/
def o29_2225 : Panels.Entry := ⟨((315,300,0),(240,-252,261),(-180,189,348)),0,6,1⟩
/-- Rotation entry 2226 in the three-prime certificates modulo 29. -/
def o29_2226 : Panels.Entry := ⟨((95,74,-418),(-410,-95,-110),(-110,418,49)),1,5,22⟩
/-- Rotation entry 2227 in the three-prime certificates modulo 29. -/
def o29_2227 : Panels.Entry := ⟨((95,110,-410),(74,-418,-95),(418,49,110)),2,1,12⟩
/-- Rotation entry 2228 in the three-prime certificates modulo 29. -/
def o29_2228 : Panels.Entry := ⟨((-65,430,-10),(-406,-58,145),(142,31,410)),2,1,18⟩
/-- Rotation entry 2229 in the three-prime certificates modulo 29. -/
def o29_2229 : Panels.Entry := ⟨((143,410,-26),(-326,130,257),(250,-65,350)),2,2,28⟩
/-- Rotation entry 2230 in the three-prime certificates modulo 29. -/
def o29_2230 : Panels.Entry := ⟨((-175,350,190),(-398,-161,-70),(-14,202,-385)),2,4,28⟩
/-- Rotation entry 2231 in the three-prime certificates modulo 29. -/
def o29_2231 : Panels.Entry := ⟨((-31,430,-58),(-410,-10,145),(-142,-65,-406)),3,2,4⟩
/-- Rotation entry 2232 in the three-prime certificates modulo 29. -/
def o29_2232 : Panels.Entry := ⟨((241,362,10),(250,-175,310),(262,-166,-305)),3,4,6⟩
/-- Rotation entry 2233 in the three-prime certificates modulo 29. -/
def o29_2233 : Panels.Entry := ⟨((-65,350,250),(-430,-47,-46),(10,254,-353)),3,5,6⟩
/-- Rotation entry 2234 in the three-prime certificates modulo 29. -/
def o29_2234 : Panels.Entry := ⟨((-45,240,360),(144,-333,240),(408,144,-45)),0,1,10⟩
/-- Rotation entry 2235 in the three-prime certificates modulo 29. -/
def o29_2235 : Panels.Entry := ⟨((385,-110,-170),(-110,193,-374),(170,374,143)),1,6,5⟩
/-- Rotation entry 2236 in the three-prime certificates modulo 29. -/
def o29_2236 : Panels.Entry := ⟨((49,-110,-418),(418,-95,74),(110,410,-95)),2,2,17⟩
/-- Rotation entry 2237 in the three-prime certificates modulo 29. -/
def o29_2237 : Panels.Entry := ⟨((-287,190,-266),(-266,70,337),(190,385,70)),1,2,7⟩
/-- Rotation entry 2238 in the three-prime certificates modulo 29. -/
def o29_2238 : Panels.Entry := ⟨((-241,362,10),(-250,-175,310),(-262,-166,-305)),2,1,11⟩
/-- Rotation entry 2239 in the three-prime certificates modulo 29. -/
def o29_2239 : Panels.Entry := ⟨((95,422,-46),(410,-79,122),(-110,70,415)),1,6,21⟩
/-- Rotation entry 2240 in the three-prime certificates modulo 29. -/
def o29_2240 : Panels.Entry := ⟨((305,298,86),(-310,289,98),(10,-130,415)),3,6,24⟩
/-- Rotation entry 2241 in the three-prime certificates modulo 29. -/
def o29_2241 : Panels.Entry := ⟨((95,-290,-310),(394,-58,175),(158,319,-250)),3,1,2⟩
/-- Rotation entry 2242 in the three-prime certificates modulo 29. -/
def o29_2242 : Panels.Entry := ⟨((-387,84,-180),(-84,288,315),(180,315,-240)),0,1,18⟩
/-- Rotation entry 2243 in the three-prime certificates modulo 29. -/
def o29_2243 : Panels.Entry := ⟨((-385,70,-190),(-170,110,385),(110,415,-70)),3,0,25⟩
/-- Rotation entry 2244 in the three-prime certificates modulo 29. -/
def o29_2244 : Panels.Entry := ⟨((387,84,-180),(84,288,315),(-180,315,-240)),0,4,15⟩
/-- Rotation entry 2245 in the three-prime certificates modulo 29. -/
def o29_2245 : Panels.Entry := ⟨((-45,144,-408),(-360,-240,-45),(240,-333,-144)),0,5,15⟩
/-- Rotation entry 2246 in the three-prime certificates modulo 29. -/
def o29_2246 : Panels.Entry := ⟨((45,144,-408),(360,-240,-45),(-240,-333,-144)),0,5,18⟩
/-- Rotation entry 2247 in the three-prime certificates modulo 29. -/
def o29_2247 : Panels.Entry := ⟨((305,290,110),(194,-58,-385),(-242,319,-170)),1,1,3⟩
/-- Rotation entry 2248 in the three-prime certificates modulo 29. -/
def o29_2248 : Panels.Entry := ⟨((-385,110,-170),(-110,193,374),(170,374,-143)),2,5,6⟩
/-- Rotation entry 2249 in the three-prime certificates modulo 29. -/
def o29_2249 : Panels.Entry := ⟨((65,350,250),(430,-47,-46),(-10,254,-353)),2,5,11⟩
/-- Rotation entry 2250 in the three-prime certificates modulo 29. -/
def o29_2250 : Panels.Entry := ⟨((-305,290,-110),(-194,-58,385),(-242,-319,-170)),3,4,3⟩
/-- Rotation entry 2251 in the three-prime certificates modulo 29. -/
def o29_2251 : Panels.Entry := ⟨((385,110,-170),(110,193,374),(-170,374,-143)),3,5,11⟩
/-- Rotation entry 2252 in the three-prime certificates modulo 29. -/
def o29_2252 : Panels.Entry := ⟨((-305,290,110),(-194,-58,-385),(242,319,-170)),4,4,2⟩
/-- Rotation entry 2253 in the three-prime certificates modulo 29. -/
def o29_2253 : Panels.Entry := ⟨((-65,-142,-406),(430,-31,-58),(10,410,-145)),4,5,1⟩
/-- Rotation entry 2254 in the three-prime certificates modulo 29. -/
def o29_2254 : Panels.Entry := ⟨((145,58,-406),(-410,10,-145),(10,-431,-58)),2,5,1⟩
/-- Rotation entry 2255 in the three-prime certificates modulo 29. -/
def o29_2255 : Panels.Entry := ⟨((-429,72,0),(0,0,435),(72,429,0)),0,4,1⟩
/-- Rotation entry 2256 in the three-prime certificates modulo 29. -/
def o29_2256 : Panels.Entry := ⟨((31,430,-58),(410,-10,145),(142,-65,-406)),2,3,1⟩
/-- Rotation entry 2257 in the three-prime certificates modulo 29. -/
def o29_2257 : Panels.Entry := ⟨((65,410,130),(350,26,-257),(-250,143,-326)),2,5,25⟩
/-- Rotation entry 2258 in the three-prime certificates modulo 29. -/
def o29_2258 : Panels.Entry := ⟨((175,350,190),(398,-161,-70),(14,202,-385)),3,1,21⟩
/-- Rotation entry 2259 in the three-prime certificates modulo 29. -/
def o29_2259 : Panels.Entry := ⟨((-143,410,-26),(326,130,257),(-250,-65,350)),3,3,21⟩
/-- Rotation entry 2260 in the three-prime certificates modulo 29. -/
def o29_2260 : Panels.Entry := ⟨((-95,110,-410),(-74,-418,-95),(-418,49,110)),3,4,5⟩
/-- Rotation entry 2261 in the three-prime certificates modulo 29. -/
def o29_2261 : Panels.Entry := ⟨((65,430,-10),(406,-58,145),(-142,31,410)),3,4,15⟩
/-- Rotation entry 2262 in the three-prime certificates modulo 29. -/
def o29_2262 : Panels.Entry := ⟨((-65,410,130),(350,-26,257),(250,143,-326)),3,5,24⟩
/-- Rotation entry 2263 in the three-prime certificates modulo 29. -/
def o29_2263 : Panels.Entry := ⟨((-95,74,-418),(410,-95,-110),(110,418,49)),4,5,27⟩
/-- Rotation entry 2264 in the three-prime certificates modulo 29. -/
def o29_2264 : Panels.Entry := ⟨((189,348,180),(252,-261,240),(-300,0,315)),0,4,2⟩
/-- Rotation entry 2265 in the three-prime certificates modulo 29. -/
def o29_2265 : Panels.Entry := ⟨((287,190,-266),(266,70,337),(-190,385,70)),4,3,10⟩
/-- Rotation entry 2266 in the three-prime certificates modulo 29. -/
def o29_2266 : Panels.Entry := ⟨((-385,190,70),(-70,-266,337),(-190,-287,-266)),4,5,28⟩
/-- Rotation entry 2267 in the three-prime certificates modulo 29. -/
def o29_2267 : Panels.Entry := ⟨((65,-142,-406),(-430,-31,-58),(-10,410,-145)),1,5,4⟩
/-- Rotation entry 2268 in the three-prime certificates modulo 29. -/
def o29_2268 : Panels.Entry := ⟨((45,240,360),(-144,-333,240),(-408,144,-45)),0,4,7⟩
/-- Rotation entry 2269 in the three-prime certificates modulo 29. -/
def o29_2269 : Panels.Entry := ⟨((385,70,-190),(170,110,385),(-110,415,-70)),2,0,24⟩
/-- Rotation entry 2270 in the three-prime certificates modulo 29. -/
def o29_2270 : Panels.Entry := ⟨((-95,-290,-310),(-394,-58,175),(-158,319,-250)),2,4,3⟩
/-- Rotation entry 2271 in the three-prime certificates modulo 29. -/
def o29_2271 : Panels.Entry := ⟨((-145,58,-406),(410,10,-145),(-10,-431,-58)),3,5,4⟩
/-- Rotation entry 2272 in the three-prime certificates modulo 29. -/
def o29_2272 : Panels.Entry := ⟨((-305,298,86),(310,289,98),(-10,-130,415)),2,6,25⟩
/-- Rotation entry 2273 in the three-prime certificates modulo 29. -/
def o29_2273 : Panels.Entry := ⟨((175,250,310),(350,65,-250),(-190,350,-175)),1,0,19⟩
/-- Rotation entry 2274 in the three-prime certificates modulo 29. -/
def o29_2274 : Panels.Entry := ⟨((-385,-110,-170),(110,193,-374),(-170,374,143)),4,6,12⟩
/-- Rotation entry 2275 in the three-prime certificates modulo 29. -/
def o29_2275 : Panels.Entry := ⟨((-49,-110,-418),(-418,-95,74),(-110,410,-95)),3,3,16⟩
/-- Rotation entry 2276 in the three-prime certificates modulo 29. -/
def o29_2276 : Panels.Entry := ⟨((-165,396,-72),(-360,-180,-165),(180,3,-396)),0,5,8⟩
/-- Rotation entry 2277 in the three-prime certificates modulo 29. -/
def o29_2277 : Panels.Entry := ⟨((315,288,-84),(180,-84,387),(-240,315,180)),0,6,8⟩
/-- Rotation entry 2278 in the three-prime certificates modulo 29. -/
def o29_2278 : Panels.Entry := ⟨((241,250,262),(-10,-310,305),(-362,175,166)),1,3,22⟩
/-- Rotation entry 2279 in the three-prime certificates modulo 29. -/
def o29_2279 : Panels.Entry := ⟨((-79,422,-70),(122,-46,-415),(410,95,110)),1,4,22⟩
/-- Rotation entry 2280 in the three-prime certificates modulo 29. -/
def o29_2280 : Panels.Entry := ⟨((145,406,58),(410,-145,-10),(10,58,-431)),1,5,2⟩
/-- Rotation entry 2281 in the three-prime certificates modulo 29. -/
def o29_2281 : Panels.Entry := ⟨((175,394,58),(310,-95,-290),(-250,158,-319)),1,6,4⟩
/-- Rotation entry 2282 in the three-prime certificates modulo 29. -/
def o29_2282 : Panels.Entry := ⟨((-241,250,-262),(-362,-175,166),(-10,310,305)),3,3,28⟩
/-- Rotation entry 2283 in the three-prime certificates modulo 29. -/
def o29_2283 : Panels.Entry := ⟨((-353,-46,250),(254,-47,350),(-10,430,65)),3,4,7⟩
/-- Rotation entry 2284 in the three-prime certificates modulo 29. -/
def o29_2284 : Panels.Entry := ⟨((175,14,398),(190,-385,-70),(-350,-202,161)),4,6,10⟩
/-- Rotation entry 2285 in the three-prime certificates modulo 29. -/
def o29_2285 : Panels.Entry := ⟨((175,310,-250),(58,-290,-319),(-394,95,-158)),2,3,15⟩
/-- Rotation entry 2286 in the three-prime certificates modulo 29. -/
def o29_2286 : Panels.Entry := ⟨((305,86,298),(-310,98,289),(10,415,-130)),2,5,27⟩
/-- Rotation entry 2287 in the three-prime certificates modulo 29. -/
def o29_2287 : Panels.Entry := ⟨((-305,310,10),(166,175,-362),(-262,-250,-241)),1,2,20⟩
/-- Rotation entry 2288 in the three-prime certificates modulo 29. -/
def o29_2288 : Panels.Entry := ⟨((-45,360,240),(144,240,-333),(408,-45,144)),0,2,12⟩
/-- Rotation entry 2289 in the three-prime certificates modulo 29. -/
def o29_2289 : Panels.Entry := ⟨((-65,350,-250),(130,257,326),(-410,26,143)),4,5,5⟩
/-- Rotation entry 2290 in the three-prime certificates modulo 29. -/
def o29_2290 : Panels.Entry := ⟨((-271,290,-178),(-322,-145,254),(110,290,305)),1,2,2⟩
/-- Rotation entry 2291 in the three-prime certificates modulo 29. -/
def o29_2291 : Panels.Entry := ⟨((-415,-70,110),(10,-383,-206),(130,-194,367)),1,6,13⟩
/-- Rotation entry 2292 in the three-prime certificates modulo 29. -/
def o29_2292 : Panels.Entry := ⟨((385,-190,70),(170,385,110),(-110,-70,415)),3,0,27⟩
/-- Rotation entry 2293 in the three-prime certificates modulo 29. -/
def o29_2293 : Panels.Entry := ⟨((333,-240,144),(240,360,45),(144,-45,-408)),0,2,23⟩
/-- Rotation entry 2294 in the three-prime certificates modulo 29. -/
def o29_2294 : Panels.Entry := ⟨((-3,-396,-180),(-396,-72,165),(180,-165,360)),0,4,23⟩
/-- Rotation entry 2295 in the three-prime certificates modulo 29. -/
def o29_2295 : Panels.Entry := ⟨((353,-46,250),(-254,-47,350),(-10,-430,-65)),2,1,10⟩
/-- Rotation entry 2296 in the three-prime certificates modulo 29. -/
def o29_2296 : Panels.Entry := ⟨((95,-310,-290),(394,175,-58),(158,-250,319)),2,2,1⟩
/-- Rotation entry 2297 in the three-prime certificates modulo 29. -/
def o29_2297 : Panels.Entry := ⟨((241,-338,-130),(-130,65,-410),(338,266,-65)),2,4,10⟩
/-- Rotation entry 2298 in the three-prime certificates modulo 29. -/
def o29_2298 : Panels.Entry := ⟨((95,-394,-158),(-290,58,-319),(310,175,-250)),2,6,23⟩
/-- Rotation entry 2299 in the three-prime certificates modulo 29. -/
def o29_2299 : Panels.Entry := ⟨((305,-262,166),(310,250,-175),(10,241,362)),2,6,28⟩
/-- Rotation entry 2300 in the three-prime certificates modulo 29. -/
def o29_2300 : Panels.Entry := ⟨((241,-262,250),(362,166,-175),(10,305,310)),3,1,23⟩
/-- Rotation entry 2301 in the three-prime certificates modulo 29. -/
def o29_2301 : Panels.Entry := ⟨((-31,-410,-142),(-58,145,-406),(430,-10,-65)),3,3,22⟩
/-- Rotation entry 2302 in the three-prime certificates modulo 29. -/
def o29_2302 : Panels.Entry := ⟨((31,-58,430),(410,145,-10),(142,-406,-65)),3,4,2⟩
/-- Rotation entry 2303 in the three-prime certificates modulo 29. -/
def o29_2303 : Panels.Entry := ⟨((-95,-422,-46),(-110,70,-415),(-410,79,122)),2,5,22⟩
/-- Rotation entry 2304 in the three-prime certificates modulo 29. -/
def o29_2304 : Panels.Entry := ⟨((431,-10,58),(-58,-145,406),(10,-410,-145)),2,2,4⟩
/-- Rotation entry 2305 in the three-prime certificates modulo 29. -/
def o29_2305 : Panels.Entry := ⟨((385,-170,110),(110,374,193),(-170,-143,374)),2,6,8⟩
/-- Rotation entry 2306 in the three-prime certificates modulo 29. -/
def o29_2306 : Panels.Entry := ⟨((-95,-310,-290),(-394,175,-58),(-158,-250,319)),3,3,4⟩
/-- Rotation entry 2307 in the three-prime certificates modulo 29. -/
def o29_2307 : Panels.Entry := ⟨((385,-58,-194),(170,319,242),(110,-290,305)),3,5,2⟩
/-- Rotation entry 2308 in the three-prime certificates modulo 29. -/
def o29_2308 : Panels.Entry := ⟨((241,10,362),(250,310,-175),(262,-305,-166)),2,3,9⟩
/-- Rotation entry 2309 in the three-prime certificates modulo 29. -/
def o29_2309 : Panels.Entry := ⟨((-333,-240,144),(-240,360,45),(-144,-45,-408)),0,3,26⟩
/-- Rotation entry 2310 in the three-prime certificates modulo 29. -/
def o29_2310 : Panels.Entry := ⟨((-385,-190,70),(-170,385,110),(110,-70,415)),2,0,22⟩
/-- Rotation entry 2311 in the three-prime certificates modulo 29. -/
def o29_2311 : Panels.Entry := ⟨((95,74,418),(-410,-95,110),(110,-418,49)),2,6,21⟩
/-- Rotation entry 2312 in the three-prime certificates modulo 29. -/
def o29_2312 : Panels.Entry := ⟨((-385,-170,110),(-110,374,193),(170,-143,374)),3,6,9⟩
/-- Rotation entry 2313 in the three-prime certificates modulo 29. -/
def o29_2313 : Panels.Entry := ⟨((-387,-180,84),(-84,315,288),(180,-240,315)),0,2,20⟩
/-- Rotation entry 2314 in the three-prime certificates modulo 29. -/
def o29_2314 : Panels.Entry := ⟨((45,-408,144),(360,-45,-240),(-240,-144,-333)),0,6,20⟩
/-- Rotation entry 2315 in the three-prime certificates modulo 29. -/
def o29_2315 : Panels.Entry := ⟨((79,70,422),(410,110,-95),(122,-415,46)),2,2,26⟩
/-- Rotation entry 2316 in the three-prime certificates modulo 29. -/
def o29_2316 : Panels.Entry := ⟨((-79,70,422),(-410,110,-95),(-122,-415,46)),3,3,23⟩
/-- Rotation entry 2317 in the three-prime certificates modulo 29. -/
def o29_2317 : Panels.Entry := ⟨((145,-406,58),(-410,-145,10),(10,-58,-431)),3,6,2⟩
/-- Rotation entry 2318 in the three-prime certificates modulo 29. -/
def o29_2318 : Panels.Entry := ⟨((429,0,72),(0,435,0),(-72,0,429)),0,2,3⟩
/-- Rotation entry 2319 in the three-prime certificates modulo 29. -/
def o29_2319 : Panels.Entry := ⟨((-145,-406,58),(410,-145,10),(-10,-58,-431)),2,6,3⟩
/-- Rotation entry 2320 in the three-prime certificates modulo 29. -/
def o29_2320 : Panels.Entry := ⟨((-305,-110,290),(-194,385,-58),(-242,-170,-319)),2,3,4⟩
/-- Rotation entry 2321 in the three-prime certificates modulo 29. -/
def o29_2321 : Panels.Entry := ⟨((315,-240,-180),(288,315,84),(-84,180,-387)),0,2,21⟩
/-- Rotation entry 2322 in the three-prime certificates modulo 29. -/
def o29_2322 : Panels.Entry := ⟨((-175,-250,-310),(-394,158,95),(-58,-319,290)),1,1,19⟩
/-- Rotation entry 2323 in the three-prime certificates modulo 29. -/
def o29_2323 : Panels.Entry := ⟨((-143,-374,-170),(-374,193,-110),(170,110,-385)),1,1,23⟩
/-- Rotation entry 2324 in the three-prime certificates modulo 29. -/
def o29_2324 : Panels.Entry := ⟨((145,10,-410),(406,58,145),(58,-431,10)),1,1,30⟩
/-- Rotation entry 2325 in the three-prime certificates modulo 29. -/
def o29_2325 : Panels.Entry := ⟨((319,-58,-290),(-250,175,-310),(-158,-394,-95)),3,1,6⟩
/-- Rotation entry 2326 in the three-prime certificates modulo 29. -/
def o29_2326 : Panels.Entry := ⟨((175,14,-398),(350,202,161),(190,-385,70)),3,5,9⟩
/-- Rotation entry 2327 in the three-prime certificates modulo 29. -/
def o29_2327 : Panels.Entry := ⟨((-65,-430,10),(-250,46,353),(-350,47,-254)),3,5,15⟩
/-- Rotation entry 2328 in the three-prime certificates modulo 29. -/
def o29_2328 : Panels.Entry := ⟨((143,-410,-26),(250,65,350),(-326,-130,257)),4,2,22⟩
/-- Rotation entry 2329 in the three-prime certificates modulo 29. -/
def o29_2329 : Panels.Entry := ⟨((-145,-290,-290),(-238,310,-191),(334,95,-262)),4,3,24⟩
/-- Rotation entry 2330 in the three-prime certificates modulo 29. -/
def o29_2330 : Panels.Entry := ⟨((-145,-410,10),(-406,145,58),(-58,10,-431)),4,3,29⟩
/-- Rotation entry 2331 in the three-prime certificates modulo 29. -/
def o29_2331 : Panels.Entry := ⟨((-305,-262,-166),(-10,241,-362),(310,-250,-175)),4,5,22⟩
/-- Rotation entry 2332 in the three-prime certificates modulo 29. -/
def o29_2332 : Panels.Entry := ⟨((-65,-250,-350),(-410,143,-26),(130,326,-257)),3,5,8⟩
/-- Rotation entry 2333 in the three-prime certificates modulo 29. -/
def o29_2333 : Panels.Entry := ⟨((-315,-240,-180),(-288,315,84),(84,180,-387)),0,3,28⟩
/-- Rotation entry 2334 in the three-prime certificates modulo 29. -/
def o29_2334 : Panels.Entry := ⟨((145,-290,-290),(238,310,-191),(-334,95,-262)),1,2,25⟩
/-- Rotation entry 2335 in the three-prime certificates modulo 29. -/
def o29_2335 : Panels.Entry := ⟨((145,-410,10),(406,145,58),(58,10,-431)),1,2,29⟩
/-- Rotation entry 2336 in the three-prime certificates modulo 29. -/
def o29_2336 : Panels.Entry := ⟨((305,-262,-166),(10,241,-362),(-310,-250,-175)),1,5,27⟩
/-- Rotation entry 2337 in the three-prime certificates modulo 29. -/
def o29_2337 : Panels.Entry := ⟨((-319,-58,-290),(250,175,-310),(158,-394,-95)),2,4,11⟩
/-- Rotation entry 2338 in the three-prime certificates modulo 29. -/
def o29_2338 : Panels.Entry := ⟨((-175,14,-398),(-350,202,161),(-190,-385,70)),2,5,8⟩
/-- Rotation entry 2339 in the three-prime certificates modulo 29. -/
def o29_2339 : Panels.Entry := ⟨((65,-430,10),(250,46,353),(350,47,-254)),2,5,18⟩
/-- Rotation entry 2340 in the three-prime certificates modulo 29. -/
def o29_2340 : Panels.Entry := ⟨((175,-250,-310),(394,158,95),(58,-319,290)),4,4,14⟩
/-- Rotation entry 2341 in the three-prime certificates modulo 29. -/
def o29_2341 : Panels.Entry := ⟨((143,-374,-170),(374,193,-110),(-170,110,-385)),4,4,26⟩
/-- Rotation entry 2342 in the three-prime certificates modulo 29. -/
def o29_2342 : Panels.Entry := ⟨((-145,10,-410),(-406,58,145),(-58,-431,10)),4,4,30⟩
/-- Rotation entry 2343 in the three-prime certificates modulo 29. -/
def o29_2343 : Panels.Entry := ⟨((65,-250,-350),(410,143,-26),(-130,326,-257)),2,5,9⟩
/-- Rotation entry 2344 in the three-prime certificates modulo 29. -/
def o29_2344 : Panels.Entry := ⟨((95,-422,-46),(110,70,-415),(410,79,122)),3,5,27⟩
/-- Rotation entry 2345 in the three-prime certificates modulo 29. -/
def o29_2345 : Panels.Entry := ⟨((3,-396,-180),(396,-72,165),(-180,-165,360)),0,1,26⟩
/-- Rotation entry 2346 in the three-prime certificates modulo 29. -/
def o29_2346 : Panels.Entry := ⟨((-31,-58,430),(-410,145,-10),(-142,-406,-65)),2,1,3⟩
/-- Rotation entry 2347 in the three-prime certificates modulo 29. -/
def o29_2347 : Panels.Entry := ⟨((31,-410,-142),(58,145,-406),(-430,-10,-65)),2,2,27⟩
/-- Rotation entry 2348 in the three-prime certificates modulo 29. -/
def o29_2348 : Panels.Entry := ⟨((-241,-262,250),(-362,166,-175),(-10,305,310)),2,4,26⟩
/-- Rotation entry 2349 in the three-prime certificates modulo 29. -/
def o29_2349 : Panels.Entry := ⟨((-241,-338,-130),(130,65,-410),(-338,266,-65)),3,1,7⟩
/-- Rotation entry 2350 in the three-prime certificates modulo 29. -/
def o29_2350 : Panels.Entry := ⟨((-305,-262,166),(-310,250,-175),(-10,241,362)),3,6,21⟩
/-- Rotation entry 2351 in the three-prime certificates modulo 29. -/
def o29_2351 : Panels.Entry := ⟨((-95,-394,-158),(290,58,-319),(-310,175,-250)),3,6,26⟩
/-- Rotation entry 2352 in the three-prime certificates modulo 29. -/
def o29_2352 : Panels.Entry := ⟨((387,-180,84),(84,315,288),(-180,-240,315)),0,3,13⟩
/-- Rotation entry 2353 in the three-prime certificates modulo 29. -/
def o29_2353 : Panels.Entry := ⟨((-45,-408,144),(-360,-45,-240),(240,-144,-333)),0,6,13⟩
/-- Rotation entry 2354 in the three-prime certificates modulo 29. -/
def o29_2354 : Panels.Entry := ⟨((-429,0,72),(0,435,0),(72,0,429)),0,3,2⟩
/-- Rotation entry 2355 in the three-prime certificates modulo 29. -/
def o29_2355 : Panels.Entry := ⟨((-385,-58,-194),(-170,319,242),(-110,-290,305)),2,5,3⟩
/-- Rotation entry 2356 in the three-prime certificates modulo 29. -/
def o29_2356 : Panels.Entry := ⟨((-145,-58,406),(-10,431,58),(-410,10,-145)),2,5,1⟩
/-- Rotation entry 2357 in the three-prime certificates modulo 29. -/
def o29_2357 : Panels.Entry := ⟨((-315,-84,288),(-180,387,-84),(240,180,315)),0,5,6⟩
/-- Rotation entry 2358 in the three-prime certificates modulo 29. -/
def o29_2358 : Panels.Entry := ⟨((165,-72,396),(360,-165,-180),(-180,-396,3)),0,6,6⟩
/-- Rotation entry 2359 in the three-prime certificates modulo 29. -/
def o29_2359 : Panels.Entry := ⟨((289,298,130),(310,-305,10),(-98,-86,415)),1,4,11⟩
/-- Rotation entry 2360 in the three-prime certificates modulo 29. -/
def o29_2360 : Panels.Entry := ⟨((-319,-58,290),(-170,385,-110),(242,194,305)),1,4,21⟩
/-- Rotation entry 2361 in the three-prime certificates modulo 29. -/
def o29_2361 : Panels.Entry := ⟨((-65,250,350),(-430,-46,-47),(-10,353,-254)),2,6,9⟩
/-- Rotation entry 2362 in the three-prime certificates modulo 29. -/
def o29_2362 : Panels.Entry := ⟨((-65,130,410),(-350,-257,26),(250,-326,143)),2,6,27⟩
/-- Rotation entry 2363 in the three-prime certificates modulo 29. -/
def o29_2363 : Panels.Entry := ⟨((353,250,-46),(-254,350,-47),(10,65,430)),3,2,12⟩
/-- Rotation entry 2364 in the three-prime certificates modulo 29. -/
def o29_2364 : Panels.Entry := ⟨((257,-26,350),(-130,-410,65),(326,-143,-250)),3,4,12⟩
/-- Rotation entry 2365 in the three-prime certificates modulo 29. -/
def o29_2365 : Panels.Entry := ⟨((-241,262,250),(10,305,-310),(362,166,175)),4,1,24⟩
/-- Rotation entry 2366 in the three-prime certificates modulo 29. -/
def o29_2366 : Panels.Entry := ⟨((79,-70,422),(-122,-415,-46),(-410,110,95)),4,2,24⟩
/-- Rotation entry 2367 in the three-prime certificates modulo 29. -/
def o29_2367 : Panels.Entry := ⟨((-145,58,406),(-410,-10,-145),(-10,-431,58)),4,6,4⟩
/-- Rotation entry 2368 in the three-prime certificates modulo 29. -/
def o29_2368 : Panels.Entry := ⟨((385,70,190),(70,337,-266),(190,-266,-287)),1,6,23⟩
/-- Rotation entry 2369 in the three-prime certificates modulo 29. -/
def o29_2369 : Panels.Entry := ⟨((65,-250,350),(-130,326,257),(410,143,26)),1,6,10⟩
/-- Rotation entry 2370 in the three-prime certificates modulo 29. -/
def o29_2370 : Panels.Entry := ⟨((65,130,410),(-350,257,-26),(-250,-326,143)),3,6,22⟩
/-- Rotation entry 2371 in the three-prime certificates modulo 29. -/
def o29_2371 : Panels.Entry := ⟨((415,-46,122),(70,422,-79),(-110,95,410)),4,5,13⟩
/-- Rotation entry 2372 in the three-prime certificates modulo 29. -/
def o29_2372 : Panels.Entry := ⟨((-415,-46,122),(-70,422,-79),(110,95,410)),1,5,20⟩
/-- Rotation entry 2373 in the three-prime certificates modulo 29. -/
def o29_2373 : Panels.Entry := ⟨((-175,-250,310),(-58,-319,-290),(394,-158,95)),2,1,20⟩
/-- Rotation entry 2374 in the three-prime certificates modulo 29. -/
def o29_2374 : Panels.Entry := ⟨((65,250,350),(430,-46,-47),(10,353,-254)),3,6,8⟩
/-- Rotation entry 2375 in the three-prime certificates modulo 29. -/
def o29_2375 : Panels.Entry := ⟨((-289,298,130),(-310,-305,10),(98,-86,415)),4,1,6⟩
/-- Rotation entry 2376 in the three-prime certificates modulo 29. -/
def o29_2376 : Panels.Entry := ⟨((305,10,310),(166,362,-175),(262,-241,-250)),4,4,15⟩
/-- Rotation entry 2377 in the three-prime certificates modulo 29. -/
def o29_2377 : Panels.Entry := ⟨((-319,-158,250),(-58,394,175),(290,-95,310)),4,4,29⟩
/-- Rotation entry 2378 in the three-prime certificates modulo 29. -/
def o29_2378 : Panels.Entry := ⟨((319,-158,250),(58,394,175),(-290,-95,310)),1,1,29⟩
/-- Rotation entry 2379 in the three-prime certificates modulo 29. -/
def o29_2379 : Panels.Entry := ⟨((-305,10,310),(-166,362,-175),(-262,-241,-250)),1,1,18⟩
/-- Rotation entry 2380 in the three-prime certificates modulo 29. -/
def o29_2380 : Panels.Entry := ⟨((-257,-26,350),(130,-410,65),(-326,-143,-250)),2,1,5⟩
/-- Rotation entry 2381 in the three-prime certificates modulo 29. -/
def o29_2381 : Panels.Entry := ⟨((95,-418,74),(-410,-110,-95),(-110,49,418)),1,6,25⟩
/-- Rotation entry 2382 in the three-prime certificates modulo 29. -/
def o29_2382 : Panels.Entry := ⟨((-145,-334,238),(290,-262,-191),(290,95,310)),2,5,30⟩
/-- Rotation entry 2383 in the three-prime certificates modulo 29. -/
def o29_2383 : Panels.Entry := ⟨((-65,250,350),(-430,-46,-47),(10,-353,254)),2,6,9⟩
/-- Rotation entry 2384 in the three-prime certificates modulo 29. -/
def o29_2384 : Panels.Entry := ⟨((143,-26,410),(-326,257,130),(250,350,-65)),3,1,26⟩
/-- Rotation entry 2385 in the three-prime certificates modulo 29. -/
def o29_2385 : Panels.Entry := ⟨((95,-410,110),(74,-95,-418),(418,110,49)),3,2,10⟩
/-- Rotation entry 2386 in the three-prime certificates modulo 29. -/
def o29_2386 : Panels.Entry := ⟨((-175,190,350),(-398,-70,-161),(-14,-385,202)),3,3,26⟩
/-- Rotation entry 2387 in the three-prime certificates modulo 29. -/
def o29_2387 : Panels.Entry := ⟨((319,-58,290),(170,385,-110),(-242,194,305)),4,1,28⟩
/-- Rotation entry 2388 in the three-prime certificates modulo 29. -/
def o29_2388 : Panels.Entry := ⟨((385,-170,-110),(-110,-374,193),(170,143,374)),1,5,7⟩
/-- Rotation entry 2389 in the three-prime certificates modulo 29. -/
def o29_2389 : Panels.Entry := ⟨((95,-110,410),(-46,415,122),(-422,-70,79)),3,2,5⟩
/-- Rotation entry 2390 in the three-prime certificates modulo 29. -/
def o29_2390 : Panels.Entry := ⟨((49,-418,-110),(418,74,-95),(110,-95,410)),3,1,14⟩
/-- Rotation entry 2391 in the three-prime certificates modulo 29. -/
def o29_2391 : Panels.Entry := ⟨((-241,10,362),(-250,310,-175),(-262,-305,-166)),3,2,8⟩
/-- Rotation entry 2392 in the three-prime certificates modulo 29. -/
def o29_2392 : Panels.Entry := ⟨((65,250,350),(430,-46,-47),(-10,-353,254)),3,6,8⟩
/-- Rotation entry 2393 in the three-prime certificates modulo 29. -/
def o29_2393 : Panels.Entry := ⟨((-65,-406,-142),(430,-58,-31),(10,-145,410)),4,6,2⟩
/-- Rotation entry 2394 in the three-prime certificates modulo 29. -/
def o29_2394 : Panels.Entry := ⟨((305,110,290),(194,-385,-58),(-242,-170,319)),1,2,4⟩
/-- Rotation entry 2395 in the three-prime certificates modulo 29. -/
def o29_2395 : Panels.Entry := ⟨((-305,110,290),(-194,-385,-58),(242,-170,319)),4,3,1⟩
/-- Rotation entry 2396 in the three-prime certificates modulo 29. -/
def o29_2396 : Panels.Entry := ⟨((315,-84,288),(180,387,-84),(-240,180,315)),0,5,11⟩
/-- Rotation entry 2397 in the three-prime certificates modulo 29. -/
def o29_2397 : Panels.Entry := ⟨((-165,-72,396),(-360,-165,-180),(180,-396,3)),0,6,11⟩
/-- Rotation entry 2398 in the three-prime certificates modulo 29. -/
def o29_2398 : Panels.Entry := ⟨((-79,-70,422),(122,-415,-46),(410,110,95)),1,3,25⟩
/-- Rotation entry 2399 in the three-prime certificates modulo 29. -/
def o29_2399 : Panels.Entry := ⟨((241,262,250),(-10,305,-310),(-362,166,175)),1,4,25⟩
/-- Rotation entry 2400 in the three-prime certificates modulo 29. -/
def o29_2400 : Panels.Entry := ⟨((145,58,406),(410,-10,-145),(10,-431,58)),1,6,1⟩
/-- Rotation entry 2401 in the three-prime certificates modulo 29. -/
def o29_2401 : Panels.Entry := ⟨((-353,250,-46),(254,350,-47),(-10,65,430)),2,3,5⟩
/-- Rotation entry 2402 in the three-prime certificates modulo 29. -/
def o29_2402 : Panels.Entry := ⟨((65,130,410),(350,-257,26),(-250,-326,143)),3,6,22⟩
/-- Rotation entry 2403 in the three-prime certificates modulo 29. -/
def o29_2403 : Panels.Entry := ⟨((-65,130,410),(350,257,-26),(250,-326,143)),2,6,27⟩
/-- Rotation entry 2404 in the three-prime certificates modulo 29. -/
def o29_2404 : Panels.Entry := ⟨((175,-250,310),(58,-319,-290),(-394,-158,95)),3,4,13⟩
/-- Rotation entry 2405 in the three-prime certificates modulo 29. -/
def o29_2405 : Panels.Entry := ⟨((-385,70,190),(-70,337,-266),(-190,-266,-287)),4,6,26⟩
/-- Rotation entry 2406 in the three-prime certificates modulo 29. -/
def o29_2406 : Panels.Entry := ⟨((-65,-250,350),(130,326,257),(-410,143,26)),4,6,7⟩
/-- Rotation entry 2407 in the three-prime certificates modulo 29. -/
def o29_2407 : Panels.Entry := ⟨((175,190,350),(398,-70,-161),(14,-385,202)),2,2,23⟩
/-- Rotation entry 2408 in the three-prime certificates modulo 29. -/
def o29_2408 : Panels.Entry := ⟨((-95,-410,110),(-74,-95,-418),(-418,110,49)),2,3,7⟩
/-- Rotation entry 2409 in the three-prime certificates modulo 29. -/
def o29_2409 : Panels.Entry := ⟨((-143,-26,410),(326,257,130),(-250,350,-65)),2,4,23⟩
/-- Rotation entry 2410 in the three-prime certificates modulo 29. -/
def o29_2410 : Panels.Entry := ⟨((145,-334,238),(-290,-262,-191),(-290,95,310)),3,5,30⟩
/-- Rotation entry 2411 in the three-prime certificates modulo 29. -/
def o29_2411 : Panels.Entry := ⟨((-95,-418,74),(410,-110,-95),(110,49,418)),4,6,24⟩
/-- Rotation entry 2412 in the three-prime certificates modulo 29. -/
def o29_2412 : Panels.Entry := ⟨((65,-406,-142),(-430,-58,-31),(-10,-145,410)),1,6,3⟩
/-- Rotation entry 2413 in the three-prime certificates modulo 29. -/
def o29_2413 : Panels.Entry := ⟨((-95,-110,410),(46,415,122),(422,-70,79)),2,3,12⟩
/-- Rotation entry 2414 in the three-prime certificates modulo 29. -/
def o29_2414 : Panels.Entry := ⟨((-385,-170,-110),(110,-374,193),(-170,143,374)),4,5,10⟩
/-- Rotation entry 2415 in the three-prime certificates modulo 29. -/
def o29_2415 : Panels.Entry := ⟨((-49,-418,-110),(-418,74,-95),(-110,-95,410)),2,4,19⟩
/-- Rotation entry 2416 in the three-prime certificates modulo 29. -/
def o29_2416 : Panels.Entry := ⟨((-3,-180,-396),(-396,165,-72),(180,360,-165)),0,3,21⟩
/-- Rotation entry 2417 in the three-prime certificates modulo 29. -/
def o29_2417 : Panels.Entry := ⟨((-31,-142,-410),(-58,-406,145),(430,-65,-10)),2,4,25⟩
/-- Rotation entry 2418 in the three-prime certificates modulo 29. -/
def o29_2418 : Panels.Entry := ⟨((241,-130,-338),(-130,-410,65),(338,-65,266)),3,3,12⟩
/-- Rotation entry 2419 in the three-prime certificates modulo 29. -/
def o29_2419 : Panels.Entry := ⟨((95,-158,-394),(-290,-319,58),(310,-250,175)),3,5,21⟩
/-- Rotation entry 2420 in the three-prime certificates modulo 29. -/
def o29_2420 : Panels.Entry := ⟨((-95,-46,-422),(-110,-415,70),(-410,122,79)),3,6,25⟩
/-- Rotation entry 2421 in the three-prime certificates modulo 29. -/
def o29_2421 : Panels.Entry := ⟨((145,406,-58),(10,58,431),(410,-145,10)),2,6,3⟩
/-- Rotation entry 2422 in the three-prime certificates modulo 29. -/
def o29_2422 : Panels.Entry := ⟨((-79,422,70),(-410,-95,110),(-122,46,-415)),2,4,21⟩
/-- Rotation entry 2423 in the three-prime certificates modulo 29. -/
def o29_2423 : Panels.Entry := ⟨((79,422,70),(410,-95,110),(122,46,-415)),3,1,28⟩
/-- Rotation entry 2424 in the three-prime certificates modulo 29. -/
def o29_2424 : Panels.Entry := ⟨((385,-194,-58),(170,242,319),(110,305,-290)),2,6,1⟩
/-- Rotation entry 2425 in the three-prime certificates modulo 29. -/
def o29_2425 : Panels.Entry := ⟨((415,-10,-130),(10,-430,65),(-130,-65,-410)),4,0,8⟩
/-- Rotation entry 2426 in the three-prime certificates modulo 29. -/
def o29_2426 : Panels.Entry := ⟨((315,-180,-240),(288,84,315),(-84,-387,180)),0,1,23⟩
/-- Rotation entry 2427 in the three-prime certificates modulo 29. -/
def o29_2427 : Panels.Entry := ⟨((-175,-310,-250),(-394,95,158),(-58,290,-319)),1,2,16⟩
/-- Rotation entry 2428 in the three-prime certificates modulo 29. -/
def o29_2428 : Panels.Entry := ⟨((319,-290,-58),(-250,-310,175),(-158,-95,-394)),2,2,9⟩
/-- Rotation entry 2429 in the three-prime certificates modulo 29. -/
def o29_2429 : Panels.Entry := ⟨((175,-398,14),(350,161,202),(190,70,-385)),2,6,6⟩
/-- Rotation entry 2430 in the three-prime certificates modulo 29. -/
def o29_2430 : Panels.Entry := ⟨((-65,10,-430),(-250,353,46),(-350,-254,47)),2,6,13⟩
/-- Rotation entry 2431 in the three-prime certificates modulo 29. -/
def o29_2431 : Panels.Entry := ⟨((143,-26,-410),(250,350,65),(-326,257,-130)),4,1,25⟩
/-- Rotation entry 2432 in the three-prime certificates modulo 29. -/
def o29_2432 : Panels.Entry := ⟨((-145,-290,-290),(-238,-191,310),(334,-262,95)),4,4,27⟩
/-- Rotation entry 2433 in the three-prime certificates modulo 29. -/
def o29_2433 : Panels.Entry := ⟨((-305,-166,-262),(-10,-362,241),(310,-175,-250)),4,6,25⟩
/-- Rotation entry 2434 in the three-prime certificates modulo 29. -/
def o29_2434 : Panels.Entry := ⟨((-65,-350,-250),(-410,-26,143),(130,-257,326)),2,6,11⟩
/-- Rotation entry 2435 in the three-prime certificates modulo 29. -/
def o29_2435 : Panels.Entry := ⟨((3,-180,-396),(396,165,-72),(-180,360,-165)),0,2,28⟩
/-- Rotation entry 2436 in the three-prime certificates modulo 29. -/
def o29_2436 : Panels.Entry := ⟨((-241,-130,-338),(130,-410,65),(-338,-65,266)),2,2,5⟩
/-- Rotation entry 2437 in the three-prime certificates modulo 29. -/
def o29_2437 : Panels.Entry := ⟨((-353,250,-46),(254,350,-47),(10,-65,-430)),2,3,5⟩
/-- Rotation entry 2438 in the three-prime certificates modulo 29. -/
def o29_2438 : Panels.Entry := ⟨((-95,-158,-394),(290,-319,58),(-310,-250,175)),2,5,28⟩
/-- Rotation entry 2439 in the three-prime certificates modulo 29. -/
def o29_2439 : Panels.Entry := ⟨((31,-142,-410),(58,-406,145),(-430,-65,-10)),3,1,24⟩
/-- Rotation entry 2440 in the three-prime certificates modulo 29. -/
def o29_2440 : Panels.Entry := ⟨((-95,418,74),(410,110,-95),(-110,49,-418)),2,5,26⟩
/-- Rotation entry 2441 in the three-prime certificates modulo 29. -/
def o29_2441 : Panels.Entry := ⟨((-385,-194,-58),(-170,242,319),(-110,305,-290)),3,6,4⟩
/-- Rotation entry 2442 in the three-prime certificates modulo 29. -/
def o29_2442 : Panels.Entry := ⟨((95,-46,-422),(110,-415,70),(410,122,79)),2,6,24⟩
/-- Rotation entry 2443 in the three-prime certificates modulo 29. -/
def o29_2443 : Panels.Entry := ⟨((-431,58,-10),(58,406,-145),(-10,-145,-410)),2,4,2⟩
/-- Rotation entry 2444 in the three-prime certificates modulo 29. -/
def o29_2444 : Panels.Entry := ⟨((-415,-10,-130),(-10,-430,65),(130,-65,-410)),1,0,9⟩
/-- Rotation entry 2445 in the three-prime certificates modulo 29. -/
def o29_2445 : Panels.Entry := ⟨((-315,-180,-240),(-288,84,315),(84,-387,180)),0,4,26⟩
/-- Rotation entry 2446 in the three-prime certificates modulo 29. -/
def o29_2446 : Panels.Entry := ⟨((145,-290,-290),(238,-191,310),(-334,-262,95)),1,1,22⟩
/-- Rotation entry 2447 in the three-prime certificates modulo 29. -/
def o29_2447 : Panels.Entry := ⟨((305,-166,-262),(10,-362,241),(-310,-175,-250)),1,6,24⟩
/-- Rotation entry 2448 in the three-prime certificates modulo 29. -/
def o29_2448 : Panels.Entry := ⟨((-319,-290,-58),(250,-310,175),(158,-95,-394)),3,3,8⟩
/-- Rotation entry 2449 in the three-prime certificates modulo 29. -/
def o29_2449 : Panels.Entry := ⟨((-175,-398,14),(-350,161,202),(-190,70,-385)),3,6,11⟩
/-- Rotation entry 2450 in the three-prime certificates modulo 29. -/
def o29_2450 : Panels.Entry := ⟨((65,10,-430),(250,353,46),(350,-254,47)),3,6,20⟩
/-- Rotation entry 2451 in the three-prime certificates modulo 29. -/
def o29_2451 : Panels.Entry := ⟨((175,-310,-250),(394,95,158),(58,290,-319)),4,3,17⟩
/-- Rotation entry 2452 in the three-prime certificates modulo 29. -/
def o29_2452 : Panels.Entry := ⟨((65,-350,-250),(410,-26,143),(-130,-257,326)),3,6,6⟩
/-- Rotation entry 2453 in the three-prime certificates modulo 29. -/
def o29_2453 : Panels.Entry := ⟨((435,0,0),(0,-348,-261),(0,-261,348)),0,6,0⟩
/-- Rotation entry 2454 in the three-prime certificates modulo 29. -/
def o29_2454 : Panels.Entry := ⟨((45,240,360),(-240,315,-180),(360,180,-165)),0,0,7⟩
/-- Rotation entry 2455 in the three-prime certificates modulo 29. -/
def o29_2455 : Panels.Entry := ⟨((315,240,180),(-180,360,-165),(-240,45,360)),0,0,28⟩
/-- Rotation entry 2456 in the three-prime certificates modulo 29. -/
def o29_2456 : Panels.Entry := ⟨((415,70,-110),(-110,385,-170),(70,190,385)),1,0,13⟩
/-- Rotation entry 2457 in the three-prime certificates modulo 29. -/
def o29_2457 : Panels.Entry := ⟨((95,290,310),(-110,-290,305),(410,-145,10)),2,0,3⟩
/-- Rotation entry 2458 in the three-prime certificates modulo 29. -/
def o29_2458 : Panels.Entry := ⟨((175,190,350),(-310,-175,250),(250,-350,65)),2,0,23⟩
/-- Rotation entry 2459 in the three-prime certificates modulo 29. -/
def o29_2459 : Panels.Entry := ⟨((65,250,350),(-350,-175,190),(250,-310,175)),3,0,8⟩
/-- Rotation entry 2460 in the three-prime certificates modulo 29. -/
def o29_2460 : Panels.Entry := ⟨((385,110,-170),(-190,70,-385),(-70,415,110)),3,0,11⟩
/-- Rotation entry 2461 in the three-prime certificates modulo 29. -/
def o29_2461 : Panels.Entry := ⟨((415,-70,-110),(-110,-385,-170),(70,-190,385)),3,0,19⟩
/-- Rotation entry 2462 in the three-prime certificates modulo 29. -/
def o29_2462 : Panels.Entry := ⟨((65,130,410),(-10,415,-130),(430,-10,-65)),3,0,22⟩
/-- Rotation entry 2463 in the three-prime certificates modulo 29. -/
def o29_2463 : Panels.Entry := ⟨((145,410,10),(-290,110,-305),(290,-95,-310)),3,0,30⟩
/-- Rotation entry 2464 in the three-prime certificates modulo 29. -/
def o29_2464 : Panels.Entry := ⟨((175,-190,350),(-310,175,250),(250,350,65)),4,0,25⟩
/-- Rotation entry 2465 in the three-prime certificates modulo 29. -/
def o29_2465 : Panels.Entry := ⟨((429,72,0),(0,0,-435),(72,-429,0)),0,1,4⟩
/-- Rotation entry 2466 in the three-prime certificates modulo 29. -/
def o29_2466 : Panels.Entry := ⟨((189,252,300),(-348,261,0),(-180,-240,315)),0,1,13⟩
/-- Rotation entry 2467 in the three-prime certificates modulo 29. -/
def o29_2467 : Panels.Entry := ⟨((387,-84,180),(-180,-315,240),(84,-288,-315)),0,1,18⟩
/-- Rotation entry 2468 in the three-prime certificates modulo 29. -/
def o29_2468 : Panels.Entry := ⟨((315,-180,240),(-84,-387,-180),(288,84,-315)),0,1,24⟩
/-- Rotation entry 2469 in the three-prime certificates modulo 29. -/
def o29_2469 : Panels.Entry := ⟨((189,-180,348),(-252,240,261),(300,315,0)),0,3,4⟩
/-- Rotation entry 2470 in the three-prime certificates modulo 29. -/
def o29_2470 : Panels.Entry := ⟨((261,240,252),(-348,180,189),(0,315,-300)),0,3,30⟩
/-- Rotation entry 2471 in the three-prime certificates modulo 29. -/
def o29_2471 : Panels.Entry := ⟨((381,-108,180),(108,-219,-360),(180,360,-165)),0,4,21⟩
/-- Rotation entry 2472 in the three-prime certificates modulo 29. -/
def o29_2472 : Panels.Entry := ⟨((261,252,-240),(0,-300,-315),(348,-189,180)),0,4,30⟩
/-- Rotation entry 2473 in the three-prime certificates modulo 29. -/
def o29_2473 : Panels.Entry := ⟨((315,300,0),(-180,189,-348),(240,-252,-261)),0,5,1⟩
/-- Rotation entry 2474 in the three-prime certificates modulo 29. -/
def o29_2474 : Panels.Entry := ⟨((315,0,300),(-240,-261,252),(-180,348,189)),0,5,2⟩
/-- Rotation entry 2475 in the three-prime certificates modulo 29. -/
def o29_2475 : Panels.Entry := ⟨((165,72,396),(-360,-165,180),(180,-396,-3)),0,5,12⟩
/-- Rotation entry 2476 in the three-prime certificates modulo 29. -/
def o29_2476 : Panels.Entry := ⟨((315,-180,-240),(0,-348,261),(300,189,252)),0,5,23⟩
/-- Rotation entry 2477 in the three-prime certificates modulo 29. -/
def o29_2477 : Panels.Entry := ⟨((305,290,110),(-242,319,-170),(-194,58,385)),1,1,3⟩
/-- Rotation entry 2478 in the three-prime certificates modulo 29. -/
def o29_2478 : Panels.Entry := ⟨((257,26,350),(-326,-143,250),(130,-410,-65)),1,1,6⟩
/-- Rotation entry 2479 in the three-prime certificates modulo 29. -/
def o29_2479 : Panels.Entry := ⟨((305,-310,-10),(-86,-98,415),(298,289,130)),1,1,20⟩
/-- Rotation entry 2480 in the three-prime certificates modulo 29. -/
def o29_2480 : Panels.Entry := ⟨((143,374,170),(-374,193,-110),(170,110,-385)),1,1,23⟩
/-- Rotation entry 2481 in the three-prime certificates modulo 29. -/
def o29_2481 : Panels.Entry := ⟨((319,-158,250),(-290,-95,310),(58,394,175)),1,1,29⟩
/-- Rotation entry 2482 in the three-prime certificates modulo 29. -/
def o29_2482 : Panels.Entry := ⟨((385,-110,-170),(-58,290,-319),(194,305,242)),1,2,5⟩
/-- Rotation entry 2483 in the three-prime certificates modulo 29. -/
def o29_2483 : Panels.Entry := ⟨((353,-250,-46),(-10,65,-430),(254,350,47)),1,2,6⟩
/-- Rotation entry 2484 in the three-prime certificates modulo 29. -/
def o29_2484 : Panels.Entry := ⟨((175,310,250),(-394,95,158),(58,-290,319)),1,2,16⟩
/-- Rotation entry 2485 in the three-prime certificates modulo 29. -/
def o29_2485 : Panels.Entry := ⟨((367,130,-194),(110,-415,-70),(206,-10,383)),1,2,23⟩
/-- Rotation entry 2486 in the three-prime certificates modulo 29. -/
def o29_2486 : Panels.Entry := ⟨((239,350,98),(-350,190,175),(98,-175,386)),1,3,12⟩
/-- Rotation entry 2487 in the three-prime certificates modulo 29. -/
def o29_2487 : Panels.Entry := ⟨((241,-338,130),(-130,65,410),(338,266,65)),1,4,9⟩
/-- Rotation entry 2488 in the three-prime certificates modulo 29. -/
def o29_2488 : Panels.Entry := ⟨((415,-86,-98),(-130,-298,-289),(-10,305,-310)),1,5,25⟩
/-- Rotation entry 2489 in the three-prime certificates modulo 29. -/
def o29_2489 : Panels.Entry := ⟨((431,-10,58),(10,-410,-145),(58,145,-406)),2,2,4⟩
/-- Rotation entry 2490 in the three-prime certificates modulo 29. -/
def o29_2490 : Panels.Entry := ⟨((241,250,-262),(-10,-310,-305),(362,-175,166)),2,2,21⟩
/-- Rotation entry 2491 in the three-prime certificates modulo 29. -/
def o29_2491 : Panels.Entry := ⟨((161,350,202),(-398,175,14),(70,190,-385)),2,3,14⟩
/-- Rotation entry 2492 in the three-prime certificates modulo 29. -/
def o29_2492 : Panels.Entry := ⟨((415,-110,-70),(-46,95,-422),(122,410,79)),2,3,16⟩
/-- Rotation entry 2493 in the three-prime certificates modulo 29. -/
def o29_2493 : Panels.Entry := ⟨((65,410,130),(-266,-65,338),(338,-130,241)),2,3,25⟩
/-- Rotation entry 2494 in the three-prime certificates modulo 29. -/
def o29_2494 : Panels.Entry := ⟨((383,-70,-194),(10,415,-130),(206,110,367)),2,3,27⟩
/-- Rotation entry 2495 in the three-prime certificates modulo 29. -/
def o29_2495 : Panels.Entry := ⟨((289,298,-130),(-310,305,10),(98,86,415)),2,4,12⟩
/-- Rotation entry 2496 in the three-prime certificates modulo 29. -/
def o29_2496 : Panels.Entry := ⟨((385,70,-190),(-202,161,-350),(14,398,175)),2,4,24⟩
/-- Rotation entry 2497 in the three-prime certificates modulo 29. -/
def o29_2497 : Panels.Entry := ⟨((175,394,-58),(-250,158,319),(310,-95,290)),2,5,4⟩
/-- Rotation entry 2498 in the three-prime certificates modulo 29. -/
def o29_2498 : Panels.Entry := ⟨((385,-110,170),(110,-193,-374),(170,374,-143)),2,5,6⟩
/-- Rotation entry 2499 in the three-prime certificates modulo 29. -/
def o29_2499 : Panels.Entry := ⟨((367,206,-110),(-130,10,-415),(-194,383,70)),3,1,15⟩
/-- Rotation entry 2500 in the three-prime certificates modulo 29. -/
def o29_2500 : Panels.Entry := ⟨((385,-70,190),(14,-398,-175),(-202,-161,350)),3,1,25⟩
/-- Rotation entry 2501 in the three-prime certificates modulo 29. -/
def o29_2501 : Panels.Entry := ⟨((287,190,266),(-266,-70,337),(-190,385,-70)),3,2,9⟩
/-- Rotation entry 2502 in the three-prime certificates modulo 29. -/
def o29_2502 : Panels.Entry := ⟨((143,250,326),(26,-350,257),(410,-65,-130)),3,3,15⟩
/-- Rotation entry 2503 in the three-prime certificates modulo 29. -/
def o29_2503 : Panels.Entry := ⟨((241,362,10),(-250,175,-310),(262,-166,-305)),3,4,6⟩
/-- Rotation entry 2504 in the three-prime certificates modulo 29. -/
def o29_2504 : Panels.Entry := ⟨((353,250,46),(-254,350,47),(10,65,-430)),4,3,11⟩
/-- Rotation entry 2505 in the three-prime certificates modulo 29. -/
def o29_2505 : Panels.Entry := ⟨((289,-310,98),(-130,10,415),(298,305,86)),4,3,16⟩
/-- Rotation entry 2506 in the three-prime certificates modulo 29. -/
def o29_2506 : Panels.Entry := ⟨((415,110,-70),(-46,-95,-422),(122,-410,79)),4,3,18⟩
/-- Rotation entry 2507 in the three-prime certificates modulo 29. -/
def o29_2507 : Panels.Entry := ⟨((383,70,-194),(10,-415,-130),(206,-110,367)),4,3,21⟩
/-- Rotation entry 2508 in the three-prime certificates modulo 29. -/
def o29_2508 : Panels.Entry := ⟨((145,290,290),(-334,-95,262),(238,-310,191)),4,3,24⟩
/-- Rotation entry 2509 in the three-prime certificates modulo 29. -/
def o29_2509 : Panels.Entry := ⟨((257,-326,130),(26,-143,-410),(350,250,-65)),4,4,17⟩
/-- Rotation entry 2510 in the three-prime certificates modulo 29. -/
def o29_2510 : Panels.Entry := ⟨((145,290,290),(-290,290,-145),(-290,-145,290)),4,0,0⟩
/-- Rotation entry 2511 in the three-prime certificates modulo 29. -/
def o29_2511 : Panels.Entry := ⟨((435,0,0),(0,348,-261),(0,261,348)),0,5,0⟩
/-- Rotation entry 2512 in the three-prime certificates modulo 29. -/
def o29_2512 : Panels.Entry := ⟨((319,58,290),(290,-145,-290),(-58,-406,145)),2,4,0⟩
/-- Rotation entry 2513 in the three-prime certificates modulo 29. -/
def o29_2513 : Panels.Entry := ⟨((145,290,-290),(-406,145,-58),(58,290,319)),3,2,0⟩
/-- Rotation entry 2514 in the three-prime certificates modulo 29. -/
def o29_2514 : Panels.Entry := ⟨((315,300,0),(-300,315,0),(0,0,435)),0,0,1⟩
/-- Rotation entry 2515 in the three-prime certificates modulo 29. -/
def o29_2515 : Panels.Entry := ⟨((-45,240,360),(-240,-315,180),(-360,180,-165)),0,0,10⟩
/-- Rotation entry 2516 in the three-prime certificates modulo 29. -/
def o29_2516 : Panels.Entry := ⟨((-165,180,360),(-180,315,-240),(360,240,45)),0,0,15⟩
/-- Rotation entry 2517 in the three-prime certificates modulo 29. -/
def o29_2517 : Panels.Entry := ⟨((315,-240,180),(240,45,-360),(180,360,165)),0,0,22⟩
/-- Rotation entry 2518 in the three-prime certificates modulo 29. -/
def o29_2518 : Panels.Entry := ⟨((435,0,0),(0,-315,300),(0,300,315)),0,0,30⟩
/-- Rotation entry 2519 in the three-prime certificates modulo 29. -/
def o29_2519 : Panels.Entry := ⟨((415,70,110),(110,-385,-170),(70,190,-385)),2,0,14⟩
/-- Rotation entry 2520 in the three-prime certificates modulo 29. -/
def o29_2520 : Panels.Entry := ⟨((-65,130,410),(10,415,-130),(430,10,65)),2,0,27⟩
/-- Rotation entry 2521 in the three-prime certificates modulo 29. -/
def o29_2521 : Panels.Entry := ⟨((-95,290,310),(-410,-145,10),(-110,290,-305)),3,0,2⟩
/-- Rotation entry 2522 in the three-prime certificates modulo 29. -/
def o29_2522 : Panels.Entry := ⟨((385,170,-110),(190,-385,70),(70,110,415)),3,0,9⟩
/-- Rotation entry 2523 in the three-prime certificates modulo 29. -/
def o29_2523 : Panels.Entry := ⟨((415,-130,10),(-130,-410,65),(10,65,430)),3,0,12⟩
/-- Rotation entry 2524 in the three-prime certificates modulo 29. -/
def o29_2524 : Panels.Entry := ⟨((-65,-10,430),(-410,-130,-65),(-130,415,-10)),3,0,20⟩
/-- Rotation entry 2525 in the three-prime certificates modulo 29. -/
def o29_2525 : Panels.Entry := ⟨((-219,108,360),(-108,381,-180),(360,180,165)),0,1,8⟩
/-- Rotation entry 2526 in the three-prime certificates modulo 29. -/
def o29_2526 : Panels.Entry := ⟨((381,108,180),(108,219,-360),(180,-360,-165)),0,1,27⟩
/-- Rotation entry 2527 in the three-prime certificates modulo 29. -/
def o29_2527 : Panels.Entry := ⟨((261,0,348),(240,-315,-180),(-252,-300,189)),0,2,8⟩
/-- Rotation entry 2528 in the three-prime certificates modulo 29. -/
def o29_2528 : Panels.Entry := ⟨((189,-300,252),(348,0,-261),(180,315,240)),0,2,17⟩
/-- Rotation entry 2529 in the three-prime certificates modulo 29. -/
def o29_2529 : Panels.Entry := ⟨((165,360,-180),(-72,-165,-396),(396,-180,3)),0,2,19⟩
/-- Rotation entry 2530 in the three-prime certificates modulo 29. -/
def o29_2530 : Panels.Entry := ⟨((387,180,-84),(84,-315,-288),(-180,240,-315)),0,2,20⟩
/-- Rotation entry 2531 in the three-prime certificates modulo 29. -/
def o29_2531 : Panels.Entry := ⟨((333,240,144),(144,45,-408),(-240,360,-45)),0,2,25⟩
/-- Rotation entry 2532 in the three-prime certificates modulo 29. -/
def o29_2532 : Panels.Entry := ⟨((429,0,-72),(0,-435,0),(-72,0,-429)),0,3,2⟩
/-- Rotation entry 2533 in the three-prime certificates modulo 29. -/
def o29_2533 : Panels.Entry := ⟨((3,396,180),(-396,-72,165),(-180,165,-360)),0,4,23⟩
/-- Rotation entry 2534 in the three-prime certificates modulo 29. -/
def o29_2534 : Panels.Entry := ⟨((3,396,-180),(180,-165,-360),(396,72,165)),0,4,24⟩
/-- Rotation entry 2535 in the three-prime certificates modulo 29. -/
def o29_2535 : Panels.Entry := ⟨((315,180,240),(288,-84,-315),(-84,387,-180)),0,4,26⟩
/-- Rotation entry 2536 in the three-prime certificates modulo 29. -/
def o29_2536 : Panels.Entry := ⟨((143,410,26),(-326,130,-257),(250,-65,-350)),1,3,27⟩
/-- Rotation entry 2537 in the three-prime certificates modulo 29. -/
def o29_2537 : Panels.Entry := ⟨((-79,122,410),(-422,46,-95),(-70,-415,110)),1,4,5⟩
/-- Rotation entry 2538 in the three-prime certificates modulo 29. -/
def o29_2538 : Panels.Entry := ⟨((305,-10,310),(86,-415,-98),(-298,-130,289)),2,3,17⟩
/-- Rotation entry 2539 in the three-prime certificates modulo 29. -/
def o29_2539 : Panels.Entry := ⟨((367,130,194),(110,-415,70),(-206,10,383)),2,3,24⟩
/-- Rotation entry 2540 in the three-prime certificates modulo 29. -/
def o29_2540 : Panels.Entry := ⟨((145,-290,290),(-334,95,262),(238,310,191)),2,3,26⟩
/-- Rotation entry 2541 in the three-prime certificates modulo 29. -/
def o29_2541 : Panels.Entry := ⟨((-271,322,110),(-178,-254,305),(290,145,290)),3,1,16⟩
/-- Rotation entry 2542 in the three-prime certificates modulo 29. -/
def o29_2542 : Panels.Entry := ⟨((319,242,-170),(-58,-194,-385),(-290,305,-110)),3,1,29⟩
/-- Rotation entry 2543 in the three-prime certificates modulo 29. -/
def o29_2543 : Panels.Entry := ⟨((-145,10,410),(58,-430,31),(406,65,142)),3,3,29⟩
/-- Rotation entry 2544 in the three-prime certificates modulo 29. -/
def o29_2544 : Panels.Entry := ⟨((305,-290,110),(194,58,-385),(242,319,170)),3,4,3⟩
/-- Rotation entry 2545 in the three-prime certificates modulo 29. -/
def o29_2545 : Panels.Entry := ⟨((-145,290,290),(290,-145,290),(290,290,-145)),1,0,0⟩
/-- Rotation entry 2546 in the three-prime certificates modulo 29. -/
def o29_2546 : Panels.Entry := ⟨((261,348,0),(348,-261,0),(0,0,-435)),0,1,0⟩
/-- Rotation entry 2547 in the three-prime certificates modulo 29. -/
def o29_2547 : Panels.Entry := ⟨((385,-70,190),(-170,110,385),(-110,-415,70)),3,0,25⟩
/-- Rotation entry 2548 in the three-prime certificates modulo 29. -/
def o29_2548 : Panels.Entry := ⟨((261,-240,252),(-348,-180,189),(0,-315,-300)),0,3,29⟩
/-- Rotation entry 2549 in the three-prime certificates modulo 29. -/
def o29_2549 : Panels.Entry := ⟨((165,180,-360),(72,-396,-165),(396,-3,180)),0,4,17⟩
/-- Rotation entry 2550 in the three-prime certificates modulo 29. -/
def o29_2550 : Panels.Entry := ⟨((319,-290,-58),(-158,-95,-394),(250,310,-175)),2,2,9⟩
/-- Rotation entry 2551 in the three-prime certificates modulo 29. -/
def o29_2551 : Panels.Entry := ⟨((239,350,-98),(-98,175,386),(350,-190,175)),2,2,11⟩
/-- Rotation entry 2552 in the three-prime certificates modulo 29. -/
def o29_2552 : Panels.Entry := ⟨((305,10,-310),(-166,-362,-175),(262,-241,250)),3,4,16⟩
/-- Rotation entry 2553 in the three-prime certificates modulo 29. -/
def o29_2553 : Panels.Entry := ⟨((145,-290,290),(-290,-290,-145),(-290,145,290)),2,0,0⟩
/-- Rotation entry 2554 in the three-prime certificates modulo 29. -/
def o29_2554 : Panels.Entry := ⟨((165,-360,180),(360,45,-240),(180,240,315)),0,0,14⟩
/-- Rotation entry 2555 in the three-prime certificates modulo 29. -/
def o29_2555 : Panels.Entry := ⟨((49,110,418),(110,-410,95),(-418,-95,74)),3,3,16⟩
/-- Rotation entry 2556 in the three-prime certificates modulo 29. -/
def o29_2556 : Panels.Entry := ⟨((45,360,240),(408,45,-144),(144,-240,333)),0,3,5⟩
/-- Rotation entry 2557 in the three-prime certificates modulo 29. -/
def o29_2557 : Panels.Entry := ⟨((319,58,290),(-58,-406,145),(290,-145,-290)),2,4,0⟩
/-- Rotation entry 2558 in the three-prime certificates modulo 29. -/
def o29_2558 : Panels.Entry := ⟨((145,-58,406),(-290,-319,58),(290,-290,-145)),3,5,0⟩
/-- Rotation entry 2559 in the three-prime certificates modulo 29. -/
def o29_2559 : Panels.Entry := ⟨((315,-300,0),(-300,-315,0),(0,0,435)),0,0,4⟩
/-- Rotation entry 2560 in the three-prime certificates modulo 29. -/
def o29_2560 : Panels.Entry := ⟨((165,360,180),(180,-240,315),(360,-45,-240)),0,0,20⟩
/-- Rotation entry 2561 in the three-prime certificates modulo 29. -/
def o29_2561 : Panels.Entry := ⟨((315,-240,180),(-180,-360,-165),(-240,-45,360)),0,0,22⟩
/-- Rotation entry 2562 in the three-prime certificates modulo 29. -/
def o29_2562 : Panels.Entry := ⟨((385,-110,-170),(-190,-70,-385),(-70,-415,110)),1,0,5⟩
/-- Rotation entry 2563 in the three-prime certificates modulo 29. -/
def o29_2563 : Panels.Entry := ⟨((385,70,190),(-170,-110,385),(-110,415,70)),1,0,23⟩
/-- Rotation entry 2564 in the three-prime certificates modulo 29. -/
def o29_2564 : Panels.Entry := ⟨((415,70,110),(-70,-190,385),(-110,385,170)),2,0,14⟩
/-- Rotation entry 2565 in the three-prime certificates modulo 29. -/
def o29_2565 : Panels.Entry := ⟨((381,108,180),(-180,360,165),(-108,-219,360)),0,1,27⟩
/-- Rotation entry 2566 in the three-prime certificates modulo 29. -/
def o29_2566 : Panels.Entry := ⟨((261,-252,-240),(0,300,-315),(348,189,180)),0,1,29⟩
/-- Rotation entry 2567 in the three-prime certificates modulo 29. -/
def o29_2567 : Panels.Entry := ⟨((315,240,-180),(-84,-180,-387),(-288,315,-84)),0,2,27⟩
/-- Rotation entry 2568 in the three-prime certificates modulo 29. -/
def o29_2568 : Panels.Entry := ⟨((165,-180,360),(-180,-381,-108),(360,-108,-219)),0,5,16⟩
/-- Rotation entry 2569 in the three-prime certificates modulo 29. -/
def o29_2569 : Panels.Entry := ⟨((353,-46,-250),(-254,-47,-350),(-10,-430,65)),1,1,9⟩
/-- Rotation entry 2570 in the three-prime certificates modulo 29. -/
def o29_2570 : Panels.Entry := ⟨((257,326,-130),(-350,250,-65),(-26,-143,-410)),1,1,16⟩
/-- Rotation entry 2571 in the three-prime certificates modulo 29. -/
def o29_2571 : Panels.Entry := ⟨((145,10,-410),(58,-431,10),(406,58,145)),1,1,30⟩
/-- Rotation entry 2572 in the three-prime certificates modulo 29. -/
def o29_2572 : Panels.Entry := ⟨((319,-290,58),(-250,-310,-175),(-158,-95,394)),1,3,10⟩
/-- Rotation entry 2573 in the three-prime certificates modulo 29. -/
def o29_2573 : Panels.Entry := ⟨((143,-250,326),(26,350,257),(410,65,-130)),1,3,17⟩
/-- Rotation entry 2574 in the three-prime certificates modulo 29. -/
def o29_2574 : Panels.Entry := ⟨((319,-170,-242),(58,385,-194),(290,110,305)),1,3,29⟩
/-- Rotation entry 2575 in the three-prime certificates modulo 29. -/
def o29_2575 : Panels.Entry := ⟨((145,238,334),(-290,-191,262),(-290,310,-95)),1,5,30⟩
/-- Rotation entry 2576 in the three-prime certificates modulo 29. -/
def o29_2576 : Panels.Entry := ⟨((257,26,-350),(-130,410,-65),(326,143,250)),2,1,5⟩
/-- Rotation entry 2577 in the three-prime certificates modulo 29. -/
def o29_2577 : Panels.Entry := ⟨((257,326,130),(26,143,-410),(350,-250,-65)),2,1,15⟩
/-- Rotation entry 2578 in the three-prime certificates modulo 29. -/
def o29_2578 : Panels.Entry := ⟨((367,-110,206),(-194,70,383),(-130,-415,10)),2,2,13⟩
/-- Rotation entry 2579 in the three-prime certificates modulo 29. -/
def o29_2579 : Panels.Entry := ⟨((353,-250,46),(-254,-350,47),(10,-65,-430)),2,3,5⟩
/-- Rotation entry 2580 in the three-prime certificates modulo 29. -/
def o29_2580 : Panels.Entry := ⟨((289,310,98),(-130,-10,415),(298,-305,86)),2,3,18⟩
/-- Rotation entry 2581 in the three-prime certificates modulo 29. -/
def o29_2581 : Panels.Entry := ⟨((79,410,-122),(-70,-110,-415),(422,-95,-46)),3,3,9⟩
/-- Rotation entry 2582 in the three-prime certificates modulo 29. -/
def o29_2582 : Panels.Entry := ⟨((305,-290,110),(-242,-319,-170),(-194,-58,385)),3,4,3⟩
/-- Rotation entry 2583 in the three-prime certificates modulo 29. -/
def o29_2583 : Panels.Entry := ⟨((305,310,-10),(-86,98,415),(298,-289,130)),3,4,14⟩
/-- Rotation entry 2584 in the three-prime certificates modulo 29. -/
def o29_2584 : Panels.Entry := ⟨((353,-254,-10),(-250,-350,65),(46,47,430)),3,4,26⟩
/-- Rotation entry 2585 in the three-prime certificates modulo 29. -/
def o29_2585 : Panels.Entry := ⟨((65,-250,350),(350,-175,-190),(250,310,175)),1,0,10⟩
/-- Rotation entry 2586 in the three-prime certificates modulo 29. -/
def o29_2586 : Panels.Entry := ⟨((-95,410,-110),(-310,10,305),(290,145,290)),3,0,10⟩
/-- Rotation entry 2587 in the three-prime certificates modulo 29. -/
def o29_2587 : Panels.Entry := ⟨((333,-240,-144),(144,-45,408),(240,360,-45)),0,3,24⟩
/-- Rotation entry 2588 in the three-prime certificates modulo 29. -/
def o29_2588 : Panels.Entry := ⟨((95,410,110),(-422,79,70),(-46,122,-415)),1,1,8⟩
/-- Rotation entry 2589 in the three-prime certificates modulo 29. -/
def o29_2589 : Panels.Entry := ⟨((241,-362,-10),(250,175,-310),(262,166,305)),2,1,11⟩
/-- Rotation entry 2590 in the three-prime certificates modulo 29. -/
def o29_2590 : Panels.Entry := ⟨((191,-310,238),(-290,-290,-145),(262,-95,-334)),2,2,12⟩
/-- Rotation entry 2591 in the three-prime certificates modulo 29. -/
def o29_2591 : Panels.Entry := ⟨((239,-350,98),(-350,-190,175),(98,175,386)),3,3,6⟩
/-- Rotation entry 2592 in the three-prime certificates modulo 29. -/
def o29_2592 : Panels.Entry := ⟨((261,348,0),(0,0,435),(-348,261,0)),0,1,0⟩
/-- Rotation entry 2593 in the three-prime certificates modulo 29. -/
def o29_2593 : Panels.Entry := ⟨((165,-360,180),(180,240,315),(360,45,-240)),0,0,14⟩
/-- Rotation entry 2594 in the three-prime certificates modulo 29. -/
def o29_2594 : Panels.Entry := ⟨((415,10,130),(10,430,-65),(-130,65,410)),1,0,9⟩
/-- Rotation entry 2595 in the three-prime certificates modulo 29. -/
def o29_2595 : Panels.Entry := ⟨((65,-250,350),(-350,175,190),(250,310,175)),1,0,10⟩
/-- Rotation entry 2596 in the three-prime certificates modulo 29. -/
def o29_2596 : Panels.Entry := ⟨((145,-410,10),(-290,-110,-305),(290,95,-310)),1,0,29⟩
/-- Rotation entry 2597 in the three-prime certificates modulo 29. -/
def o29_2597 : Panels.Entry := ⟨((45,240,-360),(24,360,243),(432,-45,24)),0,3,8⟩
/-- Rotation entry 2598 in the three-prime certificates modulo 29. -/
def o29_2598 : Panels.Entry := ⟨((45,-240,-360),(24,-360,243),(432,45,24)),0,3,10⟩
/-- Rotation entry 2599 in the three-prime certificates modulo 29. -/
def o29_2599 : Panels.Entry := ⟨((241,-362,10),(-250,-175,-310),(262,166,-305)),1,1,12⟩

end Sun273568.Triples
