/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs
public import LeanPool.SunFourSquareCubic.A273568Field17

/-! # Triple Moves17 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Rotation entry 0 in the three-prime certificates modulo 17. -/
def o17_0 : Panels.Entry := ⟨((85,170,170),(-170,-85,170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 1 in the three-prime certificates modulo 17. -/
def o17_1 : Panels.Entry := ⟨((153,204,0),(-204,153,0),(0,0,255)),0,1,0⟩
/-- Rotation entry 2 in the three-prime certificates modulo 17. -/
def o17_2 : Panels.Entry := ⟨((255,0,0),(0,-153,-204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 3 in the three-prime certificates modulo 17. -/
def o17_3 : Panels.Entry := ⟨((5,110,230),(-170,-170,85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 4 in the three-prime certificates modulo 17. -/
def o17_4 : Panels.Entry := ⟨((245,-70,-10),(-70,-235,-70),(-10,-70,245)),1,0,15⟩
/-- Rotation entry 5 in the three-prime certificates modulo 17. -/
def o17_5 : Panels.Entry := ⟨((245,70,-10),(10,-70,-245),(-70,235,-70)),3,0,9⟩
/-- Rotation entry 6 in the three-prime certificates modulo 17. -/
def o17_6 : Panels.Entry := ⟨((245,10,-70),(-10,-245,-70),(70,-70,235)),3,0,14⟩
/-- Rotation entry 7 in the three-prime certificates modulo 17. -/
def o17_7 : Panels.Entry := ⟨((177,180,36),(-180,180,-15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 8 in the three-prime certificates modulo 17. -/
def o17_8 : Panels.Entry := ⟨((135,180,-120),(-12,-135,-216),(216,-120,63)),0,2,15⟩
/-- Rotation entry 9 in the three-prime certificates modulo 17. -/
def o17_9 : Panels.Entry := ⟨((225,-120,0),(-96,-180,153),(72,135,204)),0,3,4⟩
/-- Rotation entry 10 in the three-prime certificates modulo 17. -/
def o17_10 : Panels.Entry := ⟨((135,120,-180),(-72,225,96),(204,0,153)),0,3,13⟩
/-- Rotation entry 11 in the three-prime certificates modulo 17. -/
def o17_11 : Panels.Entry := ⟨((153,180,96),(-204,135,72),(0,120,-225)),0,3,17⟩
/-- Rotation entry 12 in the three-prime certificates modulo 17. -/
def o17_12 : Panels.Entry := ⟨((15,180,180),(-36,-177,180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 13 in the three-prime certificates modulo 17. -/
def o17_13 : Panels.Entry := ⟨((135,120,180),(-216,63,120),(12,-216,135)),0,4,14⟩
/-- Rotation entry 14 in the three-prime certificates modulo 17. -/
def o17_14 : Panels.Entry := ⟨((153,96,-180),(0,-225,-120),(204,-72,135)),0,4,17⟩
/-- Rotation entry 15 in the three-prime certificates modulo 17. -/
def o17_15 : Panels.Entry := ⟨((225,-72,96),(-120,-135,180),(0,204,153)),0,6,14⟩
/-- Rotation entry 16 in the three-prime certificates modulo 17. -/
def o17_16 : Panels.Entry := ⟨((5,230,110),(-22,110,-229),(254,5,-22)),1,3,6⟩
/-- Rotation entry 17 in the three-prime certificates modulo 17. -/
def o17_17 : Panels.Entry := ⟨((181,-110,142),(-170,-170,85),(-58,155,194)),1,3,16⟩
/-- Rotation entry 18 in the three-prime certificates modulo 17. -/
def o17_18 : Panels.Entry := ⟨((85,34,238),(-70,-238,59),(230,-85,-70)),1,6,2⟩
/-- Rotation entry 19 in the three-prime certificates modulo 17. -/
def o17_19 : Panels.Entry := ⟨((203,-10,154),(-50,-245,50),(146,-70,-197)),2,2,10⟩
/-- Rotation entry 20 in the three-prime certificates modulo 17. -/
def o17_20 : Panels.Entry := ⟨((203,-154,10),(50,50,-245),(146,197,70)),2,4,12⟩
/-- Rotation entry 21 in the three-prime certificates modulo 17. -/
def o17_21 : Panels.Entry := ⟨((203,146,-50),(-10,-70,-245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 22 in the three-prime certificates modulo 17. -/
def o17_22 : Panels.Entry := ⟨((245,-70,10),(-50,-197,-154),(-50,-146,203)),2,6,16⟩
/-- Rotation entry 23 in the three-prime certificates modulo 17. -/
def o17_23 : Panels.Entry := ⟨((85,142,194),(-170,181,-58),(170,110,-155)),2,6,18⟩
/-- Rotation entry 24 in the three-prime certificates modulo 17. -/
def o17_24 : Panels.Entry := ⟨((91,-10,238),(62,-245,-34),(230,70,-85)),3,2,4⟩
/-- Rotation entry 25 in the three-prime certificates modulo 17. -/
def o17_25 : Panels.Entry := ⟨((155,70,-190),(-14,-235,-98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 26 in the three-prime certificates modulo 17. -/
def o17_26 : Panels.Entry := ⟨((85,230,70),(-238,70,59),(34,-85,238)),3,3,18⟩
/-- Rotation entry 27 in the three-prime certificates modulo 17. -/
def o17_27 : Panels.Entry := ⟨((197,154,50),(-146,203,-50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 28 in the three-prime certificates modulo 17. -/
def o17_28 : Panels.Entry := ⟨((155,-170,110),(-170,-34,187),(110,187,134)),3,6,3⟩
/-- Rotation entry 29 in the three-prime certificates modulo 17. -/
def o17_29 : Panels.Entry := ⟨((255,0,0),(0,0,-255),(0,255,0)),0,0,0⟩
/-- Rotation entry 30 in the three-prime certificates modulo 17. -/
def o17_30 : Panels.Entry := ⟨((187,-170,-34),(-34,-85,238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 31 in the three-prime certificates modulo 17. -/
def o17_31 : Panels.Entry := ⟨((135,-180,-120),(-180,-15,-180),(-120,-180,135)),0,0,9⟩
/-- Rotation entry 32 in the three-prime certificates modulo 17. -/
def o17_32 : Panels.Entry := ⟨((135,120,-180),(-120,-135,-180),(180,-180,15)),0,0,13⟩
/-- Rotation entry 33 in the three-prime certificates modulo 17. -/
def o17_33 : Panels.Entry := ⟨((155,-110,170),(70,230,85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 34 in the three-prime certificates modulo 17. -/
def o17_34 : Panels.Entry := ⟨((155,-170,110),(-190,-170,5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 35 in the three-prime certificates modulo 17. -/
def o17_35 : Panels.Entry := ⟨((235,-70,70),(-70,10,245),(-70,-245,-10)),3,0,6⟩
/-- Rotation entry 36 in the three-prime certificates modulo 17. -/
def o17_36 : Panels.Entry := ⟨((231,0,108),(-108,0,231),(0,-255,0)),0,2,3⟩
/-- Rotation entry 37 in the three-prime certificates modulo 17. -/
def o17_37 : Panels.Entry := ⟨((153,0,-204),(-180,120,-135),(96,225,72)),0,3,8⟩
/-- Rotation entry 38 in the three-prime certificates modulo 17. -/
def o17_38 : Panels.Entry := ⟨((225,0,120),(72,204,-135),(96,-153,-180)),0,4,2⟩
/-- Rotation entry 39 in the three-prime certificates modulo 17. -/
def o17_39 : Panels.Entry := ⟨((255,0,0),(0,231,108),(0,-108,231)),0,5,18⟩
/-- Rotation entry 40 in the three-prime certificates modulo 17. -/
def o17_40 : Panels.Entry := ⟨((133,-206,70),(-106,-133,-190),(190,70,-155)),1,1,6⟩
/-- Rotation entry 41 in the three-prime certificates modulo 17. -/
def o17_41 : Panels.Entry := ⟨((139,-98,190),(-70,-235,-70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 42 in the three-prime certificates modulo 17. -/
def o17_42 : Panels.Entry := ⟨((229,22,-110),(-22,254,5),(110,5,230)),1,1,16⟩
/-- Rotation entry 43 in the three-prime certificates modulo 17. -/
def o17_43 : Panels.Entry := ⟨((59,-70,-238),(-70,230,-85),(238,85,34)),1,2,4⟩
/-- Rotation entry 44 in the three-prime certificates modulo 17. -/
def o17_44 : Panels.Entry := ⟨((181,-110,142),(-170,-170,85),(58,-155,-194)),1,3,16⟩
/-- Rotation entry 45 in the three-prime certificates modulo 17. -/
def o17_45 : Panels.Entry := ⟨((-5,-110,-230),(-22,-229,110),(254,-22,5)),1,4,7⟩
/-- Rotation entry 46 in the three-prime certificates modulo 17. -/
def o17_46 : Panels.Entry := ⟨((203,-154,-10),(-146,-197,70),(50,50,245)),1,4,11⟩
/-- Rotation entry 47 in the three-prime certificates modulo 17. -/
def o17_47 : Panels.Entry := ⟨((203,146,50),(10,70,-245),(154,-197,-50)),1,4,15⟩
/-- Rotation entry 48 in the three-prime certificates modulo 17. -/
def o17_48 : Panels.Entry := ⟨((187,-110,134),(-170,-155,110),(34,-170,-187)),2,3,17⟩
/-- Rotation entry 49 in the three-prime certificates modulo 17. -/
def o17_49 : Panels.Entry := ⟨((155,110,-170),(58,181,170),(194,-142,85)),2,4,4⟩
/-- Rotation entry 50 in the three-prime certificates modulo 17. -/
def o17_50 : Panels.Entry := ⟨((85,-230,-70),(-238,-91,10),(34,-62,245)),2,4,18⟩
/-- Rotation entry 51 in the three-prime certificates modulo 17. -/
def o17_51 : Panels.Entry := ⟨((5,-190,-170),(-50,166,-187),(250,37,-34)),2,5,1⟩
/-- Rotation entry 52 in the three-prime certificates modulo 17. -/
def o17_52 : Panels.Entry := ⟨((155,110,-170),(-110,-134,-187),(170,-187,34)),2,5,4⟩
/-- Rotation entry 53 in the three-prime certificates modulo 17. -/
def o17_53 : Panels.Entry := ⟨((-5,-170,-190),(-50,187,-166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 54 in the three-prime certificates modulo 17. -/
def o17_54 : Panels.Entry := ⟨((155,-190,70),(-190,-106,133),(-70,-133,-206)),2,6,15⟩
/-- Rotation entry 55 in the three-prime certificates modulo 17. -/
def o17_55 : Panels.Entry := ⟨((187,50,166),(-34,250,-37),(170,-5,-190)),3,2,18⟩
/-- Rotation entry 56 in the three-prime certificates modulo 17. -/
def o17_56 : Panels.Entry := ⟨((245,10,-70),(-50,203,-146),(50,154,197)),3,5,14⟩
/-- Rotation entry 57 in the three-prime certificates modulo 17. -/
def o17_57 : Panels.Entry := ⟨((245,-50,50),(-10,154,203),(-70,-197,146)),3,6,7⟩
/-- Rotation entry 58 in the three-prime certificates modulo 17. -/
def o17_58 : Panels.Entry := ⟨((5,-50,-250),(-110,-226,43),(230,-107,26)),3,6,15⟩
/-- Rotation entry 59 in the three-prime certificates modulo 17. -/
def o17_59 : Panels.Entry := ⟨((187,170,-34),(-50,5,-250),(166,-190,-37)),4,2,8⟩
/-- Rotation entry 60 in the three-prime certificates modulo 17. -/
def o17_60 : Panels.Entry := ⟨((181,170,-58),(-142,85,-194),(110,-170,-155)),4,3,3⟩
/-- Rotation entry 61 in the three-prime certificates modulo 17. -/
def o17_61 : Panels.Entry := ⟨((197,70,-146),(-50,245,50),(-154,10,-203)),4,3,16⟩
/-- Rotation entry 62 in the three-prime certificates modulo 17. -/
def o17_62 : Panels.Entry := ⟨((37,-166,-190),(34,-187,170),(250,50,5)),4,4,16⟩
/-- Rotation entry 63 in the three-prime certificates modulo 17. -/
def o17_63 : Panels.Entry := ⟨((155,-170,-110),(-170,-34,-187),(-110,-187,134)),4,5,2⟩
/-- Rotation entry 64 in the three-prime certificates modulo 17. -/
def o17_64 : Panels.Entry := ⟨((235,98,14),(-70,139,202),(70,-190,155)),4,5,15⟩
/-- Rotation entry 65 in the three-prime certificates modulo 17. -/
def o17_65 : Panels.Entry := ⟨((85,-34,-238),(-70,-245,10),(230,-62,91)),4,6,5⟩
/-- Rotation entry 66 in the three-prime certificates modulo 17. -/
def o17_66 : Panels.Entry := ⟨((153,0,204),(0,-255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 67 in the three-prime certificates modulo 17. -/
def o17_67 : Panels.Entry := ⟨((187,-170,34),(34,85,238),(-170,-170,85)),1,3,0⟩
/-- Rotation entry 68 in the three-prime certificates modulo 17. -/
def o17_68 : Panels.Entry := ⟨((187,-34,-170),(-170,-85,-170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 69 in the three-prime certificates modulo 17. -/
def o17_69 : Panels.Entry := ⟨((187,-34,170),(34,-238,-85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 70 in the three-prime certificates modulo 17. -/
def o17_70 : Panels.Entry := ⟨((255,0,0),(0,-120,225),(0,225,120)),0,0,17⟩
/-- Rotation entry 71 in the three-prime certificates modulo 17. -/
def o17_71 : Panels.Entry := ⟨((155,-190,-70),(-110,-5,-230),(170,170,-85)),1,0,16⟩
/-- Rotation entry 72 in the three-prime certificates modulo 17. -/
def o17_72 : Panels.Entry := ⟨((-15,-180,-180),(36,-180,177),(252,15,-36)),0,3,5⟩
/-- Rotation entry 73 in the three-prime certificates modulo 17. -/
def o17_73 : Panels.Entry := ⟨((177,180,-36),(-36,-15,-252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 74 in the three-prime certificates modulo 17. -/
def o17_74 : Panels.Entry := ⟨((135,180,120),(12,135,-216),(216,-120,-63)),0,3,16⟩
/-- Rotation entry 75 in the three-prime certificates modulo 17. -/
def o17_75 : Panels.Entry := ⟨((153,-204,0),(-180,-135,-120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 76 in the three-prime certificates modulo 17. -/
def o17_76 : Panels.Entry := ⟨((135,-204,-72),(-120,0,-225),(180,153,-96)),0,5,3⟩
/-- Rotation entry 77 in the three-prime certificates modulo 17. -/
def o17_77 : Panels.Entry := ⟨((135,12,216),(-180,-135,120),(120,-216,-63)),0,5,8⟩
/-- Rotation entry 78 in the three-prime certificates modulo 17. -/
def o17_78 : Panels.Entry := ⟨((135,-204,72),(-120,0,225),(-180,-153,-96)),0,6,2⟩
/-- Rotation entry 79 in the three-prime certificates modulo 17. -/
def o17_79 : Panels.Entry := ⟨((225,-96,-72),(-120,-180,-135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 80 in the three-prime certificates modulo 17. -/
def o17_80 : Panels.Entry := ⟨((107,26,230),(-50,250,-5),(226,43,-110)),1,1,5⟩
/-- Rotation entry 81 in the three-prime certificates modulo 17. -/
def o17_81 : Panels.Entry := ⟨((91,-62,-230),(10,-245,70),(238,34,85)),1,1,12⟩
/-- Rotation entry 82 in the three-prime certificates modulo 17. -/
def o17_82 : Panels.Entry := ⟨((133,106,190),(-70,-190,155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 83 in the three-prime certificates modulo 17. -/
def o17_83 : Panels.Entry := ⟨((91,-62,230),(-10,245,70),(238,34,-85)),2,1,11⟩
/-- Rotation entry 84 in the three-prime certificates modulo 17. -/
def o17_84 : Panels.Entry := ⟨((85,-170,170),(-142,-181,-110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 85 in the three-prime certificates modulo 17. -/
def o17_85 : Panels.Entry := ⟨((187,-134,110),(-34,-187,-170),(170,110,-155)),2,1,18⟩
/-- Rotation entry 86 in the three-prime certificates modulo 17. -/
def o17_86 : Panels.Entry := ⟨((197,-70,-146),(50,245,-50),(-154,-10,-203)),2,3,10⟩
/-- Rotation entry 87 in the three-prime certificates modulo 17. -/
def o17_87 : Panels.Entry := ⟨((-43,-226,-110),(-26,-107,230),(250,-50,5)),2,4,10⟩
/-- Rotation entry 88 in the three-prime certificates modulo 17. -/
def o17_88 : Panels.Entry := ⟨((245,50,-50),(-70,146,-197),(-10,203,154)),2,5,6⟩
/-- Rotation entry 89 in the three-prime certificates modulo 17. -/
def o17_89 : Panels.Entry := ⟨((155,-202,-14),(-190,-139,-98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 90 in the three-prime certificates modulo 17. -/
def o17_90 : Panels.Entry := ⟨((245,-70,10),(-50,-146,203),(-50,-197,-154)),2,6,16⟩
/-- Rotation entry 91 in the three-prime certificates modulo 17. -/
def o17_91 : Panels.Entry := ⟨((85,170,-170),(82,149,190),(226,-118,-5)),3,4,16⟩
/-- Rotation entry 92 in the three-prime certificates modulo 17. -/
def o17_92 : Panels.Entry := ⟨((155,-194,-58),(-170,-85,-170),(110,142,-181)),3,6,8⟩
/-- Rotation entry 93 in the three-prime certificates modulo 17. -/
def o17_93 : Panels.Entry := ⟨((197,154,-50),(-146,203,50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 94 in the three-prime certificates modulo 17. -/
def o17_94 : Panels.Entry := ⟨((-85,-238,-34),(-170,85,-170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 95 in the three-prime certificates modulo 17. -/
def o17_95 : Panels.Entry := ⟨((225,120,0),(0,0,255),(-120,225,0)),0,0,1⟩
/-- Rotation entry 96 in the three-prime certificates modulo 17. -/
def o17_96 : Panels.Entry := ⟨((225,0,-120),(0,255,0),(120,0,225)),0,0,3⟩
/-- Rotation entry 97 in the three-prime certificates modulo 17. -/
def o17_97 : Panels.Entry := ⟨((15,-180,-180),(180,-120,135),(180,135,-120)),0,0,8⟩
/-- Rotation entry 98 in the three-prime certificates modulo 17. -/
def o17_98 : Panels.Entry := ⟨((135,-120,180),(180,180,-15),(120,-135,-180)),0,0,12⟩
/-- Rotation entry 99 in the three-prime certificates modulo 17. -/
def o17_99 : Panels.Entry := ⟨((-5,-230,110),(-190,-70,-155),(170,-85,-170)),2,0,5⟩
/-- Rotation entry 100 in the three-prime certificates modulo 17. -/
def o17_100 : Panels.Entry := ⟨((155,-190,70),(170,170,85),(110,5,-230)),2,0,15⟩
/-- Rotation entry 101 in the three-prime certificates modulo 17. -/
def o17_101 : Panels.Entry := ⟨((-5,50,-250),(-250,-50,-5),(50,-245,-50)),4,0,16⟩
/-- Rotation entry 102 in the three-prime certificates modulo 17. -/
def o17_102 : Panels.Entry := ⟨((135,-180,120),(-204,-153,0),(-72,96,225)),0,4,10⟩
/-- Rotation entry 103 in the three-prime certificates modulo 17. -/
def o17_103 : Panels.Entry := ⟨((-63,-216,-120),(120,-135,180),(216,12,-135)),0,4,11⟩
/-- Rotation entry 104 in the three-prime certificates modulo 17. -/
def o17_104 : Panels.Entry := ⟨((177,-36,-180),(36,252,-15),(-180,15,-180)),0,4,15⟩
/-- Rotation entry 105 in the three-prime certificates modulo 17. -/
def o17_105 : Panels.Entry := ⟨((135,-216,-12),(-120,-63,-216),(-180,-120,135)),0,6,5⟩
/-- Rotation entry 106 in the three-prime certificates modulo 17. -/
def o17_106 : Panels.Entry := ⟨((149,-118,170),(-190,5,170),(-82,-226,-85)),1,1,4⟩
/-- Rotation entry 107 in the three-prime certificates modulo 17. -/
def o17_107 : Panels.Entry := ⟨((245,-34,-62),(70,85,230),(-10,-238,91)),2,5,2⟩
/-- Rotation entry 108 in the three-prime certificates modulo 17. -/
def o17_108 : Panels.Entry := ⟨((-5,-190,-170),(-250,37,-34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 109 in the three-prime certificates modulo 17. -/
def o17_109 : Panels.Entry := ⟨((235,14,-98),(70,155,190),(70,-202,139)),3,5,11⟩
/-- Rotation entry 110 in the three-prime certificates modulo 17. -/
def o17_110 : Panels.Entry := ⟨((85,-238,34),(-230,-70,85),(70,59,238)),3,6,4⟩
/-- Rotation entry 111 in the three-prime certificates modulo 17. -/
def o17_111 : Panels.Entry := ⟨((-5,-226,-118),(190,-82,149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 112 in the three-prime certificates modulo 17. -/
def o17_112 : Panels.Entry := ⟨((5,-230,-110),(-250,-26,43),(50,-107,226)),4,6,7⟩
/-- Rotation entry 113 in the three-prime certificates modulo 17. -/
def o17_113 : Panels.Entry := ⟨((85,-170,170),(34,-170,-187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 114 in the three-prime certificates modulo 17. -/
def o17_114 : Panels.Entry := ⟨((135,-120,-180),(180,180,15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 115 in the three-prime certificates modulo 17. -/
def o17_115 : Panels.Entry := ⟨((187,-166,50),(170,190,-5),(-34,37,250)),4,4,18⟩
/-- Rotation entry 116 in the three-prime certificates modulo 17. -/
def o17_116 : Panels.Entry := ⟨((155,-194,58),(110,142,181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 117 in the three-prime certificates modulo 17. -/
def o17_117 : Panels.Entry := ⟨((85,170,170),(-34,187,-170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 118 in the three-prime certificates modulo 17. -/
def o17_118 : Panels.Entry := ⟨((135,120,180),(-180,180,15),(120,135,-180)),0,0,14⟩
/-- Rotation entry 119 in the three-prime certificates modulo 17. -/
def o17_119 : Panels.Entry := ⟨((-5,250,-50),(50,50,245),(250,-5,-50)),1,0,11⟩
/-- Rotation entry 120 in the three-prime certificates modulo 17. -/
def o17_120 : Panels.Entry := ⟨((245,-10,-70),(70,70,235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 121 in the three-prime certificates modulo 17. -/
def o17_121 : Panels.Entry := ⟨((155,70,-190),(-170,-85,-170),(-110,230,-5)),3,0,12⟩
/-- Rotation entry 122 in the three-prime certificates modulo 17. -/
def o17_122 : Panels.Entry := ⟨((255,0,0),(0,-252,-39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 123 in the three-prime certificates modulo 17. -/
def o17_123 : Panels.Entry := ⟨((155,194,-58),(170,-85,170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 124 in the three-prime certificates modulo 17. -/
def o17_124 : Panels.Entry := ⟨((37,190,-166),(-34,170,187),(250,-5,50)),2,3,12⟩
/-- Rotation entry 125 in the three-prime certificates modulo 17. -/
def o17_125 : Panels.Entry := ⟨((155,110,170),(-194,142,85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 126 in the three-prime certificates modulo 17. -/
def o17_126 : Panels.Entry := ⟨((155,-58,194),(110,-181,-142),(170,170,-85)),1,6,7⟩
/-- Rotation entry 127 in the three-prime certificates modulo 17. -/
def o17_127 : Panels.Entry := ⟨((-5,110,-230),(190,155,70),(170,-170,-85)),3,0,5⟩
/-- Rotation entry 128 in the three-prime certificates modulo 17. -/
def o17_128 : Panels.Entry := ⟨((-5,-110,-230),(-250,-43,26),(-50,226,-107)),1,5,7⟩
/-- Rotation entry 129 in the three-prime certificates modulo 17. -/
def o17_129 : Panels.Entry := ⟨((85,170,-170),(-34,187,170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 130 in the three-prime certificates modulo 17. -/
def o17_130 : Panels.Entry := ⟨((-85,-170,-170),(-238,34,85),(-34,187,-170)),4,4,0⟩
/-- Rotation entry 131 in the three-prime certificates modulo 17. -/
def o17_131 : Panels.Entry := ⟨((-15,-180,-180),(-180,-120,135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 132 in the three-prime certificates modulo 17. -/
def o17_132 : Panels.Entry := ⟨((85,-230,70),(170,110,155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 133 in the three-prime certificates modulo 17. -/
def o17_133 : Panels.Entry := ⟨((-5,-50,-250),(-250,50,-5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 134 in the three-prime certificates modulo 17. -/
def o17_134 : Panels.Entry := ⟨((63,-216,-120),(-120,-135,180),(-216,12,-135)),0,1,14⟩
/-- Rotation entry 135 in the three-prime certificates modulo 17. -/
def o17_135 : Panels.Entry := ⟨((-39,0,-252),(0,255,0),(252,0,-39)),0,2,2⟩
/-- Rotation entry 136 in the three-prime certificates modulo 17. -/
def o17_136 : Panels.Entry := ⟨((225,-120,0),(-72,-135,204),(-96,-180,-153)),0,2,4⟩
/-- Rotation entry 137 in the three-prime certificates modulo 17. -/
def o17_137 : Panels.Entry := ⟨((153,-180,96),(204,135,-72),(0,-120,-225)),0,3,18⟩
/-- Rotation entry 138 in the three-prime certificates modulo 17. -/
def o17_138 : Panels.Entry := ⟨((153,-204,0),(180,135,120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 139 in the three-prime certificates modulo 17. -/
def o17_139 : Panels.Entry := ⟨((-153,-96,-180),(0,-225,120),(204,-72,-135)),0,4,18⟩
/-- Rotation entry 140 in the three-prime certificates modulo 17. -/
def o17_140 : Panels.Entry := ⟨((-135,-216,12),(-120,63,-216),(180,-120,-135)),0,5,7⟩
/-- Rotation entry 141 in the three-prime certificates modulo 17. -/
def o17_141 : Panels.Entry := ⟨((-135,-12,-216),(-180,-135,120),(120,-216,-63)),0,5,8⟩
/-- Rotation entry 142 in the three-prime certificates modulo 17. -/
def o17_142 : Panels.Entry := ⟨((15,36,-252),(180,177,36),(180,-180,-15)),0,5,14⟩
/-- Rotation entry 143 in the three-prime certificates modulo 17. -/
def o17_143 : Panels.Entry := ⟨((255,0,0),(0,-231,108),(0,-108,-231)),0,6,17⟩
/-- Rotation entry 144 in the three-prime certificates modulo 17. -/
def o17_144 : Panels.Entry := ⟨((85,-170,-170),(82,-149,190),(-226,-118,5)),1,1,10⟩
/-- Rotation entry 145 in the three-prime certificates modulo 17. -/
def o17_145 : Panels.Entry := ⟨((43,-226,-110),(26,-107,230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 146 in the three-prime certificates modulo 17. -/
def o17_146 : Panels.Entry := ⟨((85,-70,-230),(-238,-59,-70),(-34,238,-85)),3,1,17⟩
/-- Rotation entry 147 in the three-prime certificates modulo 17. -/
def o17_147 : Panels.Entry := ⟨((37,-250,-34),(-166,-50,187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 148 in the three-prime certificates modulo 17. -/
def o17_148 : Panels.Entry := ⟨((43,110,-226),(-26,230,107),(250,5,50)),4,2,14⟩
/-- Rotation entry 149 in the three-prime certificates modulo 17. -/
def o17_149 : Panels.Entry := ⟨((-59,-70,-238),(70,230,-85),(238,-85,-34)),4,3,1⟩
/-- Rotation entry 150 in the three-prime certificates modulo 17. -/
def o17_150 : Panels.Entry := ⟨((-85,-170,-170),(-194,155,-58),(142,110,-181)),4,3,15⟩
/-- Rotation entry 151 in the three-prime certificates modulo 17. -/
def o17_151 : Panels.Entry := ⟨((-5,-250,50),(110,43,226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 152 in the three-prime certificates modulo 17. -/
def o17_152 : Panels.Entry := ⟨((-15,-180,180),(180,120,135),(180,-135,-120)),0,0,6⟩
/-- Rotation entry 153 in the three-prime certificates modulo 17. -/
def o17_153 : Panels.Entry := ⟨((153,-96,-180),(0,-225,120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 154 in the three-prime certificates modulo 17. -/
def o17_154 : Panels.Entry := ⟨((153,0,204),(96,225,-72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 155 in the three-prime certificates modulo 17. -/
def o17_155 : Panels.Entry := ⟨((135,-180,120),(-72,96,225),(-204,-153,0)),0,4,10⟩
/-- Rotation entry 156 in the three-prime certificates modulo 17. -/
def o17_156 : Panels.Entry := ⟨((197,50,-154),(146,50,203),(-70,245,-10)),1,2,8⟩
/-- Rotation entry 157 in the three-prime certificates modulo 17. -/
def o17_157 : Panels.Entry := ⟨((155,190,-70),(-70,133,206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 158 in the three-prime certificates modulo 17. -/
def o17_158 : Panels.Entry := ⟨((5,-190,170),(-250,-37,-34),(50,-166,-187)),1,6,1⟩
/-- Rotation entry 159 in the three-prime certificates modulo 17. -/
def o17_159 : Panels.Entry := ⟨((-85,-170,-170),(-170,170,-85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 160 in the three-prime certificates modulo 17. -/
def o17_160 : Panels.Entry := ⟨((-85,-194,142),(-170,-58,-181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 161 in the three-prime certificates modulo 17. -/
def o17_161 : Panels.Entry := ⟨((-135,-120,-180),(-180,180,15),(120,135,-180)),0,0,14⟩
/-- Rotation entry 162 in the three-prime certificates modulo 17. -/
def o17_162 : Panels.Entry := ⟨((-155,-110,-170),(-190,5,170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 163 in the three-prime certificates modulo 17. -/
def o17_163 : Panels.Entry := ⟨((15,-180,-180),(-36,-180,177),(-252,15,-36)),0,2,8⟩
/-- Rotation entry 164 in the three-prime certificates modulo 17. -/
def o17_164 : Panels.Entry := ⟨((-85,-142,-194),(-170,-110,155),(-170,181,-58)),2,6,18⟩
/-- Rotation entry 165 in the three-prime certificates modulo 17. -/
def o17_165 : Panels.Entry := ⟨((43,-250,-26),(110,-5,230),(-226,-50,107)),3,2,10⟩
/-- Rotation entry 166 in the three-prime certificates modulo 17. -/
def o17_166 : Panels.Entry := ⟨((5,110,-230),(-190,155,70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 167 in the three-prime certificates modulo 17. -/
def o17_167 : Panels.Entry := ⟨((155,-110,-170),(190,5,170),(-70,-230,85)),4,0,1⟩
/-- Rotation entry 168 in the three-prime certificates modulo 17. -/
def o17_168 : Panels.Entry := ⟨((-177,-36,-180),(-36,252,-15),(180,15,-180)),0,1,10⟩
/-- Rotation entry 169 in the three-prime certificates modulo 17. -/
def o17_169 : Panels.Entry := ⟨((-149,-170,-118),(-190,170,-5),(82,85,-226)),2,3,2⟩
/-- Rotation entry 170 in the three-prime certificates modulo 17. -/
def o17_170 : Panels.Entry := ⟨((-85,170,-170),(-170,-170,-85),(170,-85,-170)),2,0,0⟩
/-- Rotation entry 171 in the three-prime certificates modulo 17. -/
def o17_171 : Panels.Entry := ⟨((85,-170,-170),(194,155,-58),(-142,110,-181)),1,2,10⟩
/-- Rotation entry 172 in the three-prime certificates modulo 17. -/
def o17_172 : Panels.Entry := ⟨((85,-170,-170),(170,170,-85),(170,-85,170)),1,0,0⟩
/-- Rotation entry 173 in the three-prime certificates modulo 17. -/
def o17_173 : Panels.Entry := ⟨((235,-70,-70),(70,-10,245),(70,245,-10)),4,0,5⟩
/-- Rotation entry 174 in the three-prime certificates modulo 17. -/
def o17_174 : Panels.Entry := ⟨((-15,36,-252),(-180,177,36),(-180,-180,-15)),0,5,11⟩
/-- Rotation entry 175 in the three-prime certificates modulo 17. -/
def o17_175 : Panels.Entry := ⟨((85,70,-230),(34,238,85),(-238,59,-70)),1,4,18⟩
/-- Rotation entry 176 in the three-prime certificates modulo 17. -/
def o17_176 : Panels.Entry := ⟨((-85,-34,-238),(-70,-238,59),(230,-85,-70)),1,6,2⟩
/-- Rotation entry 177 in the three-prime certificates modulo 17. -/
def o17_177 : Panels.Entry := ⟨((235,70,-70),(98,-139,190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 178 in the three-prime certificates modulo 17. -/
def o17_178 : Panels.Entry := ⟨((187,134,-110),(170,-110,155),(34,-187,-170)),3,4,18⟩
/-- Rotation entry 179 in the three-prime certificates modulo 17. -/
def o17_179 : Panels.Entry := ⟨((5,-170,-190),(50,187,-166),(250,-34,37)),3,6,2⟩
/-- Rotation entry 180 in the three-prime certificates modulo 17. -/
def o17_180 : Panels.Entry := ⟨((-15,180,-180),(-252,15,36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 181 in the three-prime certificates modulo 17. -/
def o17_181 : Panels.Entry := ⟨((-15,180,-180),(-36,177,180),(252,36,15)),0,1,7⟩
/-- Rotation entry 182 in the three-prime certificates modulo 17. -/
def o17_182 : Panels.Entry := ⟨((153,180,-96),(0,120,225),(-204,135,-72)),0,2,18⟩
/-- Rotation entry 183 in the three-prime certificates modulo 17. -/
def o17_183 : Panels.Entry := ⟨((5,-250,50),(230,26,107),(110,-43,-226)),1,6,11⟩
/-- Rotation entry 184 in the three-prime certificates modulo 17. -/
def o17_184 : Panels.Entry := ⟨((-155,-70,-190),(14,235,-98),(202,-70,-139)),4,2,11⟩
/-- Rotation entry 185 in the three-prime certificates modulo 17. -/
def o17_185 : Panels.Entry := ⟨((15,180,-180),(252,15,36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 186 in the three-prime certificates modulo 17. -/
def o17_186 : Panels.Entry := ⟨((85,-142,-194),(170,-110,155),(170,181,-58)),3,6,18⟩
/-- Rotation entry 187 in the three-prime certificates modulo 17. -/
def o17_187 : Panels.Entry := ⟨((245,-10,70),(70,70,-235),(10,-245,-70)),2,0,11⟩
/-- Rotation entry 188 in the three-prime certificates modulo 17. -/
def o17_188 : Panels.Entry := ⟨((187,-166,-50),(-34,37,-250),(-170,-190,-5)),3,4,17⟩
/-- Rotation entry 189 in the three-prime certificates modulo 17. -/
def o17_189 : Panels.Entry := ⟨((187,-34,170),(-166,37,190),(50,250,-5)),4,1,8⟩
/-- Rotation entry 190 in the three-prime certificates modulo 17. -/
def o17_190 : Panels.Entry := ⟨((155,-170,-110),(-58,-170,181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 191 in the three-prime certificates modulo 17. -/
def o17_191 : Panels.Entry := ⟨((85,-170,170),(-238,-85,34),(-34,170,187)),2,3,0⟩
/-- Rotation entry 192 in the three-prime certificates modulo 17. -/
def o17_192 : Panels.Entry := ⟨((5,-50,-250),(250,50,-5),(50,-245,50)),3,0,15⟩
/-- Rotation entry 193 in the three-prime certificates modulo 17. -/
def o17_193 : Panels.Entry := ⟨((187,170,-34),(-170,170,-85),(-34,85,238)),4,2,0⟩
/-- Rotation entry 194 in the three-prime certificates modulo 17. -/
def o17_194 : Panels.Entry := ⟨((5,50,-250),(-50,-245,-50),(250,-50,-5)),1,0,9⟩
/-- Rotation entry 195 in the three-prime certificates modulo 17. -/
def o17_195 : Panels.Entry := ⟨((235,-70,70),(-70,10,245),(70,245,10)),3,0,6⟩
/-- Rotation entry 196 in the three-prime certificates modulo 17. -/
def o17_196 : Panels.Entry := ⟨((245,-50,-50),(-50,-250,5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 197 in the three-prime certificates modulo 17. -/
def o17_197 : Panels.Entry := ⟨((139,190,-98),(-202,155,14),(-70,-70,-235)),1,2,12⟩
/-- Rotation entry 198 in the three-prime certificates modulo 17. -/
def o17_198 : Panels.Entry := ⟨((235,70,70),(-14,-155,202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 199 in the three-prime certificates modulo 17. -/
def o17_199 : Panels.Entry := ⟨((107,50,-226),(-230,-5,-110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 200 in the three-prime certificates modulo 17. -/
def o17_200 : Panels.Entry := ⟨((245,-10,-70),(62,-91,230),(-34,-238,-85)),1,4,12⟩
/-- Rotation entry 201 in the three-prime certificates modulo 17. -/
def o17_201 : Panels.Entry := ⟨((155,170,-110),(-194,85,-142),(-58,170,181)),2,2,2⟩
/-- Rotation entry 202 in the three-prime certificates modulo 17. -/
def o17_202 : Panels.Entry := ⟨((133,190,-106),(-206,70,-133),(70,-155,-190)),2,2,14⟩
/-- Rotation entry 203 in the three-prime certificates modulo 17. -/
def o17_203 : Panels.Entry := ⟨((229,-110,-22),(-110,-230,5),(-22,5,-254)),2,3,13⟩
/-- Rotation entry 204 in the three-prime certificates modulo 17. -/
def o17_204 : Panels.Entry := ⟨((-5,250,50),(-170,34,-187),(190,37,-166)),2,6,12⟩
/-- Rotation entry 205 in the three-prime certificates modulo 17. -/
def o17_205 : Panels.Entry := ⟨((-5,226,-118),(-170,85,170),(190,82,149)),2,6,13⟩
/-- Rotation entry 206 in the three-prime certificates modulo 17. -/
def o17_206 : Panels.Entry := ⟨((149,-170,-118),(-82,85,-226),(190,170,-5)),3,2,3⟩
/-- Rotation entry 207 in the three-prime certificates modulo 17. -/
def o17_207 : Panels.Entry := ⟨((91,230,-62),(-238,85,-34),(-10,70,245)),3,2,9⟩
/-- Rotation entry 208 in the three-prime certificates modulo 17. -/
def o17_208 : Panels.Entry := ⟨((85,170,-170),(-226,-5,-118),(-82,190,149)),3,2,11⟩
/-- Rotation entry 209 in the three-prime certificates modulo 17. -/
def o17_209 : Panels.Entry := ⟨((59,238,-70),(-238,34,-85),(70,-85,-230)),3,4,3⟩
/-- Rotation entry 210 in the three-prime certificates modulo 17. -/
def o17_210 : Panels.Entry := ⟨((139,98,190),(70,-235,70),(202,14,-155)),3,4,9⟩
/-- Rotation entry 211 in the three-prime certificates modulo 17. -/
def o17_211 : Panels.Entry := ⟨((245,34,62),(-70,85,230),(10,-238,91)),3,5,3⟩
/-- Rotation entry 212 in the three-prime certificates modulo 17. -/
def o17_212 : Panels.Entry := ⟨((5,250,50),(-190,37,-166),(170,34,-187)),3,6,13⟩
/-- Rotation entry 213 in the three-prime certificates modulo 17. -/
def o17_213 : Panels.Entry := ⟨((155,190,70),(70,-133,206),(190,-106,-133)),4,5,9⟩
/-- Rotation entry 214 in the three-prime certificates modulo 17. -/
def o17_214 : Panels.Entry := ⟨((5,170,-190),(-230,85,70),(-110,-170,-155)),1,0,2⟩
/-- Rotation entry 215 in the three-prime certificates modulo 17. -/
def o17_215 : Panels.Entry := ⟨((245,10,70),(-70,70,235),(10,245,-70)),4,0,13⟩
/-- Rotation entry 216 in the three-prime certificates modulo 17. -/
def o17_216 : Panels.Entry := ⟨((225,0,-120),(96,-153,180),(72,204,135)),0,4,3⟩
/-- Rotation entry 217 in the three-prime certificates modulo 17. -/
def o17_217 : Panels.Entry := ⟨((135,204,72),(180,-153,96),(120,0,-225)),0,5,2⟩
/-- Rotation entry 218 in the three-prime certificates modulo 17. -/
def o17_218 : Panels.Entry := ⟨((85,70,-230),(34,-245,-62),(-238,-10,-91)),1,3,18⟩
/-- Rotation entry 219 in the three-prime certificates modulo 17. -/
def o17_219 : Panels.Entry := ⟨((-133,190,-106),(-70,-155,-190),(206,70,-133)),3,3,11⟩
/-- Rotation entry 220 in the three-prime certificates modulo 17. -/
def o17_220 : Panels.Entry := ⟨((-85,238,-34),(170,85,170),(170,34,-187)),3,6,0⟩
/-- Rotation entry 221 in the three-prime certificates modulo 17. -/
def o17_221 : Panels.Entry := ⟨((-135,180,-120),(-120,-180,-135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 222 in the three-prime certificates modulo 17. -/
def o17_222 : Panels.Entry := ⟨((-5,-118,-226),(-190,-149,82),(-170,170,-85)),4,6,9⟩
/-- Rotation entry 223 in the three-prime certificates modulo 17. -/
def o17_223 : Panels.Entry := ⟨((15,180,-180),(36,177,180),(-252,36,15)),0,4,6⟩
/-- Rotation entry 224 in the three-prime certificates modulo 17. -/
def o17_224 : Panels.Entry := ⟨((-153,180,-96),(0,120,225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 225 in the three-prime certificates modulo 17. -/
def o17_225 : Panels.Entry := ⟨((155,170,110),(-70,-85,230),(-190,170,5)),1,0,3⟩
/-- Rotation entry 226 in the three-prime certificates modulo 17. -/
def o17_226 : Panels.Entry := ⟨((37,250,34),(166,-50,187),(190,-5,-170)),1,3,4⟩
/-- Rotation entry 227 in the three-prime certificates modulo 17. -/
def o17_227 : Panels.Entry := ⟨((245,50,50),(70,-197,-146),(10,154,-203)),1,5,5⟩
/-- Rotation entry 228 in the three-prime certificates modulo 17. -/
def o17_228 : Panels.Entry := ⟨((85,238,-34),(-170,85,170),(-170,34,-187)),2,6,0⟩
/-- Rotation entry 229 in the three-prime certificates modulo 17. -/
def o17_229 : Panels.Entry := ⟨((133,206,70),(-190,70,155),(106,-133,190)),3,4,8⟩
/-- Rotation entry 230 in the three-prime certificates modulo 17. -/
def o17_230 : Panels.Entry := ⟨((187,-170,34),(-166,-190,-37),(-50,-5,250)),1,3,5⟩
/-- Rotation entry 231 in the three-prime certificates modulo 17. -/
def o17_231 : Panels.Entry := ⟨((245,-50,50),(50,-5,-250),(-50,-250,-5)),3,0,7⟩
/-- Rotation entry 232 in the three-prime certificates modulo 17. -/
def o17_232 : Panels.Entry := ⟨((-85,170,170),(170,-85,170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 233 in the three-prime certificates modulo 17. -/
def o17_233 : Panels.Entry := ⟨((-153,204,0),(204,153,0),(0,0,255)),0,4,0⟩
/-- Rotation entry 234 in the three-prime certificates modulo 17. -/
def o17_234 : Panels.Entry := ⟨((-255,0,0),(0,-153,-204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 235 in the three-prime certificates modulo 17. -/
def o17_235 : Panels.Entry := ⟨((-245,10,-70),(10,-245,-70),(-70,-70,235)),2,0,11⟩
/-- Rotation entry 236 in the three-prime certificates modulo 17. -/
def o17_236 : Panels.Entry := ⟨((-245,70,-10),(-10,-70,-245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 237 in the three-prime certificates modulo 17. -/
def o17_237 : Panels.Entry := ⟨((-5,110,230),(170,-170,85),(-190,-155,70)),4,0,6⟩
/-- Rotation entry 238 in the three-prime certificates modulo 17. -/
def o17_238 : Panels.Entry := ⟨((-245,-70,-10),(70,-235,-70),(10,-70,245)),4,0,10⟩
/-- Rotation entry 239 in the three-prime certificates modulo 17. -/
def o17_239 : Panels.Entry := ⟨((-15,180,180),(36,-177,180),(-252,-36,15)),0,1,8⟩
/-- Rotation entry 240 in the three-prime certificates modulo 17. -/
def o17_240 : Panels.Entry := ⟨((-135,120,180),(216,63,120),(-12,-216,135)),0,1,11⟩
/-- Rotation entry 241 in the three-prime certificates modulo 17. -/
def o17_241 : Panels.Entry := ⟨((-153,96,-180),(0,-225,-120),(-204,-72,135)),0,1,17⟩
/-- Rotation entry 242 in the three-prime certificates modulo 17. -/
def o17_242 : Panels.Entry := ⟨((-225,-120,0),(96,-180,153),(-72,135,204)),0,2,1⟩
/-- Rotation entry 243 in the three-prime certificates modulo 17. -/
def o17_243 : Panels.Entry := ⟨((-135,120,-180),(72,225,96),(-204,0,153)),0,2,12⟩
/-- Rotation entry 244 in the three-prime certificates modulo 17. -/
def o17_244 : Panels.Entry := ⟨((-153,180,96),(204,135,72),(0,120,-225)),0,2,17⟩
/-- Rotation entry 245 in the three-prime certificates modulo 17. -/
def o17_245 : Panels.Entry := ⟨((-135,180,-120),(12,-135,-216),(-216,-120,63)),0,3,10⟩
/-- Rotation entry 246 in the three-prime certificates modulo 17. -/
def o17_246 : Panels.Entry := ⟨((-177,180,36),(180,180,-15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 247 in the three-prime certificates modulo 17. -/
def o17_247 : Panels.Entry := ⟨((-225,-72,96),(120,-135,180),(0,204,153)),0,6,11⟩
/-- Rotation entry 248 in the three-prime certificates modulo 17. -/
def o17_248 : Panels.Entry := ⟨((-197,154,50),(146,203,-50),(-70,-10,-245)),2,1,7⟩
/-- Rotation entry 249 in the three-prime certificates modulo 17. -/
def o17_249 : Panels.Entry := ⟨((-155,70,-190),(14,-235,-98),(-202,-70,139)),2,2,13⟩
/-- Rotation entry 250 in the three-prime certificates modulo 17. -/
def o17_250 : Panels.Entry := ⟨((-85,230,70),(238,70,59),(-34,-85,238)),2,2,18⟩
/-- Rotation entry 251 in the three-prime certificates modulo 17. -/
def o17_251 : Panels.Entry := ⟨((-91,-10,238),(-62,-245,-34),(-230,70,-85)),2,3,1⟩
/-- Rotation entry 252 in the three-prime certificates modulo 17. -/
def o17_252 : Panels.Entry := ⟨((-155,-170,110),(170,-34,187),(-110,187,134)),2,6,2⟩
/-- Rotation entry 253 in the three-prime certificates modulo 17. -/
def o17_253 : Panels.Entry := ⟨((-203,146,-50),(10,-70,-245),(154,197,-50)),3,1,9⟩
/-- Rotation entry 254 in the three-prime certificates modulo 17. -/
def o17_254 : Panels.Entry := ⟨((-203,-154,10),(-50,50,-245),(-146,197,70)),3,1,13⟩
/-- Rotation entry 255 in the three-prime certificates modulo 17. -/
def o17_255 : Panels.Entry := ⟨((-203,-10,154),(50,-245,50),(-146,-70,-197)),3,3,15⟩
/-- Rotation entry 256 in the three-prime certificates modulo 17. -/
def o17_256 : Panels.Entry := ⟨((-245,-70,10),(50,-197,-154),(50,-146,203)),3,6,9⟩
/-- Rotation entry 257 in the three-prime certificates modulo 17. -/
def o17_257 : Panels.Entry := ⟨((-85,142,194),(170,181,-58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 258 in the three-prime certificates modulo 17. -/
def o17_258 : Panels.Entry := ⟨((-5,230,110),(22,110,-229),(-254,5,-22)),4,2,7⟩
/-- Rotation entry 259 in the three-prime certificates modulo 17. -/
def o17_259 : Panels.Entry := ⟨((-181,-110,142),(170,-170,85),(58,155,194)),4,2,9⟩
/-- Rotation entry 260 in the three-prime certificates modulo 17. -/
def o17_260 : Panels.Entry := ⟨((-85,34,238),(70,-238,59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 261 in the three-prime certificates modulo 17. -/
def o17_261 : Panels.Entry := ⟨((-255,0,0),(0,0,-255),(0,255,0)),0,0,0⟩
/-- Rotation entry 262 in the three-prime certificates modulo 17. -/
def o17_262 : Panels.Entry := ⟨((-187,-170,-34),(34,-85,238),(170,-170,-85)),3,3,0⟩
/-- Rotation entry 263 in the three-prime certificates modulo 17. -/
def o17_263 : Panels.Entry := ⟨((-135,120,-180),(120,-135,-180),(-180,-180,15)),0,0,12⟩
/-- Rotation entry 264 in the three-prime certificates modulo 17. -/
def o17_264 : Panels.Entry := ⟨((-135,-180,-120),(180,-15,-180),(120,-180,135)),0,0,16⟩
/-- Rotation entry 265 in the three-prime certificates modulo 17. -/
def o17_265 : Panels.Entry := ⟨((-155,-170,110),(190,-170,5),(-70,-85,-230)),2,0,2⟩
/-- Rotation entry 266 in the three-prime certificates modulo 17. -/
def o17_266 : Panels.Entry := ⟨((-155,-110,170),(-70,230,85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 267 in the three-prime certificates modulo 17. -/
def o17_267 : Panels.Entry := ⟨((-235,-70,70),(70,10,245),(70,-245,-10)),2,0,7⟩
/-- Rotation entry 268 in the three-prime certificates modulo 17. -/
def o17_268 : Panels.Entry := ⟨((-225,0,120),(-72,204,-135),(-96,-153,-180)),0,1,3⟩
/-- Rotation entry 269 in the three-prime certificates modulo 17. -/
def o17_269 : Panels.Entry := ⟨((-153,0,-204),(180,120,-135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 270 in the three-prime certificates modulo 17. -/
def o17_270 : Panels.Entry := ⟨((-231,0,108),(108,0,231),(0,-255,0)),0,3,2⟩
/-- Rotation entry 271 in the three-prime certificates modulo 17. -/
def o17_271 : Panels.Entry := ⟨((-255,0,0),(0,231,108),(0,-108,231)),0,5,18⟩
/-- Rotation entry 272 in the three-prime certificates modulo 17. -/
def o17_272 : Panels.Entry := ⟨((-37,-166,-190),(-34,-187,170),(-250,50,5)),1,1,9⟩
/-- Rotation entry 273 in the three-prime certificates modulo 17. -/
def o17_273 : Panels.Entry := ⟨((-181,170,-58),(142,85,-194),(-110,-170,-155)),1,2,2⟩
/-- Rotation entry 274 in the three-prime certificates modulo 17. -/
def o17_274 : Panels.Entry := ⟨((-197,70,-146),(50,245,50),(154,10,-203)),1,2,9⟩
/-- Rotation entry 275 in the three-prime certificates modulo 17. -/
def o17_275 : Panels.Entry := ⟨((-187,170,-34),(50,5,-250),(-166,-190,-37)),1,3,5⟩
/-- Rotation entry 276 in the three-prime certificates modulo 17. -/
def o17_276 : Panels.Entry := ⟨((-155,-170,-110),(170,-34,-187),(110,-187,134)),1,5,3⟩
/-- Rotation entry 277 in the three-prime certificates modulo 17. -/
def o17_277 : Panels.Entry := ⟨((-235,98,14),(70,139,202),(-70,-190,155)),1,5,10⟩
/-- Rotation entry 278 in the three-prime certificates modulo 17. -/
def o17_278 : Panels.Entry := ⟨((-85,-34,-238),(70,-245,10),(-230,-62,91)),1,6,8⟩
/-- Rotation entry 279 in the three-prime certificates modulo 17. -/
def o17_279 : Panels.Entry := ⟨((-187,50,166),(34,250,-37),(-170,-5,-190)),2,3,18⟩
/-- Rotation entry 280 in the three-prime certificates modulo 17. -/
def o17_280 : Panels.Entry := ⟨((-245,10,-70),(50,203,-146),(-50,154,197)),2,5,11⟩
/-- Rotation entry 281 in the three-prime certificates modulo 17. -/
def o17_281 : Panels.Entry := ⟨((-245,-50,50),(10,154,203),(70,-197,146)),2,6,6⟩
/-- Rotation entry 282 in the three-prime certificates modulo 17. -/
def o17_282 : Panels.Entry := ⟨((-5,-50,-250),(110,-226,43),(-230,-107,26)),2,6,10⟩
/-- Rotation entry 283 in the three-prime certificates modulo 17. -/
def o17_283 : Panels.Entry := ⟨((-155,110,-170),(-58,181,170),(-194,-142,85)),3,1,1⟩
/-- Rotation entry 284 in the three-prime certificates modulo 17. -/
def o17_284 : Panels.Entry := ⟨((-85,-230,-70),(238,-91,10),(-34,-62,245)),3,1,18⟩
/-- Rotation entry 285 in the three-prime certificates modulo 17. -/
def o17_285 : Panels.Entry := ⟨((-187,-110,134),(170,-155,110),(-34,-170,-187)),3,2,17⟩
/-- Rotation entry 286 in the three-prime certificates modulo 17. -/
def o17_286 : Panels.Entry := ⟨((-155,110,-170),(110,-134,-187),(-170,-187,34)),3,5,1⟩
/-- Rotation entry 287 in the three-prime certificates modulo 17. -/
def o17_287 : Panels.Entry := ⟨((-5,-190,-170),(50,166,-187),(-250,37,-34)),3,5,4⟩
/-- Rotation entry 288 in the three-prime certificates modulo 17. -/
def o17_288 : Panels.Entry := ⟨((5,-170,-190),(50,187,-166),(-250,34,-37)),3,6,2⟩
/-- Rotation entry 289 in the three-prime certificates modulo 17. -/
def o17_289 : Panels.Entry := ⟨((-155,-190,70),(190,-106,133),(70,-133,-206)),3,6,10⟩
/-- Rotation entry 290 in the three-prime certificates modulo 17. -/
def o17_290 : Panels.Entry := ⟨((5,-110,-230),(22,-229,110),(-254,-22,5)),4,1,6⟩
/-- Rotation entry 291 in the three-prime certificates modulo 17. -/
def o17_291 : Panels.Entry := ⟨((-203,146,50),(-10,70,-245),(-154,-197,-50)),4,1,10⟩
/-- Rotation entry 292 in the three-prime certificates modulo 17. -/
def o17_292 : Panels.Entry := ⟨((-203,-154,-10),(146,-197,70),(-50,50,245)),4,1,14⟩
/-- Rotation entry 293 in the three-prime certificates modulo 17. -/
def o17_293 : Panels.Entry := ⟨((-181,-110,142),(170,-170,85),(-58,-155,-194)),4,2,9⟩
/-- Rotation entry 294 in the three-prime certificates modulo 17. -/
def o17_294 : Panels.Entry := ⟨((-59,-70,-238),(70,230,-85),(-238,85,34)),4,3,1⟩
/-- Rotation entry 295 in the three-prime certificates modulo 17. -/
def o17_295 : Panels.Entry := ⟨((-133,-206,70),(106,-133,-190),(-190,70,-155)),4,4,7⟩
/-- Rotation entry 296 in the three-prime certificates modulo 17. -/
def o17_296 : Panels.Entry := ⟨((-229,22,-110),(22,254,5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 297 in the three-prime certificates modulo 17. -/
def o17_297 : Panels.Entry := ⟨((-139,-98,190),(70,-235,-70),(-202,-14,-155)),4,4,10⟩
/-- Rotation entry 298 in the three-prime certificates modulo 17. -/
def o17_298 : Panels.Entry := ⟨((-153,0,204),(0,-255,0),(-204,0,-153)),0,3,0⟩
/-- Rotation entry 299 in the three-prime certificates modulo 17. -/
def o17_299 : Panels.Entry := ⟨((-187,-34,170),(-34,-238,-85),(-170,85,-170)),1,4,0⟩
/-- Rotation entry 300 in the three-prime certificates modulo 17. -/
def o17_300 : Panels.Entry := ⟨((-187,-34,-170),(170,-85,-170),(-34,-238,85)),2,4,0⟩
/-- Rotation entry 301 in the three-prime certificates modulo 17. -/
def o17_301 : Panels.Entry := ⟨((-187,-170,34),(-34,85,238),(170,-170,85)),4,2,0⟩
/-- Rotation entry 302 in the three-prime certificates modulo 17. -/
def o17_302 : Panels.Entry := ⟨((-255,0,0),(0,-120,225),(0,225,120)),0,0,17⟩
/-- Rotation entry 303 in the three-prime certificates modulo 17. -/
def o17_303 : Panels.Entry := ⟨((-155,-190,-70),(110,-5,-230),(-170,170,-85)),4,0,9⟩
/-- Rotation entry 304 in the three-prime certificates modulo 17. -/
def o17_304 : Panels.Entry := ⟨((-153,-204,0),(180,-135,-120),(96,-72,225)),0,1,6⟩
/-- Rotation entry 305 in the three-prime certificates modulo 17. -/
def o17_305 : Panels.Entry := ⟨((-135,180,120),(-12,135,-216),(-216,-120,-63)),0,2,9⟩
/-- Rotation entry 306 in the three-prime certificates modulo 17. -/
def o17_306 : Panels.Entry := ⟨((-177,180,-36),(36,-15,-252),(-180,-180,-15)),0,2,11⟩
/-- Rotation entry 307 in the three-prime certificates modulo 17. -/
def o17_307 : Panels.Entry := ⟨((-135,-204,-72),(120,0,-225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 308 in the three-prime certificates modulo 17. -/
def o17_308 : Panels.Entry := ⟨((-135,12,216),(180,-135,120),(-120,-216,-63)),0,5,5⟩
/-- Rotation entry 309 in the three-prime certificates modulo 17. -/
def o17_309 : Panels.Entry := ⟨((-135,-204,72),(120,0,225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 310 in the three-prime certificates modulo 17. -/
def o17_310 : Panels.Entry := ⟨((-225,-96,-72),(120,-180,-135),(0,153,-204)),0,6,15⟩
/-- Rotation entry 311 in the three-prime certificates modulo 17. -/
def o17_311 : Panels.Entry := ⟨((-197,154,-50),(146,203,50),(70,10,-245)),1,1,8⟩
/-- Rotation entry 312 in the three-prime certificates modulo 17. -/
def o17_312 : Panels.Entry := ⟨((-85,170,-170),(-82,149,190),(-226,-118,-5)),2,1,9⟩
/-- Rotation entry 313 in the three-prime certificates modulo 17. -/
def o17_313 : Panels.Entry := ⟨((-155,-194,-58),(170,-85,-170),(-110,142,-181)),2,6,5⟩
/-- Rotation entry 314 in the three-prime certificates modulo 17. -/
def o17_314 : Panels.Entry := ⟨((-197,-70,-146),(-50,245,-50),(154,-10,-203)),3,2,15⟩
/-- Rotation entry 315 in the three-prime certificates modulo 17. -/
def o17_315 : Panels.Entry := ⟨((-85,-170,170),(142,-181,-110),(-194,-58,-155)),3,4,11⟩
/-- Rotation entry 316 in the three-prime certificates modulo 17. -/
def o17_316 : Panels.Entry := ⟨((-91,-62,230),(10,245,70),(-238,34,-85)),3,4,14⟩
/-- Rotation entry 317 in the three-prime certificates modulo 17. -/
def o17_317 : Panels.Entry := ⟨((-187,-134,110),(34,-187,-170),(-170,110,-155)),3,4,18⟩
/-- Rotation entry 318 in the three-prime certificates modulo 17. -/
def o17_318 : Panels.Entry := ⟨((-245,50,-50),(70,146,-197),(10,203,154)),3,5,7⟩
/-- Rotation entry 319 in the three-prime certificates modulo 17. -/
def o17_319 : Panels.Entry := ⟨((-245,-70,10),(50,-146,203),(50,-197,-154)),3,6,9⟩
/-- Rotation entry 320 in the three-prime certificates modulo 17. -/
def o17_320 : Panels.Entry := ⟨((-155,-202,-14),(190,-139,-98),(70,-70,235)),3,6,14⟩
/-- Rotation entry 321 in the three-prime certificates modulo 17. -/
def o17_321 : Panels.Entry := ⟨((-133,106,190),(70,-190,155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 322 in the three-prime certificates modulo 17. -/
def o17_322 : Panels.Entry := ⟨((-107,26,230),(50,250,-5),(-226,43,-110)),4,4,8⟩
/-- Rotation entry 323 in the three-prime certificates modulo 17. -/
def o17_323 : Panels.Entry := ⟨((-91,-62,-230),(-10,-245,70),(-238,34,85)),4,4,13⟩
/-- Rotation entry 324 in the three-prime certificates modulo 17. -/
def o17_324 : Panels.Entry := ⟨((85,-238,-34),(170,85,-170),(-170,-34,-187)),4,5,0⟩
/-- Rotation entry 325 in the three-prime certificates modulo 17. -/
def o17_325 : Panels.Entry := ⟨((-225,0,-120),(0,255,0),(-120,0,225)),0,0,2⟩
/-- Rotation entry 326 in the three-prime certificates modulo 17. -/
def o17_326 : Panels.Entry := ⟨((-225,120,0),(0,0,255),(120,225,0)),0,0,4⟩
/-- Rotation entry 327 in the three-prime certificates modulo 17. -/
def o17_327 : Panels.Entry := ⟨((-135,-120,180),(-180,180,-15),(-120,-135,-180)),0,0,13⟩
/-- Rotation entry 328 in the three-prime certificates modulo 17. -/
def o17_328 : Panels.Entry := ⟨((5,50,-250),(250,-50,-5),(-50,-245,-50)),1,0,9⟩
/-- Rotation entry 329 in the three-prime certificates modulo 17. -/
def o17_329 : Panels.Entry := ⟨((5,-230,110),(190,-70,-155),(-170,-85,-170)),3,0,8⟩
/-- Rotation entry 330 in the three-prime certificates modulo 17. -/
def o17_330 : Panels.Entry := ⟨((-155,-190,70),(-170,170,85),(-110,5,-230)),3,0,10⟩
/-- Rotation entry 331 in the three-prime certificates modulo 17. -/
def o17_331 : Panels.Entry := ⟨((-135,-180,120),(204,-153,0),(72,96,225)),0,1,15⟩
/-- Rotation entry 332 in the three-prime certificates modulo 17. -/
def o17_332 : Panels.Entry := ⟨((-135,-216,-12),(120,-63,-216),(180,-120,135)),0,6,8⟩
/-- Rotation entry 333 in the three-prime certificates modulo 17. -/
def o17_333 : Panels.Entry := ⟨((5,-226,-118),(-190,-82,149),(-170,85,-170)),1,5,14⟩
/-- Rotation entry 334 in the three-prime certificates modulo 17. -/
def o17_334 : Panels.Entry := ⟨((-5,-230,-110),(250,-26,43),(-50,-107,226)),1,6,6⟩
/-- Rotation entry 335 in the three-prime certificates modulo 17. -/
def o17_335 : Panels.Entry := ⟨((-235,14,-98),(-70,155,190),(-70,-202,139)),2,5,14⟩
/-- Rotation entry 336 in the three-prime certificates modulo 17. -/
def o17_336 : Panels.Entry := ⟨((-85,-238,34),(230,-70,85),(-70,59,238)),2,6,1⟩
/-- Rotation entry 337 in the three-prime certificates modulo 17. -/
def o17_337 : Panels.Entry := ⟨((-245,-34,-62),(-70,85,230),(10,-238,91)),3,5,3⟩
/-- Rotation entry 338 in the three-prime certificates modulo 17. -/
def o17_338 : Panels.Entry := ⟨((-149,-118,170),(190,5,170),(82,-226,-85)),4,4,1⟩
/-- Rotation entry 339 in the three-prime certificates modulo 17. -/
def o17_339 : Panels.Entry := ⟨((-85,-170,170),(-34,-170,-187),(-238,85,-34)),3,2,0⟩
/-- Rotation entry 340 in the three-prime certificates modulo 17. -/
def o17_340 : Panels.Entry := ⟨((-187,-166,50),(-170,190,-5),(34,37,250)),1,1,18⟩
/-- Rotation entry 341 in the three-prime certificates modulo 17. -/
def o17_341 : Panels.Entry := ⟨((-155,-194,58),(-110,142,181),(170,-85,170)),1,5,6⟩
/-- Rotation entry 342 in the three-prime certificates modulo 17. -/
def o17_342 : Panels.Entry := ⟨((-85,170,170),(34,187,-170),(-238,-34,-85)),1,1,0⟩
/-- Rotation entry 343 in the three-prime certificates modulo 17. -/
def o17_343 : Panels.Entry := ⟨((-135,120,180),(180,180,15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 344 in the three-prime certificates modulo 17. -/
def o17_344 : Panels.Entry := ⟨((-155,70,-190),(170,-85,-170),(110,230,-5)),2,0,13⟩
/-- Rotation entry 345 in the three-prime certificates modulo 17. -/
def o17_345 : Panels.Entry := ⟨((-245,-10,-70),(-70,70,235),(10,245,-70)),4,0,13⟩
/-- Rotation entry 346 in the three-prime certificates modulo 17. -/
def o17_346 : Panels.Entry := ⟨((5,250,-50),(-50,50,245),(-250,-5,-50)),4,0,14⟩
/-- Rotation entry 347 in the three-prime certificates modulo 17. -/
def o17_347 : Panels.Entry := ⟨((-255,0,0),(0,-252,-39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 348 in the three-prime certificates modulo 17. -/
def o17_348 : Panels.Entry := ⟨((5,-190,-170),(250,37,-34),(-50,166,-187)),2,5,1⟩
/-- Rotation entry 349 in the three-prime certificates modulo 17. -/
def o17_349 : Panels.Entry := ⟨((-37,190,-166),(34,170,187),(-250,-5,50)),3,2,13⟩
/-- Rotation entry 350 in the three-prime certificates modulo 17. -/
def o17_350 : Panels.Entry := ⟨((-155,194,-58),(-170,-85,170),(-110,-142,-181)),4,5,7⟩
/-- Rotation entry 351 in the three-prime certificates modulo 17. -/
def o17_351 : Panels.Entry := ⟨((-155,-58,194),(-110,-181,-142),(-170,170,-85)),4,6,6⟩
/-- Rotation entry 352 in the three-prime certificates modulo 17. -/
def o17_352 : Panels.Entry := ⟨((-85,170,-170),(34,187,170),(238,34,-85)),2,1,0⟩
/-- Rotation entry 353 in the three-prime certificates modulo 17. -/
def o17_353 : Panels.Entry := ⟨((5,-110,-230),(250,-43,26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 354 in the three-prime certificates modulo 17. -/
def o17_354 : Panels.Entry := ⟨((85,-170,-170),(238,34,85),(34,187,-170)),1,1,0⟩
/-- Rotation entry 355 in the three-prime certificates modulo 17. -/
def o17_355 : Panels.Entry := ⟨((-85,-230,70),(-170,110,155),(-170,5,-190)),4,0,17⟩
/-- Rotation entry 356 in the three-prime certificates modulo 17. -/
def o17_356 : Panels.Entry := ⟨((-153,-204,0),(-180,135,120),(96,-72,225)),0,1,6⟩
/-- Rotation entry 357 in the three-prime certificates modulo 17. -/
def o17_357 : Panels.Entry := ⟨((-153,-180,96),(-204,135,-72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 358 in the three-prime certificates modulo 17. -/
def o17_358 : Panels.Entry := ⟨((-225,-120,0),(72,-135,204),(96,-180,-153)),0,3,1⟩
/-- Rotation entry 359 in the three-prime certificates modulo 17. -/
def o17_359 : Panels.Entry := ⟨((39,0,-252),(0,255,0),(-252,0,-39)),0,3,3⟩
/-- Rotation entry 360 in the three-prime certificates modulo 17. -/
def o17_360 : Panels.Entry := ⟨((135,-12,-216),(180,-135,120),(-120,-216,-63)),0,5,5⟩
/-- Rotation entry 361 in the three-prime certificates modulo 17. -/
def o17_361 : Panels.Entry := ⟨((135,-216,12),(120,63,-216),(-180,-120,-135)),0,5,6⟩
/-- Rotation entry 362 in the three-prime certificates modulo 17. -/
def o17_362 : Panels.Entry := ⟨((-255,0,0),(0,-231,108),(0,-108,-231)),0,6,17⟩
/-- Rotation entry 363 in the three-prime certificates modulo 17. -/
def o17_363 : Panels.Entry := ⟨((59,-70,-238),(-70,230,-85),(-238,-85,-34)),1,2,4⟩
/-- Rotation entry 364 in the three-prime certificates modulo 17. -/
def o17_364 : Panels.Entry := ⟨((-37,-250,-34),(166,-50,187),(190,-5,-170)),1,3,4⟩
/-- Rotation entry 365 in the three-prime certificates modulo 17. -/
def o17_365 : Panels.Entry := ⟨((-43,110,-226),(26,230,107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 366 in the three-prime certificates modulo 17. -/
def o17_366 : Panels.Entry := ⟨((5,-250,50),(-110,43,226),(-230,-26,-107)),1,6,11⟩
/-- Rotation entry 367 in the three-prime certificates modulo 17. -/
def o17_367 : Panels.Entry := ⟨((-85,-70,-230),(238,-59,-70),(34,238,-85)),2,4,17⟩
/-- Rotation entry 368 in the three-prime certificates modulo 17. -/
def o17_368 : Panels.Entry := ⟨((-85,-170,-170),(-82,-149,190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 369 in the three-prime certificates modulo 17. -/
def o17_369 : Panels.Entry := ⟨((15,-180,180),(-180,120,135),(-180,-135,-120)),0,0,7⟩
/-- Rotation entry 370 in the three-prime certificates modulo 17. -/
def o17_370 : Panels.Entry := ⟨((-135,-180,120),(72,96,225),(204,-153,0)),0,1,15⟩
/-- Rotation entry 371 in the three-prime certificates modulo 17. -/
def o17_371 : Panels.Entry := ⟨((-153,0,204),(-96,225,-72),(-180,-120,-135)),0,3,6⟩
/-- Rotation entry 372 in the three-prime certificates modulo 17. -/
def o17_372 : Panels.Entry := ⟨((-155,190,-70),(70,133,206),(-190,-106,133)),2,6,15⟩
/-- Rotation entry 373 in the three-prime certificates modulo 17. -/
def o17_373 : Panels.Entry := ⟨((-197,50,-154),(-146,50,203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 374 in the three-prime certificates modulo 17. -/
def o17_374 : Panels.Entry := ⟨((-5,-190,170),(250,-37,-34),(-50,-166,-187)),4,6,4⟩
/-- Rotation entry 375 in the three-prime certificates modulo 17. -/
def o17_375 : Panels.Entry := ⟨((85,-194,142),(170,-58,-181),(-170,-155,-110)),1,6,18⟩
/-- Rotation entry 376 in the three-prime certificates modulo 17. -/
def o17_376 : Panels.Entry := ⟨((-43,-250,-26),(-110,-5,230),(226,-50,107)),2,3,15⟩
/-- Rotation entry 377 in the three-prime certificates modulo 17. -/
def o17_377 : Panels.Entry := ⟨((149,-170,-118),(190,170,-5),(-82,85,-226)),3,2,3⟩
/-- Rotation entry 378 in the three-prime certificates modulo 17. -/
def o17_378 : Panels.Entry := ⟨((85,170,-170),(170,-170,-85),(-170,-85,-170)),3,0,0⟩
/-- Rotation entry 379 in the three-prime certificates modulo 17. -/
def o17_379 : Panels.Entry := ⟨((-235,-70,-70),(-70,-10,245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 380 in the three-prime certificates modulo 17. -/
def o17_380 : Panels.Entry := ⟨((-187,134,-110),(-170,-110,155),(-34,-187,-170)),2,1,18⟩
/-- Rotation entry 381 in the three-prime certificates modulo 17. -/
def o17_381 : Panels.Entry := ⟨((-5,-170,-190),(-50,187,-166),(-250,-34,37)),2,6,3⟩
/-- Rotation entry 382 in the three-prime certificates modulo 17. -/
def o17_382 : Panels.Entry := ⟨((-235,70,-70),(-98,-139,190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 383 in the three-prime certificates modulo 17. -/
def o17_383 : Panels.Entry := ⟨((-85,70,-230),(-34,238,85),(238,59,-70)),4,1,18⟩
/-- Rotation entry 384 in the three-prime certificates modulo 17. -/
def o17_384 : Panels.Entry := ⟨((85,-34,-238),(70,-238,59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 385 in the three-prime certificates modulo 17. -/
def o17_385 : Panels.Entry := ⟨((155,-70,-190),(-14,235,-98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 386 in the three-prime certificates modulo 17. -/
def o17_386 : Panels.Entry := ⟨((-5,-250,50),(-230,26,107),(-110,-43,-226)),4,6,14⟩
/-- Rotation entry 387 in the three-prime certificates modulo 17. -/
def o17_387 : Panels.Entry := ⟨((-245,-10,70),(-70,70,-235),(-10,-245,-70)),3,0,14⟩
/-- Rotation entry 388 in the three-prime certificates modulo 17. -/
def o17_388 : Panels.Entry := ⟨((-155,-170,-110),(58,-170,181),(194,-85,-142)),1,3,3⟩
/-- Rotation entry 389 in the three-prime certificates modulo 17. -/
def o17_389 : Panels.Entry := ⟨((-187,-34,170),(166,37,190),(-50,250,-5)),1,4,5⟩
/-- Rotation entry 390 in the three-prime certificates modulo 17. -/
def o17_390 : Panels.Entry := ⟨((-187,-166,-50),(34,37,-250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 391 in the three-prime certificates modulo 17. -/
def o17_391 : Panels.Entry := ⟨((-85,-170,170),(238,-85,34),(34,170,187)),3,2,0⟩
/-- Rotation entry 392 in the three-prime certificates modulo 17. -/
def o17_392 : Panels.Entry := ⟨((-187,170,-34),(170,170,-85),(34,85,238)),1,3,0⟩
/-- Rotation entry 393 in the three-prime certificates modulo 17. -/
def o17_393 : Panels.Entry := ⟨((-245,-50,-50),(50,-250,5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 394 in the three-prime certificates modulo 17. -/
def o17_394 : Panels.Entry := ⟨((-235,-70,70),(70,10,245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 395 in the three-prime certificates modulo 17. -/
def o17_395 : Panels.Entry := ⟨((-5,50,-250),(50,-245,-50),(-250,-50,-5)),4,0,16⟩
/-- Rotation entry 396 in the three-prime certificates modulo 17. -/
def o17_396 : Panels.Entry := ⟨((-155,190,70),(-70,-133,206),(-190,-106,-133)),1,5,16⟩
/-- Rotation entry 397 in the three-prime certificates modulo 17. -/
def o17_397 : Panels.Entry := ⟨((-59,238,-70),(238,34,-85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 398 in the three-prime certificates modulo 17. -/
def o17_398 : Panels.Entry := ⟨((-139,98,190),(-70,-235,70),(-202,14,-155)),2,1,16⟩
/-- Rotation entry 399 in the three-prime certificates modulo 17. -/
def o17_399 : Panels.Entry := ⟨((-149,-170,-118),(82,85,-226),(-190,170,-5)),2,3,2⟩
/-- Rotation entry 400 in the three-prime certificates modulo 17. -/
def o17_400 : Panels.Entry := ⟨((-85,170,-170),(226,-5,-118),(82,190,149)),2,3,14⟩
/-- Rotation entry 401 in the three-prime certificates modulo 17. -/
def o17_401 : Panels.Entry := ⟨((-91,230,-62),(238,85,-34),(10,70,245)),2,3,16⟩
/-- Rotation entry 402 in the three-prime certificates modulo 17. -/
def o17_402 : Panels.Entry := ⟨((-245,34,62),(70,85,230),(-10,-238,91)),2,5,2⟩
/-- Rotation entry 403 in the three-prime certificates modulo 17. -/
def o17_403 : Panels.Entry := ⟨((-5,250,50),(190,37,-166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 404 in the three-prime certificates modulo 17. -/
def o17_404 : Panels.Entry := ⟨((-229,-110,-22),(110,-230,5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 405 in the three-prime certificates modulo 17. -/
def o17_405 : Panels.Entry := ⟨((-155,170,-110),(194,85,-142),(58,170,181)),3,3,3⟩
/-- Rotation entry 406 in the three-prime certificates modulo 17. -/
def o17_406 : Panels.Entry := ⟨((-133,190,-106),(206,70,-133),(-70,-155,-190)),3,3,11⟩
/-- Rotation entry 407 in the three-prime certificates modulo 17. -/
def o17_407 : Panels.Entry := ⟨((5,226,-118),(170,85,170),(-190,82,149)),3,6,12⟩
/-- Rotation entry 408 in the three-prime certificates modulo 17. -/
def o17_408 : Panels.Entry := ⟨((5,250,50),(170,34,-187),(-190,37,-166)),3,6,13⟩
/-- Rotation entry 409 in the three-prime certificates modulo 17. -/
def o17_409 : Panels.Entry := ⟨((-245,-10,-70),(-62,-91,230),(34,-238,-85)),4,1,13⟩
/-- Rotation entry 410 in the three-prime certificates modulo 17. -/
def o17_410 : Panels.Entry := ⟨((-235,70,70),(14,-155,202),(-98,-190,-139)),4,2,5⟩
/-- Rotation entry 411 in the three-prime certificates modulo 17. -/
def o17_411 : Panels.Entry := ⟨((-107,50,-226),(230,-5,-110),(26,250,43)),4,2,15⟩
/-- Rotation entry 412 in the three-prime certificates modulo 17. -/
def o17_412 : Panels.Entry := ⟨((-139,190,-98),(202,155,14),(70,-70,-235)),4,3,13⟩
/-- Rotation entry 413 in the three-prime certificates modulo 17. -/
def o17_413 : Panels.Entry := ⟨((-245,10,70),(70,70,235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 414 in the three-prime certificates modulo 17. -/
def o17_414 : Panels.Entry := ⟨((-5,170,-190),(230,85,70),(110,-170,-155)),4,0,3⟩
/-- Rotation entry 415 in the three-prime certificates modulo 17. -/
def o17_415 : Panels.Entry := ⟨((-225,0,-120),(-96,-153,180),(-72,204,135)),0,1,2⟩
/-- Rotation entry 416 in the three-prime certificates modulo 17. -/
def o17_416 : Panels.Entry := ⟨((-135,204,72),(-180,-153,96),(-120,0,-225)),0,5,3⟩
/-- Rotation entry 417 in the three-prime certificates modulo 17. -/
def o17_417 : Panels.Entry := ⟨((133,190,-106),(70,-155,-190),(-206,70,-133)),2,2,14⟩
/-- Rotation entry 418 in the three-prime certificates modulo 17. -/
def o17_418 : Panels.Entry := ⟨((-155,110,170),(194,142,85),(-58,181,-170)),4,1,1⟩
/-- Rotation entry 419 in the three-prime certificates modulo 17. -/
def o17_419 : Panels.Entry := ⟨((135,180,-120),(120,-180,-135),(-180,15,-180)),0,0,15⟩
/-- Rotation entry 420 in the three-prime certificates modulo 17. -/
def o17_420 : Panels.Entry := ⟨((5,-118,-226),(190,-149,82),(170,170,-85)),1,6,16⟩
/-- Rotation entry 421 in the three-prime certificates modulo 17. -/
def o17_421 : Panels.Entry := ⟨((-155,170,110),(70,-85,230),(190,170,5)),4,0,2⟩
/-- Rotation entry 422 in the three-prime certificates modulo 17. -/
def o17_422 : Panels.Entry := ⟨((91,10,-238),(-62,-245,-34),(-230,70,-85)),2,3,1⟩
/-- Rotation entry 423 in the three-prime certificates modulo 17. -/
def o17_423 : Panels.Entry := ⟨((107,230,-26),(50,5,250),(-226,110,43)),2,3,6⟩
/-- Rotation entry 424 in the three-prime certificates modulo 17. -/
def o17_424 : Panels.Entry := ⟨((-37,250,34),(-166,-50,187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 425 in the three-prime certificates modulo 17. -/
def o17_425 : Panels.Entry := ⟨((-133,206,70),(190,70,155),(-106,-133,190)),2,1,5⟩
/-- Rotation entry 426 in the three-prime certificates modulo 17. -/
def o17_426 : Panels.Entry := ⟨((-187,-170,34),(166,-190,-37),(50,-5,250)),4,2,8⟩
/-- Rotation entry 427 in the three-prime certificates modulo 17. -/
def o17_427 : Panels.Entry := ⟨((-107,-26,230),(-50,250,5),(-226,-43,-110)),2,1,6⟩
/-- Rotation entry 428 in the three-prime certificates modulo 17. -/
def o17_428 : Panels.Entry := ⟨((-245,-50,50),(-50,-5,-250),(50,-250,-5)),2,0,6⟩
/-- Rotation entry 429 in the three-prime certificates modulo 17. -/
def o17_429 : Panels.Entry := ⟨((225,120,0),(120,-225,0),(0,0,-255)),0,0,1⟩
/-- Rotation entry 430 in the three-prime certificates modulo 17. -/
def o17_430 : Panels.Entry := ⟨((-153,204,0),(96,72,225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 431 in the three-prime certificates modulo 17. -/
def o17_431 : Panels.Entry := ⟨((139,202,70),(190,-155,70),(-98,-14,235)),1,1,7⟩
/-- Rotation entry 432 in the three-prime certificates modulo 17. -/
def o17_432 : Panels.Entry := ⟨((197,146,-70),(154,-203,10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 433 in the three-prime certificates modulo 17. -/
def o17_433 : Panels.Entry := ⟨((-149,190,82),(-118,5,-226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 434 in the three-prime certificates modulo 17. -/
def o17_434 : Panels.Entry := ⟨((203,-10,-154),(146,-70,197),(50,245,50)),1,3,9⟩
/-- Rotation entry 435 in the three-prime certificates modulo 17. -/
def o17_435 : Panels.Entry := ⟨((-43,110,-226),(-250,5,50),(26,230,107)),1,3,11⟩
/-- Rotation entry 436 in the three-prime certificates modulo 17. -/
def o17_436 : Panels.Entry := ⟨((153,204,0),(-96,72,225),(-180,135,-120)),0,1,5⟩
/-- Rotation entry 437 in the three-prime certificates modulo 17. -/
def o17_437 : Panels.Entry := ⟨((85,230,-70),(-34,85,238),(238,-70,59)),4,2,17⟩
/-- Rotation entry 438 in the three-prime certificates modulo 17. -/
def o17_438 : Panels.Entry := ⟨((-85,70,-230),(-34,-245,-62),(238,-10,-91)),4,2,18⟩
/-- Rotation entry 439 in the three-prime certificates modulo 17. -/
def o17_439 : Panels.Entry := ⟨((153,96,180),(204,-72,-135),(0,225,-120)),0,4,18⟩
/-- Rotation entry 440 in the three-prime certificates modulo 17. -/
def o17_440 : Panels.Entry := ⟨((-153,0,-204),(-96,225,72),(180,120,-135)),0,2,5⟩
/-- Rotation entry 441 in the three-prime certificates modulo 17. -/
def o17_441 : Panels.Entry := ⟨((153,0,-204),(96,225,72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 442 in the three-prime certificates modulo 17. -/
def o17_442 : Panels.Entry := ⟨((-197,154,-50),(70,10,-245),(146,203,50)),1,1,8⟩
/-- Rotation entry 443 in the three-prime certificates modulo 17. -/
def o17_443 : Panels.Entry := ⟨((-139,202,70),(-190,-155,70),(98,-14,235)),4,4,6⟩
/-- Rotation entry 444 in the three-prime certificates modulo 17. -/
def o17_444 : Panels.Entry := ⟨((-153,96,180),(-204,-72,-135),(0,225,-120)),0,1,18⟩
/-- Rotation entry 445 in the three-prime certificates modulo 17. -/
def o17_445 : Panels.Entry := ⟨((197,154,-50),(-70,10,-245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 446 in the three-prime certificates modulo 17. -/
def o17_446 : Panels.Entry := ⟨((-245,50,50),(-70,-197,-146),(-10,154,-203)),4,5,8⟩
/-- Rotation entry 447 in the three-prime certificates modulo 17. -/
def o17_447 : Panels.Entry := ⟨((-135,180,120),(-72,96,-225),(204,153,0)),0,4,9⟩
/-- Rotation entry 448 in the three-prime certificates modulo 17. -/
def o17_448 : Panels.Entry := ⟨((155,70,190),(-202,70,139),(14,235,-98)),4,2,11⟩
/-- Rotation entry 449 in the three-prime certificates modulo 17. -/
def o17_449 : Panels.Entry := ⟨((-225,120,0),(-120,-225,0),(0,0,-255)),0,0,4⟩
/-- Rotation entry 450 in the three-prime certificates modulo 17. -/
def o17_450 : Panels.Entry := ⟨((149,190,82),(118,5,-226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 451 in the three-prime certificates modulo 17. -/
def o17_451 : Panels.Entry := ⟨((43,110,-226),(250,5,50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 452 in the three-prime certificates modulo 17. -/
def o17_452 : Panels.Entry := ⟨((-203,-10,-154),(-146,-70,197),(-50,245,50)),4,2,16⟩
/-- Rotation entry 453 in the three-prime certificates modulo 17. -/
def o17_453 : Panels.Entry := ⟨((-197,146,-70),(-154,-203,10),(50,-50,-245)),4,4,14⟩
/-- Rotation entry 454 in the three-prime certificates modulo 17. -/
def o17_454 : Panels.Entry := ⟨((135,180,120),(72,96,-225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 455 in the three-prime certificates modulo 17. -/
def o17_455 : Panels.Entry := ⟨((-155,70,190),(202,70,139),(-14,235,-98)),1,3,14⟩
/-- Rotation entry 456 in the three-prime certificates modulo 17. -/
def o17_456 : Panels.Entry := ⟨((-85,230,-70),(34,85,238),(-238,-70,59)),1,3,17⟩
/-- Rotation entry 457 in the three-prime certificates modulo 17. -/
def o17_457 : Panels.Entry := ⟨((15,-180,180),(-180,120,135),(180,135,120)),0,0,7⟩
/-- Rotation entry 458 in the three-prime certificates modulo 17. -/
def o17_458 : Panels.Entry := ⟨((85,-70,230),(-170,155,110),(-170,-190,5)),4,0,18⟩
/-- Rotation entry 459 in the three-prime certificates modulo 17. -/
def o17_459 : Panels.Entry := ⟨((231,0,108),(108,0,-231),(0,-255,0)),0,2,3⟩
/-- Rotation entry 460 in the three-prime certificates modulo 17. -/
def o17_460 : Panels.Entry := ⟨((-177,-180,-36),(36,15,-252),(180,-180,15)),0,2,13⟩
/-- Rotation entry 461 in the three-prime certificates modulo 17. -/
def o17_461 : Panels.Entry := ⟨((-63,-216,120),(-120,135,180),(216,12,135)),0,4,12⟩
/-- Rotation entry 462 in the three-prime certificates modulo 17. -/
def o17_462 : Panels.Entry := ⟨((133,-206,-70),(106,133,-190),(190,70,155)),2,1,5⟩
/-- Rotation entry 463 in the three-prime certificates modulo 17. -/
def o17_463 : Panels.Entry := ⟨((187,-170,-34),(166,190,-37),(-50,-5,-250)),2,2,6⟩
/-- Rotation entry 464 in the three-prime certificates modulo 17. -/
def o17_464 : Panels.Entry := ⟨((149,-82,190),(-170,85,170),(-118,-226,-5)),2,4,5⟩
/-- Rotation entry 465 in the three-prime certificates modulo 17. -/
def o17_465 : Panels.Entry := ⟨((-43,-226,-110),(26,107,-230),(250,-50,5)),2,4,10⟩
/-- Rotation entry 466 in the three-prime certificates modulo 17. -/
def o17_466 : Panels.Entry := ⟨((155,-70,190),(-70,206,133),(-190,-133,106)),2,5,13⟩
/-- Rotation entry 467 in the three-prime certificates modulo 17. -/
def o17_467 : Panels.Entry := ⟨((-85,-230,-70),(-238,70,59),(34,-85,238)),3,3,18⟩
/-- Rotation entry 468 in the three-prime certificates modulo 17. -/
def o17_468 : Panels.Entry := ⟨((5,-110,230),(50,226,107),(250,-43,-26)),3,6,5⟩
/-- Rotation entry 469 in the three-prime certificates modulo 17. -/
def o17_469 : Panels.Entry := ⟨((-107,-226,50),(-230,110,5),(-26,-43,-250)),4,1,12⟩
/-- Rotation entry 470 in the three-prime certificates modulo 17. -/
def o17_470 : Panels.Entry := ⟨((5,-254,22),(-110,-22,-229),(-230,5,110)),4,6,15⟩
/-- Rotation entry 471 in the three-prime certificates modulo 17. -/
def o17_471 : Panels.Entry := ⟨((-5,-250,-50),(250,5,-50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 472 in the three-prime certificates modulo 17. -/
def o17_472 : Panels.Entry := ⟨((155,70,190),(-110,230,5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 473 in the three-prime certificates modulo 17. -/
def o17_473 : Panels.Entry := ⟨((63,-120,216),(-216,-135,-12),(-120,180,135)),0,3,15⟩
/-- Rotation entry 474 in the three-prime certificates modulo 17. -/
def o17_474 : Panels.Entry := ⟨((225,0,120),(72,204,-135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 475 in the three-prime certificates modulo 17. -/
def o17_475 : Panels.Entry := ⟨((181,58,170),(-142,194,85),(-110,-155,170)),2,1,1⟩
/-- Rotation entry 476 in the three-prime certificates modulo 17. -/
def o17_476 : Panels.Entry := ⟨((149,-190,82),(-170,-170,-85),(118,-5,-226)),2,2,8⟩
/-- Rotation entry 477 in the three-prime certificates modulo 17. -/
def o17_477 : Panels.Entry := ⟨((85,-230,-70),(238,70,59),(-34,-85,238)),2,2,18⟩
/-- Rotation entry 478 in the three-prime certificates modulo 17. -/
def o17_478 : Panels.Entry := ⟨((85,-238,34),(-230,-91,-62),(70,-10,-245)),3,6,6⟩
/-- Rotation entry 479 in the three-prime certificates modulo 17. -/
def o17_479 : Panels.Entry := ⟨((-15,-180,180),(180,120,135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 480 in the three-prime certificates modulo 17. -/
def o17_480 : Panels.Entry := ⟨((-85,70,230),(-170,-190,-5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 481 in the three-prime certificates modulo 17. -/
def o17_481 : Panels.Entry := ⟨((-155,-110,170),(-190,5,-170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 482 in the three-prime certificates modulo 17. -/
def o17_482 : Panels.Entry := ⟨((-181,58,170),(142,194,85),(110,-155,170)),3,4,4⟩
/-- Rotation entry 483 in the three-prime certificates modulo 17. -/
def o17_483 : Panels.Entry := ⟨((63,-216,120),(120,135,180),(-216,12,135)),0,1,13⟩
/-- Rotation entry 484 in the three-prime certificates modulo 17. -/
def o17_484 : Panels.Entry := ⟨((85,-170,170),(-194,58,155),(142,181,110)),2,1,14⟩
/-- Rotation entry 485 in the three-prime certificates modulo 17. -/
def o17_485 : Panels.Entry := ⟨((-43,-26,250),(-226,-107,-50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 486 in the three-prime certificates modulo 17. -/
def o17_486 : Panels.Entry := ⟨((197,-146,70),(50,-50,-245),(154,203,-10)),4,4,14⟩
/-- Rotation entry 487 in the three-prime certificates modulo 17. -/
def o17_487 : Panels.Entry := ⟨((107,-226,-50),(230,110,-5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 488 in the three-prime certificates modulo 17. -/
def o17_488 : Panels.Entry := ⟨((-133,-206,-70),(-106,133,-190),(-190,70,155)),3,4,8⟩
/-- Rotation entry 489 in the three-prime certificates modulo 17. -/
def o17_489 : Panels.Entry := ⟨((-135,-120,-180),(-216,63,120),(12,-216,135)),0,4,14⟩
/-- Rotation entry 490 in the three-prime certificates modulo 17. -/
def o17_490 : Panels.Entry := ⟨((5,-230,110),(-50,107,226),(-250,-26,-43)),3,5,8⟩
/-- Rotation entry 491 in the three-prime certificates modulo 17. -/
def o17_491 : Panels.Entry := ⟨((91,-238,-10),(230,85,70),(62,34,-245)),4,4,3⟩
/-- Rotation entry 492 in the three-prime certificates modulo 17. -/
def o17_492 : Panels.Entry := ⟨((-5,-230,110),(50,107,226),(250,-26,-43)),2,5,5⟩
/-- Rotation entry 493 in the three-prime certificates modulo 17. -/
def o17_493 : Panels.Entry := ⟨((-245,-62,-34),(10,91,-238),(70,-230,-85)),2,6,4⟩
/-- Rotation entry 494 in the three-prime certificates modulo 17. -/
def o17_494 : Panels.Entry := ⟨((187,34,170),(-134,187,110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 495 in the three-prime certificates modulo 17. -/
def o17_495 : Panels.Entry := ⟨((85,-226,82),(-170,-118,-149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 496 in the three-prime certificates modulo 17. -/
def o17_496 : Panels.Entry := ⟨((187,34,170),(134,-187,-110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 497 in the three-prime certificates modulo 17. -/
def o17_497 : Panels.Entry := ⟨((-187,34,170),(134,187,110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 498 in the three-prime certificates modulo 17. -/
def o17_498 : Panels.Entry := ⟨((5,190,170),(-230,-70,85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 499 in the three-prime certificates modulo 17. -/
def o17_499 : Panels.Entry := ⟨((-231,0,108),(-108,0,-231),(0,-255,0)),0,3,2⟩
/-- Rotation entry 500 in the three-prime certificates modulo 17. -/
def o17_500 : Panels.Entry := ⟨((-5,-190,170),(226,-82,-85),(118,149,170)),4,1,4⟩
/-- Rotation entry 501 in the three-prime certificates modulo 17. -/
def o17_501 : Panels.Entry := ⟨((-91,-238,10),(230,-85,70),(-62,34,245)),2,1,3⟩
/-- Rotation entry 502 in the three-prime certificates modulo 17. -/
def o17_502 : Panels.Entry := ⟨((-37,190,166),(-250,-5,-50),(-34,-170,187)),4,3,14⟩
/-- Rotation entry 503 in the three-prime certificates modulo 17. -/
def o17_503 : Panels.Entry := ⟨((37,-34,250),(166,-187,-50),(-190,-170,5)),3,1,3⟩
/-- Rotation entry 504 in the three-prime certificates modulo 17. -/
def o17_504 : Panels.Entry := ⟨((135,-180,-120),(120,180,-135),(180,15,180)),0,0,9⟩
/-- Rotation entry 505 in the three-prime certificates modulo 17. -/
def o17_505 : Panels.Entry := ⟨((5,-250,-50),(-250,5,-50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 506 in the three-prime certificates modulo 17. -/
def o17_506 : Panels.Entry := ⟨((-85,-170,-170),(70,155,-190),(230,-110,-5)),4,0,12⟩
/-- Rotation entry 507 in the three-prime certificates modulo 17. -/
def o17_507 : Panels.Entry := ⟨((-91,-238,-10),(-230,85,70),(-62,34,-245)),1,1,2⟩
/-- Rotation entry 508 in the three-prime certificates modulo 17. -/
def o17_508 : Panels.Entry := ⟨((-133,-70,-206),(106,190,-133),(190,-155,-70)),2,3,8⟩
/-- Rotation entry 509 in the three-prime certificates modulo 17. -/
def o17_509 : Panels.Entry := ⟨((133,-70,-206),(-106,190,-133),(-190,-155,-70)),3,2,5⟩
/-- Rotation entry 510 in the three-prime certificates modulo 17. -/
def o17_510 : Panels.Entry := ⟨((37,-250,34),(-190,-5,170),(166,50,187)),3,3,1⟩
/-- Rotation entry 511 in the three-prime certificates modulo 17. -/
def o17_511 : Panels.Entry := ⟨((245,-62,-34),(-10,91,-238),(-70,-230,-85)),3,6,1⟩
/-- Rotation entry 512 in the three-prime certificates modulo 17. -/
def o17_512 : Panels.Entry := ⟨((-181,-142,-110),(-58,194,-155),(170,-85,-170)),2,4,13⟩
/-- Rotation entry 513 in the three-prime certificates modulo 17. -/
def o17_513 : Panels.Entry := ⟨((85,-170,-170),(-70,155,-190),(-230,-110,-5)),1,0,13⟩
/-- Rotation entry 514 in the three-prime certificates modulo 17. -/
def o17_514 : Panels.Entry := ⟨((-135,-180,-120),(-120,180,-135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 515 in the three-prime certificates modulo 17. -/
def o17_515 : Panels.Entry := ⟨((-203,-154,10),(-50,50,-245),(146,-197,-70)),3,1,13⟩
/-- Rotation entry 516 in the three-prime certificates modulo 17. -/
def o17_516 : Panels.Entry := ⟨((-5,-250,-50),(230,-26,107),(110,43,-226)),3,5,13⟩
/-- Rotation entry 517 in the three-prime certificates modulo 17. -/
def o17_517 : Panels.Entry := ⟨((91,-238,10),(-230,-85,70),(62,34,245)),3,4,2⟩
/-- Rotation entry 518 in the three-prime certificates modulo 17. -/
def o17_518 : Panels.Entry := ⟨((-37,-250,34),(190,-5,170),(-166,50,187)),2,2,4⟩
/-- Rotation entry 519 in the three-prime certificates modulo 17. -/
def o17_519 : Panels.Entry := ⟨((135,-120,-180),(216,63,120),(-12,-216,135)),0,1,11⟩
/-- Rotation entry 520 in the three-prime certificates modulo 17. -/
def o17_520 : Panels.Entry := ⟨((177,-180,-36),(-36,15,-252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 521 in the three-prime certificates modulo 17. -/
def o17_521 : Panels.Entry := ⟨((-149,-82,190),(170,85,170),(118,-226,-5)),3,1,8⟩
/-- Rotation entry 522 in the three-prime certificates modulo 17. -/
def o17_522 : Panels.Entry := ⟨((181,-142,-110),(58,194,-155),(-170,-85,-170)),3,1,12⟩
/-- Rotation entry 523 in the three-prime certificates modulo 17. -/
def o17_523 : Panels.Entry := ⟨((-155,-70,190),(70,206,133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 524 in the three-prime certificates modulo 17. -/
def o17_524 : Panels.Entry := ⟨((203,-154,10),(50,50,-245),(-146,-197,-70)),2,4,12⟩
/-- Rotation entry 525 in the three-prime certificates modulo 17. -/
def o17_525 : Panels.Entry := ⟨((5,-250,-50),(-230,-26,107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 526 in the three-prime certificates modulo 17. -/
def o17_526 : Panels.Entry := ⟨((-107,-226,-50),(-230,110,-5),(26,43,-250)),3,1,11⟩
/-- Rotation entry 527 in the three-prime certificates modulo 17. -/
def o17_527 : Panels.Entry := ⟨((-85,-70,230),(170,155,110),(170,-190,5)),1,0,18⟩
/-- Rotation entry 528 in the three-prime certificates modulo 17. -/
def o17_528 : Panels.Entry := ⟨((107,-226,50),(230,110,5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 529 in the three-prime certificates modulo 17. -/
def o17_529 : Panels.Entry := ⟨((-5,-254,22),(110,-22,-229),(230,5,110)),1,6,10⟩
/-- Rotation entry 530 in the three-prime certificates modulo 17. -/
def o17_530 : Panels.Entry := ⟨((-5,-110,230),(-50,226,107),(-250,-43,-26)),2,6,8⟩
/-- Rotation entry 531 in the three-prime certificates modulo 17. -/
def o17_531 : Panels.Entry := ⟨((43,-226,-110),(-26,107,-230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 532 in the three-prime certificates modulo 17. -/
def o17_532 : Panels.Entry := ⟨((-187,-170,-34),(-166,190,-37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 533 in the three-prime certificates modulo 17. -/
def o17_533 : Panels.Entry := ⟨((-155,70,190),(110,230,5),(170,-85,170)),1,0,14⟩
/-- Rotation entry 534 in the three-prime certificates modulo 17. -/
def o17_534 : Panels.Entry := ⟨((155,-110,170),(190,5,-170),(70,230,85)),3,0,1⟩
/-- Rotation entry 535 in the three-prime certificates modulo 17. -/
def o17_535 : Panels.Entry := ⟨((-187,34,170),(-134,-187,-110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 536 in the three-prime certificates modulo 17. -/
def o17_536 : Panels.Entry := ⟨((-85,-170,170),(194,58,155),(-142,181,110)),3,4,11⟩
/-- Rotation entry 537 in the three-prime certificates modulo 17. -/
def o17_537 : Panels.Entry := ⟨((5,-190,170),(-226,-82,-85),(-118,149,170)),1,4,1⟩
/-- Rotation entry 538 in the three-prime certificates modulo 17. -/
def o17_538 : Panels.Entry := ⟨((-37,-34,250),(-166,-187,-50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 539 in the three-prime certificates modulo 17. -/
def o17_539 : Panels.Entry := ⟨((-63,-120,216),(216,-135,-12),(120,180,135)),0,2,10⟩
/-- Rotation entry 540 in the three-prime certificates modulo 17. -/
def o17_540 : Panels.Entry := ⟨((37,190,166),(250,-5,-50),(34,-170,187)),1,2,11⟩
/-- Rotation entry 541 in the three-prime certificates modulo 17. -/
def o17_541 : Panels.Entry := ⟨((85,70,230),(170,-190,-5),(-170,-155,110)),2,0,17⟩
/-- Rotation entry 542 in the three-prime certificates modulo 17. -/
def o17_542 : Panels.Entry := ⟨((-5,190,170),(230,-70,85),(-110,-155,170)),2,0,1⟩
/-- Rotation entry 543 in the three-prime certificates modulo 17. -/
def o17_543 : Panels.Entry := ⟨((43,-26,250),(226,-107,-50),(-110,-230,-5)),1,1,14⟩
/-- Rotation entry 544 in the three-prime certificates modulo 17. -/
def o17_544 : Panels.Entry := ⟨((-85,-226,82),(170,-118,-149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 545 in the three-prime certificates modulo 17. -/
def o17_545 : Panels.Entry := ⟨((-225,0,120),(-72,204,-135),(96,153,180)),0,1,3⟩
/-- Rotation entry 546 in the three-prime certificates modulo 17. -/
def o17_546 : Panels.Entry := ⟨((-197,-146,70),(-50,-50,-245),(-154,203,-10)),1,1,11⟩
/-- Rotation entry 547 in the three-prime certificates modulo 17. -/
def o17_547 : Panels.Entry := ⟨((-149,-190,82),(170,-170,-85),(-118,-5,-226)),3,3,5⟩
/-- Rotation entry 548 in the three-prime certificates modulo 17. -/
def o17_548 : Panels.Entry := ⟨((-85,-238,34),(230,-91,-62),(-70,-10,-245)),2,6,7⟩
/-- Rotation entry 549 in the three-prime certificates modulo 17. -/
def o17_549 : Panels.Entry := ⟨((155,170,110),(70,85,-230),(-190,170,5)),1,0,3⟩
/-- Rotation entry 550 in the three-prime certificates modulo 17. -/
def o17_550 : Panels.Entry := ⟨((5,110,230),(-170,-170,85),(-190,155,-70)),1,0,7⟩
/-- Rotation entry 551 in the three-prime certificates modulo 17. -/
def o17_551 : Panels.Entry := ⟨((-85,170,170),(-230,-110,-5),(70,-155,190)),1,0,13⟩
/-- Rotation entry 552 in the three-prime certificates modulo 17. -/
def o17_552 : Panels.Entry := ⟨((-85,-70,230),(170,-190,5),(170,155,110)),1,0,18⟩
/-- Rotation entry 553 in the three-prime certificates modulo 17. -/
def o17_553 : Panels.Entry := ⟨((-5,170,190),(-110,170,-155),(-230,-85,70)),3,0,2⟩
/-- Rotation entry 554 in the three-prime certificates modulo 17. -/
def o17_554 : Panels.Entry := ⟨((5,230,110),(-254,-5,22),(22,-110,229)),1,3,6⟩
/-- Rotation entry 555 in the three-prime certificates modulo 17. -/
def o17_555 : Panels.Entry := ⟨((133,106,190),(70,190,-155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 556 in the three-prime certificates modulo 17. -/
def o17_556 : Panels.Entry := ⟨((203,146,50),(-154,197,50),(-10,-70,245)),1,4,15⟩
/-- Rotation entry 557 in the three-prime certificates modulo 17. -/
def o17_557 : Panels.Entry := ⟨((85,34,238),(70,-245,10),(-230,-62,91)),1,6,8⟩
/-- Rotation entry 558 in the three-prime certificates modulo 17. -/
def o17_558 : Panels.Entry := ⟨((-5,-50,250),(-190,-166,-37),(-170,187,34)),1,6,9⟩
/-- Rotation entry 559 in the three-prime certificates modulo 17. -/
def o17_559 : Panels.Entry := ⟨((-85,-34,238),(-230,85,-70),(70,238,59)),2,5,3⟩
/-- Rotation entry 560 in the three-prime certificates modulo 17. -/
def o17_560 : Panels.Entry := ⟨((155,-70,190),(70,-206,-133),(-190,-133,106)),2,5,13⟩
/-- Rotation entry 561 in the three-prime certificates modulo 17. -/
def o17_561 : Panels.Entry := ⟨((-85,194,142),(170,155,-110),(170,-58,181)),2,5,17⟩
/-- Rotation entry 562 in the three-prime certificates modulo 17. -/
def o17_562 : Panels.Entry := ⟨((187,170,34),(-110,155,-170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 563 in the three-prime certificates modulo 17. -/
def o17_563 : Panels.Entry := ⟨((43,26,250),(-226,-107,50),(-110,230,-5)),3,4,12⟩
/-- Rotation entry 564 in the three-prime certificates modulo 17. -/
def o17_564 : Panels.Entry := ⟨((5,22,254),(-110,-229,22),(230,-110,5)),3,6,11⟩
/-- Rotation entry 565 in the three-prime certificates modulo 17. -/
def o17_565 : Panels.Entry := ⟨((155,190,70),(190,-106,-133),(70,-133,206)),4,5,9⟩
/-- Rotation entry 566 in the three-prime certificates modulo 17. -/
def o17_566 : Panels.Entry := ⟨((-5,-22,254),(-110,-229,-22),(-230,110,5)),4,5,12⟩
/-- Rotation entry 567 in the three-prime certificates modulo 17. -/
def o17_567 : Panels.Entry := ⟨((-85,34,238),(-70,-245,10),(230,-62,91)),4,6,5⟩
/-- Rotation entry 568 in the three-prime certificates modulo 17. -/
def o17_568 : Panels.Entry := ⟨((85,238,-34),(-170,34,-187),(-170,85,170)),2,6,0⟩
/-- Rotation entry 569 in the three-prime certificates modulo 17. -/
def o17_569 : Panels.Entry := ⟨((-85,238,-34),(170,34,-187),(170,85,170)),3,6,0⟩
/-- Rotation entry 570 in the three-prime certificates modulo 17. -/
def o17_570 : Panels.Entry := ⟨((-155,170,110),(-70,85,-230),(190,170,5)),4,0,2⟩
/-- Rotation entry 571 in the three-prime certificates modulo 17. -/
def o17_571 : Panels.Entry := ⟨((-135,-120,180),(-204,0,-153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 572 in the three-prime certificates modulo 17. -/
def o17_572 : Panels.Entry := ⟨((15,180,180),(36,177,-180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 573 in the three-prime certificates modulo 17. -/
def o17_573 : Panels.Entry := ⟨((155,110,170),(58,181,-170),(-194,142,85)),1,4,4⟩
/-- Rotation entry 574 in the three-prime certificates modulo 17. -/
def o17_574 : Panels.Entry := ⟨((-155,190,70),(-190,-106,-133),(-70,-133,206)),1,5,16⟩
/-- Rotation entry 575 in the three-prime certificates modulo 17. -/
def o17_575 : Panels.Entry := ⟨((-5,230,-110),(254,-5,-22),(22,110,229)),3,3,8⟩
/-- Rotation entry 576 in the three-prime certificates modulo 17. -/
def o17_576 : Panels.Entry := ⟨((203,-50,146),(-154,-50,197),(10,245,70)),3,3,14⟩
/-- Rotation entry 577 in the three-prime certificates modulo 17. -/
def o17_577 : Panels.Entry := ⟨((107,-26,230),(226,-43,-110),(50,250,5)),3,4,7⟩
/-- Rotation entry 578 in the three-prime certificates modulo 17. -/
def o17_578 : Panels.Entry := ⟨((155,58,194),(-110,-181,142),(-170,170,85)),3,5,5⟩
/-- Rotation entry 579 in the three-prime certificates modulo 17. -/
def o17_579 : Panels.Entry := ⟨((-5,250,-50),(-190,-37,-166),(170,-34,-187)),1,5,11⟩
/-- Rotation entry 580 in the three-prime certificates modulo 17. -/
def o17_580 : Panels.Entry := ⟨((15,252,36),(-180,-15,180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 581 in the three-prime certificates modulo 17. -/
def o17_581 : Panels.Entry := ⟨((85,-230,70),(238,70,-59),(34,85,238)),1,3,17⟩
/-- Rotation entry 582 in the three-prime certificates modulo 17. -/
def o17_582 : Panels.Entry := ⟨((5,50,250),(-170,187,-34),(-190,-166,37)),2,5,10⟩
/-- Rotation entry 583 in the three-prime certificates modulo 17. -/
def o17_583 : Panels.Entry := ⟨((-85,-82,226),(-170,-149,-118),(-170,190,5)),2,6,17⟩
/-- Rotation entry 584 in the three-prime certificates modulo 17. -/
def o17_584 : Panels.Entry := ⟨((-155,-70,190),(-70,-206,-133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 585 in the three-prime certificates modulo 17. -/
def o17_585 : Panels.Entry := ⟨((85,170,170),(-82,190,-149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 586 in the three-prime certificates modulo 17. -/
def o17_586 : Panels.Entry := ⟨((-15,252,36),(180,-15,180),(-180,-36,177)),0,5,15⟩
/-- Rotation entry 587 in the three-prime certificates modulo 17. -/
def o17_587 : Panels.Entry := ⟨((-5,50,250),(170,187,-34),(-190,166,-37)),3,5,15⟩
/-- Rotation entry 588 in the three-prime certificates modulo 17. -/
def o17_588 : Panels.Entry := ⟨((5,-50,250),(190,-166,-37),(170,187,34)),4,6,16⟩
/-- Rotation entry 589 in the three-prime certificates modulo 17. -/
def o17_589 : Panels.Entry := ⟨((245,50,50),(50,5,-250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 590 in the three-prime certificates modulo 17. -/
def o17_590 : Panels.Entry := ⟨((5,-254,22),(230,-5,-110),(110,22,229)),4,6,15⟩
/-- Rotation entry 591 in the three-prime certificates modulo 17. -/
def o17_591 : Panels.Entry := ⟨((-5,-254,22),(-230,-5,-110),(-110,22,229)),1,6,10⟩
/-- Rotation entry 592 in the three-prime certificates modulo 17. -/
def o17_592 : Panels.Entry := ⟨((-107,-26,230),(-226,-43,-110),(-50,250,5)),2,1,6⟩
/-- Rotation entry 593 in the three-prime certificates modulo 17. -/
def o17_593 : Panels.Entry := ⟨((-43,110,226),(-250,5,-50),(-26,-230,107)),2,2,12⟩
/-- Rotation entry 594 in the three-prime certificates modulo 17. -/
def o17_594 : Panels.Entry := ⟨((85,70,230),(-34,245,-62),(-238,-10,91)),2,2,17⟩
/-- Rotation entry 595 in the three-prime certificates modulo 17. -/
def o17_595 : Panels.Entry := ⟨((5,50,250),(-170,187,-34),(190,166,-37)),2,5,10⟩
/-- Rotation entry 596 in the three-prime certificates modulo 17. -/
def o17_596 : Panels.Entry := ⟨((149,118,170),(-82,226,-85),(-190,-5,170)),3,4,1⟩
/-- Rotation entry 597 in the three-prime certificates modulo 17. -/
def o17_597 : Panels.Entry := ⟨((187,110,134),(170,-155,-110),(-34,-170,187)),4,3,18⟩
/-- Rotation entry 598 in the three-prime certificates modulo 17. -/
def o17_598 : Panels.Entry := ⟨((229,-22,110),(22,254,5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 599 in the three-prime certificates modulo 17. -/
def o17_599 : Panels.Entry := ⟨((85,-238,-34),(230,91,-62),(70,-10,245)),4,5,5⟩
/-- Rotation entry 600 in the three-prime certificates modulo 17. -/
def o17_600 : Panels.Entry := ⟨((5,-50,250),(-230,107,26),(110,226,43)),4,5,16⟩
/-- Rotation entry 601 in the three-prime certificates modulo 17. -/
def o17_601 : Panels.Entry := ⟨((5,170,190),(110,170,-155),(230,-85,70)),2,0,3⟩
/-- Rotation entry 602 in the three-prime certificates modulo 17. -/
def o17_602 : Panels.Entry := ⟨((-229,-22,110),(-22,254,5),(110,5,230)),1,1,16⟩
/-- Rotation entry 603 in the three-prime certificates modulo 17. -/
def o17_603 : Panels.Entry := ⟨((-187,110,134),(-170,-155,-110),(34,-170,187)),1,2,18⟩
/-- Rotation entry 604 in the three-prime certificates modulo 17. -/
def o17_604 : Panels.Entry := ⟨((85,82,226),(170,149,-118),(-170,190,-5)),1,5,18⟩
/-- Rotation entry 605 in the three-prime certificates modulo 17. -/
def o17_605 : Panels.Entry := ⟨((-139,98,190),(-70,-235,70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 606 in the three-prime certificates modulo 17. -/
def o17_606 : Panels.Entry := ⟨((-149,-82,190),(118,-226,-5),(170,85,170)),3,1,8⟩
/-- Rotation entry 607 in the three-prime certificates modulo 17. -/
def o17_607 : Panels.Entry := ⟨((-37,34,250),(-190,-170,-5),(-166,187,-50)),4,1,2⟩
/-- Rotation entry 608 in the three-prime certificates modulo 17. -/
def o17_608 : Panels.Entry := ⟨((149,82,190),(-118,226,-5),(170,85,-170)),4,1,7⟩
/-- Rotation entry 609 in the three-prime certificates modulo 17. -/
def o17_609 : Panels.Entry := ⟨((-85,-230,70),(-238,70,-59),(-34,85,238)),4,2,17⟩
/-- Rotation entry 610 in the three-prime certificates modulo 17. -/
def o17_610 : Panels.Entry := ⟨((-85,82,226),(-170,149,-118),(170,190,-5)),4,5,18⟩
/-- Rotation entry 611 in the three-prime certificates modulo 17. -/
def o17_611 : Panels.Entry := ⟨((85,-170,170),(-230,-5,110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 612 in the three-prime certificates modulo 17. -/
def o17_612 : Panels.Entry := ⟨((235,70,70),(14,155,-202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 613 in the three-prime certificates modulo 17. -/
def o17_613 : Panels.Entry := ⟨((197,-146,-70),(-154,-203,-10),(50,-50,245)),3,4,13⟩
/-- Rotation entry 614 in the three-prime certificates modulo 17. -/
def o17_614 : Panels.Entry := ⟨((-15,180,180),(-36,177,-180),(-252,-36,15)),0,1,8⟩
/-- Rotation entry 615 in the three-prime certificates modulo 17. -/
def o17_615 : Panels.Entry := ⟨((37,34,250),(190,-170,-5),(166,187,-50)),1,4,3⟩
/-- Rotation entry 616 in the three-prime certificates modulo 17. -/
def o17_616 : Panels.Entry := ⟨((-85,-34,238),(170,170,85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 617 in the three-prime certificates modulo 17. -/
def o17_617 : Panels.Entry := ⟨((85,-34,238),(-170,170,85),(170,187,-34)),3,5,0⟩
/-- Rotation entry 618 in the three-prime certificates modulo 17. -/
def o17_618 : Panels.Entry := ⟨((-15,-252,36),(-180,36,177),(180,15,180)),0,6,9⟩
/-- Rotation entry 619 in the three-prime certificates modulo 17. -/
def o17_619 : Panels.Entry := ⟨((-149,82,190),(118,226,-5),(-170,85,-170)),1,4,6⟩
/-- Rotation entry 620 in the three-prime certificates modulo 17. -/
def o17_620 : Panels.Entry := ⟨((-85,-238,-34),(-230,91,-62),(-70,-10,245)),1,5,8⟩
/-- Rotation entry 621 in the three-prime certificates modulo 17. -/
def o17_621 : Panels.Entry := ⟨((245,-62,34),(10,-91,-238),(-70,-230,85)),4,5,1⟩
/-- Rotation entry 622 in the three-prime certificates modulo 17. -/
def o17_622 : Panels.Entry := ⟨((-15,-252,36),(-180,-15,-180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 623 in the three-prime certificates modulo 17. -/
def o17_623 : Panels.Entry := ⟨((-85,170,170),(-142,110,-181),(-194,-155,58)),1,2,10⟩
/-- Rotation entry 624 in the three-prime certificates modulo 17. -/
def o17_624 : Panels.Entry := ⟨((-155,110,170),(-58,181,-170),(194,142,85)),4,1,1⟩
/-- Rotation entry 625 in the three-prime certificates modulo 17. -/
def o17_625 : Panels.Entry := ⟨((-85,-170,170),(-70,190,155),(-230,5,-110)),3,0,16⟩
/-- Rotation entry 626 in the three-prime certificates modulo 17. -/
def o17_626 : Panels.Entry := ⟨((85,-170,170),(70,190,155),(230,5,-110)),2,0,9⟩
/-- Rotation entry 627 in the three-prime certificates modulo 17. -/
def o17_627 : Panels.Entry := ⟨((15,-252,36),(180,-15,-180),(-180,-36,-177)),0,6,16⟩
/-- Rotation entry 628 in the three-prime certificates modulo 17. -/
def o17_628 : Panels.Entry := ⟨((155,-190,-70),(14,98,-235),(-202,-139,-70)),1,4,16⟩
/-- Rotation entry 629 in the three-prime certificates modulo 17. -/
def o17_629 : Panels.Entry := ⟨((85,170,170),(142,110,-181),(194,-155,58)),4,3,15⟩
/-- Rotation entry 630 in the three-prime certificates modulo 17. -/
def o17_630 : Panels.Entry := ⟨((-5,-230,-110),(-170,85,-170),(-190,-70,155)),1,0,6⟩
/-- Rotation entry 631 in the three-prime certificates modulo 17. -/
def o17_631 : Panels.Entry := ⟨((-5,110,230),(170,-170,85),(190,155,-70)),4,0,6⟩
/-- Rotation entry 632 in the three-prime certificates modulo 17. -/
def o17_632 : Panels.Entry := ⟨((85,170,170),(230,-110,-5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 633 in the three-prime certificates modulo 17. -/
def o17_633 : Panels.Entry := ⟨((85,-70,230),(-170,-190,5),(-170,155,110)),4,0,18⟩
/-- Rotation entry 634 in the three-prime certificates modulo 17. -/
def o17_634 : Panels.Entry := ⟨((5,-22,254),(110,-229,-22),(230,110,5)),1,5,13⟩
/-- Rotation entry 635 in the three-prime certificates modulo 17. -/
def o17_635 : Panels.Entry := ⟨((-43,26,250),(226,-107,50),(110,230,-5)),2,1,13⟩
/-- Rotation entry 636 in the three-prime certificates modulo 17. -/
def o17_636 : Panels.Entry := ⟨((-187,170,34),(110,155,-170),(134,110,187)),2,2,1⟩
/-- Rotation entry 637 in the three-prime certificates modulo 17. -/
def o17_637 : Panels.Entry := ⟨((-5,22,254),(110,-229,22),(-230,-110,5)),2,6,14⟩
/-- Rotation entry 638 in the three-prime certificates modulo 17. -/
def o17_638 : Panels.Entry := ⟨((85,-34,238),(230,85,-70),(-70,238,59)),3,5,2⟩
/-- Rotation entry 639 in the three-prime certificates modulo 17. -/
def o17_639 : Panels.Entry := ⟨((85,194,142),(-170,155,-110),(-170,-58,181)),3,5,17⟩
/-- Rotation entry 640 in the three-prime certificates modulo 17. -/
def o17_640 : Panels.Entry := ⟨((-203,146,50),(154,197,50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 641 in the three-prime certificates modulo 17. -/
def o17_641 : Panels.Entry := ⟨((-133,106,190),(-70,190,-155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 642 in the three-prime certificates modulo 17. -/
def o17_642 : Panels.Entry := ⟨((-5,230,110),(254,-5,22),(-22,-110,229)),4,2,7⟩
/-- Rotation entry 643 in the three-prime certificates modulo 17. -/
def o17_643 : Panels.Entry := ⟨((135,-120,180),(204,0,-153),(72,225,96)),0,2,12⟩
/-- Rotation entry 644 in the three-prime certificates modulo 17. -/
def o17_644 : Panels.Entry := ⟨((-5,-50,250),(230,107,26),(-110,226,43)),1,5,9⟩
/-- Rotation entry 645 in the three-prime certificates modulo 17. -/
def o17_645 : Panels.Entry := ⟨((5,230,-110),(-254,-5,-22),(-22,110,229)),2,2,5⟩
/-- Rotation entry 646 in the three-prime certificates modulo 17. -/
def o17_646 : Panels.Entry := ⟨((-203,-50,146),(154,-50,197),(-10,245,70)),2,2,11⟩
/-- Rotation entry 647 in the three-prime certificates modulo 17. -/
def o17_647 : Panels.Entry := ⟨((-155,58,194),(110,-181,142),(170,170,85)),2,5,8⟩
/-- Rotation entry 648 in the three-prime certificates modulo 17. -/
def o17_648 : Panels.Entry := ⟨((5,250,-50),(190,-37,-166),(-170,-34,-187)),4,5,14⟩
/-- Rotation entry 649 in the three-prime certificates modulo 17. -/
def o17_649 : Panels.Entry := ⟨((-85,170,170),(82,190,-149),(226,-5,118)),1,2,13⟩
/-- Rotation entry 650 in the three-prime certificates modulo 17. -/
def o17_650 : Panels.Entry := ⟨((-5,50,250),(170,187,-34),(190,-166,37)),3,5,15⟩
/-- Rotation entry 651 in the three-prime certificates modulo 17. -/
def o17_651 : Panels.Entry := ⟨((85,-82,226),(170,-149,-118),(170,190,5)),3,6,17⟩
/-- Rotation entry 652 in the three-prime certificates modulo 17. -/
def o17_652 : Panels.Entry := ⟨((-245,50,50),(-50,5,-250),(-50,-250,5)),4,0,8⟩
/-- Rotation entry 653 in the three-prime certificates modulo 17. -/
def o17_653 : Panels.Entry := ⟨((-149,118,170),(82,226,-85),(190,-5,170)),2,1,4⟩
/-- Rotation entry 654 in the three-prime certificates modulo 17. -/
def o17_654 : Panels.Entry := ⟨((43,110,226),(250,5,-50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 655 in the three-prime certificates modulo 17. -/
def o17_655 : Panels.Entry := ⟨((-85,70,230),(34,245,-62),(238,-10,91)),3,3,17⟩
/-- Rotation entry 656 in the three-prime certificates modulo 17. -/
def o17_656 : Panels.Entry := ⟨((149,-82,190),(-118,-226,-5),(-170,85,170)),2,4,5⟩
/-- Rotation entry 657 in the three-prime certificates modulo 17. -/
def o17_657 : Panels.Entry := ⟨((139,98,190),(70,-235,70),(-202,-14,155)),3,4,9⟩
/-- Rotation entry 658 in the three-prime certificates modulo 17. -/
def o17_658 : Panels.Entry := ⟨((15,-252,36),(180,36,177),(-180,15,180)),0,6,16⟩
/-- Rotation entry 659 in the three-prime certificates modulo 17. -/
def o17_659 : Panels.Entry := ⟨((-245,-62,34),(-10,-91,-238),(70,-230,85)),1,5,4⟩
/-- Rotation entry 660 in the three-prime certificates modulo 17. -/
def o17_660 : Panels.Entry := ⟨((-85,-170,170),(230,-5,110),(70,-190,-155)),3,0,16⟩
/-- Rotation entry 661 in the three-prime certificates modulo 17. -/
def o17_661 : Panels.Entry := ⟨((-197,-146,-70),(154,-203,-10),(-50,-50,245)),2,1,12⟩
/-- Rotation entry 662 in the three-prime certificates modulo 17. -/
def o17_662 : Panels.Entry := ⟨((5,-230,-110),(170,85,-170),(190,-70,155)),4,0,7⟩
/-- Rotation entry 663 in the three-prime certificates modulo 17. -/
def o17_663 : Panels.Entry := ⟨((-155,-190,-70),(-14,98,-235),(202,-139,-70)),4,1,9⟩
/-- Rotation entry 664 in the three-prime certificates modulo 17. -/
def o17_664 : Panels.Entry := ⟨((-85,34,-238),(-170,-187,34),(-170,170,85)),3,5,0⟩
/-- Rotation entry 665 in the three-prime certificates modulo 17. -/
def o17_665 : Panels.Entry := ⟨((-63,120,-216),(-216,-135,-12),(-120,180,135)),0,3,15⟩
/-- Rotation entry 666 in the three-prime certificates modulo 17. -/
def o17_666 : Panels.Entry := ⟨((43,226,-110),(-250,50,5),(-26,-107,-230)),1,4,9⟩
/-- Rotation entry 667 in the three-prime certificates modulo 17. -/
def o17_667 : Panels.Entry := ⟨((85,-70,-230),(34,-238,85),(238,59,70)),3,1,17⟩
/-- Rotation entry 668 in the three-prime certificates modulo 17. -/
def o17_668 : Panels.Entry := ⟨((-91,10,-238),(62,-245,-34),(230,70,-85)),3,2,4⟩
/-- Rotation entry 669 in the three-prime certificates modulo 17. -/
def o17_669 : Panels.Entry := ⟨((85,170,-170),(142,110,181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 670 in the three-prime certificates modulo 17. -/
def o17_670 : Panels.Entry := ⟨((139,-70,-202),(190,-70,155),(98,235,-14)),4,3,7⟩
/-- Rotation entry 671 in the three-prime certificates modulo 17. -/
def o17_671 : Panels.Entry := ⟨((-15,252,36),(180,-15,180),(180,36,-177)),0,5,15⟩
/-- Rotation entry 672 in the three-prime certificates modulo 17. -/
def o17_672 : Panels.Entry := ⟨((149,170,-118),(190,-170,-5),(82,85,226)),1,2,3⟩
/-- Rotation entry 673 in the three-prime certificates modulo 17. -/
def o17_673 : Panels.Entry := ⟨((107,226,50),(-26,-43,250),(-230,110,-5)),3,1,11⟩
/-- Rotation entry 674 in the three-prime certificates modulo 17. -/
def o17_674 : Panels.Entry := ⟨((197,-50,-154),(-70,-245,-10),(146,-50,203)),3,2,6⟩
/-- Rotation entry 675 in the three-prime certificates modulo 17. -/
def o17_675 : Panels.Entry := ⟨((229,110,22),(110,-230,5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 676 in the three-prime certificates modulo 17. -/
def o17_676 : Panels.Entry := ⟨((-187,34,-170),(-110,170,155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 677 in the three-prime certificates modulo 17. -/
def o17_677 : Panels.Entry := ⟨((5,190,-170),(110,-155,-170),(-230,-70,-85)),4,0,4⟩
/-- Rotation entry 678 in the three-prime certificates modulo 17. -/
def o17_678 : Panels.Entry := ⟨((-107,50,-226),(-26,-250,-43),(-230,5,110)),4,2,15⟩
/-- Rotation entry 679 in the three-prime certificates modulo 17. -/
def o17_679 : Panels.Entry := ⟨((85,170,170),(226,-118,5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 680 in the three-prime certificates modulo 17. -/
def o17_680 : Panels.Entry := ⟨((5,190,-170),(230,70,85),(-110,155,170)),4,0,4⟩
/-- Rotation entry 681 in the three-prime certificates modulo 17. -/
def o17_681 : Panels.Entry := ⟨((-139,-70,-202),(-190,-70,155),(-98,235,-14)),1,2,6⟩
/-- Rotation entry 682 in the three-prime certificates modulo 17. -/
def o17_682 : Panels.Entry := ⟨((-155,170,-110),(-194,-85,142),(58,170,181)),3,3,3⟩
/-- Rotation entry 683 in the three-prime certificates modulo 17. -/
def o17_683 : Panels.Entry := ⟨((-235,70,-70),(-14,155,202),(98,190,-139)),3,3,6⟩
/-- Rotation entry 684 in the three-prime certificates modulo 17. -/
def o17_684 : Panels.Entry := ⟨((-149,170,-118),(-190,-170,-5),(-82,85,226)),4,3,2⟩
/-- Rotation entry 685 in the three-prime certificates modulo 17. -/
def o17_685 : Panels.Entry := ⟨((155,202,-14),(-190,139,-98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 686 in the three-prime certificates modulo 17. -/
def o17_686 : Panels.Entry := ⟨((85,230,-70),(-170,5,-190),(170,-110,-155)),4,0,17⟩
/-- Rotation entry 687 in the three-prime certificates modulo 17. -/
def o17_687 : Panels.Entry := ⟨((235,98,14),(-70,139,202),(-70,190,-155)),4,5,15⟩
/-- Rotation entry 688 in the three-prime certificates modulo 17. -/
def o17_688 : Panels.Entry := ⟨((187,170,34),(-110,155,-170),(134,-110,-187)),3,3,4⟩
/-- Rotation entry 689 in the three-prime certificates modulo 17. -/
def o17_689 : Panels.Entry := ⟨((187,34,-170),(110,170,155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 690 in the three-prime certificates modulo 17. -/
def o17_690 : Panels.Entry := ⟨((187,-50,-166),(170,5,190),(34,250,-37)),2,3,18⟩
/-- Rotation entry 691 in the three-prime certificates modulo 17. -/
def o17_691 : Panels.Entry := ⟨((155,-14,-202),(190,98,139),(-70,235,-70)),3,5,9⟩
/-- Rotation entry 692 in the three-prime certificates modulo 17. -/
def o17_692 : Panels.Entry := ⟨((225,-72,-96),(0,-204,153),(120,135,180)),0,5,13⟩
/-- Rotation entry 693 in the three-prime certificates modulo 17. -/
def o17_693 : Panels.Entry := ⟨((85,-170,-170),(-226,5,-118),(82,190,-149)),1,2,13⟩
/-- Rotation entry 694 in the three-prime certificates modulo 17. -/
def o17_694 : Panels.Entry := ⟨((245,10,70),(-62,-91,230),(34,-238,-85)),4,1,13⟩
/-- Rotation entry 695 in the three-prime certificates modulo 17. -/
def o17_695 : Panels.Entry := ⟨((203,-50,-146),(-10,-245,70),(154,50,197)),4,2,13⟩
/-- Rotation entry 696 in the three-prime certificates modulo 17. -/
def o17_696 : Panels.Entry := ⟨((-155,-70,-190),(-170,-85,170),(110,-230,-5)),4,0,11⟩
/-- Rotation entry 697 in the three-prime certificates modulo 17. -/
def o17_697 : Panels.Entry := ⟨((-85,34,-238),(70,-238,-59),(230,85,-70)),3,5,2⟩
/-- Rotation entry 698 in the three-prime certificates modulo 17. -/
def o17_698 : Panels.Entry := ⟨((225,-96,72),(120,180,-135),(0,-153,-204)),0,5,9⟩
/-- Rotation entry 699 in the three-prime certificates modulo 17. -/
def o17_699 : Panels.Entry := ⟨((245,70,-10),(-34,85,-238),(62,-230,-91)),3,3,9⟩
/-- Rotation entry 700 in the three-prime certificates modulo 17. -/
def o17_700 : Panels.Entry := ⟨((107,-230,26),(-226,-110,-43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 701 in the three-prime certificates modulo 17. -/
def o17_701 : Panels.Entry := ⟨((-235,-70,-70),(14,-202,155),(98,-139,-190)),1,4,8⟩
/-- Rotation entry 702 in the three-prime certificates modulo 17. -/
def o17_702 : Panels.Entry := ⟨((-187,-50,-166),(-170,5,190),(-34,250,-37)),3,2,18⟩
/-- Rotation entry 703 in the three-prime certificates modulo 17. -/
def o17_703 : Panels.Entry := ⟨((-181,-110,-142),(58,155,-194),(170,-170,-85)),3,3,10⟩
/-- Rotation entry 704 in the three-prime certificates modulo 17. -/
def o17_704 : Panels.Entry := ⟨((133,-190,-106),(206,70,133),(-70,-155,190)),4,2,12⟩
/-- Rotation entry 705 in the three-prime certificates modulo 17. -/
def o17_705 : Panels.Entry := ⟨((-155,-14,-202),(-190,98,139),(70,235,-70)),2,5,16⟩
/-- Rotation entry 706 in the three-prime certificates modulo 17. -/
def o17_706 : Panels.Entry := ⟨((-187,-34,-170),(50,-250,-5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 707 in the three-prime certificates modulo 17. -/
def o17_707 : Panels.Entry := ⟨((-85,-70,-230),(-34,-238,85),(-238,59,70)),2,4,17⟩
/-- Rotation entry 708 in the three-prime certificates modulo 17. -/
def o17_708 : Panels.Entry := ⟨((85,34,-238),(170,-187,34),(170,170,85)),2,5,0⟩
/-- Rotation entry 709 in the three-prime certificates modulo 17. -/
def o17_709 : Panels.Entry := ⟨((63,120,-216),(216,-135,-12),(120,180,135)),0,2,10⟩
/-- Rotation entry 710 in the three-prime certificates modulo 17. -/
def o17_710 : Panels.Entry := ⟨((-85,170,-170),(-142,110,181),(194,155,58)),2,3,9⟩
/-- Rotation entry 711 in the three-prime certificates modulo 17. -/
def o17_711 : Panels.Entry := ⟨((-43,226,-110),(250,50,5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 712 in the three-prime certificates modulo 17. -/
def o17_712 : Panels.Entry := ⟨((-5,190,-170),(-230,70,85),(110,155,170)),1,0,1⟩
/-- Rotation entry 713 in the three-prime certificates modulo 17. -/
def o17_713 : Panels.Entry := ⟨((15,252,36),(-180,-15,180),(-180,36,-177)),0,5,10⟩
/-- Rotation entry 714 in the three-prime certificates modulo 17. -/
def o17_714 : Panels.Entry := ⟨((107,50,-226),(26,-250,-43),(230,5,110)),1,3,10⟩
/-- Rotation entry 715 in the three-prime certificates modulo 17. -/
def o17_715 : Panels.Entry := ⟨((187,34,-170),(110,170,155),(-134,187,-110)),1,4,2⟩
/-- Rotation entry 716 in the three-prime certificates modulo 17. -/
def o17_716 : Panels.Entry := ⟨((155,170,-110),(194,-85,142),(-58,170,181)),2,2,2⟩
/-- Rotation entry 717 in the three-prime certificates modulo 17. -/
def o17_717 : Panels.Entry := ⟨((235,70,-70),(14,155,202),(-98,190,-139)),2,2,7⟩
/-- Rotation entry 718 in the three-prime certificates modulo 17. -/
def o17_718 : Panels.Entry := ⟨((-229,110,22),(-110,-230,5),(-22,5,-254)),2,3,13⟩
/-- Rotation entry 719 in the three-prime certificates modulo 17. -/
def o17_719 : Panels.Entry := ⟨((-155,202,-14),(190,139,-98),(-70,-70,-235)),1,5,12⟩
/-- Rotation entry 720 in the three-prime certificates modulo 17. -/
def o17_720 : Panels.Entry := ⟨((-85,230,-70),(170,5,-190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 721 in the three-prime certificates modulo 17. -/
def o17_721 : Panels.Entry := ⟨((-197,-50,-154),(70,-245,-10),(-146,-50,203)),2,3,7⟩
/-- Rotation entry 722 in the three-prime certificates modulo 17. -/
def o17_722 : Panels.Entry := ⟨((-235,98,14),(70,139,202),(70,190,-155)),1,5,10⟩
/-- Rotation entry 723 in the three-prime certificates modulo 17. -/
def o17_723 : Panels.Entry := ⟨((-187,170,34),(110,155,-170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 724 in the three-prime certificates modulo 17. -/
def o17_724 : Panels.Entry := ⟨((-5,190,-170),(-110,-155,-170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 725 in the three-prime certificates modulo 17. -/
def o17_725 : Panels.Entry := ⟨((-85,170,170),(-226,-118,5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 726 in the three-prime certificates modulo 17. -/
def o17_726 : Panels.Entry := ⟨((-187,34,-170),(-110,170,155),(-134,-187,110)),4,1,3⟩
/-- Rotation entry 727 in the three-prime certificates modulo 17. -/
def o17_727 : Panels.Entry := ⟨((155,-70,-190),(170,-85,170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 728 in the three-prime certificates modulo 17. -/
def o17_728 : Panels.Entry := ⟨((-225,-72,-96),(0,-204,153),(-120,135,180)),0,5,12⟩
/-- Rotation entry 729 in the three-prime certificates modulo 17. -/
def o17_729 : Panels.Entry := ⟨((-133,-190,-106),(-206,70,133),(70,-155,190)),1,3,13⟩
/-- Rotation entry 730 in the three-prime certificates modulo 17. -/
def o17_730 : Panels.Entry := ⟨((-203,-50,-146),(10,-245,70),(-154,50,197)),1,3,12⟩
/-- Rotation entry 731 in the three-prime certificates modulo 17. -/
def o17_731 : Panels.Entry := ⟨((181,-110,-142),(-58,155,-194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 732 in the three-prime certificates modulo 17. -/
def o17_732 : Panels.Entry := ⟨((-85,-170,-170),(226,5,-118),(-82,190,-149)),4,3,12⟩
/-- Rotation entry 733 in the three-prime certificates modulo 17. -/
def o17_733 : Panels.Entry := ⟨((-245,10,70),(62,-91,230),(-34,-238,-85)),1,4,12⟩
/-- Rotation entry 734 in the three-prime certificates modulo 17. -/
def o17_734 : Panels.Entry := ⟨((187,-34,-170),(-50,-250,-5),(-166,37,-190)),3,1,7⟩
/-- Rotation entry 735 in the three-prime certificates modulo 17. -/
def o17_735 : Panels.Entry := ⟨((-225,-96,72),(-120,180,-135),(0,-153,-204)),0,5,16⟩
/-- Rotation entry 736 in the three-prime certificates modulo 17. -/
def o17_736 : Panels.Entry := ⟨((-245,70,-10),(34,85,-238),(-62,-230,-91)),2,2,16⟩
/-- Rotation entry 737 in the three-prime certificates modulo 17. -/
def o17_737 : Panels.Entry := ⟨((235,-70,-70),(-14,-202,155),(-98,-139,-190)),4,1,5⟩
/-- Rotation entry 738 in the three-prime certificates modulo 17. -/
def o17_738 : Panels.Entry := ⟨((-107,-230,26),(226,-110,-43),(50,5,250)),2,3,6⟩
/-- Rotation entry 739 in the three-prime certificates modulo 17. -/
def o17_739 : Panels.Entry := ⟨((187,-170,-34),(-34,-85,238),(170,170,85)),2,2,0⟩
/-- Rotation entry 740 in the three-prime certificates modulo 17. -/
def o17_740 : Panels.Entry := ⟨((187,-34,-170),(-34,238,-85),(170,85,170)),3,1,0⟩
/-- Rotation entry 741 in the three-prime certificates modulo 17. -/
def o17_741 : Panels.Entry := ⟨((155,170,110),(-190,170,5),(-70,-85,230)),1,0,3⟩
/-- Rotation entry 742 in the three-prime certificates modulo 17. -/
def o17_742 : Panels.Entry := ⟨((155,110,170),(-190,5,170),(-70,230,-85)),1,0,4⟩
/-- Rotation entry 743 in the three-prime certificates modulo 17. -/
def o17_743 : Panels.Entry := ⟨((155,190,70),(-170,170,-85),(110,-5,-230)),4,0,9⟩
/-- Rotation entry 744 in the three-prime certificates modulo 17. -/
def o17_744 : Panels.Entry := ⟨((155,70,190),(-170,-85,170),(110,-230,-5)),4,0,11⟩
/-- Rotation entry 745 in the three-prime certificates modulo 17. -/
def o17_745 : Panels.Entry := ⟨((85,170,170),(-230,110,5),(70,155,-190)),4,0,12⟩
/-- Rotation entry 746 in the three-prime certificates modulo 17. -/
def o17_746 : Panels.Entry := ⟨((85,170,170),(-230,5,110),(70,-190,155)),4,0,15⟩
/-- Rotation entry 747 in the three-prime certificates modulo 17. -/
def o17_747 : Panels.Entry := ⟨((225,0,-120),(-72,204,-135),(96,153,180)),0,1,3⟩
/-- Rotation entry 748 in the three-prime certificates modulo 17. -/
def o17_748 : Panels.Entry := ⟨((135,180,-120),(-204,153,0),(72,96,225)),0,1,15⟩
/-- Rotation entry 749 in the three-prime certificates modulo 17. -/
def o17_749 : Panels.Entry := ⟨((225,-120,0),(-72,-135,204),(96,180,153)),0,2,4⟩
/-- Rotation entry 750 in the three-prime certificates modulo 17. -/
def o17_750 : Panels.Entry := ⟨((135,-120,180),(-204,0,153),(72,225,96)),0,2,12⟩
/-- Rotation entry 751 in the three-prime certificates modulo 17. -/
def o17_751 : Panels.Entry := ⟨((135,120,-180),(72,-225,-96),(204,0,153)),0,3,13⟩
/-- Rotation entry 752 in the three-prime certificates modulo 17. -/
def o17_752 : Panels.Entry := ⟨((135,-180,120),(72,-96,-225),(204,153,0)),0,4,10⟩
/-- Rotation entry 753 in the three-prime certificates modulo 17. -/
def o17_753 : Panels.Entry := ⟨((135,12,216),(-180,-135,120),(-120,216,63)),0,5,8⟩
/-- Rotation entry 754 in the three-prime certificates modulo 17. -/
def o17_754 : Panels.Entry := ⟨((225,-96,72),(0,-153,-204),(120,180,-135)),0,5,9⟩
/-- Rotation entry 755 in the three-prime certificates modulo 17. -/
def o17_755 : Panels.Entry := ⟨((135,216,12),(-180,120,-135),(-120,63,216)),0,6,8⟩
/-- Rotation entry 756 in the three-prime certificates modulo 17. -/
def o17_756 : Panels.Entry := ⟨((225,72,-96),(0,-204,-153),(120,-135,180)),0,6,11⟩
/-- Rotation entry 757 in the three-prime certificates modulo 17. -/
def o17_757 : Panels.Entry := ⟨((91,238,10),(-62,34,-245),(230,-85,-70)),1,1,2⟩
/-- Rotation entry 758 in the three-prime certificates modulo 17. -/
def o17_758 : Panels.Entry := ⟨((107,26,230),(-226,-43,110),(50,-250,5)),1,1,5⟩
/-- Rotation entry 759 in the three-prime certificates modulo 17. -/
def o17_759 : Panels.Entry := ⟨((91,10,238),(-62,-245,34),(230,-70,-85)),1,2,1⟩
/-- Rotation entry 760 in the three-prime certificates modulo 17. -/
def o17_760 : Panels.Entry := ⟨((107,230,26),(-226,110,-43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 761 in the three-prime certificates modulo 17. -/
def o17_761 : Panels.Entry := ⟨((187,-170,34),(50,5,-250),(166,190,37)),1,3,5⟩
/-- Rotation entry 762 in the three-prime certificates modulo 17. -/
def o17_762 : Panels.Entry := ⟨((187,34,-170),(50,-250,5),(166,37,190)),1,4,5⟩
/-- Rotation entry 763 in the three-prime certificates modulo 17. -/
def o17_763 : Panels.Entry := ⟨((139,202,-70),(-98,-14,-235),(190,-155,-70)),2,1,8⟩
/-- Rotation entry 764 in the three-prime certificates modulo 17. -/
def o17_764 : Panels.Entry := ⟨((187,166,50),(-170,190,5),(34,37,-250)),2,1,17⟩
/-- Rotation entry 765 in the three-prime certificates modulo 17. -/
def o17_765 : Panels.Entry := ⟨((235,70,-70),(-98,139,-190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 766 in the three-prime certificates modulo 17. -/
def o17_766 : Panels.Entry := ⟨((245,50,-50),(-70,146,-197),(10,-203,-154)),2,5,6⟩
/-- Rotation entry 767 in the three-prime certificates modulo 17. -/
def o17_767 : Panels.Entry := ⟨((245,62,34),(10,91,-238),(70,-230,-85)),2,6,4⟩
/-- Rotation entry 768 in the three-prime certificates modulo 17. -/
def o17_768 : Panels.Entry := ⟨((155,194,58),(-110,142,-181),(170,-85,-170)),2,6,5⟩
/-- Rotation entry 769 in the three-prime certificates modulo 17. -/
def o17_769 : Panels.Entry := ⟨((139,-70,202),(-98,-235,-14),(190,-70,-155)),3,2,8⟩
/-- Rotation entry 770 in the three-prime certificates modulo 17. -/
def o17_770 : Panels.Entry := ⟨((187,50,166),(-170,5,190),(34,-250,37)),3,2,18⟩
/-- Rotation entry 771 in the three-prime certificates modulo 17. -/
def o17_771 : Panels.Entry := ⟨((235,-70,70),(-98,-190,139),(14,-155,-202)),3,3,6⟩
/-- Rotation entry 772 in the three-prime certificates modulo 17. -/
def o17_772 : Panels.Entry := ⟨((245,34,62),(10,-238,91),(70,-85,-230)),3,5,3⟩
/-- Rotation entry 773 in the three-prime certificates modulo 17. -/
def o17_773 : Panels.Entry := ⟨((155,58,194),(-110,-181,142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 774 in the three-prime certificates modulo 17. -/
def o17_774 : Panels.Entry := ⟨((245,-50,50),(-70,-197,146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 775 in the three-prime certificates modulo 17. -/
def o17_775 : Panels.Entry := ⟨((91,230,62),(-238,85,34),(10,-70,245)),4,3,10⟩
/-- Rotation entry 776 in the three-prime certificates modulo 17. -/
def o17_776 : Panels.Entry := ⟨((91,62,230),(-238,34,85),(10,245,-70)),4,4,13⟩
/-- Rotation entry 777 in the three-prime certificates modulo 17. -/
def o17_777 : Panels.Entry := ⟨((153,204,0),(0,0,-255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 778 in the three-prime certificates modulo 17. -/
def o17_778 : Panels.Entry := ⟨((153,0,204),(0,-255,0),(-204,0,153)),0,2,0⟩
/-- Rotation entry 779 in the three-prime certificates modulo 17. -/
def o17_779 : Panels.Entry := ⟨((85,238,-34),(170,-85,-170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 780 in the three-prime certificates modulo 17. -/
def o17_780 : Panels.Entry := ⟨((85,-34,238),(170,-170,-85),(170,187,-34)),3,5,0⟩
/-- Rotation entry 781 in the three-prime certificates modulo 17. -/
def o17_781 : Panels.Entry := ⟨((85,170,170),(34,170,-187),(-238,85,34)),4,3,0⟩
/-- Rotation entry 782 in the three-prime certificates modulo 17. -/
def o17_782 : Panels.Entry := ⟨((85,170,170),(34,-187,170),(-238,34,85)),4,4,0⟩
/-- Rotation entry 783 in the three-prime certificates modulo 17. -/
def o17_783 : Panels.Entry := ⟨((225,120,0),(-120,225,0),(0,0,-255)),0,0,1⟩
/-- Rotation entry 784 in the three-prime certificates modulo 17. -/
def o17_784 : Panels.Entry := ⟨((225,0,120),(-120,0,225),(0,-255,0)),0,0,2⟩
/-- Rotation entry 785 in the three-prime certificates modulo 17. -/
def o17_785 : Panels.Entry := ⟨((-15,180,180),(-180,-135,120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 786 in the three-prime certificates modulo 17. -/
def o17_786 : Panels.Entry := ⟨((135,120,180),(-120,-135,180),(-180,180,15)),0,0,14⟩
/-- Rotation entry 787 in the three-prime certificates modulo 17. -/
def o17_787 : Panels.Entry := ⟨((135,180,120),(-120,180,-135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 788 in the three-prime certificates modulo 17. -/
def o17_788 : Panels.Entry := ⟨((-5,-50,250),(-50,-245,-50),(250,-50,-5)),1,0,9⟩
/-- Rotation entry 789 in the three-prime certificates modulo 17. -/
def o17_789 : Panels.Entry := ⟨((-5,250,-50),(-50,-50,-245),(250,-5,-50)),1,0,11⟩
/-- Rotation entry 790 in the three-prime certificates modulo 17. -/
def o17_790 : Panels.Entry := ⟨((5,170,190),(-110,-170,155),(-230,85,-70)),2,0,3⟩
/-- Rotation entry 791 in the three-prime certificates modulo 17. -/
def o17_791 : Panels.Entry := ⟨((5,50,250),(-250,50,-5),(50,245,-50)),2,0,10⟩
/-- Rotation entry 792 in the three-prime certificates modulo 17. -/
def o17_792 : Panels.Entry := ⟨((-85,230,70),(-170,-110,155),(170,5,190)),2,0,18⟩
/-- Rotation entry 793 in the three-prime certificates modulo 17. -/
def o17_793 : Panels.Entry := ⟨((5,190,170),(-110,155,-170),(-230,-70,85)),3,0,4⟩
/-- Rotation entry 794 in the three-prime certificates modulo 17. -/
def o17_794 : Panels.Entry := ⟨((5,250,50),(-250,-5,50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 795 in the three-prime certificates modulo 17. -/
def o17_795 : Panels.Entry := ⟨((-85,70,230),(-170,155,-110),(170,190,5)),3,0,17⟩
/-- Rotation entry 796 in the three-prime certificates modulo 17. -/
def o17_796 : Panels.Entry := ⟨((245,70,10),(-10,70,-245),(-70,235,70)),4,0,10⟩
/-- Rotation entry 797 in the three-prime certificates modulo 17. -/
def o17_797 : Panels.Entry := ⟨((245,10,70),(-10,-245,70),(-70,70,235)),4,0,13⟩
/-- Rotation entry 798 in the three-prime certificates modulo 17. -/
def o17_798 : Panels.Entry := ⟨((153,0,-204),(-96,225,-72),(180,120,135)),0,3,6⟩
/-- Rotation entry 799 in the three-prime certificates modulo 17. -/
def o17_799 : Panels.Entry := ⟨((63,-120,216),(-120,180,135),(216,135,12)),0,3,15⟩
/-- Rotation entry 800 in the three-prime certificates modulo 17. -/
def o17_800 : Panels.Entry := ⟨((153,-204,0),(-96,-72,225),(180,135,120)),0,4,7⟩
/-- Rotation entry 801 in the three-prime certificates modulo 17. -/
def o17_801 : Panels.Entry := ⟨((63,216,-120),(-120,135,180),(216,12,135)),0,4,12⟩
/-- Rotation entry 802 in the three-prime certificates modulo 17. -/
def o17_802 : Panels.Entry := ⟨((135,216,-12),(180,-120,-135),(120,-63,216)),0,5,7⟩
/-- Rotation entry 803 in the three-prime certificates modulo 17. -/
def o17_803 : Panels.Entry := ⟨((-15,252,36),(180,36,-177),(180,-15,180)),0,5,15⟩
/-- Rotation entry 804 in the three-prime certificates modulo 17. -/
def o17_804 : Panels.Entry := ⟨((135,-12,216),(180,-135,-120),(120,216,-63)),0,6,6⟩
/-- Rotation entry 805 in the three-prime certificates modulo 17. -/
def o17_805 : Panels.Entry := ⟨((-15,36,252),(180,-177,36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 806 in the three-prime certificates modulo 17. -/
def o17_806 : Panels.Entry := ⟨((203,50,146),(154,-50,-197),(10,-245,70)),1,3,12⟩
/-- Rotation entry 807 in the three-prime certificates modulo 17. -/
def o17_807 : Panels.Entry := ⟨((203,146,50),(154,-197,-50),(10,70,-245)),1,4,15⟩
/-- Rotation entry 808 in the three-prime certificates modulo 17. -/
def o17_808 : Panels.Entry := ⟨((85,70,230),(-34,-238,85),(-238,59,70)),2,4,17⟩
/-- Rotation entry 809 in the three-prime certificates modulo 17. -/
def o17_809 : Panels.Entry := ⟨((85,230,70),(-34,85,-238),(-238,70,59)),3,3,18⟩
/-- Rotation entry 810 in the three-prime certificates modulo 17. -/
def o17_810 : Panels.Entry := ⟨((-153,0,204),(0,-255,0),(204,0,153)),0,3,0⟩
/-- Rotation entry 811 in the three-prime certificates modulo 17. -/
def o17_811 : Panels.Entry := ⟨((-135,12,216),(180,-135,120),(120,216,63)),0,5,5⟩
/-- Rotation entry 812 in the three-prime certificates modulo 17. -/
def o17_812 : Panels.Entry := ⟨((255,0,0),(0,-204,153),(0,-153,-204)),0,5,0⟩
/-- Rotation entry 813 in the three-prime certificates modulo 17. -/
def o17_813 : Panels.Entry := ⟨((255,0,0),(0,153,-204),(0,-204,-153)),0,6,0⟩
/-- Rotation entry 814 in the three-prime certificates modulo 17. -/
def o17_814 : Panels.Entry := ⟨((187,34,170),(170,-85,-170),(34,238,-85)),2,4,0⟩
/-- Rotation entry 815 in the three-prime certificates modulo 17. -/
def o17_815 : Panels.Entry := ⟨((-153,204,0),(0,0,-255),(204,153,0)),0,4,0⟩
/-- Rotation entry 816 in the three-prime certificates modulo 17. -/
def o17_816 : Panels.Entry := ⟨((153,-96,180),(-204,-72,135),(0,-225,-120)),0,1,17⟩
/-- Rotation entry 817 in the three-prime certificates modulo 17. -/
def o17_817 : Panels.Entry := ⟨((153,-96,-180),(0,-225,120),(204,72,135)),0,1,18⟩
/-- Rotation entry 818 in the three-prime certificates modulo 17. -/
def o17_818 : Panels.Entry := ⟨((153,-180,-96),(0,120,-225),(204,135,72)),0,2,17⟩
/-- Rotation entry 819 in the three-prime certificates modulo 17. -/
def o17_819 : Panels.Entry := ⟨((153,180,-96),(-204,135,-72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 820 in the three-prime certificates modulo 17. -/
def o17_820 : Panels.Entry := ⟨((85,70,-230),(-34,245,62),(238,10,91)),1,3,18⟩
/-- Rotation entry 821 in the three-prime certificates modulo 17. -/
def o17_821 : Panels.Entry := ⟨((85,-230,70),(-34,62,245),(238,91,10)),1,4,17⟩
/-- Rotation entry 822 in the three-prime certificates modulo 17. -/
def o17_822 : Panels.Entry := ⟨((197,50,154),(70,-245,-10),(-146,-50,203)),2,3,7⟩
/-- Rotation entry 823 in the three-prime certificates modulo 17. -/
def o17_823 : Panels.Entry := ⟨((187,34,170),(50,-250,-5),(-166,-37,190)),2,4,6⟩
/-- Rotation entry 824 in the three-prime certificates modulo 17. -/
def o17_824 : Panels.Entry := ⟨((187,170,34),(50,-5,-250),(-166,190,-37)),3,3,7⟩
/-- Rotation entry 825 in the three-prime certificates modulo 17. -/
def o17_825 : Panels.Entry := ⟨((197,154,50),(70,-10,-245),(-146,203,-50)),3,4,6⟩
/-- Rotation entry 826 in the three-prime certificates modulo 17. -/
def o17_826 : Panels.Entry := ⟨((235,-70,-70),(-98,-139,-190),(-14,-202,155)),4,1,5⟩
/-- Rotation entry 827 in the three-prime certificates modulo 17. -/
def o17_827 : Panels.Entry := ⟨((235,-70,-70),(-98,-190,-139),(-14,155,-202)),4,2,5⟩
/-- Rotation entry 828 in the three-prime certificates modulo 17. -/
def o17_828 : Panels.Entry := ⟨((5,-170,190),(-110,170,155),(230,85,70)),4,0,3⟩
/-- Rotation entry 829 in the three-prime certificates modulo 17. -/
def o17_829 : Panels.Entry := ⟨((5,190,-170),(-110,155,170),(230,70,85)),4,0,4⟩
/-- Rotation entry 830 in the three-prime certificates modulo 17. -/
def o17_830 : Panels.Entry := ⟨((155,110,-170),(194,-142,85),(58,181,170)),2,4,4⟩
/-- Rotation entry 831 in the three-prime certificates modulo 17. -/
def o17_831 : Panels.Entry := ⟨((155,-170,110),(194,85,-142),(58,170,181)),3,3,3⟩
/-- Rotation entry 832 in the three-prime certificates modulo 17. -/
def o17_832 : Panels.Entry := ⟨((135,-180,120),(-216,-120,63),(-12,135,216)),0,3,10⟩
/-- Rotation entry 833 in the three-prime certificates modulo 17. -/
def o17_833 : Panels.Entry := ⟨((135,120,-180),(-216,63,-120),(-12,216,135)),0,4,13⟩
/-- Rotation entry 834 in the three-prime certificates modulo 17. -/
def o17_834 : Panels.Entry := ⟨((149,-190,-82),(118,-5,226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 835 in the three-prime certificates modulo 17. -/
def o17_835 : Panels.Entry := ⟨((149,-82,-190),(118,226,-5),(170,-85,170)),1,4,6⟩
/-- Rotation entry 836 in the three-prime certificates modulo 17. -/
def o17_836 : Panels.Entry := ⟨((85,-230,-70),(34,-62,245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 837 in the three-prime certificates modulo 17. -/
def o17_837 : Panels.Entry := ⟨((85,-70,-230),(34,245,-62),(238,-10,91)),3,3,17⟩
/-- Rotation entry 838 in the three-prime certificates modulo 17. -/
def o17_838 : Panels.Entry := ⟨((85,-170,170),(-238,-85,34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 839 in the three-prime certificates modulo 17. -/
def o17_839 : Panels.Entry := ⟨((85,170,-170),(-238,34,-85),(34,-187,-170)),3,4,0⟩
/-- Rotation entry 840 in the three-prime certificates modulo 17. -/
def o17_840 : Panels.Entry := ⟨((235,70,70),(70,-245,10),(-70,-10,245)),1,0,8⟩
/-- Rotation entry 841 in the three-prime certificates modulo 17. -/
def o17_841 : Panels.Entry := ⟨((133,-206,70),(-190,-70,155),(-106,-133,-190)),1,1,6⟩
/-- Rotation entry 842 in the three-prime certificates modulo 17. -/
def o17_842 : Panels.Entry := ⟨((-15,180,180),(-180,120,-135),(180,135,-120)),0,0,8⟩
/-- Rotation entry 843 in the three-prime certificates modulo 17. -/
def o17_843 : Panels.Entry := ⟨((187,50,-166),(34,-250,-37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 844 in the three-prime certificates modulo 17. -/
def o17_844 : Panels.Entry := ⟨((187,-166,50),(34,-37,-250),(-170,-190,5)),4,4,18⟩
/-- Rotation entry 845 in the three-prime certificates modulo 17. -/
def o17_845 : Panels.Entry := ⟨((231,-108,0),(0,0,255),(108,231,0)),0,4,1⟩
/-- Rotation entry 846 in the three-prime certificates modulo 17. -/
def o17_846 : Panels.Entry := ⟨((135,12,-216),(-120,216,-63),(180,135,120)),0,6,7⟩
/-- Rotation entry 847 in the three-prime certificates modulo 17. -/
def o17_847 : Panels.Entry := ⟨((187,170,34),(170,-170,-85),(34,-85,238)),3,3,0⟩
/-- Rotation entry 848 in the three-prime certificates modulo 17. -/
def o17_848 : Panels.Entry := ⟨((255,0,0),(0,120,225),(0,225,-120)),0,0,18⟩
/-- Rotation entry 849 in the three-prime certificates modulo 17. -/
def o17_849 : Panels.Entry := ⟨((-5,190,-170),(-250,-37,-34),(-50,166,187)),1,6,1⟩
/-- Rotation entry 850 in the three-prime certificates modulo 17. -/
def o17_850 : Panels.Entry := ⟨((231,0,-108),(0,255,0),(108,0,231)),0,3,2⟩
/-- Rotation entry 851 in the three-prime certificates modulo 17. -/
def o17_851 : Panels.Entry := ⟨((63,-120,216),(-216,-135,-12),(120,-180,-135)),0,3,15⟩
/-- Rotation entry 852 in the three-prime certificates modulo 17. -/
def o17_852 : Panels.Entry := ⟨((135,-216,12),(-120,-63,216),(180,120,135)),0,5,6⟩
/-- Rotation entry 853 in the three-prime certificates modulo 17. -/
def o17_853 : Panels.Entry := ⟨((255,0,0),(0,225,120),(0,-120,225)),0,0,17⟩
/-- Rotation entry 854 in the three-prime certificates modulo 17. -/
def o17_854 : Panels.Entry := ⟨((-5,-170,190),(-250,-34,-37),(-50,187,166)),1,5,2⟩
/-- Rotation entry 855 in the three-prime certificates modulo 17. -/
def o17_855 : Panels.Entry := ⟨((-5,-230,-110),(-170,85,-170),(190,70,-155)),1,0,6⟩
/-- Rotation entry 856 in the three-prime certificates modulo 17. -/
def o17_856 : Panels.Entry := ⟨((-5,-110,-230),(-170,-170,85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 857 in the three-prime certificates modulo 17. -/
def o17_857 : Panels.Entry := ⟨((5,-110,-230),(-190,-155,70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 858 in the three-prime certificates modulo 17. -/
def o17_858 : Panels.Entry := ⟨((5,-230,-110),(-190,70,-155),(170,85,-170)),4,0,7⟩
/-- Rotation entry 859 in the three-prime certificates modulo 17. -/
def o17_859 : Panels.Entry := ⟨((177,-180,-36),(-180,-180,15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 860 in the three-prime certificates modulo 17. -/
def o17_860 : Panels.Entry := ⟨((177,180,-36),(36,15,252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 861 in the three-prime certificates modulo 17. -/
def o17_861 : Panels.Entry := ⟨((177,-36,-180),(-180,15,-180),(-36,-252,15)),0,4,15⟩
/-- Rotation entry 862 in the three-prime certificates modulo 17. -/
def o17_862 : Panels.Entry := ⟨((177,-36,180),(36,252,15),(180,-15,-180)),0,4,16⟩
/-- Rotation entry 863 in the three-prime certificates modulo 17. -/
def o17_863 : Panels.Entry := ⟨((85,-170,-170),(-82,149,-190),(226,118,-5)),1,1,10⟩
/-- Rotation entry 864 in the three-prime certificates modulo 17. -/
def o17_864 : Panels.Entry := ⟨((85,-170,-170),(-82,-190,149),(226,-5,118)),1,2,13⟩
/-- Rotation entry 865 in the three-prime certificates modulo 17. -/
def o17_865 : Panels.Entry := ⟨((197,146,70),(-50,-50,245),(154,-203,-10)),2,1,12⟩
/-- Rotation entry 866 in the three-prime certificates modulo 17. -/
def o17_866 : Panels.Entry := ⟨((107,-226,-50),(-230,-110,5),(26,-43,250)),2,4,14⟩
/-- Rotation entry 867 in the three-prime certificates modulo 17. -/
def o17_867 : Panels.Entry := ⟨((245,-10,70),(-50,154,197),(50,203,-146)),2,5,11⟩
/-- Rotation entry 868 in the three-prime certificates modulo 17. -/
def o17_868 : Panels.Entry := ⟨((245,62,34),(-70,230,85),(-10,-91,238)),2,6,4⟩
/-- Rotation entry 869 in the three-prime certificates modulo 17. -/
def o17_869 : Panels.Entry := ⟨((197,70,146),(-50,245,-50),(154,-10,-203)),3,2,15⟩
/-- Rotation entry 870 in the three-prime certificates modulo 17. -/
def o17_870 : Panels.Entry := ⟨((107,-50,-226),(-230,5,-110),(26,250,-43)),3,3,16⟩
/-- Rotation entry 871 in the three-prime certificates modulo 17. -/
def o17_871 : Panels.Entry := ⟨((245,34,62),(-70,85,230),(-10,238,-91)),3,5,3⟩
/-- Rotation entry 872 in the three-prime certificates modulo 17. -/
def o17_872 : Panels.Entry := ⟨((245,70,-10),(-50,197,154),(50,-146,203)),3,6,9⟩
/-- Rotation entry 873 in the three-prime certificates modulo 17. -/
def o17_873 : Panels.Entry := ⟨((43,-250,26),(-226,-50,-107),(110,-5,-230)),4,3,9⟩
/-- Rotation entry 874 in the three-prime certificates modulo 17. -/
def o17_874 : Panels.Entry := ⟨((43,26,-250),(-226,-107,-50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 875 in the three-prime certificates modulo 17. -/
def o17_875 : Panels.Entry := ⟨((235,98,14),(-70,190,-155),(70,-139,-202)),4,5,15⟩
/-- Rotation entry 876 in the three-prime certificates modulo 17. -/
def o17_876 : Panels.Entry := ⟨((235,14,98),(-70,-155,190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 877 in the three-prime certificates modulo 17. -/
def o17_877 : Panels.Entry := ⟨((85,-170,-170),(-170,85,-170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 878 in the three-prime certificates modulo 17. -/
def o17_878 : Panels.Entry := ⟨((85,34,-238),(-170,187,-34),(170,170,85)),2,5,0⟩
/-- Rotation entry 879 in the three-prime certificates modulo 17. -/
def o17_879 : Panels.Entry := ⟨((85,-238,34),(-170,-34,187),(170,85,170)),3,6,0⟩
/-- Rotation entry 880 in the three-prime certificates modulo 17. -/
def o17_880 : Panels.Entry := ⟨((155,-70,190),(110,230,-5),(170,-85,-170)),2,0,13⟩
/-- Rotation entry 881 in the three-prime certificates modulo 17. -/
def o17_881 : Panels.Entry := ⟨((85,-170,170),(-70,155,190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 882 in the three-prime certificates modulo 17. -/
def o17_882 : Panels.Entry := ⟨((155,190,-70),(110,-5,230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 883 in the three-prime certificates modulo 17. -/
def o17_883 : Panels.Entry := ⟨((85,170,-170),(-70,190,155),(230,-5,110)),3,0,16⟩
/-- Rotation entry 884 in the three-prime certificates modulo 17. -/
def o17_884 : Panels.Entry := ⟨((225,-72,-96),(0,204,-153),(-120,-135,-180)),0,5,13⟩
/-- Rotation entry 885 in the three-prime certificates modulo 17. -/
def o17_885 : Panels.Entry := ⟨((225,-96,-72),(0,-153,204),(-120,-180,-135)),0,6,10⟩
/-- Rotation entry 886 in the three-prime certificates modulo 17. -/
def o17_886 : Panels.Entry := ⟨((245,-10,70),(34,238,-85),(-62,91,230)),2,4,11⟩
/-- Rotation entry 887 in the three-prime certificates modulo 17. -/
def o17_887 : Panels.Entry := ⟨((-5,-170,-190),(50,-187,166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 888 in the three-prime certificates modulo 17. -/
def o17_888 : Panels.Entry := ⟨((245,70,-10),(34,-85,238),(-62,230,91)),3,3,9⟩
/-- Rotation entry 889 in the three-prime certificates modulo 17. -/
def o17_889 : Panels.Entry := ⟨((-5,-190,-170),(50,166,-187),(250,-37,34)),3,5,4⟩
/-- Rotation entry 890 in the three-prime certificates modulo 17. -/
def o17_890 : Panels.Entry := ⟨((91,-10,-238),(-230,-70,-85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 891 in the three-prime certificates modulo 17. -/
def o17_891 : Panels.Entry := ⟨((91,-238,-10),(-230,-85,-70),(-62,-34,245)),4,4,3⟩
/-- Rotation entry 892 in the three-prime certificates modulo 17. -/
def o17_892 : Panels.Entry := ⟨((139,-190,98),(-70,70,235),(-202,-155,-14)),4,3,13⟩
/-- Rotation entry 893 in the three-prime certificates modulo 17. -/
def o17_893 : Panels.Entry := ⟨((139,98,-190),(-70,235,70),(-202,-14,-155)),4,4,10⟩
/-- Rotation entry 894 in the three-prime certificates modulo 17. -/
def o17_894 : Panels.Entry := ⟨((5,110,-230),(-50,226,107),(250,43,26)),2,6,8⟩
/-- Rotation entry 895 in the three-prime certificates modulo 17. -/
def o17_895 : Panels.Entry := ⟨((5,230,-110),(190,70,155),(170,-85,-170)),2,0,5⟩
/-- Rotation entry 896 in the three-prime certificates modulo 17. -/
def o17_896 : Panels.Entry := ⟨((5,-230,110),(-50,107,226),(250,26,43)),3,5,8⟩
/-- Rotation entry 897 in the three-prime certificates modulo 17. -/
def o17_897 : Panels.Entry := ⟨((5,-110,230),(190,155,70),(170,-170,-85)),3,0,5⟩
/-- Rotation entry 898 in the three-prime certificates modulo 17. -/
def o17_898 : Panels.Entry := ⟨((153,0,-204),(204,0,153),(0,255,0)),0,3,0⟩
/-- Rotation entry 899 in the three-prime certificates modulo 17. -/
def o17_899 : Panels.Entry := ⟨((153,-204,0),(204,153,0),(0,0,255)),0,4,0⟩
/-- Rotation entry 900 in the three-prime certificates modulo 17. -/
def o17_900 : Panels.Entry := ⟨((-85,-170,-170),(170,85,-170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 901 in the three-prime certificates modulo 17. -/
def o17_901 : Panels.Entry := ⟨((-85,-170,-170),(170,-170,85),(170,85,-170)),4,0,0⟩
/-- Rotation entry 902 in the three-prime certificates modulo 17. -/
def o17_902 : Panels.Entry := ⟨((135,-120,-180),(-12,-216,135),(-216,-63,-120)),0,1,11⟩
/-- Rotation entry 903 in the three-prime certificates modulo 17. -/
def o17_903 : Panels.Entry := ⟨((133,-206,-70),(190,70,155),(106,133,-190)),2,1,5⟩
/-- Rotation entry 904 in the three-prime certificates modulo 17. -/
def o17_904 : Panels.Entry := ⟨((43,-26,-250),(110,230,-5),(226,-107,50)),2,1,13⟩
/-- Rotation entry 905 in the three-prime certificates modulo 17. -/
def o17_905 : Panels.Entry := ⟨((155,-202,-14),(-70,-70,235),(-190,-139,-98)),2,6,11⟩
/-- Rotation entry 906 in the three-prime certificates modulo 17. -/
def o17_906 : Panels.Entry := ⟨((5,-22,-254),(-230,-110,5),(-110,229,-22)),2,6,14⟩
/-- Rotation entry 907 in the three-prime certificates modulo 17. -/
def o17_907 : Panels.Entry := ⟨((229,110,-22),(-110,230,5),(22,5,254)),4,3,11⟩
/-- Rotation entry 908 in the three-prime certificates modulo 17. -/
def o17_908 : Panels.Entry := ⟨((-5,170,-190),(-226,85,82),(118,170,149)),4,2,3⟩
/-- Rotation entry 909 in the three-prime certificates modulo 17. -/
def o17_909 : Panels.Entry := ⟨((-91,-230,-62),(10,-70,245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 910 in the three-prime certificates modulo 17. -/
def o17_910 : Panels.Entry := ⟨((-85,170,-170),(-238,-85,34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 911 in the three-prime certificates modulo 17. -/
def o17_911 : Panels.Entry := ⟨((135,-180,-120),(-12,135,-216),(-216,-120,-63)),0,2,9⟩
/-- Rotation entry 912 in the three-prime certificates modulo 17. -/
def o17_912 : Panels.Entry := ⟨((133,-70,-206),(190,155,70),(106,-190,133)),3,2,5⟩
/-- Rotation entry 913 in the three-prime certificates modulo 17. -/
def o17_913 : Panels.Entry := ⟨((43,-250,-26),(110,-5,230),(226,50,-107)),3,2,10⟩
/-- Rotation entry 914 in the three-prime certificates modulo 17. -/
def o17_914 : Panels.Entry := ⟨((155,-14,-202),(-70,235,-70),(-190,-98,-139)),3,5,9⟩
/-- Rotation entry 915 in the three-prime certificates modulo 17. -/
def o17_915 : Panels.Entry := ⟨((5,-254,-22),(-230,5,-110),(-110,-22,229)),3,5,16⟩
/-- Rotation entry 916 in the three-prime certificates modulo 17. -/
def o17_916 : Panels.Entry := ⟨((229,-22,110),(-110,5,230),(22,254,5)),4,4,9⟩
/-- Rotation entry 917 in the three-prime certificates modulo 17. -/
def o17_917 : Panels.Entry := ⟨((-5,-190,170),(-226,82,85),(118,149,170)),4,1,4⟩
/-- Rotation entry 918 in the three-prime certificates modulo 17. -/
def o17_918 : Panels.Entry := ⟨((-91,-62,-230),(10,245,-70),(238,-34,-85)),4,4,13⟩
/-- Rotation entry 919 in the three-prime certificates modulo 17. -/
def o17_919 : Panels.Entry := ⟨((-85,-170,170),(-238,34,-85),(34,-187,-170)),3,4,0⟩
/-- Rotation entry 920 in the three-prime certificates modulo 17. -/
def o17_920 : Panels.Entry := ⟨((245,50,50),(-50,-5,250),(-50,250,-5)),1,0,5⟩
/-- Rotation entry 921 in the three-prime certificates modulo 17. -/
def o17_921 : Panels.Entry := ⟨((85,70,-230),(-170,-155,-110),(170,-190,5)),1,0,18⟩
/-- Rotation entry 922 in the three-prime certificates modulo 17. -/
def o17_922 : Panels.Entry := ⟨((155,-110,-170),(-70,-230,85),(190,5,170)),4,0,1⟩
/-- Rotation entry 923 in the three-prime certificates modulo 17. -/
def o17_923 : Panels.Entry := ⟨((155,-170,-110),(-70,85,-230),(190,170,5)),4,0,2⟩
/-- Rotation entry 924 in the three-prime certificates modulo 17. -/
def o17_924 : Panels.Entry := ⟨((63,-120,-216),(120,-180,135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 925 in the three-prime certificates modulo 17. -/
def o17_925 : Panels.Entry := ⟨((255,0,0),(0,-39,252),(0,-252,-39)),0,6,18⟩
/-- Rotation entry 926 in the three-prime certificates modulo 17. -/
def o17_926 : Panels.Entry := ⟨((37,250,34),(-166,50,-187),(190,-5,-170)),1,3,4⟩
/-- Rotation entry 927 in the three-prime certificates modulo 17. -/
def o17_927 : Panels.Entry := ⟨((155,-70,-190),(-202,-70,-139),(-14,235,-98)),1,3,14⟩
/-- Rotation entry 928 in the three-prime certificates modulo 17. -/
def o17_928 : Panels.Entry := ⟨((181,-142,110),(-58,-194,-155),(170,85,-170)),4,1,11⟩
/-- Rotation entry 929 in the three-prime certificates modulo 17. -/
def o17_929 : Panels.Entry := ⟨((15,180,-180),(-252,-15,-36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 930 in the three-prime certificates modulo 17. -/
def o17_930 : Panels.Entry := ⟨((-15,252,-36),(-180,15,180),(-180,-36,-177)),0,6,16⟩
/-- Rotation entry 931 in the three-prime certificates modulo 17. -/
def o17_931 : Panels.Entry := ⟨((245,50,-50),(70,-197,146),(-10,-154,-203)),2,6,6⟩
/-- Rotation entry 932 in the three-prime certificates modulo 17. -/
def o17_932 : Panels.Entry := ⟨((155,-110,170),(-58,181,170),(194,142,-85)),3,1,1⟩
/-- Rotation entry 933 in the three-prime certificates modulo 17. -/
def o17_933 : Panels.Entry := ⟨((187,-34,-170),(166,-37,190),(50,250,5)),3,1,7⟩
/-- Rotation entry 934 in the three-prime certificates modulo 17. -/
def o17_934 : Panels.Entry := ⟨((187,110,-134),(-34,-170,-187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 935 in the three-prime certificates modulo 17. -/
def o17_935 : Panels.Entry := ⟨((-5,110,-230),(-250,43,26),(50,226,107)),3,6,5⟩
/-- Rotation entry 936 in the three-prime certificates modulo 17. -/
def o17_936 : Panels.Entry := ⟨((155,-14,202),(70,-235,-70),(190,98,-139)),4,6,10⟩
/-- Rotation entry 937 in the three-prime certificates modulo 17. -/
def o17_937 : Panels.Entry := ⟨((197,-70,146),(154,10,-203),(50,245,50)),1,2,9⟩
/-- Rotation entry 938 in the three-prime certificates modulo 17. -/
def o17_938 : Panels.Entry := ⟨((-85,170,170),(142,-110,181),(194,155,-58)),1,2,10⟩
/-- Rotation entry 939 in the three-prime certificates modulo 17. -/
def o17_939 : Panels.Entry := ⟨((229,110,22),(22,5,-254),(110,-230,5)),3,2,12⟩
/-- Rotation entry 940 in the three-prime certificates modulo 17. -/
def o17_940 : Panels.Entry := ⟨((187,34,-170),(170,-85,170),(-34,-238,-85)),1,4,0⟩
/-- Rotation entry 941 in the three-prime certificates modulo 17. -/
def o17_941 : Panels.Entry := ⟨((-85,-34,-238),(-170,187,34),(170,170,-85)),1,6,0⟩
/-- Rotation entry 942 in the three-prime certificates modulo 17. -/
def o17_942 : Panels.Entry := ⟨((-15,180,-180),(-252,-36,-15),(36,-177,-180)),0,1,7⟩
/-- Rotation entry 943 in the three-prime certificates modulo 17. -/
def o17_943 : Panels.Entry := ⟨((135,180,-120),(12,135,216),(-216,120,-63)),0,2,15⟩
/-- Rotation entry 944 in the three-prime certificates modulo 17. -/
def o17_944 : Panels.Entry := ⟨((-135,180,-120),(-12,135,216),(216,120,-63)),0,3,10⟩
/-- Rotation entry 945 in the three-prime certificates modulo 17. -/
def o17_945 : Panels.Entry := ⟨((15,252,-36),(180,15,180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 946 in the three-prime certificates modulo 17. -/
def o17_946 : Panels.Entry := ⟨((229,22,-110),(110,5,230),(-22,254,5)),1,1,16⟩
/-- Rotation entry 947 in the three-prime certificates modulo 17. -/
def o17_947 : Panels.Entry := ⟨((133,70,-206),(-190,155,-70),(-106,-190,-133)),1,2,7⟩
/-- Rotation entry 948 in the three-prime certificates modulo 17. -/
def o17_948 : Panels.Entry := ⟨((139,70,-202),(98,-235,-14),(-190,-70,-155)),2,3,5⟩
/-- Rotation entry 949 in the three-prime certificates modulo 17. -/
def o17_949 : Panels.Entry := ⟨((139,190,98),(202,-155,14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 950 in the three-prime certificates modulo 17. -/
def o17_950 : Panels.Entry := ⟨((59,70,-238),(-238,85,-34),(-70,-230,-85)),3,2,1⟩
/-- Rotation entry 951 in the three-prime certificates modulo 17. -/
def o17_951 : Panels.Entry := ⟨((187,-34,170),(-134,-187,110),(110,-170,-155)),4,1,3⟩
/-- Rotation entry 952 in the three-prime certificates modulo 17. -/
def o17_952 : Panels.Entry := ⟨((155,58,-194),(-170,170,-85),(-110,-181,-142)),4,6,6⟩
/-- Rotation entry 953 in the three-prime certificates modulo 17. -/
def o17_953 : Panels.Entry := ⟨((-37,34,-250),(-190,-170,5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 954 in the three-prime certificates modulo 17. -/
def o17_954 : Panels.Entry := ⟨((5,170,190),(230,-85,70),(110,170,-155)),2,0,3⟩
/-- Rotation entry 955 in the three-prime certificates modulo 17. -/
def o17_955 : Panels.Entry := ⟨((85,230,-70),(170,-5,190),(170,-110,-155)),4,0,17⟩
/-- Rotation entry 956 in the three-prime certificates modulo 17. -/
def o17_956 : Panels.Entry := ⟨((225,0,-120),(96,153,180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 957 in the three-prime certificates modulo 17. -/
def o17_957 : Panels.Entry := ⟨((-203,146,-50),(-10,70,245),(154,197,-50)),3,1,9⟩
/-- Rotation entry 958 in the three-prime certificates modulo 17. -/
def o17_958 : Panels.Entry := ⟨((225,120,0),(-96,180,-153),(-72,135,204)),0,2,1⟩
/-- Rotation entry 959 in the three-prime certificates modulo 17. -/
def o17_959 : Panels.Entry := ⟨((153,0,204),(180,-120,-135),(96,225,-72)),0,2,7⟩
/-- Rotation entry 960 in the three-prime certificates modulo 17. -/
def o17_960 : Panels.Entry := ⟨((245,-70,-10),(-34,-85,-238),(-62,-230,91)),1,3,15⟩
/-- Rotation entry 961 in the three-prime certificates modulo 17. -/
def o17_961 : Panels.Entry := ⟨((155,70,-190),(14,235,98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 962 in the three-prime certificates modulo 17. -/
def o17_962 : Panels.Entry := ⟨((85,-170,-170),(-170,-170,85),(-170,85,-170)),1,0,0⟩
/-- Rotation entry 963 in the three-prime certificates modulo 17. -/
def o17_963 : Panels.Entry := ⟨((-85,170,-170),(-70,155,190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 964 in the three-prime certificates modulo 17. -/
def o17_964 : Panels.Entry := ⟨((135,-204,72),(-180,-153,-96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 965 in the three-prime certificates modulo 17. -/
def o17_965 : Panels.Entry := ⟨((203,146,-50),(10,70,245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 966 in the three-prime certificates modulo 17. -/
def o17_966 : Panels.Entry := ⟨((203,154,-10),(-146,197,70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 967 in the three-prime certificates modulo 17. -/
def o17_967 : Panels.Entry := ⟨((-139,70,-202),(-98,-235,-14),(190,-70,-155)),3,2,8⟩
/-- Rotation entry 968 in the three-prime certificates modulo 17. -/
def o17_968 : Panels.Entry := ⟨((107,226,-50),(-26,-43,-250),(230,-110,-5)),4,1,12⟩
/-- Rotation entry 969 in the three-prime certificates modulo 17. -/
def o17_969 : Panels.Entry := ⟨((-5,170,-190),(-226,85,82),(-118,-170,-149)),4,2,3⟩
/-- Rotation entry 970 in the three-prime certificates modulo 17. -/
def o17_970 : Panels.Entry := ⟨((-5,230,-110),(-190,70,155),(-170,-85,-170)),3,0,8⟩
/-- Rotation entry 971 in the three-prime certificates modulo 17. -/
def o17_971 : Panels.Entry := ⟨((85,170,-170),(70,155,190),(-230,110,-5)),3,0,11⟩
/-- Rotation entry 972 in the three-prime certificates modulo 17. -/
def o17_972 : Panels.Entry := ⟨((-5,50,-250),(190,-166,-37),(170,187,34)),4,6,16⟩
/-- Rotation entry 973 in the three-prime certificates modulo 17. -/
def o17_973 : Panels.Entry := ⟨((15,-180,-180),(-252,-36,15),(-36,177,-180)),0,1,8⟩
/-- Rotation entry 974 in the three-prime certificates modulo 17. -/
def o17_974 : Panels.Entry := ⟨((155,70,190),(-190,133,106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 975 in the three-prime certificates modulo 17. -/
def o17_975 : Panels.Entry := ⟨((5,250,-50),(50,-50,-245),(250,5,50)),4,0,14⟩
/-- Rotation entry 976 in the three-prime certificates modulo 17. -/
def o17_976 : Panels.Entry := ⟨((-135,204,-72),(-180,-153,-96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 977 in the three-prime certificates modulo 17. -/
def o17_977 : Panels.Entry := ⟨((37,166,-190),(-34,-187,-170),(-250,50,-5)),2,1,10⟩
/-- Rotation entry 978 in the three-prime certificates modulo 17. -/
def o17_978 : Panels.Entry := ⟨((245,10,-70),(-62,-91,-230),(-34,238,-85)),3,1,14⟩
/-- Rotation entry 979 in the three-prime certificates modulo 17. -/
def o17_979 : Panels.Entry := ⟨((139,-202,-70),(98,-14,235),(190,155,-70)),4,4,6⟩
/-- Rotation entry 980 in the three-prime certificates modulo 17. -/
def o17_980 : Panels.Entry := ⟨((107,-50,226),(-26,-250,-43),(230,-5,-110)),4,2,15⟩
/-- Rotation entry 981 in the three-prime certificates modulo 17. -/
def o17_981 : Panels.Entry := ⟨((43,226,110),(26,107,-230),(250,-50,5)),2,4,10⟩
/-- Rotation entry 982 in the three-prime certificates modulo 17. -/
def o17_982 : Panels.Entry := ⟨((139,-70,-202),(98,235,-14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 983 in the three-prime certificates modulo 17. -/
def o17_983 : Panels.Entry := ⟨((245,50,50),(-50,250,-5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 984 in the three-prime certificates modulo 17. -/
def o17_984 : Panels.Entry := ⟨((85,-230,70),(-170,-110,-155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 985 in the three-prime certificates modulo 17. -/
def o17_985 : Panels.Entry := ⟨((63,-216,-120),(120,135,-180),(216,-12,135)),0,1,14⟩
/-- Rotation entry 986 in the three-prime certificates modulo 17. -/
def o17_986 : Panels.Entry := ⟨((255,0,0),(0,252,-39),(0,-39,-252)),0,5,17⟩
/-- Rotation entry 987 in the three-prime certificates modulo 17. -/
def o17_987 : Panels.Entry := ⟨((37,34,250),(-166,-187,50),(190,-170,-5)),1,4,3⟩
/-- Rotation entry 988 in the three-prime certificates modulo 17. -/
def o17_988 : Panels.Entry := ⟨((155,-190,-70),(-202,-139,-70),(-14,-98,235)),1,4,16⟩
/-- Rotation entry 989 in the three-prime certificates modulo 17. -/
def o17_989 : Panels.Entry := ⟨((181,110,-142),(-58,-155,-194),(170,-170,85)),4,2,9⟩
/-- Rotation entry 990 in the three-prime certificates modulo 17. -/
def o17_990 : Panels.Entry := ⟨((15,-180,180),(-252,-36,-15),(36,-177,-180)),0,1,7⟩
/-- Rotation entry 991 in the three-prime certificates modulo 17. -/
def o17_991 : Panels.Entry := ⟨((-15,-36,252),(-180,180,15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 992 in the three-prime certificates modulo 17. -/
def o17_992 : Panels.Entry := ⟨((187,-134,110),(-34,-187,-170),(-170,-110,155)),2,1,18⟩
/-- Rotation entry 993 in the three-prime certificates modulo 17. -/
def o17_993 : Panels.Entry := ⟨((155,170,-110),(-58,170,181),(194,-85,142)),2,2,2⟩
/-- Rotation entry 994 in the three-prime certificates modulo 17. -/
def o17_994 : Panels.Entry := ⟨((187,-170,-34),(166,190,-37),(50,5,250)),2,2,6⟩
/-- Rotation entry 995 in the three-prime certificates modulo 17. -/
def o17_995 : Panels.Entry := ⟨((-5,-230,110),(-250,26,43),(50,107,226)),2,5,5⟩
/-- Rotation entry 996 in the three-prime certificates modulo 17. -/
def o17_996 : Panels.Entry := ⟨((245,-50,50),(70,146,-197),(-10,-203,-154)),3,5,7⟩
/-- Rotation entry 997 in the three-prime certificates modulo 17. -/
def o17_997 : Panels.Entry := ⟨((155,202,-14),(70,-70,-235),(190,-139,98)),4,5,13⟩
/-- Rotation entry 998 in the three-prime certificates modulo 17. -/
def o17_998 : Panels.Entry := ⟨((197,146,-70),(154,-203,10),(50,50,245)),1,1,11⟩
/-- Rotation entry 999 in the three-prime certificates modulo 17. -/
def o17_999 : Panels.Entry := ⟨((-85,170,170),(142,181,-110),(194,-58,155)),1,1,13⟩
/-- Rotation entry 1000 in the three-prime certificates modulo 17. -/
def o17_1000 : Panels.Entry := ⟨((229,22,110),(22,-254,5),(110,5,-230)),2,1,15⟩
/-- Rotation entry 1001 in the three-prime certificates modulo 17. -/
def o17_1001 : Panels.Entry := ⟨((187,-170,34),(170,170,-85),(-34,-85,-238)),1,3,0⟩
/-- Rotation entry 1002 in the three-prime certificates modulo 17. -/
def o17_1002 : Panels.Entry := ⟨((-85,-238,-34),(-170,34,187),(170,-85,170)),1,5,0⟩
/-- Rotation entry 1003 in the three-prime certificates modulo 17. -/
def o17_1003 : Panels.Entry := ⟨((135,-120,180),(12,216,135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 1004 in the three-prime certificates modulo 17. -/
def o17_1004 : Panels.Entry := ⟨((-15,-180,180),(-252,-15,-36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 1005 in the three-prime certificates modulo 17. -/
def o17_1005 : Panels.Entry := ⟨((-135,-120,180),(-12,216,135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 1006 in the three-prime certificates modulo 17. -/
def o17_1006 : Panels.Entry := ⟨((15,-36,252),(180,180,15),(180,-177,-36)),0,5,11⟩
/-- Rotation entry 1007 in the three-prime certificates modulo 17. -/
def o17_1007 : Panels.Entry := ⟨((229,-110,22),(110,230,5),(-22,5,254)),1,2,14⟩
/-- Rotation entry 1008 in the three-prime certificates modulo 17. -/
def o17_1008 : Panels.Entry := ⟨((59,-238,70),(-238,-34,85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 1009 in the three-prime certificates modulo 17. -/
def o17_1009 : Panels.Entry := ⟨((139,-202,70),(98,-14,-235),(-190,-155,-70)),3,4,5⟩
/-- Rotation entry 1010 in the three-prime certificates modulo 17. -/
def o17_1010 : Panels.Entry := ⟨((139,98,190),(202,14,-155),(70,-235,70)),3,4,9⟩
/-- Rotation entry 1011 in the three-prime certificates modulo 17. -/
def o17_1011 : Panels.Entry := ⟨((187,170,-34),(-134,110,-187),(110,-155,-170)),4,2,4⟩
/-- Rotation entry 1012 in the three-prime certificates modulo 17. -/
def o17_1012 : Panels.Entry := ⟨((155,-194,58),(-170,-85,170),(-110,-142,-181)),4,5,7⟩
/-- Rotation entry 1013 in the three-prime certificates modulo 17. -/
def o17_1013 : Panels.Entry := ⟨((-37,-250,34),(-190,5,-170),(166,-50,-187)),2,2,4⟩
/-- Rotation entry 1014 in the three-prime certificates modulo 17. -/
def o17_1014 : Panels.Entry := ⟨((225,0,120),(-96,-153,180),(-72,204,135)),0,1,2⟩
/-- Rotation entry 1015 in the three-prime certificates modulo 17. -/
def o17_1015 : Panels.Entry := ⟨((153,204,0),(180,-135,-120),(96,-72,225)),0,1,6⟩
/-- Rotation entry 1016 in the three-prime certificates modulo 17. -/
def o17_1016 : Panels.Entry := ⟨((245,-10,-70),(-34,-238,-85),(-62,91,-230)),1,4,12⟩
/-- Rotation entry 1017 in the three-prime certificates modulo 17. -/
def o17_1017 : Panels.Entry := ⟨((5,190,170),(230,70,-85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 1018 in the three-prime certificates modulo 17. -/
def o17_1018 : Panels.Entry := ⟨((155,-190,70),(14,98,235),(202,139,-70)),2,4,15⟩
/-- Rotation entry 1019 in the three-prime certificates modulo 17. -/
def o17_1019 : Panels.Entry := ⟨((225,-72,-96),(120,135,180),(0,-204,153)),0,5,13⟩
/-- Rotation entry 1020 in the three-prime certificates modulo 17. -/
def o17_1020 : Panels.Entry := ⟨((85,-70,230),(170,190,-5),(170,-155,-110)),4,0,18⟩
/-- Rotation entry 1021 in the three-prime certificates modulo 17. -/
def o17_1021 : Panels.Entry := ⟨((225,-120,0),(96,180,153),(-72,-135,204)),0,2,4⟩
/-- Rotation entry 1022 in the three-prime certificates modulo 17. -/
def o17_1022 : Panels.Entry := ⟨((-203,-50,146),(-10,245,70),(154,-50,197)),2,2,11⟩
/-- Rotation entry 1023 in the three-prime certificates modulo 17. -/
def o17_1023 : Panels.Entry := ⟨((-85,-170,170),(-70,190,155),(230,-5,110)),3,0,16⟩
/-- Rotation entry 1024 in the three-prime certificates modulo 17. -/
def o17_1024 : Panels.Entry := ⟨((135,72,-204),(-180,-96,-153),(120,-225,0)),0,5,1⟩
/-- Rotation entry 1025 in the three-prime certificates modulo 17. -/
def o17_1025 : Panels.Entry := ⟨((-139,-202,70),(-98,-14,-235),(190,-155,-70)),2,1,8⟩
/-- Rotation entry 1026 in the three-prime certificates modulo 17. -/
def o17_1026 : Panels.Entry := ⟨((203,-10,154),(-146,70,197),(-50,-245,50)),2,2,10⟩
/-- Rotation entry 1027 in the three-prime certificates modulo 17. -/
def o17_1027 : Panels.Entry := ⟨((203,-50,146),(10,245,70),(-154,-50,197)),3,3,14⟩
/-- Rotation entry 1028 in the three-prime certificates modulo 17. -/
def o17_1028 : Panels.Entry := ⟨((-5,-190,170),(-226,82,85),(-118,-149,-170)),4,1,4⟩
/-- Rotation entry 1029 in the three-prime certificates modulo 17. -/
def o17_1029 : Panels.Entry := ⟨((-5,-110,230),(-190,155,70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 1030 in the three-prime certificates modulo 17. -/
def o17_1030 : Panels.Entry := ⟨((85,-170,170),(70,190,155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 1031 in the three-prime certificates modulo 17. -/
def o17_1031 : Panels.Entry := ⟨((-5,-250,50),(190,-37,-166),(170,34,187)),4,5,14⟩
/-- Rotation entry 1032 in the three-prime certificates modulo 17. -/
def o17_1032 : Panels.Entry := ⟨((15,-180,-180),(-252,15,-36),(-36,-180,177)),0,2,8⟩
/-- Rotation entry 1033 in the three-prime certificates modulo 17. -/
def o17_1033 : Panels.Entry := ⟨((155,190,70),(-190,106,133),(70,-133,206)),4,5,9⟩
/-- Rotation entry 1034 in the three-prime certificates modulo 17. -/
def o17_1034 : Panels.Entry := ⟨((235,70,70),(70,10,-245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 1035 in the three-prime certificates modulo 17. -/
def o17_1035 : Panels.Entry := ⟨((5,-50,250),(50,-245,-50),(250,50,5)),4,0,16⟩
/-- Rotation entry 1036 in the three-prime certificates modulo 17. -/
def o17_1036 : Panels.Entry := ⟨((43,110,226),(26,-230,107),(250,5,-50)),3,3,13⟩
/-- Rotation entry 1037 in the three-prime certificates modulo 17. -/
def o17_1037 : Panels.Entry := ⟨((-135,-72,204),(-180,-96,-153),(120,-225,0)),0,5,1⟩
/-- Rotation entry 1038 in the three-prime certificates modulo 17. -/
def o17_1038 : Panels.Entry := ⟨((245,-70,10),(-62,-230,-91),(-34,-85,238)),2,2,16⟩
/-- Rotation entry 1039 in the three-prime certificates modulo 17. -/
def o17_1039 : Panels.Entry := ⟨((37,-190,166),(-34,-170,-187),(-250,-5,50)),3,2,13⟩
/-- Rotation entry 1040 in the three-prime certificates modulo 17. -/
def o17_1040 : Panels.Entry := ⟨((-187,-34,-170),(34,238,-85),(-170,85,170)),2,4,0⟩
/-- Rotation entry 1041 in the three-prime certificates modulo 17. -/
def o17_1041 : Panels.Entry := ⟨((-187,-170,-34),(34,-85,238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 1042 in the three-prime certificates modulo 17. -/
def o17_1042 : Panels.Entry := ⟨((-85,170,170),(230,5,110),(-70,-190,155)),1,0,10⟩
/-- Rotation entry 1043 in the three-prime certificates modulo 17. -/
def o17_1043 : Panels.Entry := ⟨((-85,170,170),(230,110,5),(-70,155,-190)),1,0,13⟩
/-- Rotation entry 1044 in the three-prime certificates modulo 17. -/
def o17_1044 : Panels.Entry := ⟨((-155,70,190),(170,-85,170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 1045 in the three-prime certificates modulo 17. -/
def o17_1045 : Panels.Entry := ⟨((-155,190,70),(170,170,-85),(-110,-5,-230)),1,0,16⟩
/-- Rotation entry 1046 in the three-prime certificates modulo 17. -/
def o17_1046 : Panels.Entry := ⟨((-155,110,170),(190,5,170),(70,230,-85)),4,0,1⟩
/-- Rotation entry 1047 in the three-prime certificates modulo 17. -/
def o17_1047 : Panels.Entry := ⟨((-155,170,110),(190,170,5),(70,-85,230)),4,0,2⟩
/-- Rotation entry 1048 in the three-prime certificates modulo 17. -/
def o17_1048 : Panels.Entry := ⟨((-135,-180,120),(-72,-96,-225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 1049 in the three-prime certificates modulo 17. -/
def o17_1049 : Panels.Entry := ⟨((-135,120,-180),(-72,-225,-96),(-204,0,153)),0,2,12⟩
/-- Rotation entry 1050 in the three-prime certificates modulo 17. -/
def o17_1050 : Panels.Entry := ⟨((-225,-120,0),(72,-135,204),(-96,180,153)),0,3,1⟩
/-- Rotation entry 1051 in the three-prime certificates modulo 17. -/
def o17_1051 : Panels.Entry := ⟨((-135,-120,180),(204,0,153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 1052 in the three-prime certificates modulo 17. -/
def o17_1052 : Panels.Entry := ⟨((-225,0,-120),(72,204,-135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 1053 in the three-prime certificates modulo 17. -/
def o17_1053 : Panels.Entry := ⟨((-135,180,-120),(204,153,0),(-72,96,225)),0,4,10⟩
/-- Rotation entry 1054 in the three-prime certificates modulo 17. -/
def o17_1054 : Panels.Entry := ⟨((-225,-96,72),(0,-153,-204),(-120,180,-135)),0,5,16⟩
/-- Rotation entry 1055 in the three-prime certificates modulo 17. -/
def o17_1055 : Panels.Entry := ⟨((-135,216,12),(180,120,-135),(120,63,216)),0,6,5⟩
/-- Rotation entry 1056 in the three-prime certificates modulo 17. -/
def o17_1056 : Panels.Entry := ⟨((-225,72,-96),(0,-204,-153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 1057 in the three-prime certificates modulo 17. -/
def o17_1057 : Panels.Entry := ⟨((-91,62,230),(238,34,85),(-10,245,-70)),1,1,12⟩
/-- Rotation entry 1058 in the three-prime certificates modulo 17. -/
def o17_1058 : Panels.Entry := ⟨((-91,230,62),(238,85,34),(-10,-70,245)),1,2,15⟩
/-- Rotation entry 1059 in the three-prime certificates modulo 17. -/
def o17_1059 : Panels.Entry := ⟨((-235,-70,70),(98,-190,139),(-14,-155,-202)),2,2,7⟩
/-- Rotation entry 1060 in the three-prime certificates modulo 17. -/
def o17_1060 : Panels.Entry := ⟨((-139,-70,202),(98,-235,-14),(-190,-70,-155)),2,3,5⟩
/-- Rotation entry 1061 in the three-prime certificates modulo 17. -/
def o17_1061 : Panels.Entry := ⟨((-187,50,166),(170,5,190),(-34,-250,37)),2,3,18⟩
/-- Rotation entry 1062 in the three-prime certificates modulo 17. -/
def o17_1062 : Panels.Entry := ⟨((-245,34,62),(-10,-238,91),(-70,-85,-230)),2,5,2⟩
/-- Rotation entry 1063 in the three-prime certificates modulo 17. -/
def o17_1063 : Panels.Entry := ⟨((-155,58,194),(110,-181,142),(-170,-170,-85)),2,5,8⟩
/-- Rotation entry 1064 in the three-prime certificates modulo 17. -/
def o17_1064 : Panels.Entry := ⟨((-245,-50,50),(70,-197,146),(-10,-154,-203)),2,6,6⟩
/-- Rotation entry 1065 in the three-prime certificates modulo 17. -/
def o17_1065 : Panels.Entry := ⟨((-235,70,-70),(98,139,-190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 1066 in the three-prime certificates modulo 17. -/
def o17_1066 : Panels.Entry := ⟨((-139,202,-70),(98,-14,-235),(-190,-155,-70)),3,4,5⟩
/-- Rotation entry 1067 in the three-prime certificates modulo 17. -/
def o17_1067 : Panels.Entry := ⟨((-187,166,50),(170,190,5),(-34,37,-250)),3,4,17⟩
/-- Rotation entry 1068 in the three-prime certificates modulo 17. -/
def o17_1068 : Panels.Entry := ⟨((-245,50,-50),(70,146,-197),(-10,-203,-154)),3,5,7⟩
/-- Rotation entry 1069 in the three-prime certificates modulo 17. -/
def o17_1069 : Panels.Entry := ⟨((-245,62,34),(-10,91,-238),(-70,-230,-85)),3,6,1⟩
/-- Rotation entry 1070 in the three-prime certificates modulo 17. -/
def o17_1070 : Panels.Entry := ⟨((-155,194,58),(110,142,-181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 1071 in the three-prime certificates modulo 17. -/
def o17_1071 : Panels.Entry := ⟨((-187,34,-170),(-50,-250,5),(-166,37,190)),4,1,8⟩
/-- Rotation entry 1072 in the three-prime certificates modulo 17. -/
def o17_1072 : Panels.Entry := ⟨((-187,-170,34),(-50,5,-250),(-166,190,37)),4,2,8⟩
/-- Rotation entry 1073 in the three-prime certificates modulo 17. -/
def o17_1073 : Panels.Entry := ⟨((-91,10,238),(62,-245,34),(-230,-70,-85)),4,3,4⟩
/-- Rotation entry 1074 in the three-prime certificates modulo 17. -/
def o17_1074 : Panels.Entry := ⟨((-107,230,26),(226,110,-43),(-50,5,-250)),4,3,8⟩
/-- Rotation entry 1075 in the three-prime certificates modulo 17. -/
def o17_1075 : Panels.Entry := ⟨((-91,238,10),(62,34,-245),(-230,-85,-70)),4,4,3⟩
/-- Rotation entry 1076 in the three-prime certificates modulo 17. -/
def o17_1076 : Panels.Entry := ⟨((-107,26,230),(226,-43,110),(-50,-250,5)),4,4,8⟩
/-- Rotation entry 1077 in the three-prime certificates modulo 17. -/
def o17_1077 : Panels.Entry := ⟨((-85,170,170),(-34,-187,170),(238,34,85)),1,1,0⟩
/-- Rotation entry 1078 in the three-prime certificates modulo 17. -/
def o17_1078 : Panels.Entry := ⟨((-85,170,170),(-34,170,-187),(238,85,34)),1,2,0⟩
/-- Rotation entry 1079 in the three-prime certificates modulo 17. -/
def o17_1079 : Panels.Entry := ⟨((-85,-34,238),(-170,-170,-85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 1080 in the three-prime certificates modulo 17. -/
def o17_1080 : Panels.Entry := ⟨((-85,238,-34),(-170,-85,-170),(-170,-34,187)),3,6,0⟩
/-- Rotation entry 1081 in the three-prime certificates modulo 17. -/
def o17_1081 : Panels.Entry := ⟨((-225,0,120),(120,0,225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 1082 in the three-prime certificates modulo 17. -/
def o17_1082 : Panels.Entry := ⟨((-225,120,0),(120,225,0),(0,0,-255)),0,0,4⟩
/-- Rotation entry 1083 in the three-prime certificates modulo 17. -/
def o17_1083 : Panels.Entry := ⟨((15,180,180),(180,-135,120),(-180,-120,135)),0,0,5⟩
/-- Rotation entry 1084 in the three-prime certificates modulo 17. -/
def o17_1084 : Panels.Entry := ⟨((-135,180,120),(120,180,-135),(180,15,180)),0,0,9⟩
/-- Rotation entry 1085 in the three-prime certificates modulo 17. -/
def o17_1085 : Panels.Entry := ⟨((-135,120,180),(120,-135,180),(180,180,15)),0,0,11⟩
/-- Rotation entry 1086 in the three-prime certificates modulo 17. -/
def o17_1086 : Panels.Entry := ⟨((-245,10,70),(10,-245,70),(70,70,235)),1,0,12⟩
/-- Rotation entry 1087 in the three-prime certificates modulo 17. -/
def o17_1087 : Panels.Entry := ⟨((-245,70,10),(10,70,-245),(70,235,70)),1,0,15⟩
/-- Rotation entry 1088 in the three-prime certificates modulo 17. -/
def o17_1088 : Panels.Entry := ⟨((-5,190,170),(110,155,-170),(230,-70,85)),2,0,1⟩
/-- Rotation entry 1089 in the three-prime certificates modulo 17. -/
def o17_1089 : Panels.Entry := ⟨((-5,250,50),(250,-5,50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 1090 in the three-prime certificates modulo 17. -/
def o17_1090 : Panels.Entry := ⟨((85,70,230),(170,155,-110),(-170,190,5)),2,0,17⟩
/-- Rotation entry 1091 in the three-prime certificates modulo 17. -/
def o17_1091 : Panels.Entry := ⟨((-5,170,190),(110,-170,155),(230,85,-70)),3,0,2⟩
/-- Rotation entry 1092 in the three-prime certificates modulo 17. -/
def o17_1092 : Panels.Entry := ⟨((-5,50,250),(250,50,-5),(-50,245,-50)),3,0,15⟩
/-- Rotation entry 1093 in the three-prime certificates modulo 17. -/
def o17_1093 : Panels.Entry := ⟨((85,230,70),(170,-110,155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 1094 in the three-prime certificates modulo 17. -/
def o17_1094 : Panels.Entry := ⟨((5,250,-50),(50,-50,-245),(-250,-5,-50)),4,0,14⟩
/-- Rotation entry 1095 in the three-prime certificates modulo 17. -/
def o17_1095 : Panels.Entry := ⟨((5,-50,250),(50,-245,-50),(-250,-50,-5)),4,0,16⟩
/-- Rotation entry 1096 in the three-prime certificates modulo 17. -/
def o17_1096 : Panels.Entry := ⟨((-153,-204,0),(96,-72,225),(-180,135,120)),0,1,6⟩
/-- Rotation entry 1097 in the three-prime certificates modulo 17. -/
def o17_1097 : Panels.Entry := ⟨((-63,216,-120),(120,135,180),(-216,12,135)),0,1,13⟩
/-- Rotation entry 1098 in the three-prime certificates modulo 17. -/
def o17_1098 : Panels.Entry := ⟨((-153,0,-204),(96,225,-72),(-180,120,135)),0,2,7⟩
/-- Rotation entry 1099 in the three-prime certificates modulo 17. -/
def o17_1099 : Panels.Entry := ⟨((-63,-120,216),(120,180,135),(-216,135,12)),0,2,10⟩
/-- Rotation entry 1100 in the three-prime certificates modulo 17. -/
def o17_1100 : Panels.Entry := ⟨((-135,216,-12),(-180,-120,-135),(-120,-63,216)),0,5,6⟩
/-- Rotation entry 1101 in the three-prime certificates modulo 17. -/
def o17_1101 : Panels.Entry := ⟨((15,252,36),(-180,36,-177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 1102 in the three-prime certificates modulo 17. -/
def o17_1102 : Panels.Entry := ⟨((-135,-12,216),(-180,-135,-120),(-120,216,-63)),0,6,7⟩
/-- Rotation entry 1103 in the three-prime certificates modulo 17. -/
def o17_1103 : Panels.Entry := ⟨((15,36,252),(-180,-177,36),(-180,180,-15)),0,6,13⟩
/-- Rotation entry 1104 in the three-prime certificates modulo 17. -/
def o17_1104 : Panels.Entry := ⟨((-85,230,70),(34,85,-238),(238,70,59)),2,2,18⟩
/-- Rotation entry 1105 in the three-prime certificates modulo 17. -/
def o17_1105 : Panels.Entry := ⟨((-85,70,230),(34,-238,85),(238,59,70)),3,1,17⟩
/-- Rotation entry 1106 in the three-prime certificates modulo 17. -/
def o17_1106 : Panels.Entry := ⟨((-203,146,50),(-154,-197,-50),(-10,70,-245)),4,1,10⟩
/-- Rotation entry 1107 in the three-prime certificates modulo 17. -/
def o17_1107 : Panels.Entry := ⟨((-203,50,146),(-154,-50,-197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 1108 in the three-prime certificates modulo 17. -/
def o17_1108 : Panels.Entry := ⟨((-255,0,0),(0,-204,153),(0,-153,-204)),0,5,0⟩
/-- Rotation entry 1109 in the three-prime certificates modulo 17. -/
def o17_1109 : Panels.Entry := ⟨((-255,0,0),(0,153,-204),(0,-204,-153)),0,6,0⟩
/-- Rotation entry 1110 in the three-prime certificates modulo 17. -/
def o17_1110 : Panels.Entry := ⟨((-187,170,34),(-170,-170,-85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 1111 in the three-prime certificates modulo 17. -/
def o17_1111 : Panels.Entry := ⟨((-153,-180,-96),(0,120,-225),(-204,135,72)),0,3,17⟩
/-- Rotation entry 1112 in the three-prime certificates modulo 17. -/
def o17_1112 : Panels.Entry := ⟨((-153,180,-96),(204,135,-72),(0,-120,-225)),0,3,18⟩
/-- Rotation entry 1113 in the three-prime certificates modulo 17. -/
def o17_1113 : Panels.Entry := ⟨((-153,-96,180),(204,-72,135),(0,-225,-120)),0,4,17⟩
/-- Rotation entry 1114 in the three-prime certificates modulo 17. -/
def o17_1114 : Panels.Entry := ⟨((-153,-96,-180),(0,-225,120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 1115 in the three-prime certificates modulo 17. -/
def o17_1115 : Panels.Entry := ⟨((-235,-70,-70),(98,-190,-139),(14,155,-202)),1,3,8⟩
/-- Rotation entry 1116 in the three-prime certificates modulo 17. -/
def o17_1116 : Panels.Entry := ⟨((-235,-70,-70),(98,-139,-190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 1117 in the three-prime certificates modulo 17. -/
def o17_1117 : Panels.Entry := ⟨((-197,154,50),(-70,-10,-245),(146,203,-50)),2,1,7⟩
/-- Rotation entry 1118 in the three-prime certificates modulo 17. -/
def o17_1118 : Panels.Entry := ⟨((-187,170,34),(-50,-5,-250),(166,190,-37)),2,2,6⟩
/-- Rotation entry 1119 in the three-prime certificates modulo 17. -/
def o17_1119 : Panels.Entry := ⟨((-187,34,170),(-50,-250,-5),(166,-37,190)),3,1,7⟩
/-- Rotation entry 1120 in the three-prime certificates modulo 17. -/
def o17_1120 : Panels.Entry := ⟨((-197,50,154),(-70,-245,-10),(146,-50,203)),3,2,6⟩
/-- Rotation entry 1121 in the three-prime certificates modulo 17. -/
def o17_1121 : Panels.Entry := ⟨((-85,-230,70),(34,62,245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 1122 in the three-prime certificates modulo 17. -/
def o17_1122 : Panels.Entry := ⟨((-85,70,-230),(34,245,62),(-238,10,91)),4,2,18⟩
/-- Rotation entry 1123 in the three-prime certificates modulo 17. -/
def o17_1123 : Panels.Entry := ⟨((-5,190,-170),(110,155,170),(-230,70,85)),1,0,1⟩
/-- Rotation entry 1124 in the three-prime certificates modulo 17. -/
def o17_1124 : Panels.Entry := ⟨((-5,-170,190),(110,170,155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 1125 in the three-prime certificates modulo 17. -/
def o17_1125 : Panels.Entry := ⟨((-155,-170,110),(-194,85,-142),(-58,170,181)),2,2,2⟩
/-- Rotation entry 1126 in the three-prime certificates modulo 17. -/
def o17_1126 : Panels.Entry := ⟨((-155,110,-170),(-194,-142,85),(-58,181,170)),3,1,1⟩
/-- Rotation entry 1127 in the three-prime certificates modulo 17. -/
def o17_1127 : Panels.Entry := ⟨((-177,-36,-180),(180,15,-180),(36,-252,15)),0,1,10⟩
/-- Rotation entry 1128 in the three-prime certificates modulo 17. -/
def o17_1128 : Panels.Entry := ⟨((-177,-180,-36),(180,-180,15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 1129 in the three-prime certificates modulo 17. -/
def o17_1129 : Panels.Entry := ⟨((-139,-202,-70),(-98,-14,235),(-190,155,-70)),1,1,7⟩
/-- Rotation entry 1130 in the three-prime certificates modulo 17. -/
def o17_1130 : Panels.Entry := ⟨((-139,-70,-202),(-98,235,-14),(-190,-70,155)),1,2,6⟩
/-- Rotation entry 1131 in the three-prime certificates modulo 17. -/
def o17_1131 : Panels.Entry := ⟨((-85,-70,-230),(-34,245,-62),(-238,-10,91)),2,2,17⟩
/-- Rotation entry 1132 in the three-prime certificates modulo 17. -/
def o17_1132 : Panels.Entry := ⟨((-85,-230,-70),(-34,-62,245),(-238,91,-10)),3,1,18⟩
/-- Rotation entry 1133 in the three-prime certificates modulo 17. -/
def o17_1133 : Panels.Entry := ⟨((-85,170,-170),(238,34,-85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 1134 in the three-prime certificates modulo 17. -/
def o17_1134 : Panels.Entry := ⟨((-85,-170,170),(238,-85,34),(-34,-170,-187)),3,2,0⟩
/-- Rotation entry 1135 in the three-prime certificates modulo 17. -/
def o17_1135 : Panels.Entry := ⟨((-235,70,70),(-70,-245,10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 1136 in the three-prime certificates modulo 17. -/
def o17_1136 : Panels.Entry := ⟨((-133,70,-206),(190,155,-70),(106,-190,-133)),4,3,6⟩
/-- Rotation entry 1137 in the three-prime certificates modulo 17. -/
def o17_1137 : Panels.Entry := ⟨((15,180,180),(180,120,-135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 1138 in the three-prime certificates modulo 17. -/
def o17_1138 : Panels.Entry := ⟨((-187,50,-166),(-34,-250,-37),(170,5,-190)),1,2,17⟩
/-- Rotation entry 1139 in the three-prime certificates modulo 17. -/
def o17_1139 : Panels.Entry := ⟨((-187,-166,50),(-34,-37,-250),(170,-190,5)),1,1,18⟩
/-- Rotation entry 1140 in the three-prime certificates modulo 17. -/
def o17_1140 : Panels.Entry := ⟨((-187,34,170),(-170,-85,-170),(-34,238,-85)),3,1,0⟩
/-- Rotation entry 1141 in the three-prime certificates modulo 17. -/
def o17_1141 : Panels.Entry := ⟨((-231,-108,0),(0,0,255),(-108,231,0)),0,1,4⟩
/-- Rotation entry 1142 in the three-prime certificates modulo 17. -/
def o17_1142 : Panels.Entry := ⟨((-135,12,-216),(120,216,-63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 1143 in the three-prime certificates modulo 17. -/
def o17_1143 : Panels.Entry := ⟨((-255,0,0),(0,120,225),(0,225,-120)),0,0,18⟩
/-- Rotation entry 1144 in the three-prime certificates modulo 17. -/
def o17_1144 : Panels.Entry := ⟨((-231,0,-108),(0,255,0),(-108,0,231)),0,2,3⟩
/-- Rotation entry 1145 in the three-prime certificates modulo 17. -/
def o17_1145 : Panels.Entry := ⟨((-63,-120,216),(216,-135,-12),(-120,-180,-135)),0,2,10⟩
/-- Rotation entry 1146 in the three-prime certificates modulo 17. -/
def o17_1146 : Panels.Entry := ⟨((-135,-216,12),(120,-63,216),(-180,120,135)),0,5,7⟩
/-- Rotation entry 1147 in the three-prime certificates modulo 17. -/
def o17_1147 : Panels.Entry := ⟨((-255,0,0),(0,225,120),(0,-120,225)),0,0,17⟩
/-- Rotation entry 1148 in the three-prime certificates modulo 17. -/
def o17_1148 : Panels.Entry := ⟨((-5,-230,-110),(190,70,-155),(-170,85,-170)),1,0,6⟩
/-- Rotation entry 1149 in the three-prime certificates modulo 17. -/
def o17_1149 : Panels.Entry := ⟨((-5,-110,-230),(190,-155,70),(-170,-170,85)),1,0,7⟩
/-- Rotation entry 1150 in the three-prime certificates modulo 17. -/
def o17_1150 : Panels.Entry := ⟨((5,-110,-230),(170,-170,85),(-190,-155,70)),4,0,6⟩
/-- Rotation entry 1151 in the three-prime certificates modulo 17. -/
def o17_1151 : Panels.Entry := ⟨((5,-230,-110),(170,85,-170),(-190,70,-155)),4,0,7⟩
/-- Rotation entry 1152 in the three-prime certificates modulo 17. -/
def o17_1152 : Panels.Entry := ⟨((-177,-36,180),(-36,252,15),(-180,-15,-180)),0,1,9⟩
/-- Rotation entry 1153 in the three-prime certificates modulo 17. -/
def o17_1153 : Panels.Entry := ⟨((-177,180,-36),(-36,15,252),(-180,-180,-15)),0,2,11⟩
/-- Rotation entry 1154 in the three-prime certificates modulo 17. -/
def o17_1154 : Panels.Entry := ⟨((-43,26,-250),(226,-107,-50),(-110,-230,-5)),1,1,14⟩
/-- Rotation entry 1155 in the three-prime certificates modulo 17. -/
def o17_1155 : Panels.Entry := ⟨((-43,-250,26),(226,-50,-107),(-110,-5,-230)),1,2,16⟩
/-- Rotation entry 1156 in the three-prime certificates modulo 17. -/
def o17_1156 : Panels.Entry := ⟨((-235,98,14),(70,190,-155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 1157 in the three-prime certificates modulo 17. -/
def o17_1157 : Panels.Entry := ⟨((-235,14,98),(70,-155,190),(-70,-202,-139)),1,6,13⟩
/-- Rotation entry 1158 in the three-prime certificates modulo 17. -/
def o17_1158 : Panels.Entry := ⟨((-107,-50,-226),(230,5,-110),(-26,250,-43)),2,2,9⟩
/-- Rotation entry 1159 in the three-prime certificates modulo 17. -/
def o17_1159 : Panels.Entry := ⟨((-197,70,146),(50,245,-50),(-154,-10,-203)),2,3,10⟩
/-- Rotation entry 1160 in the three-prime certificates modulo 17. -/
def o17_1160 : Panels.Entry := ⟨((-245,34,62),(70,85,230),(10,238,-91)),2,5,2⟩
/-- Rotation entry 1161 in the three-prime certificates modulo 17. -/
def o17_1161 : Panels.Entry := ⟨((-245,70,-10),(50,197,154),(-50,-146,203)),2,6,16⟩
/-- Rotation entry 1162 in the three-prime certificates modulo 17. -/
def o17_1162 : Panels.Entry := ⟨((-107,-226,-50),(230,-110,5),(-26,-43,250)),3,1,11⟩
/-- Rotation entry 1163 in the three-prime certificates modulo 17. -/
def o17_1163 : Panels.Entry := ⟨((-197,146,70),(50,-50,245),(-154,-203,-10)),3,4,13⟩
/-- Rotation entry 1164 in the three-prime certificates modulo 17. -/
def o17_1164 : Panels.Entry := ⟨((-245,-10,70),(50,154,197),(-50,203,-146)),3,5,14⟩
/-- Rotation entry 1165 in the three-prime certificates modulo 17. -/
def o17_1165 : Panels.Entry := ⟨((-245,62,34),(70,230,85),(10,-91,238)),3,6,1⟩
/-- Rotation entry 1166 in the three-prime certificates modulo 17. -/
def o17_1166 : Panels.Entry := ⟨((-85,-170,-170),(82,-190,149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 1167 in the three-prime certificates modulo 17. -/
def o17_1167 : Panels.Entry := ⟨((-85,-170,-170),(82,149,-190),(-226,118,-5)),4,4,15⟩
/-- Rotation entry 1168 in the three-prime certificates modulo 17. -/
def o17_1168 : Panels.Entry := ⟨((-85,-238,34),(170,-34,187),(-170,85,170)),2,6,0⟩
/-- Rotation entry 1169 in the three-prime certificates modulo 17. -/
def o17_1169 : Panels.Entry := ⟨((-85,34,-238),(170,187,-34),(-170,170,85)),3,5,0⟩
/-- Rotation entry 1170 in the three-prime certificates modulo 17. -/
def o17_1170 : Panels.Entry := ⟨((-85,170,-170),(70,190,155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 1171 in the three-prime certificates modulo 17. -/
def o17_1171 : Panels.Entry := ⟨((-155,190,-70),(-110,-5,230),(-170,-170,-85)),2,0,15⟩
/-- Rotation entry 1172 in the three-prime certificates modulo 17. -/
def o17_1172 : Panels.Entry := ⟨((-85,-170,170),(70,155,190),(-230,110,-5)),3,0,11⟩
/-- Rotation entry 1173 in the three-prime certificates modulo 17. -/
def o17_1173 : Panels.Entry := ⟨((-155,-70,190),(-110,230,-5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 1174 in the three-prime certificates modulo 17. -/
def o17_1174 : Panels.Entry := ⟨((-225,-72,-96),(0,204,-153),(120,-135,-180)),0,5,12⟩
/-- Rotation entry 1175 in the three-prime certificates modulo 17. -/
def o17_1175 : Panels.Entry := ⟨((-225,-96,-72),(0,-153,204),(120,-180,-135)),0,6,15⟩
/-- Rotation entry 1176 in the three-prime certificates modulo 17. -/
def o17_1176 : Panels.Entry := ⟨((-91,-238,-10),(230,-85,-70),(62,-34,245)),1,1,2⟩
/-- Rotation entry 1177 in the three-prime certificates modulo 17. -/
def o17_1177 : Panels.Entry := ⟨((-91,-10,-238),(230,-70,-85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 1178 in the three-prime certificates modulo 17. -/
def o17_1178 : Panels.Entry := ⟨((-245,70,-10),(-34,-85,238),(62,230,91)),2,2,16⟩
/-- Rotation entry 1179 in the three-prime certificates modulo 17. -/
def o17_1179 : Panels.Entry := ⟨((5,-190,-170),(-50,166,-187),(-250,-37,34)),2,5,1⟩
/-- Rotation entry 1180 in the three-prime certificates modulo 17. -/
def o17_1180 : Panels.Entry := ⟨((-245,-10,70),(-34,238,-85),(62,91,230)),3,1,14⟩
/-- Rotation entry 1181 in the three-prime certificates modulo 17. -/
def o17_1181 : Panels.Entry := ⟨((5,-170,-190),(-50,-187,166),(-250,34,-37)),3,6,2⟩
/-- Rotation entry 1182 in the three-prime certificates modulo 17. -/
def o17_1182 : Panels.Entry := ⟨((-139,98,-190),(70,235,70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 1183 in the three-prime certificates modulo 17. -/
def o17_1183 : Panels.Entry := ⟨((-139,-190,98),(70,70,235),(202,-155,-14)),1,2,12⟩
/-- Rotation entry 1184 in the three-prime certificates modulo 17. -/
def o17_1184 : Panels.Entry := ⟨((-5,110,-230),(50,226,107),(-250,43,26)),3,6,5⟩
/-- Rotation entry 1185 in the three-prime certificates modulo 17. -/
def o17_1185 : Panels.Entry := ⟨((-5,-230,110),(50,107,226),(-250,26,43)),2,5,5⟩
/-- Rotation entry 1186 in the three-prime certificates modulo 17. -/
def o17_1186 : Panels.Entry := ⟨((-153,-204,0),(-204,153,0),(0,0,255)),0,1,0⟩
/-- Rotation entry 1187 in the three-prime certificates modulo 17. -/
def o17_1187 : Panels.Entry := ⟨((-153,0,-204),(-204,0,153),(0,255,0)),0,2,0⟩
/-- Rotation entry 1188 in the three-prime certificates modulo 17. -/
def o17_1188 : Panels.Entry := ⟨((-135,120,-180),(216,63,-120),(12,216,135)),0,1,12⟩
/-- Rotation entry 1189 in the three-prime certificates modulo 17. -/
def o17_1189 : Panels.Entry := ⟨((-135,-120,-180),(12,-216,135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 1190 in the three-prime certificates modulo 17. -/
def o17_1190 : Panels.Entry := ⟨((-229,110,-22),(110,230,5),(-22,5,254)),1,2,14⟩
/-- Rotation entry 1191 in the three-prime certificates modulo 17. -/
def o17_1191 : Panels.Entry := ⟨((-133,-206,-70),(-190,70,155),(-106,133,-190)),3,4,8⟩
/-- Rotation entry 1192 in the three-prime certificates modulo 17. -/
def o17_1192 : Panels.Entry := ⟨((-43,-26,-250),(-110,230,-5),(-226,-107,50)),3,4,12⟩
/-- Rotation entry 1193 in the three-prime certificates modulo 17. -/
def o17_1193 : Panels.Entry := ⟨((-5,-22,-254),(230,-110,5),(110,229,-22)),3,6,11⟩
/-- Rotation entry 1194 in the three-prime certificates modulo 17. -/
def o17_1194 : Panels.Entry := ⟨((-155,-202,-14),(70,-70,235),(190,-139,-98)),3,6,14⟩
/-- Rotation entry 1195 in the three-prime certificates modulo 17. -/
def o17_1195 : Panels.Entry := ⟨((5,170,-190),(226,85,82),(-118,170,149)),1,3,2⟩
/-- Rotation entry 1196 in the three-prime certificates modulo 17. -/
def o17_1196 : Panels.Entry := ⟨((91,-230,-62),(-10,-70,245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 1197 in the three-prime certificates modulo 17. -/
def o17_1197 : Panels.Entry := ⟨((85,170,-170),(238,-85,34),(-34,-170,-187)),3,2,0⟩
/-- Rotation entry 1198 in the three-prime certificates modulo 17. -/
def o17_1198 : Panels.Entry := ⟨((-135,-180,120),(216,-120,63),(12,135,216)),0,2,15⟩
/-- Rotation entry 1199 in the three-prime certificates modulo 17. -/
def o17_1199 : Panels.Entry := ⟨((-135,-180,-120),(12,135,-216),(216,-120,-63)),0,3,16⟩
/-- Rotation entry 1200 in the three-prime certificates modulo 17. -/
def o17_1200 : Panels.Entry := ⟨((-229,-22,110),(110,5,230),(-22,254,5)),1,1,16⟩
/-- Rotation entry 1201 in the three-prime certificates modulo 17. -/
def o17_1201 : Panels.Entry := ⟨((-133,-70,-206),(-190,155,70),(-106,-190,133)),2,3,8⟩
/-- Rotation entry 1202 in the three-prime certificates modulo 17. -/
def o17_1202 : Panels.Entry := ⟨((-43,-250,-26),(-110,-5,230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 1203 in the three-prime certificates modulo 17. -/
def o17_1203 : Panels.Entry := ⟨((-5,-254,-22),(230,5,-110),(110,-22,229)),2,5,9⟩
/-- Rotation entry 1204 in the three-prime certificates modulo 17. -/
def o17_1204 : Panels.Entry := ⟨((-155,-14,-202),(70,235,-70),(190,-98,-139)),2,5,16⟩
/-- Rotation entry 1205 in the three-prime certificates modulo 17. -/
def o17_1205 : Panels.Entry := ⟨((5,-190,170),(226,82,85),(-118,149,170)),1,4,1⟩
/-- Rotation entry 1206 in the three-prime certificates modulo 17. -/
def o17_1206 : Panels.Entry := ⟨((91,-62,-230),(-10,245,-70),(-238,-34,-85)),1,1,12⟩
/-- Rotation entry 1207 in the three-prime certificates modulo 17. -/
def o17_1207 : Panels.Entry := ⟨((85,-170,170),(238,34,-85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 1208 in the three-prime certificates modulo 17. -/
def o17_1208 : Panels.Entry := ⟨((-155,-170,-110),(70,85,-230),(-190,170,5)),1,0,3⟩
/-- Rotation entry 1209 in the three-prime certificates modulo 17. -/
def o17_1209 : Panels.Entry := ⟨((-155,-110,-170),(70,-230,85),(-190,5,170)),1,0,4⟩
/-- Rotation entry 1210 in the three-prime certificates modulo 17. -/
def o17_1210 : Panels.Entry := ⟨((-245,50,50),(50,-5,250),(50,250,-5)),4,0,8⟩
/-- Rotation entry 1211 in the three-prime certificates modulo 17. -/
def o17_1211 : Panels.Entry := ⟨((-85,70,-230),(170,-155,-110),(-170,-190,5)),4,0,18⟩
/-- Rotation entry 1212 in the three-prime certificates modulo 17. -/
def o17_1212 : Panels.Entry := ⟨((-63,-120,-216),(-120,-180,135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 1213 in the three-prime certificates modulo 17. -/
def o17_1213 : Panels.Entry := ⟨((-255,0,0),(0,-39,252),(0,-252,-39)),0,6,18⟩
/-- Rotation entry 1214 in the three-prime certificates modulo 17. -/
def o17_1214 : Panels.Entry := ⟨((-181,-142,110),(58,-194,-155),(-170,85,-170)),1,4,14⟩
/-- Rotation entry 1215 in the three-prime certificates modulo 17. -/
def o17_1215 : Panels.Entry := ⟨((-37,250,34),(166,50,-187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 1216 in the three-prime certificates modulo 17. -/
def o17_1216 : Panels.Entry := ⟨((-155,-70,-190),(202,-70,-139),(14,235,-98)),4,2,11⟩
/-- Rotation entry 1217 in the three-prime certificates modulo 17. -/
def o17_1217 : Panels.Entry := ⟨((-15,180,-180),(252,-15,-36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 1218 in the three-prime certificates modulo 17. -/
def o17_1218 : Panels.Entry := ⟨((-155,-14,202),(-70,-235,-70),(-190,98,-139)),1,6,15⟩
/-- Rotation entry 1219 in the three-prime certificates modulo 17. -/
def o17_1219 : Panels.Entry := ⟨((-187,110,-134),(34,-170,-187),(170,155,-110)),2,3,17⟩
/-- Rotation entry 1220 in the three-prime certificates modulo 17. -/
def o17_1220 : Panels.Entry := ⟨((-155,-110,170),(58,181,170),(-194,142,-85)),2,4,4⟩
/-- Rotation entry 1221 in the three-prime certificates modulo 17. -/
def o17_1221 : Panels.Entry := ⟨((-187,-34,-170),(-166,-37,190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 1222 in the three-prime certificates modulo 17. -/
def o17_1222 : Panels.Entry := ⟨((5,110,-230),(250,43,26),(-50,226,107)),2,6,8⟩
/-- Rotation entry 1223 in the three-prime certificates modulo 17. -/
def o17_1223 : Panels.Entry := ⟨((-245,50,-50),(-70,-197,146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 1224 in the three-prime certificates modulo 17. -/
def o17_1224 : Panels.Entry := ⟨((5,190,-170),(250,-37,-34),(50,166,187)),4,6,4⟩
/-- Rotation entry 1225 in the three-prime certificates modulo 17. -/
def o17_1225 : Panels.Entry := ⟨((-229,110,22),(-22,5,-254),(-110,-230,5)),2,3,13⟩
/-- Rotation entry 1226 in the three-prime certificates modulo 17. -/
def o17_1226 : Panels.Entry := ⟨((85,170,170),(-142,-110,181),(-194,155,-58)),4,3,15⟩
/-- Rotation entry 1227 in the three-prime certificates modulo 17. -/
def o17_1227 : Panels.Entry := ⟨((-197,-70,146),(-154,10,-203),(-50,245,50)),4,3,16⟩
/-- Rotation entry 1228 in the three-prime certificates modulo 17. -/
def o17_1228 : Panels.Entry := ⟨((-187,34,-170),(-170,-85,170),(34,-238,-85)),4,1,0⟩
/-- Rotation entry 1229 in the three-prime certificates modulo 17. -/
def o17_1229 : Panels.Entry := ⟨((85,-34,-238),(170,187,34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 1230 in the three-prime certificates modulo 17. -/
def o17_1230 : Panels.Entry := ⟨((15,180,-180),(252,-36,-15),(-36,-177,-180)),0,4,6⟩
/-- Rotation entry 1231 in the three-prime certificates modulo 17. -/
def o17_1231 : Panels.Entry := ⟨((-187,-34,170),(134,-187,110),(-110,-170,-155)),1,4,2⟩
/-- Rotation entry 1232 in the three-prime certificates modulo 17. -/
def o17_1232 : Panels.Entry := ⟨((-155,58,-194),(170,170,-85),(110,-181,-142)),1,6,7⟩
/-- Rotation entry 1233 in the three-prime certificates modulo 17. -/
def o17_1233 : Panels.Entry := ⟨((-59,70,-238),(238,85,-34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 1234 in the three-prime certificates modulo 17. -/
def o17_1234 : Panels.Entry := ⟨((-139,190,98),(-202,-155,14),(-70,70,-235)),3,2,14⟩
/-- Rotation entry 1235 in the three-prime certificates modulo 17. -/
def o17_1235 : Panels.Entry := ⟨((-149,-190,-82),(-118,-5,226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 1236 in the three-prime certificates modulo 17. -/
def o17_1236 : Panels.Entry := ⟨((-229,22,-110),(-110,5,230),(22,254,5)),4,4,9⟩
/-- Rotation entry 1237 in the three-prime certificates modulo 17. -/
def o17_1237 : Panels.Entry := ⟨((37,34,-250),(190,-170,5),(-166,-187,-50)),2,4,2⟩
/-- Rotation entry 1238 in the three-prime certificates modulo 17. -/
def o17_1238 : Panels.Entry := ⟨((-5,170,190),(-230,-85,70),(-110,170,-155)),3,0,2⟩
/-- Rotation entry 1239 in the three-prime certificates modulo 17. -/
def o17_1239 : Panels.Entry := ⟨((-153,0,204),(-180,-120,-135),(-96,225,-72)),0,3,6⟩
/-- Rotation entry 1240 in the three-prime certificates modulo 17. -/
def o17_1240 : Panels.Entry := ⟨((-85,230,-70),(-170,-5,190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 1241 in the three-prime certificates modulo 17. -/
def o17_1241 : Panels.Entry := ⟨((-225,0,-120),(-96,153,180),(72,204,-135)),0,4,2⟩
/-- Rotation entry 1242 in the three-prime certificates modulo 17. -/
def o17_1242 : Panels.Entry := ⟨((-225,120,0),(96,180,-153),(72,135,204)),0,3,4⟩
/-- Rotation entry 1243 in the three-prime certificates modulo 17. -/
def o17_1243 : Panels.Entry := ⟨((-245,-70,-10),(34,-85,-238),(62,-230,91)),4,2,10⟩
/-- Rotation entry 1244 in the three-prime certificates modulo 17. -/
def o17_1244 : Panels.Entry := ⟨((-155,70,-190),(-14,235,98),(-202,-70,139)),2,2,13⟩
/-- Rotation entry 1245 in the three-prime certificates modulo 17. -/
def o17_1245 : Panels.Entry := ⟨((-135,-204,72),(180,-153,-96),(-120,0,-225)),0,6,3⟩
/-- Rotation entry 1246 in the three-prime certificates modulo 17. -/
def o17_1246 : Panels.Entry := ⟨((5,170,-190),(226,85,82),(118,-170,-149)),1,3,2⟩
/-- Rotation entry 1247 in the three-prime certificates modulo 17. -/
def o17_1247 : Panels.Entry := ⟨((-107,226,-50),(26,-43,-250),(-230,-110,-5)),1,4,13⟩
/-- Rotation entry 1248 in the three-prime certificates modulo 17. -/
def o17_1248 : Panels.Entry := ⟨((-203,154,-10),(146,197,70),(50,50,-245)),2,4,12⟩
/-- Rotation entry 1249 in the three-prime certificates modulo 17. -/
def o17_1249 : Panels.Entry := ⟨((5,50,-250),(-190,-166,-37),(-170,187,34)),1,6,9⟩
/-- Rotation entry 1250 in the three-prime certificates modulo 17. -/
def o17_1250 : Panels.Entry := ⟨((-15,-180,-180),(252,-36,15),(36,177,-180)),0,4,5⟩
/-- Rotation entry 1251 in the three-prime certificates modulo 17. -/
def o17_1251 : Panels.Entry := ⟨((-5,250,-50),(-50,-50,-245),(-250,5,50)),1,0,11⟩
/-- Rotation entry 1252 in the three-prime certificates modulo 17. -/
def o17_1252 : Panels.Entry := ⟨((-155,70,190),(190,133,106),(-70,206,-133)),1,6,14⟩
/-- Rotation entry 1253 in the three-prime certificates modulo 17. -/
def o17_1253 : Panels.Entry := ⟨((135,204,-72),(180,-153,-96),(-120,0,-225)),0,6,3⟩
/-- Rotation entry 1254 in the three-prime certificates modulo 17. -/
def o17_1254 : Panels.Entry := ⟨((-245,10,-70),(62,-91,-230),(34,238,-85)),2,4,11⟩
/-- Rotation entry 1255 in the three-prime certificates modulo 17. -/
def o17_1255 : Panels.Entry := ⟨((-107,-50,226),(26,-250,-43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 1256 in the three-prime certificates modulo 17. -/
def o17_1256 : Panels.Entry := ⟨((-43,226,110),(-26,107,-230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 1257 in the three-prime certificates modulo 17. -/
def o17_1257 : Panels.Entry := ⟨((-245,50,50),(50,250,-5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 1258 in the three-prime certificates modulo 17. -/
def o17_1258 : Panels.Entry := ⟨((-85,-230,70),(170,-110,-155),(-170,5,-190)),4,0,17⟩
/-- Rotation entry 1259 in the three-prime certificates modulo 17. -/
def o17_1259 : Panels.Entry := ⟨((-63,-216,-120),(-120,135,-180),(-216,-12,135)),0,4,11⟩
/-- Rotation entry 1260 in the three-prime certificates modulo 17. -/
def o17_1260 : Panels.Entry := ⟨((-255,0,0),(0,252,-39),(0,-39,-252)),0,5,17⟩
/-- Rotation entry 1261 in the three-prime certificates modulo 17. -/
def o17_1261 : Panels.Entry := ⟨((-181,110,-142),(58,-155,-194),(-170,-170,85)),1,3,16⟩
/-- Rotation entry 1262 in the three-prime certificates modulo 17. -/
def o17_1262 : Panels.Entry := ⟨((-37,34,250),(166,-187,50),(-190,-170,-5)),4,1,2⟩
/-- Rotation entry 1263 in the three-prime certificates modulo 17. -/
def o17_1263 : Panels.Entry := ⟨((-155,-190,-70),(202,-139,-70),(14,-98,235)),4,1,9⟩
/-- Rotation entry 1264 in the three-prime certificates modulo 17. -/
def o17_1264 : Panels.Entry := ⟨((-15,-180,180),(252,-36,-15),(-36,-177,-180)),0,4,6⟩
/-- Rotation entry 1265 in the three-prime certificates modulo 17. -/
def o17_1265 : Panels.Entry := ⟨((-155,202,-14),(-70,-70,-235),(-190,-139,98)),1,5,12⟩
/-- Rotation entry 1266 in the three-prime certificates modulo 17. -/
def o17_1266 : Panels.Entry := ⟨((-245,-50,50),(-70,146,-197),(10,-203,-154)),2,5,6⟩
/-- Rotation entry 1267 in the three-prime certificates modulo 17. -/
def o17_1267 : Panels.Entry := ⟨((-155,170,-110),(58,170,181),(-194,-85,142)),3,3,3⟩
/-- Rotation entry 1268 in the three-prime certificates modulo 17. -/
def o17_1268 : Panels.Entry := ⟨((-187,-170,-34),(-166,190,-37),(-50,5,250)),3,3,7⟩
/-- Rotation entry 1269 in the three-prime certificates modulo 17. -/
def o17_1269 : Panels.Entry := ⟨((-187,-134,110),(34,-187,-170),(170,-110,155)),3,4,18⟩
/-- Rotation entry 1270 in the three-prime certificates modulo 17. -/
def o17_1270 : Panels.Entry := ⟨((5,-230,110),(250,26,43),(-50,107,226)),3,5,8⟩
/-- Rotation entry 1271 in the three-prime certificates modulo 17. -/
def o17_1271 : Panels.Entry := ⟨((5,-170,190),(250,-34,-37),(50,187,166)),4,5,3⟩
/-- Rotation entry 1272 in the three-prime certificates modulo 17. -/
def o17_1272 : Panels.Entry := ⟨((-229,22,110),(-22,-254,5),(-110,5,-230)),3,4,10⟩
/-- Rotation entry 1273 in the three-prime certificates modulo 17. -/
def o17_1273 : Panels.Entry := ⟨((85,170,170),(-142,181,-110),(-194,-58,155)),4,4,12⟩
/-- Rotation entry 1274 in the three-prime certificates modulo 17. -/
def o17_1274 : Panels.Entry := ⟨((-197,146,-70),(-154,-203,10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 1275 in the three-prime certificates modulo 17. -/
def o17_1275 : Panels.Entry := ⟨((-187,-170,34),(-170,170,-85),(34,-85,-238)),4,2,0⟩
/-- Rotation entry 1276 in the three-prime certificates modulo 17. -/
def o17_1276 : Panels.Entry := ⟨((85,-238,-34),(170,34,187),(-170,-85,170)),4,5,0⟩
/-- Rotation entry 1277 in the three-prime certificates modulo 17. -/
def o17_1277 : Panels.Entry := ⟨((15,-180,180),(252,-15,-36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 1278 in the three-prime certificates modulo 17. -/
def o17_1278 : Panels.Entry := ⟨((-187,170,-34),(134,110,-187),(-110,-155,-170)),1,3,1⟩
/-- Rotation entry 1279 in the three-prime certificates modulo 17. -/
def o17_1279 : Panels.Entry := ⟨((-155,-194,58),(170,-85,170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 1280 in the three-prime certificates modulo 17. -/
def o17_1280 : Panels.Entry := ⟨((-139,98,190),(-202,14,-155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 1281 in the three-prime certificates modulo 17. -/
def o17_1281 : Panels.Entry := ⟨((-59,-238,70),(238,-34,85),(70,-85,-230)),3,4,3⟩
/-- Rotation entry 1282 in the three-prime certificates modulo 17. -/
def o17_1282 : Panels.Entry := ⟨((-149,-82,-190),(-118,226,-5),(-170,-85,170)),4,1,7⟩
/-- Rotation entry 1283 in the three-prime certificates modulo 17. -/
def o17_1283 : Panels.Entry := ⟨((-229,-110,22),(-110,230,5),(22,5,254)),4,3,11⟩
/-- Rotation entry 1284 in the three-prime certificates modulo 17. -/
def o17_1284 : Panels.Entry := ⟨((37,-250,34),(190,5,-170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 1285 in the three-prime certificates modulo 17. -/
def o17_1285 : Panels.Entry := ⟨((-225,0,120),(96,-153,180),(72,204,135)),0,4,3⟩
/-- Rotation entry 1286 in the three-prime certificates modulo 17. -/
def o17_1286 : Panels.Entry := ⟨((-153,204,0),(-180,-135,-120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 1287 in the three-prime certificates modulo 17. -/
def o17_1287 : Panels.Entry := ⟨((-245,-10,-70),(34,-238,-85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 1288 in the three-prime certificates modulo 17. -/
def o17_1288 : Panels.Entry := ⟨((-5,190,170),(-230,70,-85),(-110,-155,170)),2,0,1⟩
/-- Rotation entry 1289 in the three-prime certificates modulo 17. -/
def o17_1289 : Panels.Entry := ⟨((-155,-190,70),(-14,98,235),(-202,139,-70)),3,1,10⟩
/-- Rotation entry 1290 in the three-prime certificates modulo 17. -/
def o17_1290 : Panels.Entry := ⟨((-225,-72,-96),(-120,135,180),(0,-204,153)),0,5,12⟩
/-- Rotation entry 1291 in the three-prime certificates modulo 17. -/
def o17_1291 : Panels.Entry := ⟨((-85,-70,230),(-170,190,-5),(-170,-155,-110)),1,0,18⟩
/-- Rotation entry 1292 in the three-prime certificates modulo 17. -/
def o17_1292 : Panels.Entry := ⟨((-225,-120,0),(-96,180,153),(72,-135,204)),0,3,1⟩
/-- Rotation entry 1293 in the three-prime certificates modulo 17. -/
def o17_1293 : Panels.Entry := ⟨((-135,72,-204),(180,-96,-153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 1294 in the three-prime certificates modulo 17. -/
def o17_1294 : Panels.Entry := ⟨((5,-190,170),(226,82,85),(118,-149,-170)),1,4,1⟩
/-- Rotation entry 1295 in the three-prime certificates modulo 17. -/
def o17_1295 : Panels.Entry := ⟨((-203,-10,154),(146,70,197),(50,-245,50)),3,3,15⟩
/-- Rotation entry 1296 in the three-prime certificates modulo 17. -/
def o17_1296 : Panels.Entry := ⟨((5,-250,50),(-190,-37,-166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 1297 in the three-prime certificates modulo 17. -/
def o17_1297 : Panels.Entry := ⟨((-15,-180,-180),(252,15,-36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 1298 in the three-prime certificates modulo 17. -/
def o17_1298 : Panels.Entry := ⟨((-5,-50,250),(-50,-245,-50),(-250,50,5)),1,0,9⟩
/-- Rotation entry 1299 in the three-prime certificates modulo 17. -/
def o17_1299 : Panels.Entry := ⟨((-155,190,70),(190,106,133),(-70,-133,206)),1,5,16⟩
/-- Rotation entry 1300 in the three-prime certificates modulo 17. -/
def o17_1300 : Panels.Entry := ⟨((-133,-206,70),(190,-70,155),(106,-133,-190)),4,4,7⟩
/-- Rotation entry 1301 in the three-prime certificates modulo 17. -/
def o17_1301 : Panels.Entry := ⟨((-235,70,70),(-70,10,-245),(70,245,-10)),4,0,5⟩
/-- Rotation entry 1302 in the three-prime certificates modulo 17. -/
def o17_1302 : Panels.Entry := ⟨((-43,110,226),(-26,-230,107),(-250,5,-50)),2,2,12⟩
/-- Rotation entry 1303 in the three-prime certificates modulo 17. -/
def o17_1303 : Panels.Entry := ⟨((135,-72,204),(180,-96,-153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 1304 in the three-prime certificates modulo 17. -/
def o17_1304 : Panels.Entry := ⟨((-245,-70,10),(62,-230,-91),(34,-85,238)),3,3,9⟩
/-- Rotation entry 1305 in the three-prime certificates modulo 17. -/
def o17_1305 : Panels.Entry := ⟨((135,180,120),(204,-153,0),(-72,-96,225)),0,1,16⟩
/-- Rotation entry 1306 in the three-prime certificates modulo 17. -/
def o17_1306 : Panels.Entry := ⟨((245,62,-34),(70,-230,85),(10,91,238)),1,5,4⟩
/-- Rotation entry 1307 in the three-prime certificates modulo 17. -/
def o17_1307 : Panels.Entry := ⟨((5,110,230),(-250,-43,26),(-50,226,-107)),1,5,7⟩
/-- Rotation entry 1308 in the three-prime certificates modulo 17. -/
def o17_1308 : Panels.Entry := ⟨((107,230,-26),(-50,-5,-250),(-226,110,43)),2,3,6⟩
/-- Rotation entry 1309 in the three-prime certificates modulo 17. -/
def o17_1309 : Panels.Entry := ⟨((85,238,-34),(-70,-10,-245),(-230,91,62)),2,6,7⟩
/-- Rotation entry 1310 in the three-prime certificates modulo 17. -/
def o17_1310 : Panels.Entry := ⟨((-155,190,-70),(-190,-106,133),(70,133,206)),2,6,15⟩
/-- Rotation entry 1311 in the three-prime certificates modulo 17. -/
def o17_1311 : Panels.Entry := ⟨((-149,170,118),(-82,85,-226),(190,170,-5)),3,2,3⟩
/-- Rotation entry 1312 in the three-prime certificates modulo 17. -/
def o17_1312 : Panels.Entry := ⟨((-85,226,-82),(170,-5,-190),(170,118,149)),3,5,18⟩
/-- Rotation entry 1313 in the three-prime certificates modulo 17. -/
def o17_1313 : Panels.Entry := ⟨((155,170,110),(170,-34,-187),(110,-187,134)),1,5,3⟩
/-- Rotation entry 1314 in the three-prime certificates modulo 17. -/
def o17_1314 : Panels.Entry := ⟨((149,170,118),(82,85,-226),(-190,170,-5)),2,3,2⟩
/-- Rotation entry 1315 in the three-prime certificates modulo 17. -/
def o17_1315 : Panels.Entry := ⟨((-85,194,142),(-170,58,-181),(-170,-155,110)),2,5,17⟩
/-- Rotation entry 1316 in the three-prime certificates modulo 17. -/
def o17_1316 : Panels.Entry := ⟨((-155,170,110),(-170,-34,-187),(-110,-187,134)),4,5,2⟩
/-- Rotation entry 1317 in the three-prime certificates modulo 17. -/
def o17_1317 : Panels.Entry := ⟨((-85,-70,230),(-238,-10,-91),(-34,245,62)),1,3,18⟩
/-- Rotation entry 1318 in the three-prime certificates modulo 17. -/
def o17_1318 : Panels.Entry := ⟨((203,10,154),(146,70,-197),(-50,245,50)),4,2,16⟩
/-- Rotation entry 1319 in the three-prime certificates modulo 17. -/
def o17_1319 : Panels.Entry := ⟨((-5,110,230),(250,-43,26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 1320 in the three-prime certificates modulo 17. -/
def o17_1320 : Panels.Entry := ⟨((-85,142,-194),(-170,110,155),(170,181,58)),4,5,17⟩
/-- Rotation entry 1321 in the three-prime certificates modulo 17. -/
def o17_1321 : Panels.Entry := ⟨((149,170,118),(82,85,-226),(190,-170,5)),2,3,2⟩
/-- Rotation entry 1322 in the three-prime certificates modulo 17. -/
def o17_1322 : Panels.Entry := ⟨((245,-62,34),(-10,91,238),(70,230,-85)),4,5,1⟩
/-- Rotation entry 1323 in the three-prime certificates modulo 17. -/
def o17_1323 : Panels.Entry := ⟨((-155,202,-14),(-190,-139,98),(-70,-70,-235)),1,5,12⟩
/-- Rotation entry 1324 in the three-prime certificates modulo 17. -/
def o17_1324 : Panels.Entry := ⟨((155,110,-170),(-110,-134,-187),(-170,187,-34)),2,5,4⟩
/-- Rotation entry 1325 in the three-prime certificates modulo 17. -/
def o17_1325 : Panels.Entry := ⟨((63,120,216),(216,-135,12),(-120,-180,135)),0,3,9⟩
/-- Rotation entry 1326 in the three-prime certificates modulo 17. -/
def o17_1326 : Panels.Entry := ⟨((-63,120,216),(-216,-135,12),(120,-180,135)),0,2,16⟩
/-- Rotation entry 1327 in the three-prime certificates modulo 17. -/
def o17_1327 : Panels.Entry := ⟨((5,230,110),(254,5,-22),(22,-110,229)),1,3,6⟩
/-- Rotation entry 1328 in the three-prime certificates modulo 17. -/
def o17_1328 : Panels.Entry := ⟨((-155,110,-170),(110,-134,-187),(170,187,-34)),3,5,1⟩
/-- Rotation entry 1329 in the three-prime certificates modulo 17. -/
def o17_1329 : Panels.Entry := ⟨((187,170,-34),(134,-110,187),(110,-155,-170)),4,2,4⟩
/-- Rotation entry 1330 in the three-prime certificates modulo 17. -/
def o17_1330 : Panels.Entry := ⟨((-133,190,106),(206,70,133),(70,155,-190)),4,2,12⟩
/-- Rotation entry 1331 in the three-prime certificates modulo 17. -/
def o17_1331 : Panels.Entry := ⟨((-5,230,110),(250,26,-43),(50,-107,226)),4,6,7⟩
/-- Rotation entry 1332 in the three-prime certificates modulo 17. -/
def o17_1332 : Panels.Entry := ⟨((85,-70,230),(238,-10,-91),(34,245,62)),4,2,18⟩
/-- Rotation entry 1333 in the three-prime certificates modulo 17. -/
def o17_1333 : Panels.Entry := ⟨((-63,216,120),(-216,12,-135),(120,135,-180)),0,1,14⟩
/-- Rotation entry 1334 in the three-prime certificates modulo 17. -/
def o17_1334 : Panels.Entry := ⟨((37,190,166),(-250,5,50),(-34,170,-187)),1,2,11⟩
/-- Rotation entry 1335 in the three-prime certificates modulo 17. -/
def o17_1335 : Panels.Entry := ⟨((245,-10,-70),(62,-91,230),(34,238,85)),1,4,12⟩
/-- Rotation entry 1336 in the three-prime certificates modulo 17. -/
def o17_1336 : Panels.Entry := ⟨((-85,230,-70),(-238,-91,-10),(-34,62,245)),1,4,17⟩
/-- Rotation entry 1337 in the three-prime certificates modulo 17. -/
def o17_1337 : Panels.Entry := ⟨((5,50,-250),(110,-226,-43),(230,107,26)),1,5,9⟩
/-- Rotation entry 1338 in the three-prime certificates modulo 17. -/
def o17_1338 : Panels.Entry := ⟨((203,146,-50),(154,-197,50),(-10,-70,-245)),2,4,16⟩
/-- Rotation entry 1339 in the three-prime certificates modulo 17. -/
def o17_1339 : Panels.Entry := ⟨((181,170,58),(110,-170,155),(-142,85,194)),3,2,2⟩
/-- Rotation entry 1340 in the three-prime certificates modulo 17. -/
def o17_1340 : Panels.Entry := ⟨((-91,238,-10),(-230,-85,70),(62,34,245)),3,4,2⟩
/-- Rotation entry 1341 in the three-prime certificates modulo 17. -/
def o17_1341 : Panels.Entry := ⟨((-155,170,-110),(-170,-34,187),(110,187,134)),3,6,3⟩
/-- Rotation entry 1342 in the three-prime certificates modulo 17. -/
def o17_1342 : Panels.Entry := ⟨((181,110,-142),(170,-170,85),(-58,-155,-194)),4,2,9⟩
/-- Rotation entry 1343 in the three-prime certificates modulo 17. -/
def o17_1343 : Panels.Entry := ⟨((155,202,-14),(190,-139,98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 1344 in the three-prime certificates modulo 17. -/
def o17_1344 : Panels.Entry := ⟨((43,-110,-226),(-250,5,-50),(26,230,-107)),2,2,12⟩
/-- Rotation entry 1345 in the three-prime certificates modulo 17. -/
def o17_1345 : Panels.Entry := ⟨((135,-120,-180),(216,63,120),(12,216,-135)),0,1,11⟩
/-- Rotation entry 1346 in the three-prime certificates modulo 17. -/
def o17_1346 : Panels.Entry := ⟨((-155,70,-190),(-202,-70,139),(-14,235,98)),2,2,13⟩
/-- Rotation entry 1347 in the three-prime certificates modulo 17. -/
def o17_1347 : Panels.Entry := ⟨((235,70,-70),(98,-190,139),(-14,-155,-202)),2,2,7⟩
/-- Rotation entry 1348 in the three-prime certificates modulo 17. -/
def o17_1348 : Panels.Entry := ⟨((-149,82,-190),(-170,85,170),(118,226,5)),2,4,5⟩
/-- Rotation entry 1349 in the three-prime certificates modulo 17. -/
def o17_1349 : Panels.Entry := ⟨((181,142,110),(58,-194,155),(170,-85,-170)),2,4,13⟩
/-- Rotation entry 1350 in the three-prime certificates modulo 17. -/
def o17_1350 : Panels.Entry := ⟨((225,-96,-72),(120,180,135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 1351 in the three-prime certificates modulo 17. -/
def o17_1351 : Panels.Entry := ⟨((-107,230,-26),(50,-5,-250),(226,110,43)),3,2,7⟩
/-- Rotation entry 1352 in the three-prime certificates modulo 17. -/
def o17_1352 : Panels.Entry := ⟨((39,252,0),(252,-39,0),(0,0,-255)),0,1,1⟩
/-- Rotation entry 1353 in the three-prime certificates modulo 17. -/
def o17_1353 : Panels.Entry := ⟨((-39,252,0),(-252,-39,0),(0,0,-255)),0,4,4⟩
/-- Rotation entry 1354 in the three-prime certificates modulo 17. -/
def o17_1354 : Panels.Entry := ⟨((63,216,120),(216,12,-135),(-120,135,-180)),0,4,11⟩
/-- Rotation entry 1355 in the three-prime certificates modulo 17. -/
def o17_1355 : Panels.Entry := ⟨((107,26,-230),(226,43,110),(-50,250,5)),2,1,6⟩
/-- Rotation entry 1356 in the three-prime certificates modulo 17. -/
def o17_1356 : Panels.Entry := ⟨((85,34,-238),(230,62,91),(-70,245,10)),2,5,7⟩
/-- Rotation entry 1357 in the three-prime certificates modulo 17. -/
def o17_1357 : Panels.Entry := ⟨((-203,146,-50),(-154,-197,50),(10,-70,-245)),3,1,9⟩
/-- Rotation entry 1358 in the three-prime certificates modulo 17. -/
def o17_1358 : Panels.Entry := ⟨((-107,26,-230),(-226,43,110),(50,250,5)),3,4,7⟩
/-- Rotation entry 1359 in the three-prime certificates modulo 17. -/
def o17_1359 : Panels.Entry := ⟨((-85,34,-238),(-230,62,91),(70,245,10)),3,5,6⟩
/-- Rotation entry 1360 in the three-prime certificates modulo 17. -/
def o17_1360 : Panels.Entry := ⟨((155,-14,-202),(70,-235,70),(-190,-98,-139)),3,5,9⟩
/-- Rotation entry 1361 in the three-prime certificates modulo 17. -/
def o17_1361 : Panels.Entry := ⟨((-5,50,-250),(-110,-226,-43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 1362 in the three-prime certificates modulo 17. -/
def o17_1362 : Panels.Entry := ⟨((15,252,36),(-180,36,-177),(180,15,-180)),0,5,10⟩
/-- Rotation entry 1363 in the three-prime certificates modulo 17. -/
def o17_1363 : Panels.Entry := ⟨((245,10,-70),(50,-203,146),(50,154,197)),3,5,14⟩
/-- Rotation entry 1364 in the three-prime certificates modulo 17. -/
def o17_1364 : Panels.Entry := ⟨((-135,-120,-180),(-216,63,120),(-12,216,-135)),0,4,14⟩
/-- Rotation entry 1365 in the three-prime certificates modulo 17. -/
def o17_1365 : Panels.Entry := ⟨((-177,180,-36),(-180,-180,-15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 1366 in the three-prime certificates modulo 17. -/
def o17_1366 : Panels.Entry := ⟨((245,70,10),(50,-197,154),(-50,146,203)),4,5,10⟩
/-- Rotation entry 1367 in the three-prime certificates modulo 17. -/
def o17_1367 : Panels.Entry := ⟨((-187,170,-34),(-134,-110,187),(-110,-155,-170)),1,3,1⟩
/-- Rotation entry 1368 in the three-prime certificates modulo 17. -/
def o17_1368 : Panels.Entry := ⟨((-181,110,-142),(-170,-170,85),(58,-155,-194)),1,3,16⟩
/-- Rotation entry 1369 in the three-prime certificates modulo 17. -/
def o17_1369 : Panels.Entry := ⟨((85,142,-194),(170,110,155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 1370 in the three-prime certificates modulo 17. -/
def o17_1370 : Panels.Entry := ⟨((91,238,-10),(230,-85,70),(-62,34,245)),2,1,3⟩
/-- Rotation entry 1371 in the three-prime certificates modulo 17. -/
def o17_1371 : Panels.Entry := ⟨((-181,170,58),(-110,-170,155),(142,85,194)),2,3,3⟩
/-- Rotation entry 1372 in the three-prime certificates modulo 17. -/
def o17_1372 : Panels.Entry := ⟨((155,170,-110),(170,-34,187),(-110,187,134)),2,6,2⟩
/-- Rotation entry 1373 in the three-prime certificates modulo 17. -/
def o17_1373 : Panels.Entry := ⟨((-37,166,-190),(34,-187,-170),(250,50,-5)),3,4,15⟩
/-- Rotation entry 1374 in the three-prime certificates modulo 17. -/
def o17_1374 : Panels.Entry := ⟨((-245,-10,-70),(-62,-91,230),(-34,238,85)),4,1,13⟩
/-- Rotation entry 1375 in the three-prime certificates modulo 17. -/
def o17_1375 : Panels.Entry := ⟨((85,230,-70),(238,-91,-10),(34,62,245)),4,1,17⟩
/-- Rotation entry 1376 in the three-prime certificates modulo 17. -/
def o17_1376 : Panels.Entry := ⟨((-37,190,166),(250,5,50),(34,170,-187)),4,3,14⟩
/-- Rotation entry 1377 in the three-prime certificates modulo 17. -/
def o17_1377 : Panels.Entry := ⟨((177,180,-36),(180,-180,-15),(36,15,252)),0,3,14⟩
/-- Rotation entry 1378 in the three-prime certificates modulo 17. -/
def o17_1378 : Panels.Entry := ⟨((-135,180,120),(-204,-153,0),(72,-96,225)),0,4,9⟩
/-- Rotation entry 1379 in the three-prime certificates modulo 17. -/
def o17_1379 : Panels.Entry := ⟨((-245,70,10),(-50,-197,154),(50,146,203)),1,5,15⟩
/-- Rotation entry 1380 in the three-prime certificates modulo 17. -/
def o17_1380 : Panels.Entry := ⟨((155,70,-190),(202,-70,139),(14,235,98)),3,3,12⟩
/-- Rotation entry 1381 in the three-prime certificates modulo 17. -/
def o17_1381 : Panels.Entry := ⟨((-155,-14,-202),(-70,-235,70),(190,-98,-139)),2,5,16⟩
/-- Rotation entry 1382 in the three-prime certificates modulo 17. -/
def o17_1382 : Panels.Entry := ⟨((149,82,-190),(170,85,170),(-118,226,5)),3,1,8⟩
/-- Rotation entry 1383 in the three-prime certificates modulo 17. -/
def o17_1383 : Panels.Entry := ⟨((-15,252,36),(180,36,-177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 1384 in the three-prime certificates modulo 17. -/
def o17_1384 : Panels.Entry := ⟨((-245,62,-34),(-70,-230,85),(-10,91,238)),4,5,1⟩
/-- Rotation entry 1385 in the three-prime certificates modulo 17. -/
def o17_1385 : Panels.Entry := ⟨((-245,10,-70),(-50,-203,146),(-50,154,197)),2,5,11⟩
/-- Rotation entry 1386 in the three-prime certificates modulo 17. -/
def o17_1386 : Panels.Entry := ⟨((-181,142,110),(-58,-194,155),(-170,-85,-170)),3,1,12⟩
/-- Rotation entry 1387 in the three-prime certificates modulo 17. -/
def o17_1387 : Panels.Entry := ⟨((-235,70,-70),(-98,-190,139),(14,-155,-202)),3,3,6⟩
/-- Rotation entry 1388 in the three-prime certificates modulo 17. -/
def o17_1388 : Panels.Entry := ⟨((-43,-110,-226),(250,5,-50),(-26,230,-107)),3,3,13⟩
/-- Rotation entry 1389 in the three-prime certificates modulo 17. -/
def o17_1389 : Panels.Entry := ⟨((-225,-96,-72),(-120,180,135),(0,153,-204)),0,6,15⟩
/-- Rotation entry 1390 in the three-prime certificates modulo 17. -/
def o17_1390 : Panels.Entry := ⟨((155,190,-70),(190,-106,133),(-70,133,206)),3,6,10⟩
/-- Rotation entry 1391 in the three-prime certificates modulo 17. -/
def o17_1391 : Panels.Entry := ⟨((85,226,-82),(-170,-5,-190),(-170,118,149)),2,5,18⟩
/-- Rotation entry 1392 in the three-prime certificates modulo 17. -/
def o17_1392 : Panels.Entry := ⟨((-85,238,-34),(70,-10,-245),(230,91,62)),3,6,6⟩
/-- Rotation entry 1393 in the three-prime certificates modulo 17. -/
def o17_1393 : Panels.Entry := ⟨((-203,10,154),(-146,70,-197),(50,245,50)),1,3,9⟩
/-- Rotation entry 1394 in the three-prime certificates modulo 17. -/
def o17_1394 : Panels.Entry := ⟨((133,190,106),(-206,70,133),(-70,155,-190)),1,3,13⟩
/-- Rotation entry 1395 in the three-prime certificates modulo 17. -/
def o17_1395 : Panels.Entry := ⟨((5,230,110),(-250,26,-43),(-50,-107,226)),1,6,6⟩
/-- Rotation entry 1396 in the three-prime certificates modulo 17. -/
def o17_1396 : Panels.Entry := ⟨((-5,230,110),(-254,5,-22),(-22,-110,229)),4,2,7⟩
/-- Rotation entry 1397 in the three-prime certificates modulo 17. -/
def o17_1397 : Panels.Entry := ⟨((-149,170,118),(-82,85,-226),(-190,-170,5)),3,2,3⟩
/-- Rotation entry 1398 in the three-prime certificates modulo 17. -/
def o17_1398 : Panels.Entry := ⟨((85,194,142),(170,58,-181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 1399 in the three-prime certificates modulo 17. -/
def o17_1399 : Panels.Entry := ⟨((-245,-62,34),(10,91,238),(-70,230,-85)),1,5,4⟩
/-- Rotation entry 1400 in the three-prime certificates modulo 17. -/
def o17_1400 : Panels.Entry := ⟨((197,-154,-50),(146,203,-50),(70,10,245)),2,1,7⟩
/-- Rotation entry 1401 in the three-prime certificates modulo 17. -/
def o17_1401 : Panels.Entry := ⟨((-107,-230,26),(-226,110,43),(50,5,250)),2,3,6⟩
/-- Rotation entry 1402 in the three-prime certificates modulo 17. -/
def o17_1402 : Panels.Entry := ⟨((155,-190,70),(202,139,-70),(14,98,235)),2,4,15⟩
/-- Rotation entry 1403 in the three-prime certificates modulo 17. -/
def o17_1403 : Panels.Entry := ⟨((155,-202,-14),(70,70,-235),(-190,-139,-98)),2,6,11⟩
/-- Rotation entry 1404 in the three-prime certificates modulo 17. -/
def o17_1404 : Panels.Entry := ⟨((-85,-82,226),(170,149,118),(170,-190,-5)),2,6,17⟩
/-- Rotation entry 1405 in the three-prime certificates modulo 17. -/
def o17_1405 : Panels.Entry := ⟨((235,-70,70),(98,139,-190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 1406 in the three-prime certificates modulo 17. -/
def o17_1406 : Panels.Entry := ⟨((43,-226,-110),(-250,-50,5),(26,-107,230)),3,1,15⟩
/-- Rotation entry 1407 in the three-prime certificates modulo 17. -/
def o17_1407 : Panels.Entry := ⟨((177,-180,-36),(180,180,-15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 1408 in the three-prime certificates modulo 17. -/
def o17_1408 : Panels.Entry := ⟨((5,-250,-50),(230,26,-107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 1409 in the three-prime certificates modulo 17. -/
def o17_1409 : Panels.Entry := ⟨((-85,-238,34),(-230,91,62),(70,10,245)),2,6,7⟩
/-- Rotation entry 1410 in the three-prime certificates modulo 17. -/
def o17_1410 : Panels.Entry := ⟨((107,-230,26),(226,110,43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 1411 in the three-prime certificates modulo 17. -/
def o17_1411 : Panels.Entry := ⟨((-229,-110,-22),(22,5,-254),(110,-230,5)),3,2,12⟩
/-- Rotation entry 1412 in the three-prime certificates modulo 17. -/
def o17_1412 : Panels.Entry := ⟨((85,-70,-230),(-238,10,-91),(-34,-245,62)),3,3,17⟩
/-- Rotation entry 1413 in the three-prime certificates modulo 17. -/
def o17_1413 : Panels.Entry := ⟨((135,-204,-72),(120,0,225),(-180,-153,96)),0,5,3⟩
/-- Rotation entry 1414 in the three-prime certificates modulo 17. -/
def o17_1414 : Panels.Entry := ⟨((85,-238,34),(230,91,62),(-70,10,245)),3,6,6⟩
/-- Rotation entry 1415 in the three-prime certificates modulo 17. -/
def o17_1415 : Panels.Entry := ⟨((155,-170,110),(-110,-187,-134),(-170,-34,187)),3,6,3⟩
/-- Rotation entry 1416 in the three-prime certificates modulo 17. -/
def o17_1416 : Panels.Entry := ⟨((-135,-204,-72),(-120,0,225),(180,-153,96)),0,5,2⟩
/-- Rotation entry 1417 in the three-prime certificates modulo 17. -/
def o17_1417 : Panels.Entry := ⟨((187,-134,-110),(34,187,-170),(170,110,155)),1,1,17⟩
/-- Rotation entry 1418 in the three-prime certificates modulo 17. -/
def o17_1418 : Panels.Entry := ⟨((181,-170,58),(110,170,155),(142,85,-194)),1,2,2⟩
/-- Rotation entry 1419 in the three-prime certificates modulo 17. -/
def o17_1419 : Panels.Entry := ⟨((85,-170,170),(-194,58,155),(-142,-181,-110)),2,1,14⟩
/-- Rotation entry 1420 in the three-prime certificates modulo 17. -/
def o17_1420 : Panels.Entry := ⟨((149,-190,82),(170,170,85),(118,-5,-226)),2,2,8⟩
/-- Rotation entry 1421 in the three-prime certificates modulo 17. -/
def o17_1421 : Panels.Entry := ⟨((-91,-230,62),(-238,85,-34),(10,-70,-245)),3,2,9⟩
/-- Rotation entry 1422 in the three-prime certificates modulo 17. -/
def o17_1422 : Panels.Entry := ⟨((37,-250,34),(-190,-5,170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 1423 in the three-prime certificates modulo 17. -/
def o17_1423 : Panels.Entry := ⟨((181,-142,110),(170,85,-170),(-58,-194,-155)),4,1,11⟩
/-- Rotation entry 1424 in the three-prime certificates modulo 17. -/
def o17_1424 : Panels.Entry := ⟨((-85,-170,-170),(-226,-5,118),(82,-190,149)),4,3,12⟩
/-- Rotation entry 1425 in the three-prime certificates modulo 17. -/
def o17_1425 : Panels.Entry := ⟨((5,-250,-50),(110,-43,226),(-230,-26,107)),2,5,12⟩
/-- Rotation entry 1426 in the three-prime certificates modulo 17. -/
def o17_1426 : Panels.Entry := ⟨((85,-170,-170),(226,-5,118),(-82,-190,149)),1,2,13⟩
/-- Rotation entry 1427 in the three-prime certificates modulo 17. -/
def o17_1427 : Panels.Entry := ⟨((-181,-142,110),(-170,85,-170),(58,-194,-155)),1,4,14⟩
/-- Rotation entry 1428 in the three-prime certificates modulo 17. -/
def o17_1428 : Panels.Entry := ⟨((-37,-250,34),(190,-5,170),(166,-50,-187)),2,2,4⟩
/-- Rotation entry 1429 in the three-prime certificates modulo 17. -/
def o17_1429 : Panels.Entry := ⟨((91,-230,62),(238,85,-34),(-10,-70,-245)),2,3,16⟩
/-- Rotation entry 1430 in the three-prime certificates modulo 17. -/
def o17_1430 : Panels.Entry := ⟨((-235,-70,70),(-98,139,-190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 1431 in the three-prime certificates modulo 17. -/
def o17_1431 : Panels.Entry := ⟨((-149,-190,82),(-170,170,85),(-118,-5,-226)),3,3,5⟩
/-- Rotation entry 1432 in the three-prime certificates modulo 17. -/
def o17_1432 : Panels.Entry := ⟨((-85,-170,170),(194,58,155),(142,-181,-110)),3,4,11⟩
/-- Rotation entry 1433 in the three-prime certificates modulo 17. -/
def o17_1433 : Panels.Entry := ⟨((-181,-170,58),(-110,170,155),(-142,85,-194)),4,3,3⟩
/-- Rotation entry 1434 in the three-prime certificates modulo 17. -/
def o17_1434 : Panels.Entry := ⟨((-187,-134,-110),(-34,187,-170),(-170,110,155)),4,4,17⟩
/-- Rotation entry 1435 in the three-prime certificates modulo 17. -/
def o17_1435 : Panels.Entry := ⟨((229,-110,-22),(-22,5,-254),(-110,-230,5)),2,3,13⟩
/-- Rotation entry 1436 in the three-prime certificates modulo 17. -/
def o17_1436 : Panels.Entry := ⟨((-43,-226,-110),(250,-50,5),(-26,-107,230)),2,4,10⟩
/-- Rotation entry 1437 in the three-prime certificates modulo 17. -/
def o17_1437 : Panels.Entry := ⟨((-155,-190,70),(-202,139,-70),(-14,98,235)),3,1,10⟩
/-- Rotation entry 1438 in the three-prime certificates modulo 17. -/
def o17_1438 : Panels.Entry := ⟨((-197,-154,-50),(-146,203,-50),(-70,10,245)),3,4,6⟩
/-- Rotation entry 1439 in the three-prime certificates modulo 17. -/
def o17_1439 : Panels.Entry := ⟨((-155,-202,-14),(-70,70,-235),(190,-139,-98)),3,6,14⟩
/-- Rotation entry 1440 in the three-prime certificates modulo 17. -/
def o17_1440 : Panels.Entry := ⟨((-177,-180,-36),(-180,180,-15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 1441 in the three-prime certificates modulo 17. -/
def o17_1441 : Panels.Entry := ⟨((-155,-170,110),(110,-187,-134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 1442 in the three-prime certificates modulo 17. -/
def o17_1442 : Panels.Entry := ⟨((-85,-70,-230),(238,10,-91),(34,-245,62)),2,2,17⟩
/-- Rotation entry 1443 in the three-prime certificates modulo 17. -/
def o17_1443 : Panels.Entry := ⟨((5,-226,118),(-170,85,170),(190,82,149)),2,6,13⟩
/-- Rotation entry 1444 in the three-prime certificates modulo 17. -/
def o17_1444 : Panels.Entry := ⟨((135,120,180),(204,0,-153),(-72,225,-96)),0,2,14⟩
/-- Rotation entry 1445 in the three-prime certificates modulo 17. -/
def o17_1445 : Panels.Entry := ⟨((15,36,252),(-180,-177,36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 1446 in the three-prime certificates modulo 17. -/
def o17_1446 : Panels.Entry := ⟨((245,-34,62),(70,85,-230),(10,238,91)),1,6,3⟩
/-- Rotation entry 1447 in the three-prime certificates modulo 17. -/
def o17_1447 : Panels.Entry := ⟨((-149,118,170),(-82,-226,85),(190,-5,170)),2,1,4⟩
/-- Rotation entry 1448 in the three-prime certificates modulo 17. -/
def o17_1448 : Panels.Entry := ⟨((-85,-82,226),(170,-190,-5),(170,149,118)),2,6,17⟩
/-- Rotation entry 1449 in the three-prime certificates modulo 17. -/
def o17_1449 : Panels.Entry := ⟨((107,-26,230),(-50,-250,-5),(-226,43,110)),3,4,7⟩
/-- Rotation entry 1450 in the three-prime certificates modulo 17. -/
def o17_1450 : Panels.Entry := ⟨((85,-34,238),(-70,-245,-10),(-230,62,91)),3,5,6⟩
/-- Rotation entry 1451 in the three-prime certificates modulo 17. -/
def o17_1451 : Panels.Entry := ⟨((-155,-70,190),(-190,133,-106),(70,206,133)),3,5,12⟩
/-- Rotation entry 1452 in the three-prime certificates modulo 17. -/
def o17_1452 : Panels.Entry := ⟨((155,110,170),(170,-187,-34),(110,134,-187)),1,6,4⟩
/-- Rotation entry 1453 in the three-prime certificates modulo 17. -/
def o17_1453 : Panels.Entry := ⟨((149,118,170),(82,-226,85),(190,5,-170)),3,4,1⟩
/-- Rotation entry 1454 in the three-prime certificates modulo 17. -/
def o17_1454 : Panels.Entry := ⟨((-85,142,194),(-170,-181,58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 1455 in the three-prime certificates modulo 17. -/
def o17_1455 : Panels.Entry := ⟨((-155,110,170),(-170,-187,-34),(-110,134,-187)),4,6,1⟩
/-- Rotation entry 1456 in the three-prime certificates modulo 17. -/
def o17_1456 : Panels.Entry := ⟨((203,154,10),(146,-197,70),(-50,50,245)),4,1,14⟩
/-- Rotation entry 1457 in the three-prime certificates modulo 17. -/
def o17_1457 : Panels.Entry := ⟨((-85,-194,142),(-170,155,110),(170,58,181)),4,6,18⟩
/-- Rotation entry 1458 in the three-prime certificates modulo 17. -/
def o17_1458 : Panels.Entry := ⟨((-15,36,252),(180,-177,36),(-180,-180,15)),0,6,12⟩
/-- Rotation entry 1459 in the three-prime certificates modulo 17. -/
def o17_1459 : Panels.Entry := ⟨((245,34,-62),(-10,238,91),(70,-85,230)),4,6,2⟩
/-- Rotation entry 1460 in the three-prime certificates modulo 17. -/
def o17_1460 : Panels.Entry := ⟨((-155,-14,202),(-190,98,-139),(-70,-235,-70)),1,6,15⟩
/-- Rotation entry 1461 in the three-prime certificates modulo 17. -/
def o17_1461 : Panels.Entry := ⟨((5,110,230),(254,-22,5),(22,229,-110)),1,4,7⟩
/-- Rotation entry 1462 in the three-prime certificates modulo 17. -/
def o17_1462 : Panels.Entry := ⟨((149,118,170),(82,-226,85),(-190,-5,170)),3,4,1⟩
/-- Rotation entry 1463 in the three-prime certificates modulo 17. -/
def o17_1463 : Panels.Entry := ⟨((187,-34,170),(134,187,-110),(110,-170,-155)),4,1,3⟩
/-- Rotation entry 1464 in the three-prime certificates modulo 17. -/
def o17_1464 : Panels.Entry := ⟨((-133,106,190),(206,133,70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 1465 in the three-prime certificates modulo 17. -/
def o17_1465 : Panels.Entry := ⟨((37,166,190),(-250,50,5),(-34,-187,170)),1,1,9⟩
/-- Rotation entry 1466 in the three-prime certificates modulo 17. -/
def o17_1466 : Panels.Entry := ⟨((245,-70,-10),(62,230,-91),(34,85,238)),1,3,15⟩
/-- Rotation entry 1467 in the three-prime certificates modulo 17. -/
def o17_1467 : Panels.Entry := ⟨((5,-250,50),(110,-43,-226),(230,26,107)),1,6,11⟩
/-- Rotation entry 1468 in the three-prime certificates modulo 17. -/
def o17_1468 : Panels.Entry := ⟨((181,58,170),(110,155,-170),(-142,194,85)),2,1,1⟩
/-- Rotation entry 1469 in the three-prime certificates modulo 17. -/
def o17_1469 : Panels.Entry := ⟨((-91,-10,238),(-230,70,-85),(62,245,34)),2,3,1⟩
/-- Rotation entry 1470 in the three-prime certificates modulo 17. -/
def o17_1470 : Panels.Entry := ⟨((-155,-110,170),(-170,187,-34),(110,134,187)),2,5,4⟩
/-- Rotation entry 1471 in the three-prime certificates modulo 17. -/
def o17_1471 : Panels.Entry := ⟨((203,-50,146),(154,50,-197),(-10,-245,-70)),3,3,14⟩
/-- Rotation entry 1472 in the three-prime certificates modulo 17. -/
def o17_1472 : Panels.Entry := ⟨((155,-14,202),(190,98,-139),(70,-235,-70)),4,6,10⟩
/-- Rotation entry 1473 in the three-prime certificates modulo 17. -/
def o17_1473 : Panels.Entry := ⟨((135,-180,-120),(216,120,63),(12,-135,216)),0,2,9⟩
/-- Rotation entry 1474 in the three-prime certificates modulo 17. -/
def o17_1474 : Panels.Entry := ⟨((-149,-190,82),(-170,170,85),(118,5,226)),3,3,5⟩
/-- Rotation entry 1475 in the three-prime certificates modulo 17. -/
def o17_1475 : Panels.Entry := ⟨((181,110,142),(58,155,-194),(170,-170,-85)),3,3,10⟩
/-- Rotation entry 1476 in the three-prime certificates modulo 17. -/
def o17_1476 : Panels.Entry := ⟨((-107,-26,230),(50,-250,-5),(226,43,110)),2,1,6⟩
/-- Rotation entry 1477 in the three-prime certificates modulo 17. -/
def o17_1477 : Panels.Entry := ⟨((-177,-36,180),(-180,-15,-180),(-36,252,15)),0,1,9⟩
/-- Rotation entry 1478 in the three-prime certificates modulo 17. -/
def o17_1478 : Panels.Entry := ⟨((245,10,70),(50,154,-197),(-50,203,146)),4,6,13⟩
/-- Rotation entry 1479 in the three-prime certificates modulo 17. -/
def o17_1479 : Panels.Entry := ⟨((39,0,252),(252,0,-39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 1480 in the three-prime certificates modulo 17. -/
def o17_1480 : Panels.Entry := ⟨((-39,0,252),(-252,0,-39),(0,-255,0)),0,3,3⟩
/-- Rotation entry 1481 in the three-prime certificates modulo 17. -/
def o17_1481 : Panels.Entry := ⟨((-5,-250,50),(-110,-43,-226),(-230,26,107)),4,6,14⟩
/-- Rotation entry 1482 in the three-prime certificates modulo 17. -/
def o17_1482 : Panels.Entry := ⟨((245,-70,10),(50,146,-203),(50,197,154)),2,6,16⟩
/-- Rotation entry 1483 in the three-prime certificates modulo 17. -/
def o17_1483 : Panels.Entry := ⟨((-135,-180,-120),(-216,120,63),(-12,-135,216)),0,3,16⟩
/-- Rotation entry 1484 in the three-prime certificates modulo 17. -/
def o17_1484 : Panels.Entry := ⟨((-135,120,180),(-204,0,-153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 1485 in the three-prime certificates modulo 17. -/
def o17_1485 : Panels.Entry := ⟨((-85,-34,238),(70,-245,-10),(230,62,91)),2,5,7⟩
/-- Rotation entry 1486 in the three-prime certificates modulo 17. -/
def o17_1486 : Panels.Entry := ⟨((155,-70,190),(190,133,-106),(-70,206,133)),2,5,13⟩
/-- Rotation entry 1487 in the three-prime certificates modulo 17. -/
def o17_1487 : Panels.Entry := ⟨((85,-82,226),(-170,-190,-5),(-170,149,118)),3,6,17⟩
/-- Rotation entry 1488 in the three-prime certificates modulo 17. -/
def o17_1488 : Panels.Entry := ⟨((-245,-34,62),(-70,85,-230),(-10,238,91)),4,6,2⟩
/-- Rotation entry 1489 in the three-prime certificates modulo 17. -/
def o17_1489 : Panels.Entry := ⟨((-203,154,10),(-146,-197,70),(50,50,245)),1,4,11⟩
/-- Rotation entry 1490 in the three-prime certificates modulo 17. -/
def o17_1490 : Panels.Entry := ⟨((-149,118,170),(-82,-226,85),(-190,5,-170)),2,1,4⟩
/-- Rotation entry 1491 in the three-prime certificates modulo 17. -/
def o17_1491 : Panels.Entry := ⟨((-187,-34,170),(-134,187,-110),(-110,-170,-155)),1,4,2⟩
/-- Rotation entry 1492 in the three-prime certificates modulo 17. -/
def o17_1492 : Panels.Entry := ⟨((133,106,190),(-206,133,70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 1493 in the three-prime certificates modulo 17. -/
def o17_1493 : Panels.Entry := ⟨((-5,110,230),(-254,-22,5),(-22,229,-110)),4,1,6⟩
/-- Rotation entry 1494 in the three-prime certificates modulo 17. -/
def o17_1494 : Panels.Entry := ⟨((85,142,194),(170,-181,58),(170,110,-155)),2,6,18⟩
/-- Rotation entry 1495 in the three-prime certificates modulo 17. -/
def o17_1495 : Panels.Entry := ⟨((85,-194,142),(170,155,110),(-170,58,181)),1,6,18⟩
/-- Rotation entry 1496 in the three-prime certificates modulo 17. -/
def o17_1496 : Panels.Entry := ⟨((-245,34,-62),(10,238,91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 1497 in the three-prime certificates modulo 17. -/
def o17_1497 : Panels.Entry := ⟨((-203,-50,146),(-154,50,-197),(10,-245,-70)),2,2,11⟩
/-- Rotation entry 1498 in the three-prime certificates modulo 17. -/
def o17_1498 : Panels.Entry := ⟨((-37,-190,166),(34,-170,-187),(250,-5,50)),2,3,12⟩
/-- Rotation entry 1499 in the three-prime certificates modulo 17. -/
def o17_1499 : Panels.Entry := ⟨((91,-10,238),(230,70,-85),(-62,245,34)),3,2,4⟩
/-- Rotation entry 1500 in the three-prime certificates modulo 17. -/
def o17_1500 : Panels.Entry := ⟨((-181,58,170),(-110,155,-170),(142,194,85)),3,4,4⟩
/-- Rotation entry 1501 in the three-prime certificates modulo 17. -/
def o17_1501 : Panels.Entry := ⟨((155,-110,170),(170,187,-34),(-110,134,187)),3,5,1⟩
/-- Rotation entry 1502 in the three-prime certificates modulo 17. -/
def o17_1502 : Panels.Entry := ⟨((-245,-70,-10),(-62,230,-91),(-34,85,238)),4,2,10⟩
/-- Rotation entry 1503 in the three-prime certificates modulo 17. -/
def o17_1503 : Panels.Entry := ⟨((-37,166,190),(250,50,5),(34,-187,170)),4,4,16⟩
/-- Rotation entry 1504 in the three-prime certificates modulo 17. -/
def o17_1504 : Panels.Entry := ⟨((177,-36,180),(180,-15,-180),(36,252,15)),0,4,16⟩
/-- Rotation entry 1505 in the three-prime certificates modulo 17. -/
def o17_1505 : Panels.Entry := ⟨((-245,10,70),(-50,154,-197),(50,203,146)),1,6,12⟩
/-- Rotation entry 1506 in the three-prime certificates modulo 17. -/
def o17_1506 : Panels.Entry := ⟨((149,-190,82),(170,170,85),(-118,5,226)),2,2,8⟩
/-- Rotation entry 1507 in the three-prime certificates modulo 17. -/
def o17_1507 : Panels.Entry := ⟨((-245,-70,10),(-50,146,-203),(-50,197,154)),3,6,9⟩
/-- Rotation entry 1508 in the three-prime certificates modulo 17. -/
def o17_1508 : Panels.Entry := ⟨((-181,110,142),(-58,155,-194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 1509 in the three-prime certificates modulo 17. -/
def o17_1509 : Panels.Entry := ⟨((85,226,-82),(-170,118,149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 1510 in the three-prime certificates modulo 17. -/
def o17_1510 : Panels.Entry := ⟨((197,-50,-154),(146,-50,203),(70,245,10)),3,2,6⟩
/-- Rotation entry 1511 in the three-prime certificates modulo 17. -/
def o17_1511 : Panels.Entry := ⟨((177,-36,-180),(180,-15,180),(-36,-252,15)),0,4,15⟩
/-- Rotation entry 1512 in the three-prime certificates modulo 17. -/
def o17_1512 : Panels.Entry := ⟨((135,-72,-204),(120,225,0),(-180,96,-153)),0,6,4⟩
/-- Rotation entry 1513 in the three-prime certificates modulo 17. -/
def o17_1513 : Panels.Entry := ⟨((-229,-22,-110),(22,-254,5),(110,5,-230)),2,1,15⟩
/-- Rotation entry 1514 in the three-prime certificates modulo 17. -/
def o17_1514 : Panels.Entry := ⟨((85,-230,-70),(-238,-91,10),(-34,62,-245)),2,4,18⟩
/-- Rotation entry 1515 in the three-prime certificates modulo 17. -/
def o17_1515 : Panels.Entry := ⟨((-5,118,-226),(170,170,85),(-190,149,82)),2,5,15⟩
/-- Rotation entry 1516 in the three-prime certificates modulo 17. -/
def o17_1516 : Panels.Entry := ⟨((-135,-72,-204),(-120,225,0),(180,96,-153)),0,6,1⟩
/-- Rotation entry 1517 in the three-prime certificates modulo 17. -/
def o17_1517 : Panels.Entry := ⟨((181,58,-170),(110,155,170),(142,-194,85)),1,1,1⟩
/-- Rotation entry 1518 in the three-prime certificates modulo 17. -/
def o17_1518 : Panels.Entry := ⟨((187,-110,-134),(34,-170,187),(170,155,110)),1,2,18⟩
/-- Rotation entry 1519 in the three-prime certificates modulo 17. -/
def o17_1519 : Panels.Entry := ⟨((-91,62,-230),(-10,245,70),(238,34,-85)),2,1,11⟩
/-- Rotation entry 1520 in the three-prime certificates modulo 17. -/
def o17_1520 : Panels.Entry := ⟨((37,34,-250),(-190,170,-5),(-166,-187,-50)),2,4,2⟩
/-- Rotation entry 1521 in the three-prime certificates modulo 17. -/
def o17_1521 : Panels.Entry := ⟨((149,82,-190),(170,85,170),(118,-226,-5)),3,1,8⟩
/-- Rotation entry 1522 in the three-prime certificates modulo 17. -/
def o17_1522 : Panels.Entry := ⟨((85,170,-170),(-194,155,58),(-142,-110,-181)),3,2,16⟩
/-- Rotation entry 1523 in the three-prime certificates modulo 17. -/
def o17_1523 : Panels.Entry := ⟨((-85,-170,-170),(-226,118,-5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 1524 in the three-prime certificates modulo 17. -/
def o17_1524 : Panels.Entry := ⟨((-197,-50,-154),(-146,-50,203),(-70,245,10)),2,3,7⟩
/-- Rotation entry 1525 in the three-prime certificates modulo 17. -/
def o17_1525 : Panels.Entry := ⟨((-177,-36,-180),(-180,-15,180),(36,-252,15)),0,1,10⟩
/-- Rotation entry 1526 in the three-prime certificates modulo 17. -/
def o17_1526 : Panels.Entry := ⟨((-5,-50,-250),(-230,-107,26),(110,-226,43)),2,6,10⟩
/-- Rotation entry 1527 in the three-prime certificates modulo 17. -/
def o17_1527 : Panels.Entry := ⟨((-85,-230,-70),(238,-91,10),(34,62,-245)),3,1,18⟩
/-- Rotation entry 1528 in the three-prime certificates modulo 17. -/
def o17_1528 : Panels.Entry := ⟨((229,-22,-110),(-22,-254,5),(-110,5,-230)),3,4,10⟩
/-- Rotation entry 1529 in the three-prime certificates modulo 17. -/
def o17_1529 : Panels.Entry := ⟨((85,-170,-170),(226,118,-5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 1530 in the three-prime certificates modulo 17. -/
def o17_1530 : Panels.Entry := ⟨((-85,170,-170),(194,155,58),(142,-110,-181)),2,3,9⟩
/-- Rotation entry 1531 in the three-prime certificates modulo 17. -/
def o17_1531 : Panels.Entry := ⟨((-149,82,-190),(-170,85,170),(-118,-226,-5)),2,4,5⟩
/-- Rotation entry 1532 in the three-prime certificates modulo 17. -/
def o17_1532 : Panels.Entry := ⟨((-37,34,-250),(190,170,-5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 1533 in the three-prime certificates modulo 17. -/
def o17_1533 : Panels.Entry := ⟨((91,62,-230),(10,245,70),(-238,34,-85)),3,4,14⟩
/-- Rotation entry 1534 in the three-prime certificates modulo 17. -/
def o17_1534 : Panels.Entry := ⟨((-187,-110,-134),(-34,-170,187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 1535 in the three-prime certificates modulo 17. -/
def o17_1535 : Panels.Entry := ⟨((-181,58,-170),(-110,155,170),(-142,-194,85)),4,4,4⟩
/-- Rotation entry 1536 in the three-prime certificates modulo 17. -/
def o17_1536 : Panels.Entry := ⟨((-5,-50,-250),(-110,226,-43),(230,107,-26)),2,6,10⟩
/-- Rotation entry 1537 in the three-prime certificates modulo 17. -/
def o17_1537 : Panels.Entry := ⟨((255,0,0),(0,-204,-153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 1538 in the three-prime certificates modulo 17. -/
def o17_1538 : Panels.Entry := ⟨((225,0,-120),(-120,0,-225),(0,255,0)),0,0,3⟩
/-- Rotation entry 1539 in the three-prime certificates modulo 17. -/
def o17_1539 : Panels.Entry := ⟨((255,0,0),(0,-225,-120),(0,120,-225)),0,0,17⟩
/-- Rotation entry 1540 in the three-prime certificates modulo 17. -/
def o17_1540 : Panels.Entry := ⟨((5,230,110),(-190,-70,155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 1541 in the three-prime certificates modulo 17. -/
def o17_1541 : Panels.Entry := ⟨((5,190,170),(-110,155,-170),(230,70,-85)),3,0,4⟩
/-- Rotation entry 1542 in the three-prime certificates modulo 17. -/
def o17_1542 : Panels.Entry := ⟨((-5,230,110),(-170,-85,170),(190,-70,155)),4,0,7⟩
/-- Rotation entry 1543 in the three-prime certificates modulo 17. -/
def o17_1543 : Panels.Entry := ⟨((85,170,170),(-70,190,-155),(230,-5,-110)),4,0,15⟩
/-- Rotation entry 1544 in the three-prime certificates modulo 17. -/
def o17_1544 : Panels.Entry := ⟨((231,108,0),(0,0,-255),(-108,231,0)),0,1,4⟩
/-- Rotation entry 1545 in the three-prime certificates modulo 17. -/
def o17_1545 : Panels.Entry := ⟨((135,180,120),(-204,153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 1546 in the three-prime certificates modulo 17. -/
def o17_1546 : Panels.Entry := ⟨((153,0,204),(-96,-225,72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 1547 in the three-prime certificates modulo 17. -/
def o17_1547 : Panels.Entry := ⟨((177,-180,36),(36,-15,-252),(180,180,15)),0,2,11⟩
/-- Rotation entry 1548 in the three-prime certificates modulo 17. -/
def o17_1548 : Panels.Entry := ⟨((177,180,36),(-180,180,-15),(-36,-15,252)),0,2,13⟩
/-- Rotation entry 1549 in the three-prime certificates modulo 17. -/
def o17_1549 : Panels.Entry := ⟨((225,0,120),(-72,-204,135),(96,-153,-180)),0,4,2⟩
/-- Rotation entry 1550 in the three-prime certificates modulo 17. -/
def o17_1550 : Panels.Entry := ⟨((63,216,120),(-120,135,-180),(216,12,-135)),0,4,11⟩
/-- Rotation entry 1551 in the three-prime certificates modulo 17. -/
def o17_1551 : Panels.Entry := ⟨((135,120,180),(-216,63,120),(-12,216,-135)),0,4,14⟩
/-- Rotation entry 1552 in the three-prime certificates modulo 17. -/
def o17_1552 : Panels.Entry := ⟨((135,12,216),(-120,216,63),(180,135,-120)),0,5,8⟩
/-- Rotation entry 1553 in the three-prime certificates modulo 17. -/
def o17_1553 : Panels.Entry := ⟨((197,146,-70),(-50,-50,-245),(154,-203,10)),1,1,11⟩
/-- Rotation entry 1554 in the three-prime certificates modulo 17. -/
def o17_1554 : Panels.Entry := ⟨((43,250,-26),(-226,50,107),(110,5,230)),1,2,16⟩
/-- Rotation entry 1555 in the three-prime certificates modulo 17. -/
def o17_1555 : Panels.Entry := ⟨((5,110,230),(-50,226,-107),(250,43,-26)),1,5,7⟩
/-- Rotation entry 1556 in the three-prime certificates modulo 17. -/
def o17_1556 : Panels.Entry := ⟨((107,50,226),(-230,-5,110),(26,-250,43)),2,2,9⟩
/-- Rotation entry 1557 in the three-prime certificates modulo 17. -/
def o17_1557 : Panels.Entry := ⟨((59,-70,238),(70,-230,-85),(238,85,-34)),2,3,4⟩
/-- Rotation entry 1558 in the three-prime certificates modulo 17. -/
def o17_1558 : Panels.Entry := ⟨((139,70,-202),(-98,235,14),(190,70,155)),2,3,5⟩
/-- Rotation entry 1559 in the three-prime certificates modulo 17. -/
def o17_1559 : Panels.Entry := ⟨((181,-142,-110),(-58,-194,155),(170,85,170)),3,1,12⟩
/-- Rotation entry 1560 in the three-prime certificates modulo 17. -/
def o17_1560 : Panels.Entry := ⟨((85,230,70),(-238,91,-10),(-34,-62,245)),3,1,18⟩
/-- Rotation entry 1561 in the three-prime certificates modulo 17. -/
def o17_1561 : Panels.Entry := ⟨((197,-146,-70),(-50,50,-245),(154,203,10)),3,4,13⟩
/-- Rotation entry 1562 in the three-prime certificates modulo 17. -/
def o17_1562 : Panels.Entry := ⟨((235,14,-98),(-70,-155,-190),(70,-202,139)),3,5,11⟩
/-- Rotation entry 1563 in the three-prime certificates modulo 17. -/
def o17_1563 : Panels.Entry := ⟨((235,-70,-70),(-98,-190,-139),(14,-155,202)),4,2,5⟩
/-- Rotation entry 1564 in the three-prime certificates modulo 17. -/
def o17_1564 : Panels.Entry := ⟨((85,-70,230),(-34,-245,-62),(238,-10,-91)),4,2,18⟩
/-- Rotation entry 1565 in the three-prime certificates modulo 17. -/
def o17_1565 : Panels.Entry := ⟨((149,118,-170),(82,-226,-85),(190,5,170)),4,4,1⟩
/-- Rotation entry 1566 in the three-prime certificates modulo 17. -/
def o17_1566 : Panels.Entry := ⟨((229,-22,110),(-22,-254,-5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 1567 in the three-prime certificates modulo 17. -/
def o17_1567 : Panels.Entry := ⟨((85,170,170),(-170,170,-85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 1568 in the three-prime certificates modulo 17. -/
def o17_1568 : Panels.Entry := ⟨((255,0,0),(0,204,-153),(0,153,204)),0,5,0⟩
/-- Rotation entry 1569 in the three-prime certificates modulo 17. -/
def o17_1569 : Panels.Entry := ⟨((187,34,170),(170,-85,-170),(-34,-238,85)),2,4,0⟩
/-- Rotation entry 1570 in the three-prime certificates modulo 17. -/
def o17_1570 : Panels.Entry := ⟨((85,170,-170),(-238,85,-34),(34,170,187)),3,2,0⟩
/-- Rotation entry 1571 in the three-prime certificates modulo 17. -/
def o17_1571 : Panels.Entry := ⟨((-85,170,170),(-70,155,-190),(230,110,5)),1,0,13⟩
/-- Rotation entry 1572 in the three-prime certificates modulo 17. -/
def o17_1572 : Panels.Entry := ⟨((155,-190,70),(110,5,-230),(170,170,85)),2,0,15⟩
/-- Rotation entry 1573 in the three-prime certificates modulo 17. -/
def o17_1573 : Panels.Entry := ⟨((85,230,70),(170,-5,-190),(170,-110,155)),3,0,18⟩
/-- Rotation entry 1574 in the three-prime certificates modulo 17. -/
def o17_1574 : Panels.Entry := ⟨((225,120,0),(96,-180,-153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 1575 in the three-prime certificates modulo 17. -/
def o17_1575 : Panels.Entry := ⟨((15,180,180),(-252,36,-15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 1576 in the three-prime certificates modulo 17. -/
def o17_1576 : Panels.Entry := ⟨((37,166,190),(-34,-187,170),(-250,50,5)),1,1,9⟩
/-- Rotation entry 1577 in the three-prime certificates modulo 17. -/
def o17_1577 : Panels.Entry := ⟨((-85,170,170),(-226,-118,5),(82,-149,190)),1,1,10⟩
/-- Rotation entry 1578 in the three-prime certificates modulo 17. -/
def o17_1578 : Panels.Entry := ⟨((-91,62,230),(10,-245,70),(238,34,85)),1,1,12⟩
/-- Rotation entry 1579 in the three-prime certificates modulo 17. -/
def o17_1579 : Panels.Entry := ⟨((91,10,238),(-230,70,85),(-62,-245,34)),1,2,1⟩
/-- Rotation entry 1580 in the three-prime certificates modulo 17. -/
def o17_1580 : Panels.Entry := ⟨((139,190,-98),(202,-155,-14),(70,70,235)),1,2,12⟩
/-- Rotation entry 1581 in the three-prime certificates modulo 17. -/
def o17_1581 : Panels.Entry := ⟨((235,70,70),(98,-190,-139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 1582 in the three-prime certificates modulo 17. -/
def o17_1582 : Panels.Entry := ⟨((85,-170,170),(194,-58,-155),(142,181,110)),2,1,14⟩
/-- Rotation entry 1583 in the three-prime certificates modulo 17. -/
def o17_1583 : Panels.Entry := ⟨((-5,170,190),(-226,85,-82),(118,170,-149)),3,3,2⟩
/-- Rotation entry 1584 in the three-prime certificates modulo 17. -/
def o17_1584 : Panels.Entry := ⟨((235,-70,70),(-98,-190,139),(-14,155,202)),3,3,6⟩
/-- Rotation entry 1585 in the three-prime certificates modulo 17. -/
def o17_1585 : Panels.Entry := ⟨((187,170,34),(166,-190,37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 1586 in the three-prime certificates modulo 17. -/
def o17_1586 : Panels.Entry := ⟨((181,110,142),(170,-170,-85),(-58,-155,194)),3,3,10⟩
/-- Rotation entry 1587 in the three-prime certificates modulo 17. -/
def o17_1587 : Panels.Entry := ⟨((43,110,226),(-250,-5,50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 1588 in the three-prime certificates modulo 17. -/
def o17_1588 : Panels.Entry := ⟨((43,26,250),(110,-230,5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 1589 in the three-prime certificates modulo 17. -/
def o17_1589 : Panels.Entry := ⟨((-85,170,170),(170,-85,170),(170,170,-85)),1,0,0⟩
/-- Rotation entry 1590 in the three-prime certificates modulo 17. -/
def o17_1590 : Panels.Entry := ⟨((153,204,0),(204,-153,0),(0,0,-255)),0,1,0⟩
/-- Rotation entry 1591 in the three-prime certificates modulo 17. -/
def o17_1591 : Panels.Entry := ⟨((63,120,-216),(-216,135,12),(120,180,135)),0,2,10⟩
/-- Rotation entry 1592 in the three-prime certificates modulo 17. -/
def o17_1592 : Panels.Entry := ⟨((229,-110,22),(-110,-230,-5),(22,-5,-254)),1,2,14⟩
/-- Rotation entry 1593 in the three-prime certificates modulo 17. -/
def o17_1593 : Panels.Entry := ⟨((203,10,-154),(-146,-70,-197),(-50,245,-50)),3,3,15⟩
/-- Rotation entry 1594 in the three-prime certificates modulo 17. -/
def o17_1594 : Panels.Entry := ⟨((255,0,0),(0,225,-120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 1595 in the three-prime certificates modulo 17. -/
def o17_1595 : Panels.Entry := ⟨((177,-36,180),(180,-15,-180),(-36,-252,-15)),0,4,16⟩
/-- Rotation entry 1596 in the three-prime certificates modulo 17. -/
def o17_1596 : Panels.Entry := ⟨((85,-170,170),(-170,-170,-85),(-170,85,170)),2,0,0⟩
/-- Rotation entry 1597 in the three-prime certificates modulo 17. -/
def o17_1597 : Panels.Entry := ⟨((5,-230,110),(-190,70,155),(170,85,170)),3,0,8⟩
/-- Rotation entry 1598 in the three-prime certificates modulo 17. -/
def o17_1598 : Panels.Entry := ⟨((39,252,0),(252,-39,0),(0,0,255)),0,1,1⟩
/-- Rotation entry 1599 in the three-prime certificates modulo 17. -/
def o17_1599 : Panels.Entry := ⟨((15,-180,180),(-252,-36,-15),(-36,177,180)),0,1,7⟩
/-- Rotation entry 1600 in the three-prime certificates modulo 17. -/
def o17_1600 : Panels.Entry := ⟨((135,180,120),(216,-120,-63),(12,135,-216)),0,3,16⟩
/-- Rotation entry 1601 in the three-prime certificates modulo 17. -/
def o17_1601 : Panels.Entry := ⟨((203,146,50),(154,-197,-50),(-10,-70,245)),1,4,15⟩
/-- Rotation entry 1602 in the three-prime certificates modulo 17. -/
def o17_1602 : Panels.Entry := ⟨((187,34,170),(-34,-238,85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 1603 in the three-prime certificates modulo 17. -/
def o17_1603 : Panels.Entry := ⟨((85,-34,238),(-170,-187,34),(170,-170,-85)),3,5,0⟩
/-- Rotation entry 1604 in the three-prime certificates modulo 17. -/
def o17_1604 : Panels.Entry := ⟨((155,-70,-190),(-170,85,-170),(110,230,5)),1,0,14⟩
/-- Rotation entry 1605 in the three-prime certificates modulo 17. -/
def o17_1605 : Panels.Entry := ⟨((155,170,-110),(-190,170,-5),(-70,-85,-230)),2,0,2⟩
/-- Rotation entry 1606 in the three-prime certificates modulo 17. -/
def o17_1606 : Panels.Entry := ⟨((245,50,-50),(-50,250,5),(-50,-5,-250)),2,0,6⟩
/-- Rotation entry 1607 in the three-prime certificates modulo 17. -/
def o17_1607 : Panels.Entry := ⟨((85,-170,170),(-70,-190,-155),(230,5,-110)),2,0,9⟩
/-- Rotation entry 1608 in the three-prime certificates modulo 17. -/
def o17_1608 : Panels.Entry := ⟨((155,70,-190),(-170,-85,-170),(110,-230,5)),3,0,12⟩
/-- Rotation entry 1609 in the three-prime certificates modulo 17. -/
def o17_1609 : Panels.Entry := ⟨((153,0,204),(-96,225,72),(180,120,-135)),0,2,5⟩
/-- Rotation entry 1610 in the three-prime certificates modulo 17. -/
def o17_1610 : Panels.Entry := ⟨((225,120,0),(-96,180,153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 1611 in the three-prime certificates modulo 17. -/
def o17_1611 : Panels.Entry := ⟨((153,-180,96),(0,120,225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 1612 in the three-prime certificates modulo 17. -/
def o17_1612 : Panels.Entry := ⟨((235,70,70),(-98,190,139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 1613 in the three-prime certificates modulo 17. -/
def o17_1613 : Panels.Entry := ⟨((203,-10,-154),(-146,70,-197),(-50,-245,-50)),1,3,9⟩
/-- Rotation entry 1614 in the three-prime certificates modulo 17. -/
def o17_1614 : Panels.Entry := ⟨((107,50,-226),(-26,250,43),(230,5,110)),1,3,10⟩
/-- Rotation entry 1615 in the three-prime certificates modulo 17. -/
def o17_1615 : Panels.Entry := ⟨((245,62,-34),(-70,230,-85),(-10,-91,-238)),1,5,4⟩
/-- Rotation entry 1616 in the three-prime certificates modulo 17. -/
def o17_1616 : Panels.Entry := ⟨((235,-98,-14),(-70,-190,155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 1617 in the three-prime certificates modulo 17. -/
def o17_1617 : Panels.Entry := ⟨((-5,190,170),(50,-166,187),(250,37,-34)),2,5,1⟩
/-- Rotation entry 1618 in the three-prime certificates modulo 17. -/
def o17_1618 : Panels.Entry := ⟨((187,-34,-170),(-134,-187,-110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 1619 in the three-prime certificates modulo 17. -/
def o17_1619 : Panels.Entry := ⟨((245,10,-70),(34,-238,85),(-62,-91,-230)),3,1,14⟩
/-- Rotation entry 1620 in the three-prime certificates modulo 17. -/
def o17_1620 : Panels.Entry := ⟨((187,50,166),(34,-250,37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 1621 in the three-prime certificates modulo 17. -/
def o17_1621 : Panels.Entry := ⟨((107,-50,-226),(-26,-250,43),(230,-5,110)),3,3,16⟩
/-- Rotation entry 1622 in the three-prime certificates modulo 17. -/
def o17_1622 : Panels.Entry := ⟨((135,-120,180),(-216,-63,120),(-12,-216,-135)),0,1,12⟩
/-- Rotation entry 1623 in the three-prime certificates modulo 17. -/
def o17_1623 : Panels.Entry := ⟨((231,-108,0),(0,0,-255),(-108,-231,0)),0,4,1⟩
/-- Rotation entry 1624 in the three-prime certificates modulo 17. -/
def o17_1624 : Panels.Entry := ⟨((229,-22,-110),(22,254,-5),(110,-5,230)),3,4,10⟩
/-- Rotation entry 1625 in the three-prime certificates modulo 17. -/
def o17_1625 : Panels.Entry := ⟨((153,204,0),(0,0,255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 1626 in the three-prime certificates modulo 17. -/
def o17_1626 : Panels.Entry := ⟨((135,180,-120),(72,96,225),(204,-153,0)),0,1,15⟩
/-- Rotation entry 1627 in the three-prime certificates modulo 17. -/
def o17_1627 : Panels.Entry := ⟨((245,-70,-10),(-10,-70,245),(-70,-235,-70)),1,0,15⟩
/-- Rotation entry 1628 in the three-prime certificates modulo 17. -/
def o17_1628 : Panels.Entry := ⟨((245,70,-10),(-10,70,245),(-70,235,-70)),3,0,9⟩
/-- Rotation entry 1629 in the three-prime certificates modulo 17. -/
def o17_1629 : Panels.Entry := ⟨((63,-216,120),(-120,-135,-180),(216,-12,-135)),0,1,13⟩
/-- Rotation entry 1630 in the three-prime certificates modulo 17. -/
def o17_1630 : Panels.Entry := ⟨((135,-180,120),(-204,-153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 1631 in the three-prime certificates modulo 17. -/
def o17_1631 : Panels.Entry := ⟨((155,-190,-70),(-190,-106,-133),(70,133,-206)),1,5,16⟩
/-- Rotation entry 1632 in the three-prime certificates modulo 17. -/
def o17_1632 : Panels.Entry := ⟨((153,0,-204),(180,-120,135),(96,225,72)),0,3,8⟩
/-- Rotation entry 1633 in the three-prime certificates modulo 17. -/
def o17_1633 : Panels.Entry := ⟨((-5,-50,-250),(-50,-245,50),(250,-50,5)),2,0,10⟩
/-- Rotation entry 1634 in the three-prime certificates modulo 17. -/
def o17_1634 : Panels.Entry := ⟨((139,190,-98),(-70,-70,-235),(-202,155,14)),1,2,12⟩
/-- Rotation entry 1635 in the three-prime certificates modulo 17. -/
def o17_1635 : Panels.Entry := ⟨((-5,250,50),(-230,-26,107),(110,-43,226)),2,5,12⟩
/-- Rotation entry 1636 in the three-prime certificates modulo 17. -/
def o17_1636 : Panels.Entry := ⟨((187,34,-170),(170,-85,170),(34,238,85)),1,4,0⟩
/-- Rotation entry 1637 in the three-prime certificates modulo 17. -/
def o17_1637 : Panels.Entry := ⟨((43,-110,226),(-250,5,50),(26,230,107)),1,3,11⟩
/-- Rotation entry 1638 in the three-prime certificates modulo 17. -/
def o17_1638 : Panels.Entry := ⟨((5,-190,170),(-110,-155,-170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 1639 in the three-prime certificates modulo 17. -/
def o17_1639 : Panels.Entry := ⟨((135,-180,-120),(72,-96,225),(204,153,0)),0,4,9⟩
/-- Rotation entry 1640 in the three-prime certificates modulo 17. -/
def o17_1640 : Panels.Entry := ⟨((43,-250,-26),(-226,-50,107),(110,-5,230)),3,2,10⟩
/-- Rotation entry 1641 in the three-prime certificates modulo 17. -/
def o17_1641 : Panels.Entry := ⟨((135,216,-12),(-180,120,135),(-120,63,-216)),0,5,7⟩
/-- Rotation entry 1642 in the three-prime certificates modulo 17. -/
def o17_1642 : Panels.Entry := ⟨((245,50,50),(70,-197,-146),(-10,-154,203)),1,5,5⟩
/-- Rotation entry 1643 in the three-prime certificates modulo 17. -/
def o17_1643 : Panels.Entry := ⟨((37,250,-34),(-190,5,-170),(-166,50,187)),2,2,4⟩
/-- Rotation entry 1644 in the three-prime certificates modulo 17. -/
def o17_1644 : Panels.Entry := ⟨((133,70,206),(190,-155,-70),(106,190,-133)),2,3,8⟩
/-- Rotation entry 1645 in the three-prime certificates modulo 17. -/
def o17_1645 : Panels.Entry := ⟨((187,-50,-166),(-170,-5,-190),(34,250,-37)),2,3,18⟩
/-- Rotation entry 1646 in the three-prime certificates modulo 17. -/
def o17_1646 : Panels.Entry := ⟨((-5,190,170),(-250,-37,34),(-50,166,-187)),2,5,1⟩
/-- Rotation entry 1647 in the three-prime certificates modulo 17. -/
def o17_1647 : Panels.Entry := ⟨((155,-14,-202),(70,-235,70),(190,98,139)),3,5,9⟩
/-- Rotation entry 1648 in the three-prime certificates modulo 17. -/
def o17_1648 : Panels.Entry := ⟨((135,180,-120),(-120,180,135),(-180,15,-180)),0,0,15⟩
/-- Rotation entry 1649 in the three-prime certificates modulo 17. -/
def o17_1649 : Panels.Entry := ⟨((85,170,-170),(-230,5,-110),(70,-190,-155)),3,0,16⟩
/-- Rotation entry 1650 in the three-prime certificates modulo 17. -/
def o17_1650 : Panels.Entry := ⟨((225,-96,72),(0,-153,-204),(-120,-180,135)),0,5,9⟩
/-- Rotation entry 1651 in the three-prime certificates modulo 17. -/
def o17_1651 : Panels.Entry := ⟨((15,252,36),(180,15,-180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 1652 in the three-prime certificates modulo 17. -/
def o17_1652 : Panels.Entry := ⟨((85,-170,170),(-82,149,190),(226,118,5)),2,1,9⟩
/-- Rotation entry 1653 in the three-prime certificates modulo 17. -/
def o17_1653 : Panels.Entry := ⟨((229,110,22),(-110,230,-5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 1654 in the three-prime certificates modulo 17. -/
def o17_1654 : Panels.Entry := ⟨((-135,180,120),(-12,135,-216),(216,120,63)),0,2,9⟩
/-- Rotation entry 1655 in the three-prime certificates modulo 17. -/
def o17_1655 : Panels.Entry := ⟨((-85,170,170),(194,155,-58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 1656 in the three-prime certificates modulo 17. -/
def o17_1656 : Panels.Entry := ⟨((203,-146,50),(154,197,-50),(-10,70,245)),3,1,9⟩
/-- Rotation entry 1657 in the three-prime certificates modulo 17. -/
def o17_1657 : Panels.Entry := ⟨((43,-26,250),(110,230,5),(226,-107,-50)),1,1,14⟩
/-- Rotation entry 1658 in the three-prime certificates modulo 17. -/
def o17_1658 : Panels.Entry := ⟨((177,36,180),(180,15,-180),(-36,252,-15)),0,1,10⟩
/-- Rotation entry 1659 in the three-prime certificates modulo 17. -/
def o17_1659 : Panels.Entry := ⟨((225,0,120),(-72,204,135),(96,153,-180)),0,1,2⟩
/-- Rotation entry 1660 in the three-prime certificates modulo 17. -/
def o17_1660 : Panels.Entry := ⟨((85,-170,-170),(-238,-85,-34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 1661 in the three-prime certificates modulo 17. -/
def o17_1661 : Panels.Entry := ⟨((187,-34,170),(-34,238,85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 1662 in the three-prime certificates modulo 17. -/
def o17_1662 : Panels.Entry := ⟨((85,-170,-170),(-230,-5,-110),(70,190,-155)),1,0,10⟩
/-- Rotation entry 1663 in the three-prime certificates modulo 17. -/
def o17_1663 : Panels.Entry := ⟨((85,-230,-70),(-170,-110,155),(170,5,190)),2,0,18⟩
/-- Rotation entry 1664 in the three-prime certificates modulo 17. -/
def o17_1664 : Panels.Entry := ⟨((155,-170,110),(-70,85,230),(190,170,-5)),3,0,3⟩
/-- Rotation entry 1665 in the three-prime certificates modulo 17. -/
def o17_1665 : Panels.Entry := ⟨((155,-170,-110),(-190,-170,-5),(-70,85,-230)),4,0,2⟩
/-- Rotation entry 1666 in the three-prime certificates modulo 17. -/
def o17_1666 : Panels.Entry := ⟨((63,-216,120),(120,135,180),(216,-12,-135)),0,1,13⟩
/-- Rotation entry 1667 in the three-prime certificates modulo 17. -/
def o17_1667 : Panels.Entry := ⟨((153,-96,-180),(-204,-72,-135),(0,-225,120)),0,1,18⟩
/-- Rotation entry 1668 in the three-prime certificates modulo 17. -/
def o17_1668 : Panels.Entry := ⟨((231,0,108),(0,255,0),(108,0,-231)),0,2,3⟩
/-- Rotation entry 1669 in the three-prime certificates modulo 17. -/
def o17_1669 : Panels.Entry := ⟨((63,-120,-216),(-216,-135,12),(120,-180,135)),0,2,16⟩
/-- Rotation entry 1670 in the three-prime certificates modulo 17. -/
def o17_1670 : Panels.Entry := ⟨((135,-204,-72),(-180,-153,96),(120,0,225)),0,5,3⟩
/-- Rotation entry 1671 in the three-prime certificates modulo 17. -/
def o17_1671 : Panels.Entry := ⟨((15,36,-252),(-180,-177,-36),(180,-180,-15)),0,5,14⟩
/-- Rotation entry 1672 in the three-prime certificates modulo 17. -/
def o17_1672 : Panels.Entry := ⟨((225,96,-72),(0,153,204),(120,-180,135)),0,5,16⟩
/-- Rotation entry 1673 in the three-prime certificates modulo 17. -/
def o17_1673 : Panels.Entry := ⟨((135,-216,-12),(-180,-120,135),(-120,-63,-216)),0,6,5⟩
/-- Rotation entry 1674 in the three-prime certificates modulo 17. -/
def o17_1674 : Panels.Entry := ⟨((245,-10,-70),(34,238,85),(-62,91,-230)),1,4,12⟩
/-- Rotation entry 1675 in the three-prime certificates modulo 17. -/
def o17_1675 : Panels.Entry := ⟨((235,70,-70),(-98,190,-139),(14,155,202)),2,2,7⟩
/-- Rotation entry 1676 in the three-prime certificates modulo 17. -/
def o17_1676 : Panels.Entry := ⟨((43,-110,-226),(26,230,-107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 1677 in the three-prime certificates modulo 17. -/
def o17_1677 : Panels.Entry := ⟨((91,10,-238),(-62,-245,-34),(230,-70,85)),2,3,1⟩
/-- Rotation entry 1678 in the three-prime certificates modulo 17. -/
def o17_1678 : Panels.Entry := ⟨((245,-34,-62),(10,238,-91),(70,85,230)),2,5,2⟩
/-- Rotation entry 1679 in the three-prime certificates modulo 17. -/
def o17_1679 : Panels.Entry := ⟨((155,-58,-194),(-110,181,-142),(170,170,85)),2,5,8⟩
/-- Rotation entry 1680 in the three-prime certificates modulo 17. -/
def o17_1680 : Panels.Entry := ⟨((235,98,-14),(-70,190,155),(-70,139,-202)),3,6,16⟩
/-- Rotation entry 1681 in the three-prime certificates modulo 17. -/
def o17_1681 : Panels.Entry := ⟨((187,170,-34),(50,-5,250),(166,-190,-37)),4,2,8⟩
/-- Rotation entry 1682 in the three-prime certificates modulo 17. -/
def o17_1682 : Panels.Entry := ⟨((91,-10,-238),(-62,245,-34),(230,70,85)),4,3,4⟩
/-- Rotation entry 1683 in the three-prime certificates modulo 17. -/
def o17_1683 : Panels.Entry := ⟨((107,-26,-230),(-226,43,-110),(50,250,-5)),4,4,8⟩
/-- Rotation entry 1684 in the three-prime certificates modulo 17. -/
def o17_1684 : Panels.Entry := ⟨((85,-238,-34),(-230,-91,62),(-70,10,-245)),4,5,5⟩
/-- Rotation entry 1685 in the three-prime certificates modulo 17. -/
def o17_1685 : Panels.Entry := ⟨((245,70,10),(-50,197,-154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 1686 in the three-prime certificates modulo 17. -/
def o17_1686 : Panels.Entry := ⟨((135,-180,-120),(-120,-180,135),(-180,-15,-180)),0,0,9⟩
/-- Rotation entry 1687 in the three-prime certificates modulo 17. -/
def o17_1687 : Panels.Entry := ⟨((177,-180,36),(-180,-180,-15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 1688 in the three-prime certificates modulo 17. -/
def o17_1688 : Panels.Entry := ⟨((177,180,36),(36,15,-252),(180,-180,15)),0,2,13⟩
/-- Rotation entry 1689 in the three-prime certificates modulo 17. -/
def o17_1689 : Panels.Entry := ⟨((225,-120,0),(-96,-180,153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 1690 in the three-prime certificates modulo 17. -/
def o17_1690 : Panels.Entry := ⟨((153,180,96),(0,-120,225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 1691 in the three-prime certificates modulo 17. -/
def o17_1691 : Panels.Entry := ⟨((153,96,-180),(-204,72,-135),(0,225,120)),0,4,17⟩
/-- Rotation entry 1692 in the three-prime certificates modulo 17. -/
def o17_1692 : Panels.Entry := ⟨((135,-12,216),(-120,-216,63),(180,-135,-120)),0,6,6⟩
/-- Rotation entry 1693 in the three-prime certificates modulo 17. -/
def o17_1693 : Panels.Entry := ⟨((235,-14,-98),(-70,155,-190),(70,202,139)),1,6,13⟩
/-- Rotation entry 1694 in the three-prime certificates modulo 17. -/
def o17_1694 : Panels.Entry := ⟨((181,58,170),(110,155,-170),(142,-194,-85)),2,1,1⟩
/-- Rotation entry 1695 in the three-prime certificates modulo 17. -/
def o17_1695 : Panels.Entry := ⟨((197,-154,-50),(70,10,245),(-146,-203,50)),2,1,7⟩
/-- Rotation entry 1696 in the three-prime certificates modulo 17. -/
def o17_1696 : Panels.Entry := ⟨((139,-70,202),(98,235,14),(190,-70,-155)),3,2,8⟩
/-- Rotation entry 1697 in the three-prime certificates modulo 17. -/
def o17_1697 : Panels.Entry := ⟨((155,-194,-58),(-170,-85,-170),(-110,-142,181)),3,6,8⟩
/-- Rotation entry 1698 in the three-prime certificates modulo 17. -/
def o17_1698 : Panels.Entry := ⟨((155,190,-70),(-190,106,-133),(70,-133,-206)),3,6,10⟩
/-- Rotation entry 1699 in the three-prime certificates modulo 17. -/
def o17_1699 : Panels.Entry := ⟨((139,-70,-202),(-98,-235,14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 1700 in the three-prime certificates modulo 17. -/
def o17_1700 : Panels.Entry := ⟨((235,70,-70),(70,10,245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 1701 in the three-prime certificates modulo 17. -/
def o17_1701 : Panels.Entry := ⟨((245,-50,-50),(-50,-250,5),(-50,5,-250)),4,0,8⟩
/-- Rotation entry 1702 in the three-prime certificates modulo 17. -/
def o17_1702 : Panels.Entry := ⟨((-5,50,-250),(-50,245,50),(250,50,5)),4,0,16⟩
/-- Rotation entry 1703 in the three-prime certificates modulo 17. -/
def o17_1703 : Panels.Entry := ⟨((85,230,-70),(-170,110,155),(170,-5,190)),4,0,17⟩
/-- Rotation entry 1704 in the three-prime certificates modulo 17. -/
def o17_1704 : Panels.Entry := ⟨((15,-36,-252),(-180,177,-36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 1705 in the three-prime certificates modulo 17. -/
def o17_1705 : Panels.Entry := ⟨((85,70,230),(34,-245,62),(238,10,-91)),2,2,17⟩
/-- Rotation entry 1706 in the three-prime certificates modulo 17. -/
def o17_1706 : Panels.Entry := ⟨((245,-62,-34),(-70,-230,-85),(-10,91,-238)),3,6,1⟩
/-- Rotation entry 1707 in the three-prime certificates modulo 17. -/
def o17_1707 : Panels.Entry := ⟨((43,110,-226),(26,-230,-107),(250,5,50)),4,2,14⟩
/-- Rotation entry 1708 in the three-prime certificates modulo 17. -/
def o17_1708 : Panels.Entry := ⟨((-5,-190,170),(50,166,187),(250,-37,-34)),4,6,4⟩
/-- Rotation entry 1709 in the three-prime certificates modulo 17. -/
def o17_1709 : Panels.Entry := ⟨((235,-70,-70),(70,-10,245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 1710 in the three-prime certificates modulo 17. -/
def o17_1710 : Panels.Entry := ⟨((153,-204,0),(0,0,255),(-204,-153,0)),0,4,0⟩
/-- Rotation entry 1711 in the three-prime certificates modulo 17. -/
def o17_1711 : Panels.Entry := ⟨((-15,-180,-180),(-180,135,-120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 1712 in the three-prime certificates modulo 17. -/
def o17_1712 : Panels.Entry := ⟨((15,-180,-180),(-252,-36,15),(36,-177,180)),0,1,8⟩
/-- Rotation entry 1713 in the three-prime certificates modulo 17. -/
def o17_1713 : Panels.Entry := ⟨((135,-120,-180),(12,216,-135),(-216,-63,-120)),0,1,11⟩
/-- Rotation entry 1714 in the three-prime certificates modulo 17. -/
def o17_1714 : Panels.Entry := ⟨((135,12,-216),(180,135,120),(120,-216,63)),0,6,7⟩
/-- Rotation entry 1715 in the three-prime certificates modulo 17. -/
def o17_1715 : Panels.Entry := ⟨((139,-190,-98),(-70,70,-235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 1716 in the three-prime certificates modulo 17. -/
def o17_1716 : Panels.Entry := ⟨((85,34,238),(-170,187,34),(170,170,-85)),1,6,0⟩
/-- Rotation entry 1717 in the three-prime certificates modulo 17. -/
def o17_1717 : Panels.Entry := ⟨((5,-250,-50),(-250,5,-50),(50,50,-245)),2,0,12⟩
/-- Rotation entry 1718 in the three-prime certificates modulo 17. -/
def o17_1718 : Panels.Entry := ⟨((-5,-190,-170),(-230,-70,85),(-110,155,-170)),3,0,4⟩
/-- Rotation entry 1719 in the three-prime certificates modulo 17. -/
def o17_1719 : Panels.Entry := ⟨((5,-50,-250),(50,-245,50),(250,50,-5)),3,0,15⟩
/-- Rotation entry 1720 in the three-prime certificates modulo 17. -/
def o17_1720 : Panels.Entry := ⟨((-15,-36,-252),(180,177,-36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 1721 in the three-prime certificates modulo 17. -/
def o17_1721 : Panels.Entry := ⟨((149,-118,-170),(82,226,-85),(190,-5,170)),2,1,4⟩
/-- Rotation entry 1722 in the three-prime certificates modulo 17. -/
def o17_1722 : Panels.Entry := ⟨((85,70,230),(-34,245,-62),(238,10,-91)),2,2,17⟩
/-- Rotation entry 1723 in the three-prime certificates modulo 17. -/
def o17_1723 : Panels.Entry := ⟨((5,-190,-170),(-110,-155,170),(-230,70,-85)),2,0,1⟩
/-- Rotation entry 1724 in the three-prime certificates modulo 17. -/
def o17_1724 : Panels.Entry := ⟨((225,-72,96),(120,135,-180),(0,-204,-153)),0,6,14⟩
/-- Rotation entry 1725 in the three-prime certificates modulo 17. -/
def o17_1725 : Panels.Entry := ⟨((37,-250,-34),(-190,-5,-170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 1726 in the three-prime certificates modulo 17. -/
def o17_1726 : Panels.Entry := ⟨((-5,-170,190),(-226,-85,-82),(118,-170,-149)),1,3,2⟩
/-- Rotation entry 1727 in the three-prime certificates modulo 17. -/
def o17_1727 : Panels.Entry := ⟨((-15,180,-180),(-180,-135,-120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 1728 in the three-prime certificates modulo 17. -/
def o17_1728 : Panels.Entry := ⟨((181,58,-170),(110,155,170),(-142,194,-85)),1,1,1⟩
/-- Rotation entry 1729 in the three-prime certificates modulo 17. -/
def o17_1729 : Panels.Entry := ⟨((197,-154,50),(146,203,50),(70,10,-245)),1,1,8⟩
/-- Rotation entry 1730 in the three-prime certificates modulo 17. -/
def o17_1730 : Panels.Entry := ⟨((85,82,-226),(-170,-149,-118),(-170,190,5)),2,6,17⟩
/-- Rotation entry 1731 in the three-prime certificates modulo 17. -/
def o17_1731 : Panels.Entry := ⟨((5,250,-50),(110,43,226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 1732 in the three-prime certificates modulo 17. -/
def o17_1732 : Panels.Entry := ⟨((225,96,72),(0,153,-204),(-120,180,135)),0,6,15⟩
/-- Rotation entry 1733 in the three-prime certificates modulo 17. -/
def o17_1733 : Panels.Entry := ⟨((229,-110,-22),(110,230,-5),(-22,5,-254)),2,3,13⟩
/-- Rotation entry 1734 in the three-prime certificates modulo 17. -/
def o17_1734 : Panels.Entry := ⟨((245,-70,10),(-50,-197,-154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 1735 in the three-prime certificates modulo 17. -/
def o17_1735 : Panels.Entry := ⟨((-5,-250,50),(-230,26,107),(110,43,226)),4,6,14⟩
/-- Rotation entry 1736 in the three-prime certificates modulo 17. -/
def o17_1736 : Panels.Entry := ⟨((-5,-190,-170),(-226,82,-85),(-118,-149,170)),3,1,4⟩
/-- Rotation entry 1737 in the three-prime certificates modulo 17. -/
def o17_1737 : Panels.Entry := ⟨((-85,-170,170),(-70,-155,-190),(230,-110,5)),3,0,11⟩
/-- Rotation entry 1738 in the three-prime certificates modulo 17. -/
def o17_1738 : Panels.Entry := ⟨((15,-252,36),(180,-15,-180),(180,36,177)),0,6,16⟩
/-- Rotation entry 1739 in the three-prime certificates modulo 17. -/
def o17_1739 : Panels.Entry := ⟨((153,-204,0),(204,153,0),(0,0,-255)),0,4,0⟩
/-- Rotation entry 1740 in the three-prime certificates modulo 17. -/
def o17_1740 : Panels.Entry := ⟨((85,34,-238),(170,170,85),(170,-187,34)),2,5,0⟩
/-- Rotation entry 1741 in the three-prime certificates modulo 17. -/
def o17_1741 : Panels.Entry := ⟨((-5,-110,-230),(-190,155,-70),(-170,-170,85)),1,0,7⟩
/-- Rotation entry 1742 in the three-prime certificates modulo 17. -/
def o17_1742 : Panels.Entry := ⟨((-39,0,-252),(-252,0,39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 1743 in the three-prime certificates modulo 17. -/
def o17_1743 : Panels.Entry := ⟨((153,0,-204),(180,120,135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 1744 in the three-prime certificates modulo 17. -/
def o17_1744 : Panels.Entry := ⟨((135,-180,120),(216,120,-63),(12,-135,-216)),0,3,10⟩
/-- Rotation entry 1745 in the three-prime certificates modulo 17. -/
def o17_1745 : Panels.Entry := ⟨((-135,-72,-204),(-180,-96,153),(120,-225,0)),0,6,1⟩
/-- Rotation entry 1746 in the three-prime certificates modulo 17. -/
def o17_1746 : Panels.Entry := ⟨((225,-96,-72),(0,-153,204),(120,180,135)),0,6,10⟩
/-- Rotation entry 1747 in the three-prime certificates modulo 17. -/
def o17_1747 : Panels.Entry := ⟨((-85,34,-238),(70,245,10),(230,-62,-91)),3,5,6⟩
/-- Rotation entry 1748 in the three-prime certificates modulo 17. -/
def o17_1748 : Panels.Entry := ⟨((85,-238,34),(-70,10,245),(-230,-91,-62)),3,6,6⟩
/-- Rotation entry 1749 in the three-prime certificates modulo 17. -/
def o17_1749 : Panels.Entry := ⟨((203,-50,-146),(10,245,-70),(-154,-50,-197)),4,2,13⟩
/-- Rotation entry 1750 in the three-prime certificates modulo 17. -/
def o17_1750 : Panels.Entry := ⟨((-85,-170,-170),(142,110,-181),(194,-155,58)),4,3,15⟩
/-- Rotation entry 1751 in the three-prime certificates modulo 17. -/
def o17_1751 : Panels.Entry := ⟨((187,50,-166),(-170,5,-190),(34,-250,-37)),4,3,17⟩
/-- Rotation entry 1752 in the three-prime certificates modulo 17. -/
def o17_1752 : Panels.Entry := ⟨((-5,-226,-118),(-190,82,-149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 1753 in the three-prime certificates modulo 17. -/
def o17_1753 : Panels.Entry := ⟨((155,58,-194),(-110,-181,-142),(170,-170,85)),4,6,6⟩
/-- Rotation entry 1754 in the three-prime certificates modulo 17. -/
def o17_1754 : Panels.Entry := ⟨((-153,0,-204),(0,255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 1755 in the three-prime certificates modulo 17. -/
def o17_1755 : Panels.Entry := ⟨((-135,-180,-120),(-204,153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 1756 in the three-prime certificates modulo 17. -/
def o17_1756 : Panels.Entry := ⟨((-139,-190,-98),(-202,155,-14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 1757 in the three-prime certificates modulo 17. -/
def o17_1757 : Panels.Entry := ⟨((-85,-70,-230),(-170,190,5),(-170,-155,110)),2,0,17⟩
/-- Rotation entry 1758 in the three-prime certificates modulo 17. -/
def o17_1758 : Panels.Entry := ⟨((-135,-12,-216),(180,135,-120),(120,-216,-63)),0,5,8⟩
/-- Rotation entry 1759 in the three-prime certificates modulo 17. -/
def o17_1759 : Panels.Entry := ⟨((-85,-34,-238),(230,62,-91),(70,-245,10)),1,6,8⟩
/-- Rotation entry 1760 in the three-prime certificates modulo 17. -/
def o17_1760 : Panels.Entry := ⟨((-85,-194,-142),(-170,-58,181),(-170,155,-110)),3,5,17⟩
/-- Rotation entry 1761 in the three-prime certificates modulo 17. -/
def o17_1761 : Panels.Entry := ⟨((-85,82,-226),(170,190,5),(170,-149,-118)),3,6,17⟩
/-- Rotation entry 1762 in the three-prime certificates modulo 17. -/
def o17_1762 : Panels.Entry := ⟨((5,-250,50),(50,50,245),(-250,5,50)),1,0,11⟩
/-- Rotation entry 1763 in the three-prime certificates modulo 17. -/
def o17_1763 : Panels.Entry := ⟨((155,-202,14),(190,139,-98),(70,70,235)),1,5,12⟩
/-- Rotation entry 1764 in the three-prime certificates modulo 17. -/
def o17_1764 : Panels.Entry := ⟨((135,-120,-180),(204,0,153),(-72,-225,96)),0,3,11⟩
/-- Rotation entry 1765 in the three-prime certificates modulo 17. -/
def o17_1765 : Panels.Entry := ⟨((5,170,-190),(250,34,37),(50,-187,-166)),1,5,2⟩
/-- Rotation entry 1766 in the three-prime certificates modulo 17. -/
def o17_1766 : Panels.Entry := ⟨((-85,-34,-238),(70,-245,10),(230,62,-91)),1,6,8⟩
/-- Rotation entry 1767 in the three-prime certificates modulo 17. -/
def o17_1767 : Panels.Entry := ⟨((15,-180,-180),(180,-120,135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 1768 in the three-prime certificates modulo 17. -/
def o17_1768 : Panels.Entry := ⟨((-85,-170,170),(170,85,170),(170,-170,-85)),3,0,0⟩
/-- Rotation entry 1769 in the three-prime certificates modulo 17. -/
def o17_1769 : Panels.Entry := ⟨((187,-110,134),(-34,170,187),(-170,-155,110)),2,3,17⟩
/-- Rotation entry 1770 in the three-prime certificates modulo 17. -/
def o17_1770 : Panels.Entry := ⟨((-15,-36,-252),(-180,180,-15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 1771 in the three-prime certificates modulo 17. -/
def o17_1771 : Panels.Entry := ⟨((155,170,110),(-58,170,-181),(194,-85,-142)),1,3,3⟩
/-- Rotation entry 1772 in the three-prime certificates modulo 17. -/
def o17_1772 : Panels.Entry := ⟨((-5,-230,-110),(-254,-5,22),(-22,110,-229)),1,3,6⟩
/-- Rotation entry 1773 in the three-prime certificates modulo 17. -/
def o17_1773 : Panels.Entry := ⟨((245,-34,62),(-10,-238,-91),(70,85,-230)),1,6,3⟩
/-- Rotation entry 1774 in the three-prime certificates modulo 17. -/
def o17_1774 : Panels.Entry := ⟨((187,-34,-170),(170,85,170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 1775 in the three-prime certificates modulo 17. -/
def o17_1775 : Panels.Entry := ⟨((139,-98,-190),(202,-14,155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 1776 in the three-prime certificates modulo 17. -/
def o17_1776 : Panels.Entry := ⟨((-5,190,-170),(-230,70,85),(-110,-155,-170)),1,0,1⟩
/-- Rotation entry 1777 in the three-prime certificates modulo 17. -/
def o17_1777 : Panels.Entry := ⟨((135,120,-180),(204,0,153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 1778 in the three-prime certificates modulo 17. -/
def o17_1778 : Panels.Entry := ⟨((-15,36,-252),(-180,-180,-15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 1779 in the three-prime certificates modulo 17. -/
def o17_1779 : Panels.Entry := ⟨((135,204,-72),(-180,153,96),(120,0,225)),0,6,3⟩
/-- Rotation entry 1780 in the three-prime certificates modulo 17. -/
def o17_1780 : Panels.Entry := ⟨((229,22,-110),(22,-254,-5),(110,5,230)),1,1,16⟩
/-- Rotation entry 1781 in the three-prime certificates modulo 17. -/
def o17_1781 : Panels.Entry := ⟨((-5,230,-110),(-254,5,22),(-22,-110,-229)),3,3,8⟩
/-- Rotation entry 1782 in the three-prime certificates modulo 17. -/
def o17_1782 : Panels.Entry := ⟨((-139,-202,-70),(-98,-14,235),(190,-155,70)),1,1,7⟩
/-- Rotation entry 1783 in the three-prime certificates modulo 17. -/
def o17_1783 : Panels.Entry := ⟨((-37,-250,-34),(-190,5,170),(166,-50,187)),1,3,4⟩
/-- Rotation entry 1784 in the three-prime certificates modulo 17. -/
def o17_1784 : Panels.Entry := ⟨((155,14,-202),(70,235,70),(190,-98,139)),1,6,15⟩
/-- Rotation entry 1785 in the three-prime certificates modulo 17. -/
def o17_1785 : Panels.Entry := ⟨((197,70,-146),(154,-10,203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 1786 in the three-prime certificates modulo 17. -/
def o17_1786 : Panels.Entry := ⟨((5,-170,-190),(230,85,-70),(110,-170,155)),3,0,2⟩
/-- Rotation entry 1787 in the three-prime certificates modulo 17. -/
def o17_1787 : Panels.Entry := ⟨((181,-110,142),(170,170,-85),(-58,155,194)),1,3,16⟩
/-- Rotation entry 1788 in the three-prime certificates modulo 17. -/
def o17_1788 : Panels.Entry := ⟨((-5,-110,230),(-250,-43,-26),(50,-226,-107)),2,6,8⟩
/-- Rotation entry 1789 in the three-prime certificates modulo 17. -/
def o17_1789 : Panels.Entry := ⟨((107,-50,226),(-230,5,110),(26,250,43)),4,2,15⟩
/-- Rotation entry 1790 in the three-prime certificates modulo 17. -/
def o17_1790 : Panels.Entry := ⟨((-135,-180,120),(12,135,216),(216,-120,63)),0,2,15⟩
/-- Rotation entry 1791 in the three-prime certificates modulo 17. -/
def o17_1791 : Panels.Entry := ⟨((-187,-166,-50),(-34,-37,250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 1792 in the three-prime certificates modulo 17. -/
def o17_1792 : Panels.Entry := ⟨((-85,-238,34),(-170,85,170),(-170,34,-187)),2,6,0⟩
/-- Rotation entry 1793 in the three-prime certificates modulo 17. -/
def o17_1793 : Panels.Entry := ⟨((91,-230,62),(-10,-70,-245),(-238,-85,34)),2,3,16⟩
/-- Rotation entry 1794 in the three-prime certificates modulo 17. -/
def o17_1794 : Panels.Entry := ⟨((155,170,110),(-70,-85,230),(190,-170,-5)),1,0,3⟩
/-- Rotation entry 1795 in the three-prime certificates modulo 17. -/
def o17_1795 : Panels.Entry := ⟨((231,0,108),(0,-255,0),(108,0,-231)),0,2,3⟩
/-- Rotation entry 1796 in the three-prime certificates modulo 17. -/
def o17_1796 : Panels.Entry := ⟨((63,216,120),(120,-135,180),(216,12,-135)),0,4,11⟩
/-- Rotation entry 1797 in the three-prime certificates modulo 17. -/
def o17_1797 : Panels.Entry := ⟨((107,26,-230),(-226,-43,-110),(50,-250,-5)),2,1,6⟩
/-- Rotation entry 1798 in the three-prime certificates modulo 17. -/
def o17_1798 : Panels.Entry := ⟨((187,-170,-34),(50,5,250),(166,190,-37)),2,2,6⟩
/-- Rotation entry 1799 in the three-prime certificates modulo 17. -/
def o17_1799 : Panels.Entry := ⟨((85,238,-34),(-230,91,62),(-70,-10,-245)),2,6,7⟩
/-- Rotation entry 1800 in the three-prime certificates modulo 17. -/
def o17_1800 : Panels.Entry := ⟨((245,34,-62),(10,-238,-91),(70,-85,230)),4,6,2⟩
/-- Rotation entry 1801 in the three-prime certificates modulo 17. -/
def o17_1801 : Panels.Entry := ⟨((5,250,-50),(-250,-5,-50),(50,-50,-245)),4,0,14⟩
/-- Rotation entry 1802 in the three-prime certificates modulo 17. -/
def o17_1802 : Panels.Entry := ⟨((15,180,-180),(-252,36,15),(36,177,180)),0,4,6⟩
/-- Rotation entry 1803 in the three-prime certificates modulo 17. -/
def o17_1803 : Panels.Entry := ⟨((135,120,-180),(12,-216,-135),(-216,63,-120)),0,4,13⟩
/-- Rotation entry 1804 in the three-prime certificates modulo 17. -/
def o17_1804 : Panels.Entry := ⟨((135,-12,-216),(180,-135,120),(120,216,63)),0,5,5⟩
/-- Rotation entry 1805 in the three-prime certificates modulo 17. -/
def o17_1805 : Panels.Entry := ⟨((225,72,96),(120,-135,-180),(0,204,-153)),0,5,12⟩
/-- Rotation entry 1806 in the three-prime certificates modulo 17. -/
def o17_1806 : Panels.Entry := ⟨((203,50,-146),(10,-245,-70),(-154,50,-197)),2,2,11⟩
/-- Rotation entry 1807 in the three-prime certificates modulo 17. -/
def o17_1807 : Panels.Entry := ⟨((197,-70,-146),(154,10,203),(50,245,-50)),2,3,10⟩
/-- Rotation entry 1808 in the three-prime certificates modulo 17. -/
def o17_1808 : Panels.Entry := ⟨((-37,250,-34),(-190,-5,170),(166,50,187)),3,3,1⟩
/-- Rotation entry 1809 in the three-prime certificates modulo 17. -/
def o17_1809 : Panels.Entry := ⟨((-139,202,-70),(-98,14,235),(190,155,70)),3,4,5⟩
/-- Rotation entry 1810 in the three-prime certificates modulo 17. -/
def o17_1810 : Panels.Entry := ⟨((229,110,-22),(110,-230,-5),(-22,-5,-254)),4,3,11⟩
/-- Rotation entry 1811 in the three-prime certificates modulo 17. -/
def o17_1811 : Panels.Entry := ⟨((187,110,134),(-34,-170,187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 1812 in the three-prime certificates modulo 17. -/
def o17_1812 : Panels.Entry := ⟨((-135,180,120),(12,-135,216),(216,120,63)),0,2,9⟩
/-- Rotation entry 1813 in the three-prime certificates modulo 17. -/
def o17_1813 : Panels.Entry := ⟨((-85,170,-170),(142,-110,-181),(194,155,58)),2,3,9⟩
/-- Rotation entry 1814 in the three-prime certificates modulo 17. -/
def o17_1814 : Panels.Entry := ⟨((91,230,62),(-10,70,-245),(-238,85,34)),4,3,10⟩
/-- Rotation entry 1815 in the three-prime certificates modulo 17. -/
def o17_1815 : Panels.Entry := ⟨((-187,166,-50),(-34,37,250),(170,190,-5)),4,4,18⟩
/-- Rotation entry 1816 in the three-prime certificates modulo 17. -/
def o17_1816 : Panels.Entry := ⟨((-5,110,230),(-250,43,-26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 1817 in the three-prime certificates modulo 17. -/
def o17_1817 : Panels.Entry := ⟨((5,250,50),(50,-50,245),(-250,-5,50)),3,0,13⟩
/-- Rotation entry 1818 in the three-prime certificates modulo 17. -/
def o17_1818 : Panels.Entry := ⟨((5,50,-250),(50,245,50),(250,-50,-5)),1,0,9⟩
/-- Rotation entry 1819 in the three-prime certificates modulo 17. -/
def o17_1819 : Panels.Entry := ⟨((-15,36,-252),(180,-177,-36),(180,180,15)),0,5,11⟩
/-- Rotation entry 1820 in the three-prime certificates modulo 17. -/
def o17_1820 : Panels.Entry := ⟨((5,190,-170),(-110,155,170),(-230,-70,-85)),4,0,4⟩
/-- Rotation entry 1821 in the three-prime certificates modulo 17. -/
def o17_1821 : Panels.Entry := ⟨((-85,238,34),(-170,-85,170),(-170,-34,-187)),4,5,0⟩
/-- Rotation entry 1822 in the three-prime certificates modulo 17. -/
def o17_1822 : Panels.Entry := ⟨((-139,190,-98),(-202,-155,-14),(70,-70,-235)),4,3,13⟩
/-- Rotation entry 1823 in the three-prime certificates modulo 17. -/
def o17_1823 : Panels.Entry := ⟨((5,170,-190),(230,-85,-70),(110,170,155)),1,0,2⟩
/-- Rotation entry 1824 in the three-prime certificates modulo 17. -/
def o17_1824 : Panels.Entry := ⟨((85,-34,-238),(170,-170,85),(170,187,34)),4,6,0⟩
/-- Rotation entry 1825 in the three-prime certificates modulo 17. -/
def o17_1825 : Panels.Entry := ⟨((-5,226,-118),(-190,-82,-149),(170,-85,-170)),2,6,13⟩
/-- Rotation entry 1826 in the three-prime certificates modulo 17. -/
def o17_1826 : Panels.Entry := ⟨((155,-170,110),(-58,-170,-181),(194,85,-142)),3,3,3⟩
/-- Rotation entry 1827 in the three-prime certificates modulo 17. -/
def o17_1827 : Panels.Entry := ⟨((181,-58,-170),(110,-155,170),(-142,-194,-85)),3,4,4⟩
/-- Rotation entry 1828 in the three-prime certificates modulo 17. -/
def o17_1828 : Panels.Entry := ⟨((245,34,62),(-10,238,-91),(70,-85,-230)),3,5,3⟩
/-- Rotation entry 1829 in the three-prime certificates modulo 17. -/
def o17_1829 : Panels.Entry := ⟨((225,0,-120),(-120,0,-225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 1830 in the three-prime certificates modulo 17. -/
def o17_1830 : Panels.Entry := ⟨((139,70,202),(98,-235,14),(190,70,-155)),1,2,6⟩
/-- Rotation entry 1831 in the three-prime certificates modulo 17. -/
def o17_1831 : Panels.Entry := ⟨((155,194,-58),(-170,85,-170),(-110,142,181)),1,5,6⟩
/-- Rotation entry 1832 in the three-prime certificates modulo 17. -/
def o17_1832 : Panels.Entry := ⟨((-85,-82,-226),(170,-190,5),(170,149,-118)),1,5,18⟩
/-- Rotation entry 1833 in the three-prime certificates modulo 17. -/
def o17_1833 : Panels.Entry := ⟨((-153,0,-204),(0,-255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 1834 in the three-prime certificates modulo 17. -/
def o17_1834 : Panels.Entry := ⟨((85,-82,-226),(-170,149,-118),(-170,-190,5)),4,5,18⟩
/-- Rotation entry 1835 in the three-prime certificates modulo 17. -/
def o17_1835 : Panels.Entry := ⟨((5,-250,-50),(110,-43,226),(230,26,-107)),2,5,12⟩
/-- Rotation entry 1836 in the three-prime certificates modulo 17. -/
def o17_1836 : Panels.Entry := ⟨((-135,72,-204),(-180,96,153),(120,225,0)),0,5,4⟩
/-- Rotation entry 1837 in the three-prime certificates modulo 17. -/
def o17_1837 : Panels.Entry := ⟨((-85,70,-230),(-170,-190,5),(-170,155,110)),4,0,18⟩
/-- Rotation entry 1838 in the three-prime certificates modulo 17. -/
def o17_1838 : Panels.Entry := ⟨((-135,180,-120),(-204,-153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 1839 in the three-prime certificates modulo 17. -/
def o17_1839 : Panels.Entry := ⟨((5,-170,-190),(250,-34,37),(50,187,-166)),3,6,2⟩
/-- Rotation entry 1840 in the three-prime certificates modulo 17. -/
def o17_1840 : Panels.Entry := ⟨((139,98,-190),(202,14,155),(-70,235,70)),4,4,10⟩
/-- Rotation entry 1841 in the three-prime certificates modulo 17. -/
def o17_1841 : Panels.Entry := ⟨((-5,110,-230),(-190,-155,-70),(-170,170,85)),3,0,5⟩
/-- Rotation entry 1842 in the three-prime certificates modulo 17. -/
def o17_1842 : Panels.Entry := ⟨((-39,0,-252),(-252,0,39),(0,255,0)),0,2,2⟩
/-- Rotation entry 1843 in the three-prime certificates modulo 17. -/
def o17_1843 : Panels.Entry := ⟨((85,238,34),(-70,-10,245),(-230,91,-62)),1,5,8⟩
/-- Rotation entry 1844 in the three-prime certificates modulo 17. -/
def o17_1844 : Panels.Entry := ⟨((197,154,-50),(70,-10,245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 1845 in the three-prime certificates modulo 17. -/
def o17_1845 : Panels.Entry := ⟨((-85,194,-142),(-170,58,181),(-170,-155,-110)),1,6,18⟩
/-- Rotation entry 1846 in the three-prime certificates modulo 17. -/
def o17_1846 : Panels.Entry := ⟨((15,180,-180),(180,120,135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 1847 in the three-prime certificates modulo 17. -/
def o17_1847 : Panels.Entry := ⟨((-135,12,-216),(180,-135,-120),(120,216,-63)),0,6,6⟩
/-- Rotation entry 1848 in the three-prime certificates modulo 17. -/
def o17_1848 : Panels.Entry := ⟨((-85,34,-238),(230,-62,-91),(70,245,10)),3,5,6⟩
/-- Rotation entry 1849 in the three-prime certificates modulo 17. -/
def o17_1849 : Panels.Entry := ⟨((155,202,14),(190,-139,-98),(70,-70,235)),3,6,14⟩
/-- Rotation entry 1850 in the three-prime certificates modulo 17. -/
def o17_1850 : Panels.Entry := ⟨((181,-58,170),(110,-155,-170),(142,194,-85)),4,4,4⟩
/-- Rotation entry 1851 in the three-prime certificates modulo 17. -/
def o17_1851 : Panels.Entry := ⟨((-5,190,-170),(-226,-82,-85),(-118,149,170)),1,4,1⟩
/-- Rotation entry 1852 in the three-prime certificates modulo 17. -/
def o17_1852 : Panels.Entry := ⟨((197,154,50),(146,-203,50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 1853 in the three-prime certificates modulo 17. -/
def o17_1853 : Panels.Entry := ⟨((-5,-230,110),(-170,85,170),(190,70,155)),2,0,5⟩
/-- Rotation entry 1854 in the three-prime certificates modulo 17. -/
def o17_1854 : Panels.Entry := ⟨((181,142,-110),(-58,194,155),(170,-85,170)),1,4,14⟩
/-- Rotation entry 1855 in the three-prime certificates modulo 17. -/
def o17_1855 : Panels.Entry := ⟨((85,-230,70),(-238,-91,-10),(-34,62,245)),1,4,17⟩
/-- Rotation entry 1856 in the three-prime certificates modulo 17. -/
def o17_1856 : Panels.Entry := ⟨((229,22,110),(-22,254,-5),(-110,-5,230)),2,1,15⟩
/-- Rotation entry 1857 in the three-prime certificates modulo 17. -/
def o17_1857 : Panels.Entry := ⟨((5,-110,230),(-50,-226,-107),(250,-43,-26)),3,6,5⟩
/-- Rotation entry 1858 in the three-prime certificates modulo 17. -/
def o17_1858 : Panels.Entry := ⟨((59,70,238),(70,230,-85),(238,-85,-34)),4,3,1⟩
/-- Rotation entry 1859 in the three-prime certificates modulo 17. -/
def o17_1859 : Panels.Entry := ⟨((225,-120,0),(96,180,-153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 1860 in the three-prime certificates modulo 17. -/
def o17_1860 : Panels.Entry := ⟨((91,-10,238),(-230,-70,85),(-62,245,34)),3,2,4⟩
/-- Rotation entry 1861 in the three-prime certificates modulo 17. -/
def o17_1861 : Panels.Entry := ⟨((-85,-170,170),(194,-155,-58),(142,110,181)),3,2,16⟩
/-- Rotation entry 1862 in the three-prime certificates modulo 17. -/
def o17_1862 : Panels.Entry := ⟨((-135,-180,120),(-12,-135,-216),(216,-120,63)),0,2,15⟩
/-- Rotation entry 1863 in the three-prime certificates modulo 17. -/
def o17_1863 : Panels.Entry := ⟨((187,34,-170),(-134,187,-110),(110,170,155)),1,4,2⟩
/-- Rotation entry 1864 in the three-prime certificates modulo 17. -/
def o17_1864 : Panels.Entry := ⟨((-85,-170,170),(-226,118,5),(82,149,190)),3,4,16⟩
/-- Rotation entry 1865 in the three-prime certificates modulo 17. -/
def o17_1865 : Panels.Entry := ⟨((37,-166,190),(-34,187,170),(-250,-50,5)),3,4,15⟩
/-- Rotation entry 1866 in the three-prime certificates modulo 17. -/
def o17_1866 : Panels.Entry := ⟨((187,-170,34),(166,190,37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 1867 in the three-prime certificates modulo 17. -/
def o17_1867 : Panels.Entry := ⟨((235,-70,70),(98,190,-139),(-14,155,202)),3,3,6⟩
/-- Rotation entry 1868 in the three-prime certificates modulo 17. -/
def o17_1868 : Panels.Entry := ⟨((245,-50,50),(70,197,-146),(-10,154,203)),3,6,7⟩
/-- Rotation entry 1869 in the three-prime certificates modulo 17. -/
def o17_1869 : Panels.Entry := ⟨((133,-70,206),(190,155,-70),(106,-190,-133)),4,3,6⟩
/-- Rotation entry 1870 in the three-prime certificates modulo 17. -/
def o17_1870 : Panels.Entry := ⟨((-5,-190,170),(-250,37,34),(-50,-166,-187)),4,6,4⟩
/-- Rotation entry 1871 in the three-prime certificates modulo 17. -/
def o17_1871 : Panels.Entry := ⟨((155,190,70),(110,-5,-230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 1872 in the three-prime certificates modulo 17. -/
def o17_1872 : Panels.Entry := ⟨((-91,-62,230),(10,245,70),(238,-34,85)),3,4,14⟩
/-- Rotation entry 1873 in the three-prime certificates modulo 17. -/
def o17_1873 : Panels.Entry := ⟨((85,170,170),(-82,-149,190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 1874 in the three-prime certificates modulo 17. -/
def o17_1874 : Panels.Entry := ⟨((187,-50,166),(34,250,37),(-170,-5,190)),1,2,17⟩
/-- Rotation entry 1875 in the three-prime certificates modulo 17. -/
def o17_1875 : Panels.Entry := ⟨((187,-34,170),(170,85,-170),(-34,238,85)),4,1,0⟩
/-- Rotation entry 1876 in the three-prime certificates modulo 17. -/
def o17_1876 : Panels.Entry := ⟨((85,-230,70),(170,5,-190),(170,110,155)),1,0,17⟩
/-- Rotation entry 1877 in the three-prime certificates modulo 17. -/
def o17_1877 : Panels.Entry := ⟨((139,-190,-98),(202,155,-14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 1878 in the three-prime certificates modulo 17. -/
def o17_1878 : Panels.Entry := ⟨((-91,-62,230),(-10,-245,-70),(238,-34,85)),3,4,14⟩
/-- Rotation entry 1879 in the three-prime certificates modulo 17. -/
def o17_1879 : Panels.Entry := ⟨((85,170,170),(194,58,-155),(142,-181,110)),4,4,12⟩
/-- Rotation entry 1880 in the three-prime certificates modulo 17. -/
def o17_1880 : Panels.Entry := ⟨((-85,170,170),(238,34,85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 1881 in the three-prime certificates modulo 17. -/
def o17_1881 : Panels.Entry := ⟨((-187,-170,34),(34,-85,-238),(-170,170,-85)),4,2,0⟩
/-- Rotation entry 1882 in the three-prime certificates modulo 17. -/
def o17_1882 : Panels.Entry := ⟨((-225,-120,0),(120,-225,0),(0,0,255)),0,0,1⟩
/-- Rotation entry 1883 in the three-prime certificates modulo 17. -/
def o17_1883 : Panels.Entry := ⟨((-255,0,0),(0,-120,-225),(0,-225,120)),0,0,18⟩
/-- Rotation entry 1884 in the three-prime certificates modulo 17. -/
def o17_1884 : Panels.Entry := ⟨((5,110,230),(170,170,-85),(-190,155,-70)),1,0,7⟩
/-- Rotation entry 1885 in the three-prime certificates modulo 17. -/
def o17_1885 : Panels.Entry := ⟨((-155,-110,170),(70,-230,-85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 1886 in the three-prime certificates modulo 17. -/
def o17_1886 : Panels.Entry := ⟨((-155,190,-70),(170,170,85),(-110,-5,230)),2,0,15⟩
/-- Rotation entry 1887 in the three-prime certificates modulo 17. -/
def o17_1887 : Panels.Entry := ⟨((-245,50,-50),(50,-5,-250),(50,250,5)),3,0,7⟩
/-- Rotation entry 1888 in the three-prime certificates modulo 17. -/
def o17_1888 : Panels.Entry := ⟨((-85,70,230),(170,-155,110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 1889 in the three-prime certificates modulo 17. -/
def o17_1889 : Panels.Entry := ⟨((-5,110,230),(190,155,-70),(-170,170,-85)),4,0,6⟩
/-- Rotation entry 1890 in the three-prime certificates modulo 17. -/
def o17_1890 : Panels.Entry := ⟨((-231,-108,0),(0,0,-255),(-108,231,0)),0,1,4⟩
/-- Rotation entry 1891 in the three-prime certificates modulo 17. -/
def o17_1891 : Panels.Entry := ⟨((-63,216,120),(216,-12,135),(-120,-135,180)),0,1,14⟩
/-- Rotation entry 1892 in the three-prime certificates modulo 17. -/
def o17_1892 : Panels.Entry := ⟨((-225,120,0),(72,135,-204),(-96,-180,-153)),0,2,4⟩
/-- Rotation entry 1893 in the three-prime certificates modulo 17. -/
def o17_1893 : Panels.Entry := ⟨((-63,-120,216),(-120,-180,-135),(-216,135,12)),0,2,10⟩
/-- Rotation entry 1894 in the three-prime certificates modulo 17. -/
def o17_1894 : Panels.Entry := ⟨((-153,180,96),(204,135,72),(0,-120,225)),0,2,17⟩
/-- Rotation entry 1895 in the three-prime certificates modulo 17. -/
def o17_1895 : Panels.Entry := ⟨((-231,0,108),(0,-255,0),(108,0,231)),0,3,2⟩
/-- Rotation entry 1896 in the three-prime certificates modulo 17. -/
def o17_1896 : Panels.Entry := ⟨((-153,204,0),(96,72,-225),(-180,-135,-120)),0,4,7⟩
/-- Rotation entry 1897 in the three-prime certificates modulo 17. -/
def o17_1897 : Panels.Entry := ⟨((-177,36,180),(180,-15,180),(36,252,-15)),0,4,15⟩
/-- Rotation entry 1898 in the three-prime certificates modulo 17. -/
def o17_1898 : Panels.Entry := ⟨((-177,36,-180),(-36,-252,-15),(-180,15,180)),0,4,16⟩
/-- Rotation entry 1899 in the three-prime certificates modulo 17. -/
def o17_1899 : Panels.Entry := ⟨((-153,-96,180),(0,-225,-120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 1900 in the three-prime certificates modulo 17. -/
def o17_1900 : Panels.Entry := ⟨((-135,216,-12),(120,63,-216),(-180,-120,-135)),0,5,6⟩
/-- Rotation entry 1901 in the three-prime certificates modulo 17. -/
def o17_1901 : Panels.Entry := ⟨((-135,72,204),(180,-96,153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 1902 in the three-prime certificates modulo 17. -/
def o17_1902 : Panels.Entry := ⟨((-15,252,-36),(180,36,177),(-180,15,180)),0,6,16⟩
/-- Rotation entry 1903 in the three-prime certificates modulo 17. -/
def o17_1903 : Panels.Entry := ⟨((-85,170,170),(82,190,-149),(-226,5,-118)),1,2,13⟩
/-- Rotation entry 1904 in the three-prime certificates modulo 17. -/
def o17_1904 : Panels.Entry := ⟨((-245,70,10),(-34,-85,-238),(62,230,-91)),1,3,15⟩
/-- Rotation entry 1905 in the three-prime certificates modulo 17. -/
def o17_1905 : Panels.Entry := ⟨((-59,238,-70),(-70,-85,-230),(-238,-34,85)),2,1,2⟩
/-- Rotation entry 1906 in the three-prime certificates modulo 17. -/
def o17_1906 : Panels.Entry := ⟨((-139,-202,70),(98,14,235),(-190,155,70)),2,1,8⟩
/-- Rotation entry 1907 in the three-prime certificates modulo 17. -/
def o17_1907 : Panels.Entry := ⟨((-107,226,50),(230,110,-5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 1908 in the three-prime certificates modulo 17. -/
def o17_1908 : Panels.Entry := ⟨((-245,10,-70),(50,-154,-197),(-50,-203,146)),2,5,11⟩
/-- Rotation entry 1909 in the three-prime certificates modulo 17. -/
def o17_1909 : Panels.Entry := ⟨((-235,14,-98),(70,-155,-190),(70,202,-139)),2,5,14⟩
/-- Rotation entry 1910 in the three-prime certificates modulo 17. -/
def o17_1910 : Panels.Entry := ⟨((-85,194,142),(170,155,-110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 1911 in the three-prime certificates modulo 17. -/
def o17_1911 : Panels.Entry := ⟨((-197,-70,-146),(50,-245,50),(-154,10,203)),3,2,15⟩
/-- Rotation entry 1912 in the three-prime certificates modulo 17. -/
def o17_1912 : Panels.Entry := ⟨((-91,238,-10),(62,34,245),(-230,-85,70)),3,4,2⟩
/-- Rotation entry 1913 in the three-prime certificates modulo 17. -/
def o17_1913 : Panels.Entry := ⟨((-245,-34,-62),(70,-85,-230),(10,-238,91)),3,5,3⟩
/-- Rotation entry 1914 in the three-prime certificates modulo 17. -/
def o17_1914 : Panels.Entry := ⟨((-43,-26,250),(226,107,50),(-110,230,5)),4,4,11⟩
/-- Rotation entry 1915 in the three-prime certificates modulo 17. -/
def o17_1915 : Panels.Entry := ⟨((-235,-98,-14),(70,-190,155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 1916 in the three-prime certificates modulo 17. -/
def o17_1916 : Panels.Entry := ⟨((-245,-10,-70),(50,154,-197),(-50,203,146)),4,6,13⟩
/-- Rotation entry 1917 in the three-prime certificates modulo 17. -/
def o17_1917 : Panels.Entry := ⟨((-153,0,204),(-204,0,-153),(0,255,0)),0,3,0⟩
/-- Rotation entry 1918 in the three-prime certificates modulo 17. -/
def o17_1918 : Panels.Entry := ⟨((-255,0,0),(0,-153,204),(0,204,153)),0,6,0⟩
/-- Rotation entry 1919 in the three-prime certificates modulo 17. -/
def o17_1919 : Panels.Entry := ⟨((-187,170,34),(34,85,-238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 1920 in the three-prime certificates modulo 17. -/
def o17_1920 : Panels.Entry := ⟨((-85,-170,170),(238,-34,85),(-34,187,170)),3,4,0⟩
/-- Rotation entry 1921 in the three-prime certificates modulo 17. -/
def o17_1921 : Panels.Entry := ⟨((-5,250,50),(-50,-50,245),(-250,5,-50)),2,0,12⟩
/-- Rotation entry 1922 in the three-prime certificates modulo 17. -/
def o17_1922 : Panels.Entry := ⟨((-155,70,-190),(-110,-230,5),(-170,85,170)),2,0,13⟩
/-- Rotation entry 1923 in the three-prime certificates modulo 17. -/
def o17_1923 : Panels.Entry := ⟨((-225,0,120),(-96,-153,-180),(72,-204,135)),0,1,3⟩
/-- Rotation entry 1924 in the three-prime certificates modulo 17. -/
def o17_1924 : Panels.Entry := ⟨((-177,-36,180),(180,15,180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 1925 in the three-prime certificates modulo 17. -/
def o17_1925 : Panels.Entry := ⟨((15,180,180),(252,-36,15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 1926 in the three-prime certificates modulo 17. -/
def o17_1926 : Panels.Entry := ⟨((135,204,72),(180,-153,96),(-120,0,225)),0,5,2⟩
/-- Rotation entry 1927 in the three-prime certificates modulo 17. -/
def o17_1927 : Panels.Entry := ⟨((-225,-96,72),(-120,180,-135),(0,153,204)),0,5,16⟩
/-- Rotation entry 1928 in the three-prime certificates modulo 17. -/
def o17_1928 : Panels.Entry := ⟨((-155,58,194),(170,170,85),(110,-181,142)),2,5,8⟩
/-- Rotation entry 1929 in the three-prime certificates modulo 17. -/
def o17_1929 : Panels.Entry := ⟨((-91,238,10),(230,85,70),(62,34,-245)),4,4,3⟩
/-- Rotation entry 1930 in the three-prime certificates modulo 17. -/
def o17_1930 : Panels.Entry := ⟨((-155,194,-58),(110,142,181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 1931 in the three-prime certificates modulo 17. -/
def o17_1931 : Panels.Entry := ⟨((-5,230,-110),(50,-107,-226),(-250,-26,-43)),3,5,8⟩
/-- Rotation entry 1932 in the three-prime certificates modulo 17. -/
def o17_1932 : Panels.Entry := ⟨((-153,-204,0),(96,-72,-225),(-180,135,-120)),0,1,5⟩
/-- Rotation entry 1933 in the three-prime certificates modulo 17. -/
def o17_1933 : Panels.Entry := ⟨((-135,120,180),(-216,-63,-120),(-12,-216,135)),0,1,11⟩
/-- Rotation entry 1934 in the three-prime certificates modulo 17. -/
def o17_1934 : Panels.Entry := ⟨((-85,238,-34),(170,34,-187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 1935 in the three-prime certificates modulo 17. -/
def o17_1935 : Panels.Entry := ⟨((-225,120,0),(120,225,0),(0,0,255)),0,0,4⟩
/-- Rotation entry 1936 in the three-prime certificates modulo 17. -/
def o17_1936 : Panels.Entry := ⟨((-245,10,-70),(10,-245,-70),(70,70,-235)),2,0,11⟩
/-- Rotation entry 1937 in the three-prime certificates modulo 17. -/
def o17_1937 : Panels.Entry := ⟨((-85,170,-170),(70,-155,-190),(-230,-110,5)),2,0,14⟩
/-- Rotation entry 1938 in the three-prime certificates modulo 17. -/
def o17_1938 : Panels.Entry := ⟨((-155,-190,-70),(170,-170,85),(-110,5,230)),4,0,9⟩
/-- Rotation entry 1939 in the three-prime certificates modulo 17. -/
def o17_1939 : Panels.Entry := ⟨((-225,0,-120),(96,153,-180),(72,-204,-135)),0,1,2⟩
/-- Rotation entry 1940 in the three-prime certificates modulo 17. -/
def o17_1940 : Panels.Entry := ⟨((-177,-36,-180),(-36,252,-15),(-180,-15,180)),0,1,10⟩
/-- Rotation entry 1941 in the three-prime certificates modulo 17. -/
def o17_1941 : Panels.Entry := ⟨((-135,120,180),(-72,-225,96),(-204,0,-153)),0,3,11⟩
/-- Rotation entry 1942 in the three-prime certificates modulo 17. -/
def o17_1942 : Panels.Entry := ⟨((-225,0,-120),(96,-153,-180),(72,204,-135)),0,4,2⟩
/-- Rotation entry 1943 in the three-prime certificates modulo 17. -/
def o17_1943 : Panels.Entry := ⟨((-187,-166,-50),(170,-190,-5),(-34,-37,250)),2,1,17⟩
/-- Rotation entry 1944 in the three-prime certificates modulo 17. -/
def o17_1944 : Panels.Entry := ⟨((5,170,190),(-50,187,-166),(-250,-34,37)),2,6,3⟩
/-- Rotation entry 1945 in the three-prime certificates modulo 17. -/
def o17_1945 : Panels.Entry := ⟨((-155,-194,-58),(110,-142,181),(-170,85,170)),2,6,5⟩
/-- Rotation entry 1946 in the three-prime certificates modulo 17. -/
def o17_1946 : Panels.Entry := ⟨((-149,-190,82),(-118,-5,-226),(-170,170,85)),3,3,5⟩
/-- Rotation entry 1947 in the three-prime certificates modulo 17. -/
def o17_1947 : Panels.Entry := ⟨((-245,-70,10),(34,-85,238),(62,-230,-91)),3,3,9⟩
/-- Rotation entry 1948 in the three-prime certificates modulo 17. -/
def o17_1948 : Panels.Entry := ⟨((-181,-110,-142),(-58,-155,194),(-170,170,85)),3,3,10⟩
/-- Rotation entry 1949 in the three-prime certificates modulo 17. -/
def o17_1949 : Panels.Entry := ⟨((-155,14,202),(70,-235,70),(190,98,139)),3,5,9⟩
/-- Rotation entry 1950 in the three-prime certificates modulo 17. -/
def o17_1950 : Panels.Entry := ⟨((-107,-226,50),(26,43,250),(-230,110,5)),4,1,12⟩
/-- Rotation entry 1951 in the three-prime certificates modulo 17. -/
def o17_1951 : Panels.Entry := ⟨((-235,-14,-98),(70,155,-190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 1952 in the three-prime certificates modulo 17. -/
def o17_1952 : Panels.Entry := ⟨((-85,226,82),(170,118,-149),(170,-5,190)),4,6,17⟩
/-- Rotation entry 1953 in the three-prime certificates modulo 17. -/
def o17_1953 : Panels.Entry := ⟨((-235,70,-70),(-70,-245,-10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 1954 in the three-prime certificates modulo 17. -/
def o17_1954 : Panels.Entry := ⟨((-135,180,-120),(216,120,-63),(12,-135,-216)),0,3,10⟩
/-- Rotation entry 1955 in the three-prime certificates modulo 17. -/
def o17_1955 : Panels.Entry := ⟨((-139,98,190),(70,235,-70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 1956 in the three-prime certificates modulo 17. -/
def o17_1956 : Panels.Entry := ⟨((-43,226,110),(250,50,-5),(-26,107,-230)),3,1,15⟩
/-- Rotation entry 1957 in the three-prime certificates modulo 17. -/
def o17_1957 : Panels.Entry := ⟨((-43,226,-110),(-26,107,230),(-250,-50,-5)),4,1,16⟩
/-- Rotation entry 1958 in the three-prime certificates modulo 17. -/
def o17_1958 : Panels.Entry := ⟨((5,-170,190),(-50,-187,-166),(-250,34,37)),4,5,3⟩
/-- Rotation entry 1959 in the three-prime certificates modulo 17. -/
def o17_1959 : Panels.Entry := ⟨((-245,-10,70),(-50,203,-146),(-50,-154,-197)),3,5,14⟩
/-- Rotation entry 1960 in the three-prime certificates modulo 17. -/
def o17_1960 : Panels.Entry := ⟨((-135,120,-180),(120,-135,-180),(180,180,-15)),0,0,12⟩
/-- Rotation entry 1961 in the three-prime certificates modulo 17. -/
def o17_1961 : Panels.Entry := ⟨((-5,254,22),(230,-5,110),(110,22,-229)),3,5,16⟩
/-- Rotation entry 1962 in the three-prime certificates modulo 17. -/
def o17_1962 : Panels.Entry := ⟨((-63,120,-216),(120,-180,-135),(-216,-135,-12)),0,3,15⟩
/-- Rotation entry 1963 in the three-prime certificates modulo 17. -/
def o17_1963 : Panels.Entry := ⟨((-135,-216,-12),(120,-63,-216),(-180,120,-135)),0,6,8⟩
/-- Rotation entry 1964 in the three-prime certificates modulo 17. -/
def o17_1964 : Panels.Entry := ⟨((-139,-98,190),(70,-235,-70),(202,14,155)),4,4,10⟩
/-- Rotation entry 1965 in the three-prime certificates modulo 17. -/
def o17_1965 : Panels.Entry := ⟨((-245,-70,-10),(-50,197,-154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 1966 in the three-prime certificates modulo 17. -/
def o17_1966 : Panels.Entry := ⟨((-5,170,-190),(110,-170,-155),(-230,-85,-70)),4,0,3⟩
/-- Rotation entry 1967 in the three-prime certificates modulo 17. -/
def o17_1967 : Panels.Entry := ⟨((-135,-180,-120),(216,-120,-63),(12,135,-216)),0,3,16⟩
/-- Rotation entry 1968 in the three-prime certificates modulo 17. -/
def o17_1968 : Panels.Entry := ⟨((-255,0,0),(0,153,204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 1969 in the three-prime certificates modulo 17. -/
def o17_1969 : Panels.Entry := ⟨((-197,50,-154),(-70,-245,10),(146,-50,-203)),4,3,5⟩
/-- Rotation entry 1970 in the three-prime certificates modulo 17. -/
def o17_1970 : Panels.Entry := ⟨((-5,-110,230),(190,-155,-70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 1971 in the three-prime certificates modulo 17. -/
def o17_1971 : Panels.Entry := ⟨((5,118,-226),(190,149,82),(-170,170,85)),3,5,10⟩
/-- Rotation entry 1972 in the three-prime certificates modulo 17. -/
def o17_1972 : Panels.Entry := ⟨((-155,-70,-190),(-110,230,5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 1973 in the three-prime certificates modulo 17. -/
def o17_1973 : Panels.Entry := ⟨((-63,-216,120),(216,12,135),(-120,135,180)),0,4,12⟩
/-- Rotation entry 1974 in the three-prime certificates modulo 17. -/
def o17_1974 : Panels.Entry := ⟨((5,50,250),(230,107,-26),(-110,226,-43)),2,6,10⟩
/-- Rotation entry 1975 in the three-prime certificates modulo 17. -/
def o17_1975 : Panels.Entry := ⟨((5,-50,250),(230,-107,-26),(-110,-226,-43)),4,5,16⟩
/-- Rotation entry 1976 in the three-prime certificates modulo 17. -/
def o17_1976 : Panels.Entry := ⟨((-85,-170,-170),(70,155,-190),(-230,110,5)),4,0,12⟩
/-- Rotation entry 1977 in the three-prime certificates modulo 17. -/
def o17_1977 : Panels.Entry := ⟨((-149,-82,190),(-170,-85,-170),(118,-226,-5)),3,1,8⟩
/-- Rotation entry 1978 in the three-prime certificates modulo 17. -/
def o17_1978 : Panels.Entry := ⟨((-255,0,0),(0,120,-225),(0,225,120)),0,0,17⟩
/-- Rotation entry 1979 in the three-prime certificates modulo 17. -/
def o17_1979 : Panels.Entry := ⟨((-85,170,-170),(-194,-155,-58),(-142,110,181)),2,3,9⟩
/-- Rotation entry 1980 in the three-prime certificates modulo 17. -/
def o17_1980 : Panels.Entry := ⟨((-133,106,-190),(-206,-133,70),(-70,190,155)),3,1,16⟩
/-- Rotation entry 1981 in the three-prime certificates modulo 17. -/
def o17_1981 : Panels.Entry := ⟨((-235,70,70),(98,139,190),(-14,-202,155)),4,1,5⟩
/-- Rotation entry 1982 in the three-prime certificates modulo 17. -/
def o17_1982 : Panels.Entry := ⟨((-229,22,-110),(110,-5,-230),(-22,-254,-5)),4,4,9⟩
/-- Rotation entry 1983 in the three-prime certificates modulo 17. -/
def o17_1983 : Panels.Entry := ⟨((-155,170,110),(-110,-187,134),(170,34,187)),4,5,2⟩
/-- Rotation entry 1984 in the three-prime certificates modulo 17. -/
def o17_1984 : Panels.Entry := ⟨((135,120,180),(-12,216,-135),(-216,63,120)),0,4,14⟩
/-- Rotation entry 1985 in the three-prime certificates modulo 17. -/
def o17_1985 : Panels.Entry := ⟨((-229,22,110),(-110,5,-230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 1986 in the three-prime certificates modulo 17. -/
def o17_1986 : Panels.Entry := ⟨((5,-110,230),(170,-170,-85),(-190,-155,-70)),3,0,5⟩
/-- Rotation entry 1987 in the three-prime certificates modulo 17. -/
def o17_1987 : Panels.Entry := ⟨((-133,206,70),(-190,-70,-155),(-106,-133,190)),2,1,5⟩
/-- Rotation entry 1988 in the three-prime certificates modulo 17. -/
def o17_1988 : Panels.Entry := ⟨((-43,26,250),(226,-107,50),(-110,-230,5)),2,1,13⟩
/-- Rotation entry 1989 in the three-prime certificates modulo 17. -/
def o17_1989 : Panels.Entry := ⟨((-37,-34,250),(190,-170,5),(166,187,50)),2,4,2⟩
/-- Rotation entry 1990 in the three-prime certificates modulo 17. -/
def o17_1990 : Panels.Entry := ⟨((-245,-70,10),(-34,85,-238),(62,-230,-91)),3,3,9⟩
/-- Rotation entry 1991 in the three-prime certificates modulo 17. -/
def o17_1991 : Panels.Entry := ⟨((-5,50,250),(-110,-226,43),(-230,107,-26)),3,6,15⟩
/-- Rotation entry 1992 in the three-prime certificates modulo 17. -/
def o17_1992 : Panels.Entry := ⟨((-37,34,250),(190,170,5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 1993 in the three-prime certificates modulo 17. -/
def o17_1993 : Panels.Entry := ⟨((-203,146,50),(-10,70,-245),(154,197,50)),4,1,10⟩
/-- Rotation entry 1994 in the three-prime certificates modulo 17. -/
def o17_1994 : Panels.Entry := ⟨((15,-180,180),(252,36,15),(-36,177,180)),0,1,7⟩
/-- Rotation entry 1995 in the three-prime certificates modulo 17. -/
def o17_1995 : Panels.Entry := ⟨((-155,170,110),(-170,-34,-187),(110,187,-134)),4,5,2⟩
/-- Rotation entry 1996 in the three-prime certificates modulo 17. -/
def o17_1996 : Panels.Entry := ⟨((-133,190,-106),(206,70,-133),(70,155,190)),3,3,11⟩
/-- Rotation entry 1997 in the three-prime certificates modulo 17. -/
def o17_1997 : Panels.Entry := ⟨((5,50,250),(-190,-166,37),(-170,187,-34)),2,5,10⟩
/-- Rotation entry 1998 in the three-prime certificates modulo 17. -/
def o17_1998 : Panels.Entry := ⟨((85,170,170),(238,-85,-34),(-34,-170,187)),4,3,0⟩
/-- Rotation entry 1999 in the three-prime certificates modulo 17. -/
def o17_1999 : Panels.Entry := ⟨((-155,-110,-170),(190,-5,-170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 2000 in the three-prime certificates modulo 17. -/
def o17_2000 : Panels.Entry := ⟨((-5,-170,-190),(110,170,-155),(-230,85,-70)),2,0,3⟩
/-- Rotation entry 2001 in the three-prime certificates modulo 17. -/
def o17_2001 : Panels.Entry := ⟨((-135,120,-180),(204,0,-153),(-72,-225,-96)),0,2,12⟩
/-- Rotation entry 2002 in the three-prime certificates modulo 17. -/
def o17_2002 : Panels.Entry := ⟨((-135,-120,-180),(204,0,-153),(-72,225,-96)),0,2,14⟩
/-- Rotation entry 2003 in the three-prime certificates modulo 17. -/
def o17_2003 : Panels.Entry := ⟨((-63,-120,-216),(120,180,-135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 2004 in the three-prime certificates modulo 17. -/
def o17_2004 : Panels.Entry := ⟨((-135,-120,180),(-72,225,96),(-204,0,-153)),0,3,13⟩
/-- Rotation entry 2005 in the three-prime certificates modulo 17. -/
def o17_2005 : Panels.Entry := ⟨((-225,-72,96),(0,204,153),(-120,135,-180)),0,6,11⟩
/-- Rotation entry 2006 in the three-prime certificates modulo 17. -/
def o17_2006 : Panels.Entry := ⟨((-255,0,0),(0,252,39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 2007 in the three-prime certificates modulo 17. -/
def o17_2007 : Panels.Entry := ⟨((-91,-238,-10),(62,-34,245),(-230,85,70)),1,1,2⟩
/-- Rotation entry 2008 in the three-prime certificates modulo 17. -/
def o17_2008 : Panels.Entry := ⟨((-107,-230,-26),(226,-110,43),(-50,-5,250)),1,2,5⟩
/-- Rotation entry 2009 in the three-prime certificates modulo 17. -/
def o17_2009 : Panels.Entry := ⟨((-197,70,-146),(50,245,50),(-154,-10,203)),1,2,9⟩
/-- Rotation entry 2010 in the three-prime certificates modulo 17. -/
def o17_2010 : Panels.Entry := ⟨((-187,-34,170),(-50,250,-5),(-166,-37,-190)),1,4,5⟩
/-- Rotation entry 2011 in the three-prime certificates modulo 17. -/
def o17_2011 : Panels.Entry := ⟨((-5,-230,-110),(50,107,-226),(-250,26,-43)),1,6,6⟩
/-- Rotation entry 2012 in the three-prime certificates modulo 17. -/
def o17_2012 : Panels.Entry := ⟨((-235,-70,70),(98,-139,190),(-14,202,155)),2,4,7⟩
/-- Rotation entry 2013 in the three-prime certificates modulo 17. -/
def o17_2013 : Panels.Entry := ⟨((-43,-226,-110),(-26,-107,230),(-250,50,-5)),2,4,10⟩
/-- Rotation entry 2014 in the three-prime certificates modulo 17. -/
def o17_2014 : Panels.Entry := ⟨((-235,98,-14),(70,190,155),(-70,-139,202)),2,6,9⟩
/-- Rotation entry 2015 in the three-prime certificates modulo 17. -/
def o17_2015 : Panels.Entry := ⟨((-155,-190,70),(202,-139,70),(14,-98,-235)),3,1,10⟩
/-- Rotation entry 2016 in the three-prime certificates modulo 17. -/
def o17_2016 : Panels.Entry := ⟨((-149,170,-118),(-82,85,226),(-190,-170,-5)),4,3,2⟩
/-- Rotation entry 2017 in the three-prime certificates modulo 17. -/
def o17_2017 : Panels.Entry := ⟨((-229,-110,22),(22,5,254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 2018 in the three-prime certificates modulo 17. -/
def o17_2018 : Panels.Entry := ⟨((-91,-62,-230),(238,-34,-85),(-10,-245,70)),4,4,13⟩
/-- Rotation entry 2019 in the three-prime certificates modulo 17. -/
def o17_2019 : Panels.Entry := ⟨((-135,-120,-180),(120,135,-180),(180,-180,-15)),0,0,14⟩
/-- Rotation entry 2020 in the three-prime certificates modulo 17. -/
def o17_2020 : Panels.Entry := ⟨((-153,96,180),(0,225,-120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 2021 in the three-prime certificates modulo 17. -/
def o17_2021 : Panels.Entry := ⟨((-153,-180,96),(204,-135,72),(0,120,225)),0,2,18⟩
/-- Rotation entry 2022 in the three-prime certificates modulo 17. -/
def o17_2022 : Panels.Entry := ⟨((-203,154,10),(146,197,-70),(50,50,245)),1,4,11⟩
/-- Rotation entry 2023 in the three-prime certificates modulo 17. -/
def o17_2023 : Panels.Entry := ⟨((-197,-50,-154),(-70,245,10),(146,50,-203)),2,3,7⟩
/-- Rotation entry 2024 in the three-prime certificates modulo 17. -/
def o17_2024 : Panels.Entry := ⟨((-187,-34,-170),(-50,250,5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 2025 in the three-prime certificates modulo 17. -/
def o17_2025 : Panels.Entry := ⟨((-203,-154,10),(146,-197,-70),(50,-50,245)),3,1,13⟩
/-- Rotation entry 2026 in the three-prime certificates modulo 17. -/
def o17_2026 : Panels.Entry := ⟨((-85,-170,170),(82,-190,-149),(-226,-5,-118)),3,2,11⟩
/-- Rotation entry 2027 in the three-prime certificates modulo 17. -/
def o17_2027 : Panels.Entry := ⟨((-85,-230,70),(-34,-62,-245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 2028 in the three-prime certificates modulo 17. -/
def o17_2028 : Panels.Entry := ⟨((-139,202,70),(98,-14,235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 2029 in the three-prime certificates modulo 17. -/
def o17_2029 : Panels.Entry := ⟨((-187,166,-50),(170,190,-5),(-34,37,250)),4,4,18⟩
/-- Rotation entry 2030 in the three-prime certificates modulo 17. -/
def o17_2030 : Panels.Entry := ⟨((-85,-70,230),(170,155,110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 2031 in the three-prime certificates modulo 17. -/
def o17_2031 : Panels.Entry := ⟨((-149,190,82),(-118,5,-226),(-170,-170,85)),1,3,7⟩
/-- Rotation entry 2032 in the three-prime certificates modulo 17. -/
def o17_2032 : Panels.Entry := ⟨((-85,230,70),(-34,62,-245),(-238,-91,10)),2,4,18⟩
/-- Rotation entry 2033 in the three-prime certificates modulo 17. -/
def o17_2033 : Panels.Entry := ⟨((-235,-70,-70),(-70,245,-10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 2034 in the three-prime certificates modulo 17. -/
def o17_2034 : Panels.Entry := ⟨((-63,120,216),(-120,180,-135),(-216,-135,12)),0,2,16⟩
/-- Rotation entry 2035 in the three-prime certificates modulo 17. -/
def o17_2035 : Panels.Entry := ⟨((-153,204,0),(-180,-135,120),(-96,-72,-225)),0,4,8⟩
/-- Rotation entry 2036 in the three-prime certificates modulo 17. -/
def o17_2036 : Panels.Entry := ⟨((-187,34,-170),(-50,-250,5),(166,-37,-190)),4,1,8⟩
/-- Rotation entry 2037 in the three-prime certificates modulo 17. -/
def o17_2037 : Panels.Entry := ⟨((85,-170,-170),(70,190,-155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 2038 in the three-prime certificates modulo 17. -/
def o17_2038 : Panels.Entry := ⟨((-153,-204,0),(-180,135,120),(-96,72,-225)),0,1,6⟩
/-- Rotation entry 2039 in the three-prime certificates modulo 17. -/
def o17_2039 : Panels.Entry := ⟨((-139,98,-190),(-202,14,155),(-70,-235,-70)),1,1,15⟩
/-- Rotation entry 2040 in the three-prime certificates modulo 17. -/
def o17_2040 : Panels.Entry := ⟨((-245,10,70),(-62,91,-230),(-34,-238,-85)),1,4,12⟩
/-- Rotation entry 2041 in the three-prime certificates modulo 17. -/
def o17_2041 : Panels.Entry := ⟨((-91,62,-230),(238,34,-85),(-10,245,70)),2,1,11⟩
/-- Rotation entry 2042 in the three-prime certificates modulo 17. -/
def o17_2042 : Panels.Entry := ⟨((-187,-170,-34),(-170,170,85),(34,-85,238)),3,3,0⟩
/-- Rotation entry 2043 in the three-prime certificates modulo 17. -/
def o17_2043 : Panels.Entry := ⟨((-181,-142,-110),(-170,85,170),(58,-194,155)),2,4,13⟩
/-- Rotation entry 2044 in the three-prime certificates modulo 17. -/
def o17_2044 : Panels.Entry := ⟨((-155,190,70),(202,139,70),(14,98,-235)),1,4,16⟩
/-- Rotation entry 2045 in the three-prime certificates modulo 17. -/
def o17_2045 : Panels.Entry := ⟨((-187,170,-34),(-170,-170,85),(-34,-85,-238)),1,3,0⟩
/-- Rotation entry 2046 in the three-prime certificates modulo 17. -/
def o17_2046 : Panels.Entry := ⟨((-225,0,120),(-96,153,-180),(72,204,135)),0,4,3⟩
/-- Rotation entry 2047 in the three-prime certificates modulo 17. -/
def o17_2047 : Panels.Entry := ⟨((85,-238,34),(170,34,-187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 2048 in the three-prime certificates modulo 17. -/
def o17_2048 : Panels.Entry := ⟨((-85,-170,-170),(-34,187,-170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 2049 in the three-prime certificates modulo 17. -/
def o17_2049 : Panels.Entry := ⟨((-5,-50,-250),(250,-50,5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 2050 in the three-prime certificates modulo 17. -/
def o17_2050 : Panels.Entry := ⟨((85,-70,-230),(170,-155,110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 2051 in the three-prime certificates modulo 17. -/
def o17_2051 : Panels.Entry := ⟨((-245,-10,-70),(10,245,-70),(70,-70,-235)),4,0,13⟩
/-- Rotation entry 2052 in the three-prime certificates modulo 17. -/
def o17_2052 : Panels.Entry := ⟨((85,-170,-170),(-142,-181,110),(-194,58,-155)),1,1,13⟩
/-- Rotation entry 2053 in the three-prime certificates modulo 17. -/
def o17_2053 : Panels.Entry := ⟨((-203,-50,-146),(-154,50,197),(-10,245,-70)),1,3,12⟩
/-- Rotation entry 2054 in the three-prime certificates modulo 17. -/
def o17_2054 : Panels.Entry := ⟨((-43,-226,110),(250,-50,-5),(-26,-107,-230)),1,4,9⟩
/-- Rotation entry 2055 in the three-prime certificates modulo 17. -/
def o17_2055 : Panels.Entry := ⟨((-245,-50,-50),(-70,146,197),(10,-203,154)),1,6,5⟩
/-- Rotation entry 2056 in the three-prime certificates modulo 17. -/
def o17_2056 : Panels.Entry := ⟨((5,-118,-226),(190,-149,82),(-170,-170,85)),1,6,16⟩
/-- Rotation entry 2057 in the three-prime certificates modulo 17. -/
def o17_2057 : Panels.Entry := ⟨((-229,-22,-110),(110,5,-230),(-22,254,-5)),2,1,15⟩
/-- Rotation entry 2058 in the three-prime certificates modulo 17. -/
def o17_2058 : Panels.Entry := ⟨((-149,-170,-118),(-82,-85,226),(-190,170,-5)),2,3,2⟩
/-- Rotation entry 2059 in the three-prime certificates modulo 17. -/
def o17_2059 : Panels.Entry := ⟨((-85,-230,70),(-238,91,10),(-34,-62,-245)),4,1,17⟩
/-- Rotation entry 2060 in the three-prime certificates modulo 17. -/
def o17_2060 : Panels.Entry := ⟨((-187,-166,50),(170,-190,5),(34,37,250)),1,1,18⟩
/-- Rotation entry 2061 in the three-prime certificates modulo 17. -/
def o17_2061 : Panels.Entry := ⟨((-187,134,-110),(34,187,170),(170,110,-155)),2,1,18⟩
/-- Rotation entry 2062 in the three-prime certificates modulo 17. -/
def o17_2062 : Panels.Entry := ⟨((-245,34,-62),(70,85,-230),(10,238,91)),1,6,3⟩
/-- Rotation entry 2063 in the three-prime certificates modulo 17. -/
def o17_2063 : Panels.Entry := ⟨((-187,-170,-34),(-170,170,85),(-34,85,-238)),3,3,0⟩
/-- Rotation entry 2064 in the three-prime certificates modulo 17. -/
def o17_2064 : Panels.Entry := ⟨((-5,50,-250),(250,50,5),(-50,245,50)),4,0,16⟩
/-- Rotation entry 2065 in the three-prime certificates modulo 17. -/
def o17_2065 : Panels.Entry := ⟨((-197,-146,70),(-154,203,-10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 2066 in the three-prime certificates modulo 17. -/
def o17_2066 : Panels.Entry := ⟨((-85,-230,-70),(34,62,-245),(-238,91,-10)),3,1,18⟩
/-- Rotation entry 2067 in the three-prime certificates modulo 17. -/
def o17_2067 : Panels.Entry := ⟨((-187,-134,-110),(34,-187,170),(170,-110,-155)),4,4,17⟩
/-- Rotation entry 2068 in the three-prime certificates modulo 17. -/
def o17_2068 : Panels.Entry := ⟨((85,170,-170),(70,-190,-155),(-230,5,-110)),3,0,16⟩
/-- Rotation entry 2069 in the three-prime certificates modulo 17. -/
def o17_2069 : Panels.Entry := ⟨((85,170,-170),(-142,181,110),(-194,-58,-155)),3,4,11⟩
/-- Rotation entry 2070 in the three-prime certificates modulo 17. -/
def o17_2070 : Panels.Entry := ⟨((-231,0,108),(0,255,0),(108,0,231)),0,3,2⟩
/-- Rotation entry 2071 in the three-prime certificates modulo 17. -/
def o17_2071 : Panels.Entry := ⟨((-231,108,0),(0,0,-255),(-108,-231,0)),0,4,1⟩
/-- Rotation entry 2072 in the three-prime certificates modulo 17. -/
def o17_2072 : Panels.Entry := ⟨((5,-110,-230),(254,22,-5),(22,-229,110)),4,1,6⟩
/-- Rotation entry 2073 in the three-prime certificates modulo 17. -/
def o17_2073 : Panels.Entry := ⟨((-59,-238,-70),(-70,85,-230),(-238,34,85)),4,4,2⟩
/-- Rotation entry 2074 in the three-prime certificates modulo 17. -/
def o17_2074 : Panels.Entry := ⟨((-153,0,204),(-204,0,-153),(0,-255,0)),0,3,0⟩
/-- Rotation entry 2075 in the three-prime certificates modulo 17. -/
def o17_2075 : Panels.Entry := ⟨((-245,-50,-50),(50,5,-250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 2076 in the three-prime certificates modulo 17. -/
def o17_2076 : Panels.Entry := ⟨((-203,-50,-146),(-154,50,197),(10,-245,70)),1,3,12⟩
/-- Rotation entry 2077 in the three-prime certificates modulo 17. -/
def o17_2077 : Panels.Entry := ⟨((-181,-58,-170),(-142,194,85),(110,155,-170)),2,1,1⟩
/-- Rotation entry 2078 in the three-prime certificates modulo 17. -/
def o17_2078 : Panels.Entry := ⟨((-155,110,-170),(190,5,-170),(70,230,85)),3,0,1⟩
/-- Rotation entry 2079 in the three-prime certificates modulo 17. -/
def o17_2079 : Panels.Entry := ⟨((-155,110,170),(70,230,-85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 2080 in the three-prime certificates modulo 17. -/
def o17_2080 : Panels.Entry := ⟨((-225,-120,0),(72,-135,-204),(-96,180,-153)),0,2,1⟩
/-- Rotation entry 2081 in the three-prime certificates modulo 17. -/
def o17_2081 : Panels.Entry := ⟨((-225,72,96),(0,-204,153),(-120,-135,-180)),0,5,13⟩
/-- Rotation entry 2082 in the three-prime certificates modulo 17. -/
def o17_2082 : Panels.Entry := ⟨((-255,0,0),(0,-252,39),(0,39,252)),0,5,17⟩
/-- Rotation entry 2083 in the three-prime certificates modulo 17. -/
def o17_2083 : Panels.Entry := ⟨((-229,110,22),(22,-5,254),(110,230,-5)),2,3,13⟩
/-- Rotation entry 2084 in the three-prime certificates modulo 17. -/
def o17_2084 : Panels.Entry := ⟨((-187,34,170),(-50,-250,-5),(-166,37,-190)),3,1,7⟩
/-- Rotation entry 2085 in the three-prime certificates modulo 17. -/
def o17_2085 : Panels.Entry := ⟨((-107,230,-26),(226,110,43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 2086 in the three-prime certificates modulo 17. -/
def o17_2086 : Panels.Entry := ⟨((5,110,-230),(254,-22,-5),(22,229,110)),2,4,8⟩
/-- Rotation entry 2087 in the three-prime certificates modulo 17. -/
def o17_2087 : Panels.Entry := ⟨((-245,50,-50),(-70,-146,197),(10,203,154)),3,5,7⟩
/-- Rotation entry 2088 in the three-prime certificates modulo 17. -/
def o17_2088 : Panels.Entry := ⟨((-203,50,-146),(-154,-50,197),(10,245,70)),3,3,14⟩
/-- Rotation entry 2089 in the three-prime certificates modulo 17. -/
def o17_2089 : Panels.Entry := ⟨((-139,-98,-190),(-202,-14,155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 2090 in the three-prime certificates modulo 17. -/
def o17_2090 : Panels.Entry := ⟨((-181,58,-170),(-142,-194,85),(110,-155,-170)),4,4,4⟩
/-- Rotation entry 2091 in the three-prime certificates modulo 17. -/
def o17_2091 : Panels.Entry := ⟨((-85,170,-170),(-34,-187,-170),(238,34,-85)),2,1,0⟩
/-- Rotation entry 2092 in the three-prime certificates modulo 17. -/
def o17_2092 : Panels.Entry := ⟨((-203,50,-146),(-154,-50,197),(-10,-245,-70)),3,3,14⟩
/-- Rotation entry 2093 in the three-prime certificates modulo 17. -/
def o17_2093 : Panels.Entry := ⟨((-181,142,-110),(-170,-85,170),(58,194,155)),4,1,11⟩
/-- Rotation entry 2094 in the three-prime certificates modulo 17. -/
def o17_2094 : Panels.Entry := ⟨((85,70,-230),(170,155,110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 2095 in the three-prime certificates modulo 17. -/
def o17_2095 : Panels.Entry := ⟨((-85,230,-70),(34,-62,-245),(-238,-91,-10)),1,4,17⟩
/-- Rotation entry 2096 in the three-prime certificates modulo 17. -/
def o17_2096 : Panels.Entry := ⟨((-197,146,70),(-154,-203,-10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 2097 in the three-prime certificates modulo 17. -/
def o17_2097 : Panels.Entry := ⟨((-245,-10,70),(-62,-91,-230),(-34,238,-85)),3,1,14⟩
/-- Rotation entry 2098 in the three-prime certificates modulo 17. -/
def o17_2098 : Panels.Entry := ⟨((-187,170,-34),(-170,-170,85),(34,85,238)),1,3,0⟩
/-- Rotation entry 2099 in the three-prime certificates modulo 17. -/
def o17_2099 : Panels.Entry := ⟨((85,238,34),(170,-34,-187),(-170,85,-170)),1,5,0⟩
/-- Rotation entry 2100 in the three-prime certificates modulo 17. -/
def o17_2100 : Panels.Entry := ⟨((-85,230,70),(-238,-91,10),(-34,62,-245)),2,4,18⟩
/-- Rotation entry 2101 in the three-prime certificates modulo 17. -/
def o17_2101 : Panels.Entry := ⟨((-187,166,50),(170,190,5),(34,-37,250)),3,4,17⟩
/-- Rotation entry 2102 in the three-prime certificates modulo 17. -/
def o17_2102 : Panels.Entry := ⟨((85,-70,-230),(238,-10,91),(34,245,-62)),3,3,17⟩
/-- Rotation entry 2103 in the three-prime certificates modulo 17. -/
def o17_2103 : Panels.Entry := ⟨((-107,226,-50),(-26,43,250),(230,110,5)),1,4,13⟩
/-- Rotation entry 2104 in the three-prime certificates modulo 17. -/
def o17_2104 : Panels.Entry := ⟨((-135,-72,204),(180,96,153),(-120,225,0)),0,5,1⟩
/-- Rotation entry 2105 in the three-prime certificates modulo 17. -/
def o17_2105 : Panels.Entry := ⟨((-15,-252,-36),(180,-36,177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 2106 in the three-prime certificates modulo 17. -/
def o17_2106 : Panels.Entry := ⟨((-107,-226,50),(230,-110,-5),(-26,-43,-250)),4,1,12⟩
/-- Rotation entry 2107 in the three-prime certificates modulo 17. -/
def o17_2107 : Panels.Entry := ⟨((-85,-194,142),(170,-155,-110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 2108 in the three-prime certificates modulo 17. -/
def o17_2108 : Panels.Entry := ⟨((-225,96,72),(-120,-180,-135),(0,-153,204)),0,6,10⟩
/-- Rotation entry 2109 in the three-prime certificates modulo 17. -/
def o17_2109 : Panels.Entry := ⟨((-5,-50,250),(-110,226,43),(-230,-107,-26)),1,5,9⟩
/-- Rotation entry 2110 in the three-prime certificates modulo 17. -/
def o17_2110 : Panels.Entry := ⟨((-245,10,70),(-50,-203,-146),(-50,154,-197)),1,6,12⟩
/-- Rotation entry 2111 in the three-prime certificates modulo 17. -/
def o17_2111 : Panels.Entry := ⟨((-155,-14,202),(70,235,70),(190,-98,139)),1,6,15⟩
/-- Rotation entry 2112 in the three-prime certificates modulo 17. -/
def o17_2112 : Panels.Entry := ⟨((-203,-146,50),(-10,-70,-245),(154,-197,50)),2,4,16⟩
/-- Rotation entry 2113 in the three-prime certificates modulo 17. -/
def o17_2113 : Panels.Entry := ⟨((-133,-206,70),(-190,70,-155),(-106,133,190)),4,4,7⟩
/-- Rotation entry 2114 in the three-prime certificates modulo 17. -/
def o17_2114 : Panels.Entry := ⟨((-5,-250,50),(-50,50,245),(-250,-5,-50)),4,0,14⟩
/-- Rotation entry 2115 in the three-prime certificates modulo 17. -/
def o17_2115 : Panels.Entry := ⟨((-133,-190,-106),(206,-70,-133),(70,-155,190)),1,3,13⟩
/-- Rotation entry 2116 in the three-prime certificates modulo 17. -/
def o17_2116 : Panels.Entry := ⟨((-181,110,-142),(-58,155,194),(-170,-170,85)),1,3,16⟩
/-- Rotation entry 2117 in the three-prime certificates modulo 17. -/
def o17_2117 : Panels.Entry := ⟨((85,-170,170),(238,85,-34),(-34,170,187)),2,3,0⟩
/-- Rotation entry 2118 in the three-prime certificates modulo 17. -/
def o17_2118 : Panels.Entry := ⟨((-107,226,50),(26,-43,250),(-230,-110,5)),2,4,14⟩
/-- Rotation entry 2119 in the three-prime certificates modulo 17. -/
def o17_2119 : Panels.Entry := ⟨((-149,82,190),(-170,85,-170),(118,226,-5)),1,4,6⟩
/-- Rotation entry 2120 in the three-prime certificates modulo 17. -/
def o17_2120 : Panels.Entry := ⟨((-155,-170,110),(-170,34,-187),(110,-187,-134)),2,6,2⟩
/-- Rotation entry 2121 in the three-prime certificates modulo 17. -/
def o17_2121 : Panels.Entry := ⟨((-245,70,-10),(-50,-197,-154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 2122 in the three-prime certificates modulo 17. -/
def o17_2122 : Panels.Entry := ⟨((-85,-238,-34),(170,-34,-187),(-170,85,-170)),1,5,0⟩
/-- Rotation entry 2123 in the three-prime certificates modulo 17. -/
def o17_2123 : Panels.Entry := ⟨((-133,-106,-190),(-206,133,70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 2124 in the three-prime certificates modulo 17. -/
def o17_2124 : Panels.Entry := ⟨((-5,-254,22),(230,5,110),(110,-22,-229)),1,6,10⟩
/-- Rotation entry 2125 in the three-prime certificates modulo 17. -/
def o17_2125 : Panels.Entry := ⟨((-91,-238,10),(230,-85,70),(62,-34,-245)),2,1,3⟩
/-- Rotation entry 2126 in the three-prime certificates modulo 17. -/
def o17_2126 : Panels.Entry := ⟨((-155,-170,110),(-110,187,134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 2127 in the three-prime certificates modulo 17. -/
def o17_2127 : Panels.Entry := ⟨((-85,-170,-170),(-194,155,-58),(-142,-110,181)),4,3,15⟩
/-- Rotation entry 2128 in the three-prime certificates modulo 17. -/
def o17_2128 : Panels.Entry := ⟨((-229,-22,110),(-110,-5,-230),(22,-254,-5)),1,1,16⟩
/-- Rotation entry 2129 in the three-prime certificates modulo 17. -/
def o17_2129 : Panels.Entry := ⟨((-155,-58,194),(170,-170,85),(110,181,142)),4,6,6⟩
/-- Rotation entry 2130 in the three-prime certificates modulo 17. -/
def o17_2130 : Panels.Entry := ⟨((135,-120,180),(-12,-216,-135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 2131 in the three-prime certificates modulo 17. -/
def o17_2131 : Panels.Entry := ⟨((-85,-226,82),(170,-118,-149),(170,5,190)),2,5,18⟩
/-- Rotation entry 2132 in the three-prime certificates modulo 17. -/
def o17_2132 : Panels.Entry := ⟨((-135,216,-12),(-120,-63,216),(-180,-120,-135)),0,5,6⟩
/-- Rotation entry 2133 in the three-prime certificates modulo 17. -/
def o17_2133 : Panels.Entry := ⟨((135,-204,72),(180,153,96),(-120,0,225)),0,6,2⟩
/-- Rotation entry 2134 in the three-prime certificates modulo 17. -/
def o17_2134 : Panels.Entry := ⟨((-135,-120,180),(-216,63,-120),(-12,216,135)),0,4,13⟩
/-- Rotation entry 2135 in the three-prime certificates modulo 17. -/
def o17_2135 : Panels.Entry := ⟨((-15,180,-180),(-252,15,36),(36,180,177)),0,3,7⟩
/-- Rotation entry 2136 in the three-prime certificates modulo 17. -/
def o17_2136 : Panels.Entry := ⟨((-91,230,-62),(-238,-85,34),(10,70,245)),2,3,16⟩
/-- Rotation entry 2137 in the three-prime certificates modulo 17. -/
def o17_2137 : Panels.Entry := ⟨((203,146,-50),(154,-197,50),(10,70,245)),2,4,16⟩
/-- Rotation entry 2138 in the three-prime certificates modulo 17. -/
def o17_2138 : Panels.Entry := ⟨((-155,202,14),(-70,-70,235),(190,139,98)),2,6,11⟩
/-- Rotation entry 2139 in the three-prime certificates modulo 17. -/
def o17_2139 : Panels.Entry := ⟨((187,170,34),(134,-110,-187),(110,-155,170)),3,3,4⟩
/-- Rotation entry 2140 in the three-prime certificates modulo 17. -/
def o17_2140 : Panels.Entry := ⟨((59,238,-70),(-238,34,-85),(-70,85,230)),3,4,3⟩
/-- Rotation entry 2141 in the three-prime certificates modulo 17. -/
def o17_2141 : Panels.Entry := ⟨((85,170,-170),(-194,-58,-155),(-142,181,110)),3,4,11⟩
/-- Rotation entry 2142 in the three-prime certificates modulo 17. -/
def o17_2142 : Panels.Entry := ⟨((5,226,-118),(-170,-85,-170),(-190,82,149)),3,6,12⟩
/-- Rotation entry 2143 in the three-prime certificates modulo 17. -/
def o17_2143 : Panels.Entry := ⟨((-85,142,194),(-170,110,-155),(170,181,-58)),3,6,18⟩
/-- Rotation entry 2144 in the three-prime certificates modulo 17. -/
def o17_2144 : Panels.Entry := ⟨((-91,238,10),(-230,-85,-70),(62,34,-245)),4,4,3⟩
/-- Rotation entry 2145 in the three-prime certificates modulo 17. -/
def o17_2145 : Panels.Entry := ⟨((133,206,-70),(-190,70,-155),(-106,133,190)),4,4,7⟩
/-- Rotation entry 2146 in the three-prime certificates modulo 17. -/
def o17_2146 : Panels.Entry := ⟨((187,134,110),(34,-187,170),(170,-110,-155)),4,4,17⟩
/-- Rotation entry 2147 in the three-prime certificates modulo 17. -/
def o17_2147 : Panels.Entry := ⟨((-85,238,34),(-230,-70,-85),(-70,-59,238)),4,5,4⟩
/-- Rotation entry 2148 in the three-prime certificates modulo 17. -/
def o17_2148 : Panels.Entry := ⟨((149,190,-82),(170,-170,-85),(-118,-5,-226)),3,3,5⟩
/-- Rotation entry 2149 in the three-prime certificates modulo 17. -/
def o17_2149 : Panels.Entry := ⟨((-5,170,-190),(110,-170,-155),(230,85,70)),4,0,3⟩
/-- Rotation entry 2150 in the three-prime certificates modulo 17. -/
def o17_2150 : Panels.Entry := ⟨((-135,216,12),(-180,-120,135),(-120,-63,-216)),0,6,5⟩
/-- Rotation entry 2151 in the three-prime certificates modulo 17. -/
def o17_2151 : Panels.Entry := ⟨((255,0,0),(0,39,-252),(0,252,39)),0,6,18⟩
/-- Rotation entry 2152 in the three-prime certificates modulo 17. -/
def o17_2152 : Panels.Entry := ⟨((-149,190,-82),(-170,-170,-85),(-118,5,226)),2,2,8⟩
/-- Rotation entry 2153 in the three-prime certificates modulo 17. -/
def o17_2153 : Panels.Entry := ⟨((107,230,-26),(226,-110,-43),(-50,-5,-250)),2,3,6⟩
/-- Rotation entry 2154 in the three-prime certificates modulo 17. -/
def o17_2154 : Panels.Entry := ⟨((155,110,-170),(170,-187,34),(110,134,187)),2,5,4⟩
/-- Rotation entry 2155 in the three-prime certificates modulo 17. -/
def o17_2155 : Panels.Entry := ⟨((-5,226,-118),(170,-85,-170),(-190,-82,-149)),2,6,13⟩
/-- Rotation entry 2156 in the three-prime certificates modulo 17. -/
def o17_2156 : Panels.Entry := ⟨((5,250,50),(110,43,-226),(-230,26,-107)),3,5,13⟩
/-- Rotation entry 2157 in the three-prime certificates modulo 17. -/
def o17_2157 : Panels.Entry := ⟨((245,50,-50),(-70,197,-146),(10,154,203)),2,6,6⟩
/-- Rotation entry 2158 in the three-prime certificates modulo 17. -/
def o17_2158 : Panels.Entry := ⟨((155,170,-110),(194,-85,142),(58,-170,-181)),2,2,2⟩
/-- Rotation entry 2159 in the three-prime certificates modulo 17. -/
def o17_2159 : Panels.Entry := ⟨((-135,72,204),(-120,-225,0),(180,-96,153)),0,6,4⟩
/-- Rotation entry 2160 in the three-prime certificates modulo 17. -/
def o17_2160 : Panels.Entry := ⟨((-85,34,238),(-170,-187,-34),(170,-170,85)),4,6,0⟩
/-- Rotation entry 2161 in the three-prime certificates modulo 17. -/
def o17_2161 : Panels.Entry := ⟨((-85,-34,238),(-170,187,-34),(170,170,85)),2,5,0⟩
/-- Rotation entry 2162 in the three-prime certificates modulo 17. -/
def o17_2162 : Panels.Entry := ⟨((-85,230,-70),(-170,-110,-155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 2163 in the three-prime certificates modulo 17. -/
def o17_2163 : Panels.Entry := ⟨((-225,72,96),(0,-204,153),(120,135,180)),0,5,13⟩
/-- Rotation entry 2164 in the three-prime certificates modulo 17. -/
def o17_2164 : Panels.Entry := ⟨((-107,26,230),(-226,43,-110),(50,250,-5)),4,4,8⟩
/-- Rotation entry 2165 in the three-prime certificates modulo 17. -/
def o17_2165 : Panels.Entry := ⟨((-15,180,180),(252,-15,36),(-36,-180,177)),0,2,8⟩
/-- Rotation entry 2166 in the three-prime certificates modulo 17. -/
def o17_2166 : Panels.Entry := ⟨((15,252,-36),(-180,36,177),(-180,-15,-180)),0,6,9⟩
/-- Rotation entry 2167 in the three-prime certificates modulo 17. -/
def o17_2167 : Panels.Entry := ⟨((155,190,-70),(202,-139,70),(14,-98,-235)),3,1,10⟩
/-- Rotation entry 2168 in the three-prime certificates modulo 17. -/
def o17_2168 : Panels.Entry := ⟨((-85,70,-230),(34,-238,-85),(238,59,-70)),4,1,18⟩
/-- Rotation entry 2169 in the three-prime certificates modulo 17. -/
def o17_2169 : Panels.Entry := ⟨((187,50,-166),(-170,5,-190),(-34,250,37)),4,3,17⟩
/-- Rotation entry 2170 in the three-prime certificates modulo 17. -/
def o17_2170 : Panels.Entry := ⟨((85,194,-142),(170,-155,-110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 2171 in the three-prime certificates modulo 17. -/
def o17_2171 : Panels.Entry := ⟨((-15,180,180),(252,-15,36),(36,180,-177)),0,2,8⟩
/-- Rotation entry 2172 in the three-prime certificates modulo 17. -/
def o17_2172 : Panels.Entry := ⟨((177,-36,-180),(180,-15,180),(36,252,-15)),0,4,15⟩
/-- Rotation entry 2173 in the three-prime certificates modulo 17. -/
def o17_2173 : Panels.Entry := ⟨((-63,120,-216),(-216,-135,-12),(120,-180,-135)),0,3,15⟩
/-- Rotation entry 2174 in the three-prime certificates modulo 17. -/
def o17_2174 : Panels.Entry := ⟨((245,10,-70),(50,154,197),(-50,203,-146)),3,5,14⟩
/-- Rotation entry 2175 in the three-prime certificates modulo 17. -/
def o17_2175 : Panels.Entry := ⟨((37,34,-250),(-166,-187,-50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 2176 in the three-prime certificates modulo 17. -/
def o17_2176 : Panels.Entry := ⟨((133,106,-190),(-206,133,-70),(-70,-190,-155)),2,4,9⟩
/-- Rotation entry 2177 in the three-prime certificates modulo 17. -/
def o17_2177 : Panels.Entry := ⟨((91,-10,-238),(230,70,85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 2178 in the three-prime certificates modulo 17. -/
def o17_2178 : Panels.Entry := ⟨((-5,254,-22),(230,-5,-110),(-110,-22,-229)),4,6,15⟩
/-- Rotation entry 2179 in the three-prime certificates modulo 17. -/
def o17_2179 : Panels.Entry := ⟨((135,204,72),(120,0,-225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 2180 in the three-prime certificates modulo 17. -/
def o17_2180 : Panels.Entry := ⟨((5,230,-110),(250,-26,-43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 2181 in the three-prime certificates modulo 17. -/
def o17_2181 : Panels.Entry := ⟨((-37,250,-34),(166,50,187),(-190,-5,170)),3,3,1⟩
/-- Rotation entry 2182 in the three-prime certificates modulo 17. -/
def o17_2182 : Panels.Entry := ⟨((-245,62,34),(-70,-230,-85),(-10,91,-238)),3,6,1⟩
/-- Rotation entry 2183 in the three-prime certificates modulo 17. -/
def o17_2183 : Panels.Entry := ⟨((-155,14,-202),(-190,-98,139),(-70,235,70)),4,6,10⟩
/-- Rotation entry 2184 in the three-prime certificates modulo 17. -/
def o17_2184 : Panels.Entry := ⟨((-155,190,-70),(-14,-98,-235),(-202,-139,70)),2,4,15⟩
/-- Rotation entry 2185 in the three-prime certificates modulo 17. -/
def o17_2185 : Panels.Entry := ⟨((-85,70,230),(238,-10,91),(34,245,-62)),3,3,17⟩
/-- Rotation entry 2186 in the three-prime certificates modulo 17. -/
def o17_2186 : Panels.Entry := ⟨((-155,170,-110),(-170,-34,187),(-110,-187,-134)),3,6,3⟩
/-- Rotation entry 2187 in the three-prime certificates modulo 17. -/
def o17_2187 : Panels.Entry := ⟨((-245,50,50),(-10,-203,154),(70,146,197)),4,6,8⟩
/-- Rotation entry 2188 in the three-prime certificates modulo 17. -/
def o17_2188 : Panels.Entry := ⟨((85,170,-170),(34,170,187),(-238,85,-34)),3,2,0⟩
/-- Rotation entry 2189 in the three-prime certificates modulo 17. -/
def o17_2189 : Panels.Entry := ⟨((85,230,-70),(-34,85,238),(-238,70,-59)),4,2,17⟩
/-- Rotation entry 2190 in the three-prime certificates modulo 17. -/
def o17_2190 : Panels.Entry := ⟨((-187,170,34),(134,110,187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 2191 in the three-prime certificates modulo 17. -/
def o17_2191 : Panels.Entry := ⟨((-37,166,-190),(-250,-50,5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 2192 in the three-prime certificates modulo 17. -/
def o17_2192 : Panels.Entry := ⟨((155,110,-170),(170,-187,34),(-110,-134,-187)),2,5,4⟩
/-- Rotation entry 2193 in the three-prime certificates modulo 17. -/
def o17_2193 : Panels.Entry := ⟨((5,-190,-170),(226,82,-85),(-118,149,-170)),2,4,1⟩
/-- Rotation entry 2194 in the three-prime certificates modulo 17. -/
def o17_2194 : Panels.Entry := ⟨((-181,110,142),(58,-155,194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 2195 in the three-prime certificates modulo 17. -/
def o17_2195 : Panels.Entry := ⟨((5,230,110),(190,70,-155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 2196 in the three-prime certificates modulo 17. -/
def o17_2196 : Panels.Entry := ⟨((-85,170,-170),(230,110,-5),(-70,155,190)),2,0,14⟩
/-- Rotation entry 2197 in the three-prime certificates modulo 17. -/
def o17_2197 : Panels.Entry := ⟨((63,216,-120),(216,12,135),(-120,135,180)),0,4,12⟩
/-- Rotation entry 2198 in the three-prime certificates modulo 17. -/
def o17_2198 : Panels.Entry := ⟨((-181,170,-58),(-110,-170,-155),(142,85,-194)),1,2,2⟩
/-- Rotation entry 2199 in the three-prime certificates modulo 17. -/
def o17_2199 : Panels.Entry := ⟨((-235,70,-70),(-98,-139,190),(14,202,155)),3,1,6⟩
/-- Rotation entry 2200 in the three-prime certificates modulo 17. -/
def o17_2200 : Panels.Entry := ⟨((91,230,-62),(10,-70,-245),(-238,85,-34)),3,2,9⟩
/-- Rotation entry 2201 in the three-prime certificates modulo 17. -/
def o17_2201 : Panels.Entry := ⟨((-37,190,-166),(250,5,-50),(34,170,187)),3,2,13⟩
/-- Rotation entry 2202 in the three-prime certificates modulo 17. -/
def o17_2202 : Panels.Entry := ⟨((-59,-70,238),(238,-85,34),(70,230,85)),3,2,1⟩
/-- Rotation entry 2203 in the three-prime certificates modulo 17. -/
def o17_2203 : Panels.Entry := ⟨((-139,202,70),(-98,14,-235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 2204 in the three-prime certificates modulo 17. -/
def o17_2204 : Panels.Entry := ⟨((-133,70,206),(190,155,70),(106,-190,133)),3,2,5⟩
/-- Rotation entry 2205 in the three-prime certificates modulo 17. -/
def o17_2205 : Panels.Entry := ⟨((-139,-202,70),(-98,-14,-235),(-190,155,70)),2,1,8⟩
/-- Rotation entry 2206 in the three-prime certificates modulo 17. -/
def o17_2206 : Panels.Entry := ⟨((-15,-180,-180),(-252,-15,36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 2207 in the three-prime certificates modulo 17. -/
def o17_2207 : Panels.Entry := ⟨((59,-238,-70),(-238,-34,-85),(-70,-85,230)),1,1,3⟩
/-- Rotation entry 2208 in the three-prime certificates modulo 17. -/
def o17_2208 : Panels.Entry := ⟨((85,-170,-170),(-194,58,-155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 2209 in the three-prime certificates modulo 17. -/
def o17_2209 : Panels.Entry := ⟨((187,-170,34),(134,110,-187),(110,155,170)),1,3,1⟩
/-- Rotation entry 2210 in the three-prime certificates modulo 17. -/
def o17_2210 : Panels.Entry := ⟨((5,-226,-118),(-170,85,-170),(-190,-82,149)),1,5,14⟩
/-- Rotation entry 2211 in the three-prime certificates modulo 17. -/
def o17_2211 : Panels.Entry := ⟨((-85,-142,194),(-170,-110,-155),(170,-181,-58)),1,5,17⟩
/-- Rotation entry 2212 in the three-prime certificates modulo 17. -/
def o17_2212 : Panels.Entry := ⟨((-91,-238,10),(-230,85,-70),(62,-34,-245)),2,1,3⟩
/-- Rotation entry 2213 in the three-prime certificates modulo 17. -/
def o17_2213 : Panels.Entry := ⟨((133,-206,-70),(-190,-70,-155),(-106,-133,190)),2,1,5⟩
/-- Rotation entry 2214 in the three-prime certificates modulo 17. -/
def o17_2214 : Panels.Entry := ⟨((187,-134,110),(34,187,170),(170,110,-155)),2,1,18⟩
/-- Rotation entry 2215 in the three-prime certificates modulo 17. -/
def o17_2215 : Panels.Entry := ⟨((-85,-238,34),(-230,70,-85),(-70,59,238)),2,6,1⟩
/-- Rotation entry 2216 in the three-prime certificates modulo 17. -/
def o17_2216 : Panels.Entry := ⟨((203,-146,-50),(154,197,50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 2217 in the three-prime certificates modulo 17. -/
def o17_2217 : Panels.Entry := ⟨((85,-70,230),(34,245,62),(238,-10,-91)),4,2,18⟩
/-- Rotation entry 2218 in the three-prime certificates modulo 17. -/
def o17_2218 : Panels.Entry := ⟨((-91,-230,-62),(-238,85,34),(10,-70,245)),4,3,10⟩
/-- Rotation entry 2219 in the three-prime certificates modulo 17. -/
def o17_2219 : Panels.Entry := ⟨((-155,-202,14),(-70,70,235),(190,-139,98)),4,5,13⟩
/-- Rotation entry 2220 in the three-prime certificates modulo 17. -/
def o17_2220 : Panels.Entry := ⟨((149,-190,-82),(170,170,-85),(-118,5,-226)),1,3,7⟩
/-- Rotation entry 2221 in the three-prime certificates modulo 17. -/
def o17_2221 : Panels.Entry := ⟨((-5,-170,-190),(110,170,-155),(230,-85,70)),2,0,3⟩
/-- Rotation entry 2222 in the three-prime certificates modulo 17. -/
def o17_2222 : Panels.Entry := ⟨((-135,-216,12),(-180,120,135),(-120,63,-216)),0,5,7⟩
/-- Rotation entry 2223 in the three-prime certificates modulo 17. -/
def o17_2223 : Panels.Entry := ⟨((255,0,0),(0,-39,-252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 2224 in the three-prime certificates modulo 17. -/
def o17_2224 : Panels.Entry := ⟨((5,-250,50),(110,-43,-226),(-230,-26,-107)),1,6,11⟩
/-- Rotation entry 2225 in the three-prime certificates modulo 17. -/
def o17_2225 : Panels.Entry := ⟨((-149,-190,-82),(-170,170,-85),(-118,-5,226)),4,2,6⟩
/-- Rotation entry 2226 in the three-prime certificates modulo 17. -/
def o17_2226 : Panels.Entry := ⟨((107,-230,-26),(226,110,-43),(-50,5,-250)),4,3,8⟩
/-- Rotation entry 2227 in the three-prime certificates modulo 17. -/
def o17_2227 : Panels.Entry := ⟨((-5,-226,-118),(170,85,-170),(-190,82,-149)),4,5,11⟩
/-- Rotation entry 2228 in the three-prime certificates modulo 17. -/
def o17_2228 : Panels.Entry := ⟨((155,-110,-170),(170,187,34),(110,-134,187)),4,6,1⟩
/-- Rotation entry 2229 in the three-prime certificates modulo 17. -/
def o17_2229 : Panels.Entry := ⟨((5,-50,250),(-190,166,37),(-170,-187,-34)),4,6,16⟩
/-- Rotation entry 2230 in the three-prime certificates modulo 17. -/
def o17_2230 : Panels.Entry := ⟨((245,-50,-50),(-70,-197,-146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 2231 in the three-prime certificates modulo 17. -/
def o17_2231 : Panels.Entry := ⟨((155,-170,-110),(194,85,142),(58,170,-181)),4,2,2⟩
/-- Rotation entry 2232 in the three-prime certificates modulo 17. -/
def o17_2232 : Panels.Entry := ⟨((-135,-72,204),(-120,225,0),(180,96,153)),0,5,1⟩
/-- Rotation entry 2233 in the three-prime certificates modulo 17. -/
def o17_2233 : Panels.Entry := ⟨((-85,-230,-70),(-170,110,-155),(170,-5,-190)),3,0,18⟩
/-- Rotation entry 2234 in the three-prime certificates modulo 17. -/
def o17_2234 : Panels.Entry := ⟨((-225,-72,96),(0,204,153),(120,-135,180)),0,6,11⟩
/-- Rotation entry 2235 in the three-prime certificates modulo 17. -/
def o17_2235 : Panels.Entry := ⟨((-107,-26,230),(-226,-43,-110),(50,-250,-5)),2,1,6⟩
/-- Rotation entry 2236 in the three-prime certificates modulo 17. -/
def o17_2236 : Panels.Entry := ⟨((-15,-180,180),(252,15,36),(-36,180,177)),0,2,6⟩
/-- Rotation entry 2237 in the three-prime certificates modulo 17. -/
def o17_2237 : Panels.Entry := ⟨((15,-252,-36),(-180,-36,177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 2238 in the three-prime certificates modulo 17. -/
def o17_2238 : Panels.Entry := ⟨((155,-190,-70),(202,139,70),(14,98,-235)),1,4,16⟩
/-- Rotation entry 2239 in the three-prime certificates modulo 17. -/
def o17_2239 : Panels.Entry := ⟨((187,-50,-166),(-170,-5,-190),(-34,-250,37)),2,3,18⟩
/-- Rotation entry 2240 in the three-prime certificates modulo 17. -/
def o17_2240 : Panels.Entry := ⟨((-85,-70,-230),(34,238,-85),(238,-59,-70)),2,4,17⟩
/-- Rotation entry 2241 in the three-prime certificates modulo 17. -/
def o17_2241 : Panels.Entry := ⟨((85,-194,-142),(170,155,-110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 2242 in the three-prime certificates modulo 17. -/
def o17_2242 : Panels.Entry := ⟨((177,36,-180),(180,15,180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 2243 in the three-prime certificates modulo 17. -/
def o17_2243 : Panels.Entry := ⟨((-15,-180,180),(252,15,36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 2244 in the three-prime certificates modulo 17. -/
def o17_2244 : Panels.Entry := ⟨((-63,-120,-216),(-216,135,-12),(120,180,-135)),0,3,9⟩
/-- Rotation entry 2245 in the three-prime certificates modulo 17. -/
def o17_2245 : Panels.Entry := ⟨((-135,-216,-12),(-120,63,216),(-180,120,-135)),0,6,8⟩
/-- Rotation entry 2246 in the three-prime certificates modulo 17. -/
def o17_2246 : Panels.Entry := ⟨((245,-10,-70),(50,-154,197),(-50,-203,-146)),1,6,12⟩
/-- Rotation entry 2247 in the three-prime certificates modulo 17. -/
def o17_2247 : Panels.Entry := ⟨((37,-34,-250),(-166,187,-50),(190,170,5)),4,1,2⟩
/-- Rotation entry 2248 in the three-prime certificates modulo 17. -/
def o17_2248 : Panels.Entry := ⟨((91,10,-238),(230,-70,85),(-62,-245,-34)),2,3,1⟩
/-- Rotation entry 2249 in the three-prime certificates modulo 17. -/
def o17_2249 : Panels.Entry := ⟨((-5,-254,-22),(230,5,-110),(-110,22,-229)),2,5,9⟩
/-- Rotation entry 2250 in the three-prime certificates modulo 17. -/
def o17_2250 : Panels.Entry := ⟨((-155,-14,-202),(-190,98,139),(-70,-235,70)),2,5,16⟩
/-- Rotation entry 2251 in the three-prime certificates modulo 17. -/
def o17_2251 : Panels.Entry := ⟨((135,-204,72),(120,0,-225),(-180,-153,-96)),0,6,2⟩
/-- Rotation entry 2252 in the three-prime certificates modulo 17. -/
def o17_2252 : Panels.Entry := ⟨((-37,-250,-34),(166,-50,187),(-190,5,170)),1,3,4⟩
/-- Rotation entry 2253 in the three-prime certificates modulo 17. -/
def o17_2253 : Panels.Entry := ⟨((-245,-62,34),(-70,230,-85),(-10,-91,-238)),1,5,4⟩
/-- Rotation entry 2254 in the three-prime certificates modulo 17. -/
def o17_2254 : Panels.Entry := ⟨((-155,-202,14),(-70,70,235),(-190,139,-98)),4,5,13⟩
/-- Rotation entry 2255 in the three-prime certificates modulo 17. -/
def o17_2255 : Panels.Entry := ⟨((5,-230,-110),(250,26,-43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 2256 in the three-prime certificates modulo 17. -/
def o17_2256 : Panels.Entry := ⟨((-85,-70,230),(238,10,91),(34,-245,-62)),1,3,18⟩
/-- Rotation entry 2257 in the three-prime certificates modulo 17. -/
def o17_2257 : Panels.Entry := ⟨((-155,-170,-110),(-170,34,187),(-110,187,-134)),1,5,3⟩
/-- Rotation entry 2258 in the three-prime certificates modulo 17. -/
def o17_2258 : Panels.Entry := ⟨((-155,-190,-70),(-14,98,-235),(-202,139,70)),4,1,9⟩
/-- Rotation entry 2259 in the three-prime certificates modulo 17. -/
def o17_2259 : Panels.Entry := ⟨((-245,-50,50),(-10,203,154),(70,-146,197)),2,5,6⟩
/-- Rotation entry 2260 in the three-prime certificates modulo 17. -/
def o17_2260 : Panels.Entry := ⟨((85,-170,-170),(34,-170,187),(-238,-85,-34)),1,2,0⟩
/-- Rotation entry 2261 in the three-prime certificates modulo 17. -/
def o17_2261 : Panels.Entry := ⟨((85,-230,-70),(-34,-85,238),(-238,-70,-59)),2,2,18⟩
/-- Rotation entry 2262 in the three-prime certificates modulo 17. -/
def o17_2262 : Panels.Entry := ⟨((-37,-166,-190),(-250,50,5),(34,187,-170)),1,1,9⟩
/-- Rotation entry 2263 in the three-prime certificates modulo 17. -/
def o17_2263 : Panels.Entry := ⟨((85,70,-230),(238,10,91),(34,-245,-62)),1,3,18⟩
/-- Rotation entry 2264 in the three-prime certificates modulo 17. -/
def o17_2264 : Panels.Entry := ⟨((155,-110,-170),(170,187,34),(-110,134,-187)),4,6,1⟩
/-- Rotation entry 2265 in the three-prime certificates modulo 17. -/
def o17_2265 : Panels.Entry := ⟨((5,190,-170),(226,-82,-85),(-118,-149,-170)),4,1,4⟩
/-- Rotation entry 2266 in the three-prime certificates modulo 17. -/
def o17_2266 : Panels.Entry := ⟨((-181,-110,142),(58,155,194),(-170,170,-85)),4,2,9⟩
/-- Rotation entry 2267 in the three-prime certificates modulo 17. -/
def o17_2267 : Panels.Entry := ⟨((5,-230,110),(190,-70,-155),(170,85,170)),3,0,8⟩
/-- Rotation entry 2268 in the three-prime certificates modulo 17. -/
def o17_2268 : Panels.Entry := ⟨((-85,-170,-170),(230,-110,-5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 2269 in the three-prime certificates modulo 17. -/
def o17_2269 : Panels.Entry := ⟨((63,-216,-120),(216,-12,135),(-120,-135,180)),0,1,14⟩
/-- Rotation entry 2270 in the three-prime certificates modulo 17. -/
def o17_2270 : Panels.Entry := ⟨((-37,-190,-166),(250,-5,-50),(34,-170,187)),1,2,11⟩
/-- Rotation entry 2271 in the three-prime certificates modulo 17. -/
def o17_2271 : Panels.Entry := ⟨((91,-230,-62),(10,70,-245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 2272 in the three-prime certificates modulo 17. -/
def o17_2272 : Panels.Entry := ⟨((-235,-70,-70),(-98,139,190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 2273 in the three-prime certificates modulo 17. -/
def o17_2273 : Panels.Entry := ⟨((-181,-170,-58),(-110,170,-155),(-142,85,194)),3,2,2⟩
/-- Rotation entry 2274 in the three-prime certificates modulo 17. -/
def o17_2274 : Panels.Entry := ⟨((-59,70,238),(238,85,34),(70,-230,85)),1,2,4⟩
/-- Rotation entry 2275 in the three-prime certificates modulo 17. -/
def o17_2275 : Panels.Entry := ⟨((-133,-70,206),(190,-155,70),(106,190,133)),1,2,7⟩
/-- Rotation entry 2276 in the three-prime certificates modulo 17. -/
def o17_2276 : Panels.Entry := ⟨((5,22,254),(-230,110,-5),(-110,-229,22)),3,6,11⟩
/-- Rotation entry 2277 in the three-prime certificates modulo 17. -/
def o17_2277 : Panels.Entry := ⟨((5,-170,190),(226,-85,-82),(118,170,149)),4,2,3⟩
/-- Rotation entry 2278 in the three-prime certificates modulo 17. -/
def o17_2278 : Panels.Entry := ⟨((37,34,250),(190,-170,-5),(-166,-187,50)),1,4,3⟩
/-- Rotation entry 2279 in the three-prime certificates modulo 17. -/
def o17_2279 : Panels.Entry := ⟨((-155,70,190),(-202,-70,-139),(14,-235,98)),1,3,14⟩
/-- Rotation entry 2280 in the three-prime certificates modulo 17. -/
def o17_2280 : Panels.Entry := ⟨((85,34,238),(230,-85,-70),(70,238,-59)),1,6,2⟩
/-- Rotation entry 2281 in the three-prime certificates modulo 17. -/
def o17_2281 : Panels.Entry := ⟨((-43,250,26),(-110,5,-230),(-226,-50,107)),3,2,10⟩
/-- Rotation entry 2282 in the three-prime certificates modulo 17. -/
def o17_2282 : Panels.Entry := ⟨((-197,-50,154),(-146,-50,-203),(-70,245,-10)),1,2,8⟩
/-- Rotation entry 2283 in the three-prime certificates modulo 17. -/
def o17_2283 : Panels.Entry := ⟨((37,-34,250),(190,170,-5),(-166,187,50)),3,1,3⟩
/-- Rotation entry 2284 in the three-prime certificates modulo 17. -/
def o17_2284 : Panels.Entry := ⟨((-181,170,-58),(-110,-170,-155),(-142,-85,194)),1,2,2⟩
/-- Rotation entry 2285 in the three-prime certificates modulo 17. -/
def o17_2285 : Panels.Entry := ⟨((-5,118,226),(170,170,-85),(190,-149,82)),1,6,16⟩
/-- Rotation entry 2286 in the three-prime certificates modulo 17. -/
def o17_2286 : Panels.Entry := ⟨((-91,62,230),(-10,245,-70),(238,34,85)),1,1,12⟩
/-- Rotation entry 2287 in the three-prime certificates modulo 17. -/
def o17_2287 : Panels.Entry := ⟨((5,-22,254),(-230,-110,-5),(-110,229,22)),1,5,13⟩
/-- Rotation entry 2288 in the three-prime certificates modulo 17. -/
def o17_2288 : Panels.Entry := ⟨((5,170,190),(226,85,-82),(118,-170,149)),2,2,3⟩
/-- Rotation entry 2289 in the three-prime certificates modulo 17. -/
def o17_2289 : Panels.Entry := ⟨((-155,-70,190),(-202,70,-139),(14,235,98)),3,3,12⟩
/-- Rotation entry 2290 in the three-prime certificates modulo 17. -/
def o17_2290 : Panels.Entry := ⟨((39,-252,0),(252,39,0),(0,0,255)),0,4,4⟩
/-- Rotation entry 2291 in the three-prime certificates modulo 17. -/
def o17_2291 : Panels.Entry := ⟨((85,-34,238),(230,85,-70),(70,-238,-59)),3,5,2⟩
/-- Rotation entry 2292 in the three-prime certificates modulo 17. -/
def o17_2292 : Panels.Entry := ⟨((-5,-118,226),(170,-170,-85),(190,149,82)),3,5,10⟩
/-- Rotation entry 2293 in the three-prime certificates modulo 17. -/
def o17_2293 : Panels.Entry := ⟨((-43,-250,26),(-110,-5,-230),(-226,50,107)),1,2,16⟩
/-- Rotation entry 2294 in the three-prime certificates modulo 17. -/
def o17_2294 : Panels.Entry := ⟨((-197,50,154),(-146,50,-203),(-70,-245,-10)),3,2,6⟩
/-- Rotation entry 2295 in the three-prime certificates modulo 17. -/
def o17_2295 : Panels.Entry := ⟨((-187,110,134),(-34,170,-187),(-170,-155,-110)),1,2,18⟩
/-- Rotation entry 2296 in the three-prime certificates modulo 17. -/
def o17_2296 : Panels.Entry := ⟨((139,-70,202),(98,235,14),(-190,70,155)),3,2,8⟩
/-- Rotation entry 2297 in the three-prime certificates modulo 17. -/
def o17_2297 : Panels.Entry := ⟨((-5,50,250),(-110,-226,43),(230,-107,26)),3,6,15⟩
/-- Rotation entry 2298 in the three-prime certificates modulo 17. -/
def o17_2298 : Panels.Entry := ⟨((139,70,202),(98,-235,14),(-190,-70,155)),1,2,6⟩
/-- Rotation entry 2299 in the three-prime certificates modulo 17. -/
def o17_2299 : Panels.Entry := ⟨((-187,-110,134),(-34,-170,-187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 2300 in the three-prime certificates modulo 17. -/
def o17_2300 : Panels.Entry := ⟨((-5,-50,250),(-110,226,43),(230,107,26)),1,5,9⟩
/-- Rotation entry 2301 in the three-prime certificates modulo 17. -/
def o17_2301 : Panels.Entry := ⟨((135,12,-216),(120,-216,63),(180,135,120)),0,6,7⟩
/-- Rotation entry 2302 in the three-prime certificates modulo 17. -/
def o17_2302 : Panels.Entry := ⟨((245,-34,-62),(70,85,230),(10,238,-91)),2,5,2⟩
/-- Rotation entry 2303 in the three-prime certificates modulo 17. -/
def o17_2303 : Panels.Entry := ⟨((5,230,-110),(-250,26,43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 2304 in the three-prime certificates modulo 17. -/
def o17_2304 : Panels.Entry := ⟨((-155,170,-110),(110,187,134),(170,34,-187)),3,6,3⟩
/-- Rotation entry 2305 in the three-prime certificates modulo 17. -/
def o17_2305 : Panels.Entry := ⟨((37,-166,-190),(-250,-50,-5),(-34,187,-170)),4,4,16⟩
/-- Rotation entry 2306 in the three-prime certificates modulo 17. -/
def o17_2306 : Panels.Entry := ⟨((181,170,-58),(142,-85,194),(-110,170,155)),4,3,3⟩
/-- Rotation entry 2307 in the three-prime certificates modulo 17. -/
def o17_2307 : Panels.Entry := ⟨((-149,-118,-170),(-82,226,-85),(190,5,-170)),3,4,1⟩
/-- Rotation entry 2308 in the three-prime certificates modulo 17. -/
def o17_2308 : Panels.Entry := ⟨((-155,-170,-110),(110,-187,134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 2309 in the three-prime certificates modulo 17. -/
def o17_2309 : Panels.Entry := ⟨((-155,190,70),(-190,-106,-133),(70,133,-206)),1,5,16⟩
/-- Rotation entry 2310 in the three-prime certificates modulo 17. -/
def o17_2310 : Panels.Entry := ⟨((37,190,-166),(250,-5,50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 2311 in the three-prime certificates modulo 17. -/
def o17_2311 : Panels.Entry := ⟨((155,70,-190),(190,-133,106),(-70,-206,-133)),3,5,12⟩
/-- Rotation entry 2312 in the three-prime certificates modulo 17. -/
def o17_2312 : Panels.Entry := ⟨((155,-70,-190),(190,133,106),(-70,206,-133)),1,6,14⟩
/-- Rotation entry 2313 in the three-prime certificates modulo 17. -/
def o17_2313 : Panels.Entry := ⟨((-177,180,36),(-180,-180,15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 2314 in the three-prime certificates modulo 17. -/
def o17_2314 : Panels.Entry := ⟨((135,-12,-216),(120,216,63),(180,-135,120)),0,5,5⟩
/-- Rotation entry 2315 in the three-prime certificates modulo 17. -/
def o17_2315 : Panels.Entry := ⟨((37,166,-190),(-250,50,-5),(-34,-187,-170)),2,1,10⟩
/-- Rotation entry 2316 in the three-prime certificates modulo 17. -/
def o17_2316 : Panels.Entry := ⟨((245,34,-62),(70,-85,230),(10,-238,-91)),4,6,2⟩
/-- Rotation entry 2317 in the three-prime certificates modulo 17. -/
def o17_2317 : Panels.Entry := ⟨((5,-230,-110),(-250,-26,43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 2318 in the three-prime certificates modulo 17. -/
def o17_2318 : Panels.Entry := ⟨((181,-170,-58),(142,85,194),(-110,-170,155)),2,3,3⟩
/-- Rotation entry 2319 in the three-prime certificates modulo 17. -/
def o17_2319 : Panels.Entry := ⟨((-149,118,-170),(-82,-226,-85),(190,-5,-170)),1,1,4⟩
/-- Rotation entry 2320 in the three-prime certificates modulo 17. -/
def o17_2320 : Panels.Entry := ⟨((-177,-180,36),(-180,180,15),(-36,-15,-252)),0,3,14⟩
/-- Rotation entry 2321 in the three-prime certificates modulo 17. -/
def o17_2321 : Panels.Entry := ⟨((-155,-190,70),(-190,106,-133),(70,-133,-206)),3,6,10⟩
/-- Rotation entry 2322 in the three-prime certificates modulo 17. -/
def o17_2322 : Panels.Entry := ⟨((37,-190,-166),(250,5,50),(-34,-170,187)),4,3,14⟩
/-- Rotation entry 2323 in the three-prime certificates modulo 17. -/
def o17_2323 : Panels.Entry := ⟨((-107,-26,-230),(50,-250,5),(226,43,-110)),1,1,5⟩
/-- Rotation entry 2324 in the three-prime certificates modulo 17. -/
def o17_2324 : Panels.Entry := ⟨((-91,-10,-238),(-62,-245,34),(230,-70,-85)),1,2,1⟩
/-- Rotation entry 2325 in the three-prime certificates modulo 17. -/
def o17_2325 : Panels.Entry := ⟨((-245,70,-10),(62,230,91),(34,85,-238)),2,2,16⟩
/-- Rotation entry 2326 in the three-prime certificates modulo 17. -/
def o17_2326 : Panels.Entry := ⟨((-187,34,-170),(-134,-187,110),(-110,170,155)),4,1,3⟩
/-- Rotation entry 2327 in the three-prime certificates modulo 17. -/
def o17_2327 : Panels.Entry := ⟨((-85,170,-170),(-238,-34,85),(34,187,170)),2,1,0⟩
/-- Rotation entry 2328 in the three-prime certificates modulo 17. -/
def o17_2328 : Panels.Entry := ⟨((-203,154,-10),(-146,-197,-70),(50,50,-245)),2,4,12⟩
/-- Rotation entry 2329 in the three-prime certificates modulo 17. -/
def o17_2329 : Panels.Entry := ⟨((-245,-62,-34),(-10,-91,238),(-70,230,85)),2,6,4⟩
/-- Rotation entry 2330 in the three-prime certificates modulo 17. -/
def o17_2330 : Panels.Entry := ⟨((-107,26,-230),(50,250,5),(226,-43,-110)),3,4,7⟩
/-- Rotation entry 2331 in the three-prime certificates modulo 17. -/
def o17_2331 : Panels.Entry := ⟨((-155,110,-170),(58,-181,-170),(-194,-142,85)),3,1,1⟩
/-- Rotation entry 2332 in the three-prime certificates modulo 17. -/
def o17_2332 : Panels.Entry := ⟨((-235,70,70),(98,139,190),(14,202,-155)),4,1,5⟩
/-- Rotation entry 2333 in the three-prime certificates modulo 17. -/
def o17_2333 : Panels.Entry := ⟨((-187,-34,-170),(-134,187,110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 2334 in the three-prime certificates modulo 17. -/
def o17_2334 : Panels.Entry := ⟨((-91,10,-238),(-62,245,34),(230,70,-85)),3,2,4⟩
/-- Rotation entry 2335 in the three-prime certificates modulo 17. -/
def o17_2335 : Panels.Entry := ⟨((-245,-70,-10),(62,-230,91),(34,-85,-238)),4,2,10⟩
/-- Rotation entry 2336 in the three-prime certificates modulo 17. -/
def o17_2336 : Panels.Entry := ⟨((-85,-170,-170),(-238,34,85),(34,-187,170)),4,4,0⟩
/-- Rotation entry 2337 in the three-prime certificates modulo 17. -/
def o17_2337 : Panels.Entry := ⟨((-203,-154,-10),(-146,197,-70),(50,-50,-245)),4,1,14⟩
/-- Rotation entry 2338 in the three-prime certificates modulo 17. -/
def o17_2338 : Panels.Entry := ⟨((-245,62,-34),(-10,91,238),(-70,-230,85)),4,5,1⟩
/-- Rotation entry 2339 in the three-prime certificates modulo 17. -/
def o17_2339 : Panels.Entry := ⟨((-235,-70,70),(98,-139,190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 2340 in the three-prime certificates modulo 17. -/
def o17_2340 : Panels.Entry := ⟨((-155,-110,-170),(58,181,-170),(-194,142,85)),1,4,4⟩
/-- Rotation entry 2341 in the three-prime certificates modulo 17. -/
def o17_2341 : Panels.Entry := ⟨((255,0,0),(0,0,-255),(0,-255,0)),0,0,0⟩
/-- Rotation entry 2342 in the three-prime certificates modulo 17. -/
def o17_2342 : Panels.Entry := ⟨((153,-204,0),(-204,-153,0),(0,0,255)),0,4,0⟩
/-- Rotation entry 2343 in the three-prime certificates modulo 17. -/
def o17_2343 : Panels.Entry := ⟨((187,-170,-34),(-170,-170,-85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 2344 in the three-prime certificates modulo 17. -/
def o17_2344 : Panels.Entry := ⟨((135,-180,120),(-120,-180,-135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 2345 in the three-prime certificates modulo 17. -/
def o17_2345 : Panels.Entry := ⟨((135,-120,-180),(-180,-180,-15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 2346 in the three-prime certificates modulo 17. -/
def o17_2346 : Panels.Entry := ⟨((155,-70,-190),(-170,85,-170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 2347 in the three-prime certificates modulo 17. -/
def o17_2347 : Panels.Entry := ⟨((155,170,-110),(70,85,230),(190,-170,5)),2,0,2⟩
/-- Rotation entry 2348 in the three-prime certificates modulo 17. -/
def o17_2348 : Panels.Entry := ⟨((235,70,-70),(-70,245,10),(70,10,245)),2,0,7⟩
/-- Rotation entry 2349 in the three-prime certificates modulo 17. -/
def o17_2349 : Panels.Entry := ⟨((225,120,0),(72,-135,204),(96,-180,-153)),0,3,1⟩
/-- Rotation entry 2350 in the three-prime certificates modulo 17. -/
def o17_2350 : Panels.Entry := ⟨((225,96,-72),(-120,180,-135),(0,-153,-204)),0,5,16⟩
/-- Rotation entry 2351 in the three-prime certificates modulo 17. -/
def o17_2351 : Panels.Entry := ⟨((255,0,0),(0,231,108),(0,108,-231)),0,5,18⟩
/-- Rotation entry 2352 in the three-prime certificates modulo 17. -/
def o17_2352 : Panels.Entry := ⟨((135,-72,-204),(-180,96,-153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 2353 in the three-prime certificates modulo 17. -/
def o17_2353 : Panels.Entry := ⟨((139,-98,190),(70,235,70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 2354 in the three-prime certificates modulo 17. -/
def o17_2354 : Panels.Entry := ⟨((149,170,-118),(-82,-85,-226),(190,-170,-5)),1,2,3⟩
/-- Rotation entry 2355 in the three-prime certificates modulo 17. -/
def o17_2355 : Panels.Entry := ⟨((85,-170,-170),(-226,5,-118),(-82,-190,149)),1,2,13⟩
/-- Rotation entry 2356 in the three-prime certificates modulo 17. -/
def o17_2356 : Panels.Entry := ⟨((91,-230,-62),(-238,-85,-34),(-10,-70,245)),1,2,15⟩
/-- Rotation entry 2357 in the three-prime certificates modulo 17. -/
def o17_2357 : Panels.Entry := ⟨((-5,-230,-110),(-22,110,-229),(254,5,-22)),1,3,6⟩
/-- Rotation entry 2358 in the three-prime certificates modulo 17. -/
def o17_2358 : Panels.Entry := ⟨((203,-10,-154),(-146,70,-197),(50,245,50)),1,3,9⟩
/-- Rotation entry 2359 in the three-prime certificates modulo 17. -/
def o17_2359 : Panels.Entry := ⟨((203,50,146),(10,-245,70),(154,-50,-197)),1,3,12⟩
/-- Rotation entry 2360 in the three-prime certificates modulo 17. -/
def o17_2360 : Panels.Entry := ⟨((245,-34,62),(-70,-85,230),(10,238,91)),1,6,3⟩
/-- Rotation entry 2361 in the three-prime certificates modulo 17. -/
def o17_2361 : Panels.Entry := ⟨((187,166,50),(-34,-37,250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 2362 in the three-prime certificates modulo 17. -/
def o17_2362 : Panels.Entry := ⟨((5,-250,-50),(-110,43,-226),(230,26,-107)),2,5,12⟩
/-- Rotation entry 2363 in the three-prime certificates modulo 17. -/
def o17_2363 : Panels.Entry := ⟨((235,-98,14),(-70,-139,202),(70,190,155)),2,6,9⟩
/-- Rotation entry 2364 in the three-prime certificates modulo 17. -/
def o17_2364 : Panels.Entry := ⟨((155,-190,70),(70,133,206),(190,106,-133)),2,6,15⟩
/-- Rotation entry 2365 in the three-prime certificates modulo 17. -/
def o17_2365 : Panels.Entry := ⟨((203,-146,50),(-154,-197,50),(-10,70,245)),3,1,9⟩
/-- Rotation entry 2366 in the three-prime certificates modulo 17. -/
def o17_2366 : Panels.Entry := ⟨((245,10,-70),(62,91,230),(-34,238,-85)),3,1,14⟩
/-- Rotation entry 2367 in the three-prime certificates modulo 17. -/
def o17_2367 : Panels.Entry := ⟨((235,-70,70),(-14,155,202),(98,190,-139)),3,3,6⟩
/-- Rotation entry 2368 in the three-prime certificates modulo 17. -/
def o17_2368 : Panels.Entry := ⟨((107,-50,-226),(-230,5,-110),(-26,-250,43)),3,3,16⟩
/-- Rotation entry 2369 in the three-prime certificates modulo 17. -/
def o17_2369 : Panels.Entry := ⟨((85,-70,-230),(-238,10,-91),(34,245,-62)),3,3,17⟩
/-- Rotation entry 2370 in the three-prime certificates modulo 17. -/
def o17_2370 : Panels.Entry := ⟨((155,-170,110),(-110,-187,-134),(170,34,-187)),3,6,3⟩
/-- Rotation entry 2371 in the three-prime certificates modulo 17. -/
def o17_2371 : Panels.Entry := ⟨((187,-34,170),(-50,-250,5),(166,-37,-190)),4,1,8⟩
/-- Rotation entry 2372 in the three-prime certificates modulo 17. -/
def o17_2372 : Panels.Entry := ⟨((155,-170,-110),(-194,-85,-142),(-58,-170,181)),4,2,2⟩
/-- Rotation entry 2373 in the three-prime certificates modulo 17. -/
def o17_2373 : Panels.Entry := ⟨((203,10,154),(-50,245,50),(146,70,-197)),4,2,16⟩
/-- Rotation entry 2374 in the three-prime certificates modulo 17. -/
def o17_2374 : Panels.Entry := ⟨((37,-190,-166),(-34,-170,187),(250,5,50)),4,3,14⟩
/-- Rotation entry 2375 in the three-prime certificates modulo 17. -/
def o17_2375 : Panels.Entry := ⟨((85,-238,-34),(-70,10,-245),(230,91,-62)),4,5,5⟩
/-- Rotation entry 2376 in the three-prime certificates modulo 17. -/
def o17_2376 : Panels.Entry := ⟨((155,-110,-170),(-170,-187,-34),(-110,134,-187)),4,6,1⟩
/-- Rotation entry 2377 in the three-prime certificates modulo 17. -/
def o17_2377 : Panels.Entry := ⟨((153,0,204),(0,255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 2378 in the three-prime certificates modulo 17. -/
def o17_2378 : Panels.Entry := ⟨((255,0,0),(0,225,-120),(0,120,225)),0,0,18⟩
/-- Rotation entry 2379 in the three-prime certificates modulo 17. -/
def o17_2379 : Panels.Entry := ⟨((235,70,70),(-70,-10,245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 2380 in the three-prime certificates modulo 17. -/
def o17_2380 : Panels.Entry := ⟨((245,-10,-70),(-70,-70,-235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 2381 in the three-prime certificates modulo 17. -/
def o17_2381 : Panels.Entry := ⟨((-5,-250,-50),(50,-50,245),(250,5,-50)),3,0,13⟩
/-- Rotation entry 2382 in the three-prime certificates modulo 17. -/
def o17_2382 : Panels.Entry := ⟨((153,204,0),(96,-72,225),(180,-135,-120)),0,1,6⟩
/-- Rotation entry 2383 in the three-prime certificates modulo 17. -/
def o17_2383 : Panels.Entry := ⟨((135,-120,180),(-12,-216,-135),(216,63,-120)),0,1,12⟩
/-- Rotation entry 2384 in the three-prime certificates modulo 17. -/
def o17_2384 : Panels.Entry := ⟨((153,0,-204),(-180,-120,-135),(-96,225,-72)),0,3,6⟩
/-- Rotation entry 2385 in the three-prime certificates modulo 17. -/
def o17_2385 : Panels.Entry := ⟨((135,204,-72),(-120,0,-225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 2386 in the three-prime certificates modulo 17. -/
def o17_2386 : Panels.Entry := ⟨((133,190,106),(70,-155,190),(206,-70,-133)),1,3,13⟩
/-- Rotation entry 2387 in the three-prime certificates modulo 17. -/
def o17_2387 : Panels.Entry := ⟨((245,50,50),(-10,-154,203),(-70,197,146)),1,5,5⟩
/-- Rotation entry 2388 in the three-prime certificates modulo 17. -/
def o17_2388 : Panels.Entry := ⟨((155,194,-58),(-170,85,-170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 2389 in the three-prime certificates modulo 17. -/
def o17_2389 : Panels.Entry := ⟨((181,58,170),(-110,-155,170),(142,-194,-85)),2,1,1⟩
/-- Rotation entry 2390 in the three-prime certificates modulo 17. -/
def o17_2390 : Panels.Entry := ⟨((133,-206,-70),(-106,-133,190),(-190,-70,-155)),2,1,5⟩
/-- Rotation entry 2391 in the three-prime certificates modulo 17. -/
def o17_2391 : Panels.Entry := ⟨((155,110,-170),(-170,187,-34),(110,134,187)),2,5,4⟩
/-- Rotation entry 2392 in the three-prime certificates modulo 17. -/
def o17_2392 : Panels.Entry := ⟨((133,-106,190),(-206,-133,70),(70,-190,-155)),3,1,16⟩
/-- Rotation entry 2393 in the three-prime certificates modulo 17. -/
def o17_2393 : Panels.Entry := ⟨((155,-14,-202),(-190,-98,-139),(-70,235,-70)),3,5,9⟩
/-- Rotation entry 2394 in the three-prime certificates modulo 17. -/
def o17_2394 : Panels.Entry := ⟨((197,-50,154),(-146,50,203),(-70,-245,10)),4,3,5⟩
/-- Rotation entry 2395 in the three-prime certificates modulo 17. -/
def o17_2395 : Panels.Entry := ⟨((235,14,98),(-70,202,139),(-70,-155,190)),4,6,12⟩
/-- Rotation entry 2396 in the three-prime certificates modulo 17. -/
def o17_2396 : Panels.Entry := ⟨((85,-170,170),(-170,85,170),(170,170,85)),2,0,0⟩
/-- Rotation entry 2397 in the three-prime certificates modulo 17. -/
def o17_2397 : Panels.Entry := ⟨((85,170,170),(34,170,-187),(238,-85,-34)),4,3,0⟩
/-- Rotation entry 2398 in the three-prime certificates modulo 17. -/
def o17_2398 : Panels.Entry := ⟨((225,0,120),(0,255,0),(-120,0,225)),0,0,2⟩
/-- Rotation entry 2399 in the three-prime certificates modulo 17. -/
def o17_2399 : Panels.Entry := ⟨((135,180,-120),(120,-180,-135),(180,-15,180)),0,0,15⟩
/-- Rotation entry 2400 in the three-prime certificates modulo 17. -/
def o17_2400 : Panels.Entry := ⟨((135,180,120),(-180,15,180),(120,-180,135)),0,0,16⟩
/-- Rotation entry 2401 in the three-prime certificates modulo 17. -/
def o17_2401 : Panels.Entry := ⟨((155,170,110),(-190,170,5),(70,85,-230)),1,0,3⟩
/-- Rotation entry 2402 in the three-prime certificates modulo 17. -/
def o17_2402 : Panels.Entry := ⟨((245,-50,-50),(-50,5,-250),(50,250,-5)),4,0,8⟩
/-- Rotation entry 2403 in the three-prime certificates modulo 17. -/
def o17_2403 : Panels.Entry := ⟨((15,-180,180),(-36,177,180),(252,36,15)),0,1,7⟩
/-- Rotation entry 2404 in the three-prime certificates modulo 17. -/
def o17_2404 : Panels.Entry := ⟨((135,-12,216),(-180,135,120),(120,216,-63)),0,6,6⟩
/-- Rotation entry 2405 in the three-prime certificates modulo 17. -/
def o17_2405 : Panels.Entry := ⟨((255,0,0),(0,-231,108),(0,108,231)),0,6,17⟩
/-- Rotation entry 2406 in the three-prime certificates modulo 17. -/
def o17_2406 : Panels.Entry := ⟨((245,10,-70),(-50,-154,-197),(-50,203,-146)),3,5,14⟩
/-- Rotation entry 2407 in the three-prime certificates modulo 17. -/
def o17_2407 : Panels.Entry := ⟨((-5,110,-230),(50,226,107),(250,-43,-26)),3,6,5⟩
/-- Rotation entry 2408 in the three-prime certificates modulo 17. -/
def o17_2408 : Panels.Entry := ⟨((155,-110,-170),(58,-181,170),(194,142,85)),4,1,1⟩
/-- Rotation entry 2409 in the three-prime certificates modulo 17. -/
def o17_2409 : Panels.Entry := ⟨((187,-34,170),(-134,-187,110),(-110,170,155)),4,1,3⟩
/-- Rotation entry 2410 in the three-prime certificates modulo 17. -/
def o17_2410 : Panels.Entry := ⟨((155,190,70),(-202,139,70),(14,-98,235)),4,1,9⟩
/-- Rotation entry 2411 in the three-prime certificates modulo 17. -/
def o17_2411 : Panels.Entry := ⟨((155,190,70),(-190,106,133),(-70,133,-206)),4,5,9⟩
/-- Rotation entry 2412 in the three-prime certificates modulo 17. -/
def o17_2412 : Panels.Entry := ⟨((85,-238,-34),(-170,-34,-187),(-170,-85,170)),4,5,0⟩
/-- Rotation entry 2413 in the three-prime certificates modulo 17. -/
def o17_2413 : Panels.Entry := ⟨((-5,-190,-170),(-230,-70,85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 2414 in the three-prime certificates modulo 17. -/
def o17_2414 : Panels.Entry := ⟨((235,-70,-70),(70,245,-10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 2415 in the three-prime certificates modulo 17. -/
def o17_2415 : Panels.Entry := ⟨((255,0,0),(0,-39,-252),(0,252,-39)),0,5,17⟩
/-- Rotation entry 2416 in the three-prime certificates modulo 17. -/
def o17_2416 : Panels.Entry := ⟨((15,180,180),(36,-180,177),(252,15,-36)),0,3,5⟩
/-- Rotation entry 2417 in the three-prime certificates modulo 17. -/
def o17_2417 : Panels.Entry := ⟨((85,194,142),(-170,-58,181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 2418 in the three-prime certificates modulo 17. -/
def o17_2418 : Panels.Entry := ⟨((15,-180,-180),(180,135,-120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 2419 in the three-prime certificates modulo 17. -/
def o17_2419 : Panels.Entry := ⟨((135,180,-120),(180,-15,180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 2420 in the three-prime certificates modulo 17. -/
def o17_2420 : Panels.Entry := ⟨((155,70,-190),(170,85,170),(110,-230,5)),3,0,12⟩
/-- Rotation entry 2421 in the three-prime certificates modulo 17. -/
def o17_2421 : Panels.Entry := ⟨((-5,-250,50),(-250,-5,-50),(50,-50,-245)),4,0,14⟩
/-- Rotation entry 2422 in the three-prime certificates modulo 17. -/
def o17_2422 : Panels.Entry := ⟨((-63,-120,-216),(120,180,-135),(216,-135,12)),0,3,9⟩
/-- Rotation entry 2423 in the three-prime certificates modulo 17. -/
def o17_2423 : Panels.Entry := ⟨((135,120,-180),(-204,0,-153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 2424 in the three-prime certificates modulo 17. -/
def o17_2424 : Panels.Entry := ⟨((135,-12,-216),(-120,-216,-63),(-180,135,-120)),0,5,5⟩
/-- Rotation entry 2425 in the three-prime certificates modulo 17. -/
def o17_2425 : Panels.Entry := ⟨((-15,-252,36),(180,15,180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 2426 in the three-prime certificates modulo 17. -/
def o17_2426 : Panels.Entry := ⟨((15,-252,36),(-180,15,180),(180,36,177)),0,6,16⟩
/-- Rotation entry 2427 in the three-prime certificates modulo 17. -/
def o17_2427 : Panels.Entry := ⟨((59,-238,-70),(-70,-85,230),(-238,-34,-85)),1,1,3⟩
/-- Rotation entry 2428 in the three-prime certificates modulo 17. -/
def o17_2428 : Panels.Entry := ⟨((85,-230,70),(-238,-70,59),(34,85,238)),1,3,17⟩
/-- Rotation entry 2429 in the three-prime certificates modulo 17. -/
def o17_2429 : Panels.Entry := ⟨((-85,-238,-34),(-70,59,-238),(230,-70,-85)),1,5,1⟩
/-- Rotation entry 2430 in the three-prime certificates modulo 17. -/
def o17_2430 : Panels.Entry := ⟨((85,34,-238),(-230,85,-70),(70,238,59)),2,5,3⟩
/-- Rotation entry 2431 in the three-prime certificates modulo 17. -/
def o17_2431 : Panels.Entry := ⟨((245,-50,50),(70,197,-146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 2432 in the three-prime certificates modulo 17. -/
def o17_2432 : Panels.Entry := ⟨((-5,-190,170),(118,149,170),(226,-82,-85)),4,1,4⟩
/-- Rotation entry 2433 in the three-prime certificates modulo 17. -/
def o17_2433 : Panels.Entry := ⟨((245,10,70),(50,154,-197),(50,-203,-146)),4,6,13⟩
/-- Rotation entry 2434 in the three-prime certificates modulo 17. -/
def o17_2434 : Panels.Entry := ⟨((225,-120,0),(120,225,0),(0,0,-255)),0,0,4⟩
/-- Rotation entry 2435 in the three-prime certificates modulo 17. -/
def o17_2435 : Panels.Entry := ⟨((-15,180,-180),(180,135,120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 2436 in the three-prime certificates modulo 17. -/
def o17_2436 : Panels.Entry := ⟨((135,-180,-120),(180,15,180),(-120,-180,135)),0,0,9⟩
/-- Rotation entry 2437 in the three-prime certificates modulo 17. -/
def o17_2437 : Panels.Entry := ⟨((85,170,170),(-34,-170,187),(238,-85,-34)),4,3,0⟩
/-- Rotation entry 2438 in the three-prime certificates modulo 17. -/
def o17_2438 : Panels.Entry := ⟨((245,50,50),(50,-250,5),(50,5,-250)),1,0,5⟩
/-- Rotation entry 2439 in the three-prime certificates modulo 17. -/
def o17_2439 : Panels.Entry := ⟨((177,-180,-36),(36,-15,252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 2440 in the three-prime certificates modulo 17. -/
def o17_2440 : Panels.Entry := ⟨((135,-204,72),(180,153,96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 2441 in the three-prime certificates modulo 17. -/
def o17_2441 : Panels.Entry := ⟨((235,-14,-98),(70,-155,190),(70,202,139)),1,6,13⟩
/-- Rotation entry 2442 in the three-prime certificates modulo 17. -/
def o17_2442 : Panels.Entry := ⟨((155,-194,-58),(170,85,170),(110,142,-181)),3,6,8⟩
/-- Rotation entry 2443 in the three-prime certificates modulo 17. -/
def o17_2443 : Panels.Entry := ⟨((-5,170,-190),(-50,-187,-166),(250,-34,-37)),4,5,3⟩
/-- Rotation entry 2444 in the three-prime certificates modulo 17. -/
def o17_2444 : Panels.Entry := ⟨((5,-110,-230),(-250,43,-26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 2445 in the three-prime certificates modulo 17. -/
def o17_2445 : Panels.Entry := ⟨((245,-50,-50),(-70,-146,-197),(-10,-203,154)),4,6,8⟩
/-- Rotation entry 2446 in the three-prime certificates modulo 17. -/
def o17_2446 : Panels.Entry := ⟨((85,238,-34),(-170,85,170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 2447 in the three-prime certificates modulo 17. -/
def o17_2447 : Panels.Entry := ⟨((225,0,-120),(0,-255,0),(120,0,225)),0,0,3⟩
/-- Rotation entry 2448 in the three-prime certificates modulo 17. -/
def o17_2448 : Panels.Entry := ⟨((245,10,70),(34,-238,-85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 2449 in the three-prime certificates modulo 17. -/
def o17_2449 : Panels.Entry := ⟨((203,154,10),(50,-50,-245),(146,-197,70)),4,1,14⟩
/-- Rotation entry 2450 in the three-prime certificates modulo 17. -/
def o17_2450 : Panels.Entry := ⟨((5,170,-190),(50,-187,-166),(250,34,37)),1,5,2⟩
/-- Rotation entry 2451 in the three-prime certificates modulo 17. -/
def o17_2451 : Panels.Entry := ⟨((85,-34,238),(-70,238,59),(230,85,-70)),3,5,2⟩
/-- Rotation entry 2452 in the three-prime certificates modulo 17. -/
def o17_2452 : Panels.Entry := ⟨((-5,230,-110),(-50,107,226),(250,26,43)),3,5,8⟩
/-- Rotation entry 2453 in the three-prime certificates modulo 17. -/
def o17_2453 : Panels.Entry := ⟨((245,-70,-10),(70,235,70),(-10,-70,245)),1,0,15⟩
/-- Rotation entry 2454 in the three-prime certificates modulo 17. -/
def o17_2454 : Panels.Entry := ⟨((153,-96,180),(0,225,120),(-204,-72,135)),0,1,17⟩
/-- Rotation entry 2455 in the three-prime certificates modulo 17. -/
def o17_2455 : Panels.Entry := ⟨((5,-110,230),(22,-229,-110),(254,22,5)),3,1,5⟩
/-- Rotation entry 2456 in the three-prime certificates modulo 17. -/
def o17_2456 : Panels.Entry := ⟨((-85,-238,-34),(170,-85,170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 2457 in the three-prime certificates modulo 17. -/
def o17_2457 : Panels.Entry := ⟨((85,70,-230),(170,155,110),(170,-190,5)),1,0,18⟩
/-- Rotation entry 2458 in the three-prime certificates modulo 17. -/
def o17_2458 : Panels.Entry := ⟨((-5,-250,-50),(-250,-5,50),(-50,50,-245)),3,0,13⟩
/-- Rotation entry 2459 in the three-prime certificates modulo 17. -/
def o17_2459 : Panels.Entry := ⟨((153,0,-204),(-180,-120,-135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 2460 in the three-prime certificates modulo 17. -/
def o17_2460 : Panels.Entry := ⟨((-153,-180,-96),(0,120,-225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 2461 in the three-prime certificates modulo 17. -/
def o17_2461 : Panels.Entry := ⟨((-135,-216,-12),(-180,120,-135),(120,-63,-216)),0,6,8⟩
/-- Rotation entry 2462 in the three-prime certificates modulo 17. -/
def o17_2462 : Panels.Entry := ⟨((133,-206,70),(-190,-70,155),(106,133,190)),1,1,6⟩
/-- Rotation entry 2463 in the three-prime certificates modulo 17. -/
def o17_2463 : Panels.Entry := ⟨((187,-134,-110),(170,110,155),(34,187,-170)),1,1,17⟩
/-- Rotation entry 2464 in the three-prime certificates modulo 17. -/
def o17_2464 : Panels.Entry := ⟨((-107,-230,-26),(-50,-5,250),(226,-110,43)),1,2,5⟩
/-- Rotation entry 2465 in the three-prime certificates modulo 17. -/
def o17_2465 : Panels.Entry := ⟨((235,-70,70),(14,202,155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 2466 in the three-prime certificates modulo 17. -/
def o17_2466 : Panels.Entry := ⟨((59,70,-238),(-70,-230,-85),(238,-85,34)),3,2,1⟩
/-- Rotation entry 2467 in the three-prime certificates modulo 17. -/
def o17_2467 : Panels.Entry := ⟨((5,-230,-110),(-254,5,-22),(-22,-110,229)),4,2,7⟩
/-- Rotation entry 2468 in the three-prime certificates modulo 17. -/
def o17_2468 : Panels.Entry := ⟨((-85,-170,-170),(-170,-85,170),(-170,170,-85)),4,0,0⟩
/-- Rotation entry 2469 in the three-prime certificates modulo 17. -/
def o17_2469 : Panels.Entry := ⟨((-85,-34,-238),(-170,187,34),(-170,-170,85)),1,6,0⟩
/-- Rotation entry 2470 in the three-prime certificates modulo 17. -/
def o17_2470 : Panels.Entry := ⟨((-39,0,-252),(0,-255,0),(252,0,-39)),0,2,2⟩
/-- Rotation entry 2471 in the three-prime certificates modulo 17. -/
def o17_2471 : Panels.Entry := ⟨((85,-170,-170),(194,-58,155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 2472 in the three-prime certificates modulo 17. -/
def o17_2472 : Panels.Entry := ⟨((5,-190,-170),(50,-166,187),(-250,-37,34)),2,5,1⟩
/-- Rotation entry 2473 in the three-prime certificates modulo 17. -/
def o17_2473 : Panels.Entry := ⟨((187,-34,-170),(110,-170,155),(134,187,110)),3,1,2⟩
/-- Rotation entry 2474 in the three-prime certificates modulo 17. -/
def o17_2474 : Panels.Entry := ⟨((-135,-180,-120),(-216,120,63),(12,135,-216)),0,3,16⟩
/-- Rotation entry 2475 in the three-prime certificates modulo 17. -/
def o17_2475 : Panels.Entry := ⟨((245,50,-50),(50,-250,-5),(-50,-5,-250)),2,0,6⟩
/-- Rotation entry 2476 in the three-prime certificates modulo 17. -/
def o17_2476 : Panels.Entry := ⟨((245,70,-10),(70,-235,70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 2477 in the three-prime certificates modulo 17. -/
def o17_2477 : Panels.Entry := ⟨((187,-50,-166),(-34,-250,37),(-170,-5,-190)),2,3,18⟩
/-- Rotation entry 2478 in the three-prime certificates modulo 17. -/
def o17_2478 : Panels.Entry := ⟨((-5,110,-230),(-250,43,26),(-50,-226,-107)),3,6,5⟩
/-- Rotation entry 2479 in the three-prime certificates modulo 17. -/
def o17_2479 : Panels.Entry := ⟨((15,180,-180),(-180,135,120),(180,120,135)),0,0,6⟩
/-- Rotation entry 2480 in the three-prime certificates modulo 17. -/
def o17_2480 : Panels.Entry := ⟨((-5,22,-254),(-230,-110,-5),(-110,229,22)),1,5,13⟩
/-- Rotation entry 2481 in the three-prime certificates modulo 17. -/
def o17_2481 : Panels.Entry := ⟨((-5,190,-170),(-250,-37,-34),(50,-166,-187)),1,6,1⟩
/-- Rotation entry 2482 in the three-prime certificates modulo 17. -/
def o17_2482 : Panels.Entry := ⟨((-85,170,-170),(-194,-155,-58),(142,-110,-181)),2,3,9⟩
/-- Rotation entry 2483 in the three-prime certificates modulo 17. -/
def o17_2483 : Panels.Entry := ⟨((-153,-180,-96),(0,-120,225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 2484 in the three-prime certificates modulo 17. -/
def o17_2484 : Panels.Entry := ⟨((-135,120,-180),(-180,-180,15),(120,-135,-180)),0,0,12⟩
/-- Rotation entry 2485 in the three-prime certificates modulo 17. -/
def o17_2485 : Panels.Entry := ⟨((255,0,0),(0,-204,-153),(0,153,-204)),0,6,0⟩
/-- Rotation entry 2486 in the three-prime certificates modulo 17. -/
def o17_2486 : Panels.Entry := ⟨((-187,34,-170),(-34,238,85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 2487 in the three-prime certificates modulo 17. -/
def o17_2487 : Panels.Entry := ⟨((85,170,-170),(-238,34,-85),(-34,187,170)),3,4,0⟩
/-- Rotation entry 2488 in the three-prime certificates modulo 17. -/
def o17_2488 : Panels.Entry := ⟨((187,170,-34),(-34,85,238),(-170,170,-85)),4,2,0⟩
/-- Rotation entry 2489 in the three-prime certificates modulo 17. -/
def o17_2489 : Panels.Entry := ⟨((231,0,108),(-108,0,231),(0,255,0)),0,2,3⟩
/-- Rotation entry 2490 in the three-prime certificates modulo 17. -/
def o17_2490 : Panels.Entry := ⟨((135,120,180),(12,-216,135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 2491 in the three-prime certificates modulo 17. -/
def o17_2491 : Panels.Entry := ⟨((225,96,72),(0,-153,204),(-120,180,135)),0,6,15⟩
/-- Rotation entry 2492 in the three-prime certificates modulo 17. -/
def o17_2492 : Panels.Entry := ⟨((107,230,26),(-50,-5,250),(226,-110,43)),1,2,5⟩
/-- Rotation entry 2493 in the three-prime certificates modulo 17. -/
def o17_2493 : Panels.Entry := ⟨((139,190,-98),(-202,155,14),(70,70,235)),1,2,12⟩
/-- Rotation entry 2494 in the three-prime certificates modulo 17. -/
def o17_2494 : Panels.Entry := ⟨((-5,190,-170),(-118,149,170),(226,82,85)),1,4,1⟩
/-- Rotation entry 2495 in the three-prime certificates modulo 17. -/
def o17_2495 : Panels.Entry := ⟨((187,34,-170),(-166,-37,-190),(-50,250,-5)),1,4,5⟩
/-- Rotation entry 2496 in the three-prime certificates modulo 17. -/
def o17_2496 : Panels.Entry := ⟨((245,-10,-70),(-50,-203,-146),(50,-154,197)),1,6,12⟩
/-- Rotation entry 2497 in the three-prime certificates modulo 17. -/
def o17_2497 : Panels.Entry := ⟨((197,-154,-50),(-70,-10,-245),(146,203,-50)),2,1,7⟩
/-- Rotation entry 2498 in the three-prime certificates modulo 17. -/
def o17_2498 : Panels.Entry := ⟨((91,10,-238),(-230,70,-85),(62,245,34)),2,3,1⟩
/-- Rotation entry 2499 in the three-prime certificates modulo 17. -/
def o17_2499 : Panels.Entry := ⟨((37,34,-250),(-190,170,-5),(166,187,50)),2,4,2⟩
/-- Rotation entry 2500 in the three-prime certificates modulo 17. -/
def o17_2500 : Panels.Entry := ⟨((245,-10,70),(-62,91,230),(34,238,-85)),2,4,11⟩
/-- Rotation entry 2501 in the three-prime certificates modulo 17. -/
def o17_2501 : Panels.Entry := ⟨((203,146,-50),(-154,197,-50),(10,70,245)),2,4,16⟩
/-- Rotation entry 2502 in the three-prime certificates modulo 17. -/
def o17_2502 : Panels.Entry := ⟨((245,-34,-62),(-10,-238,91),(-70,-85,-230)),2,5,2⟩
/-- Rotation entry 2503 in the three-prime certificates modulo 17. -/
def o17_2503 : Panels.Entry := ⟨((91,230,-62),(-10,70,245),(238,-85,34)),3,2,9⟩
/-- Rotation entry 2504 in the three-prime certificates modulo 17. -/
def o17_2504 : Panels.Entry := ⟨((85,170,-170),(-226,-5,-118),(82,-190,-149)),3,2,11⟩
/-- Rotation entry 2505 in the three-prime certificates modulo 17. -/
def o17_2505 : Panels.Entry := ⟨((85,170,-170),(-194,155,58),(142,110,181)),3,2,16⟩
/-- Rotation entry 2506 in the three-prime certificates modulo 17. -/
def o17_2506 : Panels.Entry := ⟨((181,110,142),(-170,170,85),(58,155,-194)),3,3,10⟩
/-- Rotation entry 2507 in the three-prime certificates modulo 17. -/
def o17_2507 : Panels.Entry := ⟨((235,14,-98),(70,-202,139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 2508 in the three-prime certificates modulo 17. -/
def o17_2508 : Panels.Entry := ⟨((245,-50,50),(10,-154,-203),(70,197,-146)),3,6,7⟩
/-- Rotation entry 2509 in the three-prime certificates modulo 17. -/
def o17_2509 : Panels.Entry := ⟨((187,110,134),(-170,155,110),(34,170,-187)),4,3,18⟩
/-- Rotation entry 2510 in the three-prime certificates modulo 17. -/
def o17_2510 : Panels.Entry := ⟨((235,98,14),(70,-190,155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 2511 in the three-prime certificates modulo 17. -/
def o17_2511 : Panels.Entry := ⟨((5,190,-170),(-50,-166,-187),(250,-37,-34)),4,6,4⟩
/-- Rotation entry 2512 in the three-prime certificates modulo 17. -/
def o17_2512 : Panels.Entry := ⟨((85,170,-170),(170,-170,-85),(170,85,170)),3,0,0⟩
/-- Rotation entry 2513 in the three-prime certificates modulo 17. -/
def o17_2513 : Panels.Entry := ⟨((-85,170,-170),(70,-155,-190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 2514 in the three-prime certificates modulo 17. -/
def o17_2514 : Panels.Entry := ⟨((-5,230,110),(-190,70,-155),(170,85,-170)),4,0,7⟩
/-- Rotation entry 2515 in the three-prime certificates modulo 17. -/
def o17_2515 : Panels.Entry := ⟨((85,230,-70),(-170,5,-190),(-170,110,155)),4,0,17⟩
/-- Rotation entry 2516 in the three-prime certificates modulo 17. -/
def o17_2516 : Panels.Entry := ⟨((231,108,0),(108,-231,0),(0,0,-255)),0,1,4⟩
/-- Rotation entry 2517 in the three-prime certificates modulo 17. -/
def o17_2517 : Panels.Entry := ⟨((-63,120,-216),(-120,180,135),(216,135,12)),0,3,15⟩
/-- Rotation entry 2518 in the three-prime certificates modulo 17. -/
def o17_2518 : Panels.Entry := ⟨((63,216,-120),(-216,-12,-135),(-120,135,180)),0,4,12⟩
/-- Rotation entry 2519 in the three-prime certificates modulo 17. -/
def o17_2519 : Panels.Entry := ⟨((177,-36,-180),(-36,-252,15),(-180,15,-180)),0,4,15⟩
/-- Rotation entry 2520 in the three-prime certificates modulo 17. -/
def o17_2520 : Panels.Entry := ⟨((153,96,180),(-204,72,135),(0,-225,120)),0,4,18⟩
/-- Rotation entry 2521 in the three-prime certificates modulo 17. -/
def o17_2521 : Panels.Entry := ⟨((135,204,72),(-120,0,225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 2522 in the three-prime certificates modulo 17. -/
def o17_2522 : Panels.Entry := ⟨((-15,36,-252),(-180,177,36),(180,180,15)),0,5,11⟩
/-- Rotation entry 2523 in the three-prime certificates modulo 17. -/
def o17_2523 : Panels.Entry := ⟨((-15,252,36),(-180,15,-180),(180,36,-177)),0,5,15⟩
/-- Rotation entry 2524 in the three-prime certificates modulo 17. -/
def o17_2524 : Panels.Entry := ⟨((5,170,-190),(-226,-85,-82),(-118,170,149)),1,3,2⟩
/-- Rotation entry 2525 in the three-prime certificates modulo 17. -/
def o17_2525 : Panels.Entry := ⟨((197,146,70),(-154,203,10),(-50,-50,245)),2,1,12⟩
/-- Rotation entry 2526 in the three-prime certificates modulo 17. -/
def o17_2526 : Panels.Entry := ⟨((229,22,110),(22,-254,5),(-110,-5,230)),2,1,15⟩
/-- Rotation entry 2527 in the three-prime certificates modulo 17. -/
def o17_2527 : Panels.Entry := ⟨((155,170,-110),(-58,170,181),(-194,85,-142)),2,2,2⟩
/-- Rotation entry 2528 in the three-prime certificates modulo 17. -/
def o17_2528 : Panels.Entry := ⟨((37,250,-34),(-166,50,187),(-190,5,-170)),2,2,4⟩
/-- Rotation entry 2529 in the three-prime certificates modulo 17. -/
def o17_2529 : Panels.Entry := ⟨((-59,70,-238),(70,-230,-85),(238,85,-34)),2,3,4⟩
/-- Rotation entry 2530 in the three-prime certificates modulo 17. -/
def o17_2530 : Panels.Entry := ⟨((197,50,154),(-146,-50,203),(70,-245,-10)),2,3,7⟩
/-- Rotation entry 2531 in the three-prime certificates modulo 17. -/
def o17_2531 : Panels.Entry := ⟨((197,-70,-146),(-154,-10,-203),(50,245,-50)),2,3,10⟩
/-- Rotation entry 2532 in the three-prime certificates modulo 17. -/
def o17_2532 : Panels.Entry := ⟨((203,-146,-50),(-10,70,-245),(154,197,50)),4,1,10⟩
/-- Rotation entry 2533 in the three-prime certificates modulo 17. -/
def o17_2533 : Panels.Entry := ⟨((-15,180,-180),(-180,120,135),(-180,-135,-120)),0,0,7⟩
/-- Rotation entry 2534 in the three-prime certificates modulo 17. -/
def o17_2534 : Panels.Entry := ⟨((5,50,-250),(250,-50,-5),(50,245,50)),1,0,9⟩
/-- Rotation entry 2535 in the three-prime certificates modulo 17. -/
def o17_2535 : Panels.Entry := ⟨((-85,230,-70),(170,110,155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 2536 in the three-prime certificates modulo 17. -/
def o17_2536 : Panels.Entry := ⟨((225,120,0),(-72,135,204),(-96,180,-153)),0,2,1⟩
/-- Rotation entry 2537 in the three-prime certificates modulo 17. -/
def o17_2537 : Panels.Entry := ⟨((85,-170,-170),(82,-149,190),(226,118,-5)),1,1,10⟩
/-- Rotation entry 2538 in the three-prime certificates modulo 17. -/
def o17_2538 : Panels.Entry := ⟨((-107,226,-50),(-230,-110,-5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 2539 in the three-prime certificates modulo 17. -/
def o17_2539 : Panels.Entry := ⟨((43,226,110),(250,-50,5),(26,107,-230)),2,4,10⟩
/-- Rotation entry 2540 in the three-prime certificates modulo 17. -/
def o17_2540 : Panels.Entry := ⟨((245,70,10),(-50,146,203),(-50,197,-154)),4,5,10⟩
/-- Rotation entry 2541 in the three-prime certificates modulo 17. -/
def o17_2541 : Panels.Entry := ⟨((-177,180,-36),(36,-15,-252),(180,180,15)),0,2,11⟩
/-- Rotation entry 2542 in the three-prime certificates modulo 17. -/
def o17_2542 : Panels.Entry := ⟨((63,216,120),(120,-135,180),(-216,-12,135)),0,4,11⟩
/-- Rotation entry 2543 in the three-prime certificates modulo 17. -/
def o17_2543 : Panels.Entry := ⟨((-85,170,-170),(-238,-34,85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 2544 in the three-prime certificates modulo 17. -/
def o17_2544 : Panels.Entry := ⟨((187,-170,-34),(-170,-170,-85),(34,85,-238)),2,2,0⟩
/-- Rotation entry 2545 in the three-prime certificates modulo 17. -/
def o17_2545 : Panels.Entry := ⟨((187,170,34),(34,-85,238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 2546 in the three-prime certificates modulo 17. -/
def o17_2546 : Panels.Entry := ⟨((155,190,-70),(-110,5,-230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 2547 in the three-prime certificates modulo 17. -/
def o17_2547 : Panels.Entry := ⟨((5,-50,-250),(-250,-50,5),(-50,245,-50)),3,0,15⟩
/-- Rotation entry 2548 in the three-prime certificates modulo 17. -/
def o17_2548 : Panels.Entry := ⟨((245,70,10),(-70,235,70),(10,-70,245)),4,0,10⟩
/-- Rotation entry 2549 in the three-prime certificates modulo 17. -/
def o17_2549 : Panels.Entry := ⟨((63,216,-120),(-120,135,180),(-216,-12,-135)),0,4,12⟩
/-- Rotation entry 2550 in the three-prime certificates modulo 17. -/
def o17_2550 : Panels.Entry := ⟨((177,-36,180),(-36,-252,-15),(180,-15,-180)),0,4,16⟩
/-- Rotation entry 2551 in the three-prime certificates modulo 17. -/
def o17_2551 : Panels.Entry := ⟨((153,96,-180),(0,225,120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 2552 in the three-prime certificates modulo 17. -/
def o17_2552 : Panels.Entry := ⟨((225,96,-72),(-120,180,-135),(0,153,204)),0,5,16⟩
/-- Rotation entry 2553 in the three-prime certificates modulo 17. -/
def o17_2553 : Panels.Entry := ⟨((187,-110,-134),(34,-170,187),(-170,-155,-110)),1,2,18⟩
/-- Rotation entry 2554 in the three-prime certificates modulo 17. -/
def o17_2554 : Panels.Entry := ⟨((85,70,-230),(-238,59,-70),(-34,-238,-85)),1,4,18⟩
/-- Rotation entry 2555 in the three-prime certificates modulo 17. -/
def o17_2555 : Panels.Entry := ⟨((181,-142,-110),(-58,-194,155),(-170,-85,-170)),3,1,12⟩
/-- Rotation entry 2556 in the three-prime certificates modulo 17. -/
def o17_2556 : Panels.Entry := ⟨((235,-70,-70),(98,139,190),(14,202,-155)),4,1,5⟩
/-- Rotation entry 2557 in the three-prime certificates modulo 17. -/
def o17_2557 : Panels.Entry := ⟨((187,34,170),(34,238,-85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 2558 in the three-prime certificates modulo 17. -/
def o17_2558 : Panels.Entry := ⟨((-85,-170,-170),(34,-187,170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 2559 in the three-prime certificates modulo 17. -/
def o17_2559 : Panels.Entry := ⟨((85,-170,-170),(-70,-190,155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 2560 in the three-prime certificates modulo 17. -/
def o17_2560 : Panels.Entry := ⟨((-15,-180,-180),(-36,-177,180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 2561 in the three-prime certificates modulo 17. -/
def o17_2561 : Panels.Entry := ⟨((-85,142,-194),(-170,110,155),(-170,-181,-58)),4,5,17⟩
/-- Rotation entry 2562 in the three-prime certificates modulo 17. -/
def o17_2562 : Panels.Entry := ⟨((91,-10,-238),(-62,245,-34),(-230,-70,-85)),4,3,4⟩
/-- Rotation entry 2563 in the three-prime certificates modulo 17. -/
def o17_2563 : Panels.Entry := ⟨((245,-70,10),(-10,-70,-245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 2564 in the three-prime certificates modulo 17. -/
def o17_2564 : Panels.Entry := ⟨((153,204,0),(180,-135,120),(-96,72,225)),0,1,5⟩
/-- Rotation entry 2565 in the three-prime certificates modulo 17. -/
def o17_2565 : Panels.Entry := ⟨((155,-70,-190),(14,-235,98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 2566 in the three-prime certificates modulo 17. -/
def o17_2566 : Panels.Entry := ⟨((43,226,-110),(26,107,230),(-250,50,5)),1,4,9⟩
/-- Rotation entry 2567 in the three-prime certificates modulo 17. -/
def o17_2567 : Panels.Entry := ⟨((-43,226,-110),(26,-107,-230),(250,50,5)),4,1,16⟩
/-- Rotation entry 2568 in the three-prime certificates modulo 17. -/
def o17_2568 : Panels.Entry := ⟨((5,190,170),(110,-155,170),(230,70,-85)),3,0,4⟩
/-- Rotation entry 2569 in the three-prime certificates modulo 17. -/
def o17_2569 : Panels.Entry := ⟨((155,110,-170),(190,-5,170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 2570 in the three-prime certificates modulo 17. -/
def o17_2570 : Panels.Entry := ⟨((155,-190,-70),(-70,-133,206),(190,106,133)),1,5,16⟩
/-- Rotation entry 2571 in the three-prime certificates modulo 17. -/
def o17_2571 : Panels.Entry := ⟨((135,120,-180),(216,-63,120),(-12,216,135)),0,4,13⟩
/-- Rotation entry 2572 in the three-prime certificates modulo 17. -/
def o17_2572 : Panels.Entry := ⟨((85,170,-170),(70,155,190),(230,-110,5)),3,0,11⟩
/-- Rotation entry 2573 in the three-prime certificates modulo 17. -/
def o17_2573 : Panels.Entry := ⟨((135,-120,-180),(-72,-225,96),(204,0,153)),0,3,11⟩
/-- Rotation entry 2574 in the three-prime certificates modulo 17. -/
def o17_2574 : Panels.Entry := ⟨((181,-58,170),(-142,-194,85),(110,-155,-170)),4,4,4⟩
/-- Rotation entry 2575 in the three-prime certificates modulo 17. -/
def o17_2575 : Panels.Entry := ⟨((85,170,170),(-142,181,-110),(194,58,-155)),4,4,12⟩
/-- Rotation entry 2576 in the three-prime certificates modulo 17. -/
def o17_2576 : Panels.Entry := ⟨((187,134,110),(-34,187,-170),(170,-110,-155)),4,4,17⟩
/-- Rotation entry 2577 in the three-prime certificates modulo 17. -/
def o17_2577 : Panels.Entry := ⟨((85,-82,-226),(-170,-190,5),(170,-149,118)),4,5,18⟩
/-- Rotation entry 2578 in the three-prime certificates modulo 17. -/
def o17_2578 : Panels.Entry := ⟨((5,190,-170),(-226,82,85),(118,149,170)),4,1,4⟩
/-- Rotation entry 2579 in the three-prime certificates modulo 17. -/
def o17_2579 : Panels.Entry := ⟨((245,34,-62),(70,-85,230),(-10,238,91)),4,6,2⟩
/-- Rotation entry 2580 in the three-prime certificates modulo 17. -/
def o17_2580 : Panels.Entry := ⟨((5,-250,50),(-50,-50,-245),(250,-5,-50)),1,0,11⟩
/-- Rotation entry 2581 in the three-prime certificates modulo 17. -/
def o17_2581 : Panels.Entry := ⟨((245,-70,-10),(10,70,-245),(-70,-235,-70)),1,0,15⟩
/-- Rotation entry 2582 in the three-prime certificates modulo 17. -/
def o17_2582 : Panels.Entry := ⟨((5,-110,230),(-170,170,85),(190,155,70)),3,0,5⟩
/-- Rotation entry 2583 in the three-prime certificates modulo 17. -/
def o17_2583 : Panels.Entry := ⟨((245,70,-10),(10,-70,-245),(70,-235,70)),3,0,9⟩
/-- Rotation entry 2584 in the three-prime certificates modulo 17. -/
def o17_2584 : Panels.Entry := ⟨((135,-120,180),(-216,-63,120),(12,216,135)),0,1,12⟩
/-- Rotation entry 2585 in the three-prime certificates modulo 17. -/
def o17_2585 : Panels.Entry := ⟨((153,0,204),(-96,225,72),(-180,-120,135)),0,2,5⟩
/-- Rotation entry 2586 in the three-prime certificates modulo 17. -/
def o17_2586 : Panels.Entry := ⟨((43,-26,250),(-110,-230,-5),(226,-107,-50)),1,1,14⟩
/-- Rotation entry 2587 in the three-prime certificates modulo 17. -/
def o17_2587 : Panels.Entry := ⟨((91,10,238),(62,245,-34),(230,-70,-85)),1,2,1⟩
/-- Rotation entry 2588 in the three-prime certificates modulo 17. -/
def o17_2588 : Panels.Entry := ⟨((187,-170,34),(-110,-155,-170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 2589 in the three-prime certificates modulo 17. -/
def o17_2589 : Panels.Entry := ⟨((-5,50,250),(-170,-187,34),(190,-166,37)),3,5,15⟩
/-- Rotation entry 2590 in the three-prime certificates modulo 17. -/
def o17_2590 : Panels.Entry := ⟨((203,-146,-50),(-10,70,-245),(-154,-197,-50)),4,1,10⟩
/-- Rotation entry 2591 in the three-prime certificates modulo 17. -/
def o17_2591 : Panels.Entry := ⟨((149,190,82),(-118,-5,226),(170,-170,85)),4,2,6⟩
/-- Rotation entry 2592 in the three-prime certificates modulo 17. -/
def o17_2592 : Panels.Entry := ⟨((-85,170,170),(170,170,-85),(-170,85,-170)),1,0,0⟩
/-- Rotation entry 2593 in the three-prime certificates modulo 17. -/
def o17_2593 : Panels.Entry := ⟨((-153,0,204),(204,0,153),(0,255,0)),0,3,0⟩
/-- Rotation entry 2594 in the three-prime certificates modulo 17. -/
def o17_2594 : Panels.Entry := ⟨((-85,34,238),(170,-170,85),(-170,-187,-34)),4,6,0⟩
/-- Rotation entry 2595 in the three-prime certificates modulo 17. -/
def o17_2595 : Panels.Entry := ⟨((-15,180,180),(180,-120,135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 2596 in the three-prime certificates modulo 17. -/
def o17_2596 : Panels.Entry := ⟨((-245,-10,70),(-10,-245,-70),(70,-70,235)),3,0,14⟩
/-- Rotation entry 2597 in the three-prime certificates modulo 17. -/
def o17_2597 : Panels.Entry := ⟨((-5,230,110),(170,85,-170),(-190,70,-155)),4,0,7⟩
/-- Rotation entry 2598 in the three-prime certificates modulo 17. -/
def o17_2598 : Panels.Entry := ⟨((-245,-10,-70),(-10,-245,70),(-70,70,235)),4,0,13⟩
/-- Rotation entry 2599 in the three-prime certificates modulo 17. -/
def o17_2599 : Panels.Entry := ⟨((-135,-180,120),(72,96,225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 2600 in the three-prime certificates modulo 17. -/
def o17_2600 : Panels.Entry := ⟨((-135,180,120),(216,120,63),(-12,135,-216)),0,2,9⟩
/-- Rotation entry 2601 in the three-prime certificates modulo 17. -/
def o17_2601 : Panels.Entry := ⟨((-135,-180,120),(-12,-135,-216),(-216,120,-63)),0,2,15⟩
/-- Rotation entry 2602 in the three-prime certificates modulo 17. -/
def o17_2602 : Panels.Entry := ⟨((-135,180,120),(204,153,0),(72,-96,225)),0,4,9⟩
/-- Rotation entry 2603 in the three-prime certificates modulo 17. -/
def o17_2603 : Panels.Entry := ⟨((-135,216,12),(180,120,-135),(-120,-63,-216)),0,6,5⟩
/-- Rotation entry 2604 in the three-prime certificates modulo 17. -/
def o17_2604 : Panels.Entry := ⟨((-15,36,252),(180,180,-15),(-180,177,-36)),0,6,12⟩
/-- Rotation entry 2605 in the three-prime certificates modulo 17. -/
def o17_2605 : Panels.Entry := ⟨((-107,-26,230),(50,-250,-5),(-226,-43,-110)),2,1,6⟩
/-- Rotation entry 2606 in the three-prime certificates modulo 17. -/
def o17_2606 : Panels.Entry := ⟨((-139,98,190),(202,-14,155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 2607 in the three-prime certificates modulo 17. -/
def o17_2607 : Panels.Entry := ⟨((5,170,190),(118,-170,149),(-226,-85,82)),2,2,3⟩
/-- Rotation entry 2608 in the three-prime certificates modulo 17. -/
def o17_2608 : Panels.Entry := ⟨((-187,170,34),(166,190,-37),(50,5,250)),2,2,6⟩
/-- Rotation entry 2609 in the three-prime certificates modulo 17. -/
def o17_2609 : Panels.Entry := ⟨((-203,10,-154),(-50,-245,50),(-146,70,197)),2,2,10⟩
/-- Rotation entry 2610 in the three-prime certificates modulo 17. -/
def o17_2610 : Panels.Entry := ⟨((-203,-50,146),(10,-245,-70),(154,-50,197)),2,2,11⟩
/-- Rotation entry 2611 in the three-prime certificates modulo 17. -/
def o17_2611 : Panels.Entry := ⟨((-203,154,-10),(50,50,-245),(-146,-197,-70)),2,4,12⟩
/-- Rotation entry 2612 in the three-prime certificates modulo 17. -/
def o17_2612 : Panels.Entry := ⟨((-203,-146,50),(-10,-70,-245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 2613 in the three-prime certificates modulo 17. -/
def o17_2613 : Panels.Entry := ⟨((-187,34,170),(110,-170,155),(134,187,110)),3,1,2⟩
/-- Rotation entry 2614 in the three-prime certificates modulo 17. -/
def o17_2614 : Panels.Entry := ⟨((-187,34,170),(166,-37,190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 2615 in the three-prime certificates modulo 17. -/
def o17_2615 : Panels.Entry := ⟨((-85,70,230),(238,59,70),(-34,238,-85)),3,1,17⟩
/-- Rotation entry 2616 in the three-prime certificates modulo 17. -/
def o17_2616 : Panels.Entry := ⟨((-91,238,-10),(-62,-34,-245),(-230,-85,70)),3,4,2⟩
/-- Rotation entry 2617 in the three-prime certificates modulo 17. -/
def o17_2617 : Panels.Entry := ⟨((-245,-70,10),(50,-146,203),(-50,197,154)),3,6,9⟩
/-- Rotation entry 2618 in the three-prime certificates modulo 17. -/
def o17_2618 : Panels.Entry := ⟨((-37,250,34),(190,5,170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 2619 in the three-prime certificates modulo 17. -/
def o17_2619 : Panels.Entry := ⟨((-245,-70,-10),(34,-85,-238),(-62,230,-91)),4,2,10⟩
/-- Rotation entry 2620 in the three-prime certificates modulo 17. -/
def o17_2620 : Panels.Entry := ⟨((-91,238,10),(230,85,70),(-62,-34,245)),4,4,3⟩
/-- Rotation entry 2621 in the three-prime certificates modulo 17. -/
def o17_2621 : Panels.Entry := ⟨((-187,166,-50),(34,-37,-250),(170,190,-5)),4,4,18⟩
/-- Rotation entry 2622 in the three-prime certificates modulo 17. -/
def o17_2622 : Panels.Entry := ⟨((-245,62,-34),(10,-91,-238),(70,230,-85)),4,5,1⟩
/-- Rotation entry 2623 in the three-prime certificates modulo 17. -/
def o17_2623 : Panels.Entry := ⟨((-85,238,34),(70,59,-238),(-230,-70,-85)),4,5,4⟩
/-- Rotation entry 2624 in the three-prime certificates modulo 17. -/
def o17_2624 : Panels.Entry := ⟨((-255,0,0),(0,-255,0),(0,0,255)),0,0,0⟩
/-- Rotation entry 2625 in the three-prime certificates modulo 17. -/
def o17_2625 : Panels.Entry := ⟨((-187,-34,-170),(34,238,-85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 2626 in the three-prime certificates modulo 17. -/
def o17_2626 : Panels.Entry := ⟨((-187,34,-170),(170,85,-170),(-34,238,85)),4,1,0⟩
/-- Rotation entry 2627 in the three-prime certificates modulo 17. -/
def o17_2627 : Panels.Entry := ⟨((-225,-120,0),(0,0,255),(120,-225,0)),0,0,1⟩
/-- Rotation entry 2628 in the three-prime certificates modulo 17. -/
def o17_2628 : Panels.Entry := ⟨((-255,0,0),(0,120,225),(0,-225,120)),0,0,18⟩
/-- Rotation entry 2629 in the three-prime certificates modulo 17. -/
def o17_2629 : Panels.Entry := ⟨((-5,-50,-250),(50,245,-50),(-250,50,-5)),2,0,10⟩
/-- Rotation entry 2630 in the three-prime certificates modulo 17. -/
def o17_2630 : Panels.Entry := ⟨((-245,70,-10),(70,235,-70),(10,70,245)),2,0,16⟩
/-- Rotation entry 2631 in the three-prime certificates modulo 17. -/
def o17_2631 : Panels.Entry := ⟨((-235,70,-70),(70,245,10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 2632 in the three-prime certificates modulo 17. -/
def o17_2632 : Panels.Entry := ⟨((-245,50,-50),(50,250,5),(-50,5,250)),3,0,7⟩
/-- Rotation entry 2633 in the three-prime certificates modulo 17. -/
def o17_2633 : Panels.Entry := ⟨((-235,70,70),(70,-10,245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 2634 in the three-prime certificates modulo 17. -/
def o17_2634 : Panels.Entry := ⟨((-245,-10,-70),(10,245,-70),(-70,70,235)),4,0,13⟩
/-- Rotation entry 2635 in the three-prime certificates modulo 17. -/
def o17_2635 : Panels.Entry := ⟨((-153,-204,0),(180,-135,120),(-96,72,225)),0,1,5⟩
/-- Rotation entry 2636 in the three-prime certificates modulo 17. -/
def o17_2636 : Panels.Entry := ⟨((-153,-204,0),(96,-72,225),(180,-135,-120)),0,1,6⟩
/-- Rotation entry 2637 in the three-prime certificates modulo 17. -/
def o17_2637 : Panels.Entry := ⟨((-225,72,-96),(0,204,153),(120,135,-180)),0,6,14⟩
/-- Rotation entry 2638 in the three-prime certificates modulo 17. -/
def o17_2638 : Panels.Entry := ⟨((-255,0,0),(0,108,231),(0,231,-108)),0,6,17⟩
/-- Rotation entry 2639 in the three-prime certificates modulo 17. -/
def o17_2639 : Panels.Entry := ⟨((-133,-190,-106),(206,-70,-133),(-70,155,-190)),1,3,13⟩
/-- Rotation entry 2640 in the three-prime certificates modulo 17. -/
def o17_2640 : Panels.Entry := ⟨((-245,70,10),(62,230,-91),(-34,-85,-238)),1,3,15⟩
/-- Rotation entry 2641 in the three-prime certificates modulo 17. -/
def o17_2641 : Panels.Entry := ⟨((5,-250,50),(170,-34,-187),(-190,-37,-166)),1,5,11⟩
/-- Rotation entry 2642 in the three-prime certificates modulo 17. -/
def o17_2642 : Panels.Entry := ⟨((-235,14,98),(70,202,139),(-70,155,-190)),1,6,13⟩
/-- Rotation entry 2643 in the three-prime certificates modulo 17. -/
def o17_2643 : Panels.Entry := ⟨((-91,62,-230),(-10,245,70),(-238,-34,85)),2,1,11⟩
/-- Rotation entry 2644 in the three-prime certificates modulo 17. -/
def o17_2644 : Panels.Entry := ⟨((-155,-170,110),(-58,170,181),(-194,85,-142)),2,2,2⟩
/-- Rotation entry 2645 in the three-prime certificates modulo 17. -/
def o17_2645 : Panels.Entry := ⟨((-107,-50,-226),(-26,250,-43),(-230,-5,110)),2,2,9⟩
/-- Rotation entry 2646 in the three-prime certificates modulo 17. -/
def o17_2646 : Panels.Entry := ⟨((-139,-190,-98),(202,-155,14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 2647 in the three-prime certificates modulo 17. -/
def o17_2647 : Panels.Entry := ⟨((-43,-250,-26),(110,5,-230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 2648 in the three-prime certificates modulo 17. -/
def o17_2648 : Panels.Entry := ⟨((-155,70,-190),(190,133,-106),(70,-206,-133)),2,5,13⟩
/-- Rotation entry 2649 in the three-prime certificates modulo 17. -/
def o17_2649 : Panels.Entry := ⟨((-235,14,-98),(-70,155,190),(70,202,-139)),2,5,14⟩
/-- Rotation entry 2650 in the three-prime certificates modulo 17. -/
def o17_2650 : Panels.Entry := ⟨((-5,-170,-190),(50,-187,166),(-250,-34,37)),2,6,3⟩
/-- Rotation entry 2651 in the three-prime certificates modulo 17. -/
def o17_2651 : Panels.Entry := ⟨((-149,-82,190),(118,-226,-5),(-170,-85,-170)),3,1,8⟩
/-- Rotation entry 2652 in the three-prime certificates modulo 17. -/
def o17_2652 : Panels.Entry := ⟨((-133,70,-206),(106,-190,-133),(-190,-155,70)),4,3,6⟩
/-- Rotation entry 2653 in the three-prime certificates modulo 17. -/
def o17_2653 : Panels.Entry := ⟨((-229,-110,22),(22,5,254),(-110,230,5)),4,3,11⟩
/-- Rotation entry 2654 in the three-prime certificates modulo 17. -/
def o17_2654 : Panels.Entry := ⟨((-59,-238,-70),(70,-85,230),(-238,34,85)),4,4,2⟩
/-- Rotation entry 2655 in the three-prime certificates modulo 17. -/
def o17_2655 : Panels.Entry := ⟨((-85,-170,-170),(226,-118,5),(-82,-149,190)),4,4,15⟩
/-- Rotation entry 2656 in the three-prime certificates modulo 17. -/
def o17_2656 : Panels.Entry := ⟨((-5,-250,50),(190,-37,-166),(-170,-34,-187)),4,5,14⟩
/-- Rotation entry 2657 in the three-prime certificates modulo 17. -/
def o17_2657 : Panels.Entry := ⟨((-153,204,0),(0,0,-255),(-204,-153,0)),0,4,0⟩
/-- Rotation entry 2658 in the three-prime certificates modulo 17. -/
def o17_2658 : Panels.Entry := ⟨((-255,0,0),(0,153,-204),(0,204,153)),0,6,0⟩
/-- Rotation entry 2659 in the three-prime certificates modulo 17. -/
def o17_2659 : Panels.Entry := ⟨((-187,170,-34),(-34,-85,-238),(-170,-170,85)),1,3,0⟩
/-- Rotation entry 2660 in the three-prime certificates modulo 17. -/
def o17_2660 : Panels.Entry := ⟨((-135,-120,180),(180,-180,15),(-120,-135,-180)),0,0,13⟩
/-- Rotation entry 2661 in the three-prime certificates modulo 17. -/
def o17_2661 : Panels.Entry := ⟨((-135,-120,-180),(120,135,-180),(-180,180,15)),0,0,14⟩
/-- Rotation entry 2662 in the three-prime certificates modulo 17. -/
def o17_2662 : Panels.Entry := ⟨((-155,-170,110),(70,85,230),(190,-170,5)),2,0,2⟩
/-- Rotation entry 2663 in the three-prime certificates modulo 17. -/
def o17_2663 : Panels.Entry := ⟨((-155,-70,-190),(110,-230,-5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 2664 in the three-prime certificates modulo 17. -/
def o17_2664 : Panels.Entry := ⟨((-225,120,0),(96,180,153),(-72,-135,204)),0,2,4⟩
/-- Rotation entry 2665 in the three-prime certificates modulo 17. -/
def o17_2665 : Panels.Entry := ⟨((-135,-180,-120),(12,135,-216),(-216,120,63)),0,3,16⟩
/-- Rotation entry 2666 in the three-prime certificates modulo 17. -/
def o17_2666 : Panels.Entry := ⟨((-135,72,-204),(120,225,0),(180,-96,-153)),0,5,4⟩
/-- Rotation entry 2667 in the three-prime certificates modulo 17. -/
def o17_2667 : Panels.Entry := ⟨((-225,-72,-96),(120,-135,-180),(0,-204,153)),0,5,12⟩
/-- Rotation entry 2668 in the three-prime certificates modulo 17. -/
def o17_2668 : Panels.Entry := ⟨((-255,0,0),(0,252,-39),(0,39,252)),0,5,17⟩
/-- Rotation entry 2669 in the three-prime certificates modulo 17. -/
def o17_2669 : Panels.Entry := ⟨((-85,170,-170),(142,-110,-181),(-194,-155,-58)),2,3,9⟩
/-- Rotation entry 2670 in the three-prime certificates modulo 17. -/
def o17_2670 : Panels.Entry := ⟨((-187,110,-134),(34,-170,-187),(-170,-155,110)),2,3,17⟩
/-- Rotation entry 2671 in the three-prime certificates modulo 17. -/
def o17_2671 : Panels.Entry := ⟨((-245,10,-70),(50,203,-146),(50,-154,-197)),2,5,11⟩
/-- Rotation entry 2672 in the three-prime certificates modulo 17. -/
def o17_2672 : Panels.Entry := ⟨((-181,-170,-58),(142,-85,-194),(-110,170,-155)),3,2,2⟩
/-- Rotation entry 2673 in the three-prime certificates modulo 17. -/
def o17_2673 : Panels.Entry := ⟨((-85,-170,170),(-82,190,149),(-226,-5,-118)),3,2,11⟩
/-- Rotation entry 2674 in the three-prime certificates modulo 17. -/
def o17_2674 : Panels.Entry := ⟨((-155,-70,190),(202,-70,139),(-14,-235,-98)),3,3,12⟩
/-- Rotation entry 2675 in the three-prime certificates modulo 17. -/
def o17_2675 : Panels.Entry := ⟨((-155,-58,-194),(170,-170,-85),(-110,-181,142)),3,5,5⟩
/-- Rotation entry 2676 in the three-prime certificates modulo 17. -/
def o17_2676 : Panels.Entry := ⟨((-133,190,106),(70,155,-190),(-206,-70,-133)),4,2,12⟩
/-- Rotation entry 2677 in the three-prime certificates modulo 17. -/
def o17_2677 : Panels.Entry := ⟨((-181,-170,58),(110,-170,-155),(-142,85,-194)),4,3,3⟩
/-- Rotation entry 2678 in the three-prime certificates modulo 17. -/
def o17_2678 : Panels.Entry := ⟨((-187,-50,166),(34,-250,-37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 2679 in the three-prime certificates modulo 17. -/
def o17_2679 : Panels.Entry := ⟨((85,-170,-170),(170,170,-85),(-170,85,-170)),1,0,0⟩
/-- Rotation entry 2680 in the three-prime certificates modulo 17. -/
def o17_2680 : Panels.Entry := ⟨((-5,-170,-190),(230,-85,70),(110,170,-155)),2,0,3⟩
/-- Rotation entry 2681 in the three-prime certificates modulo 17. -/
def o17_2681 : Panels.Entry := ⟨((5,110,-230),(190,-155,-70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 2682 in the three-prime certificates modulo 17. -/
def o17_2682 : Panels.Entry := ⟨((-155,-190,70),(170,-170,-85),(110,-5,230)),3,0,10⟩
/-- Rotation entry 2683 in the three-prime certificates modulo 17. -/
def o17_2683 : Panels.Entry := ⟨((-155,-190,-70),(-110,5,230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 2684 in the three-prime certificates modulo 17. -/
def o17_2684 : Panels.Entry := ⟨((15,-180,-180),(252,-15,36),(36,180,-177)),0,2,8⟩
/-- Rotation entry 2685 in the three-prime certificates modulo 17. -/
def o17_2685 : Panels.Entry := ⟨((-135,120,-180),(72,225,96),(204,0,-153)),0,2,12⟩
/-- Rotation entry 2686 in the three-prime certificates modulo 17. -/
def o17_2686 : Panels.Entry := ⟨((-235,-70,70),(-98,190,-139),(-14,-155,-202)),2,2,7⟩
/-- Rotation entry 2687 in the three-prime certificates modulo 17. -/
def o17_2687 : Panels.Entry := ⟨((-149,170,-118),(190,170,5),(82,-85,-226)),4,3,2⟩
/-- Rotation entry 2688 in the three-prime certificates modulo 17. -/
def o17_2688 : Panels.Entry := ⟨((-5,50,-250),(110,226,43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 2689 in the three-prime certificates modulo 17. -/
def o17_2689 : Panels.Entry := ⟨((5,-50,250),(-50,245,50),(-250,-50,-5)),4,0,16⟩
/-- Rotation entry 2690 in the three-prime certificates modulo 17. -/
def o17_2690 : Panels.Entry := ⟨((-91,62,230),(10,-245,70),(-238,-34,-85)),1,1,12⟩
/-- Rotation entry 2691 in the three-prime certificates modulo 17. -/
def o17_2691 : Panels.Entry := ⟨((-139,70,-202),(-190,70,155),(-98,-235,-14)),3,2,8⟩
/-- Rotation entry 2692 in the three-prime certificates modulo 17. -/
def o17_2692 : Panels.Entry := ⟨((-85,170,-170),(-34,-187,-170),(-238,-34,85)),2,1,0⟩
/-- Rotation entry 2693 in the three-prime certificates modulo 17. -/
def o17_2693 : Panels.Entry := ⟨((-245,50,50),(-50,5,-250),(50,250,-5)),4,0,8⟩
/-- Rotation entry 2694 in the three-prime certificates modulo 17. -/
def o17_2694 : Panels.Entry := ⟨((-197,70,-146),(-50,-245,-50),(-154,-10,203)),1,2,9⟩
/-- Rotation entry 2695 in the three-prime certificates modulo 17. -/
def o17_2695 : Panels.Entry := ⟨((-155,194,-58),(-110,-142,-181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 2696 in the three-prime certificates modulo 17. -/
def o17_2696 : Panels.Entry := ⟨((-187,50,-166),(-170,-5,190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 2697 in the three-prime certificates modulo 17. -/
def o17_2697 : Panels.Entry := ⟨((-197,-50,154),(70,-245,10),(146,50,203)),1,2,8⟩
/-- Rotation entry 2698 in the three-prime certificates modulo 17. -/
def o17_2698 : Panels.Entry := ⟨((-91,-238,10),(62,-34,-245),(230,-85,70)),2,1,3⟩
/-- Rotation entry 2699 in the three-prime certificates modulo 17. -/
def o17_2699 : Panels.Entry := ⟨((85,-34,-238),(170,-170,85),(-170,-187,-34)),4,6,0⟩
/-- Rotation entry 2700 in the three-prime certificates modulo 17. -/
def o17_2700 : Panels.Entry := ⟨((135,-180,-120),(120,180,-135),(-180,-15,-180)),0,0,9⟩
/-- Rotation entry 2701 in the three-prime certificates modulo 17. -/
def o17_2701 : Panels.Entry := ⟨((-245,10,-70),(-70,-70,235),(10,-245,-70)),2,0,11⟩
/-- Rotation entry 2702 in the three-prime certificates modulo 17. -/
def o17_2702 : Panels.Entry := ⟨((5,-50,-250),(250,50,-5),(-50,245,-50)),3,0,15⟩
/-- Rotation entry 2703 in the three-prime certificates modulo 17. -/
def o17_2703 : Panels.Entry := ⟨((43,-110,-226),(-26,-230,107),(-250,5,-50)),2,2,12⟩
/-- Rotation entry 2704 in the three-prime certificates modulo 17. -/
def o17_2704 : Panels.Entry := ⟨((181,-110,-142),(58,-155,194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 2705 in the three-prime certificates modulo 17. -/
def o17_2705 : Panels.Entry := ⟨((-245,-62,-34),(-70,230,85),(10,91,-238)),2,6,4⟩
/-- Rotation entry 2706 in the three-prime certificates modulo 17. -/
def o17_2706 : Panels.Entry := ⟨((5,-250,-50),(190,37,-166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 2707 in the three-prime certificates modulo 17. -/
def o17_2707 : Panels.Entry := ⟨((-187,-110,134),(-170,155,-110),(-34,-170,-187)),3,2,17⟩
/-- Rotation entry 2708 in the three-prime certificates modulo 17. -/
def o17_2708 : Panels.Entry := ⟨((-187,-170,34),(-110,155,170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 2709 in the three-prime certificates modulo 17. -/
def o17_2709 : Panels.Entry := ⟨((-245,-70,-10),(-62,230,-91),(34,-85,-238)),4,2,10⟩
/-- Rotation entry 2710 in the three-prime certificates modulo 17. -/
def o17_2710 : Panels.Entry := ⟨((133,-190,-106),(70,155,-190),(-206,-70,-133)),4,2,12⟩
/-- Rotation entry 2711 in the three-prime certificates modulo 17. -/
def o17_2711 : Panels.Entry := ⟨((-85,-170,-170),(-82,190,-149),(226,5,-118)),4,3,12⟩
/-- Rotation entry 2712 in the three-prime certificates modulo 17. -/
def o17_2712 : Panels.Entry := ⟨((-197,-70,146),(154,-10,203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 2713 in the three-prime certificates modulo 17. -/
def o17_2713 : Panels.Entry := ⟨((-5,170,-190),(250,-34,-37),(-50,-187,-166)),4,5,3⟩
/-- Rotation entry 2714 in the three-prime certificates modulo 17. -/
def o17_2714 : Panels.Entry := ⟨((-225,0,120),(-120,0,-225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 2715 in the three-prime certificates modulo 17. -/
def o17_2715 : Panels.Entry := ⟨((-85,170,-170),(230,110,-5),(70,-155,-190)),2,0,14⟩
/-- Rotation entry 2716 in the three-prime certificates modulo 17. -/
def o17_2716 : Panels.Entry := ⟨((5,-170,-190),(250,-34,37),(-50,-187,166)),3,6,2⟩
/-- Rotation entry 2717 in the three-prime certificates modulo 17. -/
def o17_2717 : Panels.Entry := ⟨((-85,-170,170),(34,-187,-170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 2718 in the three-prime certificates modulo 17. -/
def o17_2718 : Panels.Entry := ⟨((5,-230,110),(-190,70,155),(-170,-85,-170)),3,0,8⟩
/-- Rotation entry 2719 in the three-prime certificates modulo 17. -/
def o17_2719 : Panels.Entry := ⟨((-63,-120,-216),(-216,135,-12),(-120,-180,135)),0,3,9⟩
/-- Rotation entry 2720 in the three-prime certificates modulo 17. -/
def o17_2720 : Panels.Entry := ⟨((39,-252,0),(0,0,255),(-252,-39,0)),0,4,4⟩
/-- Rotation entry 2721 in the three-prime certificates modulo 17. -/
def o17_2721 : Panels.Entry := ⟨((-5,-230,-110),(-22,110,-229),(-254,-5,22)),1,3,6⟩
/-- Rotation entry 2722 in the three-prime certificates modulo 17. -/
def o17_2722 : Panels.Entry := ⟨((-235,-70,-70),(14,155,-202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 2723 in the three-prime certificates modulo 17. -/
def o17_2723 : Panels.Entry := ⟨((-43,-226,110),(26,107,230),(-250,50,5)),1,4,9⟩
/-- Rotation entry 2724 in the three-prime certificates modulo 17. -/
def o17_2724 : Panels.Entry := ⟨((-5,-230,110),(22,-110,-229),(-254,-5,-22)),2,2,5⟩
/-- Rotation entry 2725 in the three-prime certificates modulo 17. -/
def o17_2725 : Panels.Entry := ⟨((-5,-190,-170),(-50,-166,187),(-250,37,-34)),3,5,4⟩
/-- Rotation entry 2726 in the three-prime certificates modulo 17. -/
def o17_2726 : Panels.Entry := ⟨((-155,-70,190),(70,206,133),(-190,133,-106)),3,5,12⟩
/-- Rotation entry 2727 in the three-prime certificates modulo 17. -/
def o17_2727 : Panels.Entry := ⟨((-181,-170,58),(110,-170,-155),(142,-85,194)),4,3,3⟩
/-- Rotation entry 2728 in the three-prime certificates modulo 17. -/
def o17_2728 : Panels.Entry := ⟨((85,-170,170),(-34,170,187),(-238,-85,34)),2,3,0⟩
/-- Rotation entry 2729 in the three-prime certificates modulo 17. -/
def o17_2729 : Panels.Entry := ⟨((-139,-202,70),(-190,155,70),(98,14,235)),2,1,8⟩
/-- Rotation entry 2730 in the three-prime certificates modulo 17. -/
def o17_2730 : Panels.Entry := ⟨((-245,-50,50),(-50,-5,-250),(-50,250,5)),2,0,6⟩
/-- Rotation entry 2731 in the three-prime certificates modulo 17. -/
def o17_2731 : Panels.Entry := ⟨((-155,-190,-70),(-170,170,-85),(110,-5,-230)),4,0,9⟩
/-- Rotation entry 2732 in the three-prime certificates modulo 17. -/
def o17_2732 : Panels.Entry := ⟨((15,-180,180),(36,180,177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 2733 in the three-prime certificates modulo 17. -/
def o17_2733 : Panels.Entry := ⟨((-5,118,-226),(-190,149,82),(-170,-170,-85)),2,5,15⟩
/-- Rotation entry 2734 in the three-prime certificates modulo 17. -/
def o17_2734 : Panels.Entry := ⟨((-85,-170,-170),(-230,110,5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 2735 in the three-prime certificates modulo 17. -/
def o17_2735 : Panels.Entry := ⟨((-187,-34,170),(170,-85,170),(34,238,85)),1,4,0⟩
/-- Rotation entry 2736 in the three-prime certificates modulo 17. -/
def o17_2736 : Panels.Entry := ⟨((-153,-180,96),(204,-135,72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 2737 in the three-prime certificates modulo 17. -/
def o17_2737 : Panels.Entry := ⟨((-15,-180,180),(-36,-177,-180),(-252,36,15)),0,4,6⟩
/-- Rotation entry 2738 in the three-prime certificates modulo 17. -/
def o17_2738 : Panels.Entry := ⟨((-153,-96,-180),(0,225,-120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 2739 in the three-prime certificates modulo 17. -/
def o17_2739 : Panels.Entry := ⟨((-225,72,96),(120,135,180),(0,-204,153)),0,5,13⟩
/-- Rotation entry 2740 in the three-prime certificates modulo 17. -/
def o17_2740 : Panels.Entry := ⟨((-255,0,0),(0,108,-231),(0,-231,-108)),0,5,18⟩
/-- Rotation entry 2741 in the three-prime certificates modulo 17. -/
def o17_2741 : Panels.Entry := ⟨((-245,70,10),(50,197,-154),(50,146,203)),1,5,15⟩
/-- Rotation entry 2742 in the three-prime certificates modulo 17. -/
def o17_2742 : Panels.Entry := ⟨((-85,-142,194),(170,-181,-58),(-170,-110,-155)),1,5,17⟩
/-- Rotation entry 2743 in the three-prime certificates modulo 17. -/
def o17_2743 : Panels.Entry := ⟨((-37,-166,190),(34,187,170),(-250,50,-5)),2,1,10⟩
/-- Rotation entry 2744 in the three-prime certificates modulo 17. -/
def o17_2744 : Panels.Entry := ⟨((-229,-22,-110),(110,5,-230),(22,-254,5)),2,1,15⟩
/-- Rotation entry 2745 in the three-prime certificates modulo 17. -/
def o17_2745 : Panels.Entry := ⟨((-181,110,142),(170,170,85),(58,-155,194)),2,2,15⟩
/-- Rotation entry 2746 in the three-prime certificates modulo 17. -/
def o17_2746 : Panels.Entry := ⟨((-155,-110,170),(194,-142,85),(58,181,170)),2,4,4⟩
/-- Rotation entry 2747 in the three-prime certificates modulo 17. -/
def o17_2747 : Panels.Entry := ⟨((5,-118,226),(170,170,85),(-190,149,82)),2,5,15⟩
/-- Rotation entry 2748 in the three-prime certificates modulo 17. -/
def o17_2748 : Panels.Entry := ⟨((-139,190,98),(-70,70,-235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 2749 in the three-prime certificates modulo 17. -/
def o17_2749 : Panels.Entry := ⟨((-235,70,70),(14,202,-155),(-98,-139,-190)),4,1,5⟩
/-- Rotation entry 2750 in the three-prime certificates modulo 17. -/
def o17_2750 : Panels.Entry := ⟨((-107,-226,50),(230,-110,-5),(26,43,250)),4,1,12⟩
/-- Rotation entry 2751 in the three-prime certificates modulo 17. -/
def o17_2751 : Panels.Entry := ⟨((-197,-154,50),(146,-203,-50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 2752 in the three-prime certificates modulo 17. -/
def o17_2752 : Panels.Entry := ⟨((-155,170,110),(170,34,187),(-110,-187,134)),4,5,2⟩
/-- Rotation entry 2753 in the three-prime certificates modulo 17. -/
def o17_2753 : Panels.Entry := ⟨((-39,-252,0),(252,-39,0),(0,0,-255)),0,1,1⟩
/-- Rotation entry 2754 in the three-prime certificates modulo 17. -/
def o17_2754 : Panels.Entry := ⟨((-203,10,-154),(-146,70,197),(-50,-245,50)),2,2,10⟩
/-- Rotation entry 2755 in the three-prime certificates modulo 17. -/
def o17_2755 : Panels.Entry := ⟨((-187,-110,134),(-170,155,-110),(34,170,187)),3,2,17⟩
/-- Rotation entry 2756 in the three-prime certificates modulo 17. -/
def o17_2756 : Panels.Entry := ⟨((-37,34,250),(-166,187,-50),(-190,-170,-5)),4,1,2⟩
/-- Rotation entry 2757 in the three-prime certificates modulo 17. -/
def o17_2757 : Panels.Entry := ⟨((-5,-170,190),(-110,-170,-155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 2758 in the three-prime certificates modulo 17. -/
def o17_2758 : Panels.Entry := ⟨((-245,10,70),(-70,-70,-235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 2759 in the three-prime certificates modulo 17. -/
def o17_2759 : Panels.Entry := ⟨((-5,-110,230),(170,170,85),(190,-155,-70)),2,0,8⟩
/-- Rotation entry 2760 in the three-prime certificates modulo 17. -/
def o17_2760 : Panels.Entry := ⟨((-155,110,-170),(-110,134,187),(-170,-187,34)),3,5,1⟩
/-- Rotation entry 2761 in the three-prime certificates modulo 17. -/
def o17_2761 : Panels.Entry := ⟨((-85,-230,70),(-34,-62,-245),(238,-91,-10)),4,1,17⟩
/-- Rotation entry 2762 in the three-prime certificates modulo 17. -/
def o17_2762 : Panels.Entry := ⟨((-85,170,170),(238,85,34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 2763 in the three-prime certificates modulo 17. -/
def o17_2763 : Panels.Entry := ⟨((-85,-34,238),(170,-187,34),(170,170,85)),2,5,0⟩
/-- Rotation entry 2764 in the three-prime certificates modulo 17. -/
def o17_2764 : Panels.Entry := ⟨((85,-34,238),(-170,170,85),(-170,-187,34)),3,5,0⟩
/-- Rotation entry 2765 in the three-prime certificates modulo 17. -/
def o17_2765 : Panels.Entry := ⟨((-225,-120,0),(0,0,255),(-120,225,0)),0,0,1⟩
/-- Rotation entry 2766 in the three-prime certificates modulo 17. -/
def o17_2766 : Panels.Entry := ⟨((85,-170,-170),(238,85,34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 2767 in the three-prime certificates modulo 17. -/
def o17_2767 : Panels.Entry := ⟨((-133,70,206),(190,155,70),(-106,190,-133)),3,2,5⟩
/-- Rotation entry 2768 in the three-prime certificates modulo 17. -/
def o17_2768 : Panels.Entry := ⟨((5,-170,190),(230,85,70),(-110,170,155)),4,0,3⟩
/-- Rotation entry 2769 in the three-prime certificates modulo 17. -/
def o17_2769 : Panels.Entry := ⟨((-85,-170,170),(-142,-110,-181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 2770 in the three-prime certificates modulo 17. -/
def o17_2770 : Panels.Entry := ⟨((-235,-70,70),(-14,-155,-202),(-98,190,-139)),2,2,7⟩
/-- Rotation entry 2771 in the three-prime certificates modulo 17. -/
def o17_2771 : Panels.Entry := ⟨((-15,180,180),(36,180,-177),(-252,15,-36)),0,2,8⟩
/-- Rotation entry 2772 in the three-prime certificates modulo 17. -/
def o17_2772 : Panels.Entry := ⟨((-85,70,230),(170,190,5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 2773 in the three-prime certificates modulo 17. -/
def o17_2773 : Panels.Entry := ⟨((5,110,230),(50,-226,107),(-250,-43,26)),1,5,7⟩
/-- Rotation entry 2774 in the three-prime certificates modulo 17. -/
def o17_2774 : Panels.Entry := ⟨((63,-216,120),(216,-12,-135),(120,135,180)),0,1,13⟩
/-- Rotation entry 2775 in the three-prime certificates modulo 17. -/
def o17_2775 : Panels.Entry := ⟨((85,-170,170),(142,181,110),(-194,58,155)),2,1,14⟩
/-- Rotation entry 2776 in the three-prime certificates modulo 17. -/
def o17_2776 : Panels.Entry := ⟨((-85,-34,238),(-70,245,10),(230,62,91)),2,5,7⟩
/-- Rotation entry 2777 in the three-prime certificates modulo 17. -/
def o17_2777 : Panels.Entry := ⟨((85,-170,170),(230,5,-110),(70,190,155)),2,0,9⟩
/-- Rotation entry 2778 in the three-prime certificates modulo 17. -/
def o17_2778 : Panels.Entry := ⟨((-63,120,216),(216,135,-12),(120,-180,135)),0,2,16⟩
/-- Rotation entry 2779 in the three-prime certificates modulo 17. -/
def o17_2779 : Panels.Entry := ⟨((15,180,180),(-180,-120,135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 2780 in the three-prime certificates modulo 17. -/
def o17_2780 : Panels.Entry := ⟨((5,230,110),(-170,85,-170),(-190,-70,155)),1,0,6⟩
/-- Rotation entry 2781 in the three-prime certificates modulo 17. -/
def o17_2781 : Panels.Entry := ⟨((85,70,230),(-170,-155,110),(-170,190,5)),2,0,17⟩
/-- Rotation entry 2782 in the three-prime certificates modulo 17. -/
def o17_2782 : Panels.Entry := ⟨((-135,216,-12),(120,63,-216),(180,120,135)),0,5,6⟩
/-- Rotation entry 2783 in the three-prime certificates modulo 17. -/
def o17_2783 : Panels.Entry := ⟨((-85,170,170),(82,-149,190),(226,118,-5)),1,1,10⟩
/-- Rotation entry 2784 in the three-prime certificates modulo 17. -/
def o17_2784 : Panels.Entry := ⟨((5,110,230),(-22,-229,110),(254,-22,5)),1,4,7⟩
/-- Rotation entry 2785 in the three-prime certificates modulo 17. -/
def o17_2785 : Panels.Entry := ⟨((85,238,34),(70,10,-245),(-230,91,-62)),1,5,8⟩
/-- Rotation entry 2786 in the three-prime certificates modulo 17. -/
def o17_2786 : Panels.Entry := ⟨((-5,250,-50),(-190,-37,-166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 2787 in the three-prime certificates modulo 17. -/
def o17_2787 : Panels.Entry := ⟨((37,250,-34),(166,-50,-187),(-190,5,-170)),2,2,4⟩
/-- Rotation entry 2788 in the three-prime certificates modulo 17. -/
def o17_2788 : Panels.Entry := ⟨((-5,250,50),(-230,-26,107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 2789 in the three-prime certificates modulo 17. -/
def o17_2789 : Panels.Entry := ⟨((149,82,190),(-170,-85,170),(-118,226,-5)),4,1,7⟩
/-- Rotation entry 2790 in the three-prime certificates modulo 17. -/
def o17_2790 : Panels.Entry := ⟨((-37,250,34),(-190,-5,-170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 2791 in the three-prime certificates modulo 17. -/
def o17_2791 : Panels.Entry := ⟨((-155,170,110),(-58,-170,181),(194,85,142)),4,2,2⟩
/-- Rotation entry 2792 in the three-prime certificates modulo 17. -/
def o17_2792 : Panels.Entry := ⟨((133,206,-70),(106,-133,-190),(190,-70,155)),4,4,7⟩
/-- Rotation entry 2793 in the three-prime certificates modulo 17. -/
def o17_2793 : Panels.Entry := ⟨((155,70,190),(190,-133,-106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 2794 in the three-prime certificates modulo 17. -/
def o17_2794 : Panels.Entry := ⟨((-135,180,-120),(180,15,-180),(120,180,135)),0,0,10⟩
/-- Rotation entry 2795 in the three-prime certificates modulo 17. -/
def o17_2795 : Panels.Entry := ⟨((155,110,170),(190,-5,-170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 2796 in the three-prime certificates modulo 17. -/
def o17_2796 : Panels.Entry := ⟨((-5,250,-50),(250,-5,-50),(50,50,245)),1,0,11⟩
/-- Rotation entry 2797 in the three-prime certificates modulo 17. -/
def o17_2797 : Panels.Entry := ⟨((155,-70,190),(-110,-230,5),(-170,85,170)),2,0,13⟩
/-- Rotation entry 2798 in the three-prime certificates modulo 17. -/
def o17_2798 : Panels.Entry := ⟨((-155,110,170),(-70,-230,85),(190,5,170)),4,0,1⟩
/-- Rotation entry 2799 in the three-prime certificates modulo 17. -/
def o17_2799 : Panels.Entry := ⟨((225,0,120),(72,-204,-135),(-96,-153,180)),0,1,2⟩
/-- Rotation entry 2800 in the three-prime certificates modulo 17. -/
def o17_2800 : Panels.Entry := ⟨((135,120,180),(204,0,-153),(72,-225,96)),0,2,14⟩
/-- Rotation entry 2801 in the three-prime certificates modulo 17. -/
def o17_2801 : Panels.Entry := ⟨((197,50,-154),(70,-245,10),(146,50,203)),1,2,8⟩
/-- Rotation entry 2802 in the three-prime certificates modulo 17. -/
def o17_2802 : Panels.Entry := ⟨((-85,170,170),(-226,5,-118),(-82,-190,149)),1,2,13⟩
/-- Rotation entry 2803 in the three-prime certificates modulo 17. -/
def o17_2803 : Panels.Entry := ⟨((235,70,70),(14,-202,155),(98,-139,-190)),1,4,8⟩
/-- Rotation entry 2804 in the three-prime certificates modulo 17. -/
def o17_2804 : Panels.Entry := ⟨((5,-22,254),(-110,229,22),(230,110,5)),1,5,13⟩
/-- Rotation entry 2805 in the three-prime certificates modulo 17. -/
def o17_2805 : Panels.Entry := ⟨((-5,190,170),(-118,149,-170),(-226,-82,85)),2,4,1⟩
/-- Rotation entry 2806 in the three-prime certificates modulo 17. -/
def o17_2806 : Panels.Entry := ⟨((245,-10,70),(-34,-238,85),(62,-91,-230)),2,4,11⟩
/-- Rotation entry 2807 in the three-prime certificates modulo 17. -/
def o17_2807 : Panels.Entry := ⟨((149,190,82),(-170,170,-85),(118,5,-226)),4,2,6⟩
/-- Rotation entry 2808 in the three-prime certificates modulo 17. -/
def o17_2808 : Panels.Entry := ⟨((39,0,252),(-252,0,39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 2809 in the three-prime certificates modulo 17. -/
def o17_2809 : Panels.Entry := ⟨((-187,-34,170),(-134,187,-110),(110,170,155)),1,4,2⟩
/-- Rotation entry 2810 in the three-prime certificates modulo 17. -/
def o17_2810 : Panels.Entry := ⟨((-85,230,70),(-170,-110,155),(-170,-5,-190)),2,0,18⟩
/-- Rotation entry 2811 in the three-prime certificates modulo 17. -/
def o17_2811 : Panels.Entry := ⟨((197,146,70),(50,50,-245),(154,-203,-10)),2,1,12⟩
/-- Rotation entry 2812 in the three-prime certificates modulo 17. -/
def o17_2812 : Panels.Entry := ⟨((-43,26,250),(-226,107,-50),(110,230,-5)),2,1,13⟩
/-- Rotation entry 2813 in the three-prime certificates modulo 17. -/
def o17_2813 : Panels.Entry := ⟨((37,166,190),(250,-50,-5),(34,187,-170)),1,1,9⟩
/-- Rotation entry 2814 in the three-prime certificates modulo 17. -/
def o17_2814 : Panels.Entry := ⟨((181,-58,170),(-142,-194,85),(-110,155,170)),4,4,4⟩
/-- Rotation entry 2815 in the three-prime certificates modulo 17. -/
def o17_2815 : Panels.Entry := ⟨((-229,110,-22),(-22,5,254),(110,230,5)),1,2,14⟩
/-- Rotation entry 2816 in the three-prime certificates modulo 17. -/
def o17_2816 : Panels.Entry := ⟨((-135,120,180),(-180,-180,-15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 2817 in the three-prime certificates modulo 17. -/
def o17_2817 : Panels.Entry := ⟨((-225,120,0),(-72,-135,204),(96,180,153)),0,2,4⟩
/-- Rotation entry 2818 in the three-prime certificates modulo 17. -/
def o17_2818 : Panels.Entry := ⟨((-153,180,96),(-204,-135,-72),(0,120,-225)),0,2,17⟩
/-- Rotation entry 2819 in the three-prime certificates modulo 17. -/
def o17_2819 : Panels.Entry := ⟨((187,134,110),(170,-110,-155),(-34,187,-170)),4,4,17⟩
/-- Rotation entry 2820 in the three-prime certificates modulo 17. -/
def o17_2820 : Panels.Entry := ⟨((5,250,-50),(-230,26,107),(-110,-43,-226)),4,6,14⟩
/-- Rotation entry 2821 in the three-prime certificates modulo 17. -/
def o17_2821 : Panels.Entry := ⟨((-85,226,82),(-170,-118,149),(170,-5,190)),4,6,17⟩
/-- Rotation entry 2822 in the three-prime certificates modulo 17. -/
def o17_2822 : Panels.Entry := ⟨((225,0,-120),(-96,153,-180),(72,204,135)),0,4,3⟩
/-- Rotation entry 2823 in the three-prime certificates modulo 17. -/
def o17_2823 : Panels.Entry := ⟨((-37,34,250),(-166,187,-50),(190,170,5)),4,1,2⟩
/-- Rotation entry 2824 in the three-prime certificates modulo 17. -/
def o17_2824 : Panels.Entry := ⟨((155,170,110),(-194,85,142),(58,-170,181)),1,3,3⟩
/-- Rotation entry 2825 in the three-prime certificates modulo 17. -/
def o17_2825 : Panels.Entry := ⟨((-187,170,34),(134,110,187),(110,155,-170)),2,2,1⟩
/-- Rotation entry 2826 in the three-prime certificates modulo 17. -/
def o17_2826 : Panels.Entry := ⟨((-85,70,-230),(-238,-59,70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 2827 in the three-prime certificates modulo 17. -/
def o17_2827 : Panels.Entry := ⟨((-181,170,58),(142,85,194),(110,170,-155)),2,3,3⟩
/-- Rotation entry 2828 in the three-prime certificates modulo 17. -/
def o17_2828 : Panels.Entry := ⟨((85,238,-34),(230,-91,-62),(70,10,245)),2,6,7⟩
/-- Rotation entry 2829 in the three-prime certificates modulo 17. -/
def o17_2829 : Panels.Entry := ⟨((-203,50,146),(154,50,197),(10,245,-70)),4,2,13⟩
/-- Rotation entry 2830 in the three-prime certificates modulo 17. -/
def o17_2830 : Panels.Entry := ⟨((5,254,22),(230,5,-110),(110,-22,229)),2,5,9⟩
/-- Rotation entry 2831 in the three-prime certificates modulo 17. -/
def o17_2831 : Panels.Entry := ⟨((-85,170,170),(194,-58,155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 2832 in the three-prime certificates modulo 17. -/
def o17_2832 : Panels.Entry := ⟨((-155,202,-14),(190,139,-98),(70,70,235)),1,5,12⟩
/-- Rotation entry 2833 in the three-prime certificates modulo 17. -/
def o17_2833 : Panels.Entry := ⟨((-155,190,70),(-170,-170,85),(-110,-5,-230)),1,0,16⟩
/-- Rotation entry 2834 in the three-prime certificates modulo 17. -/
def o17_2834 : Panels.Entry := ⟨((-155,70,190),(-70,206,-133),(190,133,106)),1,6,14⟩
/-- Rotation entry 2835 in the three-prime certificates modulo 17. -/
def o17_2835 : Panels.Entry := ⟨((5,-50,250),(-170,-187,-34),(-190,166,37)),4,6,16⟩
/-- Rotation entry 2836 in the three-prime certificates modulo 17. -/
def o17_2836 : Panels.Entry := ⟨((85,34,238),(230,-85,-70),(-70,-238,59)),1,6,2⟩
/-- Rotation entry 2837 in the three-prime certificates modulo 17. -/
def o17_2837 : Panels.Entry := ⟨((-5,-50,250),(-190,-166,-37),(170,-187,-34)),1,6,9⟩
/-- Rotation entry 2838 in the three-prime certificates modulo 17. -/
def o17_2838 : Panels.Entry := ⟨((-5,110,230),(254,22,-5),(-22,229,-110)),4,1,6⟩
/-- Rotation entry 2839 in the three-prime certificates modulo 17. -/
def o17_2839 : Panels.Entry := ⟨((-85,-70,230),(-170,190,-5),(170,155,110)),1,0,18⟩
/-- Rotation entry 2840 in the three-prime certificates modulo 17. -/
def o17_2840 : Panels.Entry := ⟨((-85,238,-34),(-170,-85,-170),(170,34,-187)),3,6,0⟩
/-- Rotation entry 2841 in the three-prime certificates modulo 17. -/
def o17_2841 : Panels.Entry := ⟨((-155,190,70),(110,5,230),(170,170,-85)),1,0,16⟩
/-- Rotation entry 2842 in the three-prime certificates modulo 17. -/
def o17_2842 : Panels.Entry := ⟨((135,180,120),(-72,-96,225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 2843 in the three-prime certificates modulo 17. -/
def o17_2843 : Panels.Entry := ⟨((-135,216,12),(-120,-63,-216),(180,120,-135)),0,6,5⟩
/-- Rotation entry 2844 in the three-prime certificates modulo 17. -/
def o17_2844 : Panels.Entry := ⟨((-85,230,70),(34,-62,245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 2845 in the three-prime certificates modulo 17. -/
def o17_2845 : Panels.Entry := ⟨((-107,230,-26),(-226,-110,-43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 2846 in the three-prime certificates modulo 17. -/
def o17_2846 : Panels.Entry := ⟨((-91,238,-10),(-230,-85,70),(-62,-34,-245)),3,4,2⟩
/-- Rotation entry 2847 in the three-prime certificates modulo 17. -/
def o17_2847 : Panels.Entry := ⟨((5,190,170),(-250,37,-34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 2848 in the three-prime certificates modulo 17. -/
def o17_2848 : Panels.Entry := ⟨((5,250,50),(-110,-43,226),(-230,26,-107)),3,5,13⟩
/-- Rotation entry 2849 in the three-prime certificates modulo 17. -/
def o17_2849 : Panels.Entry := ⟨((-85,226,-82),(-170,-118,-149),(-170,5,190)),3,5,18⟩
/-- Rotation entry 2850 in the three-prime certificates modulo 17. -/
def o17_2850 : Panels.Entry := ⟨((5,250,-50),(-230,26,107),(110,43,226)),4,6,14⟩
/-- Rotation entry 2851 in the three-prime certificates modulo 17. -/
def o17_2851 : Panels.Entry := ⟨((177,36,180),(-180,-15,180),(36,-252,15)),0,1,10⟩
/-- Rotation entry 2852 in the three-prime certificates modulo 17. -/
def o17_2852 : Panels.Entry := ⟨((-135,180,-120),(-204,-153,0),(-72,96,225)),0,4,10⟩
/-- Rotation entry 2853 in the three-prime certificates modulo 17. -/
def o17_2853 : Panels.Entry := ⟨((15,36,-252),(180,-180,-15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 2854 in the three-prime certificates modulo 17. -/
def o17_2854 : Panels.Entry := ⟨((-177,36,-180),(-36,-252,-15),(180,-15,-180)),0,4,16⟩
/-- Rotation entry 2855 in the three-prime certificates modulo 17. -/
def o17_2855 : Panels.Entry := ⟨((15,252,36),(180,-36,177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 2856 in the three-prime certificates modulo 17. -/
def o17_2856 : Panels.Entry := ⟨((-203,154,10),(-50,-50,-245),(146,197,-70)),1,4,11⟩
/-- Rotation entry 2857 in the three-prime certificates modulo 17. -/
def o17_2857 : Panels.Entry := ⟨((-181,142,-110),(-58,-194,-155),(170,85,-170)),4,1,11⟩
/-- Rotation entry 2858 in the three-prime certificates modulo 17. -/
def o17_2858 : Panels.Entry := ⟨((5,230,110),(-50,-107,226),(-250,26,-43)),1,6,6⟩
/-- Rotation entry 2859 in the three-prime certificates modulo 17. -/
def o17_2859 : Panels.Entry := ⟨((85,170,170),(142,-181,110),(194,58,-155)),4,4,12⟩
/-- Rotation entry 2860 in the three-prime certificates modulo 17. -/
def o17_2860 : Panels.Entry := ⟨((-85,238,34),(230,70,85),(-70,-59,238)),4,5,4⟩
/-- Rotation entry 2861 in the three-prime certificates modulo 17. -/
def o17_2861 : Panels.Entry := ⟨((139,70,202),(190,70,-155),(-98,235,-14)),1,2,6⟩
/-- Rotation entry 2862 in the three-prime certificates modulo 17. -/
def o17_2862 : Panels.Entry := ⟨((-155,70,-190),(14,-235,-98),(202,70,-139)),2,2,13⟩
/-- Rotation entry 2863 in the three-prime certificates modulo 17. -/
def o17_2863 : Panels.Entry := ⟨((85,230,70),(170,-5,-190),(-170,110,-155)),3,0,18⟩
/-- Rotation entry 2864 in the three-prime certificates modulo 17. -/
def o17_2864 : Panels.Entry := ⟨((-225,96,72),(-120,-180,-135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 2865 in the three-prime certificates modulo 17. -/
def o17_2865 : Panels.Entry := ⟨((-85,-34,-238),(-230,-62,91),(-70,245,-10)),1,6,8⟩
/-- Rotation entry 2866 in the three-prime certificates modulo 17. -/
def o17_2866 : Panels.Entry := ⟨((133,190,-106),(206,-70,133),(-70,155,190)),2,2,14⟩
/-- Rotation entry 2867 in the three-prime certificates modulo 17. -/
def o17_2867 : Panels.Entry := ⟨((-149,170,118),(82,-85,226),(190,170,-5)),3,2,3⟩
/-- Rotation entry 2868 in the three-prime certificates modulo 17. -/
def o17_2868 : Panels.Entry := ⟨((85,170,-170),(82,149,190),(-226,118,5)),3,4,16⟩
/-- Rotation entry 2869 in the three-prime certificates modulo 17. -/
def o17_2869 : Panels.Entry := ⟨((-149,170,-118),(-190,-170,-5),(82,-85,-226)),4,3,2⟩
/-- Rotation entry 2870 in the three-prime certificates modulo 17. -/
def o17_2870 : Panels.Entry := ⟨((-133,70,-206),(106,-190,-133),(190,155,-70)),4,3,6⟩
/-- Rotation entry 2871 in the three-prime certificates modulo 17. -/
def o17_2871 : Panels.Entry := ⟨((-85,170,170),(-70,-190,155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 2872 in the three-prime certificates modulo 17. -/
def o17_2872 : Panels.Entry := ⟨((85,142,-194),(170,-181,-58),(-170,-110,-155)),1,5,17⟩
/-- Rotation entry 2873 in the three-prime certificates modulo 17. -/
def o17_2873 : Panels.Entry := ⟨((-5,110,230),(-50,-226,107),(-250,43,-26)),4,5,6⟩
/-- Rotation entry 2874 in the three-prime certificates modulo 17. -/
def o17_2874 : Panels.Entry := ⟨((-245,70,-10),(-50,-197,-154),(-50,-146,203)),2,6,16⟩
/-- Rotation entry 2875 in the three-prime certificates modulo 17. -/
def o17_2875 : Panels.Entry := ⟨((-153,0,-204),(-180,120,135),(96,225,-72)),0,2,7⟩
/-- Rotation entry 2876 in the three-prime certificates modulo 17. -/
def o17_2876 : Panels.Entry := ⟨((135,12,-216),(180,135,120),(-120,216,-63)),0,6,7⟩
/-- Rotation entry 2877 in the three-prime certificates modulo 17. -/
def o17_2877 : Panels.Entry := ⟨((-155,110,170),(-70,-230,85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 2878 in the three-prime certificates modulo 17. -/
def o17_2878 : Panels.Entry := ⟨((-225,0,120),(-72,-204,-135),(-96,153,-180)),0,4,3⟩
/-- Rotation entry 2879 in the three-prime certificates modulo 17. -/
def o17_2879 : Panels.Entry := ⟨((-139,-70,-202),(98,-235,14),(190,70,-155)),1,2,6⟩
/-- Rotation entry 2880 in the three-prime certificates modulo 17. -/
def o17_2880 : Panels.Entry := ⟨((-107,226,50),(-230,-110,5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 2881 in the three-prime certificates modulo 17. -/
def o17_2881 : Panels.Entry := ⟨((-231,108,0),(108,231,0),(0,0,-255)),0,4,1⟩
/-- Rotation entry 2882 in the three-prime certificates modulo 17. -/
def o17_2882 : Panels.Entry := ⟨((85,238,34),(-230,91,-62),(70,10,-245)),1,5,8⟩
/-- Rotation entry 2883 in the three-prime certificates modulo 17. -/
def o17_2883 : Panels.Entry := ⟨((-135,-120,-180),(-120,-135,180),(-180,180,15)),0,0,14⟩
/-- Rotation entry 2884 in the three-prime certificates modulo 17. -/
def o17_2884 : Panels.Entry := ⟨((-135,-72,-204),(120,-225,0),(-180,-96,153)),0,6,1⟩
/-- Rotation entry 2885 in the three-prime certificates modulo 17. -/
def o17_2885 : Panels.Entry := ⟨((5,230,-110),(170,-85,-170),(190,70,155)),2,0,5⟩
/-- Rotation entry 2886 in the three-prime certificates modulo 17. -/
def o17_2886 : Panels.Entry := ⟨((-155,170,-110),(-190,-170,5),(-70,85,230)),3,0,3⟩
/-- Rotation entry 2887 in the three-prime certificates modulo 17. -/
def o17_2887 : Panels.Entry := ⟨((85,170,170),(230,-5,-110),(-70,190,-155)),4,0,15⟩
/-- Rotation entry 2888 in the three-prime certificates modulo 17. -/
def o17_2888 : Panels.Entry := ⟨((-153,180,96),(-204,-135,-72),(0,-120,225)),0,2,17⟩
/-- Rotation entry 2889 in the three-prime certificates modulo 17. -/
def o17_2889 : Panels.Entry := ⟨((85,226,-82),(170,5,190),(-170,118,149)),2,5,18⟩
/-- Rotation entry 2890 in the three-prime certificates modulo 17. -/
def o17_2890 : Panels.Entry := ⟨((-5,254,22),(110,22,-229),(230,-5,110)),3,5,16⟩
/-- Rotation entry 2891 in the three-prime certificates modulo 17. -/
def o17_2891 : Panels.Entry := ⟨((-5,170,190),(230,85,-70),(-110,170,-155)),3,0,2⟩
/-- Rotation entry 2892 in the three-prime certificates modulo 17. -/
def o17_2892 : Panels.Entry := ⟨((155,-110,170),(194,142,-85),(-58,181,170)),3,1,1⟩
/-- Rotation entry 2893 in the three-prime certificates modulo 17. -/
def o17_2893 : Panels.Entry := ⟨((-5,250,50),(170,-34,187),(190,37,-166)),2,6,12⟩
/-- Rotation entry 2894 in the three-prime certificates modulo 17. -/
def o17_2894 : Panels.Entry := ⟨((153,-204,0),(96,72,225),(-180,-135,120)),0,4,8⟩
/-- Rotation entry 2895 in the three-prime certificates modulo 17. -/
def o17_2895 : Panels.Entry := ⟨((-5,-50,-250),(230,107,-26),(110,-226,43)),2,6,10⟩
/-- Rotation entry 2896 in the three-prime certificates modulo 17. -/
def o17_2896 : Panels.Entry := ⟨((155,-202,-14),(190,139,98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 2897 in the three-prime certificates modulo 17. -/
def o17_2897 : Panels.Entry := ⟨((187,-34,-170),(166,-37,190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 2898 in the three-prime certificates modulo 17. -/
def o17_2898 : Panels.Entry := ⟨((107,-50,-226),(230,-5,110),(-26,-250,43)),3,3,16⟩
/-- Rotation entry 2899 in the three-prime certificates modulo 17. -/
def o17_2899 : Panels.Entry := ⟨((187,-166,-50),(170,190,5),(34,-37,250)),3,4,17⟩
/-- Rotation entry 2900 in the three-prime certificates modulo 17. -/
def o17_2900 : Panels.Entry := ⟨((-85,-170,-170),(-142,-110,181),(194,-155,58)),4,3,15⟩
/-- Rotation entry 2901 in the three-prime certificates modulo 17. -/
def o17_2901 : Panels.Entry := ⟨((197,-146,70),(-50,50,245),(-154,-203,10)),4,4,14⟩
/-- Rotation entry 2902 in the three-prime certificates modulo 17. -/
def o17_2902 : Panels.Entry := ⟨((155,-170,-110),(110,187,-134),(170,34,187)),4,5,2⟩
/-- Rotation entry 2903 in the three-prime certificates modulo 17. -/
def o17_2903 : Panels.Entry := ⟨((-85,-194,142),(170,58,181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 2904 in the three-prime certificates modulo 17. -/
def o17_2904 : Panels.Entry := ⟨((59,-238,70),(238,34,-85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 2905 in the three-prime certificates modulo 17. -/
def o17_2905 : Panels.Entry := ⟨((85,-230,-70),(-34,-85,238),(238,70,59)),2,2,18⟩
/-- Rotation entry 2906 in the three-prime certificates modulo 17. -/
def o17_2906 : Panels.Entry := ⟨((-149,-170,-118),(-190,170,-5),(-82,-85,226)),2,3,2⟩
/-- Rotation entry 2907 in the three-prime certificates modulo 17. -/
def o17_2907 : Panels.Entry := ⟨((-197,-50,-154),(-146,-50,203),(70,-245,-10)),2,3,7⟩
/-- Rotation entry 2908 in the three-prime certificates modulo 17. -/
def o17_2908 : Panels.Entry := ⟨((85,34,-238),(70,238,59),(-230,85,-70)),2,5,3⟩
/-- Rotation entry 2909 in the three-prime certificates modulo 17. -/
def o17_2909 : Panels.Entry := ⟨((85,-194,-142),(170,155,-110),(170,-58,181)),2,5,17⟩
/-- Rotation entry 2910 in the three-prime certificates modulo 17. -/
def o17_2910 : Panels.Entry := ⟨((-153,0,-204),(-96,-225,72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 2911 in the three-prime certificates modulo 17. -/
def o17_2911 : Panels.Entry := ⟨((-85,34,-238),(70,245,10),(-230,62,91)),3,5,6⟩
/-- Rotation entry 2912 in the three-prime certificates modulo 17. -/
def o17_2912 : Panels.Entry := ⟨((153,-96,180),(204,72,-135),(0,-225,-120)),0,1,17⟩
/-- Rotation entry 2913 in the three-prime certificates modulo 17. -/
def o17_2913 : Panels.Entry := ⟨((-85,34,-238),(230,-62,-91),(-70,-245,-10)),3,5,6⟩
/-- Rotation entry 2914 in the three-prime certificates modulo 17. -/
def o17_2914 : Panels.Entry := ⟨((-85,-170,170),(-170,-85,-170),(170,-170,-85)),3,0,0⟩
/-- Rotation entry 2915 in the three-prime certificates modulo 17. -/
def o17_2915 : Panels.Entry := ⟨((-15,-180,180),(-252,36,15),(-36,-177,-180)),0,4,6⟩
/-- Rotation entry 2916 in the three-prime certificates modulo 17. -/
def o17_2916 : Panels.Entry := ⟨((85,-230,-70),(34,85,-238),(238,70,59)),2,2,18⟩
/-- Rotation entry 2917 in the three-prime certificates modulo 17. -/
def o17_2917 : Panels.Entry := ⟨((5,-170,190),(118,170,149),(226,-85,-82)),4,2,3⟩
/-- Rotation entry 2918 in the three-prime certificates modulo 17. -/
def o17_2918 : Panels.Entry := ⟨((37,-166,-190),(-250,-50,-5),(34,-187,170)),4,4,16⟩
/-- Rotation entry 2919 in the three-prime certificates modulo 17. -/
def o17_2919 : Panels.Entry := ⟨((-225,0,-120),(-96,153,180),(-72,-204,135)),0,4,2⟩
/-- Rotation entry 2920 in the three-prime certificates modulo 17. -/
def o17_2920 : Panels.Entry := ⟨((-15,-180,-180),(36,177,-180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 2921 in the three-prime certificates modulo 17. -/
def o17_2921 : Panels.Entry := ⟨((-235,-98,14),(70,-139,202),(70,-190,-155)),3,6,16⟩
/-- Rotation entry 2922 in the three-prime certificates modulo 17. -/
def o17_2922 : Panels.Entry := ⟨((5,-110,-230),(-22,229,-110),(-254,-22,5)),4,1,6⟩
/-- Rotation entry 2923 in the three-prime certificates modulo 17. -/
def o17_2923 : Panels.Entry := ⟨((-107,-226,50),(26,43,250),(230,-110,-5)),4,1,12⟩
/-- Rotation entry 2924 in the three-prime certificates modulo 17. -/
def o17_2924 : Panels.Entry := ⟨((37,-190,-166),(34,170,-187),(250,5,50)),4,3,14⟩
/-- Rotation entry 2925 in the three-prime certificates modulo 17. -/
def o17_2925 : Panels.Entry := ⟨((5,-230,-110),(250,26,-43),(50,-107,226)),4,6,7⟩
/-- Rotation entry 2926 in the three-prime certificates modulo 17. -/
def o17_2926 : Panels.Entry := ⟨((155,-170,110),(70,-85,-230),(-190,-170,5)),3,0,3⟩
/-- Rotation entry 2927 in the three-prime certificates modulo 17. -/
def o17_2927 : Panels.Entry := ⟨((39,-252,0),(0,0,255),(252,39,0)),0,4,4⟩
/-- Rotation entry 2928 in the three-prime certificates modulo 17. -/
def o17_2928 : Panels.Entry := ⟨((135,-180,120),(72,-96,-225),(-204,-153,0)),0,4,10⟩
/-- Rotation entry 2929 in the three-prime certificates modulo 17. -/
def o17_2929 : Panels.Entry := ⟨((149,-118,-170),(190,-5,170),(-82,-226,85)),2,1,4⟩
/-- Rotation entry 2930 in the three-prime certificates modulo 17. -/
def o17_2930 : Panels.Entry := ⟨((197,-154,-50),(-70,-10,-245),(-146,-203,50)),2,1,7⟩
/-- Rotation entry 2931 in the three-prime certificates modulo 17. -/
def o17_2931 : Panels.Entry := ⟨((43,-226,110),(250,50,5),(-26,107,230)),4,1,16⟩
/-- Rotation entry 2932 in the three-prime certificates modulo 17. -/
def o17_2932 : Panels.Entry := ⟨((-85,-230,70),(-238,91,10),(34,62,245)),4,1,17⟩
/-- Rotation entry 2933 in the three-prime certificates modulo 17. -/
def o17_2933 : Panels.Entry := ⟨((85,-226,-82),(170,-5,190),(170,118,-149)),4,6,17⟩
/-- Rotation entry 2934 in the three-prime certificates modulo 17. -/
def o17_2934 : Panels.Entry := ⟨((-155,-58,194),(-170,170,-85),(-110,-181,-142)),4,6,6⟩
/-- Rotation entry 2935 in the three-prime certificates modulo 17. -/
def o17_2935 : Panels.Entry := ⟨((-235,70,-70),(-70,10,245),(-70,-245,-10)),3,0,6⟩
/-- Rotation entry 2936 in the three-prime certificates modulo 17. -/
def o17_2936 : Panels.Entry := ⟨((85,-238,34),(170,34,-187),(170,85,170)),3,6,0⟩
/-- Rotation entry 2937 in the three-prime certificates modulo 17. -/
def o17_2937 : Panels.Entry := ⟨((-155,-58,194),(110,181,142),(170,-170,85)),4,6,6⟩
/-- Rotation entry 2938 in the three-prime certificates modulo 17. -/
def o17_2938 : Panels.Entry := ⟨((-85,-170,170),(-230,110,-5),(70,155,190)),3,0,11⟩
/-- Rotation entry 2939 in the three-prime certificates modulo 17. -/
def o17_2939 : Panels.Entry := ⟨((91,-10,-238),(230,70,85),(62,-245,34)),4,3,4⟩
/-- Rotation entry 2940 in the three-prime certificates modulo 17. -/
def o17_2940 : Panels.Entry := ⟨((135,12,-216),(120,-216,63),(-180,-135,-120)),0,6,7⟩
/-- Rotation entry 2941 in the three-prime certificates modulo 17. -/
def o17_2941 : Panels.Entry := ⟨((85,-70,-230),(34,245,-62),(-238,10,-91)),3,3,17⟩
/-- Rotation entry 2942 in the three-prime certificates modulo 17. -/
def o17_2942 : Panels.Entry := ⟨((-85,-230,-70),(238,-70,-59),(34,-85,238)),3,3,18⟩
/-- Rotation entry 2943 in the three-prime certificates modulo 17. -/
def o17_2943 : Panels.Entry := ⟨((-245,50,-50),(10,203,154),(70,146,-197)),3,5,7⟩
/-- Rotation entry 2944 in the three-prime certificates modulo 17. -/
def o17_2944 : Panels.Entry := ⟨((-197,50,-154),(70,245,-10),(-146,50,203)),4,3,5⟩
/-- Rotation entry 2945 in the three-prime certificates modulo 17. -/
def o17_2945 : Panels.Entry := ⟨((-85,-82,226),(-170,190,5),(-170,-149,-118)),2,6,17⟩
/-- Rotation entry 2946 in the three-prime certificates modulo 17. -/
def o17_2946 : Panels.Entry := ⟨((-155,-190,70),(-190,106,-133),(-70,133,206)),3,6,10⟩
/-- Rotation entry 2947 in the three-prime certificates modulo 17. -/
def o17_2947 : Panels.Entry := ⟨((5,-226,-118),(190,82,-149),(170,-85,170)),1,5,14⟩
/-- Rotation entry 2948 in the three-prime certificates modulo 17. -/
def o17_2948 : Panels.Entry := ⟨((5,-226,118),(170,-85,-170),(190,82,149)),2,6,13⟩
/-- Rotation entry 2949 in the three-prime certificates modulo 17. -/
def o17_2949 : Panels.Entry := ⟨((-43,-26,250),(226,107,50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 2950 in the three-prime certificates modulo 17. -/
def o17_2950 : Panels.Entry := ⟨((-177,-180,-36),(36,15,-252),(-180,180,-15)),0,2,13⟩
/-- Rotation entry 2951 in the three-prime certificates modulo 17. -/
def o17_2951 : Panels.Entry := ⟨((-135,72,204),(-180,96,-153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 2952 in the three-prime certificates modulo 17. -/
def o17_2952 : Panels.Entry := ⟨((15,36,252),(-180,180,-15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 2953 in the three-prime certificates modulo 17. -/
def o17_2953 : Panels.Entry := ⟨((149,-118,170),(190,-5,-170),(82,226,85)),1,1,4⟩
/-- Rotation entry 2954 in the three-prime certificates modulo 17. -/
def o17_2954 : Panels.Entry := ⟨((107,26,230),(226,43,-110),(50,-250,5)),1,1,5⟩
/-- Rotation entry 2955 in the three-prime certificates modulo 17. -/
def o17_2955 : Panels.Entry := ⟨((197,-154,50),(146,203,50),(-70,-10,245)),1,1,8⟩
/-- Rotation entry 2956 in the three-prime certificates modulo 17. -/
def o17_2956 : Panels.Entry := ⟨((187,-170,34),(110,155,170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 2957 in the three-prime certificates modulo 17. -/
def o17_2957 : Panels.Entry := ⟨((107,-226,50),(26,-43,-250),(230,110,5)),1,4,13⟩
/-- Rotation entry 2958 in the three-prime certificates modulo 17. -/
def o17_2958 : Panels.Entry := ⟨((5,50,250),(190,166,-37),(170,-187,34)),2,5,10⟩
/-- Rotation entry 2959 in the three-prime certificates modulo 17. -/
def o17_2959 : Panels.Entry := ⟨((-85,-238,34),(70,-59,-238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 2960 in the three-prime certificates modulo 17. -/
def o17_2960 : Panels.Entry := ⟨((37,-250,34),(166,50,187),(190,5,-170)),3,3,1⟩
/-- Rotation entry 2961 in the three-prime certificates modulo 17. -/
def o17_2961 : Panels.Entry := ⟨((107,-26,230),(50,250,5),(-226,43,110)),3,4,7⟩
/-- Rotation entry 2962 in the three-prime certificates modulo 17. -/
def o17_2962 : Panels.Entry := ⟨((139,-202,-70),(190,155,-70),(98,-14,235)),4,4,6⟩
/-- Rotation entry 2963 in the three-prime certificates modulo 17. -/
def o17_2963 : Panels.Entry := ⟨((-135,-120,180),(-120,-135,-180),(180,-180,15)),0,0,13⟩
/-- Rotation entry 2964 in the three-prime certificates modulo 17. -/
def o17_2964 : Panels.Entry := ⟨((133,-106,190),(-70,190,155),(206,133,-70)),3,1,16⟩
/-- Rotation entry 2965 in the three-prime certificates modulo 17. -/
def o17_2965 : Panels.Entry := ⟨((-245,-10,70),(70,-70,235),(-10,-245,-70)),3,0,14⟩
/-- Rotation entry 2966 in the three-prime certificates modulo 17. -/
def o17_2966 : Panels.Entry := ⟨((-149,82,190),(118,226,-5),(170,-85,170)),1,4,6⟩
/-- Rotation entry 2967 in the three-prime certificates modulo 17. -/
def o17_2967 : Panels.Entry := ⟨((-155,70,190),(-70,206,-133),(-190,-133,-106)),1,6,14⟩
/-- Rotation entry 2968 in the three-prime certificates modulo 17. -/
def o17_2968 : Panels.Entry := ⟨((-85,-170,170),(226,-118,-5),(82,149,190)),3,4,16⟩
/-- Rotation entry 2969 in the three-prime certificates modulo 17. -/
def o17_2969 : Panels.Entry := ⟨((-245,-50,-50),(-10,203,-154),(-70,146,197)),1,6,5⟩
/-- Rotation entry 2970 in the three-prime certificates modulo 17. -/
def o17_2970 : Panels.Entry := ⟨((-59,-238,-70),(238,-34,-85),(-70,85,-230)),4,4,2⟩
/-- Rotation entry 2971 in the three-prime certificates modulo 17. -/
def o17_2971 : Panels.Entry := ⟨((-5,-190,170),(250,-37,-34),(50,166,187)),4,6,4⟩
/-- Rotation entry 2972 in the three-prime certificates modulo 17. -/
def o17_2972 : Panels.Entry := ⟨((-5,-230,110),(22,-110,-229),(254,5,22)),2,2,5⟩
/-- Rotation entry 2973 in the three-prime certificates modulo 17. -/
def o17_2973 : Panels.Entry := ⟨((-155,-110,-170),(58,181,-170),(194,-142,-85)),1,4,4⟩
/-- Rotation entry 2974 in the three-prime certificates modulo 17. -/
def o17_2974 : Panels.Entry := ⟨((-155,-70,-190),(14,235,-98),(-202,70,139)),4,2,11⟩
/-- Rotation entry 2975 in the three-prime certificates modulo 17. -/
def o17_2975 : Panels.Entry := ⟨((5,-190,170),(-230,70,85),(-110,-155,-170)),1,0,1⟩
/-- Rotation entry 2976 in the three-prime certificates modulo 17. -/
def o17_2976 : Panels.Entry := ⟨((5,-190,-170),(110,155,-170),(-230,70,-85)),2,0,1⟩
/-- Rotation entry 2977 in the three-prime certificates modulo 17. -/
def o17_2977 : Panels.Entry := ⟨((139,-202,70),(-98,14,235),(-190,-155,-70)),3,4,5⟩
/-- Rotation entry 2978 in the three-prime certificates modulo 17. -/
def o17_2978 : Panels.Entry := ⟨((-177,-180,36),(180,-180,-15),(-36,-15,-252)),0,3,14⟩
/-- Rotation entry 2979 in the three-prime certificates modulo 17. -/
def o17_2979 : Panels.Entry := ⟨((-91,-62,230),(238,-34,85),(10,245,70)),3,4,14⟩
/-- Rotation entry 2980 in the three-prime certificates modulo 17. -/
def o17_2980 : Panels.Entry := ⟨((-231,0,108),(-108,0,-231),(0,255,0)),0,3,2⟩
/-- Rotation entry 2981 in the three-prime certificates modulo 17. -/
def o17_2981 : Panels.Entry := ⟨((-149,-118,-170),(82,-226,85),(-190,-5,170)),3,4,1⟩
/-- Rotation entry 2982 in the three-prime certificates modulo 17. -/
def o17_2982 : Panels.Entry := ⟨((-135,120,180),(-72,-225,96),(204,0,153)),0,3,11⟩
/-- Rotation entry 2983 in the three-prime certificates modulo 17. -/
def o17_2983 : Panels.Entry := ⟨((-59,70,238),(-238,-85,-34),(70,-230,85)),1,2,4⟩
/-- Rotation entry 2984 in the three-prime certificates modulo 17. -/
def o17_2984 : Panels.Entry := ⟨((-43,26,250),(-226,107,-50),(-110,-230,5)),2,1,13⟩
/-- Rotation entry 2985 in the three-prime certificates modulo 17. -/
def o17_2985 : Panels.Entry := ⟨((187,166,50),(170,-190,-5),(-34,-37,250)),2,1,17⟩
/-- Rotation entry 2986 in the three-prime certificates modulo 17. -/
def o17_2986 : Panels.Entry := ⟨((5,170,190),(-118,170,-149),(-226,-85,82)),2,2,3⟩
/-- Rotation entry 2987 in the three-prime certificates modulo 17. -/
def o17_2987 : Panels.Entry := ⟨((43,250,26),(-226,50,-107),(-110,-5,230)),2,3,15⟩
/-- Rotation entry 2988 in the three-prime certificates modulo 17. -/
def o17_2988 : Panels.Entry := ⟨((155,194,58),(-110,142,-181),(-170,85,170)),2,6,5⟩
/-- Rotation entry 2989 in the three-prime certificates modulo 17. -/
def o17_2989 : Panels.Entry := ⟨((-43,-110,226),(-250,-5,-50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 2990 in the three-prime certificates modulo 17. -/
def o17_2990 : Panels.Entry := ⟨((-153,0,204),(-96,-225,-72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 2991 in the three-prime certificates modulo 17. -/
def o17_2991 : Panels.Entry := ⟨((-153,204,0),(180,135,-120),(96,72,225)),0,4,8⟩
/-- Rotation entry 2992 in the three-prime certificates modulo 17. -/
def o17_2992 : Panels.Entry := ⟨((-37,-190,166),(-250,5,-50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 2993 in the three-prime certificates modulo 17. -/
def o17_2993 : Panels.Entry := ⟨((187,170,34),(134,-110,-187),(-110,155,-170)),3,3,4⟩
/-- Rotation entry 2994 in the three-prime certificates modulo 17. -/
def o17_2994 : Panels.Entry := ⟨((5,-190,170),(-230,70,85),(110,155,170)),1,0,1⟩
/-- Rotation entry 2995 in the three-prime certificates modulo 17. -/
def o17_2995 : Panels.Entry := ⟨((85,-170,170),(-82,-190,-149),(-226,5,118)),2,3,14⟩
/-- Rotation entry 2996 in the three-prime certificates modulo 17. -/
def o17_2996 : Panels.Entry := ⟨((-245,62,34),(-10,91,-238),(70,230,85)),3,6,1⟩
/-- Rotation entry 2997 in the three-prime certificates modulo 17. -/
def o17_2997 : Panels.Entry := ⟨((187,34,170),(-110,-170,155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 2998 in the three-prime certificates modulo 17. -/
def o17_2998 : Panels.Entry := ⟨((37,-34,250),(190,170,-5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 2999 in the three-prime certificates modulo 17. -/
def o17_2999 : Panels.Entry := ⟨((-139,-98,190),(-70,235,70),(202,14,155)),4,4,10⟩
/-- Rotation entry 3000 in the three-prime certificates modulo 17. -/
def o17_3000 : Panels.Entry := ⟨((59,-70,238),(-238,-85,34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 3001 in the three-prime certificates modulo 17. -/
def o17_3001 : Panels.Entry := ⟨((-37,-190,166),(250,-5,50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 3002 in the three-prime certificates modulo 17. -/
def o17_3002 : Panels.Entry := ⟨((-5,-110,230),(254,-22,-5),(22,229,110)),2,4,8⟩
/-- Rotation entry 3003 in the three-prime certificates modulo 17. -/
def o17_3003 : Panels.Entry := ⟨((155,-110,170),(58,-181,-170),(-194,-142,85)),3,1,1⟩
/-- Rotation entry 3004 in the three-prime certificates modulo 17. -/
def o17_3004 : Panels.Entry := ⟨((5,-230,110),(-254,5,22),(22,110,229)),3,3,8⟩
/-- Rotation entry 3005 in the three-prime certificates modulo 17. -/
def o17_3005 : Panels.Entry := ⟨((155,58,194),(110,181,-142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 3006 in the three-prime certificates modulo 17. -/
def o17_3006 : Panels.Entry := ⟨((85,-82,226),(170,-149,-118),(-170,-190,-5)),3,6,17⟩
/-- Rotation entry 3007 in the three-prime certificates modulo 17. -/
def o17_3007 : Panels.Entry := ⟨((-85,34,238),(-70,238,-59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 3008 in the three-prime certificates modulo 17. -/
def o17_3008 : Panels.Entry := ⟨((-39,0,252),(0,255,0),(-252,0,-39)),0,3,3⟩
/-- Rotation entry 3009 in the three-prime certificates modulo 17. -/
def o17_3009 : Panels.Entry := ⟨((-135,-204,72),(180,-153,-96),(120,0,225)),0,6,3⟩
/-- Rotation entry 3010 in the three-prime certificates modulo 17. -/
def o17_3010 : Panels.Entry := ⟨((225,-120,0),(96,180,-153),(72,135,204)),0,3,4⟩
/-- Rotation entry 3011 in the three-prime certificates modulo 17. -/
def o17_3011 : Panels.Entry := ⟨((153,-180,96),(0,-120,-225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 3012 in the three-prime certificates modulo 17. -/
def o17_3012 : Panels.Entry := ⟨((85,142,194),(-170,181,-58),(-170,-110,155)),2,6,18⟩
/-- Rotation entry 3013 in the three-prime certificates modulo 17. -/
def o17_3013 : Panels.Entry := ⟨((-5,-50,250),(170,-187,-34),(-190,-166,-37)),1,6,9⟩
/-- Rotation entry 3014 in the three-prime certificates modulo 17. -/
def o17_3014 : Panels.Entry := ⟨((-245,50,50),(-70,-146,-197),(-10,-203,154)),4,6,8⟩
/-- Rotation entry 3015 in the three-prime certificates modulo 17. -/
def o17_3015 : Panels.Entry := ⟨((-139,-70,202),(190,70,155),(-98,235,14)),2,3,5⟩
/-- Rotation entry 3016 in the three-prime certificates modulo 17. -/
def o17_3016 : Panels.Entry := ⟨((149,-118,170),(-82,-226,-85),(-190,5,170)),1,1,4⟩
/-- Rotation entry 3017 in the three-prime certificates modulo 17. -/
def o17_3017 : Panels.Entry := ⟨((85,-194,142),(-170,-155,-110),(-170,58,181)),1,6,18⟩
/-- Rotation entry 3018 in the three-prime certificates modulo 17. -/
def o17_3018 : Panels.Entry := ⟨((-197,-70,146),(-154,10,-203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 3019 in the three-prime certificates modulo 17. -/
def o17_3019 : Panels.Entry := ⟨((85,82,226),(170,149,-118),(170,-190,5)),1,5,18⟩
/-- Rotation entry 3020 in the three-prime certificates modulo 17. -/
def o17_3020 : Panels.Entry := ⟨((59,70,238),(238,-85,-34),(70,230,-85)),4,3,1⟩
/-- Rotation entry 3021 in the three-prime certificates modulo 17. -/
def o17_3021 : Panels.Entry := ⟨((-197,70,-146),(-50,-245,-50),(154,10,-203)),1,2,9⟩
/-- Rotation entry 3022 in the three-prime certificates modulo 17. -/
def o17_3022 : Panels.Entry := ⟨((-133,-106,-190),(-206,133,70),(70,190,-155)),1,4,10⟩
/-- Rotation entry 3023 in the three-prime certificates modulo 17. -/
def o17_3023 : Panels.Entry := ⟨((-85,-82,-226),(-170,190,-5),(170,149,-118)),1,5,18⟩
/-- Rotation entry 3024 in the three-prime certificates modulo 17. -/
def o17_3024 : Panels.Entry := ⟨((-85,-70,-230),(-238,59,70),(34,238,-85)),2,4,17⟩
/-- Rotation entry 3025 in the three-prime certificates modulo 17. -/
def o17_3025 : Panels.Entry := ⟨((5,230,-110),(50,107,226),(250,-26,-43)),2,5,5⟩
/-- Rotation entry 3026 in the three-prime certificates modulo 17. -/
def o17_3026 : Panels.Entry := ⟨((-37,166,-190),(-34,187,170),(-250,-50,5)),3,4,15⟩
/-- Rotation entry 3027 in the three-prime certificates modulo 17. -/
def o17_3027 : Panels.Entry := ⟨((-181,110,-142),(58,-155,-194),(170,170,-85)),1,3,16⟩
/-- Rotation entry 3028 in the three-prime certificates modulo 17. -/
def o17_3028 : Panels.Entry := ⟨((43,250,-26),(110,5,230),(-226,50,107)),1,2,16⟩
/-- Rotation entry 3029 in the three-prime certificates modulo 17. -/
def o17_3029 : Panels.Entry := ⟨((107,50,-226),(230,5,110),(26,-250,-43)),1,3,10⟩
/-- Rotation entry 3030 in the three-prime certificates modulo 17. -/
def o17_3030 : Panels.Entry := ⟨((-155,-170,-110),(-190,170,5),(70,85,-230)),1,0,3⟩
/-- Rotation entry 3031 in the three-prime certificates modulo 17. -/
def o17_3031 : Panels.Entry := ⟨((-133,-70,-206),(-106,-190,133),(-190,155,70)),2,3,8⟩
/-- Rotation entry 3032 in the three-prime certificates modulo 17. -/
def o17_3032 : Panels.Entry := ⟨((5,110,-230),(22,229,110),(-254,22,5)),2,4,8⟩
/-- Rotation entry 3033 in the three-prime certificates modulo 17. -/
def o17_3033 : Panels.Entry := ⟨((-43,-110,-226),(-250,-5,50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 3034 in the three-prime certificates modulo 17. -/
def o17_3034 : Panels.Entry := ⟨((-135,-72,-204),(-120,225,0),(-180,-96,153)),0,6,1⟩
/-- Rotation entry 3035 in the three-prime certificates modulo 17. -/
def o17_3035 : Panels.Entry := ⟨((225,72,-96),(120,-135,180),(0,-204,-153)),0,6,11⟩
/-- Rotation entry 3036 in the three-prime certificates modulo 17. -/
def o17_3036 : Panels.Entry := ⟨((155,-190,-70),(-14,-98,235),(-202,-139,-70)),1,4,16⟩
/-- Rotation entry 3037 in the three-prime certificates modulo 17. -/
def o17_3037 : Panels.Entry := ⟨((85,-34,-238),(-70,238,-59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 3038 in the three-prime certificates modulo 17. -/
def o17_3038 : Panels.Entry := ⟨((245,-70,10),(50,146,-203),(-50,-197,-154)),2,6,16⟩
/-- Rotation entry 3039 in the three-prime certificates modulo 17. -/
def o17_3039 : Panels.Entry := ⟨((229,-110,22),(110,230,5),(22,-5,-254)),1,2,14⟩
/-- Rotation entry 3040 in the three-prime certificates modulo 17. -/
def o17_3040 : Panels.Entry := ⟨((-235,-70,-70),(-14,-155,202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 3041 in the three-prime certificates modulo 17. -/
def o17_3041 : Panels.Entry := ⟨((-197,-154,-50),(146,-203,50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 3042 in the three-prime certificates modulo 17. -/
def o17_3042 : Panels.Entry := ⟨((5,-170,-190),(-250,34,-37),(-50,-187,166)),3,6,2⟩
/-- Rotation entry 3043 in the three-prime certificates modulo 17. -/
def o17_3043 : Panels.Entry := ⟨((-225,0,-120),(72,204,-135),(96,-153,-180)),0,4,2⟩
/-- Rotation entry 3044 in the three-prime certificates modulo 17. -/
def o17_3044 : Panels.Entry := ⟨((15,-36,-252),(180,-177,36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 3045 in the three-prime certificates modulo 17. -/
def o17_3045 : Panels.Entry := ⟨((-187,170,-34),(-166,-190,-37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 3046 in the three-prime certificates modulo 17. -/
def o17_3046 : Panels.Entry := ⟨((-149,190,-82),(170,170,85),(118,-5,-226)),2,2,8⟩
/-- Rotation entry 3047 in the three-prime certificates modulo 17. -/
def o17_3047 : Panels.Entry := ⟨((-187,-34,-170),(-110,-170,155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 3048 in the three-prime certificates modulo 17. -/
def o17_3048 : Panels.Entry := ⟨((-155,190,-70),(70,133,206),(190,106,-133)),2,6,15⟩
/-- Rotation entry 3049 in the three-prime certificates modulo 17. -/
def o17_3049 : Panels.Entry := ⟨((-197,-70,-146),(50,-245,50),(154,-10,-203)),3,2,15⟩
/-- Rotation entry 3050 in the three-prime certificates modulo 17. -/
def o17_3050 : Panels.Entry := ⟨((-43,-226,-110),(250,-50,5),(26,107,-230)),2,4,10⟩
/-- Rotation entry 3051 in the three-prime certificates modulo 17. -/
def o17_3051 : Panels.Entry := ⟨((-235,-98,14),(-70,190,155),(-70,139,-202)),3,6,16⟩
/-- Rotation entry 3052 in the three-prime certificates modulo 17. -/
def o17_3052 : Panels.Entry := ⟨((-85,-230,-70),(170,-5,-190),(-170,110,-155)),3,0,18⟩
/-- Rotation entry 3053 in the three-prime certificates modulo 17. -/
def o17_3053 : Panels.Entry := ⟨((15,180,-180),(-36,180,177),(-252,-15,-36)),0,2,6⟩
/-- Rotation entry 3054 in the three-prime certificates modulo 17. -/
def o17_3054 : Panels.Entry := ⟨((-235,98,14),(-70,-139,-202),(70,190,-155)),1,5,10⟩
/-- Rotation entry 3055 in the three-prime certificates modulo 17. -/
def o17_3055 : Panels.Entry := ⟨((-149,82,-190),(170,-85,-170),(-118,-226,-5)),2,4,5⟩
/-- Rotation entry 3056 in the three-prime certificates modulo 17. -/
def o17_3056 : Panels.Entry := ⟨((-5,254,22),(110,22,-229),(-230,5,-110)),3,5,16⟩
/-- Rotation entry 3057 in the three-prime certificates modulo 17. -/
def o17_3057 : Panels.Entry := ⟨((155,70,-190),(170,85,170),(-110,230,-5)),3,0,12⟩
/-- Rotation entry 3058 in the three-prime certificates modulo 17. -/
def o17_3058 : Panels.Entry := ⟨((-85,-238,34),(230,-70,85),(70,-59,-238)),2,6,1⟩
/-- Rotation entry 3059 in the three-prime certificates modulo 17. -/
def o17_3059 : Panels.Entry := ⟨((-43,-26,-250),(-110,230,-5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 3060 in the three-prime certificates modulo 17. -/
def o17_3060 : Panels.Entry := ⟨((-5,50,-250),(110,226,43),(230,-107,-26)),4,5,16⟩
/-- Rotation entry 3061 in the three-prime certificates modulo 17. -/
def o17_3061 : Panels.Entry := ⟨((-155,110,-170),(190,5,-170),(-70,-230,-85)),3,0,1⟩
/-- Rotation entry 3062 in the three-prime certificates modulo 17. -/
def o17_3062 : Panels.Entry := ⟨((-85,-70,-230),(-34,-238,85),(238,-59,-70)),2,4,17⟩
/-- Rotation entry 3063 in the three-prime certificates modulo 17. -/
def o17_3063 : Panels.Entry := ⟨((187,-170,34),(-34,-85,-238),(170,170,-85)),1,3,0⟩
/-- Rotation entry 3064 in the three-prime certificates modulo 17. -/
def o17_3064 : Panels.Entry := ⟨((85,238,34),(-170,85,-170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 3065 in the three-prime certificates modulo 17. -/
def o17_3065 : Panels.Entry := ⟨((85,170,170),(-238,34,85),(-34,187,-170)),4,4,0⟩
/-- Rotation entry 3066 in the three-prime certificates modulo 17. -/
def o17_3066 : Panels.Entry := ⟨((15,180,180),(-180,135,-120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 3067 in the three-prime certificates modulo 17. -/
def o17_3067 : Panels.Entry := ⟨((245,50,-50),(-50,-5,-250),(-50,250,5)),2,0,6⟩
/-- Rotation entry 3068 in the three-prime certificates modulo 17. -/
def o17_3068 : Panels.Entry := ⟨((85,70,230),(-170,-155,110),(170,-190,-5)),2,0,17⟩
/-- Rotation entry 3069 in the three-prime certificates modulo 17. -/
def o17_3069 : Panels.Entry := ⟨((155,-110,170),(-70,-230,-85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 3070 in the three-prime certificates modulo 17. -/
def o17_3070 : Panels.Entry := ⟨((155,190,-70),(-170,170,85),(110,-5,230)),3,0,10⟩
/-- Rotation entry 3071 in the three-prime certificates modulo 17. -/
def o17_3071 : Panels.Entry := ⟨((153,-96,180),(0,-225,-120),(204,72,-135)),0,1,17⟩
/-- Rotation entry 3072 in the three-prime certificates modulo 17. -/
def o17_3072 : Panels.Entry := ⟨((135,120,180),(-204,0,153),(-72,225,-96)),0,2,14⟩
/-- Rotation entry 3073 in the three-prime certificates modulo 17. -/
def o17_3073 : Panels.Entry := ⟨((225,-120,0),(-72,-135,-204),(96,180,-153)),0,3,4⟩
/-- Rotation entry 3074 in the three-prime certificates modulo 17. -/
def o17_3074 : Panels.Entry := ⟨((63,-120,216),(120,-180,-135),(216,135,12)),0,3,15⟩
/-- Rotation entry 3075 in the three-prime certificates modulo 17. -/
def o17_3075 : Panels.Entry := ⟨((153,180,96),(-204,135,72),(0,-120,225)),0,3,17⟩
/-- Rotation entry 3076 in the three-prime certificates modulo 17. -/
def o17_3076 : Panels.Entry := ⟨((231,-108,0),(0,0,-255),(108,231,0)),0,4,1⟩
/-- Rotation entry 3077 in the three-prime certificates modulo 17. -/
def o17_3077 : Panels.Entry := ⟨((63,216,120),(-216,-12,135),(120,-135,180)),0,4,11⟩
/-- Rotation entry 3078 in the three-prime certificates modulo 17. -/
def o17_3078 : Panels.Entry := ⟨((135,120,-180),(12,-216,-135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 3079 in the three-prime certificates modulo 17. -/
def o17_3079 : Panels.Entry := ⟨((135,72,204),(-180,-96,153),(120,-225,0)),0,6,1⟩
/-- Rotation entry 3080 in the three-prime certificates modulo 17. -/
def o17_3080 : Panels.Entry := ⟨((15,252,-36),(-180,36,177),(180,15,180)),0,6,9⟩
/-- Rotation entry 3081 in the three-prime certificates modulo 17. -/
def o17_3081 : Panels.Entry := ⟨((197,-154,50),(-70,-10,245),(146,203,50)),1,1,8⟩
/-- Rotation entry 3082 in the three-prime certificates modulo 17. -/
def o17_3082 : Panels.Entry := ⟨((91,10,238),(-230,70,85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 3083 in the three-prime certificates modulo 17. -/
def o17_3083 : Panels.Entry := ⟨((187,-50,166),(-34,-250,-37),(-170,-5,190)),1,2,17⟩
/-- Rotation entry 3084 in the three-prime certificates modulo 17. -/
def o17_3084 : Panels.Entry := ⟨((37,34,250),(-190,170,5),(166,187,-50)),1,4,3⟩
/-- Rotation entry 3085 in the three-prime certificates modulo 17. -/
def o17_3085 : Panels.Entry := ⟨((245,-10,-70),(-34,-238,-85),(62,-91,230)),1,4,12⟩
/-- Rotation entry 3086 in the three-prime certificates modulo 17. -/
def o17_3086 : Panels.Entry := ⟨((203,146,50),(-154,197,50),(10,70,-245)),1,4,15⟩
/-- Rotation entry 3087 in the three-prime certificates modulo 17. -/
def o17_3087 : Panels.Entry := ⟨((85,34,238),(-230,85,70),(70,238,-59)),1,6,2⟩
/-- Rotation entry 3088 in the three-prime certificates modulo 17. -/
def o17_3088 : Panels.Entry := ⟨((245,-34,62),(-10,-238,-91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 3089 in the three-prime certificates modulo 17. -/
def o17_3089 : Panels.Entry := ⟨((245,-10,-70),(-50,154,-197),(50,203,146)),1,6,12⟩
/-- Rotation entry 3090 in the three-prime certificates modulo 17. -/
def o17_3090 : Panels.Entry := ⟨((91,238,-10),(-62,34,245),(230,-85,70)),2,1,3⟩
/-- Rotation entry 3091 in the three-prime certificates modulo 17. -/
def o17_3091 : Panels.Entry := ⟨((37,250,-34),(-166,50,187),(190,-5,170)),2,2,4⟩
/-- Rotation entry 3092 in the three-prime certificates modulo 17. -/
def o17_3092 : Panels.Entry := ⟨((203,50,-146),(10,-245,-70),(154,-50,197)),2,2,11⟩
/-- Rotation entry 3093 in the three-prime certificates modulo 17. -/
def o17_3093 : Panels.Entry := ⟨((139,190,98),(-202,155,-14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 3094 in the three-prime certificates modulo 17. -/
def o17_3094 : Panels.Entry := ⟨((187,170,34),(-166,190,-37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 3095 in the three-prime certificates modulo 17. -/
def o17_3095 : Panels.Entry := ⟨((235,14,-98),(-70,-155,-190),(-70,202,-139)),3,5,11⟩
/-- Rotation entry 3096 in the three-prime certificates modulo 17. -/
def o17_3096 : Panels.Entry := ⟨((245,70,10),(34,-85,-238),(-62,230,-91)),4,2,10⟩
/-- Rotation entry 3097 in the three-prime certificates modulo 17. -/
def o17_3097 : Panels.Entry := ⟨((85,-70,230),(-238,10,91),(34,245,62)),4,2,18⟩
/-- Rotation entry 3098 in the three-prime certificates modulo 17. -/
def o17_3098 : Panels.Entry := ⟨((91,230,62),(-10,70,-245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 3099 in the three-prime certificates modulo 17. -/
def o17_3099 : Panels.Entry := ⟨((245,-50,-50),(10,-154,203),(70,197,146)),4,5,8⟩
/-- Rotation entry 3100 in the three-prime certificates modulo 17. -/
def o17_3100 : Panels.Entry := ⟨((-5,230,110),(-50,107,-226),(250,26,-43)),4,6,7⟩
/-- Rotation entry 3101 in the three-prime certificates modulo 17. -/
def o17_3101 : Panels.Entry := ⟨((155,-14,202),(-190,-98,139),(-70,235,70)),4,6,10⟩
/-- Rotation entry 3102 in the three-prime certificates modulo 17. -/
def o17_3102 : Panels.Entry := ⟨((235,14,98),(70,-202,-139),(-70,-155,190)),4,6,12⟩
/-- Rotation entry 3103 in the three-prime certificates modulo 17. -/
def o17_3103 : Panels.Entry := ⟨((153,0,204),(204,0,-153),(0,255,0)),0,2,0⟩
/-- Rotation entry 3104 in the three-prime certificates modulo 17. -/
def o17_3104 : Panels.Entry := ⟨((255,0,0),(0,-204,153),(0,153,204)),0,5,0⟩
/-- Rotation entry 3105 in the three-prime certificates modulo 17. -/
def o17_3105 : Panels.Entry := ⟨((135,-120,180),(-180,-180,15),(-120,135,180)),0,0,12⟩
/-- Rotation entry 3106 in the three-prime certificates modulo 17. -/
def o17_3106 : Panels.Entry := ⟨((255,0,0),(0,120,-225),(0,225,120)),0,0,17⟩
/-- Rotation entry 3107 in the three-prime certificates modulo 17. -/
def o17_3107 : Panels.Entry := ⟨((245,-70,-10),(-10,-70,245),(70,235,70)),1,0,15⟩
/-- Rotation entry 3108 in the three-prime certificates modulo 17. -/
def o17_3108 : Panels.Entry := ⟨((245,-10,70),(-70,-70,235),(-10,245,70)),2,0,11⟩
/-- Rotation entry 3109 in the three-prime certificates modulo 17. -/
def o17_3109 : Panels.Entry := ⟨((-85,230,70),(170,110,-155),(170,5,190)),2,0,18⟩
/-- Rotation entry 3110 in the three-prime certificates modulo 17. -/
def o17_3110 : Panels.Entry := ⟨((245,-50,50),(-50,5,250),(50,250,5)),3,0,7⟩
/-- Rotation entry 3111 in the three-prime certificates modulo 17. -/
def o17_3111 : Panels.Entry := ⟨((85,170,-170),(-230,110,-5),(70,155,190)),3,0,11⟩
/-- Rotation entry 3112 in the three-prime certificates modulo 17. -/
def o17_3112 : Panels.Entry := ⟨((5,250,50),(50,-50,245),(250,5,-50)),3,0,13⟩
/-- Rotation entry 3113 in the three-prime certificates modulo 17. -/
def o17_3113 : Panels.Entry := ⟨((245,10,-70),(-10,-245,-70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 3114 in the three-prime certificates modulo 17. -/
def o17_3114 : Panels.Entry := ⟨((85,230,70),(-170,5,190),(-170,110,-155)),3,0,18⟩
/-- Rotation entry 3115 in the three-prime certificates modulo 17. -/
def o17_3115 : Panels.Entry := ⟨((-5,230,110),(-190,70,-155),(-170,-85,170)),4,0,7⟩
/-- Rotation entry 3116 in the three-prime certificates modulo 17. -/
def o17_3116 : Panels.Entry := ⟨((5,-50,250),(-250,-50,-5),(-50,245,50)),4,0,16⟩
/-- Rotation entry 3117 in the three-prime certificates modulo 17. -/
def o17_3117 : Panels.Entry := ⟨((231,108,0),(108,-231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 3118 in the three-prime certificates modulo 17. -/
def o17_3118 : Panels.Entry := ⟨((-15,180,180),(-252,-36,15),(36,-177,180)),0,1,8⟩
/-- Rotation entry 3119 in the three-prime certificates modulo 17. -/
def o17_3119 : Panels.Entry := ⟨((135,180,120),(12,135,-216),(-216,120,63)),0,3,16⟩
/-- Rotation entry 3120 in the three-prime certificates modulo 17. -/
def o17_3120 : Panels.Entry := ⟨((-39,252,0),(-252,-39,0),(0,0,255)),0,4,4⟩
/-- Rotation entry 3121 in the three-prime certificates modulo 17. -/
def o17_3121 : Panels.Entry := ⟨((177,-36,180),(-180,15,180),(-36,-252,-15)),0,4,16⟩
/-- Rotation entry 3122 in the three-prime certificates modulo 17. -/
def o17_3122 : Panels.Entry := ⟨((135,-12,216),(-120,-216,63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 3123 in the three-prime certificates modulo 17. -/
def o17_3123 : Panels.Entry := ⟨((187,166,-50),(-34,-37,-250),(170,-190,5)),1,1,18⟩
/-- Rotation entry 3124 in the three-prime certificates modulo 17. -/
def o17_3124 : Panels.Entry := ⟨((229,22,110),(110,5,-230),(-22,254,-5)),2,1,15⟩
/-- Rotation entry 3125 in the three-prime certificates modulo 17. -/
def o17_3125 : Panels.Entry := ⟨((133,70,206),(190,-155,-70),(-106,-190,133)),2,3,8⟩
/-- Rotation entry 3126 in the three-prime certificates modulo 17. -/
def o17_3126 : Panels.Entry := ⟨((235,70,-70),(14,-202,-155),(98,-139,190)),2,4,7⟩
/-- Rotation entry 3127 in the three-prime certificates modulo 17. -/
def o17_3127 : Panels.Entry := ⟨((5,50,250),(110,-226,43),(230,107,-26)),2,6,10⟩
/-- Rotation entry 3128 in the three-prime certificates modulo 17. -/
def o17_3128 : Panels.Entry := ⟨((-5,22,254),(-230,-110,5),(-110,229,-22)),2,6,14⟩
/-- Rotation entry 3129 in the three-prime certificates modulo 17. -/
def o17_3129 : Panels.Entry := ⟨((-5,170,190),(-226,85,-82),(-118,-170,149)),3,3,2⟩
/-- Rotation entry 3130 in the three-prime certificates modulo 17. -/
def o17_3130 : Panels.Entry := ⟨((139,98,190),(-70,235,-70),(-202,-14,155)),3,4,9⟩
/-- Rotation entry 3131 in the three-prime certificates modulo 17. -/
def o17_3131 : Panels.Entry := ⟨((-37,34,250),(-190,-170,-5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 3132 in the three-prime certificates modulo 17. -/
def o17_3132 : Panels.Entry := ⟨((203,154,10),(-146,197,-70),(-50,50,245)),4,1,14⟩
/-- Rotation entry 3133 in the three-prime certificates modulo 17. -/
def o17_3133 : Panels.Entry := ⟨((59,70,238),(-238,85,34),(-70,-230,85)),4,3,1⟩
/-- Rotation entry 3134 in the three-prime certificates modulo 17. -/
def o17_3134 : Panels.Entry := ⟨((181,170,-58),(110,-170,-155),(-142,85,-194)),4,3,3⟩
/-- Rotation entry 3135 in the three-prime certificates modulo 17. -/
def o17_3135 : Panels.Entry := ⟨((245,34,-62),(-70,85,-230),(-10,238,91)),4,6,2⟩
/-- Rotation entry 3136 in the three-prime certificates modulo 17. -/
def o17_3136 : Panels.Entry := ⟨((245,10,70),(50,-203,-146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 3137 in the three-prime certificates modulo 17. -/
def o17_3137 : Panels.Entry := ⟨((135,180,-120),(-180,15,-180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 3138 in the three-prime certificates modulo 17. -/
def o17_3138 : Panels.Entry := ⟨((135,180,120),(180,-15,-180),(120,-180,135)),0,0,16⟩
/-- Rotation entry 3139 in the three-prime certificates modulo 17. -/
def o17_3139 : Panels.Entry := ⟨((225,0,120),(96,153,-180),(-72,204,135)),0,1,2⟩
/-- Rotation entry 3140 in the three-prime certificates modulo 17. -/
def o17_3140 : Panels.Entry := ⟨((-63,216,-120),(-216,12,135),(120,135,180)),0,1,13⟩
/-- Rotation entry 3141 in the three-prime certificates modulo 17. -/
def o17_3141 : Panels.Entry := ⟨((43,226,-110),(250,-50,-5),(26,107,230)),1,4,9⟩
/-- Rotation entry 3142 in the three-prime certificates modulo 17. -/
def o17_3142 : Panels.Entry := ⟨((-187,34,170),(-34,238,-85),(170,85,170)),3,1,0⟩
/-- Rotation entry 3143 in the three-prime certificates modulo 17. -/
def o17_3143 : Panels.Entry := ⟨((-15,180,180),(180,135,-120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 3144 in the three-prime certificates modulo 17. -/
def o17_3144 : Panels.Entry := ⟨((245,70,-10),(-70,235,-70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 3145 in the three-prime certificates modulo 17. -/
def o17_3145 : Panels.Entry := ⟨((-85,-170,170),(170,-170,-85),(170,85,170)),3,0,0⟩
/-- Rotation entry 3146 in the three-prime certificates modulo 17. -/
def o17_3146 : Panels.Entry := ⟨((-15,180,-180),(-180,120,135),(180,135,120)),0,0,7⟩
/-- Rotation entry 3147 in the three-prime certificates modulo 17. -/
def o17_3147 : Panels.Entry := ⟨((187,34,-170),(-110,-170,-155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 3148 in the three-prime certificates modulo 17. -/
def o17_3148 : Panels.Entry := ⟨((43,226,-110),(26,107,230),(250,-50,-5)),1,4,9⟩
/-- Rotation entry 3149 in the three-prime certificates modulo 17. -/
def o17_3149 : Panels.Entry := ⟨((225,0,120),(-96,153,180),(72,204,-135)),0,4,2⟩
/-- Rotation entry 3150 in the three-prime certificates modulo 17. -/
def o17_3150 : Panels.Entry := ⟨((-153,204,0),(0,0,255),(204,153,0)),0,4,0⟩
/-- Rotation entry 3151 in the three-prime certificates modulo 17. -/
def o17_3151 : Panels.Entry := ⟨((-85,170,170),(-194,58,-155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 3152 in the three-prime certificates modulo 17. -/
def o17_3152 : Panels.Entry := ⟨((85,-170,170),(-70,-190,-155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 3153 in the three-prime certificates modulo 17. -/
def o17_3153 : Panels.Entry := ⟨((85,170,-170),(-34,-170,-187),(238,-85,34)),3,2,0⟩
/-- Rotation entry 3154 in the three-prime certificates modulo 17. -/
def o17_3154 : Panels.Entry := ⟨((225,120,0),(-120,225,0),(0,0,255)),0,0,1⟩
/-- Rotation entry 3155 in the three-prime certificates modulo 17. -/
def o17_3155 : Panels.Entry := ⟨((135,-180,-120),(-120,-180,135),(180,15,180)),0,0,9⟩
/-- Rotation entry 3156 in the three-prime certificates modulo 17. -/
def o17_3156 : Panels.Entry := ⟨((-5,250,50),(-50,-50,245),(250,-5,50)),2,0,12⟩
/-- Rotation entry 3157 in the three-prime certificates modulo 17. -/
def o17_3157 : Panels.Entry := ⟨((85,170,170),(70,155,-190),(230,-110,-5)),4,0,12⟩
/-- Rotation entry 3158 in the three-prime certificates modulo 17. -/
def o17_3158 : Panels.Entry := ⟨((225,0,-120),(-96,-153,-180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 3159 in the three-prime certificates modulo 17. -/
def o17_3159 : Panels.Entry := ⟨((135,-120,-180),(-12,-216,135),(216,63,120)),0,1,11⟩
/-- Rotation entry 3160 in the three-prime certificates modulo 17. -/
def o17_3160 : Panels.Entry := ⟨((153,-204,0),(-96,-72,-225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 3161 in the three-prime certificates modulo 17. -/
def o17_3161 : Panels.Entry := ⟨((139,202,70),(-98,-14,235),(190,-155,70)),1,1,7⟩
/-- Rotation entry 3162 in the three-prime certificates modulo 17. -/
def o17_3162 : Panels.Entry := ⟨((197,50,-154),(-146,-50,-203),(70,-245,10)),1,2,8⟩
/-- Rotation entry 3163 in the three-prime certificates modulo 17. -/
def o17_3163 : Panels.Entry := ⟨((85,-230,70),(34,-62,-245),(238,91,10)),1,4,17⟩
/-- Rotation entry 3164 in the three-prime certificates modulo 17. -/
def o17_3164 : Panels.Entry := ⟨((155,110,170),(-170,187,34),(110,134,-187)),1,6,4⟩
/-- Rotation entry 3165 in the three-prime certificates modulo 17. -/
def o17_3165 : Panels.Entry := ⟨((155,170,-110),(-194,85,-142),(58,-170,-181)),2,2,2⟩
/-- Rotation entry 3166 in the three-prime certificates modulo 17. -/
def o17_3166 : Panels.Entry := ⟨((149,-190,82),(118,-5,-226),(170,170,85)),2,2,8⟩
/-- Rotation entry 3167 in the three-prime certificates modulo 17. -/
def o17_3167 : Panels.Entry := ⟨((203,-10,154),(-146,70,197),(50,245,-50)),2,2,10⟩
/-- Rotation entry 3168 in the three-prime certificates modulo 17. -/
def o17_3168 : Panels.Entry := ⟨((245,-70,10),(-34,-85,238),(-62,-230,-91)),2,2,16⟩
/-- Rotation entry 3169 in the three-prime certificates modulo 17. -/
def o17_3169 : Panels.Entry := ⟨((181,-170,-58),(110,170,-155),(142,85,194)),2,3,3⟩
/-- Rotation entry 3170 in the three-prime certificates modulo 17. -/
def o17_3170 : Panels.Entry := ⟨((133,70,206),(-190,155,70),(-106,-190,133)),2,3,8⟩
/-- Rotation entry 3171 in the three-prime certificates modulo 17. -/
def o17_3171 : Panels.Entry := ⟨((85,-170,170),(-82,-190,-149),(226,-5,-118)),2,3,14⟩
/-- Rotation entry 3172 in the three-prime certificates modulo 17. -/
def o17_3172 : Panels.Entry := ⟨((235,-70,70),(-98,-139,190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 3173 in the three-prime certificates modulo 17. -/
def o17_3173 : Panels.Entry := ⟨((187,-34,-170),(-50,-250,-5),(166,-37,190)),3,1,7⟩
/-- Rotation entry 3174 in the three-prime certificates modulo 17. -/
def o17_3174 : Panels.Entry := ⟨((181,-58,-170),(-142,-194,-85),(110,-155,170)),3,4,4⟩
/-- Rotation entry 3175 in the three-prime certificates modulo 17. -/
def o17_3175 : Panels.Entry := ⟨((149,190,82),(-118,-5,226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 3176 in the three-prime certificates modulo 17. -/
def o17_3176 : Panels.Entry := ⟨((203,10,154),(50,-245,-50),(-146,-70,197)),4,2,16⟩
/-- Rotation entry 3177 in the three-prime certificates modulo 17. -/
def o17_3177 : Panels.Entry := ⟨((197,70,-146),(-50,245,50),(154,-10,203)),4,3,16⟩
/-- Rotation entry 3178 in the three-prime certificates modulo 17. -/
def o17_3178 : Panels.Entry := ⟨((155,-170,-110),(-110,-187,134),(170,34,187)),4,5,2⟩
/-- Rotation entry 3179 in the three-prime certificates modulo 17. -/
def o17_3179 : Panels.Entry := ⟨((-5,110,230),(50,226,-107),(250,-43,26)),4,5,6⟩
/-- Rotation entry 3180 in the three-prime certificates modulo 17. -/
def o17_3180 : Panels.Entry := ⟨((245,10,70),(-50,-154,197),(-50,203,146)),4,6,13⟩
/-- Rotation entry 3181 in the three-prime certificates modulo 17. -/
def o17_3181 : Panels.Entry := ⟨((155,110,-170),(-190,5,-170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 3182 in the three-prime certificates modulo 17. -/
def o17_3182 : Panels.Entry := ⟨((235,70,-70),(70,-245,-10),(-70,-10,-245)),2,0,7⟩
/-- Rotation entry 3183 in the three-prime certificates modulo 17. -/
def o17_3183 : Panels.Entry := ⟨((5,190,-170),(110,-155,-170),(230,70,85)),4,0,4⟩
/-- Rotation entry 3184 in the three-prime certificates modulo 17. -/
def o17_3184 : Panels.Entry := ⟨((155,-70,190),(14,-235,-98),(-202,-70,139)),2,2,13⟩
/-- Rotation entry 3185 in the three-prime certificates modulo 17. -/
def o17_3185 : Panels.Entry := ⟨((85,194,-142),(-170,-58,-181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 3186 in the three-prime certificates modulo 17. -/
def o17_3186 : Panels.Entry := ⟨((135,120,-180),(-120,-135,-180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 3187 in the three-prime certificates modulo 17. -/
def o17_3187 : Panels.Entry := ⟨((107,-226,-50),(26,-43,250),(230,110,-5)),2,4,14⟩
/-- Rotation entry 3188 in the three-prime certificates modulo 17. -/
def o17_3188 : Panels.Entry := ⟨((255,0,0),(0,-39,252),(0,252,39)),0,6,18⟩
/-- Rotation entry 3189 in the three-prime certificates modulo 17. -/
def o17_3189 : Panels.Entry := ⟨((225,0,-120),(0,255,0),(-120,0,-225)),0,0,3⟩
/-- Rotation entry 3190 in the three-prime certificates modulo 17. -/
def o17_3190 : Panels.Entry := ⟨((155,-70,-190),(110,230,5),(170,-85,170)),1,0,14⟩
/-- Rotation entry 3191 in the three-prime certificates modulo 17. -/
def o17_3191 : Panels.Entry := ⟨((85,-194,142),(-170,-155,-110),(170,-58,-181)),1,6,18⟩
/-- Rotation entry 3192 in the three-prime certificates modulo 17. -/
def o17_3192 : Panels.Entry := ⟨((91,-230,62),(10,70,245),(238,85,-34)),2,3,16⟩
/-- Rotation entry 3193 in the three-prime certificates modulo 17. -/
def o17_3193 : Panels.Entry := ⟨((235,98,-14),(-70,190,155),(70,-139,202)),3,6,16⟩
/-- Rotation entry 3194 in the three-prime certificates modulo 17. -/
def o17_3194 : Panels.Entry := ⟨((139,-98,-190),(-202,14,-155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 3195 in the three-prime certificates modulo 17. -/
def o17_3195 : Panels.Entry := ⟨((-5,-110,230),(-170,-170,-85),(190,-155,-70)),2,0,8⟩
/-- Rotation entry 3196 in the three-prime certificates modulo 17. -/
def o17_3196 : Panels.Entry := ⟨((85,-230,-70),(-34,62,-245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 3197 in the three-prime certificates modulo 17. -/
def o17_3197 : Panels.Entry := ⟨((187,-34,170),(166,-37,-190),(50,250,-5)),4,1,8⟩
/-- Rotation entry 3198 in the three-prime certificates modulo 17. -/
def o17_3198 : Panels.Entry := ⟨((231,0,108),(0,255,0),(-108,0,231)),0,2,3⟩
/-- Rotation entry 3199 in the three-prime certificates modulo 17. -/
def o17_3199 : Panels.Entry := ⟨((245,62,34),(70,-230,-85),(10,91,-238)),2,6,4⟩
/-- Rotation entry 3200 in the three-prime certificates modulo 17. -/
def o17_3200 : Panels.Entry := ⟨((5,190,170),(-226,82,-85),(118,149,-170)),3,1,4⟩
/-- Rotation entry 3201 in the three-prime certificates modulo 17. -/
def o17_3201 : Panels.Entry := ⟨((85,-238,-34),(-170,-34,-187),(170,85,-170)),4,5,0⟩
/-- Rotation entry 3202 in the three-prime certificates modulo 17. -/
def o17_3202 : Panels.Entry := ⟨((85,-170,-170),(-70,155,-190),(230,110,5)),1,0,13⟩
/-- Rotation entry 3203 in the three-prime certificates modulo 17. -/
def o17_3203 : Panels.Entry := ⟨((135,-120,-180),(-204,0,-153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 3204 in the three-prime certificates modulo 17. -/
def o17_3204 : Panels.Entry := ⟨((245,34,62),(10,-238,91),(-70,85,230)),3,5,3⟩
/-- Rotation entry 3205 in the three-prime certificates modulo 17. -/
def o17_3205 : Panels.Entry := ⟨((245,70,10),(70,-235,-70),(10,-70,245)),4,0,10⟩
/-- Rotation entry 3206 in the three-prime certificates modulo 17. -/
def o17_3206 : Panels.Entry := ⟨((255,0,0),(0,252,39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 3207 in the three-prime certificates modulo 17. -/
def o17_3207 : Panels.Entry := ⟨((225,120,0),(72,-135,-204),(96,-180,153)),0,2,1⟩
/-- Rotation entry 3208 in the three-prime certificates modulo 17. -/
def o17_3208 : Panels.Entry := ⟨((15,180,-180),(36,-180,-177),(252,15,36)),0,2,6⟩
/-- Rotation entry 3209 in the three-prime certificates modulo 17. -/
def o17_3209 : Panels.Entry := ⟨((-63,120,216),(-120,180,-135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 3210 in the three-prime certificates modulo 17. -/
def o17_3210 : Panels.Entry := ⟨((177,-36,180),(-36,-252,-15),(-180,15,180)),0,4,16⟩
/-- Rotation entry 3211 in the three-prime certificates modulo 17. -/
def o17_3211 : Panels.Entry := ⟨((197,146,-70),(-154,203,-10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 3212 in the three-prime certificates modulo 17. -/
def o17_3212 : Panels.Entry := ⟨((197,-70,146),(-154,-10,203),(50,245,50)),1,2,9⟩
/-- Rotation entry 3213 in the three-prime certificates modulo 17. -/
def o17_3213 : Panels.Entry := ⟨((235,70,70),(-98,139,190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 3214 in the three-prime certificates modulo 17. -/
def o17_3214 : Panels.Entry := ⟨((5,170,190),(-226,-85,82),(-118,170,-149)),2,2,3⟩
/-- Rotation entry 3215 in the three-prime certificates modulo 17. -/
def o17_3215 : Panels.Entry := ⟨((203,-146,50),(-10,70,245),(154,197,-50)),3,1,9⟩
/-- Rotation entry 3216 in the three-prime certificates modulo 17. -/
def o17_3216 : Panels.Entry := ⟨((155,-110,-170),(-58,181,-170),(194,142,85)),4,1,1⟩
/-- Rotation entry 3217 in the three-prime certificates modulo 17. -/
def o17_3217 : Panels.Entry := ⟨((-85,170,-170),(82,-149,-190),(226,118,5)),2,1,9⟩
/-- Rotation entry 3218 in the three-prime certificates modulo 17. -/
def o17_3218 : Panels.Entry := ⟨((177,36,-180),(-180,-15,-180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 3219 in the three-prime certificates modulo 17. -/
def o17_3219 : Panels.Entry := ⟨((153,0,-204),(0,-255,0),(-204,0,-153)),0,3,0⟩
/-- Rotation entry 3220 in the three-prime certificates modulo 17. -/
def o17_3220 : Panels.Entry := ⟨((-149,170,-118),(82,-85,-226),(190,170,5)),4,3,2⟩
/-- Rotation entry 3221 in the three-prime certificates modulo 17. -/
def o17_3221 : Panels.Entry := ⟨((-107,230,26),(50,-5,250),(226,110,-43)),4,3,8⟩
/-- Rotation entry 3222 in the three-prime certificates modulo 17. -/
def o17_3222 : Panels.Entry := ⟨((-85,170,-170),(-34,170,187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 3223 in the three-prime certificates modulo 17. -/
def o17_3223 : Panels.Entry := ⟨((155,170,110),(70,85,-230),(190,-170,-5)),1,0,3⟩
/-- Rotation entry 3224 in the three-prime certificates modulo 17. -/
def o17_3224 : Panels.Entry := ⟨((177,-36,-180),(-36,-252,15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 3225 in the three-prime certificates modulo 17. -/
def o17_3225 : Panels.Entry := ⟨((225,96,72),(-120,180,135),(0,153,-204)),0,6,15⟩
/-- Rotation entry 3226 in the three-prime certificates modulo 17. -/
def o17_3226 : Panels.Entry := ⟨((133,-206,70),(190,70,-155),(106,133,190)),1,1,6⟩
/-- Rotation entry 3227 in the three-prime certificates modulo 17. -/
def o17_3227 : Panels.Entry := ⟨((107,226,50),(-26,-43,250),(230,-110,5)),3,1,11⟩
/-- Rotation entry 3228 in the three-prime certificates modulo 17. -/
def o17_3228 : Panels.Entry := ⟨((245,10,-70),(34,-238,85),(62,91,230)),3,1,14⟩
/-- Rotation entry 3229 in the three-prime certificates modulo 17. -/
def o17_3229 : Panels.Entry := ⟨((181,-142,110),(-58,-194,-155),(-170,-85,170)),4,1,11⟩
/-- Rotation entry 3230 in the three-prime certificates modulo 17. -/
def o17_3230 : Panels.Entry := ⟨((-139,70,202),(-98,-235,14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 3231 in the three-prime certificates modulo 17. -/
def o17_3231 : Panels.Entry := ⟨((-85,170,170),(-238,-85,-34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 3232 in the three-prime certificates modulo 17. -/
def o17_3232 : Panels.Entry := ⟨((-135,120,180),(72,225,-96),(204,0,153)),0,3,11⟩
/-- Rotation entry 3233 in the three-prime certificates modulo 17. -/
def o17_3233 : Panels.Entry := ⟨((5,-250,50),(-110,43,226),(230,26,107)),1,6,11⟩
/-- Rotation entry 3234 in the three-prime certificates modulo 17. -/
def o17_3234 : Panels.Entry := ⟨((37,-190,166),(34,170,187),(250,5,-50)),3,2,13⟩
/-- Rotation entry 3235 in the three-prime certificates modulo 17. -/
def o17_3235 : Panels.Entry := ⟨((5,-170,190),(-118,-170,-149),(226,-85,-82)),4,2,3⟩
/-- Rotation entry 3236 in the three-prime certificates modulo 17. -/
def o17_3236 : Panels.Entry := ⟨((255,0,0),(0,153,204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 3237 in the three-prime certificates modulo 17. -/
def o17_3237 : Panels.Entry := ⟨((187,-170,34),(-170,-170,85),(34,85,238)),1,3,0⟩
/-- Rotation entry 3238 in the three-prime certificates modulo 17. -/
def o17_3238 : Panels.Entry := ⟨((255,0,0),(0,225,120),(0,120,-225)),0,0,17⟩
/-- Rotation entry 3239 in the three-prime certificates modulo 17. -/
def o17_3239 : Panels.Entry := ⟨((235,70,70),(-70,245,-10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 3240 in the three-prime certificates modulo 17. -/
def o17_3240 : Panels.Entry := ⟨((5,-250,-50),(-50,-50,245),(250,-5,50)),2,0,12⟩
/-- Rotation entry 3241 in the three-prime certificates modulo 17. -/
def o17_3241 : Panels.Entry := ⟨((5,-170,-190),(-110,170,-155),(230,85,-70)),3,0,2⟩
/-- Rotation entry 3242 in the three-prime certificates modulo 17. -/
def o17_3242 : Panels.Entry := ⟨((135,-180,-120),(-216,-120,-63),(-12,135,-216)),0,2,9⟩
/-- Rotation entry 3243 in the three-prime certificates modulo 17. -/
def o17_3243 : Panels.Entry := ⟨((63,-120,-216),(-120,180,-135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 3244 in the three-prime certificates modulo 17. -/
def o17_3244 : Panels.Entry := ⟨((153,0,-204),(-96,225,-72),(-180,-120,-135)),0,3,6⟩
/-- Rotation entry 3245 in the three-prime certificates modulo 17. -/
def o17_3245 : Panels.Entry := ⟨((135,-216,-12),(-120,-63,-216),(180,120,-135)),0,6,5⟩
/-- Rotation entry 3246 in the three-prime certificates modulo 17. -/
def o17_3246 : Panels.Entry := ⟨((59,-70,-238),(-238,-85,-34),(70,-230,85)),1,2,4⟩
/-- Rotation entry 3247 in the three-prime certificates modulo 17. -/
def o17_3247 : Panels.Entry := ⟨((229,-110,22),(-22,5,254),(-110,-230,-5)),1,2,14⟩
/-- Rotation entry 3248 in the three-prime certificates modulo 17. -/
def o17_3248 : Panels.Entry := ⟨((5,50,-250),(-190,-166,-37),(170,-187,-34)),1,6,9⟩
/-- Rotation entry 3249 in the three-prime certificates modulo 17. -/
def o17_3249 : Panels.Entry := ⟨((43,-26,-250),(-110,-230,5),(226,-107,50)),2,1,13⟩
/-- Rotation entry 3250 in the three-prime certificates modulo 17. -/
def o17_3250 : Panels.Entry := ⟨((155,-190,70),(-202,-139,70),(-14,-98,-235)),2,4,15⟩
/-- Rotation entry 3251 in the three-prime certificates modulo 17. -/
def o17_3251 : Panels.Entry := ⟨((197,-50,-154),(-146,50,-203),(-70,-245,-10)),3,2,6⟩
/-- Rotation entry 3252 in the three-prime certificates modulo 17. -/
def o17_3252 : Panels.Entry := ⟨((149,190,-82),(-118,-5,-226),(170,-170,-85)),3,3,5⟩
/-- Rotation entry 3253 in the three-prime certificates modulo 17. -/
def o17_3253 : Panels.Entry := ⟨((181,110,142),(-58,-155,194),(170,-170,-85)),3,3,10⟩
/-- Rotation entry 3254 in the three-prime certificates modulo 17. -/
def o17_3254 : Panels.Entry := ⟨((85,-238,34),(-70,10,245),(230,91,62)),3,6,6⟩
/-- Rotation entry 3255 in the three-prime certificates modulo 17. -/
def o17_3255 : Panels.Entry := ⟨((133,-106,-190),(-206,-133,-70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 3256 in the three-prime certificates modulo 17. -/
def o17_3256 : Panels.Entry := ⟨((5,-230,-110),(-50,107,-226),(250,26,-43)),4,6,7⟩
/-- Rotation entry 3257 in the three-prime certificates modulo 17. -/
def o17_3257 : Panels.Entry := ⟨((-5,50,-250),(-170,-187,-34),(190,-166,-37)),4,6,16⟩
/-- Rotation entry 3258 in the three-prime certificates modulo 17. -/
def o17_3258 : Panels.Entry := ⟨((85,-34,-238),(-170,170,-85),(-170,-187,-34)),4,6,0⟩
/-- Rotation entry 3259 in the three-prime certificates modulo 17. -/
def o17_3259 : Panels.Entry := ⟨((225,-72,96),(0,204,153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 3260 in the three-prime certificates modulo 17. -/
def o17_3260 : Panels.Entry := ⟨((187,170,34),(-134,110,187),(110,-155,170)),3,3,4⟩
/-- Rotation entry 3261 in the three-prime certificates modulo 17. -/
def o17_3261 : Panels.Entry := ⟨((5,-110,-230),(22,-229,110),(254,22,-5)),4,1,6⟩
/-- Rotation entry 3262 in the three-prime certificates modulo 17. -/
def o17_3262 : Panels.Entry := ⟨((153,204,0),(96,-72,-225),(180,-135,120)),0,1,5⟩
/-- Rotation entry 3263 in the three-prime certificates modulo 17. -/
def o17_3263 : Panels.Entry := ⟨((153,0,204),(-180,-120,135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 3264 in the three-prime certificates modulo 17. -/
def o17_3264 : Panels.Entry := ⟨((-15,-180,180),(36,177,180),(252,-36,-15)),0,4,6⟩
/-- Rotation entry 3265 in the three-prime certificates modulo 17. -/
def o17_3265 : Panels.Entry := ⟨((135,12,-216),(-180,-135,-120),(-120,216,-63)),0,6,7⟩
/-- Rotation entry 3266 in the three-prime certificates modulo 17. -/
def o17_3266 : Panels.Entry := ⟨((155,70,190),(170,85,-170),(110,-230,-5)),4,0,11⟩
/-- Rotation entry 3267 in the three-prime certificates modulo 17. -/
def o17_3267 : Panels.Entry := ⟨((153,-96,-180),(0,225,-120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 3268 in the three-prime certificates modulo 17. -/
def o17_3268 : Panels.Entry := ⟨((155,170,-110),(170,-34,187),(110,-187,-134)),2,6,2⟩
/-- Rotation entry 3269 in the three-prime certificates modulo 17. -/
def o17_3269 : Panels.Entry := ⟨((85,-170,170),(-170,85,170),(-170,-170,-85)),2,0,0⟩
/-- Rotation entry 3270 in the three-prime certificates modulo 17. -/
def o17_3270 : Panels.Entry := ⟨((85,-170,-170),(194,155,-58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 3271 in the three-prime certificates modulo 17. -/
def o17_3271 : Panels.Entry := ⟨((85,-70,230),(-238,10,91),(-34,-245,-62)),4,2,18⟩
/-- Rotation entry 3272 in the three-prime certificates modulo 17. -/
def o17_3272 : Panels.Entry := ⟨((-85,-170,-170),(-170,-85,170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 3273 in the three-prime certificates modulo 17. -/
def o17_3273 : Panels.Entry := ⟨((85,-170,-170),(-34,170,-187),(-238,-85,-34)),1,2,0⟩
/-- Rotation entry 3274 in the three-prime certificates modulo 17. -/
def o17_3274 : Panels.Entry := ⟨((-15,-180,-180),(-252,36,-15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 3275 in the three-prime certificates modulo 17. -/
def o17_3275 : Panels.Entry := ⟨((-91,-238,-10),(62,-34,245),(230,-85,-70)),1,1,2⟩
/-- Rotation entry 3276 in the three-prime certificates modulo 17. -/
def o17_3276 : Panels.Entry := ⟨((5,-226,118),(190,82,149),(170,-85,-170)),2,6,13⟩
/-- Rotation entry 3277 in the three-prime certificates modulo 17. -/
def o17_3277 : Panels.Entry := ⟨((153,204,0),(180,-135,120),(96,-72,-225)),0,1,5⟩
/-- Rotation entry 3278 in the three-prime certificates modulo 17. -/
def o17_3278 : Panels.Entry := ⟨((63,-216,-120),(216,-12,135),(120,135,-180)),0,1,14⟩
/-- Rotation entry 3279 in the three-prime certificates modulo 17. -/
def o17_3279 : Panels.Entry := ⟨((-5,-110,-230),(-254,22,-5),(22,229,-110)),1,4,7⟩
/-- Rotation entry 3280 in the three-prime certificates modulo 17. -/
def o17_3280 : Panels.Entry := ⟨((245,50,50),(50,-250,5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 3281 in the three-prime certificates modulo 17. -/
def o17_3281 : Panels.Entry := ⟨((187,170,-34),(170,-170,85),(34,-85,-238)),4,2,0⟩
/-- Rotation entry 3282 in the three-prime certificates modulo 17. -/
def o17_3282 : Panels.Entry := ⟨((139,98,-190),(202,14,155),(70,-235,-70)),4,4,10⟩
/-- Rotation entry 3283 in the three-prime certificates modulo 17. -/
def o17_3283 : Panels.Entry := ⟨((107,230,26),(50,5,-250),(226,-110,43)),1,2,5⟩
/-- Rotation entry 3284 in the three-prime certificates modulo 17. -/
def o17_3284 : Panels.Entry := ⟨((-5,-230,110),(-22,110,229),(254,5,22)),2,2,5⟩
/-- Rotation entry 3285 in the three-prime certificates modulo 17. -/
def o17_3285 : Panels.Entry := ⟨((15,-180,180),(180,135,120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 3286 in the three-prime certificates modulo 17. -/
def o17_3286 : Panels.Entry := ⟨((5,-110,230),(-190,-155,-70),(170,-170,-85)),3,0,5⟩
/-- Rotation entry 3287 in the three-prime certificates modulo 17. -/
def o17_3287 : Panels.Entry := ⟨((-5,-250,-50),(-250,-5,50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 3288 in the three-prime certificates modulo 17. -/
def o17_3288 : Panels.Entry := ⟨((235,-70,-70),(14,202,-155),(-98,-139,-190)),4,1,5⟩
/-- Rotation entry 3289 in the three-prime certificates modulo 17. -/
def o17_3289 : Panels.Entry := ⟨((91,62,-230),(-238,34,-85),(10,245,70)),3,4,14⟩
/-- Rotation entry 3290 in the three-prime certificates modulo 17. -/
def o17_3290 : Panels.Entry := ⟨((187,-170,-34),(170,170,85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 3291 in the three-prime certificates modulo 17. -/
def o17_3291 : Panels.Entry := ⟨((-85,-238,34),(-170,34,-187),(170,-85,-170)),2,6,0⟩
/-- Rotation entry 3292 in the three-prime certificates modulo 17. -/
def o17_3292 : Panels.Entry := ⟨((-135,-120,-180),(-120,-135,180),(180,-180,-15)),0,0,14⟩
/-- Rotation entry 3293 in the three-prime certificates modulo 17. -/
def o17_3293 : Panels.Entry := ⟨((5,-190,-170),(-230,70,-85),(-110,-155,170)),2,0,1⟩
/-- Rotation entry 3294 in the three-prime certificates modulo 17. -/
def o17_3294 : Panels.Entry := ⟨((155,110,-170),(-70,230,85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 3295 in the three-prime certificates modulo 17. -/
def o17_3295 : Panels.Entry := ⟨((235,-70,70),(70,245,10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 3296 in the three-prime certificates modulo 17. -/
def o17_3296 : Panels.Entry := ⟨((15,-36,-252),(180,180,-15),(180,-177,36)),0,6,12⟩
/-- Rotation entry 3297 in the three-prime certificates modulo 17. -/
def o17_3297 : Panels.Entry := ⟨((-133,-106,-190),(-70,-190,155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 3298 in the three-prime certificates modulo 17. -/
def o17_3298 : Panels.Entry := ⟨((155,-190,-70),(-14,-98,235),(202,139,70)),1,4,16⟩
/-- Rotation entry 3299 in the three-prime certificates modulo 17. -/
def o17_3299 : Panels.Entry := ⟨((-5,-190,-170),(-226,82,-85),(118,149,-170)),3,1,4⟩
/-- Rotation entry 3300 in the three-prime certificates modulo 17. -/
def o17_3300 : Panels.Entry := ⟨((229,-22,-110),(-110,5,-230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 3301 in the three-prime certificates modulo 17. -/
def o17_3301 : Panels.Entry := ⟨((85,-170,170),(238,85,-34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 3302 in the three-prime certificates modulo 17. -/
def o17_3302 : Panels.Entry := ⟨((187,166,-50),(-170,190,-5),(34,37,250)),1,1,18⟩
/-- Rotation entry 3303 in the three-prime certificates modulo 17. -/
def o17_3303 : Panels.Entry := ⟨((-5,-230,-110),(-250,26,-43),(50,107,-226)),1,6,6⟩
/-- Rotation entry 3304 in the three-prime certificates modulo 17. -/
def o17_3304 : Panels.Entry := ⟨((181,-142,-110),(170,85,170),(-58,-194,155)),3,1,12⟩
/-- Rotation entry 3305 in the three-prime certificates modulo 17. -/
def o17_3305 : Panels.Entry := ⟨((139,-202,70),(190,155,70),(98,-14,-235)),3,4,5⟩
/-- Rotation entry 3306 in the three-prime certificates modulo 17. -/
def o17_3306 : Panels.Entry := ⟨((155,202,14),(70,-70,235),(190,-139,-98)),3,6,14⟩
/-- Rotation entry 3307 in the three-prime certificates modulo 17. -/
def o17_3307 : Panels.Entry := ⟨((235,-70,-70),(98,139,190),(-14,-202,155)),4,1,5⟩
/-- Rotation entry 3308 in the three-prime certificates modulo 17. -/
def o17_3308 : Panels.Entry := ⟨((187,-166,50),(170,190,-5),(34,-37,-250)),4,4,18⟩
/-- Rotation entry 3309 in the three-prime certificates modulo 17. -/
def o17_3309 : Panels.Entry := ⟨((187,34,170),(50,-250,-5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 3310 in the three-prime certificates modulo 17. -/
def o17_3310 : Panels.Entry := ⟨((5,190,-170),(230,70,85),(110,-155,-170)),4,0,4⟩
/-- Rotation entry 3311 in the three-prime certificates modulo 17. -/
def o17_3311 : Panels.Entry := ⟨((85,-170,-170),(230,5,110),(70,190,-155)),1,0,10⟩
/-- Rotation entry 3312 in the three-prime certificates modulo 17. -/
def o17_3312 : Panels.Entry := ⟨((245,50,-50),(50,-250,-5),(50,5,250)),2,0,6⟩
/-- Rotation entry 3313 in the three-prime certificates modulo 17. -/
def o17_3313 : Panels.Entry := ⟨((135,120,180),(72,-225,96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 3314 in the three-prime certificates modulo 17. -/
def o17_3314 : Panels.Entry := ⟨((153,-180,-96),(0,-120,225),(204,135,72)),0,2,17⟩
/-- Rotation entry 3315 in the three-prime certificates modulo 17. -/
def o17_3315 : Panels.Entry := ⟨((153,96,-180),(-204,72,-135),(0,-225,-120)),0,4,17⟩
/-- Rotation entry 3316 in the three-prime certificates modulo 17. -/
def o17_3316 : Panels.Entry := ⟨((245,50,50),(-70,146,197),(10,-203,154)),1,6,5⟩
/-- Rotation entry 3317 in the three-prime certificates modulo 17. -/
def o17_3317 : Panels.Entry := ⟨((107,230,-26),(-226,110,43),(50,5,250)),2,3,6⟩
/-- Rotation entry 3318 in the three-prime certificates modulo 17. -/
def o17_3318 : Panels.Entry := ⟨((5,110,-230),(-22,-229,-110),(254,-22,-5)),2,4,8⟩
/-- Rotation entry 3319 in the three-prime certificates modulo 17. -/
def o17_3319 : Panels.Entry := ⟨((181,142,110),(-170,85,170),(-58,194,-155)),2,4,13⟩
/-- Rotation entry 3320 in the three-prime certificates modulo 17. -/
def o17_3320 : Panels.Entry := ⟨((-5,170,-190),(-230,-85,-70),(-110,170,155)),4,0,3⟩
/-- Rotation entry 3321 in the three-prime certificates modulo 17. -/
def o17_3321 : Panels.Entry := ⟨((181,58,-170),(-110,-155,-170),(142,-194,85)),1,1,1⟩
/-- Rotation entry 3322 in the three-prime certificates modulo 17. -/
def o17_3322 : Panels.Entry := ⟨((43,250,-26),(-226,50,107),(-110,-5,-230)),1,2,16⟩
/-- Rotation entry 3323 in the three-prime certificates modulo 17. -/
def o17_3323 : Panels.Entry := ⟨((5,110,-230),(-250,-43,-26),(-50,226,107)),2,6,8⟩
/-- Rotation entry 3324 in the three-prime certificates modulo 17. -/
def o17_3324 : Panels.Entry := ⟨((245,-62,-34),(-10,91,-238),(70,230,85)),3,6,1⟩
/-- Rotation entry 3325 in the three-prime certificates modulo 17. -/
def o17_3325 : Panels.Entry := ⟨((5,170,-190),(-110,-170,-155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 3326 in the three-prime certificates modulo 17. -/
def o17_3326 : Panels.Entry := ⟨((-15,36,252),(-180,177,-36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 3327 in the three-prime certificates modulo 17. -/
def o17_3327 : Panels.Entry := ⟨((5,230,110),(50,107,-226),(250,-26,43)),1,6,6⟩
/-- Rotation entry 3328 in the three-prime certificates modulo 17. -/
def o17_3328 : Panels.Entry := ⟨((-133,106,-190),(70,-190,-155),(206,133,-70)),3,1,16⟩
/-- Rotation entry 3329 in the three-prime certificates modulo 17. -/
def o17_3329 : Panels.Entry := ⟨((-15,252,-36),(180,36,177),(180,-15,-180)),0,6,16⟩
/-- Rotation entry 3330 in the three-prime certificates modulo 17. -/
def o17_3330 : Panels.Entry := ⟨((-85,70,-230),(-170,155,110),(170,190,-5)),4,0,18⟩
/-- Rotation entry 3331 in the three-prime certificates modulo 17. -/
def o17_3331 : Panels.Entry := ⟨((135,216,12),(180,-120,135),(120,-63,-216)),0,6,8⟩
/-- Rotation entry 3332 in the three-prime certificates modulo 17. -/
def o17_3332 : Panels.Entry := ⟨((139,190,-98),(70,70,235),(-202,155,14)),1,2,12⟩
/-- Rotation entry 3333 in the three-prime certificates modulo 17. -/
def o17_3333 : Panels.Entry := ⟨((85,70,-230),(-34,-238,-85),(-238,59,-70)),1,4,18⟩
/-- Rotation entry 3334 in the three-prime certificates modulo 17. -/
def o17_3334 : Panels.Entry := ⟨((-85,-34,-238),(170,-187,-34),(170,170,-85)),1,6,0⟩
/-- Rotation entry 3335 in the three-prime certificates modulo 17. -/
def o17_3335 : Panels.Entry := ⟨((-135,120,-180),(-72,-225,-96),(204,0,-153)),0,2,12⟩
/-- Rotation entry 3336 in the three-prime certificates modulo 17. -/
def o17_3336 : Panels.Entry := ⟨((149,170,-118),(82,85,226),(190,-170,-5)),1,2,3⟩
/-- Rotation entry 3337 in the three-prime certificates modulo 17. -/
def o17_3337 : Panels.Entry := ⟨((187,34,-170),(50,-250,5),(-166,-37,-190)),1,4,5⟩
/-- Rotation entry 3338 in the three-prime certificates modulo 17. -/
def o17_3338 : Panels.Entry := ⟨((197,146,70),(154,-203,-10),(50,50,-245)),2,1,12⟩
/-- Rotation entry 3339 in the three-prime certificates modulo 17. -/
def o17_3339 : Panels.Entry := ⟨((203,-154,10),(146,197,70),(50,50,-245)),2,4,12⟩
/-- Rotation entry 3340 in the three-prime certificates modulo 17. -/
def o17_3340 : Panels.Entry := ⟨((-85,170,-170),(142,181,110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 3341 in the three-prime certificates modulo 17. -/
def o17_3341 : Panels.Entry := ⟨((85,170,-170),(34,-187,-170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 3342 in the three-prime certificates modulo 17. -/
def o17_3342 : Panels.Entry := ⟨((85,170,-170),(230,-5,110),(-70,190,155)),3,0,16⟩
/-- Rotation entry 3343 in the three-prime certificates modulo 17. -/
def o17_3343 : Panels.Entry := ⟨((5,230,-110),(-170,85,170),(-190,-70,-155)),2,0,5⟩
/-- Rotation entry 3344 in the three-prime certificates modulo 17. -/
def o17_3344 : Panels.Entry := ⟨((139,-202,70),(98,-14,-235),(190,155,70)),3,4,5⟩
/-- Rotation entry 3345 in the three-prime certificates modulo 17. -/
def o17_3345 : Panels.Entry := ⟨((85,170,170),(-238,34,85),(34,-187,170)),4,4,0⟩
/-- Rotation entry 3346 in the three-prime certificates modulo 17. -/
def o17_3346 : Panels.Entry := ⟨((177,-36,-180),(36,252,-15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 3347 in the three-prime certificates modulo 17. -/
def o17_3347 : Panels.Entry := ⟨((107,-226,50),(-230,-110,-5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 3348 in the three-prime certificates modulo 17. -/
def o17_3348 : Panels.Entry := ⟨((197,-146,-70),(-50,50,-245),(-154,-203,-10)),3,4,13⟩
/-- Rotation entry 3349 in the three-prime certificates modulo 17. -/
def o17_3349 : Panels.Entry := ⟨((177,-180,36),(36,-15,-252),(-180,-180,-15)),0,2,11⟩
/-- Rotation entry 3350 in the three-prime certificates modulo 17. -/
def o17_3350 : Panels.Entry := ⟨((15,-180,180),(-252,15,36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 3351 in the three-prime certificates modulo 17. -/
def o17_3351 : Panels.Entry := ⟨((133,-206,70),(-106,-133,-190),(-190,-70,155)),1,1,6⟩
/-- Rotation entry 3352 in the three-prime certificates modulo 17. -/
def o17_3352 : Panels.Entry := ⟨((-5,-170,190),(50,-187,-166),(250,34,37)),1,5,2⟩
/-- Rotation entry 3353 in the three-prime certificates modulo 17. -/
def o17_3353 : Panels.Entry := ⟨((155,194,-58),(-110,142,181),(170,-85,170)),1,5,6⟩
/-- Rotation entry 3354 in the three-prime certificates modulo 17. -/
def o17_3354 : Panels.Entry := ⟨((235,-14,-98),(70,202,139),(70,-155,190)),1,6,13⟩
/-- Rotation entry 3355 in the three-prime certificates modulo 17. -/
def o17_3355 : Panels.Entry := ⟨((235,14,-98),(-70,202,-139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 3356 in the three-prime certificates modulo 17. -/
def o17_3356 : Panels.Entry := ⟨((85,-238,34),(230,70,-85),(70,59,238)),3,6,4⟩
/-- Rotation entry 3357 in the three-prime certificates modulo 17. -/
def o17_3357 : Panels.Entry := ⟨((-5,-250,50),(-250,-5,-50),(-50,50,245)),4,0,14⟩
/-- Rotation entry 3358 in the three-prime certificates modulo 17. -/
def o17_3358 : Panels.Entry := ⟨((153,-204,0),(96,72,-225),(-180,-135,-120)),0,4,7⟩
/-- Rotation entry 3359 in the three-prime certificates modulo 17. -/
def o17_3359 : Panels.Entry := ⟨((-5,-250,50),(-110,-43,-226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 3360 in the three-prime certificates modulo 17. -/
def o17_3360 : Panels.Entry := ⟨((135,-72,204),(120,225,0),(-180,96,153)),0,5,4⟩
/-- Rotation entry 3361 in the three-prime certificates modulo 17. -/
def o17_3361 : Panels.Entry := ⟨((225,-120,0),(96,180,153),(72,135,-204)),0,2,4⟩
/-- Rotation entry 3362 in the three-prime certificates modulo 17. -/
def o17_3362 : Panels.Entry := ⟨((-63,-120,216),(120,180,135),(216,-135,-12)),0,2,10⟩
/-- Rotation entry 3363 in the three-prime certificates modulo 17. -/
def o17_3363 : Panels.Entry := ⟨((135,-180,120),(-12,135,216),(-216,-120,63)),0,3,10⟩
/-- Rotation entry 3364 in the three-prime certificates modulo 17. -/
def o17_3364 : Panels.Entry := ⟨((133,-106,-190),(206,133,70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 3365 in the three-prime certificates modulo 17. -/
def o17_3365 : Panels.Entry := ⟨((43,-226,110),(-250,-50,-5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 3366 in the three-prime certificates modulo 17. -/
def o17_3366 : Panels.Entry := ⟨((245,-50,-50),(70,146,197),(-10,-203,154)),4,6,8⟩
/-- Rotation entry 3367 in the three-prime certificates modulo 17. -/
def o17_3367 : Panels.Entry := ⟨((155,-14,202),(-70,235,70),(-190,-98,139)),4,6,10⟩
/-- Rotation entry 3368 in the three-prime certificates modulo 17. -/
def o17_3368 : Panels.Entry := ⟨((85,-170,-170),(238,34,85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 3369 in the three-prime certificates modulo 17. -/
def o17_3369 : Panels.Entry := ⟨((-43,-110,226),(-26,230,107),(250,5,50)),4,2,14⟩
/-- Rotation entry 3370 in the three-prime certificates modulo 17. -/
def o17_3370 : Panels.Entry := ⟨((197,-146,70),(50,-50,-245),(-154,-203,10)),4,4,14⟩
/-- Rotation entry 3371 in the three-prime certificates modulo 17. -/
def o17_3371 : Panels.Entry := ⟨((135,-180,120),(180,15,-180),(-120,-180,-135)),0,0,10⟩
/-- Rotation entry 3372 in the three-prime certificates modulo 17. -/
def o17_3372 : Panels.Entry := ⟨((-153,-180,96),(0,120,225),(204,-135,72)),0,2,18⟩
/-- Rotation entry 3373 in the three-prime certificates modulo 17. -/
def o17_3373 : Panels.Entry := ⟨((91,-10,238),(230,70,-85),(62,-245,-34)),3,2,4⟩
/-- Rotation entry 3374 in the three-prime certificates modulo 17. -/
def o17_3374 : Panels.Entry := ⟨((-5,50,250),(110,226,-43),(230,-107,26)),3,6,15⟩
/-- Rotation entry 3375 in the three-prime certificates modulo 17. -/
def o17_3375 : Panels.Entry := ⟨((-85,-170,170),(-170,-85,-170),(-170,170,85)),3,0,0⟩
/-- Rotation entry 3376 in the three-prime certificates modulo 17. -/
def o17_3376 : Panels.Entry := ⟨((-135,-204,72),(-120,0,-225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 3377 in the three-prime certificates modulo 17. -/
def o17_3377 : Panels.Entry := ⟨((-255,0,0),(0,-255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 3378 in the three-prime certificates modulo 17. -/
def o17_3378 : Panels.Entry := ⟨((-153,0,-204),(204,0,-153),(0,255,0)),0,2,0⟩
/-- Rotation entry 3379 in the three-prime certificates modulo 17. -/
def o17_3379 : Panels.Entry := ⟨((-187,-34,170),(34,238,85),(-170,85,-170)),1,4,0⟩
/-- Rotation entry 3380 in the three-prime certificates modulo 17. -/
def o17_3380 : Panels.Entry := ⟨((-187,-34,-170),(170,-85,-170),(34,238,-85)),2,4,0⟩
/-- Rotation entry 3381 in the three-prime certificates modulo 17. -/
def o17_3381 : Panels.Entry := ⟨((-85,-170,-170),(238,-85,-34),(-34,-170,187)),4,3,0⟩
/-- Rotation entry 3382 in the three-prime certificates modulo 17. -/
def o17_3382 : Panels.Entry := ⟨((-155,-170,110),(70,85,230),(-190,170,-5)),2,0,2⟩
/-- Rotation entry 3383 in the three-prime certificates modulo 17. -/
def o17_3383 : Panels.Entry := ⟨((-155,70,-190),(170,-85,-170),(-110,-230,5)),2,0,13⟩
/-- Rotation entry 3384 in the three-prime certificates modulo 17. -/
def o17_3384 : Panels.Entry := ⟨((-245,50,-50),(50,250,5),(50,-5,-250)),3,0,7⟩
/-- Rotation entry 3385 in the three-prime certificates modulo 17. -/
def o17_3385 : Panels.Entry := ⟨((-155,-70,190),(110,-230,5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 3386 in the three-prime certificates modulo 17. -/
def o17_3386 : Panels.Entry := ⟨((-85,-230,-70),(170,-110,155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 3387 in the three-prime certificates modulo 17. -/
def o17_3387 : Panels.Entry := ⟨((-155,-190,-70),(170,-170,85),(110,-5,-230)),4,0,9⟩
/-- Rotation entry 3388 in the three-prime certificates modulo 17. -/
def o17_3388 : Panels.Entry := ⟨((-231,0,108),(0,255,0),(-108,0,-231)),0,3,2⟩
/-- Rotation entry 3389 in the three-prime certificates modulo 17. -/
def o17_3389 : Panels.Entry := ⟨((-63,-120,-216),(216,-135,12),(-120,-180,135)),0,3,9⟩
/-- Rotation entry 3390 in the three-prime certificates modulo 17. -/
def o17_3390 : Panels.Entry := ⟨((-225,0,120),(72,204,135),(-96,153,-180)),0,4,3⟩
/-- Rotation entry 3391 in the three-prime certificates modulo 17. -/
def o17_3391 : Panels.Entry := ⟨((-135,-204,-72),(180,-153,96),(120,0,-225)),0,5,2⟩
/-- Rotation entry 3392 in the three-prime certificates modulo 17. -/
def o17_3392 : Panels.Entry := ⟨((-15,36,-252),(180,-177,-36),(-180,-180,-15)),0,5,11⟩
/-- Rotation entry 3393 in the three-prime certificates modulo 17. -/
def o17_3393 : Panels.Entry := ⟨((-225,-72,96),(120,-135,180),(0,-204,-153)),0,6,11⟩
/-- Rotation entry 3394 in the three-prime certificates modulo 17. -/
def o17_3394 : Panels.Entry := ⟨((-255,0,0),(0,108,231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 3395 in the three-prime certificates modulo 17. -/
def o17_3395 : Panels.Entry := ⟨((-37,-166,-190),(34,187,-170),(-250,50,5)),1,1,9⟩
/-- Rotation entry 3396 in the three-prime certificates modulo 17. -/
def o17_3396 : Panels.Entry := ⟨((-229,-22,110),(110,5,230),(22,-254,-5)),1,1,16⟩
/-- Rotation entry 3397 in the three-prime certificates modulo 17. -/
def o17_3397 : Panels.Entry := ⟨((-245,70,10),(50,197,-154),(-50,-146,-203)),1,5,15⟩
/-- Rotation entry 3398 in the three-prime certificates modulo 17. -/
def o17_3398 : Panels.Entry := ⟨((-245,10,70),(50,203,146),(50,-154,197)),1,6,12⟩
/-- Rotation entry 3399 in the three-prime certificates modulo 17. -/
def o17_3399 : Panels.Entry := ⟨((5,-118,-226),(170,170,-85),(-190,149,-82)),1,6,16⟩
/-- Rotation entry 3400 in the three-prime certificates modulo 17. -/
def o17_3400 : Panels.Entry := ⟨((-235,14,-98),(70,202,-139),(-70,155,190)),2,5,14⟩
/-- Rotation entry 3401 in the three-prime certificates modulo 17. -/
def o17_3401 : Panels.Entry := ⟨((-235,98,-14),(70,190,155),(70,139,-202)),2,6,9⟩
/-- Rotation entry 3402 in the three-prime certificates modulo 17. -/
def o17_3402 : Panels.Entry := ⟨((-37,34,-250),(166,-187,-50),(-190,-170,5)),3,1,3⟩
/-- Rotation entry 3403 in the three-prime certificates modulo 17. -/
def o17_3403 : Panels.Entry := ⟨((-235,70,-70),(14,202,155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 3404 in the three-prime certificates modulo 17. -/
def o17_3404 : Panels.Entry := ⟨((-107,-226,-50),(230,-110,5),(26,43,-250)),3,1,11⟩
/-- Rotation entry 3405 in the three-prime certificates modulo 17. -/
def o17_3405 : Panels.Entry := ⟨((-203,50,-146),(154,50,-197),(10,245,70)),3,3,14⟩
/-- Rotation entry 3406 in the three-prime certificates modulo 17. -/
def o17_3406 : Panels.Entry := ⟨((-245,-10,-70),(-34,238,85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 3407 in the three-prime certificates modulo 17. -/
def o17_3407 : Panels.Entry := ⟨((-149,-118,170),(82,-226,-85),(-190,-5,-170)),4,4,1⟩
/-- Rotation entry 3408 in the three-prime certificates modulo 17. -/
def o17_3408 : Panels.Entry := ⟨((-91,-62,-230),(238,-34,-85),(10,245,-70)),4,4,13⟩
/-- Rotation entry 3409 in the three-prime certificates modulo 17. -/
def o17_3409 : Panels.Entry := ⟨((-85,-170,-170),(226,-118,5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 3410 in the three-prime certificates modulo 17. -/
def o17_3410 : Panels.Entry := ⟨((-245,62,-34),(70,230,-85),(-10,91,238)),4,5,1⟩
/-- Rotation entry 3411 in the three-prime certificates modulo 17. -/
def o17_3411 : Panels.Entry := ⟨((-153,204,0),(0,0,255),(-204,-153,0)),0,4,0⟩
/-- Rotation entry 3412 in the three-prime certificates modulo 17. -/
def o17_3412 : Panels.Entry := ⟨((-225,0,-120),(120,0,-225),(0,-255,0)),0,0,2⟩
/-- Rotation entry 3413 in the three-prime certificates modulo 17. -/
def o17_3413 : Panels.Entry := ⟨((-245,70,-10),(10,70,245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 3414 in the three-prime certificates modulo 17. -/
def o17_3414 : Panels.Entry := ⟨((5,-50,-250),(-50,245,-50),(-250,-50,5)),3,0,15⟩
/-- Rotation entry 3415 in the three-prime certificates modulo 17. -/
def o17_3415 : Panels.Entry := ⟨((-235,70,70),(70,245,-10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 3416 in the three-prime certificates modulo 17. -/
def o17_3416 : Panels.Entry := ⟨((-153,-204,0),(180,-135,-120),(-96,72,-225)),0,1,6⟩
/-- Rotation entry 3417 in the three-prime certificates modulo 17. -/
def o17_3417 : Panels.Entry := ⟨((-135,-180,-120),(72,96,-225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 3418 in the three-prime certificates modulo 17. -/
def o17_3418 : Panels.Entry := ⟨((-153,0,204),(96,225,72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 3419 in the three-prime certificates modulo 17. -/
def o17_3419 : Panels.Entry := ⟨((-177,180,36),(-36,15,-252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 3420 in the three-prime certificates modulo 17. -/
def o17_3420 : Panels.Entry := ⟨((-177,-180,36),(180,-180,-15),(36,15,252)),0,3,14⟩
/-- Rotation entry 3421 in the three-prime certificates modulo 17. -/
def o17_3421 : Panels.Entry := ⟨((-135,-72,204),(120,-225,0),(-180,-96,-153)),0,5,1⟩
/-- Rotation entry 3422 in the three-prime certificates modulo 17. -/
def o17_3422 : Panels.Entry := ⟨((-187,134,110),(170,110,155),(-34,-187,170)),1,1,17⟩
/-- Rotation entry 3423 in the three-prime certificates modulo 17. -/
def o17_3423 : Panels.Entry := ⟨((-85,-70,230),(-34,245,62),(-238,-10,-91)),1,3,18⟩
/-- Rotation entry 3424 in the three-prime certificates modulo 17. -/
def o17_3424 : Panels.Entry := ⟨((-85,-82,-226),(170,149,-118),(170,-190,5)),1,5,18⟩
/-- Rotation entry 3425 in the three-prime certificates modulo 17. -/
def o17_3425 : Panels.Entry := ⟨((-155,58,-194),(110,-181,-142),(-170,-170,85)),1,6,7⟩
/-- Rotation entry 3426 in the three-prime certificates modulo 17. -/
def o17_3426 : Panels.Entry := ⟨((-139,-70,202),(-98,235,14),(-190,-70,-155)),2,3,5⟩
/-- Rotation entry 3427 in the three-prime certificates modulo 17. -/
def o17_3427 : Panels.Entry := ⟨((-197,-50,-154),(70,-245,-10),(146,50,-203)),2,3,7⟩
/-- Rotation entry 3428 in the three-prime certificates modulo 17. -/
def o17_3428 : Panels.Entry := ⟨((-197,70,146),(-50,-245,50),(-154,-10,-203)),2,3,10⟩
/-- Rotation entry 3429 in the three-prime certificates modulo 17. -/
def o17_3429 : Panels.Entry := ⟨((-155,-194,-58),(170,-85,-170),(110,-142,181)),2,6,5⟩
/-- Rotation entry 3430 in the three-prime certificates modulo 17. -/
def o17_3430 : Panels.Entry := ⟨((-155,190,-70),(190,106,-133),(-70,-133,-206)),2,6,15⟩
/-- Rotation entry 3431 in the three-prime certificates modulo 17. -/
def o17_3431 : Panels.Entry := ⟨((-149,-82,190),(-118,226,5),(-170,-85,-170)),3,1,8⟩
/-- Rotation entry 3432 in the three-prime certificates modulo 17. -/
def o17_3432 : Panels.Entry := ⟨((-245,-10,70),(34,-238,85),(62,91,230)),3,1,14⟩
/-- Rotation entry 3433 in the three-prime certificates modulo 17. -/
def o17_3433 : Panels.Entry := ⟨((-155,-58,194),(170,-170,85),(-110,-181,-142)),4,6,6⟩
/-- Rotation entry 3434 in the three-prime certificates modulo 17. -/
def o17_3434 : Panels.Entry := ⟨((-245,50,50),(10,203,-154),(70,146,197)),4,6,8⟩
/-- Rotation entry 3435 in the three-prime certificates modulo 17. -/
def o17_3435 : Panels.Entry := ⟨((-85,170,-170),(170,170,85),(-170,85,170)),2,0,0⟩
/-- Rotation entry 3436 in the three-prime certificates modulo 17. -/
def o17_3436 : Panels.Entry := ⟨((-85,170,170),(-34,-187,170),(-238,-34,-85)),1,1,0⟩
/-- Rotation entry 3437 in the three-prime certificates modulo 17. -/
def o17_3437 : Panels.Entry := ⟨((-135,180,-120),(120,180,135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 3438 in the three-prime certificates modulo 17. -/
def o17_3438 : Panels.Entry := ⟨((-135,-120,180),(-120,-135,-180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 3439 in the three-prime certificates modulo 17. -/
def o17_3439 : Panels.Entry := ⟨((-155,170,-110),(190,170,-5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 3440 in the three-prime certificates modulo 17. -/
def o17_3440 : Panels.Entry := ⟨((-235,70,-70),(-70,10,245),(70,245,10)),3,0,6⟩
/-- Rotation entry 3441 in the three-prime certificates modulo 17. -/
def o17_3441 : Panels.Entry := ⟨((-155,110,170),(190,5,170),(-70,-230,85)),4,0,1⟩
/-- Rotation entry 3442 in the three-prime certificates modulo 17. -/
def o17_3442 : Panels.Entry := ⟨((-231,-108,0),(0,0,-255),(108,-231,0)),0,1,4⟩
/-- Rotation entry 3443 in the three-prime certificates modulo 17. -/
def o17_3443 : Panels.Entry := ⟨((-135,12,216),(120,216,63),(-180,135,-120)),0,5,5⟩
/-- Rotation entry 3444 in the three-prime certificates modulo 17. -/
def o17_3444 : Panels.Entry := ⟨((-225,-96,72),(0,-153,-204),(120,-180,135)),0,5,16⟩
/-- Rotation entry 3445 in the three-prime certificates modulo 17. -/
def o17_3445 : Panels.Entry := ⟨((-187,170,-34),(134,110,-187),(110,155,170)),1,3,1⟩
/-- Rotation entry 3446 in the three-prime certificates modulo 17. -/
def o17_3446 : Panels.Entry := ⟨((-85,-142,194),(170,110,155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 3447 in the three-prime certificates modulo 17. -/
def o17_3447 : Panels.Entry := ⟨((-155,70,190),(190,133,106),(70,-206,133)),1,6,14⟩
/-- Rotation entry 3448 in the three-prime certificates modulo 17. -/
def o17_3448 : Panels.Entry := ⟨((-85,238,-34),(70,59,238),(-230,-70,85)),3,6,4⟩
/-- Rotation entry 3449 in the three-prime certificates modulo 17. -/
def o17_3449 : Panels.Entry := ⟨((-155,194,58),(-110,-142,181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 3450 in the three-prime certificates modulo 17. -/
def o17_3450 : Panels.Entry := ⟨((-85,34,238),(170,187,34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 3451 in the three-prime certificates modulo 17. -/
def o17_3451 : Panels.Entry := ⟨((-255,0,0),(0,225,-120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 3452 in the three-prime certificates modulo 17. -/
def o17_3452 : Panels.Entry := ⟨((-85,170,-170),(230,5,-110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 3453 in the three-prime certificates modulo 17. -/
def o17_3453 : Panels.Entry := ⟨((-5,-50,-250),(-50,-245,50),(-250,50,-5)),2,0,10⟩
/-- Rotation entry 3454 in the three-prime certificates modulo 17. -/
def o17_3454 : Panels.Entry := ⟨((-135,72,-204),(-180,96,153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 3455 in the three-prime certificates modulo 17. -/
def o17_3455 : Panels.Entry := ⟨((15,36,-252),(-180,180,15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 3456 in the three-prime certificates modulo 17. -/
def o17_3456 : Panels.Entry := ⟨((85,-170,-170),(142,181,-110),(-194,58,-155)),1,1,13⟩
/-- Rotation entry 3457 in the three-prime certificates modulo 17. -/
def o17_3457 : Panels.Entry := ⟨((-43,110,-226),(-26,-230,-107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 3458 in the three-prime certificates modulo 17. -/
def o17_3458 : Panels.Entry := ⟨((-43,-250,-26),(226,-50,107),(-110,-5,230)),2,3,15⟩
/-- Rotation entry 3459 in the three-prime certificates modulo 17. -/
def o17_3459 : Panels.Entry := ⟨((5,-250,-50),(-190,-37,166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 3460 in the three-prime certificates modulo 17. -/
def o17_3460 : Panels.Entry := ⟨((-5,-250,-50),(-110,-43,226),(-230,26,-107)),3,5,13⟩
/-- Rotation entry 3461 in the three-prime certificates modulo 17. -/
def o17_3461 : Panels.Entry := ⟨((-187,34,-170),(110,-170,-155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 3462 in the three-prime certificates modulo 17. -/
def o17_3462 : Panels.Entry := ⟨((-85,-230,70),(238,-91,-10),(34,62,245)),4,1,17⟩
/-- Rotation entry 3463 in the three-prime certificates modulo 17. -/
def o17_3463 : Panels.Entry := ⟨((-245,-70,-10),(-50,146,203),(-50,197,-154)),4,5,10⟩
/-- Rotation entry 3464 in the three-prime certificates modulo 17. -/
def o17_3464 : Panels.Entry := ⟨((-37,-250,-34),(190,-5,-170),(166,-50,187)),1,3,4⟩
/-- Rotation entry 3465 in the three-prime certificates modulo 17. -/
def o17_3465 : Panels.Entry := ⟨((-155,-58,-194),(-170,170,85),(-110,-181,142)),3,5,5⟩
/-- Rotation entry 3466 in the three-prime certificates modulo 17. -/
def o17_3466 : Panels.Entry := ⟨((-135,-216,12),(-180,120,135),(120,-63,216)),0,5,7⟩
/-- Rotation entry 3467 in the three-prime certificates modulo 17. -/
def o17_3467 : Panels.Entry := ⟨((-155,-170,-110),(-58,170,-181),(-194,85,142)),1,3,3⟩
/-- Rotation entry 3468 in the three-prime certificates modulo 17. -/
def o17_3468 : Panels.Entry := ⟨((-235,-98,-14),(-70,190,-155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 3469 in the three-prime certificates modulo 17. -/
def o17_3469 : Panels.Entry := ⟨((15,180,-180),(180,-135,-120),(-180,-120,-135)),0,0,6⟩
/-- Rotation entry 3470 in the three-prime certificates modulo 17. -/
def o17_3470 : Panels.Entry := ⟨((-245,-10,70),(-10,-245,-70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 3471 in the three-prime certificates modulo 17. -/
def o17_3471 : Panels.Entry := ⟨((-245,-10,-70),(-10,-245,70),(70,-70,-235)),4,0,13⟩
/-- Rotation entry 3472 in the three-prime certificates modulo 17. -/
def o17_3472 : Panels.Entry := ⟨((-85,70,230),(34,245,-62),(-238,10,-91)),3,3,17⟩
/-- Rotation entry 3473 in the three-prime certificates modulo 17. -/
def o17_3473 : Panels.Entry := ⟨((-155,190,70),(-110,-5,-230),(-170,-170,85)),1,0,16⟩
/-- Rotation entry 3474 in the three-prime certificates modulo 17. -/
def o17_3474 : Panels.Entry := ⟨((5,-230,110),(170,85,170),(-190,70,155)),3,0,8⟩
/-- Rotation entry 3475 in the three-prime certificates modulo 17. -/
def o17_3475 : Panels.Entry := ⟨((-225,72,96),(0,204,-153),(120,135,180)),0,5,13⟩
/-- Rotation entry 3476 in the three-prime certificates modulo 17. -/
def o17_3476 : Panels.Entry := ⟨((5,-190,170),(-50,166,187),(-250,-37,-34)),1,6,1⟩
/-- Rotation entry 3477 in the three-prime certificates modulo 17. -/
def o17_3477 : Panels.Entry := ⟨((-235,14,98),(-70,155,-190),(70,202,139)),1,6,13⟩
/-- Rotation entry 3478 in the three-prime certificates modulo 17. -/
def o17_3478 : Panels.Entry := ⟨((-139,-190,-98),(70,70,-235),(202,-155,14)),2,3,11⟩
/-- Rotation entry 3479 in the three-prime certificates modulo 17. -/
def o17_3479 : Panels.Entry := ⟨((-245,-34,-62),(-70,85,230),(-10,238,-91)),3,5,3⟩
/-- Rotation entry 3480 in the three-prime certificates modulo 17. -/
def o17_3480 : Panels.Entry := ⟨((-225,-120,0),(0,0,-255),(-120,225,0)),0,0,1⟩
/-- Rotation entry 3481 in the three-prime certificates modulo 17. -/
def o17_3481 : Panels.Entry := ⟨((-85,170,170),(70,190,-155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 3482 in the three-prime certificates modulo 17. -/
def o17_3482 : Panels.Entry := ⟨((-135,216,-12),(180,120,135),(-120,-63,216)),0,5,6⟩
/-- Rotation entry 3483 in the three-prime certificates modulo 17. -/
def o17_3483 : Panels.Entry := ⟨((-155,-190,70),(-170,170,85),(110,-5,230)),3,0,10⟩
/-- Rotation entry 3484 in the three-prime certificates modulo 17. -/
def o17_3484 : Panels.Entry := ⟨((5,-230,-110),(-190,70,-155),(-170,-85,170)),4,0,7⟩
/-- Rotation entry 3485 in the three-prime certificates modulo 17. -/
def o17_3485 : Panels.Entry := ⟨((-225,-96,-72),(0,-153,204),(-120,180,135)),0,6,15⟩
/-- Rotation entry 3486 in the three-prime certificates modulo 17. -/
def o17_3486 : Panels.Entry := ⟨((-255,0,0),(0,-39,-252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 3487 in the three-prime certificates modulo 17. -/
def o17_3487 : Panels.Entry := ⟨((5,-170,190),(250,-34,-37),(-50,-187,-166)),4,5,3⟩
/-- Rotation entry 3488 in the three-prime certificates modulo 17. -/
def o17_3488 : Panels.Entry := ⟨((-153,-204,0),(-204,153,0),(0,0,-255)),0,1,0⟩
/-- Rotation entry 3489 in the three-prime certificates modulo 17. -/
def o17_3489 : Panels.Entry := ⟨((5,-110,-230),(190,155,-70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 3490 in the three-prime certificates modulo 17. -/
def o17_3490 : Panels.Entry := ⟨((39,0,-252),(252,0,39),(0,-255,0)),0,3,3⟩
/-- Rotation entry 3491 in the three-prime certificates modulo 17. -/
def o17_3491 : Panels.Entry := ⟨((-15,-180,-180),(252,-36,15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 3492 in the three-prime certificates modulo 17. -/
def o17_3492 : Panels.Entry := ⟨((-135,-120,-180),(-12,216,-135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 3493 in the three-prime certificates modulo 17. -/
def o17_3493 : Panels.Entry := ⟨((135,-72,-204),(180,-96,153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 3494 in the three-prime certificates modulo 17. -/
def o17_3494 : Panels.Entry := ⟨((-235,-70,-70),(-98,190,139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 3495 in the three-prime certificates modulo 17. -/
def o17_3495 : Panels.Entry := ⟨((-203,-50,-146),(-10,245,-70),(154,-50,-197)),1,3,12⟩
/-- Rotation entry 3496 in the three-prime certificates modulo 17. -/
def o17_3496 : Panels.Entry := ⟨((-133,-206,-70),(190,-70,-155),(106,-133,190)),3,4,8⟩
/-- Rotation entry 3497 in the three-prime certificates modulo 17. -/
def o17_3497 : Panels.Entry := ⟨((-85,-170,170),(226,-118,-5),(-82,-149,-190)),3,4,16⟩
/-- Rotation entry 3498 in the three-prime certificates modulo 17. -/
def o17_3498 : Panels.Entry := ⟨((-85,-238,34),(-70,59,238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 3499 in the three-prime certificates modulo 17. -/
def o17_3499 : Panels.Entry := ⟨((107,50,-226),(-26,250,43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 3500 in the three-prime certificates modulo 17. -/
def o17_3500 : Panels.Entry := ⟨((85,-70,-230),(170,190,5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 3501 in the three-prime certificates modulo 17. -/
def o17_3501 : Panels.Entry := ⟨((-225,0,-120),(-120,0,225),(0,-255,0)),0,0,2⟩
/-- Rotation entry 3502 in the three-prime certificates modulo 17. -/
def o17_3502 : Panels.Entry := ⟨((-5,-230,110),(190,70,155),(-170,85,170)),2,0,5⟩
/-- Rotation entry 3503 in the three-prime certificates modulo 17. -/
def o17_3503 : Panels.Entry := ⟨((-155,-202,14),(70,-70,-235),(190,-139,98)),4,5,13⟩
/-- Rotation entry 3504 in the three-prime certificates modulo 17. -/
def o17_3504 : Panels.Entry := ⟨((-155,-110,-170),(-170,187,34),(110,134,-187)),1,6,4⟩
/-- Rotation entry 3505 in the three-prime certificates modulo 17. -/
def o17_3505 : Panels.Entry := ⟨((-5,-190,170),(118,149,170),(-226,82,85)),4,1,4⟩
/-- Rotation entry 3506 in the three-prime certificates modulo 17. -/
def o17_3506 : Panels.Entry := ⟨((-15,-252,-36),(-180,36,-177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 3507 in the three-prime certificates modulo 17. -/
def o17_3507 : Panels.Entry := ⟨((85,-170,170),(194,-58,-155),(-142,-181,-110)),2,1,14⟩
/-- Rotation entry 3508 in the three-prime certificates modulo 17. -/
def o17_3508 : Panels.Entry := ⟨((-43,26,-250),(-226,107,50),(-110,-230,-5)),1,1,14⟩
/-- Rotation entry 3509 in the three-prime certificates modulo 17. -/
def o17_3509 : Panels.Entry := ⟨((-85,-170,-170),(-70,190,-155),(230,-5,-110)),4,0,15⟩
/-- Rotation entry 3510 in the three-prime certificates modulo 17. -/
def o17_3510 : Panels.Entry := ⟨((-5,-230,-110),(22,-110,229),(254,5,-22)),1,3,6⟩
/-- Rotation entry 3511 in the three-prime certificates modulo 17. -/
def o17_3511 : Panels.Entry := ⟨((-5,230,-110),(170,85,170),(-190,70,155)),3,0,8⟩
/-- Rotation entry 3512 in the three-prime certificates modulo 17. -/
def o17_3512 : Panels.Entry := ⟨((-15,180,-180),(36,180,177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 3513 in the three-prime certificates modulo 17. -/
def o17_3513 : Panels.Entry := ⟨((-135,180,-120),(216,120,-63),(-12,135,216)),0,3,10⟩
/-- Rotation entry 3514 in the three-prime certificates modulo 17. -/
def o17_3514 : Panels.Entry := ⟨((-135,180,120),(204,153,0),(-72,96,-225)),0,4,9⟩
/-- Rotation entry 3515 in the three-prime certificates modulo 17. -/
def o17_3515 : Panels.Entry := ⟨((-15,36,-252),(180,180,15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 3516 in the three-prime certificates modulo 17. -/
def o17_3516 : Panels.Entry := ⟨((-235,-70,-70),(98,-190,-139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 3517 in the three-prime certificates modulo 17. -/
def o17_3517 : Panels.Entry := ⟨((-203,10,154),(-50,-245,-50),(-146,70,-197)),1,3,9⟩
/-- Rotation entry 3518 in the three-prime certificates modulo 17. -/
def o17_3518 : Panels.Entry := ⟨((-203,-50,-146),(10,-245,70),(154,-50,-197)),1,3,12⟩
/-- Rotation entry 3519 in the three-prime certificates modulo 17. -/
def o17_3519 : Panels.Entry := ⟨((-245,-50,-50),(70,-197,-146),(-10,-154,203)),1,5,5⟩
/-- Rotation entry 3520 in the three-prime certificates modulo 17. -/
def o17_3520 : Panels.Entry := ⟨((-245,34,-62),(-10,-238,-91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 3521 in the three-prime certificates modulo 17. -/
def o17_3521 : Panels.Entry := ⟨((-107,26,-230),(226,-43,-110),(-50,-250,-5)),3,4,7⟩
/-- Rotation entry 3522 in the three-prime certificates modulo 17. -/
def o17_3522 : Panels.Entry := ⟨((-85,238,-34),(230,91,62),(70,-10,-245)),3,6,6⟩
/-- Rotation entry 3523 in the three-prime certificates modulo 17. -/
def o17_3523 : Panels.Entry := ⟨((-85,70,-230),(238,59,-70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 3524 in the three-prime certificates modulo 17. -/
def o17_3524 : Panels.Entry := ⟨((-245,-70,-10),(50,-146,-203),(-50,197,-154)),4,5,10⟩
/-- Rotation entry 3525 in the three-prime certificates modulo 17. -/
def o17_3525 : Panels.Entry := ⟨((-187,-34,170),(34,238,85),(170,-85,170)),1,4,0⟩
/-- Rotation entry 3526 in the three-prime certificates modulo 17. -/
def o17_3526 : Panels.Entry := ⟨((-231,108,0),(108,231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 3527 in the three-prime certificates modulo 17. -/
def o17_3527 : Panels.Entry := ⟨((-59,70,238),(-70,230,-85),(-238,-85,-34)),1,2,4⟩
/-- Rotation entry 3528 in the three-prime certificates modulo 17. -/
def o17_3528 : Panels.Entry := ⟨((-139,-70,-202),(98,-235,14),(-190,-70,155)),1,2,6⟩
/-- Rotation entry 3529 in the three-prime certificates modulo 17. -/
def o17_3529 : Panels.Entry := ⟨((-107,-50,226),(230,5,110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 3530 in the three-prime certificates modulo 17. -/
def o17_3530 : Panels.Entry := ⟨((5,-190,170),(50,-166,-187),(-250,-37,-34)),1,6,1⟩
/-- Rotation entry 3531 in the three-prime certificates modulo 17. -/
def o17_3531 : Panels.Entry := ⟨((-245,70,-10),(62,230,91),(-34,-85,238)),2,2,16⟩
/-- Rotation entry 3532 in the three-prime certificates modulo 17. -/
def o17_3532 : Panels.Entry := ⟨((-235,14,-98),(70,-155,-190),(-70,-202,139)),2,5,14⟩
/-- Rotation entry 3533 in the three-prime certificates modulo 17. -/
def o17_3533 : Panels.Entry := ⟨((-181,142,110),(170,85,170),(-58,-194,155)),3,1,12⟩
/-- Rotation entry 3534 in the three-prime certificates modulo 17. -/
def o17_3534 : Panels.Entry := ⟨((-133,70,206),(106,-190,133),(-190,-155,-70)),3,2,5⟩
/-- Rotation entry 3535 in the three-prime certificates modulo 17. -/
def o17_3535 : Panels.Entry := ⟨((-229,-110,-22),(22,5,-254),(-110,230,-5)),3,2,12⟩
/-- Rotation entry 3536 in the three-prime certificates modulo 17. -/
def o17_3536 : Panels.Entry := ⟨((-139,190,98),(70,-70,235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 3537 in the three-prime certificates modulo 17. -/
def o17_3537 : Panels.Entry := ⟨((-85,-170,170),(82,149,190),(-226,118,5)),3,4,16⟩
/-- Rotation entry 3538 in the three-prime certificates modulo 17. -/
def o17_3538 : Panels.Entry := ⟨((-197,146,-70),(50,-50,-245),(-154,-203,10)),4,4,14⟩
/-- Rotation entry 3539 in the three-prime certificates modulo 17. -/
def o17_3539 : Panels.Entry := ⟨((-255,0,0),(0,-204,-153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 3540 in the three-prime certificates modulo 17. -/
def o17_3540 : Panels.Entry := ⟨((5,110,230),(190,-155,70),(-170,-170,85)),1,0,7⟩
/-- Rotation entry 3541 in the three-prime certificates modulo 17. -/
def o17_3541 : Panels.Entry := ⟨((-85,170,170),(230,110,5),(70,-155,190)),1,0,13⟩
/-- Rotation entry 3542 in the three-prime certificates modulo 17. -/
def o17_3542 : Panels.Entry := ⟨((-135,120,180),(216,63,120),(12,216,-135)),0,1,11⟩
/-- Rotation entry 3543 in the three-prime certificates modulo 17. -/
def o17_3543 : Panels.Entry := ⟨((-15,-180,180),(252,-36,-15),(36,177,180)),0,4,6⟩
/-- Rotation entry 3544 in the three-prime certificates modulo 17. -/
def o17_3544 : Panels.Entry := ⟨((-135,-120,180),(12,-216,-135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 3545 in the three-prime certificates modulo 17. -/
def o17_3545 : Panels.Entry := ⟨((-245,-62,34),(-70,230,-85),(10,91,238)),1,5,4⟩
/-- Rotation entry 3546 in the three-prime certificates modulo 17. -/
def o17_3546 : Panels.Entry := ⟨((-5,-50,250),(230,107,26),(110,-226,-43)),1,5,9⟩
/-- Rotation entry 3547 in the three-prime certificates modulo 17. -/
def o17_3547 : Panels.Entry := ⟨((-229,110,22),(-22,5,-254),(110,230,-5)),2,3,13⟩
/-- Rotation entry 3548 in the three-prime certificates modulo 17. -/
def o17_3548 : Panels.Entry := ⟨((-155,-110,170),(58,181,170),(194,-142,85)),2,4,4⟩
/-- Rotation entry 3549 in the three-prime certificates modulo 17. -/
def o17_3549 : Panels.Entry := ⟨((-155,-110,170),(-110,-134,-187),(170,-187,34)),2,5,4⟩
/-- Rotation entry 3550 in the three-prime certificates modulo 17. -/
def o17_3550 : Panels.Entry := ⟨((-155,58,194),(-110,181,-142),(170,170,85)),2,5,8⟩
/-- Rotation entry 3551 in the three-prime certificates modulo 17. -/
def o17_3551 : Panels.Entry := ⟨((-133,190,106),(-206,-70,-133),(-70,-155,190)),4,2,12⟩
/-- Rotation entry 3552 in the three-prime certificates modulo 17. -/
def o17_3552 : Panels.Entry := ⟨((-43,-110,226),(250,5,50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 3553 in the three-prime certificates modulo 17. -/
def o17_3553 : Panels.Entry := ⟨((-85,-230,70),(238,-70,59),(34,-85,-238)),4,2,17⟩
/-- Rotation entry 3554 in the three-prime certificates modulo 17. -/
def o17_3554 : Panels.Entry := ⟨((-43,-26,250),(-110,230,5),(-226,-107,-50)),4,4,11⟩
/-- Rotation entry 3555 in the three-prime certificates modulo 17. -/
def o17_3555 : Panels.Entry := ⟨((-245,50,50),(-70,-197,-146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 3556 in the three-prime certificates modulo 17. -/
def o17_3556 : Panels.Entry := ⟨((-5,-22,254),(230,-110,-5),(110,229,22)),4,5,12⟩
/-- Rotation entry 3557 in the three-prime certificates modulo 17. -/
def o17_3557 : Panels.Entry := ⟨((-5,-110,230),(-170,-170,-85),(-190,155,70)),2,0,8⟩
/-- Rotation entry 3558 in the three-prime certificates modulo 17. -/
def o17_3558 : Panels.Entry := ⟨((-203,146,50),(-154,-197,-50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 3559 in the three-prime certificates modulo 17. -/
def o17_3559 : Panels.Entry := ⟨((107,-50,226),(230,-5,-110),(-26,-250,-43)),4,2,15⟩
/-- Rotation entry 3560 in the three-prime certificates modulo 17. -/
def o17_3560 : Panels.Entry := ⟨((-177,-36,180),(-180,-15,-180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 3561 in the three-prime certificates modulo 17. -/
def o17_3561 : Panels.Entry := ⟨((155,-190,70),(-14,-98,-235),(-202,-139,70)),2,4,15⟩
/-- Rotation entry 3562 in the three-prime certificates modulo 17. -/
def o17_3562 : Panels.Entry := ⟨((39,-252,0),(0,0,-255),(-252,-39,0)),0,4,4⟩
/-- Rotation entry 3563 in the three-prime certificates modulo 17. -/
def o17_3563 : Panels.Entry := ⟨((-63,-216,120),(-120,135,180),(-216,-12,-135)),0,4,12⟩
/-- Rotation entry 3564 in the three-prime certificates modulo 17. -/
def o17_3564 : Panels.Entry := ⟨((-133,-70,206),(-190,155,-70),(-106,-190,-133)),1,2,7⟩
/-- Rotation entry 3565 in the three-prime certificates modulo 17. -/
def o17_3565 : Panels.Entry := ⟨((-187,50,-166),(170,5,-190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 3566 in the three-prime certificates modulo 17. -/
def o17_3566 : Panels.Entry := ⟨((5,-250,50),(230,26,107),(-110,43,226)),1,6,11⟩
/-- Rotation entry 3567 in the three-prime certificates modulo 17. -/
def o17_3567 : Panels.Entry := ⟨((-43,-226,-110),(26,107,-230),(-250,50,-5)),2,4,10⟩
/-- Rotation entry 3568 in the three-prime certificates modulo 17. -/
def o17_3568 : Panels.Entry := ⟨((-85,-70,-230),(34,238,-85),(-238,59,70)),2,4,17⟩
/-- Rotation entry 3569 in the three-prime certificates modulo 17. -/
def o17_3569 : Panels.Entry := ⟨((-85,-34,238),(-230,85,-70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 3570 in the three-prime certificates modulo 17. -/
def o17_3570 : Panels.Entry := ⟨((-187,-170,34),(50,-5,250),(166,-190,-37)),4,2,8⟩
/-- Rotation entry 3571 in the three-prime certificates modulo 17. -/
def o17_3571 : Panels.Entry := ⟨((-203,-10,-154),(146,70,-197),(50,-245,-50)),4,2,16⟩
/-- Rotation entry 3572 in the three-prime certificates modulo 17. -/
def o17_3572 : Panels.Entry := ⟨((-5,-190,170),(-50,-166,-187),(-250,37,34)),4,6,4⟩
/-- Rotation entry 3573 in the three-prime certificates modulo 17. -/
def o17_3573 : Panels.Entry := ⟨((-155,-70,-190),(70,206,-133),(-190,133,106)),4,6,11⟩
/-- Rotation entry 3574 in the three-prime certificates modulo 17. -/
def o17_3574 : Panels.Entry := ⟨((-187,170,34),(-34,-85,238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 3575 in the three-prime certificates modulo 17. -/
def o17_3575 : Panels.Entry := ⟨((155,-202,14),(70,70,235),(-190,-139,98)),1,5,12⟩
/-- Rotation entry 3576 in the three-prime certificates modulo 17. -/
def o17_3576 : Panels.Entry := ⟨((91,-62,230),(-10,245,70),(-238,-34,85)),2,1,11⟩
/-- Rotation entry 3577 in the three-prime certificates modulo 17. -/
def o17_3577 : Panels.Entry := ⟨((-181,142,-110),(-58,-194,-155),(-170,-85,170)),4,1,11⟩
/-- Rotation entry 3578 in the three-prime certificates modulo 17. -/
def o17_3578 : Panels.Entry := ⟨((135,12,216),(120,-216,-63),(-180,-135,120)),0,5,8⟩
/-- Rotation entry 3579 in the three-prime certificates modulo 17. -/
def o17_3579 : Panels.Entry := ⟨((-5,-226,-118),(170,85,-170),(190,-82,149)),4,5,11⟩
/-- Rotation entry 3580 in the three-prime certificates modulo 17. -/
def o17_3580 : Panels.Entry := ⟨((-245,10,-70),(-50,154,197),(50,203,-146)),2,5,11⟩
/-- Rotation entry 3581 in the three-prime certificates modulo 17. -/
def o17_3581 : Panels.Entry := ⟨((5,-50,250),(110,226,43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 3582 in the three-prime certificates modulo 17. -/
def o17_3582 : Panels.Entry := ⟨((-135,72,204),(120,225,0),(180,-96,153)),0,6,4⟩
/-- Rotation entry 3583 in the three-prime certificates modulo 17. -/
def o17_3583 : Panels.Entry := ⟨((-85,-226,-82),(170,5,-190),(-170,118,-149)),1,6,17⟩
/-- Rotation entry 3584 in the three-prime certificates modulo 17. -/
def o17_3584 : Panels.Entry := ⟨((-91,-10,238),(230,-70,85),(62,245,34)),2,3,1⟩
/-- Rotation entry 3585 in the three-prime certificates modulo 17. -/
def o17_3585 : Panels.Entry := ⟨((-245,-50,50),(10,-203,-154),(-70,146,-197)),2,5,6⟩
/-- Rotation entry 3586 in the three-prime certificates modulo 17. -/
def o17_3586 : Panels.Entry := ⟨((-187,-170,34),(-166,190,37),(-50,5,-250)),4,2,8⟩
/-- Rotation entry 3587 in the three-prime certificates modulo 17. -/
def o17_3587 : Panels.Entry := ⟨((-135,-180,120),(-216,120,-63),(-12,-135,-216)),0,2,15⟩
/-- Rotation entry 3588 in the three-prime certificates modulo 17. -/
def o17_3588 : Panels.Entry := ⟨((-91,62,230),(-238,-34,-85),(10,-245,70)),1,1,12⟩
/-- Rotation entry 3589 in the three-prime certificates modulo 17. -/
def o17_3589 : Panels.Entry := ⟨((-155,190,-70),(110,5,-230),(170,170,85)),2,0,15⟩
/-- Rotation entry 3590 in the three-prime certificates modulo 17. -/
def o17_3590 : Panels.Entry := ⟨((85,230,-70),(170,-110,-155),(-170,5,-190)),4,0,17⟩
/-- Rotation entry 3591 in the three-prime certificates modulo 17. -/
def o17_3591 : Panels.Entry := ⟨((-135,204,72),(-180,-153,96),(120,0,225)),0,5,3⟩
/-- Rotation entry 3592 in the three-prime certificates modulo 17. -/
def o17_3592 : Panels.Entry := ⟨((-15,252,36),(-180,15,-180),(-180,-36,177)),0,5,15⟩
/-- Rotation entry 3593 in the three-prime certificates modulo 17. -/
def o17_3593 : Panels.Entry := ⟨((-85,230,-70),(34,-62,-245),(238,91,10)),1,4,17⟩
/-- Rotation entry 3594 in the three-prime certificates modulo 17. -/
def o17_3594 : Panels.Entry := ⟨((37,190,-166),(-250,5,-50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 3595 in the three-prime certificates modulo 17. -/
def o17_3595 : Panels.Entry := ⟨((-5,250,50),(-190,-37,166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 3596 in the three-prime certificates modulo 17. -/
def o17_3596 : Panels.Entry := ⟨((187,134,-110),(170,-110,155),(-34,187,170)),3,4,18⟩
/-- Rotation entry 3597 in the three-prime certificates modulo 17. -/
def o17_3597 : Panels.Entry := ⟨((5,250,50),(-230,26,-107),(110,43,-226)),3,5,13⟩
/-- Rotation entry 3598 in the three-prime certificates modulo 17. -/
def o17_3598 : Panels.Entry := ⟨((-107,230,26),(-226,-110,43),(-50,5,-250)),4,3,8⟩
/-- Rotation entry 3599 in the three-prime certificates modulo 17. -/
def o17_3599 : Panels.Entry := ⟨((-85,238,34),(-230,-70,-85),(70,59,-238)),4,5,4⟩
/-- Rotation entry 3600 in the three-prime certificates modulo 17. -/
def o17_3600 : Panels.Entry := ⟨((5,250,-50),(-170,-34,-187),(190,-37,-166)),4,5,14⟩
/-- Rotation entry 3601 in the three-prime certificates modulo 17. -/
def o17_3601 : Panels.Entry := ⟨((-155,110,170),(110,-134,187),(170,187,34)),4,6,1⟩
/-- Rotation entry 3602 in the three-prime certificates modulo 17. -/
def o17_3602 : Panels.Entry := ⟨((-85,230,70),(-170,-5,-190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 3603 in the three-prime certificates modulo 17. -/
def o17_3603 : Panels.Entry := ⟨((-153,0,204),(-180,120,-135),(96,225,72)),0,3,8⟩
/-- Rotation entry 3604 in the three-prime certificates modulo 17. -/
def o17_3604 : Panels.Entry := ⟨((-135,180,120),(-204,-153,0),(-72,96,-225)),0,4,9⟩
/-- Rotation entry 3605 in the three-prime certificates modulo 17. -/
def o17_3605 : Panels.Entry := ⟨((15,36,252),(180,-180,15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 3606 in the three-prime certificates modulo 17. -/
def o17_3606 : Panels.Entry := ⟨((37,166,-190),(250,-50,5),(34,187,170)),2,1,10⟩
/-- Rotation entry 3607 in the three-prime certificates modulo 17. -/
def o17_3607 : Panels.Entry := ⟨((155,190,-70),(-202,139,-70),(14,-98,-235)),3,1,10⟩
/-- Rotation entry 3608 in the three-prime certificates modulo 17. -/
def o17_3608 : Panels.Entry := ⟨((-37,250,-34),(-190,-5,170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 3609 in the three-prime certificates modulo 17. -/
def o17_3609 : Panels.Entry := ⟨((-91,62,230),(-238,-34,-85),(-10,245,-70)),1,1,12⟩
/-- Rotation entry 3610 in the three-prime certificates modulo 17. -/
def o17_3610 : Panels.Entry := ⟨((229,110,-22),(22,5,254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 3611 in the three-prime certificates modulo 17. -/
def o17_3611 : Panels.Entry := ⟨((135,-120,180),(216,63,-120),(12,216,135)),0,1,12⟩
/-- Rotation entry 3612 in the three-prime certificates modulo 17. -/
def o17_3612 : Panels.Entry := ⟨((-155,170,-110),(-58,-170,-181),(194,85,-142)),3,3,3⟩
/-- Rotation entry 3613 in the three-prime certificates modulo 17. -/
def o17_3613 : Panels.Entry := ⟨((85,238,34),(170,-85,170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 3614 in the three-prime certificates modulo 17. -/
def o17_3614 : Panels.Entry := ⟨((-155,170,110),(-190,-170,-5),(-70,85,-230)),4,0,2⟩
/-- Rotation entry 3615 in the three-prime certificates modulo 17. -/
def o17_3615 : Panels.Entry := ⟨((135,180,-120),(204,-153,0),(-72,-96,-225)),0,1,15⟩
/-- Rotation entry 3616 in the three-prime certificates modulo 17. -/
def o17_3616 : Panels.Entry := ⟨((15,180,180),(-252,-15,36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 3617 in the three-prime certificates modulo 17. -/
def o17_3617 : Panels.Entry := ⟨((-85,70,230),(-238,-59,-70),(-34,238,-85)),3,1,17⟩
/-- Rotation entry 3618 in the three-prime certificates modulo 17. -/
def o17_3618 : Panels.Entry := ⟨((85,230,70),(238,-91,10),(34,62,-245)),3,1,18⟩
/-- Rotation entry 3619 in the three-prime certificates modulo 17. -/
def o17_3619 : Panels.Entry := ⟨((155,70,-190),(190,-133,106),(70,206,133)),3,5,12⟩
/-- Rotation entry 3620 in the three-prime certificates modulo 17. -/
def o17_3620 : Panels.Entry := ⟨((-85,226,-82),(-170,-118,-149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 3621 in the three-prime certificates modulo 17. -/
def o17_3621 : Panels.Entry := ⟨((245,70,-10),(50,-197,-154),(-50,146,-203)),3,6,9⟩
/-- Rotation entry 3622 in the three-prime certificates modulo 17. -/
def o17_3622 : Panels.Entry := ⟨((155,190,70),(70,-133,206),(-190,106,133)),4,5,9⟩
/-- Rotation entry 3623 in the three-prime certificates modulo 17. -/
def o17_3623 : Panels.Entry := ⟨((-203,146,-50),(-154,-197,50),(-10,70,245)),3,1,9⟩
/-- Rotation entry 3624 in the three-prime certificates modulo 17. -/
def o17_3624 : Panels.Entry := ⟨((-5,250,-50),(250,-5,-50),(-50,-50,-245)),1,0,11⟩
/-- Rotation entry 3625 in the three-prime certificates modulo 17. -/
def o17_3625 : Panels.Entry := ⟨((5,50,-250),(-250,50,5),(50,245,50)),1,0,9⟩
/-- Rotation entry 3626 in the three-prime certificates modulo 17. -/
def o17_3626 : Panels.Entry := ⟨((37,250,34),(166,-50,187),(-190,5,170)),1,3,4⟩
/-- Rotation entry 3627 in the three-prime certificates modulo 17. -/
def o17_3627 : Panels.Entry := ⟨((-225,120,0),(-72,-135,-204),(96,180,-153)),0,3,4⟩
/-- Rotation entry 3628 in the three-prime certificates modulo 17. -/
def o17_3628 : Panels.Entry := ⟨((-155,110,-170),(-170,-187,34),(-110,134,187)),3,5,1⟩
/-- Rotation entry 3629 in the three-prime certificates modulo 17. -/
def o17_3629 : Panels.Entry := ⟨((-5,230,-110),(250,26,43),(50,-107,-226)),3,5,8⟩
/-- Rotation entry 3630 in the three-prime certificates modulo 17. -/
def o17_3630 : Panels.Entry := ⟨((5,226,-118),(190,-82,-149),(-170,-85,-170)),3,6,12⟩
/-- Rotation entry 3631 in the three-prime certificates modulo 17. -/
def o17_3631 : Panels.Entry := ⟨((-5,170,190),(250,-34,37),(-50,-187,166)),3,6,2⟩
/-- Rotation entry 3632 in the three-prime certificates modulo 17. -/
def o17_3632 : Panels.Entry := ⟨((-63,216,120),(120,135,-180),(-216,12,-135)),0,1,14⟩
/-- Rotation entry 3633 in the three-prime certificates modulo 17. -/
def o17_3633 : Panels.Entry := ⟨((-187,34,-170),(-170,-85,170),(-34,238,85)),4,1,0⟩
/-- Rotation entry 3634 in the three-prime certificates modulo 17. -/
def o17_3634 : Panels.Entry := ⟨((153,96,180),(204,-72,-135),(0,-225,120)),0,4,18⟩
/-- Rotation entry 3635 in the three-prime certificates modulo 17. -/
def o17_3635 : Panels.Entry := ⟨((203,146,50),(10,70,-245),(-154,197,50)),1,4,15⟩
/-- Rotation entry 3636 in the three-prime certificates modulo 17. -/
def o17_3636 : Panels.Entry := ⟨((85,34,238),(230,62,-91),(-70,245,-10)),1,6,8⟩
/-- Rotation entry 3637 in the three-prime certificates modulo 17. -/
def o17_3637 : Panels.Entry := ⟨((5,-110,230),(-250,43,26),(50,226,107)),3,6,5⟩
/-- Rotation entry 3638 in the three-prime certificates modulo 17. -/
def o17_3638 : Panels.Entry := ⟨((-139,190,-98),(-202,-155,-14),(-70,70,235)),4,3,13⟩
/-- Rotation entry 3639 in the three-prime certificates modulo 17. -/
def o17_3639 : Panels.Entry := ⟨((85,170,170),(-194,155,-58),(-142,-110,181)),4,3,15⟩
/-- Rotation entry 3640 in the three-prime certificates modulo 17. -/
def o17_3640 : Panels.Entry := ⟨((-155,-14,202),(-70,-235,-70),(190,-98,139)),1,6,15⟩
/-- Rotation entry 3641 in the three-prime certificates modulo 17. -/
def o17_3641 : Panels.Entry := ⟨((-187,34,170),(-170,-85,-170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 3642 in the three-prime certificates modulo 17. -/
def o17_3642 : Panels.Entry := ⟨((135,216,-12),(120,-63,216),(180,-120,-135)),0,5,7⟩
/-- Rotation entry 3643 in the three-prime certificates modulo 17. -/
def o17_3643 : Panels.Entry := ⟨((-197,154,-50),(-70,-10,245),(146,203,50)),1,1,8⟩
/-- Rotation entry 3644 in the three-prime certificates modulo 17. -/
def o17_3644 : Panels.Entry := ⟨((-187,170,-34),(-50,-5,250),(166,190,37)),1,3,5⟩
/-- Rotation entry 3645 in the three-prime certificates modulo 17. -/
def o17_3645 : Panels.Entry := ⟨((133,190,-106),(70,-155,-190),(206,-70,133)),2,2,14⟩
/-- Rotation entry 3646 in the three-prime certificates modulo 17. -/
def o17_3646 : Panels.Entry := ⟨((5,190,170),(250,-37,34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 3647 in the three-prime certificates modulo 17. -/
def o17_3647 : Panels.Entry := ⟨((-5,254,22),(-110,-22,229),(-230,5,-110)),3,5,16⟩
/-- Rotation entry 3648 in the three-prime certificates modulo 17. -/
def o17_3648 : Panels.Entry := ⟨((-149,170,-118),(-82,85,226),(190,170,5)),4,3,2⟩
/-- Rotation entry 3649 in the three-prime certificates modulo 17. -/
def o17_3649 : Panels.Entry := ⟨((-85,238,34),(70,-10,245),(230,91,-62)),4,5,5⟩
/-- Rotation entry 3650 in the three-prime certificates modulo 17. -/
def o17_3650 : Panels.Entry := ⟨((-85,142,-194),(170,-110,-155),(170,181,58)),4,5,17⟩
/-- Rotation entry 3651 in the three-prime certificates modulo 17. -/
def o17_3651 : Panels.Entry := ⟨((-85,226,82),(170,-5,190),(170,118,-149)),4,6,17⟩
/-- Rotation entry 3652 in the three-prime certificates modulo 17. -/
def o17_3652 : Panels.Entry := ⟨((-85,230,-70),(34,85,238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 3653 in the three-prime certificates modulo 17. -/
def o17_3653 : Panels.Entry := ⟨((-155,110,-170),(-70,-230,-85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 3654 in the three-prime certificates modulo 17. -/
def o17_3654 : Panels.Entry := ⟨((-5,50,-250),(-170,-187,-34),(-190,166,37)),4,6,16⟩
/-- Rotation entry 3655 in the three-prime certificates modulo 17. -/
def o17_3655 : Panels.Entry := ⟨((155,-110,-170),(194,142,85),(-58,181,-170)),4,1,1⟩
/-- Rotation entry 3656 in the three-prime certificates modulo 17. -/
def o17_3656 : Panels.Entry := ⟨((63,120,-216),(216,-135,-12),(-120,-180,-135)),0,2,10⟩
/-- Rotation entry 3657 in the three-prime certificates modulo 17. -/
def o17_3657 : Panels.Entry := ⟨((15,36,-252),(-180,-177,-36),(-180,180,15)),0,5,14⟩
/-- Rotation entry 3658 in the three-prime certificates modulo 17. -/
def o17_3658 : Panels.Entry := ⟨((181,58,-170),(142,-194,85),(-110,-155,-170)),1,1,1⟩
/-- Rotation entry 3659 in the three-prime certificates modulo 17. -/
def o17_3659 : Panels.Entry := ⟨((37,166,-190),(250,-50,5),(-34,-187,-170)),2,1,10⟩
/-- Rotation entry 3660 in the three-prime certificates modulo 17. -/
def o17_3660 : Panels.Entry := ⟨((-85,-70,-230),(-238,-10,91),(-34,245,-62)),2,2,17⟩
/-- Rotation entry 3661 in the three-prime certificates modulo 17. -/
def o17_3661 : Panels.Entry := ⟨((-155,-70,-190),(-190,133,106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 3662 in the three-prime certificates modulo 17. -/
def o17_3662 : Panels.Entry := ⟨((-5,-170,-190),(-250,-34,37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 3663 in the three-prime certificates modulo 17. -/
def o17_3663 : Panels.Entry := ⟨((-153,180,-96),(-204,-135,72),(0,-120,-225)),0,3,18⟩
/-- Rotation entry 3664 in the three-prime certificates modulo 17. -/
def o17_3664 : Panels.Entry := ⟨((-155,202,14),(-190,-139,-98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 3665 in the three-prime certificates modulo 17. -/
def o17_3665 : Panels.Entry := ⟨((-177,-36,-180),(-180,-15,180),(-36,252,-15)),0,1,10⟩
/-- Rotation entry 3666 in the three-prime certificates modulo 17. -/
def o17_3666 : Panels.Entry := ⟨((-85,170,-170),(-226,5,118),(-82,-190,-149)),2,3,14⟩
/-- Rotation entry 3667 in the three-prime certificates modulo 17. -/
def o17_3667 : Panels.Entry := ⟨((-135,-12,-216),(-180,-135,120),(-120,216,63)),0,5,8⟩
/-- Rotation entry 3668 in the three-prime certificates modulo 17. -/
def o17_3668 : Panels.Entry := ⟨((-91,-10,-238),(-230,70,85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 3669 in the three-prime certificates modulo 17. -/
def o17_3669 : Panels.Entry := ⟨((85,230,-70),(170,-5,190),(-170,110,155)),4,0,17⟩
/-- Rotation entry 3670 in the three-prime certificates modulo 17. -/
def o17_3670 : Panels.Entry := ⟨((91,238,10),(230,-85,-70),(-62,34,-245)),1,1,2⟩
/-- Rotation entry 3671 in the three-prime certificates modulo 17. -/
def o17_3671 : Panels.Entry := ⟨((-149,118,-170),(-82,-226,-85),(-190,5,170)),1,1,4⟩
/-- Rotation entry 3672 in the three-prime certificates modulo 17. -/
def o17_3672 : Panels.Entry := ⟨((43,250,26),(226,-50,107),(-110,-5,230)),2,3,15⟩
/-- Rotation entry 3673 in the three-prime certificates modulo 17. -/
def o17_3673 : Panels.Entry := ⟨((85,238,-34),(70,10,245),(-230,91,62)),2,6,7⟩
/-- Rotation entry 3674 in the three-prime certificates modulo 17. -/
def o17_3674 : Panels.Entry := ⟨((-5,110,-230),(254,22,5),(-22,229,110)),3,1,5⟩
/-- Rotation entry 3675 in the three-prime certificates modulo 17. -/
def o17_3675 : Panels.Entry := ⟨((155,190,70),(190,-106,-133),(-70,133,-206)),4,5,9⟩
/-- Rotation entry 3676 in the three-prime certificates modulo 17. -/
def o17_3676 : Panels.Entry := ⟨((-5,254,-22),(110,22,229),(-230,5,110)),4,6,15⟩
/-- Rotation entry 3677 in the three-prime certificates modulo 17. -/
def o17_3677 : Panels.Entry := ⟨((139,70,-202),(190,70,155),(-98,235,14)),2,3,5⟩
/-- Rotation entry 3678 in the three-prime certificates modulo 17. -/
def o17_3678 : Panels.Entry := ⟨((-85,-34,-238),(-170,-170,85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 3679 in the three-prime certificates modulo 17. -/
def o17_3679 : Panels.Entry := ⟨((85,170,170),(70,155,-190),(-230,110,5)),4,0,12⟩
/-- Rotation entry 3680 in the three-prime certificates modulo 17. -/
def o17_3680 : Panels.Entry := ⟨((-5,50,250),(190,-166,37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 3681 in the three-prime certificates modulo 17. -/
def o17_3681 : Panels.Entry := ⟨((85,-82,-226),(-170,-190,5),(-170,149,-118)),4,5,18⟩
/-- Rotation entry 3682 in the three-prime certificates modulo 17. -/
def o17_3682 : Panels.Entry := ⟨((5,-50,-250),(50,-245,50),(-250,-50,5)),3,0,15⟩
/-- Rotation entry 3683 in the three-prime certificates modulo 17. -/
def o17_3683 : Panels.Entry := ⟨((-181,170,-58),(142,85,-194),(110,170,155)),1,2,2⟩
/-- Rotation entry 3684 in the three-prime certificates modulo 17. -/
def o17_3684 : Panels.Entry := ⟨((-85,170,170),(142,-110,181),(-194,-155,58)),1,2,10⟩
/-- Rotation entry 3685 in the three-prime certificates modulo 17. -/
def o17_3685 : Panels.Entry := ⟨((-245,10,70),(62,-91,230),(34,238,85)),1,4,12⟩
/-- Rotation entry 3686 in the three-prime certificates modulo 17. -/
def o17_3686 : Panels.Entry := ⟨((155,170,110),(170,-34,-187),(-110,187,-134)),1,5,3⟩
/-- Rotation entry 3687 in the three-prime certificates modulo 17. -/
def o17_3687 : Panels.Entry := ⟨((5,110,230),(250,43,-26),(-50,226,-107)),1,5,7⟩
/-- Rotation entry 3688 in the three-prime certificates modulo 17. -/
def o17_3688 : Panels.Entry := ⟨((-5,250,-50),(170,-34,-187),(190,37,166)),1,5,11⟩
/-- Rotation entry 3689 in the three-prime certificates modulo 17. -/
def o17_3689 : Panels.Entry := ⟨((-187,170,34),(-134,-110,-187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 3690 in the three-prime certificates modulo 17. -/
def o17_3690 : Panels.Entry := ⟨((-181,110,142),(-170,-170,-85),(58,-155,194)),2,2,15⟩
/-- Rotation entry 3691 in the three-prime certificates modulo 17. -/
def o17_3691 : Panels.Entry := ⟨((-187,50,166),(-170,-5,-190),(34,250,-37)),2,3,18⟩
/-- Rotation entry 3692 in the three-prime certificates modulo 17. -/
def o17_3692 : Panels.Entry := ⟨((-85,-34,238),(-230,-62,-91),(-70,245,10)),2,5,7⟩
/-- Rotation entry 3693 in the three-prime certificates modulo 17. -/
def o17_3693 : Panels.Entry := ⟨((85,142,194),(170,110,-155),(-170,181,-58)),2,6,18⟩
/-- Rotation entry 3694 in the three-prime certificates modulo 17. -/
def o17_3694 : Panels.Entry := ⟨((-37,166,190),(34,-187,170),(250,50,5)),4,4,16⟩
/-- Rotation entry 3695 in the three-prime certificates modulo 17. -/
def o17_3695 : Panels.Entry := ⟨((85,-34,238),(170,187,-34),(-170,170,85)),3,5,0⟩
/-- Rotation entry 3696 in the three-prime certificates modulo 17. -/
def o17_3696 : Panels.Entry := ⟨((-255,0,0),(0,108,-231),(0,231,108)),0,5,18⟩
/-- Rotation entry 3697 in the three-prime certificates modulo 17. -/
def o17_3697 : Panels.Entry := ⟨((5,230,110),(254,5,-22),(-22,110,-229)),1,3,6⟩
/-- Rotation entry 3698 in the three-prime certificates modulo 17. -/
def o17_3698 : Panels.Entry := ⟨((-235,98,14),(-70,-139,-202),(-70,-190,155)),1,5,10⟩
/-- Rotation entry 3699 in the three-prime certificates modulo 17. -/
def o17_3699 : Panels.Entry := ⟨((85,226,82),(-170,118,-149),(-170,-5,190)),1,6,17⟩
/-- Rotation entry 3700 in the three-prime certificates modulo 17. -/
def o17_3700 : Panels.Entry := ⟨((5,22,254),(-110,-229,22),(-230,110,-5)),3,6,11⟩
/-- Rotation entry 3701 in the three-prime certificates modulo 17. -/
def o17_3701 : Panels.Entry := ⟨((149,82,190),(170,85,-170),(-118,226,-5)),4,1,7⟩
/-- Rotation entry 3702 in the three-prime certificates modulo 17. -/
def o17_3702 : Panels.Entry := ⟨((-5,190,170),(110,155,-170),(-230,70,-85)),2,0,1⟩
/-- Rotation entry 3703 in the three-prime certificates modulo 17. -/
def o17_3703 : Panels.Entry := ⟨((107,230,-26),(-50,-5,-250),(226,-110,-43)),2,3,6⟩
/-- Rotation entry 3704 in the three-prime certificates modulo 17. -/
def o17_3704 : Panels.Entry := ⟨((187,34,170),(-166,-37,190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 3705 in the three-prime certificates modulo 17. -/
def o17_3705 : Panels.Entry := ⟨((-149,82,190),(-170,85,-170),(-118,-226,5)),1,4,6⟩
/-- Rotation entry 3706 in the three-prime certificates modulo 17. -/
def o17_3706 : Panels.Entry := ⟨((-85,34,238),(230,-62,91),(-70,-245,10)),4,6,5⟩
/-- Rotation entry 3707 in the three-prime certificates modulo 17. -/
def o17_3707 : Panels.Entry := ⟨((-135,120,-180),(-204,0,153),(72,225,96)),0,2,12⟩
/-- Rotation entry 3708 in the three-prime certificates modulo 17. -/
def o17_3708 : Panels.Entry := ⟨((177,180,36),(180,-180,15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 3709 in the three-prime certificates modulo 17. -/
def o17_3709 : Panels.Entry := ⟨((155,110,170),(194,-142,-85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 3710 in the three-prime certificates modulo 17. -/
def o17_3710 : Panels.Entry := ⟨((155,70,190),(202,-70,-139),(14,235,-98)),4,2,11⟩
/-- Rotation entry 3711 in the three-prime certificates modulo 17. -/
def o17_3711 : Panels.Entry := ⟨((149,-190,-82),(170,170,-85),(118,-5,226)),1,3,7⟩
/-- Rotation entry 3712 in the three-prime certificates modulo 17. -/
def o17_3712 : Panels.Entry := ⟨((187,-170,-34),(110,155,-170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 3713 in the three-prime certificates modulo 17. -/
def o17_3713 : Panels.Entry := ⟨((5,-190,-170),(226,82,-85),(118,-149,170)),2,4,1⟩
/-- Rotation entry 3714 in the three-prime certificates modulo 17. -/
def o17_3714 : Panels.Entry := ⟨((-37,-34,250),(166,187,50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 3715 in the three-prime certificates modulo 17. -/
def o17_3715 : Panels.Entry := ⟨((-85,-170,170),(-226,-5,-118),(82,-190,-149)),3,2,11⟩
/-- Rotation entry 3716 in the three-prime certificates modulo 17. -/
def o17_3716 : Panels.Entry := ⟨((187,-34,170),(166,-37,-190),(-50,-250,5)),4,1,8⟩
/-- Rotation entry 3717 in the three-prime certificates modulo 17. -/
def o17_3717 : Panels.Entry := ⟨((-91,-230,-62),(-10,70,-245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 3718 in the three-prime certificates modulo 17. -/
def o17_3718 : Panels.Entry := ⟨((5,-254,22),(-230,5,110),(-110,-22,-229)),4,6,15⟩
/-- Rotation entry 3719 in the three-prime certificates modulo 17. -/
def o17_3719 : Panels.Entry := ⟨((59,-238,-70),(70,85,-230),(238,34,85)),1,1,3⟩
/-- Rotation entry 3720 in the three-prime certificates modulo 17. -/
def o17_3720 : Panels.Entry := ⟨((91,-238,10),(-230,-85,70),(-62,-34,-245)),3,4,2⟩
/-- Rotation entry 3721 in the three-prime certificates modulo 17. -/
def o17_3721 : Panels.Entry := ⟨((-85,-230,-70),(-34,-62,245),(238,-91,10)),3,1,18⟩
/-- Rotation entry 3722 in the three-prime certificates modulo 17. -/
def o17_3722 : Panels.Entry := ⟨((85,-230,70),(34,85,238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 3723 in the three-prime certificates modulo 17. -/
def o17_3723 : Panels.Entry := ⟨((85,-194,142),(170,155,110),(170,-58,-181)),1,6,18⟩
/-- Rotation entry 3724 in the three-prime certificates modulo 17. -/
def o17_3724 : Panels.Entry := ⟨((-153,-96,-180),(204,-72,-135),(0,-225,120)),0,4,18⟩
/-- Rotation entry 3725 in the three-prime certificates modulo 17. -/
def o17_3725 : Panels.Entry := ⟨((-225,-72,96),(-120,135,-180),(0,-204,-153)),0,6,11⟩
/-- Rotation entry 3726 in the three-prime certificates modulo 17. -/
def o17_3726 : Panels.Entry := ⟨((181,-110,142),(58,-155,-194),(-170,-170,85)),1,3,16⟩
/-- Rotation entry 3727 in the three-prime certificates modulo 17. -/
def o17_3727 : Panels.Entry := ⟨((-149,-190,-82),(-170,170,-85),(118,5,-226)),4,2,6⟩
/-- Rotation entry 3728 in the three-prime certificates modulo 17. -/
def o17_3728 : Panels.Entry := ⟨((5,118,226),(-170,170,-85),(-190,-149,82)),4,6,9⟩
/-- Rotation entry 3729 in the three-prime certificates modulo 17. -/
def o17_3729 : Panels.Entry := ⟨((39,0,-252),(-252,0,-39),(0,-255,0)),0,3,3⟩
/-- Rotation entry 3730 in the three-prime certificates modulo 17. -/
def o17_3730 : Panels.Entry := ⟨((155,-14,-202),(190,98,139),(70,-235,70)),3,5,9⟩
/-- Rotation entry 3731 in the three-prime certificates modulo 17. -/
def o17_3731 : Panels.Entry := ⟨((-85,-238,-34),(70,-59,238),(230,-70,-85)),1,5,1⟩
/-- Rotation entry 3732 in the three-prime certificates modulo 17. -/
def o17_3732 : Panels.Entry := ⟨((-85,-238,-34),(-230,91,-62),(70,10,-245)),1,5,8⟩
/-- Rotation entry 3733 in the three-prime certificates modulo 17. -/
def o17_3733 : Panels.Entry := ⟨((5,-254,-22),(-230,5,-110),(110,22,-229)),3,5,16⟩
/-- Rotation entry 3734 in the three-prime certificates modulo 17. -/
def o17_3734 : Panels.Entry := ⟨((-187,-170,-34),(-110,155,-170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 3735 in the three-prime certificates modulo 17. -/
def o17_3735 : Panels.Entry := ⟨((135,-204,-72),(120,0,225),(180,153,-96)),0,5,3⟩
/-- Rotation entry 3736 in the three-prime certificates modulo 17. -/
def o17_3736 : Panels.Entry := ⟨((155,-190,-70),(14,98,-235),(202,139,70)),1,4,16⟩
/-- Rotation entry 3737 in the three-prime certificates modulo 17. -/
def o17_3737 : Panels.Entry := ⟨((-5,-190,-170),(250,-37,34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 3738 in the three-prime certificates modulo 17. -/
def o17_3738 : Panels.Entry := ⟨((85,-238,-34),(170,34,187),(170,85,-170)),4,5,0⟩
/-- Rotation entry 3739 in the three-prime certificates modulo 17. -/
def o17_3739 : Panels.Entry := ⟨((-225,-120,0),(-96,180,-153),(72,-135,-204)),0,2,1⟩
/-- Rotation entry 3740 in the three-prime certificates modulo 17. -/
def o17_3740 : Panels.Entry := ⟨((-155,-170,-110),(-194,85,142),(-58,170,-181)),1,3,3⟩
/-- Rotation entry 3741 in the three-prime certificates modulo 17. -/
def o17_3741 : Panels.Entry := ⟨((5,-226,-118),(170,-85,170),(190,82,-149)),1,5,14⟩
/-- Rotation entry 3742 in the three-prime certificates modulo 17. -/
def o17_3742 : Panels.Entry := ⟨((-229,-110,-22),(-110,230,-5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 3743 in the three-prime certificates modulo 17. -/
def o17_3743 : Panels.Entry := ⟨((187,-166,-50),(34,-37,250),(-170,-190,-5)),3,4,17⟩
/-- Rotation entry 3744 in the three-prime certificates modulo 17. -/
def o17_3744 : Panels.Entry := ⟨((-85,-194,-142),(-170,155,-110),(170,58,-181)),3,5,17⟩
/-- Rotation entry 3745 in the three-prime certificates modulo 17. -/
def o17_3745 : Panels.Entry := ⟨((-155,-190,-70),(-202,139,70),(-14,98,-235)),4,1,9⟩
/-- Rotation entry 3746 in the three-prime certificates modulo 17. -/
def o17_3746 : Panels.Entry := ⟨((-85,-170,-170),(-82,190,-149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 3747 in the three-prime certificates modulo 17. -/
def o17_3747 : Panels.Entry := ⟨((-197,-154,50),(-146,203,50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 3748 in the three-prime certificates modulo 17. -/
def o17_3748 : Panels.Entry := ⟨((155,-202,14),(190,139,-98),(-70,-70,-235)),1,5,12⟩
/-- Rotation entry 3749 in the three-prime certificates modulo 17. -/
def o17_3749 : Panels.Entry := ⟨((-229,22,-110),(-110,5,230),(-22,-254,-5)),4,4,9⟩
/-- Rotation entry 3750 in the three-prime certificates modulo 17. -/
def o17_3750 : Panels.Entry := ⟨((-245,-70,10),(-62,230,91),(-34,85,-238)),3,3,9⟩
/-- Rotation entry 3751 in the three-prime certificates modulo 17. -/
def o17_3751 : Panels.Entry := ⟨((155,-170,110),(110,187,134),(-170,-34,187)),3,6,3⟩
/-- Rotation entry 3752 in the three-prime certificates modulo 17. -/
def o17_3752 : Panels.Entry := ⟨((155,-70,-190),(110,230,5),(-170,85,-170)),1,0,14⟩
/-- Rotation entry 3753 in the three-prime certificates modulo 17. -/
def o17_3753 : Panels.Entry := ⟨((-225,0,120),(72,204,135),(96,-153,180)),0,4,3⟩
/-- Rotation entry 3754 in the three-prime certificates modulo 17. -/
def o17_3754 : Panels.Entry := ⟨((-59,-238,70),(70,-85,-230),(-238,34,-85)),3,4,3⟩
/-- Rotation entry 3755 in the three-prime certificates modulo 17. -/
def o17_3755 : Panels.Entry := ⟨((-37,34,-250),(-166,187,50),(-190,-170,5)),3,1,3⟩
/-- Rotation entry 3756 in the three-prime certificates modulo 17. -/
def o17_3756 : Panels.Entry := ⟨((15,-180,-180),(252,-15,36),(-36,-180,177)),0,2,8⟩
/-- Rotation entry 3757 in the three-prime certificates modulo 17. -/
def o17_3757 : Panels.Entry := ⟨((-135,-180,120),(-216,120,-63),(12,135,216)),0,2,15⟩
/-- Rotation entry 3758 in the three-prime certificates modulo 17. -/
def o17_3758 : Panels.Entry := ⟨((-153,-180,96),(0,120,225),(-204,135,-72)),0,2,18⟩
/-- Rotation entry 3759 in the three-prime certificates modulo 17. -/
def o17_3759 : Panels.Entry := ⟨((-245,-70,10),(-62,230,91),(34,-85,238)),3,3,9⟩
/-- Rotation entry 3760 in the three-prime certificates modulo 17. -/
def o17_3760 : Panels.Entry := ⟨((-187,-134,110),(-34,187,170),(-170,110,-155)),3,4,18⟩
/-- Rotation entry 3761 in the three-prime certificates modulo 17. -/
def o17_3761 : Panels.Entry := ⟨((5,-230,110),(250,26,43),(50,-107,-226)),3,5,8⟩
/-- Rotation entry 3762 in the three-prime certificates modulo 17. -/
def o17_3762 : Panels.Entry := ⟨((-59,-238,-70),(238,-34,-85),(70,-85,230)),4,4,2⟩
/-- Rotation entry 3763 in the three-prime certificates modulo 17. -/
def o17_3763 : Panels.Entry := ⟨((-85,-170,-170),(194,58,-155),(142,-181,110)),4,4,12⟩
/-- Rotation entry 3764 in the three-prime certificates modulo 17. -/
def o17_3764 : Panels.Entry := ⟨((-107,-230,-26),(-226,110,-43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 3765 in the three-prime certificates modulo 17. -/
def o17_3765 : Panels.Entry := ⟨((-133,-106,190),(-206,133,-70),(70,190,155)),2,4,9⟩
/-- Rotation entry 3766 in the three-prime certificates modulo 17. -/
def o17_3766 : Panels.Entry := ⟨((-135,-204,-72),(180,-153,96),(-120,0,225)),0,5,2⟩
/-- Rotation entry 3767 in the three-prime certificates modulo 17. -/
def o17_3767 : Panels.Entry := ⟨((5,-226,-118),(-170,85,-170),(190,82,-149)),1,5,14⟩
/-- Rotation entry 3768 in the three-prime certificates modulo 17. -/
def o17_3768 : Panels.Entry := ⟨((85,-34,238),(170,-170,-85),(-170,-187,34)),3,5,0⟩
/-- Rotation entry 3769 in the three-prime certificates modulo 17. -/
def o17_3769 : Panels.Entry := ⟨((-91,-230,62),(10,-70,-245),(238,-85,34)),3,2,9⟩
/-- Rotation entry 3770 in the three-prime certificates modulo 17. -/
def o17_3770 : Panels.Entry := ⟨((5,-22,254),(110,-229,-22),(-230,-110,-5)),1,5,13⟩
/-- Rotation entry 3771 in the three-prime certificates modulo 17. -/
def o17_3771 : Panels.Entry := ⟨((225,-96,72),(120,180,-135),(0,153,204)),0,5,9⟩
/-- Rotation entry 3772 in the three-prime certificates modulo 17. -/
def o17_3772 : Panels.Entry := ⟨((-85,-70,230),(-238,59,-70),(34,238,85)),1,4,18⟩
/-- Rotation entry 3773 in the three-prime certificates modulo 17. -/
def o17_3773 : Panels.Entry := ⟨((187,166,50),(-170,190,5),(-34,-37,250)),2,1,17⟩
/-- Rotation entry 3774 in the three-prime certificates modulo 17. -/
def o17_3774 : Panels.Entry := ⟨((-85,-82,226),(-170,190,5),(170,149,118)),2,6,17⟩
/-- Rotation entry 3775 in the three-prime certificates modulo 17. -/
def o17_3775 : Panels.Entry := ⟨((85,-170,170),(226,118,5),(-82,149,190)),2,1,9⟩
/-- Rotation entry 3776 in the three-prime certificates modulo 17. -/
def o17_3776 : Panels.Entry := ⟨((245,-10,70),(62,-91,-230),(34,238,-85)),2,4,11⟩
/-- Rotation entry 3777 in the three-prime certificates modulo 17. -/
def o17_3777 : Panels.Entry := ⟨((-155,70,190),(-14,235,-98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 3778 in the three-prime certificates modulo 17. -/
def o17_3778 : Panels.Entry := ⟨((-155,-170,110),(-190,170,-5),(70,85,230)),2,0,2⟩
/-- Rotation entry 3779 in the three-prime certificates modulo 17. -/
def o17_3779 : Panels.Entry := ⟨((85,70,230),(170,155,-110),(170,-190,-5)),2,0,17⟩
/-- Rotation entry 3780 in the three-prime certificates modulo 17. -/
def o17_3780 : Panels.Entry := ⟨((-5,110,230),(50,226,-107),(-250,43,-26)),4,5,6⟩
/-- Rotation entry 3781 in the three-prime certificates modulo 17. -/
def o17_3781 : Panels.Entry := ⟨((225,72,96),(120,-135,-180),(0,-204,153)),0,5,12⟩
/-- Rotation entry 3782 in the three-prime certificates modulo 17. -/
def o17_3782 : Panels.Entry := ⟨((149,-118,170),(190,-5,-170),(-82,-226,-85)),1,1,4⟩
/-- Rotation entry 3783 in the three-prime certificates modulo 17. -/
def o17_3783 : Panels.Entry := ⟨((187,-110,134),(34,-170,-187),(170,155,-110)),2,3,17⟩
/-- Rotation entry 3784 in the three-prime certificates modulo 17. -/
def o17_3784 : Panels.Entry := ⟨((-5,-170,190),(50,-187,-166),(-250,-34,-37)),1,5,2⟩
/-- Rotation entry 3785 in the three-prime certificates modulo 17. -/
def o17_3785 : Panels.Entry := ⟨((107,26,230),(226,43,-110),(-50,250,-5)),1,1,5⟩
/-- Rotation entry 3786 in the three-prime certificates modulo 17. -/
def o17_3786 : Panels.Entry := ⟨((-133,-70,206),(-106,-190,-133),(-190,155,-70)),1,2,7⟩
/-- Rotation entry 3787 in the three-prime certificates modulo 17. -/
def o17_3787 : Panels.Entry := ⟨((-149,190,82),(170,170,-85),(118,-5,226)),1,3,7⟩
/-- Rotation entry 3788 in the three-prime certificates modulo 17. -/
def o17_3788 : Panels.Entry := ⟨((43,-110,226),(-26,-230,-107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 3789 in the three-prime certificates modulo 17. -/
def o17_3789 : Panels.Entry := ⟨((5,170,190),(226,85,-82),(-118,170,-149)),2,2,3⟩
/-- Rotation entry 3790 in the three-prime certificates modulo 17. -/
def o17_3790 : Panels.Entry := ⟨((107,50,226),(230,5,-110),(26,-250,43)),2,2,9⟩
/-- Rotation entry 3791 in the three-prime certificates modulo 17. -/
def o17_3791 : Panels.Entry := ⟨((5,50,250),(230,107,-26),(110,-226,43)),2,6,10⟩
/-- Rotation entry 3792 in the three-prime certificates modulo 17. -/
def o17_3792 : Panels.Entry := ⟨((-155,170,110),(58,170,-181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 3793 in the three-prime certificates modulo 17. -/
def o17_3793 : Panels.Entry := ⟨((-235,70,70),(-98,-190,-139),(14,-155,202)),4,2,5⟩
/-- Rotation entry 3794 in the three-prime certificates modulo 17. -/
def o17_3794 : Panels.Entry := ⟨((-5,22,254),(230,110,-5),(-110,229,-22)),2,6,14⟩
/-- Rotation entry 3795 in the three-prime certificates modulo 17. -/
def o17_3795 : Panels.Entry := ⟨((-5,-50,250),(-230,-107,-26),(110,-226,-43)),1,5,9⟩
/-- Rotation entry 3796 in the three-prime certificates modulo 17. -/
def o17_3796 : Panels.Entry := ⟨((-85,82,226),(170,-149,118),(-170,-190,5)),4,5,18⟩
/-- Rotation entry 3797 in the three-prime certificates modulo 17. -/
def o17_3797 : Panels.Entry := ⟨((-187,110,134),(34,-170,187),(-170,-155,-110)),1,2,18⟩
/-- Rotation entry 3798 in the three-prime certificates modulo 17. -/
def o17_3798 : Panels.Entry := ⟨((-197,-154,50),(-70,10,-245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 3799 in the three-prime certificates modulo 17. -/
def o17_3799 : Panels.Entry := ⟨((-43,-26,250),(-110,230,5),(226,107,50)),4,4,11⟩
/-- Rotation entry 3800 in the three-prime certificates modulo 17. -/
def o17_3800 : Panels.Entry := ⟨((59,-238,70),(-70,-85,-230),(-238,-34,85)),2,1,2⟩
/-- Rotation entry 3801 in the three-prime certificates modulo 17. -/
def o17_3801 : Panels.Entry := ⟨((-181,58,170),(-110,155,-170),(-142,-194,-85)),3,4,4⟩
/-- Rotation entry 3802 in the three-prime certificates modulo 17. -/
def o17_3802 : Panels.Entry := ⟨((-229,-22,110),(22,-254,-5),(110,5,230)),1,1,16⟩
/-- Rotation entry 3803 in the three-prime certificates modulo 17. -/
def o17_3803 : Panels.Entry := ⟨((5,170,-190),(-118,170,149),(-226,-85,-82)),1,3,2⟩
/-- Rotation entry 3804 in the three-prime certificates modulo 17. -/
def o17_3804 : Panels.Entry := ⟨((-5,190,-170),(-118,149,170),(-226,-82,-85)),1,4,1⟩
/-- Rotation entry 3805 in the three-prime certificates modulo 17. -/
def o17_3805 : Panels.Entry := ⟨((155,194,-58),(-110,142,181),(-170,85,-170)),1,5,6⟩
/-- Rotation entry 3806 in the three-prime certificates modulo 17. -/
def o17_3806 : Panels.Entry := ⟨((149,-118,-170),(190,-5,170),(82,226,-85)),2,1,4⟩
/-- Rotation entry 3807 in the three-prime certificates modulo 17. -/
def o17_3807 : Panels.Entry := ⟨((203,50,-146),(154,-50,197),(10,-245,-70)),2,2,11⟩
/-- Rotation entry 3808 in the three-prime certificates modulo 17. -/
def o17_3808 : Panels.Entry := ⟨((91,-10,-238),(62,-245,34),(-230,-70,-85)),4,3,4⟩
/-- Rotation entry 3809 in the three-prime certificates modulo 17. -/
def o17_3809 : Panels.Entry := ⟨((107,-26,-230),(-50,-250,5),(-226,43,-110)),4,4,8⟩
/-- Rotation entry 3810 in the three-prime certificates modulo 17. -/
def o17_3810 : Panels.Entry := ⟨((85,-34,-238),(-70,-245,10),(-230,62,-91)),4,6,5⟩
/-- Rotation entry 3811 in the three-prime certificates modulo 17. -/
def o17_3811 : Panels.Entry := ⟨((149,118,-170),(82,-226,-85),(-190,-5,-170)),4,4,1⟩
/-- Rotation entry 3812 in the three-prime certificates modulo 17. -/
def o17_3812 : Panels.Entry := ⟨((-181,58,-170),(-110,155,170),(142,194,-85)),4,4,4⟩
/-- Rotation entry 3813 in the three-prime certificates modulo 17. -/
def o17_3813 : Panels.Entry := ⟨((-5,-170,-190),(-110,-170,155),(230,-85,70)),2,0,3⟩
/-- Rotation entry 3814 in the three-prime certificates modulo 17. -/
def o17_3814 : Panels.Entry := ⟨((203,154,-10),(146,-197,-70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 3815 in the three-prime certificates modulo 17. -/
def o17_3815 : Panels.Entry := ⟨((245,-70,10),(70,235,-70),(-10,-70,-245)),2,0,16⟩
/-- Rotation entry 3816 in the three-prime certificates modulo 17. -/
def o17_3816 : Panels.Entry := ⟨((-225,120,0),(96,180,153),(72,135,-204)),0,2,4⟩
/-- Rotation entry 3817 in the three-prime certificates modulo 17. -/
def o17_3817 : Panels.Entry := ⟨((-135,216,-12),(180,120,135),(120,63,-216)),0,5,6⟩
/-- Rotation entry 3818 in the three-prime certificates modulo 17. -/
def o17_3818 : Panels.Entry := ⟨((-135,12,-216),(-120,-216,63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 3819 in the three-prime certificates modulo 17. -/
def o17_3819 : Panels.Entry := ⟨((197,50,-154),(70,-245,10),(-146,-50,-203)),1,2,8⟩
/-- Rotation entry 3820 in the three-prime certificates modulo 17. -/
def o17_3820 : Panels.Entry := ⟨((-5,190,-170),(110,155,170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 3821 in the three-prime certificates modulo 17. -/
def o17_3821 : Panels.Entry := ⟨((-153,0,-204),(-180,-120,135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 3822 in the three-prime certificates modulo 17. -/
def o17_3822 : Panels.Entry := ⟨((-37,-190,-166),(250,-5,-50),(-34,170,-187)),1,2,11⟩
/-- Rotation entry 3823 in the three-prime certificates modulo 17. -/
def o17_3823 : Panels.Entry := ⟨((-155,-110,-170),(194,-142,-85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 3824 in the three-prime certificates modulo 17. -/
def o17_3824 : Panels.Entry := ⟨((-5,118,-226),(-190,149,82),(170,170,85)),2,5,15⟩
/-- Rotation entry 3825 in the three-prime certificates modulo 17. -/
def o17_3825 : Panels.Entry := ⟨((-85,34,-238),(-70,238,59),(-230,-85,70)),3,5,2⟩
/-- Rotation entry 3826 in the three-prime certificates modulo 17. -/
def o17_3826 : Panels.Entry := ⟨((155,-170,-110),(-110,-187,134),(-170,-34,-187)),4,5,2⟩
/-- Rotation entry 3827 in the three-prime certificates modulo 17. -/
def o17_3827 : Panels.Entry := ⟨((5,-170,-190),(230,85,-70),(-110,170,-155)),3,0,2⟩
/-- Rotation entry 3828 in the three-prime certificates modulo 17. -/
def o17_3828 : Panels.Entry := ⟨((-155,-14,-202),(-70,-235,70),(-190,98,139)),2,5,16⟩
/-- Rotation entry 3829 in the three-prime certificates modulo 17. -/
def o17_3829 : Panels.Entry := ⟨((-155,70,-190),(-70,206,133),(-190,-133,106)),2,5,13⟩
/-- Rotation entry 3830 in the three-prime certificates modulo 17. -/
def o17_3830 : Panels.Entry := ⟨((-39,0,-252),(0,255,0),(-252,0,39)),0,2,2⟩
/-- Rotation entry 3831 in the three-prime certificates modulo 17. -/
def o17_3831 : Panels.Entry := ⟨((-85,-82,-226),(-170,190,-5),(-170,-149,118)),1,5,18⟩
/-- Rotation entry 3832 in the three-prime certificates modulo 17. -/
def o17_3832 : Panels.Entry := ⟨((245,-70,-10),(-62,-230,91),(-34,-85,-238)),1,3,15⟩
/-- Rotation entry 3833 in the three-prime certificates modulo 17. -/
def o17_3833 : Panels.Entry := ⟨((85,142,-194),(-170,181,58),(-170,-110,-155)),1,5,17⟩
/-- Rotation entry 3834 in the three-prime certificates modulo 17. -/
def o17_3834 : Panels.Entry := ⟨((197,-154,-50),(146,203,-50),(-70,-10,-245)),2,1,7⟩
/-- Rotation entry 3835 in the three-prime certificates modulo 17. -/
def o17_3835 : Panels.Entry := ⟨((-149,82,-190),(-118,-226,-5),(170,-85,-170)),2,4,5⟩
/-- Rotation entry 3836 in the three-prime certificates modulo 17. -/
def o17_3836 : Panels.Entry := ⟨((187,-34,-170),(134,187,110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 3837 in the three-prime certificates modulo 17. -/
def o17_3837 : Panels.Entry := ⟨((85,70,-230),(238,10,91),(-34,245,62)),1,3,18⟩
/-- Rotation entry 3838 in the three-prime certificates modulo 17. -/
def o17_3838 : Panels.Entry := ⟨((-133,106,-190),(206,133,-70),(70,-190,-155)),3,1,16⟩
/-- Rotation entry 3839 in the three-prime certificates modulo 17. -/
def o17_3839 : Panels.Entry := ⟨((-85,34,-238),(-70,-245,-10),(-230,62,91)),3,5,6⟩
/-- Rotation entry 3840 in the three-prime certificates modulo 17. -/
def o17_3840 : Panels.Entry := ⟨((-5,-50,-250),(-190,-166,37),(170,-187,34)),2,5,10⟩
/-- Rotation entry 3841 in the three-prime certificates modulo 17. -/
def o17_3841 : Panels.Entry := ⟨((-5,-110,-230),(254,-22,5),(22,229,-110)),1,4,7⟩
/-- Rotation entry 3842 in the three-prime certificates modulo 17. -/
def o17_3842 : Panels.Entry := ⟨((-197,-70,-146),(-154,10,203),(-50,245,-50)),3,2,15⟩
/-- Rotation entry 3843 in the three-prime certificates modulo 17. -/
def o17_3843 : Panels.Entry := ⟨((-37,166,-190),(250,50,-5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 3844 in the three-prime certificates modulo 17. -/
def o17_3844 : Panels.Entry := ⟨((-245,70,10),(-50,-197,154),(-50,-146,-203)),1,5,15⟩
/-- Rotation entry 3845 in the three-prime certificates modulo 17. -/
def o17_3845 : Panels.Entry := ⟨((-181,-142,-110),(58,-194,155),(-170,85,170)),2,4,13⟩
/-- Rotation entry 3846 in the three-prime certificates modulo 17. -/
def o17_3846 : Panels.Entry := ⟨((59,70,-238),(238,-85,34),(70,230,85)),3,2,1⟩
/-- Rotation entry 3847 in the three-prime certificates modulo 17. -/
def o17_3847 : Panels.Entry := ⟨((-59,70,-238),(-238,-85,34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 3848 in the three-prime certificates modulo 17. -/
def o17_3848 : Panels.Entry := ⟨((-139,-70,-202),(190,70,-155),(-98,235,-14)),1,2,6⟩
/-- Rotation entry 3849 in the three-prime certificates modulo 17. -/
def o17_3849 : Panels.Entry := ⟨((255,0,0),(0,-255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 3850 in the three-prime certificates modulo 17. -/
def o17_3850 : Panels.Entry := ⟨((153,0,-204),(-204,0,-153),(0,255,0)),0,3,0⟩
/-- Rotation entry 3851 in the three-prime certificates modulo 17. -/
def o17_3851 : Panels.Entry := ⟨((187,-34,-170),(-170,-85,-170),(-34,238,-85)),3,1,0⟩
/-- Rotation entry 3852 in the three-prime certificates modulo 17. -/
def o17_3852 : Panels.Entry := ⟨((155,-190,-70),(-170,-170,85),(-110,-5,-230)),1,0,16⟩
/-- Rotation entry 3853 in the three-prime certificates modulo 17. -/
def o17_3853 : Panels.Entry := ⟨((155,-70,190),(-110,-230,5),(170,-85,-170)),2,0,13⟩
/-- Rotation entry 3854 in the three-prime certificates modulo 17. -/
def o17_3854 : Panels.Entry := ⟨((135,-204,-72),(-180,-153,96),(-120,0,-225)),0,5,3⟩
/-- Rotation entry 3855 in the three-prime certificates modulo 17. -/
def o17_3855 : Panels.Entry := ⟨((225,-72,96),(-120,-135,180),(0,-204,-153)),0,6,14⟩
/-- Rotation entry 3856 in the three-prime certificates modulo 17. -/
def o17_3856 : Panels.Entry := ⟨((255,0,0),(0,108,231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 3857 in the three-prime certificates modulo 17. -/
def o17_3857 : Panels.Entry := ⟨((149,-118,170),(-82,-226,-85),(190,-5,-170)),1,1,4⟩
/-- Rotation entry 3858 in the three-prime certificates modulo 17. -/
def o17_3858 : Panels.Entry := ⟨((85,-170,-170),(-226,-118,5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 3859 in the three-prime certificates modulo 17. -/
def o17_3859 : Panels.Entry := ⟨((91,-62,-230),(-238,-34,-85),(-10,245,-70)),1,1,12⟩
/-- Rotation entry 3860 in the three-prime certificates modulo 17. -/
def o17_3860 : Panels.Entry := ⟨((139,190,-98),(70,70,235),(202,-155,-14)),1,2,12⟩
/-- Rotation entry 3861 in the three-prime certificates modulo 17. -/
def o17_3861 : Panels.Entry := ⟨((245,62,-34),(-70,230,-85),(10,91,238)),1,5,4⟩
/-- Rotation entry 3862 in the three-prime certificates modulo 17. -/
def o17_3862 : Panels.Entry := ⟨((235,14,-98),(-70,202,-139),(70,155,190)),3,5,11⟩
/-- Rotation entry 3863 in the three-prime certificates modulo 17. -/
def o17_3863 : Panels.Entry := ⟨((155,70,-190),(70,206,133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 3864 in the three-prime certificates modulo 17. -/
def o17_3864 : Panels.Entry := ⟨((155,-110,-170),(-194,-142,-85),(-58,181,-170)),4,1,1⟩
/-- Rotation entry 3865 in the three-prime certificates modulo 17. -/
def o17_3865 : Panels.Entry := ⟨((203,154,10),(-50,50,245),(146,-197,70)),4,1,14⟩
/-- Rotation entry 3866 in the three-prime certificates modulo 17. -/
def o17_3866 : Panels.Entry := ⟨((-5,-226,-118),(-170,-85,170),(190,-82,149)),4,5,11⟩
/-- Rotation entry 3867 in the three-prime certificates modulo 17. -/
def o17_3867 : Panels.Entry := ⟨((-5,-118,-226),(-170,170,-85),(190,149,-82)),4,6,9⟩
/-- Rotation entry 3868 in the three-prime certificates modulo 17. -/
def o17_3868 : Panels.Entry := ⟨((245,10,70),(-50,203,146),(-50,-154,197)),4,6,13⟩
/-- Rotation entry 3869 in the three-prime certificates modulo 17. -/
def o17_3869 : Panels.Entry := ⟨((153,204,0),(0,0,255),(204,-153,0)),0,1,0⟩
/-- Rotation entry 3870 in the three-prime certificates modulo 17. -/
def o17_3870 : Panels.Entry := ⟨((235,70,70),(-70,245,-10),(-70,-10,245)),1,0,8⟩
/-- Rotation entry 3871 in the three-prime certificates modulo 17. -/
def o17_3871 : Panels.Entry := ⟨((-5,-50,-250),(50,245,-50),(250,-50,5)),2,0,10⟩
/-- Rotation entry 3872 in the three-prime certificates modulo 17. -/
def o17_3872 : Panels.Entry := ⟨((155,-58,194),(-170,-170,85),(110,-181,-142)),1,6,7⟩
/-- Rotation entry 3873 in the three-prime certificates modulo 17. -/
def o17_3873 : Panels.Entry := ⟨((85,170,-170),(-170,170,85),(170,85,170)),3,0,0⟩
/-- Rotation entry 3874 in the three-prime certificates modulo 17. -/
def o17_3874 : Panels.Entry := ⟨((135,-120,180),(120,-135,-180),(180,180,-15)),0,0,12⟩
/-- Rotation entry 3875 in the three-prime certificates modulo 17. -/
def o17_3875 : Panels.Entry := ⟨((135,72,-204),(180,96,153),(120,-225,0)),0,5,1⟩
/-- Rotation entry 3876 in the three-prime certificates modulo 17. -/
def o17_3876 : Panels.Entry := ⟨((-15,36,-252),(180,180,15),(180,-177,-36)),0,5,11⟩
/-- Rotation entry 3877 in the three-prime certificates modulo 17. -/
def o17_3877 : Panels.Entry := ⟨((245,50,-50),(70,-146,197),(10,-203,-154)),2,5,6⟩
/-- Rotation entry 3878 in the three-prime certificates modulo 17. -/
def o17_3878 : Panels.Entry := ⟨((155,194,58),(110,-142,181),(170,-85,-170)),2,6,5⟩
/-- Rotation entry 3879 in the three-prime certificates modulo 17. -/
def o17_3879 : Panels.Entry := ⟨((85,-34,-238),(-170,-187,-34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 3880 in the three-prime certificates modulo 17. -/
def o17_3880 : Panels.Entry := ⟨((245,-10,-70),(10,-245,70),(-70,-70,-235)),1,0,12⟩
/-- Rotation entry 3881 in the three-prime certificates modulo 17. -/
def o17_3881 : Panels.Entry := ⟨((245,-10,70),(10,-245,-70),(70,70,-235)),2,0,11⟩
/-- Rotation entry 3882 in the three-prime certificates modulo 17. -/
def o17_3882 : Panels.Entry := ⟨((-85,-34,-238),(170,170,-85),(170,-187,-34)),1,6,0⟩
/-- Rotation entry 3883 in the three-prime certificates modulo 17. -/
def o17_3883 : Panels.Entry := ⟨((225,0,-120),(120,0,225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 3884 in the three-prime certificates modulo 17. -/
def o17_3884 : Panels.Entry := ⟨((15,36,-252),(-180,180,15),(180,177,36)),0,5,14⟩
/-- Rotation entry 3885 in the three-prime certificates modulo 17. -/
def o17_3885 : Panels.Entry := ⟨((-107,-26,-230),(-50,250,-5),(226,43,-110)),1,1,5⟩
/-- Rotation entry 3886 in the three-prime certificates modulo 17. -/
def o17_3886 : Panels.Entry := ⟨((133,70,-206),(-190,155,-70),(106,190,133)),1,2,7⟩
/-- Rotation entry 3887 in the three-prime certificates modulo 17. -/
def o17_3887 : Panels.Entry := ⟨((187,-110,-134),(170,155,110),(34,-170,187)),1,2,18⟩
/-- Rotation entry 3888 in the three-prime certificates modulo 17. -/
def o17_3888 : Panels.Entry := ⟨((59,-238,70),(-70,-85,-230),(238,34,-85)),2,1,2⟩
/-- Rotation entry 3889 in the three-prime certificates modulo 17. -/
def o17_3889 : Panels.Entry := ⟨((85,-170,170),(-226,-118,-5),(82,-149,-190)),2,1,9⟩
/-- Rotation entry 3890 in the three-prime certificates modulo 17. -/
def o17_3890 : Panels.Entry := ⟨((5,-110,-230),(-254,-22,5),(-22,229,-110)),4,1,6⟩
/-- Rotation entry 3891 in the three-prime certificates modulo 17. -/
def o17_3891 : Panels.Entry := ⟨((235,-70,-70),(98,190,139),(14,-155,202)),4,2,5⟩
/-- Rotation entry 3892 in the three-prime certificates modulo 17. -/
def o17_3892 : Panels.Entry := ⟨((155,-58,-194),(170,170,85),(110,-181,142)),2,5,8⟩
/-- Rotation entry 3893 in the three-prime certificates modulo 17. -/
def o17_3893 : Panels.Entry := ⟨((5,230,-110),(-170,85,170),(190,70,155)),2,0,5⟩
/-- Rotation entry 3894 in the three-prime certificates modulo 17. -/
def o17_3894 : Panels.Entry := ⟨((15,180,-180),(-36,180,177),(252,15,36)),0,2,6⟩
/-- Rotation entry 3895 in the three-prime certificates modulo 17. -/
def o17_3895 : Panels.Entry := ⟨((135,180,-120),(-216,120,-63),(12,135,216)),0,2,15⟩
/-- Rotation entry 3896 in the three-prime certificates modulo 17. -/
def o17_3896 : Panels.Entry := ⟨((135,-180,-120),(-72,96,-225),(204,153,0)),0,4,9⟩
/-- Rotation entry 3897 in the three-prime certificates modulo 17. -/
def o17_3897 : Panels.Entry := ⟨((135,216,-12),(-180,120,135),(120,-63,216)),0,5,7⟩
/-- Rotation entry 3898 in the three-prime certificates modulo 17. -/
def o17_3898 : Panels.Entry := ⟨((91,238,10),(62,-34,245),(230,-85,-70)),1,1,2⟩
/-- Rotation entry 3899 in the three-prime certificates modulo 17. -/
def o17_3899 : Panels.Entry := ⟨((187,34,-170),(-110,-170,-155),(-134,187,-110)),1,4,2⟩
/-- Rotation entry 3900 in the three-prime certificates modulo 17. -/
def o17_3900 : Panels.Entry := ⟨((85,70,-230),(-238,59,-70),(34,238,85)),1,4,18⟩
/-- Rotation entry 3901 in the three-prime certificates modulo 17. -/
def o17_3901 : Panels.Entry := ⟨((245,-70,-10),(-50,-146,-203),(50,197,-154)),1,5,15⟩
/-- Rotation entry 3902 in the three-prime certificates modulo 17. -/
def o17_3902 : Panels.Entry := ⟨((85,238,-34),(-70,59,238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 3903 in the three-prime certificates modulo 17. -/
def o17_3903 : Panels.Entry := ⟨((187,-34,170),(-34,238,85),(-170,-85,170)),4,1,0⟩
/-- Rotation entry 3904 in the three-prime certificates modulo 17. -/
def o17_3904 : Panels.Entry := ⟨((155,110,170),(-190,5,170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 3905 in the three-prime certificates modulo 17. -/
def o17_3905 : Panels.Entry := ⟨((225,72,96),(0,204,-153),(-120,135,180)),0,5,12⟩
/-- Rotation entry 3906 in the three-prime certificates modulo 17. -/
def o17_3906 : Panels.Entry := ⟨((255,0,0),(0,108,-231),(0,231,108)),0,5,18⟩
/-- Rotation entry 3907 in the three-prime certificates modulo 17. -/
def o17_3907 : Panels.Entry := ⟨((245,50,50),(-10,203,-154),(-70,146,197)),1,6,5⟩
/-- Rotation entry 3908 in the three-prime certificates modulo 17. -/
def o17_3908 : Panels.Entry := ⟨((155,-170,-110),(58,170,-181),(194,85,142)),4,2,2⟩
/-- Rotation entry 3909 in the three-prime certificates modulo 17. -/
def o17_3909 : Panels.Entry := ⟨((5,-170,190),(-50,-187,-166),(250,-34,-37)),4,5,3⟩
/-- Rotation entry 3910 in the three-prime certificates modulo 17. -/
def o17_3910 : Panels.Entry := ⟨((-5,-190,170),(-50,-166,-187),(250,-37,-34)),4,6,4⟩
/-- Rotation entry 3911 in the three-prime certificates modulo 17. -/
def o17_3911 : Panels.Entry := ⟨((155,70,190),(-190,133,106),(-70,-206,133)),4,6,11⟩
/-- Rotation entry 3912 in the three-prime certificates modulo 17. -/
def o17_3912 : Panels.Entry := ⟨((235,14,98),(70,155,-190),(-70,202,139)),4,6,12⟩
/-- Rotation entry 3913 in the three-prime certificates modulo 17. -/
def o17_3913 : Panels.Entry := ⟨((-85,170,170),(238,34,85),(34,187,-170)),1,1,0⟩
/-- Rotation entry 3914 in the three-prime certificates modulo 17. -/
def o17_3914 : Panels.Entry := ⟨((-85,238,34),(170,85,-170),(-170,-34,-187)),4,5,0⟩
/-- Rotation entry 3915 in the three-prime certificates modulo 17. -/
def o17_3915 : Panels.Entry := ⟨((-15,180,180),(180,135,-120),(-180,120,-135)),0,0,8⟩
/-- Rotation entry 3916 in the three-prime certificates modulo 17. -/
def o17_3916 : Panels.Entry := ⟨((-135,120,-180),(-12,-216,-135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 3917 in the three-prime certificates modulo 17. -/
def o17_3917 : Panels.Entry := ⟨((-135,120,180),(204,0,153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 3918 in the three-prime certificates modulo 17. -/
def o17_3918 : Panels.Entry := ⟨((-85,-70,230),(238,10,91),(-34,245,62)),1,3,18⟩
/-- Rotation entry 3919 in the three-prime certificates modulo 17. -/
def o17_3919 : Panels.Entry := ⟨((-85,230,-70),(238,91,10),(-34,62,245)),1,4,17⟩
/-- Rotation entry 3920 in the three-prime certificates modulo 17. -/
def o17_3920 : Panels.Entry := ⟨((-245,-50,-50),(-10,-154,203),(-70,197,146)),1,5,5⟩
/-- Rotation entry 3921 in the three-prime certificates modulo 17. -/
def o17_3921 : Panels.Entry := ⟨((5,230,110),(50,107,-226),(-250,26,-43)),1,6,6⟩
/-- Rotation entry 3922 in the three-prime certificates modulo 17. -/
def o17_3922 : Panels.Entry := ⟨((-235,14,98),(-70,-202,-139),(70,-155,190)),1,6,13⟩
/-- Rotation entry 3923 in the three-prime certificates modulo 17. -/
def o17_3923 : Panels.Entry := ⟨((-155,-14,202),(190,-98,139),(70,235,70)),1,6,15⟩
/-- Rotation entry 3924 in the three-prime certificates modulo 17. -/
def o17_3924 : Panels.Entry := ⟨((-187,170,34),(166,190,-37),(-50,-5,-250)),2,2,6⟩
/-- Rotation entry 3925 in the three-prime certificates modulo 17. -/
def o17_3925 : Panels.Entry := ⟨((5,190,170),(118,149,-170),(-226,82,-85)),3,1,4⟩
/-- Rotation entry 3926 in the three-prime certificates modulo 17. -/
def o17_3926 : Panels.Entry := ⟨((-187,34,170),(166,-37,190),(50,250,5)),3,1,7⟩
/-- Rotation entry 3927 in the three-prime certificates modulo 17. -/
def o17_3927 : Panels.Entry := ⟨((-107,230,-26),(50,-5,-250),(-226,-110,-43)),3,2,7⟩
/-- Rotation entry 3928 in the three-prime certificates modulo 17. -/
def o17_3928 : Panels.Entry := ⟨((-139,190,98),(202,155,-14),(-70,70,-235)),3,2,14⟩
/-- Rotation entry 3929 in the three-prime certificates modulo 17. -/
def o17_3929 : Panels.Entry := ⟨((-203,50,-146),(-10,-245,-70),(-154,-50,197)),3,3,14⟩
/-- Rotation entry 3930 in the three-prime certificates modulo 17. -/
def o17_3930 : Panels.Entry := ⟨((-37,34,250),(190,170,5),(-166,187,-50)),4,1,2⟩
/-- Rotation entry 3931 in the three-prime certificates modulo 17. -/
def o17_3931 : Panels.Entry := ⟨((-203,146,50),(154,197,50),(-10,70,-245)),4,1,10⟩
/-- Rotation entry 3932 in the three-prime certificates modulo 17. -/
def o17_3932 : Panels.Entry := ⟨((-245,-10,-70),(34,-238,-85),(-62,-91,230)),4,1,13⟩
/-- Rotation entry 3933 in the three-prime certificates modulo 17. -/
def o17_3933 : Panels.Entry := ⟨((-203,50,146),(154,50,197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 3934 in the three-prime certificates modulo 17. -/
def o17_3934 : Panels.Entry := ⟨((-91,10,238),(230,70,85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 3935 in the three-prime certificates modulo 17. -/
def o17_3935 : Panels.Entry := ⟨((-187,-50,166),(34,-250,-37),(170,-5,190)),4,3,17⟩
/-- Rotation entry 3936 in the three-prime certificates modulo 17. -/
def o17_3936 : Panels.Entry := ⟨((-197,-154,50),(70,-10,245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 3937 in the three-prime certificates modulo 17. -/
def o17_3937 : Panels.Entry := ⟨((-255,0,0),(0,-204,153),(0,153,204)),0,5,0⟩
/-- Rotation entry 3938 in the three-prime certificates modulo 17. -/
def o17_3938 : Panels.Entry := ⟨((-187,-170,34),(170,-170,85),(-34,85,238)),4,2,0⟩
/-- Rotation entry 3939 in the three-prime certificates modulo 17. -/
def o17_3939 : Panels.Entry := ⟨((-135,-120,180),(180,-180,15),(120,135,180)),0,0,13⟩
/-- Rotation entry 3940 in the three-prime certificates modulo 17. -/
def o17_3940 : Panels.Entry := ⟨((-245,70,10),(-70,-235,-70),(-10,-70,245)),1,0,15⟩
/-- Rotation entry 3941 in the three-prime certificates modulo 17. -/
def o17_3941 : Panels.Entry := ⟨((-85,230,70),(170,5,190),(170,110,-155)),2,0,18⟩
/-- Rotation entry 3942 in the three-prime certificates modulo 17. -/
def o17_3942 : Panels.Entry := ⟨((-245,50,-50),(-50,-250,-5),(-50,5,250)),3,0,7⟩
/-- Rotation entry 3943 in the three-prime certificates modulo 17. -/
def o17_3943 : Panels.Entry := ⟨((-245,-10,70),(70,-70,235),(10,245,70)),3,0,14⟩
/-- Rotation entry 3944 in the three-prime certificates modulo 17. -/
def o17_3944 : Panels.Entry := ⟨((-155,170,110),(-70,85,-230),(-190,-170,-5)),4,0,2⟩
/-- Rotation entry 3945 in the three-prime certificates modulo 17. -/
def o17_3945 : Panels.Entry := ⟨((-177,-36,180),(36,-252,-15),(180,15,180)),0,1,9⟩
/-- Rotation entry 3946 in the three-prime certificates modulo 17. -/
def o17_3946 : Panels.Entry := ⟨((-225,120,0),(-72,-135,-204),(-96,-180,153)),0,3,4⟩
/-- Rotation entry 3947 in the three-prime certificates modulo 17. -/
def o17_3947 : Panels.Entry := ⟨((63,120,216),(120,180,-135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 3948 in the three-prime certificates modulo 17. -/
def o17_3948 : Panels.Entry := ⟨((-231,108,0),(-108,-231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 3949 in the three-prime certificates modulo 17. -/
def o17_3949 : Panels.Entry := ⟨((-149,190,82),(118,-5,226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 3950 in the three-prime certificates modulo 17. -/
def o17_3950 : Panels.Entry := ⟨((-133,206,70),(-190,-70,-155),(106,133,-190)),2,1,5⟩
/-- Rotation entry 3951 in the three-prime certificates modulo 17. -/
def o17_3951 : Panels.Entry := ⟨((-155,-110,170),(194,-142,85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 3952 in the three-prime certificates modulo 17. -/
def o17_3952 : Panels.Entry := ⟨((-155,190,-70),(202,139,-70),(-14,-98,-235)),2,4,15⟩
/-- Rotation entry 3953 in the three-prime certificates modulo 17. -/
def o17_3953 : Panels.Entry := ⟨((-133,70,206),(-190,-155,-70),(106,-190,133)),3,2,5⟩
/-- Rotation entry 3954 in the three-prime certificates modulo 17. -/
def o17_3954 : Panels.Entry := ⟨((-155,170,-110),(194,85,-142),(-58,-170,-181)),3,3,3⟩
/-- Rotation entry 3955 in the three-prime certificates modulo 17. -/
def o17_3955 : Panels.Entry := ⟨((-155,-70,190),(-14,-235,-98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 3956 in the three-prime certificates modulo 17. -/
def o17_3956 : Panels.Entry := ⟨((-197,-70,146),(154,-10,203),(-50,245,50)),4,3,16⟩
/-- Rotation entry 3957 in the three-prime certificates modulo 17. -/
def o17_3957 : Panels.Entry := ⟨((-197,146,-70),(154,203,-10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 3958 in the three-prime certificates modulo 17. -/
def o17_3958 : Panels.Entry := ⟨((-85,170,-170),(34,-170,-187),(-238,-85,34)),2,3,0⟩
/-- Rotation entry 3959 in the three-prime certificates modulo 17. -/
def o17_3959 : Panels.Entry := ⟨((-203,154,-10),(146,197,70),(-50,-50,245)),2,4,12⟩
/-- Rotation entry 3960 in the three-prime certificates modulo 17. -/
def o17_3960 : Panels.Entry := ⟨((187,34,170),(34,238,-85),(-170,85,170)),2,4,0⟩
/-- Rotation entry 3961 in the three-prime certificates modulo 17. -/
def o17_3961 : Panels.Entry := ⟨((-203,-10,154),(146,70,197),(-50,245,-50)),3,3,15⟩
/-- Rotation entry 3962 in the three-prime certificates modulo 17. -/
def o17_3962 : Panels.Entry := ⟨((-135,180,-120),(180,15,-180),(-120,-180,-135)),0,0,10⟩
/-- Rotation entry 3963 in the three-prime certificates modulo 17. -/
def o17_3963 : Panels.Entry := ⟨((-135,-180,-120),(120,-180,135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 3964 in the three-prime certificates modulo 17. -/
def o17_3964 : Panels.Entry := ⟨((-153,-180,-96),(0,-120,225),(-204,135,72)),0,3,17⟩
/-- Rotation entry 3965 in the three-prime certificates modulo 17. -/
def o17_3965 : Panels.Entry := ⟨((-135,-12,216),(120,-216,63),(180,135,120)),0,6,7⟩
/-- Rotation entry 3966 in the three-prime certificates modulo 17. -/
def o17_3966 : Panels.Entry := ⟨((-203,10,154),(-50,-245,-50),(146,-70,197)),1,3,9⟩
/-- Rotation entry 3967 in the three-prime certificates modulo 17. -/
def o17_3967 : Panels.Entry := ⟨((-155,-170,-110),(110,-187,134),(-170,34,187)),1,5,3⟩
/-- Rotation entry 3968 in the three-prime certificates modulo 17. -/
def o17_3968 : Panels.Entry := ⟨((-155,-110,-170),(110,134,-187),(-170,187,34)),1,6,4⟩
/-- Rotation entry 3969 in the three-prime certificates modulo 17. -/
def o17_3969 : Panels.Entry := ⟨((-245,10,70),(50,-154,197),(50,203,146)),1,6,12⟩
/-- Rotation entry 3970 in the three-prime certificates modulo 17. -/
def o17_3970 : Panels.Entry := ⟨((-181,-58,-170),(142,-194,-85),(-110,-155,170)),2,1,1⟩
/-- Rotation entry 3971 in the three-prime certificates modulo 17. -/
def o17_3971 : Panels.Entry := ⟨((-187,-166,-50),(-34,-37,250),(-170,190,5)),2,1,17⟩
/-- Rotation entry 3972 in the three-prime certificates modulo 17. -/
def o17_3972 : Panels.Entry := ⟨((-155,-110,170),(170,-187,34),(110,134,187)),2,5,4⟩
/-- Rotation entry 3973 in the three-prime certificates modulo 17. -/
def o17_3973 : Panels.Entry := ⟨((-187,-50,-166),(-34,250,-37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 3974 in the three-prime certificates modulo 17. -/
def o17_3974 : Panels.Entry := ⟨((-155,170,-110),(170,34,-187),(110,187,134)),3,6,3⟩
/-- Rotation entry 3975 in the three-prime certificates modulo 17. -/
def o17_3975 : Panels.Entry := ⟨((-5,190,-170),(-110,-155,-170),(-230,70,85)),1,0,1⟩
/-- Rotation entry 3976 in the three-prime certificates modulo 17. -/
def o17_3976 : Panels.Entry := ⟨((-225,0,-120),(0,255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 3977 in the three-prime certificates modulo 17. -/
def o17_3977 : Panels.Entry := ⟨((-5,110,-230),(22,-229,-110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 3978 in the three-prime certificates modulo 17. -/
def o17_3978 : Panels.Entry := ⟨((-85,-70,-230),(170,-190,-5),(-170,-155,110)),2,0,17⟩
/-- Rotation entry 3979 in the three-prime certificates modulo 17. -/
def o17_3979 : Panels.Entry := ⟨((-225,0,120),(96,153,180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 3980 in the three-prime certificates modulo 17. -/
def o17_3980 : Panels.Entry := ⟨((-245,34,62),(-10,-238,91),(70,85,230)),2,5,2⟩
/-- Rotation entry 3981 in the three-prime certificates modulo 17. -/
def o17_3981 : Panels.Entry := ⟨((15,180,180),(-180,135,-120),(-180,-120,135)),0,0,5⟩
/-- Rotation entry 3982 in the three-prime certificates modulo 17. -/
def o17_3982 : Panels.Entry := ⟨((-153,96,-180),(204,72,-135),(0,-225,-120)),0,1,17⟩
/-- Rotation entry 3983 in the three-prime certificates modulo 17. -/
def o17_3983 : Panels.Entry := ⟨((-15,180,-180),(-36,-180,-177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 3984 in the three-prime certificates modulo 17. -/
def o17_3984 : Panels.Entry := ⟨((-181,58,-170),(110,-155,-170),(-142,-194,85)),4,4,4⟩
/-- Rotation entry 3985 in the three-prime certificates modulo 17. -/
def o17_3985 : Panels.Entry := ⟨((-197,146,-70),(154,203,-10),(50,-50,-245)),4,4,14⟩
/-- Rotation entry 3986 in the three-prime certificates modulo 17. -/
def o17_3986 : Panels.Entry := ⟨((85,230,-70),(238,-70,59),(-34,85,238)),4,2,17⟩
/-- Rotation entry 3987 in the three-prime certificates modulo 17. -/
def o17_3987 : Panels.Entry := ⟨((37,250,-34),(190,-5,170),(166,-50,-187)),2,2,4⟩
/-- Rotation entry 3988 in the three-prime certificates modulo 17. -/
def o17_3988 : Panels.Entry := ⟨((-85,170,170),(-70,155,-190),(-230,-110,-5)),1,0,13⟩
/-- Rotation entry 3989 in the three-prime certificates modulo 17. -/
def o17_3989 : Panels.Entry := ⟨((-177,36,-180),(180,-15,-180),(-36,-252,-15)),0,4,16⟩
/-- Rotation entry 3990 in the three-prime certificates modulo 17. -/
def o17_3990 : Panels.Entry := ⟨((-245,70,-10),(70,235,-70),(-10,-70,-245)),2,0,16⟩
/-- Rotation entry 3991 in the three-prime certificates modulo 17. -/
def o17_3991 : Panels.Entry := ⟨((-177,-36,-180),(36,-252,15),(-180,-15,180)),0,1,10⟩
/-- Rotation entry 3992 in the three-prime certificates modulo 17. -/
def o17_3992 : Panels.Entry := ⟨((-181,-142,110),(58,-194,-155),(170,-85,170)),1,4,14⟩
/-- Rotation entry 3993 in the three-prime certificates modulo 17. -/
def o17_3993 : Panels.Entry := ⟨((-235,70,-70),(-14,-202,-155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 3994 in the three-prime certificates modulo 17. -/
def o17_3994 : Panels.Entry := ⟨((85,230,70),(-170,110,-155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 3995 in the three-prime certificates modulo 17. -/
def o17_3995 : Panels.Entry := ⟨((-245,-70,-10),(10,-70,245),(-70,235,70)),4,0,10⟩
/-- Rotation entry 3996 in the three-prime certificates modulo 17. -/
def o17_3996 : Panels.Entry := ⟨((-63,216,120),(216,-12,135),(120,135,-180)),0,1,14⟩
/-- Rotation entry 3997 in the three-prime certificates modulo 17. -/
def o17_3997 : Panels.Entry := ⟨((85,-70,230),(238,59,-70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 3998 in the three-prime certificates modulo 17. -/
def o17_3998 : Panels.Entry := ⟨((-133,-206,70),(106,-133,-190),(190,-70,155)),4,4,7⟩
/-- Rotation entry 3999 in the three-prime certificates modulo 17. -/
def o17_3999 : Panels.Entry := ⟨((-177,-180,36),(-36,-15,-252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 4000 in the three-prime certificates modulo 17. -/
def o17_4000 : Panels.Entry := ⟨((-235,-70,70),(-70,245,10),(-70,-10,-245)),2,0,7⟩
/-- Rotation entry 4001 in the three-prime certificates modulo 17. -/
def o17_4001 : Panels.Entry := ⟨((-255,0,0),(0,225,120),(0,120,-225)),0,0,17⟩
/-- Rotation entry 4002 in the three-prime certificates modulo 17. -/
def o17_4002 : Panels.Entry := ⟨((-245,-50,50),(50,5,250),(-50,250,5)),2,0,6⟩
/-- Rotation entry 4003 in the three-prime certificates modulo 17. -/
def o17_4003 : Panels.Entry := ⟨((-5,-250,-50),(50,-50,245),(-250,-5,50)),3,0,13⟩
/-- Rotation entry 4004 in the three-prime certificates modulo 17. -/
def o17_4004 : Panels.Entry := ⟨((-235,70,70),(70,245,-10),(-70,10,-245)),4,0,5⟩
/-- Rotation entry 4005 in the three-prime certificates modulo 17. -/
def o17_4005 : Panels.Entry := ⟨((-153,0,-204),(96,225,-72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 4006 in the three-prime certificates modulo 17. -/
def o17_4006 : Panels.Entry := ⟨((-133,-106,-190),(206,-133,-70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 4007 in the three-prime certificates modulo 17. -/
def o17_4007 : Panels.Entry := ⟨((5,50,-250),(170,-187,-34),(-190,-166,-37)),1,6,9⟩
/-- Rotation entry 4008 in the three-prime certificates modulo 17. -/
def o17_4008 : Panels.Entry := ⟨((-149,190,-82),(118,-5,-226),(-170,-170,-85)),2,2,8⟩
/-- Rotation entry 4009 in the three-prime certificates modulo 17. -/
def o17_4009 : Panels.Entry := ⟨((-197,-50,-154),(146,50,-203),(70,-245,-10)),2,3,7⟩
/-- Rotation entry 4010 in the three-prime certificates modulo 17. -/
def o17_4010 : Panels.Entry := ⟨((-85,-238,34),(70,10,245),(-230,91,62)),2,6,7⟩
/-- Rotation entry 4011 in the three-prime certificates modulo 17. -/
def o17_4011 : Panels.Entry := ⟨((-107,-226,-50),(-26,-43,250),(-230,110,-5)),3,1,11⟩
/-- Rotation entry 4012 in the three-prime certificates modulo 17. -/
def o17_4012 : Panels.Entry := ⟨((-91,-230,62),(-10,70,245),(-238,85,-34)),3,2,9⟩
/-- Rotation entry 4013 in the three-prime certificates modulo 17. -/
def o17_4013 : Panels.Entry := ⟨((-139,-98,-190),(202,14,-155),(70,-235,70)),3,4,9⟩
/-- Rotation entry 4014 in the three-prime certificates modulo 17. -/
def o17_4014 : Panels.Entry := ⟨((-43,-26,-250),(110,-230,5),(-226,-107,50)),3,4,12⟩
/-- Rotation entry 4015 in the three-prime certificates modulo 17. -/
def o17_4015 : Panels.Entry := ⟨((-5,50,-250),(190,-166,-37),(-170,-187,-34)),4,6,16⟩
/-- Rotation entry 4016 in the three-prime certificates modulo 17. -/
def o17_4016 : Panels.Entry := ⟨((-5,-110,-230),(-22,-229,110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 4017 in the three-prime certificates modulo 17. -/
def o17_4017 : Panels.Entry := ⟨((-133,-106,190),(-70,-190,-155),(-206,133,-70)),2,4,9⟩
/-- Rotation entry 4018 in the three-prime certificates modulo 17. -/
def o17_4018 : Panels.Entry := ⟨((-133,190,-106),(-70,-155,-190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 4019 in the three-prime certificates modulo 17. -/
def o17_4019 : Panels.Entry := ⟨((85,-170,-170),(170,-85,170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 4020 in the three-prime certificates modulo 17. -/
def o17_4020 : Panels.Entry := ⟨((-63,-216,-120),(-216,-12,135),(-120,135,-180)),0,4,11⟩
/-- Rotation entry 4021 in the three-prime certificates modulo 17. -/
def o17_4021 : Panels.Entry := ⟨((-139,-202,70),(-190,155,70),(-98,-14,-235)),2,1,8⟩
/-- Rotation entry 4022 in the three-prime certificates modulo 17. -/
def o17_4022 : Panels.Entry := ⟨((-235,-70,-70),(-14,202,-155),(98,-139,-190)),1,4,8⟩
/-- Rotation entry 4023 in the three-prime certificates modulo 17. -/
def o17_4023 : Panels.Entry := ⟨((-155,-70,-190),(-110,230,5),(170,85,-170)),4,0,11⟩
/-- Rotation entry 4024 in the three-prime certificates modulo 17. -/
def o17_4024 : Panels.Entry := ⟨((-85,-170,-170),(34,170,-187),(238,-85,-34)),4,3,0⟩
/-- Rotation entry 4025 in the three-prime certificates modulo 17. -/
def o17_4025 : Panels.Entry := ⟨((135,-120,-180),(120,-135,180),(-180,-180,-15)),0,0,11⟩
/-- Rotation entry 4026 in the three-prime certificates modulo 17. -/
def o17_4026 : Panels.Entry := ⟨((5,-250,-50),(250,-5,50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 4027 in the three-prime certificates modulo 17. -/
def o17_4027 : Panels.Entry := ⟨((-5,-190,-170),(230,70,-85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 4028 in the three-prime certificates modulo 17. -/
def o17_4028 : Panels.Entry := ⟨((-5,-226,118),(-190,82,149),(-170,-85,-170)),3,6,12⟩
/-- Rotation entry 4029 in the three-prime certificates modulo 17. -/
def o17_4029 : Panels.Entry := ⟨((85,-238,-34),(-70,-59,238),(-230,-70,-85)),4,5,4⟩
/-- Rotation entry 4030 in the three-prime certificates modulo 17. -/
def o17_4030 : Panels.Entry := ⟨((-15,-180,-180),(-36,180,-177),(252,15,-36)),0,3,5⟩
/-- Rotation entry 4031 in the three-prime certificates modulo 17. -/
def o17_4031 : Panels.Entry := ⟨((-5,-230,110),(-250,26,43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 4032 in the three-prime certificates modulo 17. -/
def o17_4032 : Panels.Entry := ⟨((-245,-70,10),(-70,235,-70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 4033 in the three-prime certificates modulo 17. -/
def o17_4033 : Panels.Entry := ⟨((5,-230,110),(22,110,229),(-254,5,22)),3,3,8⟩
/-- Rotation entry 4034 in the three-prime certificates modulo 17. -/
def o17_4034 : Panels.Entry := ⟨((5,-50,-250),(190,-166,37),(-170,-187,34)),3,5,15⟩
/-- Rotation entry 4035 in the three-prime certificates modulo 17. -/
def o17_4035 : Panels.Entry := ⟨((91,-238,-10),(-62,-34,245),(-230,-85,-70)),4,4,3⟩
/-- Rotation entry 4036 in the three-prime certificates modulo 17. -/
def o17_4036 : Panels.Entry := ⟨((15,-252,-36),(180,36,-177),(180,-15,180)),0,5,15⟩
/-- Rotation entry 4037 in the three-prime certificates modulo 17. -/
def o17_4037 : Panels.Entry := ⟨((-85,194,-142),(170,-58,-181),(-170,-155,-110)),1,6,18⟩
/-- Rotation entry 4038 in the three-prime certificates modulo 17. -/
def o17_4038 : Panels.Entry := ⟨((-181,142,110),(170,85,170),(58,194,-155)),3,1,12⟩
/-- Rotation entry 4039 in the three-prime certificates modulo 17. -/
def o17_4039 : Panels.Entry := ⟨((-155,-190,-70),(14,-98,235),(-202,139,70)),4,1,9⟩
/-- Rotation entry 4040 in the three-prime certificates modulo 17. -/
def o17_4040 : Panels.Entry := ⟨((-255,0,0),(0,-39,252),(0,252,39)),0,6,18⟩
/-- Rotation entry 4041 in the three-prime certificates modulo 17. -/
def o17_4041 : Panels.Entry := ⟨((5,250,50),(190,-37,166),(170,34,-187)),3,6,13⟩
/-- Rotation entry 4042 in the three-prime certificates modulo 17. -/
def o17_4042 : Panels.Entry := ⟨((-43,250,-26),(226,50,107),(110,-5,-230)),4,3,9⟩
/-- Rotation entry 4043 in the three-prime certificates modulo 17. -/
def o17_4043 : Panels.Entry := ⟨((-245,-34,62),(10,-238,-91),(70,-85,230)),4,6,2⟩
/-- Rotation entry 4044 in the three-prime certificates modulo 17. -/
def o17_4044 : Panels.Entry := ⟨((15,36,252),(180,177,-36),(-180,180,-15)),0,6,13⟩
/-- Rotation entry 4045 in the three-prime certificates modulo 17. -/
def o17_4045 : Panels.Entry := ⟨((-155,110,-170),(70,230,85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 4046 in the three-prime certificates modulo 17. -/
def o17_4046 : Panels.Entry := ⟨((155,170,-110),(58,-170,-181),(-194,85,-142)),2,2,2⟩
/-- Rotation entry 4047 in the three-prime certificates modulo 17. -/
def o17_4047 : Panels.Entry := ⟨((-139,190,-98),(-70,70,235),(202,155,14)),4,3,13⟩
/-- Rotation entry 4048 in the three-prime certificates modulo 17. -/
def o17_4048 : Panels.Entry := ⟨((-5,230,110),(-50,107,-226),(-250,-26,43)),4,6,7⟩
/-- Rotation entry 4049 in the three-prime certificates modulo 17. -/
def o17_4049 : Panels.Entry := ⟨((135,120,-180),(72,-225,-96),(-204,0,-153)),0,3,13⟩
/-- Rotation entry 4050 in the three-prime certificates modulo 17. -/
def o17_4050 : Panels.Entry := ⟨((-155,58,-194),(-170,-170,85),(110,-181,-142)),1,6,7⟩
/-- Rotation entry 4051 in the three-prime certificates modulo 17. -/
def o17_4051 : Panels.Entry := ⟨((-85,34,238),(230,85,70),(-70,238,-59)),4,6,3⟩
/-- Rotation entry 4052 in the three-prime certificates modulo 17. -/
def o17_4052 : Panels.Entry := ⟨((155,110,-170),(70,-230,-85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 4053 in the three-prime certificates modulo 17. -/
def o17_4053 : Panels.Entry := ⟨((-85,-170,-170),(-230,5,110),(-70,190,-155)),4,0,15⟩
/-- Rotation entry 4054 in the three-prime certificates modulo 17. -/
def o17_4054 : Panels.Entry := ⟨((-39,0,-252),(252,0,-39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 4055 in the three-prime certificates modulo 17. -/
def o17_4055 : Panels.Entry := ⟨((-203,-154,10),(-146,197,70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 4056 in the three-prime certificates modulo 17. -/
def o17_4056 : Panels.Entry := ⟨((-5,170,-190),(118,170,149),(226,-85,-82)),4,2,3⟩
/-- Rotation entry 4057 in the three-prime certificates modulo 17. -/
def o17_4057 : Panels.Entry := ⟨((-5,230,-110),(170,85,170),(190,-70,-155)),3,0,8⟩
/-- Rotation entry 4058 in the three-prime certificates modulo 17. -/
def o17_4058 : Panels.Entry := ⟨((-245,50,50),(-50,-250,5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 4059 in the three-prime certificates modulo 17. -/
def o17_4059 : Panels.Entry := ⟨((-155,-170,110),(-110,187,134),(-170,34,-187)),2,6,2⟩
/-- Rotation entry 4060 in the three-prime certificates modulo 17. -/
def o17_4060 : Panels.Entry := ⟨((5,-170,-190),(110,-170,155),(-230,-85,70)),3,0,2⟩
/-- Rotation entry 4061 in the three-prime certificates modulo 17. -/
def o17_4061 : Panels.Entry := ⟨((85,170,-170),(226,5,118),(82,-190,-149)),3,2,11⟩
/-- Rotation entry 4062 in the three-prime certificates modulo 17. -/
def o17_4062 : Panels.Entry := ⟨((-85,170,-170),(-230,-5,110),(70,190,155)),2,0,9⟩
/-- Rotation entry 4063 in the three-prime certificates modulo 17. -/
def o17_4063 : Panels.Entry := ⟨((133,106,-190),(-70,-190,-155),(-206,133,-70)),2,4,9⟩
/-- Rotation entry 4064 in the three-prime certificates modulo 17. -/
def o17_4064 : Panels.Entry := ⟨((5,190,-170),(118,149,170),(226,-82,-85)),4,1,4⟩
/-- Rotation entry 4065 in the three-prime certificates modulo 17. -/
def o17_4065 : Panels.Entry := ⟨((-155,-110,-170),(-194,142,85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 4066 in the three-prime certificates modulo 17. -/
def o17_4066 : Panels.Entry := ⟨((5,226,-118),(-190,82,149),(-170,-85,-170)),3,6,12⟩
/-- Rotation entry 4067 in the three-prime certificates modulo 17. -/
def o17_4067 : Panels.Entry := ⟨((-197,-146,-70),(50,50,-245),(154,-203,-10)),2,1,12⟩
/-- Rotation entry 4068 in the three-prime certificates modulo 17. -/
def o17_4068 : Panels.Entry := ⟨((-37,-190,166),(-34,170,187),(-250,5,-50)),2,3,12⟩
/-- Rotation entry 4069 in the three-prime certificates modulo 17. -/
def o17_4069 : Panels.Entry := ⟨((-135,180,120),(-180,-15,-180),(-120,-180,135)),0,0,9⟩
/-- Rotation entry 4070 in the three-prime certificates modulo 17. -/
def o17_4070 : Panels.Entry := ⟨((-155,70,190),(-170,85,-170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 4071 in the three-prime certificates modulo 17. -/
def o17_4071 : Panels.Entry := ⟨((-85,70,230),(-170,155,-110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 4072 in the three-prime certificates modulo 17. -/
def o17_4072 : Panels.Entry := ⟨((15,-180,180),(-36,177,180),(-252,-36,-15)),0,1,7⟩
/-- Rotation entry 4073 in the three-prime certificates modulo 17. -/
def o17_4073 : Panels.Entry := ⟨((-197,-146,70),(-50,-50,-245),(154,-203,10)),1,1,11⟩
/-- Rotation entry 4074 in the three-prime certificates modulo 17. -/
def o17_4074 : Panels.Entry := ⟨((5,110,230),(-50,226,-107),(-250,-43,26)),1,5,7⟩
/-- Rotation entry 4075 in the three-prime certificates modulo 17. -/
def o17_4075 : Panels.Entry := ⟨((-235,14,-98),(70,202,-139),(70,-155,-190)),2,5,14⟩
/-- Rotation entry 4076 in the three-prime certificates modulo 17. -/
def o17_4076 : Panels.Entry := ⟨((-135,-180,120),(-180,15,-180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 4077 in the three-prime certificates modulo 17. -/
def o17_4077 : Panels.Entry := ⟨((85,-34,238),(230,-62,-91),(70,245,10)),3,5,6⟩
/-- Rotation entry 4078 in the three-prime certificates modulo 17. -/
def o17_4078 : Panels.Entry := ⟨((-153,96,180),(-204,-72,-135),(0,-225,120)),0,1,18⟩
/-- Rotation entry 4079 in the three-prime certificates modulo 17. -/
def o17_4079 : Panels.Entry := ⟨((5,-250,50),(250,-5,-50),(50,50,245)),1,0,11⟩
/-- Rotation entry 4080 in the three-prime certificates modulo 17. -/
def o17_4080 : Panels.Entry := ⟨((-153,-204,0),(-96,72,-225),(180,-135,-120)),0,1,6⟩
/-- Rotation entry 4081 in the three-prime certificates modulo 17. -/
def o17_4081 : Panels.Entry := ⟨((-155,-194,58),(-170,85,-170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 4082 in the three-prime certificates modulo 17. -/
def o17_4082 : Panels.Entry := ⟨((85,-170,170),(170,-85,-170),(170,170,85)),2,0,0⟩
/-- Rotation entry 4083 in the three-prime certificates modulo 17. -/
def o17_4083 : Panels.Entry := ⟨((-15,-180,180),(-180,135,120),(-180,-120,-135)),0,0,6⟩
/-- Rotation entry 4084 in the three-prime certificates modulo 17. -/
def o17_4084 : Panels.Entry := ⟨((-225,-120,0),(-96,180,153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 4085 in the three-prime certificates modulo 17. -/
def o17_4085 : Panels.Entry := ⟨((63,-120,216),(-120,180,135),(-216,-135,-12)),0,3,15⟩
/-- Rotation entry 4086 in the three-prime certificates modulo 17. -/
def o17_4086 : Panels.Entry := ⟨((15,-180,-180),(252,36,-15),(36,-177,180)),0,1,8⟩
/-- Rotation entry 4087 in the three-prime certificates modulo 17. -/
def o17_4087 : Panels.Entry := ⟨((85,-170,170),(226,118,5),(82,-149,-190)),2,1,9⟩
/-- Rotation entry 4088 in the three-prime certificates modulo 17. -/
def o17_4088 : Panels.Entry := ⟨((-153,0,204),(180,-120,135),(96,225,72)),0,3,8⟩
/-- Rotation entry 4089 in the three-prime certificates modulo 17. -/
def o17_4089 : Panels.Entry := ⟨((-153,204,0),(-96,-72,-225),(-180,-135,120)),0,4,8⟩
/-- Rotation entry 4090 in the three-prime certificates modulo 17. -/
def o17_4090 : Panels.Entry := ⟨((43,-110,226),(26,230,107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 4091 in the three-prime certificates modulo 17. -/
def o17_4091 : Panels.Entry := ⟨((5,-118,226),(-190,149,82),(-170,-170,-85)),2,5,15⟩
/-- Rotation entry 4092 in the three-prime certificates modulo 17. -/
def o17_4092 : Panels.Entry := ⟨((135,-216,12),(180,120,135),(-120,-63,216)),0,5,6⟩
/-- Rotation entry 4093 in the three-prime certificates modulo 17. -/
def o17_4093 : Panels.Entry := ⟨((-91,-10,238),(-230,70,-85),(-62,-245,-34)),2,3,1⟩
/-- Rotation entry 4094 in the three-prime certificates modulo 17. -/
def o17_4094 : Panels.Entry := ⟨((-155,-190,70),(14,-98,-235),(202,-139,70)),3,1,10⟩
/-- Rotation entry 4095 in the three-prime certificates modulo 17. -/
def o17_4095 : Panels.Entry := ⟨((133,-190,106),(-70,-155,-190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 4096 in the three-prime certificates modulo 17. -/
def o17_4096 : Panels.Entry := ⟨((-155,-170,-110),(-194,85,142),(58,-170,181)),1,3,3⟩
/-- Rotation entry 4097 in the three-prime certificates modulo 17. -/
def o17_4097 : Panels.Entry := ⟨((-187,-34,170),(-166,-37,-190),(50,-250,5)),1,4,5⟩
/-- Rotation entry 4098 in the three-prime certificates modulo 17. -/
def o17_4098 : Panels.Entry := ⟨((85,170,170),(34,-187,170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 4099 in the three-prime certificates modulo 17. -/
def o17_4099 : Panels.Entry := ⟨((-85,230,-70),(-170,-5,190),(170,110,155)),1,0,17⟩
/-- Rotation entry 4100 in the three-prime certificates modulo 17. -/
def o17_4100 : Panels.Entry := ⟨((225,120,0),(72,-135,-204),(-96,180,-153)),0,2,1⟩
/-- Rotation entry 4101 in the three-prime certificates modulo 17. -/
def o17_4101 : Panels.Entry := ⟨((-155,190,70),(-70,-133,206),(190,106,133)),1,5,16⟩
/-- Rotation entry 4102 in the three-prime certificates modulo 17. -/
def o17_4102 : Panels.Entry := ⟨((181,170,-58),(-142,85,-194),(-110,170,155)),4,3,3⟩
/-- Rotation entry 4103 in the three-prime certificates modulo 17. -/
def o17_4103 : Panels.Entry := ⟨((5,250,-50),(-170,-34,-187),(-190,37,166)),4,5,14⟩
/-- Rotation entry 4104 in the three-prime certificates modulo 17. -/
def o17_4104 : Panels.Entry := ⟨((155,70,190),(-70,-206,133),(-190,133,106)),4,6,11⟩
/-- Rotation entry 4105 in the three-prime certificates modulo 17. -/
def o17_4105 : Panels.Entry := ⟨((5,170,-190),(-230,85,70),(110,170,155)),1,0,2⟩
/-- Rotation entry 4106 in the three-prime certificates modulo 17. -/
def o17_4106 : Panels.Entry := ⟨((155,170,110),(190,-170,-5),(70,85,-230)),1,0,3⟩
/-- Rotation entry 4107 in the three-prime certificates modulo 17. -/
def o17_4107 : Panels.Entry := ⟨((-5,110,230),(-190,-155,70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 4108 in the three-prime certificates modulo 17. -/
def o17_4108 : Panels.Entry := ⟨((187,170,-34),(-134,110,-187),(-110,155,170)),4,2,4⟩
/-- Rotation entry 4109 in the three-prime certificates modulo 17. -/
def o17_4109 : Panels.Entry := ⟨((187,110,134),(-34,-170,187),(170,-155,-110)),4,3,18⟩
/-- Rotation entry 4110 in the three-prime certificates modulo 17. -/
def o17_4110 : Panels.Entry := ⟨((85,170,170),(-230,110,5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 4111 in the three-prime certificates modulo 17. -/
def o17_4111 : Panels.Entry := ⟨((-15,36,252),(-180,-180,15),(180,-177,36)),0,6,12⟩
/-- Rotation entry 4112 in the three-prime certificates modulo 17. -/
def o17_4112 : Panels.Entry := ⟨((203,10,154),(50,-245,-50),(146,70,-197)),4,2,16⟩
/-- Rotation entry 4113 in the three-prime certificates modulo 17. -/
def o17_4113 : Panels.Entry := ⟨((153,180,-96),(204,-135,72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 4114 in the three-prime certificates modulo 17. -/
def o17_4114 : Panels.Entry := ⟨((-155,70,-190),(-190,-133,106),(-70,206,133)),2,5,13⟩
/-- Rotation entry 4115 in the three-prime certificates modulo 17. -/
def o17_4115 : Panels.Entry := ⟨((-187,170,-34),(-134,-110,187),(110,155,170)),1,3,1⟩
/-- Rotation entry 4116 in the three-prime certificates modulo 17. -/
def o17_4116 : Panels.Entry := ⟨((85,238,34),(230,-70,-85),(-70,59,-238)),1,5,1⟩
/-- Rotation entry 4117 in the three-prime certificates modulo 17. -/
def o17_4117 : Panels.Entry := ⟨((-5,22,254),(110,-229,22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 4118 in the three-prime certificates modulo 17. -/
def o17_4118 : Panels.Entry := ⟨((5,254,-22),(-110,22,229),(230,5,110)),1,6,10⟩
/-- Rotation entry 4119 in the three-prime certificates modulo 17. -/
def o17_4119 : Panels.Entry := ⟨((203,50,-146),(-154,50,-197),(-10,245,70)),2,2,11⟩
/-- Rotation entry 4120 in the three-prime certificates modulo 17. -/
def o17_4120 : Panels.Entry := ⟨((5,110,-230),(-254,22,5),(22,229,110)),2,4,8⟩
/-- Rotation entry 4121 in the three-prime certificates modulo 17. -/
def o17_4121 : Panels.Entry := ⟨((-43,250,26),(-226,-50,107),(110,-5,230)),3,2,10⟩
/-- Rotation entry 4122 in the three-prime certificates modulo 17. -/
def o17_4122 : Panels.Entry := ⟨((-5,190,170),(226,82,-85),(-118,149,-170)),2,4,1⟩
/-- Rotation entry 4123 in the three-prime certificates modulo 17. -/
def o17_4123 : Panels.Entry := ⟨((-85,194,142),(-170,58,-181),(170,155,-110)),2,5,17⟩
/-- Rotation entry 4124 in the three-prime certificates modulo 17. -/
def o17_4124 : Panels.Entry := ⟨((149,170,-118),(-82,-85,-226),(-190,170,5)),1,2,3⟩
/-- Rotation entry 4125 in the three-prime certificates modulo 17. -/
def o17_4125 : Panels.Entry := ⟨((85,142,-194),(-170,-110,-155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 4126 in the three-prime certificates modulo 17. -/
def o17_4126 : Panels.Entry := ⟨((5,254,22),(110,-22,229),(230,5,-110)),2,5,9⟩
/-- Rotation entry 4127 in the three-prime certificates modulo 17. -/
def o17_4127 : Panels.Entry := ⟨((-85,238,-34),(-70,10,245),(230,91,62)),3,6,6⟩
/-- Rotation entry 4128 in the three-prime certificates modulo 17. -/
def o17_4128 : Panels.Entry := ⟨((85,226,82),(170,-118,149),(170,5,-190)),1,6,17⟩
/-- Rotation entry 4129 in the three-prime certificates modulo 17. -/
def o17_4129 : Panels.Entry := ⟨((133,70,-206),(106,190,133),(-190,155,-70)),1,2,7⟩
/-- Rotation entry 4130 in the three-prime certificates modulo 17. -/
def o17_4130 : Panels.Entry := ⟨((235,70,-70),(-14,202,155),(-98,139,-190)),2,4,7⟩
/-- Rotation entry 4131 in the three-prime certificates modulo 17. -/
def o17_4131 : Panels.Entry := ⟨((-155,194,-58),(110,142,181),(170,85,-170)),4,5,7⟩
/-- Rotation entry 4132 in the three-prime certificates modulo 17. -/
def o17_4132 : Panels.Entry := ⟨((-187,-34,-170),(50,-250,-5),(-166,-37,190)),2,4,6⟩
/-- Rotation entry 4133 in the three-prime certificates modulo 17. -/
def o17_4133 : Panels.Entry := ⟨((-5,-110,-230),(190,-155,70),(170,170,-85)),1,0,7⟩
/-- Rotation entry 4134 in the three-prime certificates modulo 17. -/
def o17_4134 : Panels.Entry := ⟨((-85,170,170),(194,155,-58),(-142,110,-181)),1,2,10⟩
/-- Rotation entry 4135 in the three-prime certificates modulo 17. -/
def o17_4135 : Panels.Entry := ⟨((-155,190,-70),(-14,-98,-235),(202,139,-70)),2,4,15⟩
/-- Rotation entry 4136 in the three-prime certificates modulo 17. -/
def o17_4136 : Panels.Entry := ⟨((-85,70,-230),(-238,10,91),(34,245,62)),4,2,18⟩
/-- Rotation entry 4137 in the three-prime certificates modulo 17. -/
def o17_4137 : Panels.Entry := ⟨((-187,166,-50),(34,-37,-250),(-170,-190,5)),4,4,18⟩
/-- Rotation entry 4138 in the three-prime certificates modulo 17. -/
def o17_4138 : Panels.Entry := ⟨((107,230,26),(226,-110,43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 4139 in the three-prime certificates modulo 17. -/
def o17_4139 : Panels.Entry := ⟨((-5,250,-50),(170,-34,-187),(-190,-37,-166)),1,5,11⟩
/-- Rotation entry 4140 in the three-prime certificates modulo 17. -/
def o17_4140 : Panels.Entry := ⟨((-187,134,-110),(-170,-110,155),(34,187,170)),2,1,18⟩
/-- Rotation entry 4141 in the three-prime certificates modulo 17. -/
def o17_4141 : Panels.Entry := ⟨((-5,250,50),(230,26,-107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 4142 in the three-prime certificates modulo 17. -/
def o17_4142 : Panels.Entry := ⟨((85,230,-70),(-34,-62,-245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 4143 in the three-prime certificates modulo 17. -/
def o17_4143 : Panels.Entry := ⟨((181,142,110),(170,-85,-170),(58,-194,155)),2,4,13⟩
/-- Rotation entry 4144 in the three-prime certificates modulo 17. -/
def o17_4144 : Panels.Entry := ⟨((229,110,22),(22,5,-254),(-110,230,-5)),3,2,12⟩
/-- Rotation entry 4145 in the three-prime certificates modulo 17. -/
def o17_4145 : Panels.Entry := ⟨((-85,170,-170),(-142,-181,-110),(-194,58,155)),2,1,14⟩
/-- Rotation entry 4146 in the three-prime certificates modulo 17. -/
def o17_4146 : Panels.Entry := ⟨((85,170,170),(-230,5,110),(-70,190,-155)),4,0,15⟩
/-- Rotation entry 4147 in the three-prime certificates modulo 17. -/
def o17_4147 : Panels.Entry := ⟨((187,50,166),(170,-5,-190),(-34,250,-37)),3,2,18⟩
/-- Rotation entry 4148 in the three-prime certificates modulo 17. -/
def o17_4148 : Panels.Entry := ⟨((-37,166,-190),(-250,-50,5),(-34,187,170)),3,4,15⟩
/-- Rotation entry 4149 in the three-prime certificates modulo 17. -/
def o17_4149 : Panels.Entry := ⟨((85,170,-170),(-82,-149,-190),(-226,118,5)),3,4,16⟩
/-- Rotation entry 4150 in the three-prime certificates modulo 17. -/
def o17_4150 : Panels.Entry := ⟨((153,0,204),(180,120,-135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 4151 in the three-prime certificates modulo 17. -/
def o17_4151 : Panels.Entry := ⟨((153,-180,96),(0,120,225),(-204,-135,72)),0,3,18⟩
/-- Rotation entry 4152 in the three-prime certificates modulo 17. -/
def o17_4152 : Panels.Entry := ⟨((197,-146,-70),(154,203,10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 4153 in the three-prime certificates modulo 17. -/
def o17_4153 : Panels.Entry := ⟨((37,-166,-190),(-34,187,-170),(250,50,5)),4,4,16⟩
/-- Rotation entry 4154 in the three-prime certificates modulo 17. -/
def o17_4154 : Panels.Entry := ⟨((-5,-226,-118),(-170,-85,170),(-190,82,-149)),4,5,11⟩
/-- Rotation entry 4155 in the three-prime certificates modulo 17. -/
def o17_4155 : Panels.Entry := ⟨((85,-82,-226),(170,190,-5),(170,-149,118)),4,5,18⟩
/-- Rotation entry 4156 in the three-prime certificates modulo 17. -/
def o17_4156 : Panels.Entry := ⟨((-85,-170,170),(-238,85,-34),(-34,-170,-187)),3,2,0⟩
/-- Rotation entry 4157 in the three-prime certificates modulo 17. -/
def o17_4157 : Panels.Entry := ⟨((-153,-96,-180),(0,225,-120),(204,-72,-135)),0,4,18⟩
/-- Rotation entry 4158 in the three-prime certificates modulo 17. -/
def o17_4158 : Panels.Entry := ⟨((-135,-204,-72),(-120,0,225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 4159 in the three-prime certificates modulo 17. -/
def o17_4159 : Panels.Entry := ⟨((85,-70,-230),(-34,238,-85),(238,59,70)),3,1,17⟩
/-- Rotation entry 4160 in the three-prime certificates modulo 17. -/
def o17_4160 : Panels.Entry := ⟨((-197,-154,-50),(-146,203,-50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 4161 in the three-prime certificates modulo 17. -/
def o17_4161 : Panels.Entry := ⟨((-85,-230,70),(-34,85,238),(-238,70,-59)),4,2,17⟩
/-- Rotation entry 4162 in the three-prime certificates modulo 17. -/
def o17_4162 : Panels.Entry := ⟨((-155,-202,14),(-190,139,-98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 4163 in the three-prime certificates modulo 17. -/
def o17_4163 : Panels.Entry := ⟨((-155,14,-202),(-190,-98,139),(70,-235,-70)),4,6,10⟩
/-- Rotation entry 4164 in the three-prime certificates modulo 17. -/
def o17_4164 : Panels.Entry := ⟨((245,-70,10),(62,230,91),(-34,-85,238)),2,2,16⟩
/-- Rotation entry 4165 in the three-prime certificates modulo 17. -/
def o17_4165 : Panels.Entry := ⟨((107,-226,-50),(-230,-110,5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 4166 in the three-prime certificates modulo 17. -/
def o17_4166 : Panels.Entry := ⟨((-85,142,-194),(170,181,58),(170,-110,-155)),4,5,17⟩
/-- Rotation entry 4167 in the three-prime certificates modulo 17. -/
def o17_4167 : Panels.Entry := ⟨((203,-50,-146),(-10,-245,70),(-154,-50,-197)),4,2,13⟩
/-- Rotation entry 4168 in the three-prime certificates modulo 17. -/
def o17_4168 : Panels.Entry := ⟨((139,-202,-70),(-190,-155,70),(98,-14,235)),4,4,6⟩
/-- Rotation entry 4169 in the three-prime certificates modulo 17. -/
def o17_4169 : Panels.Entry := ⟨((245,10,-70),(50,-203,146),(-50,-154,-197)),3,5,14⟩
/-- Rotation entry 4170 in the three-prime certificates modulo 17. -/
def o17_4170 : Panels.Entry := ⟨((-155,-14,-202),(190,-98,-139),(-70,-235,70)),2,5,16⟩
/-- Rotation entry 4171 in the three-prime certificates modulo 17. -/
def o17_4171 : Panels.Entry := ⟨((149,-190,82),(118,-5,-226),(-170,-170,-85)),2,2,8⟩
/-- Rotation entry 4172 in the three-prime certificates modulo 17. -/
def o17_4172 : Panels.Entry := ⟨((-85,34,-238),(230,85,-70),(70,-238,-59)),3,5,2⟩
/-- Rotation entry 4173 in the three-prime certificates modulo 17. -/
def o17_4173 : Panels.Entry := ⟨((-85,-170,-170),(-142,181,-110),(194,58,-155)),4,4,12⟩
/-- Rotation entry 4174 in the three-prime certificates modulo 17. -/
def o17_4174 : Panels.Entry := ⟨((-5,-250,50),(110,43,226),(-230,26,107)),4,6,14⟩
/-- Rotation entry 4175 in the three-prime certificates modulo 17. -/
def o17_4175 : Panels.Entry := ⟨((-85,-194,142),(-170,155,110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 4176 in the three-prime certificates modulo 17. -/
def o17_4176 : Panels.Entry := ⟨((197,-70,-146),(154,10,203),(-50,-245,50)),2,3,10⟩
/-- Rotation entry 4177 in the three-prime certificates modulo 17. -/
def o17_4177 : Panels.Entry := ⟨((5,-50,250),(-230,107,26),(-110,-226,-43)),4,5,16⟩
/-- Rotation entry 4178 in the three-prime certificates modulo 17. -/
def o17_4178 : Panels.Entry := ⟨((-225,-96,72),(0,153,204),(-120,180,-135)),0,5,16⟩
/-- Rotation entry 4179 in the three-prime certificates modulo 17. -/
def o17_4179 : Panels.Entry := ⟨((133,-106,-190),(70,-190,155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 4180 in the three-prime certificates modulo 17. -/
def o17_4180 : Panels.Entry := ⟨((-107,50,-226),(26,250,43),(230,-5,-110)),4,2,15⟩
/-- Rotation entry 4181 in the three-prime certificates modulo 17. -/
def o17_4181 : Panels.Entry := ⟨((-187,34,-170),(110,-170,-155),(-134,-187,110)),4,1,3⟩
/-- Rotation entry 4182 in the three-prime certificates modulo 17. -/
def o17_4182 : Panels.Entry := ⟨((43,-226,-110),(-26,107,-230),(250,50,-5)),3,1,15⟩
/-- Rotation entry 4183 in the three-prime certificates modulo 17. -/
def o17_4183 : Panels.Entry := ⟨((155,-190,70),(170,170,85),(-110,-5,230)),2,0,15⟩
/-- Rotation entry 4184 in the three-prime certificates modulo 17. -/
def o17_4184 : Panels.Entry := ⟨((-5,-230,-110),(190,70,-155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 4185 in the three-prime certificates modulo 17. -/
def o17_4185 : Panels.Entry := ⟨((-39,-252,0),(0,0,-255),(252,-39,0)),0,1,1⟩
/-- Rotation entry 4186 in the three-prime certificates modulo 17. -/
def o17_4186 : Panels.Entry := ⟨((-107,-50,226),(-230,-5,-110),(26,-250,-43)),1,3,10⟩
/-- Rotation entry 4187 in the three-prime certificates modulo 17. -/
def o17_4187 : Panels.Entry := ⟨((85,-170,170),(82,190,149),(-226,5,118)),2,3,14⟩
/-- Rotation entry 4188 in the three-prime certificates modulo 17. -/
def o17_4188 : Panels.Entry := ⟨((-187,-170,-34),(-110,155,-170),(134,-110,-187)),3,3,4⟩
/-- Rotation entry 4189 in the three-prime certificates modulo 17. -/
def o17_4189 : Panels.Entry := ⟨((43,-250,26),(226,50,107),(110,-5,-230)),4,3,9⟩
/-- Rotation entry 4190 in the three-prime certificates modulo 17. -/
def o17_4190 : Panels.Entry := ⟨((5,-190,170),(50,-166,-187),(250,37,34)),1,6,1⟩
/-- Rotation entry 4191 in the three-prime certificates modulo 17. -/
def o17_4191 : Panels.Entry := ⟨((133,-106,190),(206,133,-70),(-70,190,155)),3,1,16⟩
/-- Rotation entry 4192 in the three-prime certificates modulo 17. -/
def o17_4192 : Panels.Entry := ⟨((235,-70,70),(-14,155,202),(-98,-190,139)),3,3,6⟩
/-- Rotation entry 4193 in the three-prime certificates modulo 17. -/
def o17_4193 : Panels.Entry := ⟨((-187,-170,-34),(50,-5,-250),(-166,190,-37)),3,3,7⟩
/-- Rotation entry 4194 in the three-prime certificates modulo 17. -/
def o17_4194 : Panels.Entry := ⟨((-107,50,226),(-230,5,-110),(-26,-250,43)),3,3,16⟩
/-- Rotation entry 4195 in the three-prime certificates modulo 17. -/
def o17_4195 : Panels.Entry := ⟨((-181,-110,142),(-58,-155,-194),(170,-170,85)),4,2,9⟩
/-- Rotation entry 4196 in the three-prime certificates modulo 17. -/
def o17_4196 : Panels.Entry := ⟨((-149,-118,170),(-190,-5,-170),(82,-226,-85)),4,4,1⟩
/-- Rotation entry 4197 in the three-prime certificates modulo 17. -/
def o17_4197 : Panels.Entry := ⟨((-5,-50,250),(250,-50,-5),(50,245,50)),1,0,9⟩
/-- Rotation entry 4198 in the three-prime certificates modulo 17. -/
def o17_4198 : Panels.Entry := ⟨((85,34,238),(-230,-62,91),(70,-245,10)),1,6,8⟩
/-- Rotation entry 4199 in the three-prime certificates modulo 17. -/
def o17_4199 : Panels.Entry := ⟨((225,0,120),(-72,204,135),(-96,-153,180)),0,1,2⟩
/-- Rotation entry 4200 in the three-prime certificates modulo 17. -/
def o17_4200 : Panels.Entry := ⟨((187,-170,34),(-50,-5,250),(-166,-190,-37)),1,3,5⟩
/-- Rotation entry 4201 in the three-prime certificates modulo 17. -/
def o17_4201 : Panels.Entry := ⟨((-43,-110,-226),(250,5,-50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 4202 in the three-prime certificates modulo 17. -/
def o17_4202 : Panels.Entry := ⟨((-187,-170,34),(110,-155,-170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 4203 in the three-prime certificates modulo 17. -/
def o17_4203 : Panels.Entry := ⟨((-85,-170,170),(70,-190,-155),(230,-5,110)),3,0,16⟩
/-- Rotation entry 4204 in the three-prime certificates modulo 17. -/
def o17_4204 : Panels.Entry := ⟨((135,-180,120),(216,120,-63),(-12,135,216)),0,3,10⟩
/-- Rotation entry 4205 in the three-prime certificates modulo 17. -/
def o17_4205 : Panels.Entry := ⟨((-203,-146,50),(10,70,245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 4206 in the three-prime certificates modulo 17. -/
def o17_4206 : Panels.Entry := ⟨((5,-110,230),(170,-170,-85),(190,155,70)),3,0,5⟩
/-- Rotation entry 4207 in the three-prime certificates modulo 17. -/
def o17_4207 : Panels.Entry := ⟨((231,108,0),(-108,231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 4208 in the three-prime certificates modulo 17. -/
def o17_4208 : Panels.Entry := ⟨((135,-72,204),(-120,-225,0),(180,-96,-153)),0,5,4⟩
/-- Rotation entry 4209 in the three-prime certificates modulo 17. -/
def o17_4209 : Panels.Entry := ⟨((-5,50,250),(-230,107,-26),(-110,-226,43)),3,6,15⟩
/-- Rotation entry 4210 in the three-prime certificates modulo 17. -/
def o17_4210 : Panels.Entry := ⟨((149,190,82),(-170,170,-85),(-118,-5,226)),4,2,6⟩
/-- Rotation entry 4211 in the three-prime certificates modulo 17. -/
def o17_4211 : Panels.Entry := ⟨((155,190,70),(-70,133,-206),(-190,106,133)),4,5,9⟩
/-- Rotation entry 4212 in the three-prime certificates modulo 17. -/
def o17_4212 : Panels.Entry := ⟨((155,190,-70),(-110,5,-230),(-170,170,85)),3,0,10⟩
/-- Rotation entry 4213 in the three-prime certificates modulo 17. -/
def o17_4213 : Panels.Entry := ⟨((135,180,120),(204,-153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 4214 in the three-prime certificates modulo 17. -/
def o17_4214 : Panels.Entry := ⟨((-37,250,34),(-166,-50,187),(190,5,170)),4,2,1⟩
/-- Rotation entry 4215 in the three-prime certificates modulo 17. -/
def o17_4215 : Panels.Entry := ⟨((245,-62,34),(70,230,-85),(-10,91,238)),4,5,1⟩
/-- Rotation entry 4216 in the three-prime certificates modulo 17. -/
def o17_4216 : Panels.Entry := ⟨((155,-170,110),(190,170,-5),(-70,85,230)),3,0,3⟩
/-- Rotation entry 4217 in the three-prime certificates modulo 17. -/
def o17_4217 : Panels.Entry := ⟨((235,-98,-14),(70,190,-155),(70,139,202)),1,5,10⟩
/-- Rotation entry 4218 in the three-prime certificates modulo 17. -/
def o17_4218 : Panels.Entry := ⟨((-91,230,62),(10,70,-245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 4219 in the three-prime certificates modulo 17. -/
def o17_4219 : Panels.Entry := ⟨((-85,-34,238),(-170,-170,-85),(170,-187,34)),2,5,0⟩
/-- Rotation entry 4220 in the three-prime certificates modulo 17. -/
def o17_4220 : Panels.Entry := ⟨((-135,12,216),(-120,-216,-63),(180,-135,120)),0,5,5⟩
/-- Rotation entry 4221 in the three-prime certificates modulo 17. -/
def o17_4221 : Panels.Entry := ⟨((43,-26,250),(110,230,5),(-226,107,50)),1,1,14⟩
/-- Rotation entry 4222 in the three-prime certificates modulo 17. -/
def o17_4222 : Panels.Entry := ⟨((5,170,190),(-250,-34,37),(50,-187,166)),2,6,3⟩
/-- Rotation entry 4223 in the three-prime certificates modulo 17. -/
def o17_4223 : Panels.Entry := ⟨((5,50,250),(-110,226,-43),(-230,-107,26)),2,6,10⟩
/-- Rotation entry 4224 in the three-prime certificates modulo 17. -/
def o17_4224 : Panels.Entry := ⟨((135,72,204),(-120,225,0),(-180,-96,153)),0,6,1⟩
/-- Rotation entry 4225 in the three-prime certificates modulo 17. -/
def o17_4225 : Panels.Entry := ⟨((-85,142,194),(-170,-181,58),(170,-110,155)),3,6,18⟩
/-- Rotation entry 4226 in the three-prime certificates modulo 17. -/
def o17_4226 : Panels.Entry := ⟨((-5,170,190),(226,-85,82),(-118,-170,149)),3,3,2⟩
/-- Rotation entry 4227 in the three-prime certificates modulo 17. -/
def o17_4227 : Panels.Entry := ⟨((135,120,180),(-72,225,-96),(-204,0,153)),0,2,14⟩
/-- Rotation entry 4228 in the three-prime certificates modulo 17. -/
def o17_4228 : Panels.Entry := ⟨((5,22,254),(230,-110,5),(110,229,-22)),3,6,11⟩
/-- Rotation entry 4229 in the three-prime certificates modulo 17. -/
def o17_4229 : Panels.Entry := ⟨((-5,50,250),(230,-107,26),(-110,-226,43)),3,6,15⟩
/-- Rotation entry 4230 in the three-prime certificates modulo 17. -/
def o17_4230 : Panels.Entry := ⟨((85,-82,226),(170,190,5),(-170,149,118)),3,6,17⟩
/-- Rotation entry 4231 in the three-prime certificates modulo 17. -/
def o17_4231 : Panels.Entry := ⟨((85,-70,230),(-34,-245,-62),(-238,10,91)),4,2,18⟩
/-- Rotation entry 4232 in the three-prime certificates modulo 17. -/
def o17_4232 : Panels.Entry := ⟨((181,110,142),(170,-170,-85),(58,155,-194)),3,3,10⟩
/-- Rotation entry 4233 in the three-prime certificates modulo 17. -/
def o17_4233 : Panels.Entry := ⟨((-225,72,96),(-120,-135,-180),(0,-204,153)),0,5,13⟩
/-- Rotation entry 4234 in the three-prime certificates modulo 17. -/
def o17_4234 : Panels.Entry := ⟨((5,22,254),(110,229,-22),(230,-110,5)),3,6,11⟩
/-- Rotation entry 4235 in the three-prime certificates modulo 17. -/
def o17_4235 : Panels.Entry := ⟨((133,-70,206),(106,-190,-133),(190,155,-70)),4,3,6⟩
/-- Rotation entry 4236 in the three-prime certificates modulo 17. -/
def o17_4236 : Panels.Entry := ⟨((133,-206,70),(106,133,190),(-190,-70,155)),1,1,6⟩
/-- Rotation entry 4237 in the three-prime certificates modulo 17. -/
def o17_4237 : Panels.Entry := ⟨((-139,-202,-70),(98,14,-235),(190,-155,70)),1,1,7⟩
/-- Rotation entry 4238 in the three-prime certificates modulo 17. -/
def o17_4238 : Panels.Entry := ⟨((85,-238,34),(70,59,238),(-230,-70,85)),3,6,4⟩
/-- Rotation entry 4239 in the three-prime certificates modulo 17. -/
def o17_4239 : Panels.Entry := ⟨((-43,-226,-110),(-250,50,-5),(26,107,-230)),2,4,10⟩
/-- Rotation entry 4240 in the three-prime certificates modulo 17. -/
def o17_4240 : Panels.Entry := ⟨((-5,-118,-226),(-170,170,-85),(-190,-149,82)),4,6,9⟩
/-- Rotation entry 4241 in the three-prime certificates modulo 17. -/
def o17_4241 : Panels.Entry := ⟨((-139,70,-202),(-190,70,155),(98,235,14)),3,2,8⟩
/-- Rotation entry 4242 in the three-prime certificates modulo 17. -/
def o17_4242 : Panels.Entry := ⟨((-85,70,-230),(-34,238,85),(-238,-59,70)),4,1,18⟩
/-- Rotation entry 4243 in the three-prime certificates modulo 17. -/
def o17_4243 : Panels.Entry := ⟨((245,70,10),(50,-197,154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 4244 in the three-prime certificates modulo 17. -/
def o17_4244 : Panels.Entry := ⟨((-155,-202,-14),(190,-139,-98),(-70,70,-235)),3,6,14⟩
/-- Rotation entry 4245 in the three-prime certificates modulo 17. -/
def o17_4245 : Panels.Entry := ⟨((59,70,-238),(238,-85,34),(-70,-230,-85)),3,2,1⟩
/-- Rotation entry 4246 in the three-prime certificates modulo 17. -/
def o17_4246 : Panels.Entry := ⟨((153,-204,0),(-180,-135,-120),(96,72,-225)),0,4,7⟩
/-- Rotation entry 4247 in the three-prime certificates modulo 17. -/
def o17_4247 : Panels.Entry := ⟨((-85,-230,-70),(-34,85,-238),(238,-70,-59)),3,3,18⟩
/-- Rotation entry 4248 in the three-prime certificates modulo 17. -/
def o17_4248 : Panels.Entry := ⟨((197,-50,-154),(-70,-245,-10),(-146,50,-203)),3,2,6⟩
/-- Rotation entry 4249 in the three-prime certificates modulo 17. -/
def o17_4249 : Panels.Entry := ⟨((139,-70,-202),(-190,70,-155),(98,235,-14)),4,3,7⟩
/-- Rotation entry 4250 in the three-prime certificates modulo 17. -/
def o17_4250 : Panels.Entry := ⟨((-149,-118,-170),(-190,-5,170),(-82,226,-85)),3,4,1⟩
/-- Rotation entry 4251 in the three-prime certificates modulo 17. -/
def o17_4251 : Panels.Entry := ⟨((43,26,-250),(226,107,50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 4252 in the three-prime certificates modulo 17. -/
def o17_4252 : Panels.Entry := ⟨((-225,96,72),(120,180,135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 4253 in the three-prime certificates modulo 17. -/
def o17_4253 : Panels.Entry := ⟨((37,34,-250),(166,187,50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 4254 in the three-prime certificates modulo 17. -/
def o17_4254 : Panels.Entry := ⟨((187,34,-170),(-50,250,-5),(-166,-37,-190)),1,4,5⟩
/-- Rotation entry 4255 in the three-prime certificates modulo 17. -/
def o17_4255 : Panels.Entry := ⟨((37,-190,-166),(-250,-5,-50),(34,170,-187)),4,3,14⟩
/-- Rotation entry 4256 in the three-prime certificates modulo 17. -/
def o17_4256 : Panels.Entry := ⟨((245,-50,-50),(-70,-197,-146),(-10,154,-203)),4,5,8⟩
/-- Rotation entry 4257 in the three-prime certificates modulo 17. -/
def o17_4257 : Panels.Entry := ⟨((-135,-120,-180),(12,-216,135),(-216,63,120)),0,4,14⟩
/-- Rotation entry 4258 in the three-prime certificates modulo 17. -/
def o17_4258 : Panels.Entry := ⟨((43,-110,-226),(-26,-230,107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 4259 in the three-prime certificates modulo 17. -/
def o17_4259 : Panels.Entry := ⟨((85,226,-82),(170,-118,-149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 4260 in the three-prime certificates modulo 17. -/
def o17_4260 : Panels.Entry := ⟨((-59,-70,-238),(238,-85,-34),(-70,-230,85)),4,3,1⟩
/-- Rotation entry 4261 in the three-prime certificates modulo 17. -/
def o17_4261 : Panels.Entry := ⟨((39,0,-252),(0,255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 4262 in the three-prime certificates modulo 17. -/
def o17_4262 : Panels.Entry := ⟨((-225,72,-96),(0,204,153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 4263 in the three-prime certificates modulo 17. -/
def o17_4263 : Panels.Entry := ⟨((-203,50,-146),(10,245,70),(-154,-50,197)),3,3,14⟩
/-- Rotation entry 4264 in the three-prime certificates modulo 17. -/
def o17_4264 : Panels.Entry := ⟨((149,82,-190),(118,-226,-5),(-170,-85,-170)),3,1,8⟩
/-- Rotation entry 4265 in the three-prime certificates modulo 17. -/
def o17_4265 : Panels.Entry := ⟨((-43,-26,-250),(110,-230,5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 4266 in the three-prime certificates modulo 17. -/
def o17_4266 : Panels.Entry := ⟨((135,120,180),(-180,180,15),(-120,-135,180)),0,0,14⟩
/-- Rotation entry 4267 in the three-prime certificates modulo 17. -/
def o17_4267 : Panels.Entry := ⟨((135,180,-120),(-120,180,135),(180,-15,180)),0,0,15⟩
/-- Rotation entry 4268 in the three-prime certificates modulo 17. -/
def o17_4268 : Panels.Entry := ⟨((155,-170,110),(70,-85,-230),(190,170,-5)),3,0,3⟩
/-- Rotation entry 4269 in the three-prime certificates modulo 17. -/
def o17_4269 : Panels.Entry := ⟨((235,-70,70),(-70,-245,-10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 4270 in the three-prime certificates modulo 17. -/
def o17_4270 : Panels.Entry := ⟨((225,0,120),(-96,-153,180),(72,-204,-135)),0,1,2⟩
/-- Rotation entry 4271 in the three-prime certificates modulo 17. -/
def o17_4271 : Panels.Entry := ⟨((225,-120,0),(72,135,-204),(96,180,153)),0,2,4⟩
/-- Rotation entry 4272 in the three-prime certificates modulo 17. -/
def o17_4272 : Panels.Entry := ⟨((181,58,-170),(-142,194,-85),(110,155,170)),1,1,1⟩
/-- Rotation entry 4273 in the three-prime certificates modulo 17. -/
def o17_4273 : Panels.Entry := ⟨((197,146,-70),(-50,-50,-245),(-154,203,-10)),1,1,11⟩
/-- Rotation entry 4274 in the three-prime certificates modulo 17. -/
def o17_4274 : Panels.Entry := ⟨((37,190,166),(34,-170,187),(250,-5,-50)),1,2,11⟩
/-- Rotation entry 4275 in the three-prime certificates modulo 17. -/
def o17_4275 : Panels.Entry := ⟨((155,110,170),(-170,187,34),(-110,-134,187)),1,6,4⟩
/-- Rotation entry 4276 in the three-prime certificates modulo 17. -/
def o17_4276 : Panels.Entry := ⟨((85,70,230),(-238,-10,91),(34,-245,62)),2,2,17⟩
/-- Rotation entry 4277 in the three-prime certificates modulo 17. -/
def o17_4277 : Panels.Entry := ⟨((-5,190,170),(-118,149,-170),(226,82,-85)),2,4,1⟩
/-- Rotation entry 4278 in the three-prime certificates modulo 17. -/
def o17_4278 : Panels.Entry := ⟨((155,170,-110),(-110,187,134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 4279 in the three-prime certificates modulo 17. -/
def o17_4279 : Panels.Entry := ⟨((187,-166,-50),(-34,37,-250),(170,190,5)),3,4,17⟩
/-- Rotation entry 4280 in the three-prime certificates modulo 17. -/
def o17_4280 : Panels.Entry := ⟨((5,250,50),(-110,-43,226),(230,-26,107)),3,5,13⟩
/-- Rotation entry 4281 in the three-prime certificates modulo 17. -/
def o17_4281 : Panels.Entry := ⟨((-5,230,110),(-22,-110,229),(254,-5,22)),4,2,7⟩
/-- Rotation entry 4282 in the three-prime certificates modulo 17. -/
def o17_4282 : Panels.Entry := ⟨((203,-50,-146),(10,245,-70),(154,50,197)),4,2,13⟩
/-- Rotation entry 4283 in the three-prime certificates modulo 17. -/
def o17_4283 : Panels.Entry := ⟨((203,10,154),(-146,-70,197),(50,-245,-50)),4,2,16⟩
/-- Rotation entry 4284 in the three-prime certificates modulo 17. -/
def o17_4284 : Panels.Entry := ⟨((135,-180,120),(180,15,-180),(120,180,135)),0,0,10⟩
/-- Rotation entry 4285 in the three-prime certificates modulo 17. -/
def o17_4285 : Panels.Entry := ⟨((135,180,120),(180,-15,-180),(-120,180,-135)),0,0,16⟩
/-- Rotation entry 4286 in the three-prime certificates modulo 17. -/
def o17_4286 : Panels.Entry := ⟨((235,70,70),(70,-245,10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 4287 in the three-prime certificates modulo 17. -/
def o17_4287 : Panels.Entry := ⟨((-5,250,-50),(-250,5,50),(50,50,245)),1,0,11⟩
/-- Rotation entry 4288 in the three-prime certificates modulo 17. -/
def o17_4288 : Panels.Entry := ⟨((155,-70,190),(170,-85,-170),(110,230,-5)),2,0,13⟩
/-- Rotation entry 4289 in the three-prime certificates modulo 17. -/
def o17_4289 : Panels.Entry := ⟨((85,-70,230),(170,-155,-110),(170,190,-5)),4,0,18⟩
/-- Rotation entry 4290 in the three-prime certificates modulo 17. -/
def o17_4290 : Panels.Entry := ⟨((39,252,0),(0,0,-255),(-252,39,0)),0,1,1⟩
/-- Rotation entry 4291 in the three-prime certificates modulo 17. -/
def o17_4291 : Panels.Entry := ⟨((-15,180,180),(36,-177,180),(252,36,-15)),0,1,8⟩
/-- Rotation entry 4292 in the three-prime certificates modulo 17. -/
def o17_4292 : Panels.Entry := ⟨((153,-96,180),(204,72,-135),(0,225,120)),0,1,17⟩
/-- Rotation entry 4293 in the three-prime certificates modulo 17. -/
def o17_4293 : Panels.Entry := ⟨((177,180,36),(36,15,-252),(-180,180,-15)),0,2,13⟩
/-- Rotation entry 4294 in the three-prime certificates modulo 17. -/
def o17_4294 : Panels.Entry := ⟨((-153,180,96),(0,-120,225),(204,135,72)),0,2,17⟩
/-- Rotation entry 4295 in the three-prime certificates modulo 17. -/
def o17_4295 : Panels.Entry := ⟨((187,-110,134),(34,-170,-187),(-170,-155,110)),2,3,17⟩
/-- Rotation entry 4296 in the three-prime certificates modulo 17. -/
def o17_4296 : Panels.Entry := ⟨((235,70,-70),(14,-202,-155),(-98,139,-190)),2,4,7⟩
/-- Rotation entry 4297 in the three-prime certificates modulo 17. -/
def o17_4297 : Panels.Entry := ⟨((133,106,-190),(-206,133,-70),(70,190,155)),2,4,9⟩
/-- Rotation entry 4298 in the three-prime certificates modulo 17. -/
def o17_4298 : Panels.Entry := ⟨((-5,-110,230),(50,-226,-107),(250,43,26)),2,6,8⟩
/-- Rotation entry 4299 in the three-prime certificates modulo 17. -/
def o17_4299 : Panels.Entry := ⟨((181,-58,-170),(-110,155,-170),(142,194,85)),3,4,4⟩
/-- Rotation entry 4300 in the three-prime certificates modulo 17. -/
def o17_4300 : Panels.Entry := ⟨((155,190,70),(-14,98,-235),(-202,139,70)),4,1,9⟩
/-- Rotation entry 4301 in the three-prime certificates modulo 17. -/
def o17_4301 : Panels.Entry := ⟨((-85,170,170),(-170,85,-170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 4302 in the three-prime certificates modulo 17. -/
def o17_4302 : Panels.Entry := ⟨((-187,34,170),(34,-238,85),(170,85,170)),3,1,0⟩
/-- Rotation entry 4303 in the three-prime certificates modulo 17. -/
def o17_4303 : Panels.Entry := ⟨((187,170,34),(-170,170,85),(34,-85,238)),3,3,0⟩
/-- Rotation entry 4304 in the three-prime certificates modulo 17. -/
def o17_4304 : Panels.Entry := ⟨((177,36,-180),(-36,252,15),(180,15,180)),0,1,9⟩
/-- Rotation entry 4305 in the three-prime certificates modulo 17. -/
def o17_4305 : Panels.Entry := ⟨((225,0,-120),(0,-255,0),(-120,0,-225)),0,0,3⟩
/-- Rotation entry 4306 in the three-prime certificates modulo 17. -/
def o17_4306 : Panels.Entry := ⟨((-85,170,-170),(-170,85,170),(170,170,85)),2,0,0⟩
/-- Rotation entry 4307 in the three-prime certificates modulo 17. -/
def o17_4307 : Panels.Entry := ⟨((-155,170,110),(-190,-170,-5),(70,-85,230)),4,0,2⟩
/-- Rotation entry 4308 in the three-prime certificates modulo 17. -/
def o17_4308 : Panels.Entry := ⟨((245,-50,-50),(50,250,-5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 4309 in the three-prime certificates modulo 17. -/
def o17_4309 : Panels.Entry := ⟨((245,10,70),(-70,70,235),(-10,-245,70)),4,0,13⟩
/-- Rotation entry 4310 in the three-prime certificates modulo 17. -/
def o17_4310 : Panels.Entry := ⟨((-5,230,-110),(22,110,229),(254,-5,-22)),3,3,8⟩
/-- Rotation entry 4311 in the three-prime certificates modulo 17. -/
def o17_4311 : Panels.Entry := ⟨((-85,226,82),(-170,-118,149),(-170,5,-190)),4,6,17⟩
/-- Rotation entry 4312 in the three-prime certificates modulo 17. -/
def o17_4312 : Panels.Entry := ⟨((85,-170,170),(-194,-155,-58),(142,-110,-181)),2,3,9⟩
/-- Rotation entry 4313 in the three-prime certificates modulo 17. -/
def o17_4313 : Panels.Entry := ⟨((255,0,0),(0,-225,120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 4314 in the three-prime certificates modulo 17. -/
def o17_4314 : Panels.Entry := ⟨((135,-120,-180),(12,216,-135),(216,63,120)),0,1,11⟩
/-- Rotation entry 4315 in the three-prime certificates modulo 17. -/
def o17_4315 : Panels.Entry := ⟨((153,0,204),(-180,120,135),(-96,-225,72)),0,2,7⟩
/-- Rotation entry 4316 in the three-prime certificates modulo 17. -/
def o17_4316 : Panels.Entry := ⟨((153,-204,0),(96,72,-225),(180,135,120)),0,4,7⟩
/-- Rotation entry 4317 in the three-prime certificates modulo 17. -/
def o17_4317 : Panels.Entry := ⟨((235,-14,-98),(-70,-202,-139),(-70,155,-190)),1,6,13⟩
/-- Rotation entry 4318 in the three-prime certificates modulo 17. -/
def o17_4318 : Panels.Entry := ⟨((197,146,70),(50,50,-245),(-154,203,10)),2,1,12⟩
/-- Rotation entry 4319 in the three-prime certificates modulo 17. -/
def o17_4319 : Panels.Entry := ⟨((-43,110,226),(-26,-230,107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 4320 in the three-prime certificates modulo 17. -/
def o17_4320 : Panels.Entry := ⟨((91,-230,62),(-10,-70,-245),(238,85,-34)),2,3,16⟩
/-- Rotation entry 4321 in the three-prime certificates modulo 17. -/
def o17_4321 : Panels.Entry := ⟨((155,14,202),(-190,98,139),(-70,-235,70)),2,5,16⟩
/-- Rotation entry 4322 in the three-prime certificates modulo 17. -/
def o17_4322 : Panels.Entry := ⟨((133,206,70),(-106,133,-190),(-190,70,155)),3,4,8⟩
/-- Rotation entry 4323 in the three-prime certificates modulo 17. -/
def o17_4323 : Panels.Entry := ⟨((85,170,-170),(142,-181,-110),(194,58,155)),3,4,11⟩
/-- Rotation entry 4324 in the three-prime certificates modulo 17. -/
def o17_4324 : Panels.Entry := ⟨((155,-110,170),(-170,-187,34),(-110,134,187)),3,5,1⟩
/-- Rotation entry 4325 in the three-prime certificates modulo 17. -/
def o17_4325 : Panels.Entry := ⟨((107,-230,-26),(-50,5,-250),(226,110,-43)),4,3,8⟩
/-- Rotation entry 4326 in the three-prime certificates modulo 17. -/
def o17_4326 : Panels.Entry := ⟨((-5,118,226),(190,-149,82),(170,170,-85)),1,6,16⟩
/-- Rotation entry 4327 in the three-prime certificates modulo 17. -/
def o17_4327 : Panels.Entry := ⟨((85,-170,-170),(-34,170,-187),(238,85,34)),1,2,0⟩
/-- Rotation entry 4328 in the three-prime certificates modulo 17. -/
def o17_4328 : Panels.Entry := ⟨((85,-238,34),(-170,-85,-170),(170,34,-187)),3,6,0⟩
/-- Rotation entry 4329 in the three-prime certificates modulo 17. -/
def o17_4329 : Panels.Entry := ⟨((177,36,180),(-36,252,-15),(-180,-15,180)),0,1,10⟩
/-- Rotation entry 4330 in the three-prime certificates modulo 17. -/
def o17_4330 : Panels.Entry := ⟨((255,0,0),(0,204,153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 4331 in the three-prime certificates modulo 17. -/
def o17_4331 : Panels.Entry := ⟨((85,-170,170),(-238,-34,85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 4332 in the three-prime certificates modulo 17. -/
def o17_4332 : Panels.Entry := ⟨((85,-70,-230),(-170,-190,-5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 4333 in the three-prime certificates modulo 17. -/
def o17_4333 : Panels.Entry := ⟨((-5,50,-250),(-190,166,37),(170,187,34)),4,6,16⟩
/-- Rotation entry 4334 in the three-prime certificates modulo 17. -/
def o17_4334 : Panels.Entry := ⟨((63,216,120),(-216,-12,135),(-120,135,-180)),0,4,11⟩
/-- Rotation entry 4335 in the three-prime certificates modulo 17. -/
def o17_4335 : Panels.Entry := ⟨((135,12,216),(-120,216,63),(-180,-135,120)),0,5,8⟩
/-- Rotation entry 4336 in the three-prime certificates modulo 17. -/
def o17_4336 : Panels.Entry := ⟨((-43,26,250),(-110,-230,5),(226,-107,50)),2,1,13⟩
/-- Rotation entry 4337 in the three-prime certificates modulo 17. -/
def o17_4337 : Panels.Entry := ⟨((15,-180,180),(-180,-135,-120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 4338 in the three-prime certificates modulo 17. -/
def o17_4338 : Panels.Entry := ⟨((-5,250,50),(-250,5,-50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 4339 in the three-prime certificates modulo 17. -/
def o17_4339 : Panels.Entry := ⟨((245,70,10),(70,-235,-70),(-10,70,-245)),4,0,10⟩
/-- Rotation entry 4340 in the three-prime certificates modulo 17. -/
def o17_4340 : Panels.Entry := ⟨((-15,252,-36),(-180,-36,-177),(-180,15,180)),0,6,16⟩
/-- Rotation entry 4341 in the three-prime certificates modulo 17. -/
def o17_4341 : Panels.Entry := ⟨((-15,180,-180),(-252,-36,-15),(-36,177,180)),0,1,7⟩
/-- Rotation entry 4342 in the three-prime certificates modulo 17. -/
def o17_4342 : Panels.Entry := ⟨((135,-180,-120),(-180,-15,-180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 4343 in the three-prime certificates modulo 17. -/
def o17_4343 : Panels.Entry := ⟨((245,70,-10),(-10,70,245),(70,-235,70)),3,0,9⟩
/-- Rotation entry 4344 in the three-prime certificates modulo 17. -/
def o17_4344 : Panels.Entry := ⟨((-135,120,-180),(-120,135,180),(180,180,-15)),0,0,12⟩
/-- Rotation entry 4345 in the three-prime certificates modulo 17. -/
def o17_4345 : Panels.Entry := ⟨((85,170,170),(238,-85,-34),(34,170,-187)),4,3,0⟩
/-- Rotation entry 4346 in the three-prime certificates modulo 17. -/
def o17_4346 : Panels.Entry := ⟨((-15,-180,180),(180,-135,-120),(180,120,135)),0,0,6⟩
/-- Rotation entry 4347 in the three-prime certificates modulo 17. -/
def o17_4347 : Panels.Entry := ⟨((245,-70,10),(70,235,-70),(10,70,245)),2,0,16⟩
/-- Rotation entry 4348 in the three-prime certificates modulo 17. -/
def o17_4348 : Panels.Entry := ⟨((187,50,166),(-34,250,-37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 4349 in the three-prime certificates modulo 17. -/
def o17_4349 : Panels.Entry := ⟨((155,70,190),(14,235,-98),(-202,70,139)),4,2,11⟩
/-- Rotation entry 4350 in the three-prime certificates modulo 17. -/
def o17_4350 : Panels.Entry := ⟨((-85,70,230),(-238,-59,-70),(34,-238,85)),3,1,17⟩
/-- Rotation entry 4351 in the three-prime certificates modulo 17. -/
def o17_4351 : Panels.Entry := ⟨((245,50,50),(-50,-5,250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 4352 in the three-prime certificates modulo 17. -/
def o17_4352 : Panels.Entry := ⟨((153,-96,-180),(-204,-72,-135),(0,225,-120)),0,1,18⟩
/-- Rotation entry 4353 in the three-prime certificates modulo 17. -/
def o17_4353 : Panels.Entry := ⟨((15,-180,-180),(36,180,-177),(252,-15,36)),0,2,8⟩
/-- Rotation entry 4354 in the three-prime certificates modulo 17. -/
def o17_4354 : Panels.Entry := ⟨((153,180,-96),(0,120,225),(204,-135,72)),0,2,18⟩
/-- Rotation entry 4355 in the three-prime certificates modulo 17. -/
def o17_4355 : Panels.Entry := ⟨((135,120,-180),(-12,216,135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 4356 in the three-prime certificates modulo 17. -/
def o17_4356 : Panels.Entry := ⟨((177,-36,-180),(-180,15,-180),(36,252,-15)),0,4,15⟩
/-- Rotation entry 4357 in the three-prime certificates modulo 17. -/
def o17_4357 : Panels.Entry := ⟨((225,-96,72),(-120,-180,135),(0,-153,-204)),0,5,9⟩
/-- Rotation entry 4358 in the three-prime certificates modulo 17. -/
def o17_4358 : Panels.Entry := ⟨((155,-190,-70),(-202,-139,-70),(14,98,-235)),1,4,16⟩
/-- Rotation entry 4359 in the three-prime certificates modulo 17. -/
def o17_4359 : Panels.Entry := ⟨((155,190,-70),(-14,98,235),(202,-139,70)),3,1,10⟩
/-- Rotation entry 4360 in the three-prime certificates modulo 17. -/
def o17_4360 : Panels.Entry := ⟨((245,10,-70),(-34,238,-85),(62,91,230)),3,1,14⟩
/-- Rotation entry 4361 in the three-prime certificates modulo 17. -/
def o17_4361 : Panels.Entry := ⟨((155,-110,170),(-170,-187,34),(110,-134,-187)),3,5,1⟩
/-- Rotation entry 4362 in the three-prime certificates modulo 17. -/
def o17_4362 : Panels.Entry := ⟨((5,-110,-230),(-22,229,-110),(254,22,-5)),4,1,6⟩
/-- Rotation entry 4363 in the three-prime certificates modulo 17. -/
def o17_4363 : Panels.Entry := ⟨((181,-142,110),(-170,-85,170),(-58,-194,-155)),4,1,11⟩
/-- Rotation entry 4364 in the three-prime certificates modulo 17. -/
def o17_4364 : Panels.Entry := ⟨((155,-110,-170),(-70,-230,85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 4365 in the three-prime certificates modulo 17. -/
def o17_4365 : Panels.Entry := ⟨((197,154,50),(-70,10,245),(146,-203,50)),3,4,6⟩
/-- Rotation entry 4366 in the three-prime certificates modulo 17. -/
def o17_4366 : Panels.Entry := ⟨((187,-34,170),(-166,37,190),(-50,-250,5)),4,1,8⟩
/-- Rotation entry 4367 in the three-prime certificates modulo 17. -/
def o17_4367 : Panels.Entry := ⟨((107,226,-50),(26,43,250),(230,-110,-5)),4,1,12⟩
/-- Rotation entry 4368 in the three-prime certificates modulo 17. -/
def o17_4368 : Panels.Entry := ⟨((91,230,62),(10,-70,245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 4369 in the three-prime certificates modulo 17. -/
def o17_4369 : Panels.Entry := ⟨((85,-170,170),(70,-155,-190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 4370 in the three-prime certificates modulo 17. -/
def o17_4370 : Panels.Entry := ⟨((5,110,-230),(22,229,110),(254,-22,-5)),2,4,8⟩
/-- Rotation entry 4371 in the three-prime certificates modulo 17. -/
def o17_4371 : Panels.Entry := ⟨((139,98,-190),(-202,-14,-155),(-70,235,70)),4,4,10⟩
/-- Rotation entry 4372 in the three-prime certificates modulo 17. -/
def o17_4372 : Panels.Entry := ⟨((-5,-190,170),(-118,-149,-170),(226,-82,-85)),4,1,4⟩
/-- Rotation entry 4373 in the three-prime certificates modulo 17. -/
def o17_4373 : Panels.Entry := ⟨((5,250,-50),(-50,50,245),(250,5,50)),4,0,14⟩
/-- Rotation entry 4374 in the three-prime certificates modulo 17. -/
def o17_4374 : Panels.Entry := ⟨((5,-190,-170),(110,155,-170),(230,-70,85)),2,0,1⟩
/-- Rotation entry 4375 in the three-prime certificates modulo 17. -/
def o17_4375 : Panels.Entry := ⟨((139,202,70),(190,-155,70),(98,14,-235)),1,1,7⟩
/-- Rotation entry 4376 in the three-prime certificates modulo 17. -/
def o17_4376 : Panels.Entry := ⟨((235,-70,-70),(14,202,-155),(98,139,190)),4,1,5⟩
/-- Rotation entry 4377 in the three-prime certificates modulo 17. -/
def o17_4377 : Panels.Entry := ⟨((-85,34,-238),(170,187,-34),(170,-170,-85)),3,5,0⟩
/-- Rotation entry 4378 in the three-prime certificates modulo 17. -/
def o17_4378 : Panels.Entry := ⟨((-155,-110,-170),(-70,230,-85),(190,-5,-170)),1,0,4⟩
/-- Rotation entry 4379 in the three-prime certificates modulo 17. -/
def o17_4379 : Panels.Entry := ⟨((-5,-50,-250),(-170,187,-34),(190,166,-37)),2,5,10⟩
/-- Rotation entry 4380 in the three-prime certificates modulo 17. -/
def o17_4380 : Panels.Entry := ⟨((5,-170,-190),(-118,-170,149),(-226,85,-82)),3,3,2⟩
/-- Rotation entry 4381 in the three-prime certificates modulo 17. -/
def o17_4381 : Panels.Entry := ⟨((-5,-230,-110),(170,-85,170),(-190,-70,155)),1,0,6⟩
/-- Rotation entry 4382 in the three-prime certificates modulo 17. -/
def o17_4382 : Panels.Entry := ⟨((85,170,-170),(230,-5,110),(70,-190,-155)),3,0,16⟩
/-- Rotation entry 4383 in the three-prime certificates modulo 17. -/
def o17_4383 : Panels.Entry := ⟨((-135,-120,-180),(-72,225,-96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 4384 in the three-prime certificates modulo 17. -/
def o17_4384 : Panels.Entry := ⟨((153,0,-204),(-96,-225,-72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 4385 in the three-prime certificates modulo 17. -/
def o17_4385 : Panels.Entry := ⟨((245,-10,-70),(34,238,85),(62,-91,230)),1,4,12⟩
/-- Rotation entry 4386 in the three-prime certificates modulo 17. -/
def o17_4386 : Panels.Entry := ⟨((43,26,-250),(-110,230,5),(226,107,50)),4,4,11⟩
/-- Rotation entry 4387 in the three-prime certificates modulo 17. -/
def o17_4387 : Panels.Entry := ⟨((-149,-82,-190),(-118,226,-5),(170,85,-170)),4,1,7⟩
/-- Rotation entry 4388 in the three-prime certificates modulo 17. -/
def o17_4388 : Panels.Entry := ⟨((107,26,-230),(50,-250,-5),(-226,-43,-110)),2,1,6⟩
/-- Rotation entry 4389 in the three-prime certificates modulo 17. -/
def o17_4389 : Panels.Entry := ⟨((63,216,-120),(216,12,135),(120,-135,-180)),0,4,12⟩
/-- Rotation entry 4390 in the three-prime certificates modulo 17. -/
def o17_4390 : Panels.Entry := ⟨((197,70,146),(-154,10,203),(50,-245,50)),3,2,15⟩
/-- Rotation entry 4391 in the three-prime certificates modulo 17. -/
def o17_4391 : Panels.Entry := ⟨((235,-14,98),(70,202,-139),(-70,155,190)),2,5,14⟩
/-- Rotation entry 4392 in the three-prime certificates modulo 17. -/
def o17_4392 : Panels.Entry := ⟨((85,-34,238),(-230,-85,70),(70,-238,-59)),3,5,2⟩
/-- Rotation entry 4393 in the three-prime certificates modulo 17. -/
def o17_4393 : Panels.Entry := ⟨((5,-230,110),(50,-107,-226),(250,26,43)),3,5,8⟩
/-- Rotation entry 4394 in the three-prime certificates modulo 17. -/
def o17_4394 : Panels.Entry := ⟨((149,-190,-82),(-118,5,-226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 4395 in the three-prime certificates modulo 17. -/
def o17_4395 : Panels.Entry := ⟨((155,70,-190),(110,-230,5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 4396 in the three-prime certificates modulo 17. -/
def o17_4396 : Panels.Entry := ⟨((155,-170,-110),(-194,-85,-142),(58,170,-181)),4,2,2⟩
/-- Rotation entry 4397 in the three-prime certificates modulo 17. -/
def o17_4397 : Panels.Entry := ⟨((-133,106,-190),(-70,190,155),(206,133,-70)),3,1,16⟩
/-- Rotation entry 4398 in the three-prime certificates modulo 17. -/
def o17_4398 : Panels.Entry := ⟨((5,190,-170),(-230,-70,-85),(-110,155,170)),4,0,4⟩
/-- Rotation entry 4399 in the three-prime certificates modulo 17. -/
def o17_4399 : Panels.Entry := ⟨((197,154,-50),(146,-203,-50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 4400 in the three-prime certificates modulo 17. -/
def o17_4400 : Panels.Entry := ⟨((139,-70,-202),(190,-70,155),(-98,-235,14)),4,3,7⟩
/-- Rotation entry 4401 in the three-prime certificates modulo 17. -/
def o17_4401 : Panels.Entry := ⟨((107,-26,-230),(50,250,-5),(-226,43,-110)),4,4,8⟩
/-- Rotation entry 4402 in the three-prime certificates modulo 17. -/
def o17_4402 : Panels.Entry := ⟨((15,180,180),(180,-135,120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 4403 in the three-prime certificates modulo 17. -/
def o17_4403 : Panels.Entry := ⟨((133,-190,-106),(70,155,-190),(206,70,133)),4,2,12⟩
/-- Rotation entry 4404 in the three-prime certificates modulo 17. -/
def o17_4404 : Panels.Entry := ⟨((187,-170,34),(-166,-190,-37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 4405 in the three-prime certificates modulo 17. -/
def o17_4405 : Panels.Entry := ⟨((-5,-230,110),(-50,-107,-226),(250,-26,-43)),2,5,5⟩
/-- Rotation entry 4406 in the three-prime certificates modulo 17. -/
def o17_4406 : Panels.Entry := ⟨((245,50,-50),(10,154,203),(70,-197,146)),2,6,6⟩
/-- Rotation entry 4407 in the three-prime certificates modulo 17. -/
def o17_4407 : Panels.Entry := ⟨((37,-34,250),(-190,-170,5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 4408 in the three-prime certificates modulo 17. -/
def o17_4408 : Panels.Entry := ⟨((91,-10,238),(-230,-70,85),(62,-245,-34)),3,2,4⟩
/-- Rotation entry 4409 in the three-prime certificates modulo 17. -/
def o17_4409 : Panels.Entry := ⟨((245,34,62),(-10,238,-91),(-70,85,230)),3,5,3⟩
/-- Rotation entry 4410 in the three-prime certificates modulo 17. -/
def o17_4410 : Panels.Entry := ⟨((139,-190,98),(-202,-155,-14),(70,-70,-235)),4,3,13⟩
/-- Rotation entry 4411 in the three-prime certificates modulo 17. -/
def o17_4411 : Panels.Entry := ⟨((245,-70,-10),(-70,-235,-70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 4412 in the three-prime certificates modulo 17. -/
def o17_4412 : Panels.Entry := ⟨((5,50,250),(-250,50,-5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 4413 in the three-prime certificates modulo 17. -/
def o17_4413 : Panels.Entry := ⟨((-63,-120,216),(-120,-180,-135),(216,-135,-12)),0,2,10⟩
/-- Rotation entry 4414 in the three-prime certificates modulo 17. -/
def o17_4414 : Panels.Entry := ⟨((231,-108,0),(108,231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 4415 in the three-prime certificates modulo 17. -/
def o17_4415 : Panels.Entry := ⟨((187,34,-170),(-50,250,-5),(166,37,190)),1,4,5⟩
/-- Rotation entry 4416 in the three-prime certificates modulo 17. -/
def o17_4416 : Panels.Entry := ⟨((181,142,110),(-58,194,-155),(-170,85,170)),2,4,13⟩
/-- Rotation entry 4417 in the three-prime certificates modulo 17. -/
def o17_4417 : Panels.Entry := ⟨((5,-170,190),(-226,85,82),(-118,-170,-149)),4,2,3⟩
/-- Rotation entry 4418 in the three-prime certificates modulo 17. -/
def o17_4418 : Panels.Entry := ⟨((85,170,170),(-194,155,-58),(142,110,-181)),4,3,15⟩
/-- Rotation entry 4419 in the three-prime certificates modulo 17. -/
def o17_4419 : Panels.Entry := ⟨((187,110,134),(34,170,-187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 4420 in the three-prime certificates modulo 17. -/
def o17_4420 : Panels.Entry := ⟨((-85,82,226),(-170,-190,5),(170,-149,118)),4,5,18⟩
/-- Rotation entry 4421 in the three-prime certificates modulo 17. -/
def o17_4421 : Panels.Entry := ⟨((-85,-230,70),(170,-110,-155),(170,-5,190)),4,0,17⟩
/-- Rotation entry 4422 in the three-prime certificates modulo 17. -/
def o17_4422 : Panels.Entry := ⟨((5,-22,254),(-110,229,22),(-230,-110,-5)),1,5,13⟩
/-- Rotation entry 4423 in the three-prime certificates modulo 17. -/
def o17_4423 : Panels.Entry := ⟨((-187,-34,170),(-34,-238,-85),(170,-85,170)),1,4,0⟩
/-- Rotation entry 4424 in the three-prime certificates modulo 17. -/
def o17_4424 : Panels.Entry := ⟨((-135,-72,204),(120,-225,0),(180,96,153)),0,5,1⟩
/-- Rotation entry 4425 in the three-prime certificates modulo 17. -/
def o17_4425 : Panels.Entry := ⟨((63,-216,120),(-216,12,135),(-120,-135,-180)),0,1,13⟩
/-- Rotation entry 4426 in the three-prime certificates modulo 17. -/
def o17_4426 : Panels.Entry := ⟨((245,-10,70),(-50,154,197),(-50,-203,146)),2,5,11⟩
/-- Rotation entry 4427 in the three-prime certificates modulo 17. -/
def o17_4427 : Panels.Entry := ⟨((85,170,170),(-70,190,-155),(-230,5,110)),4,0,15⟩
/-- Rotation entry 4428 in the three-prime certificates modulo 17. -/
def o17_4428 : Panels.Entry := ⟨((-15,-36,252),(-180,-177,-36),(180,-180,-15)),0,5,14⟩
/-- Rotation entry 4429 in the three-prime certificates modulo 17. -/
def o17_4429 : Panels.Entry := ⟨((133,-70,206),(190,155,-70),(-106,190,133)),4,3,6⟩
/-- Rotation entry 4430 in the three-prime certificates modulo 17. -/
def o17_4430 : Panels.Entry := ⟨((-149,-170,-118),(82,85,-226),(190,-170,5)),2,3,2⟩
/-- Rotation entry 4431 in the three-prime certificates modulo 17. -/
def o17_4431 : Panels.Entry := ⟨((-85,-226,82),(-170,118,149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 4432 in the three-prime certificates modulo 17. -/
def o17_4432 : Panels.Entry := ⟨((43,-226,-110),(250,50,-5),(26,-107,230)),3,1,15⟩
/-- Rotation entry 4433 in the three-prime certificates modulo 17. -/
def o17_4433 : Panels.Entry := ⟨((85,-170,-170),(142,181,-110),(194,-58,155)),1,1,13⟩
/-- Rotation entry 4434 in the three-prime certificates modulo 17. -/
def o17_4434 : Panels.Entry := ⟨((149,-190,82),(-118,5,226),(-170,-170,-85)),2,2,8⟩
/-- Rotation entry 4435 in the three-prime certificates modulo 17. -/
def o17_4435 : Panels.Entry := ⟨((187,-34,-170),(-110,170,-155),(134,187,110)),3,1,2⟩
/-- Rotation entry 4436 in the three-prime certificates modulo 17. -/
def o17_4436 : Panels.Entry := ⟨((5,-190,170),(-226,-82,-85),(118,-149,-170)),1,4,1⟩
/-- Rotation entry 4437 in the three-prime certificates modulo 17. -/
def o17_4437 : Panels.Entry := ⟨((-5,-118,226),(190,149,82),(170,-170,-85)),3,5,10⟩
/-- Rotation entry 4438 in the three-prime certificates modulo 17. -/
def o17_4438 : Panels.Entry := ⟨((85,70,-230),(-170,190,-5),(170,155,110)),1,0,18⟩
/-- Rotation entry 4439 in the three-prime certificates modulo 17. -/
def o17_4439 : Panels.Entry := ⟨((85,-230,70),(-170,-5,190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 4440 in the three-prime certificates modulo 17. -/
def o17_4440 : Panels.Entry := ⟨((-85,-170,-170),(170,-170,85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 4441 in the three-prime certificates modulo 17. -/
def o17_4441 : Panels.Entry := ⟨((-245,10,70),(-10,245,-70),(-70,-70,-235)),1,0,12⟩
/-- Rotation entry 4442 in the three-prime certificates modulo 17. -/
def o17_4442 : Panels.Entry := ⟨((-245,10,-70),(-10,245,70),(70,70,-235)),2,0,11⟩
/-- Rotation entry 4443 in the three-prime certificates modulo 17. -/
def o17_4443 : Panels.Entry := ⟨((-15,-180,-180),(36,-180,177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 4444 in the three-prime certificates modulo 17. -/
def o17_4444 : Panels.Entry := ⟨((-135,-180,-120),(216,-120,-63),(-12,-135,216)),0,3,16⟩
/-- Rotation entry 4445 in the three-prime certificates modulo 17. -/
def o17_4445 : Panels.Entry := ⟨((-135,180,-120),(72,-96,-225),(-204,-153,0)),0,4,10⟩
/-- Rotation entry 4446 in the three-prime certificates modulo 17. -/
def o17_4446 : Panels.Entry := ⟨((-135,-216,-12),(180,-120,135),(-120,63,216)),0,6,8⟩
/-- Rotation entry 4447 in the three-prime certificates modulo 17. -/
def o17_4447 : Panels.Entry := ⟨((-15,-36,-252),(180,-180,15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 4448 in the three-prime certificates modulo 17. -/
def o17_4448 : Panels.Entry := ⟨((-203,154,10),(50,50,245),(-146,-197,70)),1,4,11⟩
/-- Rotation entry 4449 in the three-prime certificates modulo 17. -/
def o17_4449 : Panels.Entry := ⟨((-85,-238,-34),(70,-59,238),(-230,70,85)),1,5,1⟩
/-- Rotation entry 4450 in the three-prime certificates modulo 17. -/
def o17_4450 : Panels.Entry := ⟨((-91,-238,10),(-62,34,245),(-230,85,-70)),2,1,3⟩
/-- Rotation entry 4451 in the three-prime certificates modulo 17. -/
def o17_4451 : Panels.Entry := ⟨((-245,70,-10),(50,146,-203),(-50,-197,-154)),2,6,16⟩
/-- Rotation entry 4452 in the three-prime certificates modulo 17. -/
def o17_4452 : Panels.Entry := ⟨((-203,-154,10),(50,-50,245),(-146,197,70)),3,1,13⟩
/-- Rotation entry 4453 in the three-prime certificates modulo 17. -/
def o17_4453 : Panels.Entry := ⟨((-203,50,-146),(10,245,70),(154,50,-197)),3,3,14⟩
/-- Rotation entry 4454 in the three-prime certificates modulo 17. -/
def o17_4454 : Panels.Entry := ⟨((-203,-10,154),(-50,245,-50),(-146,-70,-197)),3,3,15⟩
/-- Rotation entry 4455 in the three-prime certificates modulo 17. -/
def o17_4455 : Panels.Entry := ⟨((-255,0,0),(0,255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 4456 in the three-prime certificates modulo 17. -/
def o17_4456 : Panels.Entry := ⟨((-187,34,-170),(170,85,-170),(34,-238,-85)),4,1,0⟩
/-- Rotation entry 4457 in the three-prime certificates modulo 17. -/
def o17_4457 : Panels.Entry := ⟨((-155,70,190),(110,230,5),(-170,85,-170)),1,0,14⟩
/-- Rotation entry 4458 in the three-prime certificates modulo 17. -/
def o17_4458 : Panels.Entry := ⟨((-225,72,96),(120,135,180),(0,204,-153)),0,5,13⟩
/-- Rotation entry 4459 in the three-prime certificates modulo 17. -/
def o17_4459 : Panels.Entry := ⟨((-255,0,0),(0,-108,231),(0,231,108)),0,5,18⟩
/-- Rotation entry 4460 in the three-prime certificates modulo 17. -/
def o17_4460 : Panels.Entry := ⟨((-135,204,-72),(180,153,96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 4461 in the three-prime certificates modulo 17. -/
def o17_4461 : Panels.Entry := ⟨((-245,70,10),(-62,-230,91),(34,85,238)),1,3,15⟩
/-- Rotation entry 4462 in the three-prime certificates modulo 17. -/
def o17_4462 : Panels.Entry := ⟨((-235,-70,-70),(14,-202,155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 4463 in the three-prime certificates modulo 17. -/
def o17_4463 : Panels.Entry := ⟨((-107,226,-50),(230,110,5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 4464 in the three-prime certificates modulo 17. -/
def o17_4464 : Panels.Entry := ⟨((-155,110,-170),(194,142,-85),(58,-181,-170)),3,1,1⟩
/-- Rotation entry 4465 in the three-prime certificates modulo 17. -/
def o17_4465 : Panels.Entry := ⟨((-229,22,110),(110,-5,230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 4466 in the three-prime certificates modulo 17. -/
def o17_4466 : Panels.Entry := ⟨((-37,166,-190),(34,-187,-170),(-250,-50,5)),3,4,15⟩
/-- Rotation entry 4467 in the three-prime certificates modulo 17. -/
def o17_4467 : Panels.Entry := ⟨((5,118,-226),(170,-170,-85),(-190,-149,-82)),3,5,10⟩
/-- Rotation entry 4468 in the three-prime certificates modulo 17. -/
def o17_4468 : Panels.Entry := ⟨((-91,238,10),(-62,-34,245),(-230,-85,-70)),4,4,3⟩
/-- Rotation entry 4469 in the three-prime certificates modulo 17. -/
def o17_4469 : Panels.Entry := ⟨((-155,-70,-190),(-70,-206,133),(-190,133,106)),4,6,11⟩
/-- Rotation entry 4470 in the three-prime certificates modulo 17. -/
def o17_4470 : Panels.Entry := ⟨((-235,-14,-98),(70,-202,-139),(-70,-155,190)),4,6,12⟩
/-- Rotation entry 4471 in the three-prime certificates modulo 17. -/
def o17_4471 : Panels.Entry := ⟨((5,230,-110),(-190,-70,-155),(-170,85,170)),2,0,5⟩
/-- Rotation entry 4472 in the three-prime certificates modulo 17. -/
def o17_4472 : Panels.Entry := ⟨((153,204,0),(96,-72,-225),(-180,135,-120)),0,1,5⟩
/-- Rotation entry 4473 in the three-prime certificates modulo 17. -/
def o17_4473 : Panels.Entry := ⟨((-63,120,216),(120,-180,135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 4474 in the three-prime certificates modulo 17. -/
def o17_4474 : Panels.Entry := ⟨((-135,216,12),(-180,-120,135),(120,63,216)),0,6,5⟩
/-- Rotation entry 4475 in the three-prime certificates modulo 17. -/
def o17_4475 : Panels.Entry := ⟨((91,10,238),(230,-70,-85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 4476 in the three-prime certificates modulo 17. -/
def o17_4476 : Panels.Entry := ⟨((-85,170,170),(-82,-190,149),(226,-5,118)),1,2,13⟩
/-- Rotation entry 4477 in the three-prime certificates modulo 17. -/
def o17_4477 : Panels.Entry := ⟨((155,170,110),(110,-187,134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 4478 in the three-prime certificates modulo 17. -/
def o17_4478 : Panels.Entry := ⟨((187,166,50),(170,-190,-5),(34,37,-250)),2,1,17⟩
/-- Rotation entry 4479 in the three-prime certificates modulo 17. -/
def o17_4479 : Panels.Entry := ⟨((107,50,226),(230,5,-110),(-26,250,-43)),2,2,9⟩
/-- Rotation entry 4480 in the three-prime certificates modulo 17. -/
def o17_4480 : Panels.Entry := ⟨((187,34,170),(166,37,-190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 4481 in the three-prime certificates modulo 17. -/
def o17_4481 : Panels.Entry := ⟨((155,202,14),(190,-139,-98),(-70,70,-235)),3,6,14⟩
/-- Rotation entry 4482 in the three-prime certificates modulo 17. -/
def o17_4482 : Panels.Entry := ⟨((-5,50,250),(230,-107,26),(110,226,-43)),3,6,15⟩
/-- Rotation entry 4483 in the three-prime certificates modulo 17. -/
def o17_4483 : Panels.Entry := ⟨((-37,34,250),(166,-187,50),(190,170,5)),4,1,2⟩
/-- Rotation entry 4484 in the three-prime certificates modulo 17. -/
def o17_4484 : Panels.Entry := ⟨((187,170,-34),(110,-155,-170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 4485 in the three-prime certificates modulo 17. -/
def o17_4485 : Panels.Entry := ⟨((-135,180,120),(-216,-120,-63),(12,-135,216)),0,2,9⟩
/-- Rotation entry 4486 in the three-prime certificates modulo 17. -/
def o17_4486 : Panels.Entry := ⟨((225,-72,96),(120,135,-180),(0,204,153)),0,6,14⟩
/-- Rotation entry 4487 in the three-prime certificates modulo 17. -/
def o17_4487 : Panels.Entry := ⟨((203,154,10),(146,-197,70),(50,-50,-245)),4,1,14⟩
/-- Rotation entry 4488 in the three-prime certificates modulo 17. -/
def o17_4488 : Panels.Entry := ⟨((-91,238,-10),(62,34,245),(230,85,-70)),3,4,2⟩
/-- Rotation entry 4489 in the three-prime certificates modulo 17. -/
def o17_4489 : Panels.Entry := ⟨((-225,0,120),(72,-204,135),(96,153,180)),0,1,3⟩
/-- Rotation entry 4490 in the three-prime certificates modulo 17. -/
def o17_4490 : Panels.Entry := ⟨((-5,110,230),(-170,170,-85),(-190,-155,70)),4,0,6⟩
/-- Rotation entry 4491 in the three-prime certificates modulo 17. -/
def o17_4491 : Panels.Entry := ⟨((-155,190,70),(-170,-170,85),(110,5,230)),1,0,16⟩
/-- Rotation entry 4492 in the three-prime certificates modulo 17. -/
def o17_4492 : Panels.Entry := ⟨((-5,170,-190),(-110,170,155),(230,85,70)),4,0,3⟩
/-- Rotation entry 4493 in the three-prime certificates modulo 17. -/
def o17_4493 : Panels.Entry := ⟨((149,118,170),(190,5,-170),(-82,226,-85)),3,4,1⟩
/-- Rotation entry 4494 in the three-prime certificates modulo 17. -/
def o17_4494 : Panels.Entry := ⟨((85,230,70),(34,-85,238),(238,-70,-59)),3,3,18⟩
/-- Rotation entry 4495 in the three-prime certificates modulo 17. -/
def o17_4495 : Panels.Entry := ⟨((85,194,142),(170,-155,110),(170,58,-181)),3,5,17⟩
/-- Rotation entry 4496 in the three-prime certificates modulo 17. -/
def o17_4496 : Panels.Entry := ⟨((-5,170,-190),(230,85,70),(-110,170,155)),4,0,3⟩
/-- Rotation entry 4497 in the three-prime certificates modulo 17. -/
def o17_4497 : Panels.Entry := ⟨((135,204,-72),(120,0,225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 4498 in the three-prime certificates modulo 17. -/
def o17_4498 : Panels.Entry := ⟨((-155,170,-110),(-58,-170,-181),(-194,-85,142)),3,3,3⟩
/-- Rotation entry 4499 in the three-prime certificates modulo 17. -/
def o17_4499 : Panels.Entry := ⟨((107,-50,226),(230,-5,-110),(26,250,43)),4,2,15⟩
/-- Rotation entry 4500 in the three-prime certificates modulo 17. -/
def o17_4500 : Panels.Entry := ⟨((5,226,118),(190,-82,149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 4501 in the three-prime certificates modulo 17. -/
def o17_4501 : Panels.Entry := ⟨((5,230,110),(250,-26,43),(50,107,-226)),1,6,6⟩
/-- Rotation entry 4502 in the three-prime certificates modulo 17. -/
def o17_4502 : Panels.Entry := ⟨((-85,82,-226),(-170,-190,-5),(-170,149,118)),3,6,17⟩
/-- Rotation entry 4503 in the three-prime certificates modulo 17. -/
def o17_4503 : Panels.Entry := ⟨((-225,0,-120),(-120,0,225),(0,255,0)),0,0,2⟩
/-- Rotation entry 4504 in the three-prime certificates modulo 17. -/
def o17_4504 : Panels.Entry := ⟨((-235,70,-70),(-98,-190,139),(-14,155,202)),3,3,6⟩
/-- Rotation entry 4505 in the three-prime certificates modulo 17. -/
def o17_4505 : Panels.Entry := ⟨((139,202,-70),(-98,-14,-235),(-190,155,70)),2,1,8⟩
/-- Rotation entry 4506 in the three-prime certificates modulo 17. -/
def o17_4506 : Panels.Entry := ⟨((181,110,142),(58,155,-194),(-170,170,85)),3,3,10⟩
/-- Rotation entry 4507 in the three-prime certificates modulo 17. -/
def o17_4507 : Panels.Entry := ⟨((-5,170,190),(50,187,-166),(-250,34,-37)),3,6,2⟩
/-- Rotation entry 4508 in the three-prime certificates modulo 17. -/
def o17_4508 : Panels.Entry := ⟨((-187,110,-134),(-170,-155,110),(-34,170,187)),2,3,17⟩
/-- Rotation entry 4509 in the three-prime certificates modulo 17. -/
def o17_4509 : Panels.Entry := ⟨((85,170,-170),(-34,-170,-187),(-238,85,-34)),3,2,0⟩
/-- Rotation entry 4510 in the three-prime certificates modulo 17. -/
def o17_4510 : Panels.Entry := ⟨((-135,120,180),(-120,135,-180),(-180,-180,-15)),0,0,11⟩
/-- Rotation entry 4511 in the three-prime certificates modulo 17. -/
def o17_4511 : Panels.Entry := ⟨((5,170,190),(250,34,-37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 4512 in the three-prime certificates modulo 17. -/
def o17_4512 : Panels.Entry := ⟨((-245,62,34),(-70,-230,-85),(10,-91,238)),3,6,1⟩
/-- Rotation entry 4513 in the three-prime certificates modulo 17. -/
def o17_4513 : Panels.Entry := ⟨((225,120,0),(96,-180,153),(72,-135,-204)),0,2,1⟩
/-- Rotation entry 4514 in the three-prime certificates modulo 17. -/
def o17_4514 : Panels.Entry := ⟨((15,180,-180),(36,-180,-177),(-252,-15,-36)),0,2,6⟩
/-- Rotation entry 4515 in the three-prime certificates modulo 17. -/
def o17_4515 : Panels.Entry := ⟨((39,0,-252),(-252,0,-39),(0,255,0)),0,3,3⟩
/-- Rotation entry 4516 in the three-prime certificates modulo 17. -/
def o17_4516 : Panels.Entry := ⟨((153,96,-180),(0,-225,-120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 4517 in the three-prime certificates modulo 17. -/
def o17_4517 : Panels.Entry := ⟨((43,110,-226),(-250,-5,-50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 4518 in the three-prime certificates modulo 17. -/
def o17_4518 : Panels.Entry := ⟨((85,-34,-238),(-230,-85,-70),(-70,238,-59)),4,6,3⟩
/-- Rotation entry 4519 in the three-prime certificates modulo 17. -/
def o17_4519 : Panels.Entry := ⟨((85,230,-70),(34,-85,-238),(-238,70,-59)),4,2,17⟩
/-- Rotation entry 4520 in the three-prime certificates modulo 17. -/
def o17_4520 : Panels.Entry := ⟨((5,50,-250),(-50,-245,-50),(-250,50,5)),1,0,9⟩
/-- Rotation entry 4521 in the three-prime certificates modulo 17. -/
def o17_4521 : Panels.Entry := ⟨((5,170,-190),(230,-85,-70),(-110,-170,-155)),1,0,2⟩
/-- Rotation entry 4522 in the three-prime certificates modulo 17. -/
def o17_4522 : Panels.Entry := ⟨((107,-50,-226),(-26,-250,43),(-230,5,-110)),3,3,16⟩
/-- Rotation entry 4523 in the three-prime certificates modulo 17. -/
def o17_4523 : Panels.Entry := ⟨((-197,70,-146),(-154,-10,203),(50,245,50)),1,2,9⟩
/-- Rotation entry 4524 in the three-prime certificates modulo 17. -/
def o17_4524 : Panels.Entry := ⟨((-85,170,170),(226,118,-5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 4525 in the three-prime certificates modulo 17. -/
def o17_4525 : Panels.Entry := ⟨((-155,58,-194),(-170,-170,85),(-110,181,142)),1,6,7⟩
/-- Rotation entry 4526 in the three-prime certificates modulo 17. -/
def o17_4526 : Panels.Entry := ⟨((85,34,-238),(-170,-170,-85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 4527 in the three-prime certificates modulo 17. -/
def o17_4527 : Panels.Entry := ⟨((85,238,-34),(170,-34,187),(170,-85,-170)),2,6,0⟩
/-- Rotation entry 4528 in the three-prime certificates modulo 17. -/
def o17_4528 : Panels.Entry := ⟨((-85,170,-170),(-82,-190,-149),(-226,5,118)),2,3,14⟩
/-- Rotation entry 4529 in the three-prime certificates modulo 17. -/
def o17_4529 : Panels.Entry := ⟨((5,226,-118),(170,85,170),(190,-82,-149)),3,6,12⟩
/-- Rotation entry 4530 in the three-prime certificates modulo 17. -/
def o17_4530 : Panels.Entry := ⟨((85,238,34),(-70,-10,245),(230,-91,62)),1,5,8⟩
/-- Rotation entry 4531 in the three-prime certificates modulo 17. -/
def o17_4531 : Panels.Entry := ⟨((-5,190,-170),(250,37,34),(50,-166,-187)),1,6,1⟩
/-- Rotation entry 4532 in the three-prime certificates modulo 17. -/
def o17_4532 : Panels.Entry := ⟨((-245,-10,-70),(-50,203,146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 4533 in the three-prime certificates modulo 17. -/
def o17_4533 : Panels.Entry := ⟨((-245,-50,-50),(70,-197,-146),(10,154,-203)),1,5,5⟩
/-- Rotation entry 4534 in the three-prime certificates modulo 17. -/
def o17_4534 : Panels.Entry := ⟨((-133,190,-106),(70,155,190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 4535 in the three-prime certificates modulo 17. -/
def o17_4535 : Panels.Entry := ⟨((-187,170,-34),(-110,-155,-170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 4536 in the three-prime certificates modulo 17. -/
def o17_4536 : Panels.Entry := ⟨((5,-50,-250),(-190,166,-37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 4537 in the three-prime certificates modulo 17. -/
def o17_4537 : Panels.Entry := ⟨((-235,98,-14),(-70,-190,-155),(-70,-139,202)),2,6,9⟩
/-- Rotation entry 4538 in the three-prime certificates modulo 17. -/
def o17_4538 : Panels.Entry := ⟨((85,170,170),(194,58,-155),(-142,181,-110)),4,4,12⟩
/-- Rotation entry 4539 in the three-prime certificates modulo 17. -/
def o17_4539 : Panels.Entry := ⟨((85,142,194),(170,-181,58),(-170,-110,155)),2,6,18⟩
/-- Rotation entry 4540 in the three-prime certificates modulo 17. -/
def o17_4540 : Panels.Entry := ⟨((-155,-70,190),(190,-133,106),(70,206,133)),3,5,12⟩
/-- Rotation entry 4541 in the three-prime certificates modulo 17. -/
def o17_4541 : Panels.Entry := ⟨((-245,-10,70),(50,-203,146),(50,154,197)),3,5,14⟩
/-- Rotation entry 4542 in the three-prime certificates modulo 17. -/
def o17_4542 : Panels.Entry := ⟨((-225,120,0),(0,0,-255),(-120,-225,0)),0,0,4⟩
/-- Rotation entry 4543 in the three-prime certificates modulo 17. -/
def o17_4543 : Panels.Entry := ⟨((-235,-70,70),(70,-245,-10),(70,10,245)),2,0,7⟩
/-- Rotation entry 4544 in the three-prime certificates modulo 17. -/
def o17_4544 : Panels.Entry := ⟨((-245,-70,-10),(62,-230,91),(-34,85,238)),4,2,10⟩
/-- Rotation entry 4545 in the three-prime certificates modulo 17. -/
def o17_4545 : Panels.Entry := ⟨((-155,110,170),(58,-181,170),(194,142,85)),4,1,1⟩
/-- Rotation entry 4546 in the three-prime certificates modulo 17. -/
def o17_4546 : Panels.Entry := ⟨((-153,204,0),(180,135,-120),(-96,-72,-225)),0,4,8⟩
/-- Rotation entry 4547 in the three-prime certificates modulo 17. -/
def o17_4547 : Panels.Entry := ⟨((-133,106,190),(-206,-133,-70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 4548 in the three-prime certificates modulo 17. -/
def o17_4548 : Panels.Entry := ⟨((85,34,238),(170,170,-85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 4549 in the three-prime certificates modulo 17. -/
def o17_4549 : Panels.Entry := ⟨((-149,82,190),(170,-85,170),(-118,-226,5)),1,4,6⟩
/-- Rotation entry 4550 in the three-prime certificates modulo 17. -/
def o17_4550 : Panels.Entry := ⟨((-155,-190,-70),(110,-5,-230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 4551 in the three-prime certificates modulo 17. -/
def o17_4551 : Panels.Entry := ⟨((187,-134,-110),(170,110,155),(-34,-187,170)),1,1,17⟩
/-- Rotation entry 4552 in the three-prime certificates modulo 17. -/
def o17_4552 : Panels.Entry := ⟨((5,-250,50),(-230,-26,-107),(110,-43,-226)),1,6,11⟩
/-- Rotation entry 4553 in the three-prime certificates modulo 17. -/
def o17_4553 : Panels.Entry := ⟨((-107,-230,26),(-226,110,43),(-50,-5,-250)),2,3,6⟩
/-- Rotation entry 4554 in the three-prime certificates modulo 17. -/
def o17_4554 : Panels.Entry := ⟨((-85,-238,34),(-230,70,-85),(70,-59,-238)),2,6,1⟩
/-- Rotation entry 4555 in the three-prime certificates modulo 17. -/
def o17_4555 : Panels.Entry := ⟨((5,-250,-50),(-170,34,-187),(190,37,-166)),2,6,12⟩
/-- Rotation entry 4556 in the three-prime certificates modulo 17. -/
def o17_4556 : Panels.Entry := ⟨((-85,-230,-70),(34,62,-245),(238,-91,10)),3,1,18⟩
/-- Rotation entry 4557 in the three-prime certificates modulo 17. -/
def o17_4557 : Panels.Entry := ⟨((-85,-170,170),(-82,190,149),(226,5,118)),3,2,11⟩
/-- Rotation entry 4558 in the three-prime certificates modulo 17. -/
def o17_4558 : Panels.Entry := ⟨((155,-170,110),(110,187,134),(170,34,-187)),3,6,3⟩
/-- Rotation entry 4559 in the three-prime certificates modulo 17. -/
def o17_4559 : Panels.Entry := ⟨((-153,0,204),(-180,-120,-135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 4560 in the three-prime certificates modulo 17. -/
def o17_4560 : Panels.Entry := ⟨((-135,-120,180),(72,-225,-96),(204,0,153)),0,3,13⟩
/-- Rotation entry 4561 in the three-prime certificates modulo 17. -/
def o17_4561 : Panels.Entry := ⟨((-37,-250,-34),(-190,5,170),(-166,50,-187)),1,3,4⟩
/-- Rotation entry 4562 in the three-prime certificates modulo 17. -/
def o17_4562 : Panels.Entry := ⟨((-91,-62,230),(-238,34,-85),(-10,-245,-70)),3,4,14⟩
/-- Rotation entry 4563 in the three-prime certificates modulo 17. -/
def o17_4563 : Panels.Entry := ⟨((-85,-170,170),(-34,187,170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 4564 in the three-prime certificates modulo 17. -/
def o17_4564 : Panels.Entry := ⟨((-135,-180,120),(-204,153,0),(-72,-96,-225)),0,1,15⟩
/-- Rotation entry 4565 in the three-prime certificates modulo 17. -/
def o17_4565 : Panels.Entry := ⟨((-155,-170,-110),(-58,170,-181),(194,-85,-142)),1,3,3⟩
/-- Rotation entry 4566 in the three-prime certificates modulo 17. -/
def o17_4566 : Panels.Entry := ⟨((-85,-70,230),(-238,59,-70),(-34,-238,-85)),1,4,18⟩
/-- Rotation entry 4567 in the three-prime certificates modulo 17. -/
def o17_4567 : Panels.Entry := ⟨((-155,-170,110),(-190,170,-5),(-70,-85,-230)),2,0,2⟩
/-- Rotation entry 4568 in the three-prime certificates modulo 17. -/
def o17_4568 : Panels.Entry := ⟨((135,-120,180),(-204,0,153),(-72,-225,-96)),0,2,12⟩
/-- Rotation entry 4569 in the three-prime certificates modulo 17. -/
def o17_4569 : Panels.Entry := ⟨((255,0,0),(0,39,252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 4570 in the three-prime certificates modulo 17. -/
def o17_4570 : Panels.Entry := ⟨((155,-70,-190),(190,133,106),(70,-206,133)),1,6,14⟩
/-- Rotation entry 4571 in the three-prime certificates modulo 17. -/
def o17_4571 : Panels.Entry := ⟨((-85,-226,-82),(-170,118,-149),(170,5,-190)),1,6,17⟩
/-- Rotation entry 4572 in the three-prime certificates modulo 17. -/
def o17_4572 : Panels.Entry := ⟨((155,-190,70),(70,133,206),(-190,-106,133)),2,6,15⟩
/-- Rotation entry 4573 in the three-prime certificates modulo 17. -/
def o17_4573 : Panels.Entry := ⟨((37,-250,34),(166,50,187),(-190,-5,170)),3,3,1⟩
/-- Rotation entry 4574 in the three-prime certificates modulo 17. -/
def o17_4574 : Panels.Entry := ⟨((-5,-170,-190),(230,-85,70),(-110,-170,155)),2,0,3⟩
/-- Rotation entry 4575 in the three-prime certificates modulo 17. -/
def o17_4575 : Panels.Entry := ⟨((-225,-120,0),(-72,135,-204),(96,-180,-153)),0,3,1⟩
/-- Rotation entry 4576 in the three-prime certificates modulo 17. -/
def o17_4576 : Panels.Entry := ⟨((-203,-50,-146),(154,-50,-197),(10,-245,70)),1,3,12⟩
/-- Rotation entry 4577 in the three-prime certificates modulo 17. -/
def o17_4577 : Panels.Entry := ⟨((-155,-194,58),(-110,142,181),(-170,85,-170)),1,5,6⟩
/-- Rotation entry 4578 in the three-prime certificates modulo 17. -/
def o17_4578 : Panels.Entry := ⟨((-5,-250,-50),(170,34,-187),(190,-37,166)),3,6,13⟩
/-- Rotation entry 4579 in the three-prime certificates modulo 17. -/
def o17_4579 : Panels.Entry := ⟨((-153,-204,0),(0,0,255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 4580 in the three-prime certificates modulo 17. -/
def o17_4580 : Panels.Entry := ⟨((5,-110,230),(190,155,70),(-170,170,85)),3,0,5⟩
/-- Rotation entry 4581 in the three-prime certificates modulo 17. -/
def o17_4581 : Panels.Entry := ⟨((139,-202,-70),(-98,14,-235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 4582 in the three-prime certificates modulo 17. -/
def o17_4582 : Panels.Entry := ⟨((-5,-22,254),(-230,110,5),(-110,-229,-22)),4,5,12⟩
/-- Rotation entry 4583 in the three-prime certificates modulo 17. -/
def o17_4583 : Panels.Entry := ⟨((-245,-50,50),(10,-203,-154),(70,-146,197)),2,5,6⟩
/-- Rotation entry 4584 in the three-prime certificates modulo 17. -/
def o17_4584 : Panels.Entry := ⟨((-5,-170,190),(250,34,37),(-50,187,166)),1,5,2⟩
/-- Rotation entry 4585 in the three-prime certificates modulo 17. -/
def o17_4585 : Panels.Entry := ⟨((-187,-110,-134),(-170,155,110),(-34,-170,187)),4,3,18⟩
/-- Rotation entry 4586 in the three-prime certificates modulo 17. -/
def o17_4586 : Panels.Entry := ⟨((15,-180,-180),(36,180,-177),(-252,15,-36)),0,2,8⟩
/-- Rotation entry 4587 in the three-prime certificates modulo 17. -/
def o17_4587 : Panels.Entry := ⟨((-133,-106,-190),(70,190,-155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 4588 in the three-prime certificates modulo 17. -/
def o17_4588 : Panels.Entry := ⟨((-5,-254,22),(-110,22,229),(-230,-5,-110)),1,6,10⟩
/-- Rotation entry 4589 in the three-prime certificates modulo 17. -/
def o17_4589 : Panels.Entry := ⟨((43,-110,-226),(-250,5,-50),(-26,-230,107)),2,2,12⟩
/-- Rotation entry 4590 in the three-prime certificates modulo 17. -/
def o17_4590 : Panels.Entry := ⟨((85,34,-238),(-230,85,-70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 4591 in the three-prime certificates modulo 17. -/
def o17_4591 : Panels.Entry := ⟨((-85,-142,-194),(170,110,-155),(170,-181,58)),2,6,18⟩
/-- Rotation entry 4592 in the three-prime certificates modulo 17. -/
def o17_4592 : Panels.Entry := ⟨((43,-250,-26),(-226,-50,107),(-110,5,-230)),3,2,10⟩
/-- Rotation entry 4593 in the three-prime certificates modulo 17. -/
def o17_4593 : Panels.Entry := ⟨((85,-230,-70),(34,85,-238),(-238,-70,-59)),2,2,18⟩
/-- Rotation entry 4594 in the three-prime certificates modulo 17. -/
def o17_4594 : Panels.Entry := ⟨((85,-230,-70),(170,5,190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 4595 in the three-prime certificates modulo 17. -/
def o17_4595 : Panels.Entry := ⟨((-5,110,-230),(254,22,5),(22,-229,-110)),3,1,5⟩
/-- Rotation entry 4596 in the three-prime certificates modulo 17. -/
def o17_4596 : Panels.Entry := ⟨((155,-194,-58),(-110,-142,181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 4597 in the three-prime certificates modulo 17. -/
def o17_4597 : Panels.Entry := ⟨((155,110,-170),(194,-142,85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 4598 in the three-prime certificates modulo 17. -/
def o17_4598 : Panels.Entry := ⟨((-197,-70,-146),(-154,10,203),(50,-245,50)),3,2,15⟩
/-- Rotation entry 4599 in the three-prime certificates modulo 17. -/
def o17_4599 : Panels.Entry := ⟨((-153,0,-204),(204,0,-153),(0,-255,0)),0,2,0⟩
/-- Rotation entry 4600 in the three-prime certificates modulo 17. -/
def o17_4600 : Panels.Entry := ⟨((-187,-34,-170),(110,170,-155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 4601 in the three-prime certificates modulo 17. -/
def o17_4601 : Panels.Entry := ⟨((-153,-180,-96),(-204,135,72),(0,120,-225)),0,3,17⟩
/-- Rotation entry 4602 in the three-prime certificates modulo 17. -/
def o17_4602 : Panels.Entry := ⟨((-85,-70,-230),(238,-59,-70),(-34,-238,85)),2,4,17⟩
/-- Rotation entry 4603 in the three-prime certificates modulo 17. -/
def o17_4603 : Panels.Entry := ⟨((-5,-254,-22),(110,-22,229),(-230,-5,110)),2,5,9⟩
/-- Rotation entry 4604 in the three-prime certificates modulo 17. -/
def o17_4604 : Panels.Entry := ⟨((43,-250,26),(226,50,107),(-110,5,230)),4,3,9⟩
/-- Rotation entry 4605 in the three-prime certificates modulo 17. -/
def o17_4605 : Panels.Entry := ⟨((-229,-110,22),(-22,-5,-254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 4606 in the three-prime certificates modulo 17. -/
def o17_4606 : Panels.Entry := ⟨((-85,-170,-170),(82,149,-190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 4607 in the three-prime certificates modulo 17. -/
def o17_4607 : Panels.Entry := ⟨((37,-166,-190),(250,50,5),(34,-187,170)),4,4,16⟩
/-- Rotation entry 4608 in the three-prime certificates modulo 17. -/
def o17_4608 : Panels.Entry := ⟨((-245,-50,-50),(-70,146,197),(-10,203,-154)),1,6,5⟩
/-- Rotation entry 4609 in the three-prime certificates modulo 17. -/
def o17_4609 : Panels.Entry := ⟨((-245,10,-70),(-50,-203,146),(50,-154,-197)),2,5,11⟩
/-- Rotation entry 4610 in the three-prime certificates modulo 17. -/
def o17_4610 : Panels.Entry := ⟨((-133,-190,-106),(70,-155,190),(-206,70,133)),1,3,13⟩
/-- Rotation entry 4611 in the three-prime certificates modulo 17. -/
def o17_4611 : Panels.Entry := ⟨((-245,50,-50),(70,197,-146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 4612 in the three-prime certificates modulo 17. -/
def o17_4612 : Panels.Entry := ⟨((-197,50,-154),(70,245,-10),(146,-50,-203)),4,3,5⟩
/-- Rotation entry 4613 in the three-prime certificates modulo 17. -/
def o17_4613 : Panels.Entry := ⟨((-135,-72,-204),(-180,-96,153),(-120,225,0)),0,6,1⟩
/-- Rotation entry 4614 in the three-prime certificates modulo 17. -/
def o17_4614 : Panels.Entry := ⟨((-5,118,-226),(190,-149,-82),(-170,-170,-85)),2,5,15⟩
/-- Rotation entry 4615 in the three-prime certificates modulo 17. -/
def o17_4615 : Panels.Entry := ⟨((-181,-170,-58),(142,-85,-194),(110,-170,155)),3,2,2⟩
/-- Rotation entry 4616 in the three-prime certificates modulo 17. -/
def o17_4616 : Panels.Entry := ⟨((-85,-170,170),(142,110,181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 4617 in the three-prime certificates modulo 17. -/
def o17_4617 : Panels.Entry := ⟨((-187,-50,166),(-170,5,-190),(34,-250,-37)),4,3,17⟩
/-- Rotation entry 4618 in the three-prime certificates modulo 17. -/
def o17_4618 : Panels.Entry := ⟨((-85,34,238),(-230,62,-91),(-70,-245,10)),4,6,5⟩
/-- Rotation entry 4619 in the three-prime certificates modulo 17. -/
def o17_4619 : Panels.Entry := ⟨((15,-36,252),(180,180,15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 4620 in the three-prime certificates modulo 17. -/
def o17_4620 : Panels.Entry := ⟨((-225,-72,96),(0,-204,-153),(120,-135,180)),0,6,11⟩
/-- Rotation entry 4621 in the three-prime certificates modulo 17. -/
def o17_4621 : Panels.Entry := ⟨((-255,0,0),(0,-108,-231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 4622 in the three-prime certificates modulo 17. -/
def o17_4622 : Panels.Entry := ⟨((85,-142,194),(170,181,58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 4623 in the three-prime certificates modulo 17. -/
def o17_4623 : Panels.Entry := ⟨((5,-50,250),(230,-107,-26),(110,226,43)),4,5,16⟩
/-- Rotation entry 4624 in the three-prime certificates modulo 17. -/
def o17_4624 : Panels.Entry := ⟨((245,-34,62),(10,238,91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 4625 in the three-prime certificates modulo 17. -/
def o17_4625 : Panels.Entry := ⟨((-155,-110,170),(190,-5,170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 4626 in the three-prime certificates modulo 17. -/
def o17_4626 : Panels.Entry := ⟨((85,-238,-34),(70,-10,245),(-230,-91,62)),4,5,5⟩
/-- Rotation entry 4627 in the three-prime certificates modulo 17. -/
def o17_4627 : Panels.Entry := ⟨((139,-190,-98),(70,-70,235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 4628 in the three-prime certificates modulo 17. -/
def o17_4628 : Panels.Entry := ⟨((-187,-110,134),(34,170,187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 4629 in the three-prime certificates modulo 17. -/
def o17_4629 : Panels.Entry := ⟨((-85,-170,170),(230,-110,5),(70,155,190)),3,0,11⟩
/-- Rotation entry 4630 in the three-prime certificates modulo 17. -/
def o17_4630 : Panels.Entry := ⟨((-149,-82,190),(170,85,170),(-118,226,5)),3,1,8⟩
/-- Rotation entry 4631 in the three-prime certificates modulo 17. -/
def o17_4631 : Panels.Entry := ⟨((59,238,70),(-70,85,-230),(-238,34,85)),4,4,2⟩
/-- Rotation entry 4632 in the three-prime certificates modulo 17. -/
def o17_4632 : Panels.Entry := ⟨((-181,110,142),(-170,-170,-85),(-58,155,-194)),2,2,15⟩
/-- Rotation entry 4633 in the three-prime certificates modulo 17. -/
def o17_4633 : Panels.Entry := ⟨((187,170,-34),(134,-110,187),(-110,155,170)),4,2,4⟩
/-- Rotation entry 4634 in the three-prime certificates modulo 17. -/
def o17_4634 : Panels.Entry := ⟨((245,-50,50),(50,250,5),(-50,5,250)),3,0,7⟩
/-- Rotation entry 4635 in the three-prime certificates modulo 17. -/
def o17_4635 : Panels.Entry := ⟨((-149,170,118),(190,170,-5),(82,-85,226)),3,2,3⟩
/-- Rotation entry 4636 in the three-prime certificates modulo 17. -/
def o17_4636 : Panels.Entry := ⟨((135,-12,216),(120,216,-63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 4637 in the three-prime certificates modulo 17. -/
def o17_4637 : Panels.Entry := ⟨((-149,-170,118),(190,-170,-5),(82,85,226)),1,2,3⟩
/-- Rotation entry 4638 in the three-prime certificates modulo 17. -/
def o17_4638 : Panels.Entry := ⟨((-5,190,170),(-50,166,-187),(-250,-37,34)),2,5,1⟩
/-- Rotation entry 4639 in the three-prime certificates modulo 17. -/
def o17_4639 : Panels.Entry := ⟨((187,-170,-34),(134,110,187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 4640 in the three-prime certificates modulo 17. -/
def o17_4640 : Panels.Entry := ⟨((-181,-110,142),(-170,170,-85),(-58,-155,-194)),4,2,9⟩
/-- Rotation entry 4641 in the three-prime certificates modulo 17. -/
def o17_4641 : Panels.Entry := ⟨((-5,-50,250),(110,-226,-43),(230,107,26)),1,5,9⟩
/-- Rotation entry 4642 in the three-prime certificates modulo 17. -/
def o17_4642 : Panels.Entry := ⟨((-155,190,70),(70,133,-206),(190,106,133)),1,5,16⟩
/-- Rotation entry 4643 in the three-prime certificates modulo 17. -/
def o17_4643 : Panels.Entry := ⟨((-149,118,170),(82,226,-85),(-190,5,-170)),2,1,4⟩
/-- Rotation entry 4644 in the three-prime certificates modulo 17. -/
def o17_4644 : Panels.Entry := ⟨((203,-10,154),(50,245,-50),(-146,70,197)),2,2,10⟩
/-- Rotation entry 4645 in the three-prime certificates modulo 17. -/
def o17_4645 : Panels.Entry := ⟨((-135,72,204),(120,225,0),(-180,96,-153)),0,6,4⟩
/-- Rotation entry 4646 in the three-prime certificates modulo 17. -/
def o17_4646 : Panels.Entry := ⟨((-229,110,-22),(22,-5,-254),(-110,-230,-5)),1,2,14⟩
/-- Rotation entry 4647 in the three-prime certificates modulo 17. -/
def o17_4647 : Panels.Entry := ⟨((-231,-108,0),(108,-231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 4648 in the three-prime certificates modulo 17. -/
def o17_4648 : Panels.Entry := ⟨((-133,70,206),(-106,190,-133),(-190,-155,-70)),3,2,5⟩
/-- Rotation entry 4649 in the three-prime certificates modulo 17. -/
def o17_4649 : Panels.Entry := ⟨((-149,-190,82),(170,-170,-85),(118,5,226)),3,3,5⟩
/-- Rotation entry 4650 in the three-prime certificates modulo 17. -/
def o17_4650 : Panels.Entry := ⟨((-155,-190,70),(70,-133,-206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 4651 in the three-prime certificates modulo 17. -/
def o17_4651 : Panels.Entry := ⟨((-5,-22,254),(-230,110,5),(110,229,22)),4,5,12⟩
/-- Rotation entry 4652 in the three-prime certificates modulo 17. -/
def o17_4652 : Panels.Entry := ⟨((-197,-70,146),(-50,245,50),(-154,10,-203)),4,3,16⟩
/-- Rotation entry 4653 in the three-prime certificates modulo 17. -/
def o17_4653 : Panels.Entry := ⟨((85,-142,-194),(-170,-181,58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 4654 in the three-prime certificates modulo 17. -/
def o17_4654 : Panels.Entry := ⟨((-39,0,-252),(0,-255,0),(-252,0,39)),0,2,2⟩
/-- Rotation entry 4655 in the three-prime certificates modulo 17. -/
def o17_4655 : Panels.Entry := ⟨((-139,190,-98),(-70,70,235),(-202,-155,-14)),4,3,13⟩
/-- Rotation entry 4656 in the three-prime certificates modulo 17. -/
def o17_4656 : Panels.Entry := ⟨((-5,-190,-170),(-118,-149,170),(-226,82,-85)),3,1,4⟩
/-- Rotation entry 4657 in the three-prime certificates modulo 17. -/
def o17_4657 : Panels.Entry := ⟨((-5,-118,-226),(190,149,-82),(-170,170,-85)),4,6,9⟩
/-- Rotation entry 4658 in the three-prime certificates modulo 17. -/
def o17_4658 : Panels.Entry := ⟨((-37,190,-166),(250,5,-50),(-34,-170,-187)),3,2,13⟩
/-- Rotation entry 4659 in the three-prime certificates modulo 17. -/
def o17_4659 : Panels.Entry := ⟨((-43,-26,-250),(-226,-107,50),(-110,230,-5)),3,4,12⟩
/-- Rotation entry 4660 in the three-prime certificates modulo 17. -/
def o17_4660 : Panels.Entry := ⟨((197,-146,-70),(-154,-203,-10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 4661 in the three-prime certificates modulo 17. -/
def o17_4661 : Panels.Entry := ⟨((-139,-190,-98),(-70,-70,235),(-202,155,-14)),2,3,11⟩
/-- Rotation entry 4662 in the three-prime certificates modulo 17. -/
def o17_4662 : Panels.Entry := ⟨((15,-36,-252),(-180,-180,15),(-180,177,-36)),0,6,12⟩
/-- Rotation entry 4663 in the three-prime certificates modulo 17. -/
def o17_4663 : Panels.Entry := ⟨((-85,-34,-238),(-70,-238,59),(-230,85,70)),1,6,2⟩
/-- Rotation entry 4664 in the three-prime certificates modulo 17. -/
def o17_4664 : Panels.Entry := ⟨((-5,-110,-230),(254,-22,5),(-22,-229,110)),1,4,7⟩
/-- Rotation entry 4665 in the three-prime certificates modulo 17. -/
def o17_4665 : Panels.Entry := ⟨((153,204,0),(-204,153,0),(0,0,-255)),0,1,0⟩
/-- Rotation entry 4666 in the three-prime certificates modulo 17. -/
def o17_4666 : Panels.Entry := ⟨((187,170,34),(-170,170,85),(-34,85,-238)),3,3,0⟩
/-- Rotation entry 4667 in the three-prime certificates modulo 17. -/
def o17_4667 : Panels.Entry := ⟨((155,-190,70),(-110,-5,230),(170,170,85)),2,0,15⟩
/-- Rotation entry 4668 in the three-prime certificates modulo 17. -/
def o17_4668 : Panels.Entry := ⟨((155,70,190),(-170,-85,170),(-110,230,5)),4,0,11⟩
/-- Rotation entry 4669 in the three-prime certificates modulo 17. -/
def o17_4669 : Panels.Entry := ⟨((255,0,0),(0,-231,-108),(0,-108,231)),0,5,18⟩
/-- Rotation entry 4670 in the three-prime certificates modulo 17. -/
def o17_4670 : Panels.Entry := ⟨((135,72,204),(-180,-96,153),(-120,225,0)),0,6,1⟩
/-- Rotation entry 4671 in the three-prime certificates modulo 17. -/
def o17_4671 : Panels.Entry := ⟨((37,190,166),(-34,170,-187),(250,-5,-50)),1,2,11⟩
/-- Rotation entry 4672 in the three-prime certificates modulo 17. -/
def o17_4672 : Panels.Entry := ⟨((229,-110,22),(-110,-230,-5),(-22,5,254)),1,2,14⟩
/-- Rotation entry 4673 in the three-prime certificates modulo 17. -/
def o17_4673 : Panels.Entry := ⟨((203,-10,-154),(-50,-245,-50),(146,-70,197)),1,3,9⟩
/-- Rotation entry 4674 in the three-prime certificates modulo 17. -/
def o17_4674 : Panels.Entry := ⟨((85,238,34),(-230,91,-62),(-70,-10,245)),1,5,8⟩
/-- Rotation entry 4675 in the three-prime certificates modulo 17. -/
def o17_4675 : Panels.Entry := ⟨((-5,226,118),(-170,85,-170),(190,82,-149)),1,5,14⟩
/-- Rotation entry 4676 in the three-prime certificates modulo 17. -/
def o17_4676 : Panels.Entry := ⟨((245,-70,-10),(-50,-146,-203),(-50,-197,154)),1,5,15⟩
/-- Rotation entry 4677 in the three-prime certificates modulo 17. -/
def o17_4677 : Panels.Entry := ⟨((235,70,-70),(-14,-155,-202),(98,-190,139)),2,2,7⟩
/-- Rotation entry 4678 in the three-prime certificates modulo 17. -/
def o17_4678 : Panels.Entry := ⟨((107,50,226),(-230,-5,110),(-26,250,-43)),2,2,9⟩
/-- Rotation entry 4679 in the three-prime certificates modulo 17. -/
def o17_4679 : Panels.Entry := ⟨((245,-10,70),(62,-91,-230),(-34,-238,85)),2,4,11⟩
/-- Rotation entry 4680 in the three-prime certificates modulo 17. -/
def o17_4680 : Panels.Entry := ⟨((203,146,-50),(-154,197,-50),(-10,-70,-245)),2,4,16⟩
/-- Rotation entry 4681 in the three-prime certificates modulo 17. -/
def o17_4681 : Panels.Entry := ⟨((155,190,-70),(70,-133,-206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 4682 in the three-prime certificates modulo 17. -/
def o17_4682 : Panels.Entry := ⟨((235,98,-14),(-70,139,-202),(70,-190,-155)),3,6,16⟩
/-- Rotation entry 4683 in the three-prime certificates modulo 17. -/
def o17_4683 : Panels.Entry := ⟨((149,-170,118),(-82,85,226),(190,170,5)),4,3,2⟩
/-- Rotation entry 4684 in the three-prime certificates modulo 17. -/
def o17_4684 : Panels.Entry := ⟨((85,170,170),(-226,-5,118),(-82,190,-149)),4,3,12⟩
/-- Rotation entry 4685 in the three-prime certificates modulo 17. -/
def o17_4685 : Panels.Entry := ⟨((245,34,-62),(-70,85,-230),(10,-238,-91)),4,6,2⟩
/-- Rotation entry 4686 in the three-prime certificates modulo 17. -/
def o17_4686 : Panels.Entry := ⟨((-85,238,34),(170,85,-170),(170,34,187)),4,5,0⟩
/-- Rotation entry 4687 in the three-prime certificates modulo 17. -/
def o17_4687 : Panels.Entry := ⟨((225,120,0),(120,-225,0),(0,0,255)),0,0,1⟩
/-- Rotation entry 4688 in the three-prime certificates modulo 17. -/
def o17_4688 : Panels.Entry := ⟨((-5,250,50),(50,50,-245),(250,-5,50)),2,0,12⟩
/-- Rotation entry 4689 in the three-prime certificates modulo 17. -/
def o17_4689 : Panels.Entry := ⟨((-153,180,96),(0,120,-225),(204,135,72)),0,2,17⟩
/-- Rotation entry 4690 in the three-prime certificates modulo 17. -/
def o17_4690 : Panels.Entry := ⟨((135,204,-72),(180,-153,-96),(120,0,225)),0,6,3⟩
/-- Rotation entry 4691 in the three-prime certificates modulo 17. -/
def o17_4691 : Panels.Entry := ⟨((15,252,-36),(-180,-15,-180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 4692 in the three-prime certificates modulo 17. -/
def o17_4692 : Panels.Entry := ⟨((37,250,-34),(166,-50,-187),(190,-5,170)),2,2,4⟩
/-- Rotation entry 4693 in the three-prime certificates modulo 17. -/
def o17_4693 : Panels.Entry := ⟨((59,-70,238),(-70,230,85),(238,85,-34)),2,3,4⟩
/-- Rotation entry 4694 in the three-prime certificates modulo 17. -/
def o17_4694 : Panels.Entry := ⟨((85,-170,170),(-226,5,118),(82,190,149)),2,3,14⟩
/-- Rotation entry 4695 in the three-prime certificates modulo 17. -/
def o17_4695 : Panels.Entry := ⟨((133,206,-70),(-190,70,-155),(106,-133,-190)),4,4,7⟩
/-- Rotation entry 4696 in the three-prime certificates modulo 17. -/
def o17_4696 : Panels.Entry := ⟨((187,134,110),(170,-110,-155),(34,-187,170)),4,4,17⟩
/-- Rotation entry 4697 in the three-prime certificates modulo 17. -/
def o17_4697 : Panels.Entry := ⟨((255,0,0),(0,0,255),(0,255,0)),0,0,0⟩
/-- Rotation entry 4698 in the three-prime certificates modulo 17. -/
def o17_4698 : Panels.Entry := ⟨((153,0,-204),(0,-255,0),(204,0,153)),0,3,0⟩
/-- Rotation entry 4699 in the three-prime certificates modulo 17. -/
def o17_4699 : Panels.Entry := ⟨((235,-70,-70),(-70,10,-245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 4700 in the three-prime certificates modulo 17. -/
def o17_4700 : Panels.Entry := ⟨((85,226,82),(170,5,-190),(170,-118,149)),1,6,17⟩
/-- Rotation entry 4701 in the three-prime certificates modulo 17. -/
def o17_4701 : Panels.Entry := ⟨((155,194,58),(170,-85,-170),(110,-142,181)),2,6,5⟩
/-- Rotation entry 4702 in the three-prime certificates modulo 17. -/
def o17_4702 : Panels.Entry := ⟨((135,120,180),(-72,225,-96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 4703 in the three-prime certificates modulo 17. -/
def o17_4703 : Panels.Entry := ⟨((203,-154,-10),(50,50,245),(146,197,-70)),1,4,11⟩
/-- Rotation entry 4704 in the three-prime certificates modulo 17. -/
def o17_4704 : Panels.Entry := ⟨((-85,34,238),(-170,-187,-34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 4705 in the three-prime certificates modulo 17. -/
def o17_4705 : Panels.Entry := ⟨((-85,170,170),(-230,-110,-5),(-70,155,-190)),1,0,13⟩
/-- Rotation entry 4706 in the three-prime certificates modulo 17. -/
def o17_4706 : Panels.Entry := ⟨((155,110,170),(58,181,-170),(194,-142,-85)),1,4,4⟩
/-- Rotation entry 4707 in the three-prime certificates modulo 17. -/
def o17_4707 : Panels.Entry := ⟨((-5,50,250),(50,-245,50),(-250,-50,5)),3,0,15⟩
/-- Rotation entry 4708 in the three-prime certificates modulo 17. -/
def o17_4708 : Panels.Entry := ⟨((153,0,204),(-180,120,135),(96,225,-72)),0,2,7⟩
/-- Rotation entry 4709 in the three-prime certificates modulo 17. -/
def o17_4709 : Panels.Entry := ⟨((187,-110,-134),(-170,-155,-110),(34,-170,187)),1,2,18⟩
/-- Rotation entry 4710 in the three-prime certificates modulo 17. -/
def o17_4710 : Panels.Entry := ⟨((203,146,50),(-10,-70,245),(-154,197,50)),1,4,15⟩
/-- Rotation entry 4711 in the three-prime certificates modulo 17. -/
def o17_4711 : Panels.Entry := ⟨((133,106,-190),(-70,-190,-155),(206,-133,70)),2,4,9⟩
/-- Rotation entry 4712 in the three-prime certificates modulo 17. -/
def o17_4712 : Panels.Entry := ⟨((197,154,50),(-70,10,245),(-146,203,-50)),3,4,6⟩
/-- Rotation entry 4713 in the three-prime certificates modulo 17. -/
def o17_4713 : Panels.Entry := ⟨((197,-146,-70),(50,-50,245),(154,203,10)),3,4,13⟩
/-- Rotation entry 4714 in the three-prime certificates modulo 17. -/
def o17_4714 : Panels.Entry := ⟨((255,0,0),(0,231,-108),(0,-108,-231)),0,6,17⟩
/-- Rotation entry 4715 in the three-prime certificates modulo 17. -/
def o17_4715 : Panels.Entry := ⟨((85,170,-170),(-170,-85,-170),(170,-170,-85)),3,0,0⟩
/-- Rotation entry 4716 in the three-prime certificates modulo 17. -/
def o17_4716 : Panels.Entry := ⟨((15,180,-180),(-36,-177,-180),(252,-36,-15)),0,4,6⟩
/-- Rotation entry 4717 in the three-prime certificates modulo 17. -/
def o17_4717 : Panels.Entry := ⟨((85,-170,-170),(34,-170,187),(238,85,34)),1,2,0⟩
/-- Rotation entry 4718 in the three-prime certificates modulo 17. -/
def o17_4718 : Panels.Entry := ⟨((135,120,-180),(-216,63,-120),(12,-216,-135)),0,4,13⟩
/-- Rotation entry 4719 in the three-prime certificates modulo 17. -/
def o17_4719 : Panels.Entry := ⟨((155,-70,190),(170,-85,-170),(-110,-230,5)),2,0,13⟩
/-- Rotation entry 4720 in the three-prime certificates modulo 17. -/
def o17_4720 : Panels.Entry := ⟨((-5,110,230),(190,155,-70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 4721 in the three-prime certificates modulo 17. -/
def o17_4721 : Panels.Entry := ⟨((187,170,-34),(-110,155,170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 4722 in the three-prime certificates modulo 17. -/
def o17_4722 : Panels.Entry := ⟨((-5,-190,170),(-250,37,34),(50,166,187)),4,6,4⟩
/-- Rotation entry 4723 in the three-prime certificates modulo 17. -/
def o17_4723 : Panels.Entry := ⟨((135,-204,72),(-120,0,225),(180,153,96)),0,6,2⟩
/-- Rotation entry 4724 in the three-prime certificates modulo 17. -/
def o17_4724 : Panels.Entry := ⟨((155,-194,58),(-170,-85,170),(110,142,181)),4,5,7⟩
/-- Rotation entry 4725 in the three-prime certificates modulo 17. -/
def o17_4725 : Panels.Entry := ⟨((235,14,98),(70,155,-190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 4726 in the three-prime certificates modulo 17. -/
def o17_4726 : Panels.Entry := ⟨((135,-12,216),(180,-135,-120),(-120,-216,63)),0,6,6⟩
/-- Rotation entry 4727 in the three-prime certificates modulo 17. -/
def o17_4727 : Panels.Entry := ⟨((-135,-120,180),(-180,180,-15),(120,135,180)),0,0,13⟩
/-- Rotation entry 4728 in the three-prime certificates modulo 17. -/
def o17_4728 : Panels.Entry := ⟨((139,98,190),(202,14,-155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 4729 in the three-prime certificates modulo 17. -/
def o17_4729 : Panels.Entry := ⟨((225,0,120),(0,255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 4730 in the three-prime certificates modulo 17. -/
def o17_4730 : Panels.Entry := ⟨((245,-10,-70),(50,-154,197),(50,203,146)),1,6,12⟩
/-- Rotation entry 4731 in the three-prime certificates modulo 17. -/
def o17_4731 : Panels.Entry := ⟨((5,110,-230),(-170,-170,-85),(190,-155,-70)),2,0,8⟩
/-- Rotation entry 4732 in the three-prime certificates modulo 17. -/
def o17_4732 : Panels.Entry := ⟨((245,-70,10),(10,70,245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 4733 in the three-prime certificates modulo 17. -/
def o17_4733 : Panels.Entry := ⟨((245,70,10),(10,-70,245),(-70,235,70)),4,0,10⟩
/-- Rotation entry 4734 in the three-prime certificates modulo 17. -/
def o17_4734 : Panels.Entry := ⟨((135,12,-216),(-180,-135,-120),(120,-216,63)),0,6,7⟩
/-- Rotation entry 4735 in the three-prime certificates modulo 17. -/
def o17_4735 : Panels.Entry := ⟨((85,230,-70),(-238,70,-59),(34,-85,-238)),4,2,17⟩
/-- Rotation entry 4736 in the three-prime certificates modulo 17. -/
def o17_4736 : Panels.Entry := ⟨((245,10,70),(-50,203,146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 4737 in the three-prime certificates modulo 17. -/
def o17_4737 : Panels.Entry := ⟨((187,-170,34),(-34,-85,-238),(-170,-170,85)),1,3,0⟩
/-- Rotation entry 4738 in the three-prime certificates modulo 17. -/
def o17_4738 : Panels.Entry := ⟨((225,-96,-72),(0,153,-204),(-120,-180,-135)),0,6,10⟩
/-- Rotation entry 4739 in the three-prime certificates modulo 17. -/
def o17_4739 : Panels.Entry := ⟨((-5,-170,190),(-50,187,166),(250,34,37)),1,5,2⟩
/-- Rotation entry 4740 in the three-prime certificates modulo 17. -/
def o17_4740 : Panels.Entry := ⟨((235,-98,-14),(70,190,-155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 4741 in the three-prime certificates modulo 17. -/
def o17_4741 : Panels.Entry := ⟨((155,-190,-70),(-190,-106,-133),(-70,-133,206)),1,5,16⟩
/-- Rotation entry 4742 in the three-prime certificates modulo 17. -/
def o17_4742 : Panels.Entry := ⟨((5,-190,170),(-50,166,187),(250,37,34)),1,6,1⟩
/-- Rotation entry 4743 in the three-prime certificates modulo 17. -/
def o17_4743 : Panels.Entry := ⟨((229,22,110),(-22,254,-5),(110,5,-230)),2,1,15⟩
/-- Rotation entry 4744 in the three-prime certificates modulo 17. -/
def o17_4744 : Panels.Entry := ⟨((139,-98,-190),(-70,-235,70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 4745 in the three-prime certificates modulo 17. -/
def o17_4745 : Panels.Entry := ⟨((181,-110,-142),(-170,-170,-85),(58,-155,194)),2,2,15⟩
/-- Rotation entry 4746 in the three-prime certificates modulo 17. -/
def o17_4746 : Panels.Entry := ⟨((245,-50,-50),(-10,154,-203),(-70,-197,-146)),4,5,8⟩
/-- Rotation entry 4747 in the three-prime certificates modulo 17. -/
def o17_4747 : Panels.Entry := ⟨((235,98,14),(-70,190,-155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 4748 in the three-prime certificates modulo 17. -/
def o17_4748 : Panels.Entry := ⟨((187,-170,-34),(34,85,-238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 4749 in the three-prime certificates modulo 17. -/
def o17_4749 : Panels.Entry := ⟨((63,-216,120),(-120,-135,-180),(-216,12,135)),0,1,13⟩
/-- Rotation entry 4750 in the three-prime certificates modulo 17. -/
def o17_4750 : Panels.Entry := ⟨((-39,0,252),(0,255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 4751 in the three-prime certificates modulo 17. -/
def o17_4751 : Panels.Entry := ⟨((225,-120,0),(-72,-135,-204),(-96,-180,153)),0,3,4⟩
/-- Rotation entry 4752 in the three-prime certificates modulo 17. -/
def o17_4752 : Panels.Entry := ⟨((43,110,226),(-26,230,-107),(250,5,-50)),3,3,13⟩
/-- Rotation entry 4753 in the three-prime certificates modulo 17. -/
def o17_4753 : Panels.Entry := ⟨((85,230,70),(-34,85,-238),(238,-70,-59)),3,3,18⟩
/-- Rotation entry 4754 in the three-prime certificates modulo 17. -/
def o17_4754 : Panels.Entry := ⟨((85,-70,230),(-238,-59,70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 4755 in the three-prime certificates modulo 17. -/
def o17_4755 : Panels.Entry := ⟨((5,-170,190),(50,187,166),(250,-34,-37)),4,5,3⟩
/-- Rotation entry 4756 in the three-prime certificates modulo 17. -/
def o17_4756 : Panels.Entry := ⟨((-85,170,170),(34,187,-170),(238,34,85)),1,1,0⟩
/-- Rotation entry 4757 in the three-prime certificates modulo 17. -/
def o17_4757 : Panels.Entry := ⟨((-85,-238,34),(-170,85,170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 4758 in the three-prime certificates modulo 17. -/
def o17_4758 : Panels.Entry := ⟨((-15,-180,180),(-180,-120,-135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 4759 in the three-prime certificates modulo 17. -/
def o17_4759 : Panels.Entry := ⟨((-85,-170,170),(70,155,190),(230,-110,5)),3,0,11⟩
/-- Rotation entry 4760 in the three-prime certificates modulo 17. -/
def o17_4760 : Panels.Entry := ⟨((135,-204,-72),(-120,0,-225),(-180,-153,96)),0,5,3⟩
/-- Rotation entry 4761 in the three-prime certificates modulo 17. -/
def o17_4761 : Panels.Entry := ⟨((85,-170,170),(82,-149,-190),(-226,-118,-5)),2,1,9⟩
/-- Rotation entry 4762 in the three-prime certificates modulo 17. -/
def o17_4762 : Panels.Entry := ⟨((245,-50,50),(-10,154,203),(70,197,-146)),3,6,7⟩
/-- Rotation entry 4763 in the three-prime certificates modulo 17. -/
def o17_4763 : Panels.Entry := ⟨((149,-118,-170),(-190,5,-170),(-82,-226,85)),2,1,4⟩
/-- Rotation entry 4764 in the three-prime certificates modulo 17. -/
def o17_4764 : Panels.Entry := ⟨((85,-170,170),(170,170,85),(170,-85,-170)),2,0,0⟩
/-- Rotation entry 4765 in the three-prime certificates modulo 17. -/
def o17_4765 : Panels.Entry := ⟨((85,-170,-170),(-230,-5,-110),(-70,-190,155)),1,0,10⟩
/-- Rotation entry 4766 in the three-prime certificates modulo 17. -/
def o17_4766 : Panels.Entry := ⟨((135,-180,-120),(-72,96,-225),(-204,-153,0)),0,4,9⟩
/-- Rotation entry 4767 in the three-prime certificates modulo 17. -/
def o17_4767 : Panels.Entry := ⟨((-15,-252,-36),(-180,-15,180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 4768 in the three-prime certificates modulo 17. -/
def o17_4768 : Panels.Entry := ⟨((85,-170,-170),(-142,-181,110),(194,-58,155)),1,1,13⟩
/-- Rotation entry 4769 in the three-prime certificates modulo 17. -/
def o17_4769 : Panels.Entry := ⟨((245,-34,62),(70,85,-230),(-10,-238,-91)),1,6,3⟩
/-- Rotation entry 4770 in the three-prime certificates modulo 17. -/
def o17_4770 : Panels.Entry := ⟨((-59,-70,238),(70,230,85),(238,-85,34)),3,2,1⟩
/-- Rotation entry 4771 in the three-prime certificates modulo 17. -/
def o17_4771 : Panels.Entry := ⟨((155,-170,110),(-58,-170,-181),(-194,-85,142)),3,3,3⟩
/-- Rotation entry 4772 in the three-prime certificates modulo 17. -/
def o17_4772 : Panels.Entry := ⟨((229,-22,-110),(22,254,-5),(-110,5,-230)),3,4,10⟩
/-- Rotation entry 4773 in the three-prime certificates modulo 17. -/
def o17_4773 : Panels.Entry := ⟨((155,-194,-58),(110,142,-181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 4774 in the three-prime certificates modulo 17. -/
def o17_4774 : Panels.Entry := ⟨((155,-70,-190),(-70,206,-133),(-190,-133,-106)),1,6,14⟩
/-- Rotation entry 4775 in the three-prime certificates modulo 17. -/
def o17_4775 : Panels.Entry := ⟨((225,-96,72),(-120,-180,135),(0,153,204)),0,5,9⟩
/-- Rotation entry 4776 in the three-prime certificates modulo 17. -/
def o17_4776 : Panels.Entry := ⟨((85,82,226),(-170,190,-5),(170,149,-118)),1,5,18⟩
/-- Rotation entry 4777 in the three-prime certificates modulo 17. -/
def o17_4777 : Panels.Entry := ⟨((85,170,170),(82,149,-190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 4778 in the three-prime certificates modulo 17. -/
def o17_4778 : Panels.Entry := ⟨((-5,-230,-110),(-190,-70,155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 4779 in the three-prime certificates modulo 17. -/
def o17_4779 : Panels.Entry := ⟨((187,34,170),(110,170,-155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 4780 in the three-prime certificates modulo 17. -/
def o17_4780 : Panels.Entry := ⟨((85,-142,-194),(-170,110,-155),(170,181,-58)),3,6,18⟩
/-- Rotation entry 4781 in the three-prime certificates modulo 17. -/
def o17_4781 : Panels.Entry := ⟨((-5,226,118),(-190,-82,149),(170,-85,170)),1,5,14⟩
/-- Rotation entry 4782 in the three-prime certificates modulo 17. -/
def o17_4782 : Panels.Entry := ⟨((187,-34,170),(-50,-250,5),(-166,37,190)),4,1,8⟩
/-- Rotation entry 4783 in the three-prime certificates modulo 17. -/
def o17_4783 : Panels.Entry := ⟨((-135,-216,-12),(-120,63,216),(180,-120,135)),0,6,8⟩
/-- Rotation entry 4784 in the three-prime certificates modulo 17. -/
def o17_4784 : Panels.Entry := ⟨((37,-250,34),(-166,-50,-187),(-190,-5,170)),3,3,1⟩
/-- Rotation entry 4785 in the three-prime certificates modulo 17. -/
def o17_4785 : Panels.Entry := ⟨((-187,-34,170),(170,-85,170),(-34,-238,-85)),1,4,0⟩
/-- Rotation entry 4786 in the three-prime certificates modulo 17. -/
def o17_4786 : Panels.Entry := ⟨((-225,120,0),(0,0,-255),(120,225,0)),0,0,4⟩
/-- Rotation entry 4787 in the three-prime certificates modulo 17. -/
def o17_4787 : Panels.Entry := ⟨((-255,0,0),(0,-120,-225),(0,225,-120)),0,0,18⟩
/-- Rotation entry 4788 in the three-prime certificates modulo 17. -/
def o17_4788 : Panels.Entry := ⟨((-235,-70,-70),(70,10,-245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 4789 in the three-prime certificates modulo 17. -/
def o17_4789 : Panels.Entry := ⟨((-245,10,70),(10,-245,70),(-70,-70,-235)),1,0,12⟩
/-- Rotation entry 4790 in the three-prime certificates modulo 17. -/
def o17_4790 : Panels.Entry := ⟨((-245,-50,50),(50,-250,-5),(-50,-5,-250)),2,0,6⟩
/-- Rotation entry 4791 in the three-prime certificates modulo 17. -/
def o17_4791 : Panels.Entry := ⟨((-245,-70,10),(70,-235,70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 4792 in the three-prime certificates modulo 17. -/
def o17_4792 : Panels.Entry := ⟨((-153,204,0),(96,72,-225),(180,135,120)),0,4,7⟩
/-- Rotation entry 4793 in the three-prime certificates modulo 17. -/
def o17_4793 : Panels.Entry := ⟨((-59,238,70),(238,34,85),(-70,-85,230)),1,1,3⟩
/-- Rotation entry 4794 in the three-prime certificates modulo 17. -/
def o17_4794 : Panels.Entry := ⟨((-5,250,-50),(190,37,166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 4795 in the three-prime certificates modulo 17. -/
def o17_4795 : Panels.Entry := ⟨((-197,154,50),(146,203,-50),(70,10,245)),2,1,7⟩
/-- Rotation entry 4796 in the three-prime certificates modulo 17. -/
def o17_4796 : Panels.Entry := ⟨((-149,82,-190),(118,226,5),(-170,85,170)),2,4,5⟩
/-- Rotation entry 4797 in the three-prime certificates modulo 17. -/
def o17_4797 : Panels.Entry := ⟨((-85,-34,238),(70,-245,-10),(-230,-62,-91)),2,5,7⟩
/-- Rotation entry 4798 in the three-prime certificates modulo 17. -/
def o17_4798 : Panels.Entry := ⟨((-43,250,26),(110,-5,230),(-226,-50,107)),3,2,10⟩
/-- Rotation entry 4799 in the three-prime certificates modulo 17. -/
def o17_4799 : Panels.Entry := ⟨((-139,190,98),(202,155,-14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 4800 in the three-prime certificates modulo 17. -/
def o17_4800 : Panels.Entry := ⟨((-91,-62,230),(-10,-245,-70),(-238,34,-85)),3,4,14⟩
/-- Rotation entry 4801 in the three-prime certificates modulo 17. -/
def o17_4801 : Panels.Entry := ⟨((5,250,-50),(170,34,187),(-190,37,166)),4,5,14⟩
/-- Rotation entry 4802 in the three-prime certificates modulo 17. -/
def o17_4802 : Panels.Entry := ⟨((-85,34,238),(230,-62,91),(70,245,-10)),4,6,5⟩
/-- Rotation entry 4803 in the three-prime certificates modulo 17. -/
def o17_4803 : Panels.Entry := ⟨((85,170,170),(170,-170,85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 4804 in the three-prime certificates modulo 17. -/
def o17_4804 : Panels.Entry := ⟨((-135,120,180),(120,-135,180),(-180,-180,-15)),0,0,11⟩
/-- Rotation entry 4805 in the three-prime certificates modulo 17. -/
def o17_4805 : Panels.Entry := ⟨((-135,120,-180),(180,180,-15),(-120,135,180)),0,0,12⟩
/-- Rotation entry 4806 in the three-prime certificates modulo 17. -/
def o17_4806 : Panels.Entry := ⟨((135,180,120),(120,-180,135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 4807 in the three-prime certificates modulo 17. -/
def o17_4807 : Panels.Entry := ⟨((-235,-70,70),(-70,-10,-245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 4808 in the three-prime certificates modulo 17. -/
def o17_4808 : Panels.Entry := ⟨((5,50,250),(250,-50,5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 4809 in the three-prime certificates modulo 17. -/
def o17_4809 : Panels.Entry := ⟨((-5,170,190),(230,85,-70),(110,-170,155)),3,0,2⟩
/-- Rotation entry 4810 in the three-prime certificates modulo 17. -/
def o17_4810 : Panels.Entry := ⟨((-155,170,-110),(70,-85,-230),(190,170,-5)),3,0,3⟩
/-- Rotation entry 4811 in the three-prime certificates modulo 17. -/
def o17_4811 : Panels.Entry := ⟨((-245,-10,70),(-70,70,-235),(10,245,70)),3,0,14⟩
/-- Rotation entry 4812 in the three-prime certificates modulo 17. -/
def o17_4812 : Panels.Entry := ⟨((91,10,238),(-62,-245,34),(-230,70,85)),1,2,1⟩
/-- Rotation entry 4813 in the three-prime certificates modulo 17. -/
def o17_4813 : Panels.Entry := ⟨((-181,170,-58),(110,170,155),(-142,-85,194)),1,2,2⟩
/-- Rotation entry 4814 in the three-prime certificates modulo 17. -/
def o17_4814 : Panels.Entry := ⟨((-197,70,-146),(154,10,-203),(50,245,50)),1,2,9⟩
/-- Rotation entry 4815 in the three-prime certificates modulo 17. -/
def o17_4815 : Panels.Entry := ⟨((-5,-50,250),(110,-226,-43),(-230,-107,-26)),1,5,9⟩
/-- Rotation entry 4816 in the three-prime certificates modulo 17. -/
def o17_4816 : Panels.Entry := ⟨((85,34,238),(-70,-238,59),(-230,85,70)),1,6,2⟩
/-- Rotation entry 4817 in the three-prime certificates modulo 17. -/
def o17_4817 : Panels.Entry := ⟨((-155,110,-170),(194,142,-85),(-58,181,170)),3,1,1⟩
/-- Rotation entry 4818 in the three-prime certificates modulo 17. -/
def o17_4818 : Panels.Entry := ⟨((-85,-170,170),(-238,34,-85),(-34,187,170)),3,4,0⟩
/-- Rotation entry 4819 in the three-prime certificates modulo 17. -/
def o17_4819 : Panels.Entry := ⟨((-85,170,-170),(34,187,170),(-238,-34,85)),2,1,0⟩
/-- Rotation entry 4820 in the three-prime certificates modulo 17. -/
def o17_4820 : Panels.Entry := ⟨((-15,180,180),(-36,177,-180),(252,36,-15)),0,1,8⟩
/-- Rotation entry 4821 in the three-prime certificates modulo 17. -/
def o17_4821 : Panels.Entry := ⟨((-255,0,0),(0,-153,204),(0,-204,-153)),0,6,0⟩
/-- Rotation entry 4822 in the three-prime certificates modulo 17. -/
def o17_4822 : Panels.Entry := ⟨((-135,180,120),(12,-135,216),(-216,-120,-63)),0,2,9⟩
/-- Rotation entry 4823 in the three-prime certificates modulo 17. -/
def o17_4823 : Panels.Entry := ⟨((-135,180,-120),(-12,135,216),(-216,-120,63)),0,3,10⟩
/-- Rotation entry 4824 in the three-prime certificates modulo 17. -/
def o17_4824 : Panels.Entry := ⟨((-255,0,0),(0,-252,39),(0,-39,-252)),0,5,17⟩
/-- Rotation entry 4825 in the three-prime certificates modulo 17. -/
def o17_4825 : Panels.Entry := ⟨((-187,50,-166),(34,250,37),(-170,-5,190)),1,2,17⟩
/-- Rotation entry 4826 in the three-prime certificates modulo 17. -/
def o17_4826 : Panels.Entry := ⟨((-155,70,190),(14,-235,98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 4827 in the three-prime certificates modulo 17. -/
def o17_4827 : Panels.Entry := ⟨((-155,70,-190),(202,70,-139),(-14,235,98)),2,2,13⟩
/-- Rotation entry 4828 in the three-prime certificates modulo 17. -/
def o17_4828 : Panels.Entry := ⟨((-181,170,58),(142,85,194),(-110,-170,155)),2,3,3⟩
/-- Rotation entry 4829 in the three-prime certificates modulo 17. -/
def o17_4829 : Panels.Entry := ⟨((-203,-154,10),(146,-197,-70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 4830 in the three-prime certificates modulo 17. -/
def o17_4830 : Panels.Entry := ⟨((-5,230,110),(-22,-110,229),(-254,5,-22)),4,2,7⟩
/-- Rotation entry 4831 in the three-prime certificates modulo 17. -/
def o17_4831 : Panels.Entry := ⟨((-63,120,216),(-216,-135,12),(-120,180,-135)),0,2,16⟩
/-- Rotation entry 4832 in the three-prime certificates modulo 17. -/
def o17_4832 : Panels.Entry := ⟨((-135,-180,120),(180,-15,180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 4833 in the three-prime certificates modulo 17. -/
def o17_4833 : Panels.Entry := ⟨((-153,-204,0),(180,-135,120),(96,-72,-225)),0,1,5⟩
/-- Rotation entry 4834 in the three-prime certificates modulo 17. -/
def o17_4834 : Panels.Entry := ⟨((-231,0,-108),(0,255,0),(108,0,-231)),0,2,3⟩
/-- Rotation entry 4835 in the three-prime certificates modulo 17. -/
def o17_4835 : Panels.Entry := ⟨((-153,0,-204),(-96,225,72),(-180,-120,135)),0,2,5⟩
/-- Rotation entry 4836 in the three-prime certificates modulo 17. -/
def o17_4836 : Panels.Entry := ⟨((-133,106,-190),(-70,190,155),(-206,-133,70)),3,1,16⟩
/-- Rotation entry 4837 in the three-prime certificates modulo 17. -/
def o17_4837 : Panels.Entry := ⟨((-91,-62,-230),(10,245,-70),(-238,34,85)),4,4,13⟩
/-- Rotation entry 4838 in the three-prime certificates modulo 17. -/
def o17_4838 : Panels.Entry := ⟨((-85,-238,-34),(230,-70,-85),(-70,59,-238)),1,5,1⟩
/-- Rotation entry 4839 in the three-prime certificates modulo 17. -/
def o17_4839 : Panels.Entry := ⟨((-197,-70,146),(-50,245,50),(154,-10,203)),4,3,16⟩
/-- Rotation entry 4840 in the three-prime certificates modulo 17. -/
def o17_4840 : Panels.Entry := ⟨((-155,-170,-110),(170,-34,-187),(-110,187,-134)),1,5,3⟩
/-- Rotation entry 4841 in the three-prime certificates modulo 17. -/
def o17_4841 : Panels.Entry := ⟨((-225,0,-120),(-72,204,135),(-96,-153,180)),0,1,2⟩
/-- Rotation entry 4842 in the three-prime certificates modulo 17. -/
def o17_4842 : Panels.Entry := ⟨((-63,216,-120),(216,-12,-135),(-120,-135,-180)),0,1,13⟩
/-- Rotation entry 4843 in the three-prime certificates modulo 17. -/
def o17_4843 : Panels.Entry := ⟨((-225,0,120),(-96,-153,-180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 4844 in the three-prime certificates modulo 17. -/
def o17_4844 : Panels.Entry := ⟨((-225,-72,-96),(120,-135,-180),(0,204,-153)),0,5,12⟩
/-- Rotation entry 4845 in the three-prime certificates modulo 17. -/
def o17_4845 : Panels.Entry := ⟨((-85,-34,-238),(170,170,-85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 4846 in the three-prime certificates modulo 17. -/
def o17_4846 : Panels.Entry := ⟨((-85,-170,-170),(238,-85,-34),(34,170,-187)),4,3,0⟩
/-- Rotation entry 4847 in the three-prime certificates modulo 17. -/
def o17_4847 : Panels.Entry := ⟨((-15,-180,-180),(180,120,-135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 4848 in the three-prime certificates modulo 17. -/
def o17_4848 : Panels.Entry := ⟨((-135,-180,-120),(204,-153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 4849 in the three-prime certificates modulo 17. -/
def o17_4849 : Panels.Entry := ⟨((-91,-238,-10),(230,-85,-70),(-62,34,-245)),1,1,2⟩
/-- Rotation entry 4850 in the three-prime certificates modulo 17. -/
def o17_4850 : Panels.Entry := ⟨((-197,-50,154),(70,-245,10),(-146,-50,-203)),1,2,8⟩
/-- Rotation entry 4851 in the three-prime certificates modulo 17. -/
def o17_4851 : Panels.Entry := ⟨((-203,-50,-146),(154,-50,-197),(-10,245,-70)),1,3,12⟩
/-- Rotation entry 4852 in the three-prime certificates modulo 17. -/
def o17_4852 : Panels.Entry := ⟨((-245,70,10),(34,85,238),(-62,-230,91)),1,3,15⟩
/-- Rotation entry 4853 in the three-prime certificates modulo 17. -/
def o17_4853 : Panels.Entry := ⟨((-187,-34,-170),(166,37,-190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 4854 in the three-prime certificates modulo 17. -/
def o17_4854 : Panels.Entry := ⟨((5,-170,-190),(118,170,-149),(-226,85,-82)),3,3,2⟩
/-- Rotation entry 4855 in the three-prime certificates modulo 17. -/
def o17_4855 : Panels.Entry := ⟨((-187,-170,-34),(166,-190,37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 4856 in the three-prime certificates modulo 17. -/
def o17_4856 : Panels.Entry := ⟨((-59,-238,70),(-70,85,230),(-238,34,-85)),3,4,3⟩
/-- Rotation entry 4857 in the three-prime certificates modulo 17. -/
def o17_4857 : Panels.Entry := ⟨((-107,26,-230),(50,250,5),(-226,43,110)),3,4,7⟩
/-- Rotation entry 4858 in the three-prime certificates modulo 17. -/
def o17_4858 : Panels.Entry := ⟨((-139,-98,-190),(202,14,-155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 4859 in the three-prime certificates modulo 17. -/
def o17_4859 : Panels.Entry := ⟨((-85,-194,-142),(170,-155,110),(-170,-58,181)),3,5,17⟩
/-- Rotation entry 4860 in the three-prime certificates modulo 17. -/
def o17_4860 : Panels.Entry := ⟨((-85,-230,70),(238,-91,-10),(-34,-62,-245)),4,1,17⟩
/-- Rotation entry 4861 in the three-prime certificates modulo 17. -/
def o17_4861 : Panels.Entry := ⟨((-85,-170,-170),(194,58,-155),(-142,181,-110)),4,4,12⟩
/-- Rotation entry 4862 in the three-prime certificates modulo 17. -/
def o17_4862 : Panels.Entry := ⟨((-155,-202,14),(190,-139,98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 4863 in the three-prime certificates modulo 17. -/
def o17_4863 : Panels.Entry := ⟨((-235,-98,-14),(-70,139,202),(70,-190,155)),4,5,15⟩
/-- Rotation entry 4864 in the three-prime certificates modulo 17. -/
def o17_4864 : Panels.Entry := ⟨((-245,50,50),(-10,-203,154),(-70,-146,-197)),4,6,8⟩
/-- Rotation entry 4865 in the three-prime certificates modulo 17. -/
def o17_4865 : Panels.Entry := ⟨((-177,-180,36),(36,15,252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 4866 in the three-prime certificates modulo 17. -/
def o17_4866 : Panels.Entry := ⟨((-197,154,-50),(146,203,50),(-70,-10,245)),1,1,8⟩
/-- Rotation entry 4867 in the three-prime certificates modulo 17. -/
def o17_4867 : Panels.Entry := ⟨((-187,170,34),(50,5,250),(-166,-190,37)),2,2,6⟩
/-- Rotation entry 4868 in the three-prime certificates modulo 17. -/
def o17_4868 : Panels.Entry := ⟨((-85,-70,-230),(170,-190,-5),(170,155,-110)),2,0,17⟩
/-- Rotation entry 4869 in the three-prime certificates modulo 17. -/
def o17_4869 : Panels.Entry := ⟨((15,-180,-180),(-180,120,-135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 4870 in the three-prime certificates modulo 17. -/
def o17_4870 : Panels.Entry := ⟨((15,-252,-36),(180,36,-177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 4871 in the three-prime certificates modulo 17. -/
def o17_4871 : Panels.Entry := ⟨((85,-70,-230),(-170,155,-110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 4872 in the three-prime certificates modulo 17. -/
def o17_4872 : Panels.Entry := ⟨((-63,-120,-216),(216,-135,12),(120,180,-135)),0,3,9⟩
/-- Rotation entry 4873 in the three-prime certificates modulo 17. -/
def o17_4873 : Panels.Entry := ⟨((-245,70,-10),(-34,-85,238),(-62,-230,-91)),2,2,16⟩
/-- Rotation entry 4874 in the three-prime certificates modulo 17. -/
def o17_4874 : Panels.Entry := ⟨((-5,-254,-22),(110,-22,229),(230,5,-110)),2,5,9⟩
/-- Rotation entry 4875 in the three-prime certificates modulo 17. -/
def o17_4875 : Panels.Entry := ⟨((-85,-170,170),(-194,155,58),(-142,-110,-181)),3,2,16⟩
/-- Rotation entry 4876 in the three-prime certificates modulo 17. -/
def o17_4876 : Panels.Entry := ⟨((-133,-206,-70),(-190,70,155),(106,-133,190)),3,4,8⟩
/-- Rotation entry 4877 in the three-prime certificates modulo 17. -/
def o17_4877 : Panels.Entry := ⟨((-235,-14,98),(-70,202,-139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 4878 in the three-prime certificates modulo 17. -/
def o17_4878 : Panels.Entry := ⟨((-245,10,-70),(70,70,-235),(-10,245,70)),2,0,11⟩
/-- Rotation entry 4879 in the three-prime certificates modulo 17. -/
def o17_4879 : Panels.Entry := ⟨((5,-190,-170),(-118,149,-170),(226,82,-85)),2,4,1⟩
/-- Rotation entry 4880 in the three-prime certificates modulo 17. -/
def o17_4880 : Panels.Entry := ⟨((-203,-50,146),(10,-245,-70),(-154,50,-197)),2,2,11⟩
/-- Rotation entry 4881 in the three-prime certificates modulo 17. -/
def o17_4881 : Panels.Entry := ⟨((-245,50,-50),(-50,5,250),(-50,-250,-5)),3,0,7⟩
/-- Rotation entry 4882 in the three-prime certificates modulo 17. -/
def o17_4882 : Panels.Entry := ⟨((63,-216,-120),(120,135,-180),(-216,12,-135)),0,1,14⟩
/-- Rotation entry 4883 in the three-prime certificates modulo 17. -/
def o17_4883 : Panels.Entry := ⟨((-155,-170,-110),(-110,187,-134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 4884 in the three-prime certificates modulo 17. -/
def o17_4884 : Panels.Entry := ⟨((-135,-120,-180),(-180,180,15),(-120,-135,180)),0,0,14⟩
/-- Rotation entry 4885 in the three-prime certificates modulo 17. -/
def o17_4885 : Panels.Entry := ⟨((85,-230,70),(238,70,-59),(-34,-85,-238)),1,3,17⟩
/-- Rotation entry 4886 in the three-prime certificates modulo 17. -/
def o17_4886 : Panels.Entry := ⟨((-15,180,-180),(-36,177,180),(-252,-36,-15)),0,1,7⟩
/-- Rotation entry 4887 in the three-prime certificates modulo 17. -/
def o17_4887 : Panels.Entry := ⟨((-153,96,180),(0,-225,120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 4888 in the three-prime certificates modulo 17. -/
def o17_4888 : Panels.Entry := ⟨((-177,180,-36),(180,180,15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 4889 in the three-prime certificates modulo 17. -/
def o17_4889 : Panels.Entry := ⟨((-245,-70,-10),(50,-197,154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 4890 in the three-prime certificates modulo 17. -/
def o17_4890 : Panels.Entry := ⟨((-85,142,-194),(170,181,58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 4891 in the three-prime certificates modulo 17. -/
def o17_4891 : Panels.Entry := ⟨((135,180,-120),(72,96,225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 4892 in the three-prime certificates modulo 17. -/
def o17_4892 : Panels.Entry := ⟨((-39,252,0),(252,39,0),(0,0,255)),0,4,4⟩
/-- Rotation entry 4893 in the three-prime certificates modulo 17. -/
def o17_4893 : Panels.Entry := ⟨((-5,190,-170),(118,-149,-170),(226,82,85)),1,4,1⟩
/-- Rotation entry 4894 in the three-prime certificates modulo 17. -/
def o17_4894 : Panels.Entry := ⟨((-187,110,-134),(-170,-155,110),(34,-170,-187)),2,3,17⟩
/-- Rotation entry 4895 in the three-prime certificates modulo 17. -/
def o17_4895 : Panels.Entry := ⟨((85,238,34),(-170,34,187),(-170,85,-170)),1,5,0⟩
/-- Rotation entry 4896 in the three-prime certificates modulo 17. -/
def o17_4896 : Panels.Entry := ⟨((155,170,-110),(70,85,230),(-190,170,-5)),2,0,2⟩
/-- Rotation entry 4897 in the three-prime certificates modulo 17. -/
def o17_4897 : Panels.Entry := ⟨((5,170,-190),(118,-170,-149),(226,85,82)),1,3,2⟩
/-- Rotation entry 4898 in the three-prime certificates modulo 17. -/
def o17_4898 : Panels.Entry := ⟨((-187,-50,166),(-170,5,-190),(-34,250,37)),4,3,17⟩
/-- Rotation entry 4899 in the three-prime certificates modulo 17. -/
def o17_4899 : Panels.Entry := ⟨((85,170,-170),(226,-118,-5),(82,149,190)),3,4,16⟩
/-- Rotation entry 4900 in the three-prime certificates modulo 17. -/
def o17_4900 : Panels.Entry := ⟨((-5,170,-190),(-110,170,155),(-230,-85,-70)),4,0,3⟩
/-- Rotation entry 4901 in the three-prime certificates modulo 17. -/
def o17_4901 : Panels.Entry := ⟨((-245,-10,-70),(-70,70,235),(-10,-245,70)),4,0,13⟩
/-- Rotation entry 4902 in the three-prime certificates modulo 17. -/
def o17_4902 : Panels.Entry := ⟨((-231,0,-108),(-108,0,231),(0,-255,0)),0,2,3⟩
/-- Rotation entry 4903 in the three-prime certificates modulo 17. -/
def o17_4903 : Panels.Entry := ⟨((-197,-146,70),(154,-203,10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 4904 in the three-prime certificates modulo 17. -/
def o17_4904 : Panels.Entry := ⟨((-85,34,-238),(-70,-245,-10),(230,-62,-91)),3,5,6⟩
/-- Rotation entry 4905 in the three-prime certificates modulo 17. -/
def o17_4905 : Panels.Entry := ⟨((-85,-170,-170),(-70,190,-155),(-230,5,110)),4,0,15⟩
/-- Rotation entry 4906 in the three-prime certificates modulo 17. -/
def o17_4906 : Panels.Entry := ⟨((-5,110,-230),(170,-170,-85),(190,155,70)),3,0,5⟩
/-- Rotation entry 4907 in the three-prime certificates modulo 17. -/
def o17_4907 : Panels.Entry := ⟨((-177,180,36),(36,-15,252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 4908 in the three-prime certificates modulo 17. -/
def o17_4908 : Panels.Entry := ⟨((-245,-50,-50),(-50,-5,250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 4909 in the three-prime certificates modulo 17. -/
def o17_4909 : Panels.Entry := ⟨((-85,230,70),(170,5,190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 4910 in the three-prime certificates modulo 17. -/
def o17_4910 : Panels.Entry := ⟨((-85,226,-82),(170,118,149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 4911 in the three-prime certificates modulo 17. -/
def o17_4911 : Panels.Entry := ⟨((-139,98,-190),(-70,-235,-70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 4912 in the three-prime certificates modulo 17. -/
def o17_4912 : Panels.Entry := ⟨((5,-110,-230),(50,226,-107),(-250,43,-26)),4,5,6⟩
/-- Rotation entry 4913 in the three-prime certificates modulo 17. -/
def o17_4913 : Panels.Entry := ⟨((-155,-110,-170),(-70,230,-85),(-190,5,170)),1,0,4⟩
/-- Rotation entry 4914 in the three-prime certificates modulo 17. -/
def o17_4914 : Panels.Entry := ⟨((-225,-120,0),(96,-180,-153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 4915 in the three-prime certificates modulo 17. -/
def o17_4915 : Panels.Entry := ⟨((-37,-166,190),(-34,-187,-170),(-250,50,-5)),2,1,10⟩
/-- Rotation entry 4916 in the three-prime certificates modulo 17. -/
def o17_4916 : Panels.Entry := ⟨((-197,70,146),(50,245,-50),(154,10,203)),2,3,10⟩
/-- Rotation entry 4917 in the three-prime certificates modulo 17. -/
def o17_4917 : Panels.Entry := ⟨((5,-110,230),(22,-229,-110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 4918 in the three-prime certificates modulo 17. -/
def o17_4918 : Panels.Entry := ⟨((-203,146,-50),(-10,70,245),(-154,-197,50)),3,1,9⟩
/-- Rotation entry 4919 in the three-prime certificates modulo 17. -/
def o17_4919 : Panels.Entry := ⟨((-235,70,-70),(-14,155,202),(-98,-190,139)),3,3,6⟩
/-- Rotation entry 4920 in the three-prime certificates modulo 17. -/
def o17_4920 : Panels.Entry := ⟨((-155,-190,-70),(-170,170,-85),(-110,5,230)),4,0,9⟩
/-- Rotation entry 4921 in the three-prime certificates modulo 17. -/
def o17_4921 : Panels.Entry := ⟨((5,-50,250),(250,50,5),(50,-245,-50)),4,0,16⟩
/-- Rotation entry 4922 in the three-prime certificates modulo 17. -/
def o17_4922 : Panels.Entry := ⟨((15,-180,180),(-36,-180,-177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 4923 in the three-prime certificates modulo 17. -/
def o17_4923 : Panels.Entry := ⟨((-133,-70,206),(106,190,133),(190,-155,70)),1,2,7⟩
/-- Rotation entry 4924 in the three-prime certificates modulo 17. -/
def o17_4924 : Panels.Entry := ⟨((-85,70,230),(-34,238,-85),(238,59,70)),3,1,17⟩
/-- Rotation entry 4925 in the three-prime certificates modulo 17. -/
def o17_4925 : Panels.Entry := ⟨((85,-34,238),(70,-238,-59),(-230,-85,70)),3,5,2⟩
/-- Rotation entry 4926 in the three-prime certificates modulo 17. -/
def o17_4926 : Panels.Entry := ⟨((-235,70,70),(-14,155,-202),(98,190,139)),4,2,5⟩
/-- Rotation entry 4927 in the three-prime certificates modulo 17. -/
def o17_4927 : Panels.Entry := ⟨((-153,-180,-96),(-204,135,72),(0,-120,225)),0,3,17⟩
/-- Rotation entry 4928 in the three-prime certificates modulo 17. -/
def o17_4928 : Panels.Entry := ⟨((-5,-250,-50),(-230,26,-107),(-110,-43,226)),3,5,13⟩
/-- Rotation entry 4929 in the three-prime certificates modulo 17. -/
def o17_4929 : Panels.Entry := ⟨((15,180,180),(252,15,-36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 4930 in the three-prime certificates modulo 17. -/
def o17_4930 : Panels.Entry := ⟨((91,-230,62),(10,70,245),(-238,-85,34)),2,3,16⟩
/-- Rotation entry 4931 in the three-prime certificates modulo 17. -/
def o17_4931 : Panels.Entry := ⟨((-197,50,154),(-146,50,-203),(70,245,10)),3,2,6⟩
/-- Rotation entry 4932 in the three-prime certificates modulo 17. -/
def o17_4932 : Panels.Entry := ⟨((-85,-170,170),(-194,155,58),(142,110,181)),3,2,16⟩
/-- Rotation entry 4933 in the three-prime certificates modulo 17. -/
def o17_4933 : Panels.Entry := ⟨((5,-254,-22),(230,-5,110),(110,22,-229)),3,5,16⟩
/-- Rotation entry 4934 in the three-prime certificates modulo 17. -/
def o17_4934 : Panels.Entry := ⟨((43,-226,110),(26,-107,-230),(-250,-50,-5)),4,1,16⟩
/-- Rotation entry 4935 in the three-prime certificates modulo 17. -/
def o17_4935 : Panels.Entry := ⟨((-133,190,106),(206,70,133),(-70,-155,190)),4,2,12⟩
/-- Rotation entry 4936 in the three-prime certificates modulo 17. -/
def o17_4936 : Panels.Entry := ⟨((-203,-154,-10),(-50,50,245),(146,-197,70)),4,1,14⟩
/-- Rotation entry 4937 in the three-prime certificates modulo 17. -/
def o17_4937 : Panels.Entry := ⟨((-85,-230,-70),(-170,110,-155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 4938 in the three-prime certificates modulo 17. -/
def o17_4938 : Panels.Entry := ⟨((153,-96,180),(0,-225,-120),(-204,-72,135)),0,1,17⟩
/-- Rotation entry 4939 in the three-prime certificates modulo 17. -/
def o17_4939 : Panels.Entry := ⟨((-153,0,204),(-96,225,-72),(180,120,135)),0,3,6⟩
/-- Rotation entry 4940 in the three-prime certificates modulo 17. -/
def o17_4940 : Panels.Entry := ⟨((-91,-238,10),(-230,85,-70),(-62,34,245)),2,1,3⟩
/-- Rotation entry 4941 in the three-prime certificates modulo 17. -/
def o17_4941 : Panels.Entry := ⟨((-43,-226,110),(26,107,230),(250,-50,-5)),1,4,9⟩
/-- Rotation entry 4942 in the three-prime certificates modulo 17. -/
def o17_4942 : Panels.Entry := ⟨((155,-110,170),(190,5,-170),(-70,-230,-85)),3,0,1⟩
/-- Rotation entry 4943 in the three-prime certificates modulo 17. -/
def o17_4943 : Panels.Entry := ⟨((-85,170,170),(-142,110,-181),(194,155,-58)),1,2,10⟩
/-- Rotation entry 4944 in the three-prime certificates modulo 17. -/
def o17_4944 : Panels.Entry := ⟨((5,230,110),(-254,-5,22),(-22,110,-229)),1,3,6⟩
/-- Rotation entry 4945 in the three-prime certificates modulo 17. -/
def o17_4945 : Panels.Entry := ⟨((91,238,-10),(62,-34,-245),(-230,85,-70)),2,1,3⟩
/-- Rotation entry 4946 in the three-prime certificates modulo 17. -/
def o17_4946 : Panels.Entry := ⟨((197,146,70),(154,-203,-10),(-50,-50,245)),2,1,12⟩
/-- Rotation entry 4947 in the three-prime certificates modulo 17. -/
def o17_4947 : Panels.Entry := ⟨((-43,110,226),(-250,5,-50),(26,230,-107)),2,2,12⟩
/-- Rotation entry 4948 in the three-prime certificates modulo 17. -/
def o17_4948 : Panels.Entry := ⟨((181,170,58),(142,-85,-194),(-110,170,-155)),3,2,2⟩
/-- Rotation entry 4949 in the three-prime certificates modulo 17. -/
def o17_4949 : Panels.Entry := ⟨((-139,202,-70),(-190,-155,-70),(98,-14,-235)),3,4,5⟩
/-- Rotation entry 4950 in the three-prime certificates modulo 17. -/
def o17_4950 : Panels.Entry := ⟨((-153,180,-96),(204,135,-72),(0,120,225)),0,3,18⟩
/-- Rotation entry 4951 in the three-prime certificates modulo 17. -/
def o17_4951 : Panels.Entry := ⟨((-43,26,-250),(226,-107,-50),(110,230,5)),1,1,14⟩
/-- Rotation entry 4952 in the three-prime certificates modulo 17. -/
def o17_4952 : Panels.Entry := ⟨((-155,58,-194),(110,-181,-142),(170,170,-85)),1,6,7⟩
/-- Rotation entry 4953 in the three-prime certificates modulo 17. -/
def o17_4953 : Panels.Entry := ⟨((-155,190,-70),(-190,-106,133),(-70,-133,-206)),2,6,15⟩
/-- Rotation entry 4954 in the three-prime certificates modulo 17. -/
def o17_4954 : Panels.Entry := ⟨((59,238,-70),(238,-34,85),(-70,85,230)),3,4,3⟩
/-- Rotation entry 4955 in the three-prime certificates modulo 17. -/
def o17_4955 : Panels.Entry := ⟨((5,250,50),(190,-37,166),(-170,-34,187)),3,6,13⟩
/-- Rotation entry 4956 in the three-prime certificates modulo 17. -/
def o17_4956 : Panels.Entry := ⟨((-85,170,-170),(-230,-110,5),(70,-155,-190)),2,0,14⟩
/-- Rotation entry 4957 in the three-prime certificates modulo 17. -/
def o17_4957 : Panels.Entry := ⟨((153,96,-180),(204,-72,135),(0,225,120)),0,4,17⟩
/-- Rotation entry 4958 in the three-prime certificates modulo 17. -/
def o17_4958 : Panels.Entry := ⟨((-15,252,-36),(180,-15,-180),(180,36,177)),0,6,16⟩
/-- Rotation entry 4959 in the three-prime certificates modulo 17. -/
def o17_4959 : Panels.Entry := ⟨((155,170,110),(-194,85,142),(-58,170,-181)),1,3,3⟩
/-- Rotation entry 4960 in the three-prime certificates modulo 17. -/
def o17_4960 : Panels.Entry := ⟨((85,238,-34),(70,-59,-238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 4961 in the three-prime certificates modulo 17. -/
def o17_4961 : Panels.Entry := ⟨((-5,190,170),(-230,70,-85),(110,155,-170)),2,0,1⟩
/-- Rotation entry 4962 in the three-prime certificates modulo 17. -/
def o17_4962 : Panels.Entry := ⟨((-85,170,-170),(-142,110,181),(-194,-155,-58)),2,3,9⟩
/-- Rotation entry 4963 in the three-prime certificates modulo 17. -/
def o17_4963 : Panels.Entry := ⟨((-5,-50,-250),(230,107,-26),(-110,226,-43)),2,6,10⟩
/-- Rotation entry 4964 in the three-prime certificates modulo 17. -/
def o17_4964 : Panels.Entry := ⟨((5,22,-254),(-230,110,5),(110,229,22)),4,5,12⟩
/-- Rotation entry 4965 in the three-prime certificates modulo 17. -/
def o17_4965 : Panels.Entry := ⟨((107,50,-226),(26,-250,-43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 4966 in the three-prime certificates modulo 17. -/
def o17_4966 : Panels.Entry := ⟨((-43,110,-226),(-250,5,50),(-26,-230,-107)),1,3,11⟩
/-- Rotation entry 4967 in the three-prime certificates modulo 17. -/
def o17_4967 : Panels.Entry := ⟨((-5,230,-110),(22,110,229),(-254,5,22)),3,3,8⟩
/-- Rotation entry 4968 in the three-prime certificates modulo 17. -/
def o17_4968 : Panels.Entry := ⟨((5,-50,-250),(190,-166,37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 4969 in the three-prime certificates modulo 17. -/
def o17_4969 : Panels.Entry := ⟨((-187,34,-170),(-134,-187,110),(110,-170,-155)),4,1,3⟩
/-- Rotation entry 4970 in the three-prime certificates modulo 17. -/
def o17_4970 : Panels.Entry := ⟨((139,98,-190),(70,-235,-70),(202,14,155)),4,4,10⟩
/-- Rotation entry 4971 in the three-prime certificates modulo 17. -/
def o17_4971 : Panels.Entry := ⟨((5,226,118),(-190,82,-149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 4972 in the three-prime certificates modulo 17. -/
def o17_4972 : Panels.Entry := ⟨((155,-110,-170),(190,5,170),(70,230,-85)),4,0,1⟩
/-- Rotation entry 4973 in the three-prime certificates modulo 17. -/
def o17_4973 : Panels.Entry := ⟨((225,0,-120),(72,204,135),(-96,153,-180)),0,4,3⟩
/-- Rotation entry 4974 in the three-prime certificates modulo 17. -/
def o17_4974 : Panels.Entry := ⟨((-155,-70,-190),(-70,-206,133),(190,-133,-106)),4,6,11⟩
/-- Rotation entry 4975 in the three-prime certificates modulo 17. -/
def o17_4975 : Panels.Entry := ⟨((-203,-10,154),(-146,-70,-197),(-50,245,-50)),3,3,15⟩
/-- Rotation entry 4976 in the three-prime certificates modulo 17. -/
def o17_4976 : Panels.Entry := ⟨((5,190,170),(110,-155,170),(-230,-70,85)),3,0,4⟩
/-- Rotation entry 4977 in the three-prime certificates modulo 17. -/
def o17_4977 : Panels.Entry := ⟨((-85,230,-70),(-238,-91,-10),(34,-62,-245)),1,4,17⟩
/-- Rotation entry 4978 in the three-prime certificates modulo 17. -/
def o17_4978 : Panels.Entry := ⟨((-107,50,226),(-26,-250,43),(-230,5,-110)),3,3,16⟩
/-- Rotation entry 4979 in the three-prime certificates modulo 17. -/
def o17_4979 : Panels.Entry := ⟨((-181,-110,-142),(170,-170,-85),(58,155,-194)),3,3,10⟩
/-- Rotation entry 4980 in the three-prime certificates modulo 17. -/
def o17_4980 : Panels.Entry := ⟨((-135,216,12),(-120,-63,-216),(-180,-120,135)),0,6,5⟩
/-- Rotation entry 4981 in the three-prime certificates modulo 17. -/
def o17_4981 : Panels.Entry := ⟨((133,190,106),(70,-155,190),(-206,70,133)),1,3,13⟩
/-- Rotation entry 4982 in the three-prime certificates modulo 17. -/
def o17_4982 : Panels.Entry := ⟨((-235,14,98),(70,-155,190),(70,202,139)),1,6,13⟩
/-- Rotation entry 4983 in the three-prime certificates modulo 17. -/
def o17_4983 : Panels.Entry := ⟨((-85,194,-142),(170,-58,-181),(170,155,110)),1,6,18⟩
/-- Rotation entry 4984 in the three-prime certificates modulo 17. -/
def o17_4984 : Panels.Entry := ⟨((-235,98,-14),(70,139,-202),(70,190,155)),2,6,9⟩
/-- Rotation entry 4985 in the three-prime certificates modulo 17. -/
def o17_4985 : Panels.Entry := ⟨((149,190,-82),(118,5,226),(-170,170,85)),3,3,5⟩
/-- Rotation entry 4986 in the three-prime certificates modulo 17. -/
def o17_4986 : Panels.Entry := ⟨((-85,-142,194),(-170,-110,-155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 4987 in the three-prime certificates modulo 17. -/
def o17_4987 : Panels.Entry := ⟨((5,50,250),(170,-187,34),(190,166,-37)),2,5,10⟩
/-- Rotation entry 4988 in the three-prime certificates modulo 17. -/
def o17_4988 : Panels.Entry := ⟨((-155,-14,202),(-190,98,-139),(70,235,70)),1,6,15⟩
/-- Rotation entry 4989 in the three-prime certificates modulo 17. -/
def o17_4989 : Panels.Entry := ⟨((135,-180,120),(120,180,135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 4990 in the three-prime certificates modulo 17. -/
def o17_4990 : Panels.Entry := ⟨((153,-204,0),(180,135,-120),(-96,-72,-225)),0,4,8⟩
/-- Rotation entry 4991 in the three-prime certificates modulo 17. -/
def o17_4991 : Panels.Entry := ⟨((187,-50,166),(-170,-5,190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 4992 in the three-prime certificates modulo 17. -/
def o17_4992 : Panels.Entry := ⟨((5,-250,-50),(-110,43,-226),(-230,-26,107)),2,5,12⟩
/-- Rotation entry 4993 in the three-prime certificates modulo 17. -/
def o17_4993 : Panels.Entry := ⟨((85,-82,226),(-170,149,118),(-170,-190,-5)),3,6,17⟩
/-- Rotation entry 4994 in the three-prime certificates modulo 17. -/
def o17_4994 : Panels.Entry := ⟨((-149,-170,118),(-190,170,5),(82,85,226)),1,2,3⟩
/-- Rotation entry 4995 in the three-prime certificates modulo 17. -/
def o17_4995 : Panels.Entry := ⟨((133,-206,-70),(-106,-133,190),(190,70,155)),2,1,5⟩
/-- Rotation entry 4996 in the three-prime certificates modulo 17. -/
def o17_4996 : Panels.Entry := ⟨((15,36,252),(180,177,-36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 4997 in the three-prime certificates modulo 17. -/
def o17_4997 : Panels.Entry := ⟨((-135,-216,12),(120,-63,216),(180,-120,-135)),0,5,7⟩
/-- Rotation entry 4998 in the three-prime certificates modulo 17. -/
def o17_4998 : Panels.Entry := ⟨((-5,-226,118),(170,85,170),(-190,82,149)),3,6,12⟩
/-- Rotation entry 4999 in the three-prime certificates modulo 17. -/
def o17_4999 : Panels.Entry := ⟨((-177,-36,180),(-36,252,15),(180,15,180)),0,1,9⟩
/-- Rotation entry 5000 in the three-prime certificates modulo 17. -/
def o17_5000 : Panels.Entry := ⟨((-245,-62,34),(10,91,238),(70,-230,85)),1,5,4⟩
/-- Rotation entry 5001 in the three-prime certificates modulo 17. -/
def o17_5001 : Panels.Entry := ⟨((5,-230,110),(170,85,170),(190,-70,-155)),3,0,8⟩
/-- Rotation entry 5002 in the three-prime certificates modulo 17. -/
def o17_5002 : Panels.Entry := ⟨((231,0,-108),(-108,0,-231),(0,-255,0)),0,3,2⟩
/-- Rotation entry 5003 in the three-prime certificates modulo 17. -/
def o17_5003 : Panels.Entry := ⟨((133,-206,70),(106,133,190),(190,70,-155)),1,1,6⟩
/-- Rotation entry 5004 in the three-prime certificates modulo 17. -/
def o17_5004 : Panels.Entry := ⟨((-85,-238,-34),(-230,70,85),(-70,59,-238)),1,5,1⟩
/-- Rotation entry 5005 in the three-prime certificates modulo 17. -/
def o17_5005 : Panels.Entry := ⟨((-107,-226,-50),(-230,110,-5),(-26,-43,250)),3,1,11⟩
/-- Rotation entry 5006 in the three-prime certificates modulo 17. -/
def o17_5006 : Panels.Entry := ⟨((85,-34,-238),(230,85,70),(70,-238,59)),4,6,3⟩
/-- Rotation entry 5007 in the three-prime certificates modulo 17. -/
def o17_5007 : Panels.Entry := ⟨((155,70,-190),(-110,230,-5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 5008 in the three-prime certificates modulo 17. -/
def o17_5008 : Panels.Entry := ⟨((135,-120,-180),(204,0,153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 5009 in the three-prime certificates modulo 17. -/
def o17_5009 : Panels.Entry := ⟨((-187,-166,50),(34,37,250),(170,-190,5)),1,1,18⟩
/-- Rotation entry 5010 in the three-prime certificates modulo 17. -/
def o17_5010 : Panels.Entry := ⟨((135,-120,180),(216,63,-120),(-12,-216,-135)),0,1,12⟩
/-- Rotation entry 5011 in the three-prime certificates modulo 17. -/
def o17_5011 : Panels.Entry := ⟨((133,-190,106),(206,70,-133),(-70,-155,-190)),3,3,11⟩
/-- Rotation entry 5012 in the three-prime certificates modulo 17. -/
def o17_5012 : Panels.Entry := ⟨((85,-226,82),(170,-5,-190),(-170,-118,-149)),3,5,18⟩
/-- Rotation entry 5013 in the three-prime certificates modulo 17. -/
def o17_5013 : Panels.Entry := ⟨((-187,-170,34),(-166,190,37),(50,-5,250)),4,2,8⟩
/-- Rotation entry 5014 in the three-prime certificates modulo 17. -/
def o17_5014 : Panels.Entry := ⟨((181,-142,-110),(170,85,170),(58,194,-155)),3,1,12⟩
/-- Rotation entry 5015 in the three-prime certificates modulo 17. -/
def o17_5015 : Panels.Entry := ⟨((85,70,-230),(-34,245,62),(-238,-10,-91)),1,3,18⟩
/-- Rotation entry 5016 in the three-prime certificates modulo 17. -/
def o17_5016 : Panels.Entry := ⟨((-187,-134,110),(-34,187,170),(170,-110,155)),3,4,18⟩
/-- Rotation entry 5017 in the three-prime certificates modulo 17. -/
def o17_5017 : Panels.Entry := ⟨((-225,-96,-72),(-120,180,135),(0,-153,204)),0,6,15⟩
/-- Rotation entry 5018 in the three-prime certificates modulo 17. -/
def o17_5018 : Panels.Entry := ⟨((-37,-250,-34),(190,-5,-170),(-166,50,-187)),1,3,4⟩
/-- Rotation entry 5019 in the three-prime certificates modulo 17. -/
def o17_5019 : Panels.Entry := ⟨((85,-238,34),(230,91,62),(70,-10,-245)),3,6,6⟩
/-- Rotation entry 5020 in the three-prime certificates modulo 17. -/
def o17_5020 : Panels.Entry := ⟨((5,-110,230),(254,22,5),(-22,229,110)),3,1,5⟩
/-- Rotation entry 5021 in the three-prime certificates modulo 17. -/
def o17_5021 : Panels.Entry := ⟨((91,-230,-62),(238,85,34),(10,70,-245)),1,2,15⟩
/-- Rotation entry 5022 in the three-prime certificates modulo 17. -/
def o17_5022 : Panels.Entry := ⟨((235,-70,70),(-14,-202,-155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 5023 in the three-prime certificates modulo 17. -/
def o17_5023 : Panels.Entry := ⟨((-5,-110,-230),(-50,226,-107),(-250,-43,26)),1,5,7⟩
/-- Rotation entry 5024 in the three-prime certificates modulo 17. -/
def o17_5024 : Panels.Entry := ⟨((-107,-230,-26),(226,-110,43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 5025 in the three-prime certificates modulo 17. -/
def o17_5025 : Panels.Entry := ⟨((135,12,216),(120,-216,-63),(180,135,-120)),0,5,8⟩
/-- Rotation entry 5026 in the three-prime certificates modulo 17. -/
def o17_5026 : Panels.Entry := ⟨((-5,118,226),(-170,-170,85),(-190,149,-82)),1,6,16⟩
/-- Rotation entry 5027 in the three-prime certificates modulo 17. -/
def o17_5027 : Panels.Entry := ⟨((-5,-118,226),(-190,-149,-82),(-170,170,85)),3,5,10⟩
/-- Rotation entry 5028 in the three-prime certificates modulo 17. -/
def o17_5028 : Panels.Entry := ⟨((-155,170,110),(-194,-85,-142),(58,170,-181)),4,2,2⟩
/-- Rotation entry 5029 in the three-prime certificates modulo 17. -/
def o17_5029 : Panels.Entry := ⟨((85,70,230),(34,-245,62),(-238,-10,91)),2,2,17⟩
/-- Rotation entry 5030 in the three-prime certificates modulo 17. -/
def o17_5030 : Panels.Entry := ⟨((5,110,230),(-22,-229,110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 5031 in the three-prime certificates modulo 17. -/
def o17_5031 : Panels.Entry := ⟨((245,10,-70),(-62,-91,-230),(34,-238,85)),3,1,14⟩
/-- Rotation entry 5032 in the three-prime certificates modulo 17. -/
def o17_5032 : Panels.Entry := ⟨((-135,72,204),(-120,-225,0),(-180,96,-153)),0,6,4⟩
/-- Rotation entry 5033 in the three-prime certificates modulo 17. -/
def o17_5033 : Panels.Entry := ⟨((-85,-70,230),(-34,-238,-85),(-238,59,-70)),1,4,18⟩
/-- Rotation entry 5034 in the three-prime certificates modulo 17. -/
def o17_5034 : Panels.Entry := ⟨((5,170,190),(-250,-34,37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 5035 in the three-prime certificates modulo 17. -/
def o17_5035 : Panels.Entry := ⟨((-155,-110,170),(-110,-134,-187),(-170,187,-34)),2,5,4⟩
/-- Rotation entry 5036 in the three-prime certificates modulo 17. -/
def o17_5036 : Panels.Entry := ⟨((-155,-70,190),(14,235,98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 5037 in the three-prime certificates modulo 17. -/
def o17_5037 : Panels.Entry := ⟨((85,-238,-34),(-230,-91,62),(70,-10,245)),4,5,5⟩
/-- Rotation entry 5038 in the three-prime certificates modulo 17. -/
def o17_5038 : Panels.Entry := ⟨((-5,-254,22),(-110,22,229),(230,5,110)),1,6,10⟩
/-- Rotation entry 5039 in the three-prime certificates modulo 17. -/
def o17_5039 : Panels.Entry := ⟨((-155,-190,70),(-14,98,235),(202,-139,70)),3,1,10⟩
/-- Rotation entry 5040 in the three-prime certificates modulo 17. -/
def o17_5040 : Panels.Entry := ⟨((-43,226,110),(250,50,-5),(26,-107,230)),3,1,15⟩
/-- Rotation entry 5041 in the three-prime certificates modulo 17. -/
def o17_5041 : Panels.Entry := ⟨((43,-250,26),(110,-5,-230),(-226,-50,-107)),4,3,9⟩
/-- Rotation entry 5042 in the three-prime certificates modulo 17. -/
def o17_5042 : Panels.Entry := ⟨((-91,-10,238),(-62,-245,-34),(230,-70,85)),2,3,1⟩
/-- Rotation entry 5043 in the three-prime certificates modulo 17. -/
def o17_5043 : Panels.Entry := ⟨((-85,238,-34),(230,70,-85),(70,59,238)),3,6,4⟩
/-- Rotation entry 5044 in the three-prime certificates modulo 17. -/
def o17_5044 : Panels.Entry := ⟨((-155,202,14),(190,139,98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 5045 in the three-prime certificates modulo 17. -/
def o17_5045 : Panels.Entry := ⟨((5,-250,50),(-230,-26,-107),(-110,43,226)),1,6,11⟩
/-- Rotation entry 5046 in the three-prime certificates modulo 17. -/
def o17_5046 : Panels.Entry := ⟨((-187,34,170),(-110,170,-155),(134,187,110)),3,1,2⟩
/-- Rotation entry 5047 in the three-prime certificates modulo 17. -/
def o17_5047 : Panels.Entry := ⟨((-5,-254,22),(230,5,110),(-110,22,229)),1,6,10⟩
/-- Rotation entry 5048 in the three-prime certificates modulo 17. -/
def o17_5048 : Panels.Entry := ⟨((-139,190,98),(-202,-155,14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 5049 in the three-prime certificates modulo 17. -/
def o17_5049 : Panels.Entry := ⟨((85,34,238),(70,-245,10),(230,62,-91)),1,6,8⟩
/-- Rotation entry 5050 in the three-prime certificates modulo 17. -/
def o17_5050 : Panels.Entry := ⟨((-139,70,202),(98,235,-14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 5051 in the three-prime certificates modulo 17. -/
def o17_5051 : Panels.Entry := ⟨((-5,-250,50),(250,5,50),(50,-50,-245)),4,0,14⟩
/-- Rotation entry 5052 in the three-prime certificates modulo 17. -/
def o17_5052 : Panels.Entry := ⟨((5,-230,-110),(-50,107,-226),(-250,-26,43)),4,6,7⟩
/-- Rotation entry 5053 in the three-prime certificates modulo 17. -/
def o17_5053 : Panels.Entry := ⟨((-139,-70,202),(-190,-70,-155),(-98,235,14)),2,3,5⟩
/-- Rotation entry 5054 in the three-prime certificates modulo 17. -/
def o17_5054 : Panels.Entry := ⟨((-85,70,-230),(-170,-190,5),(170,-155,-110)),4,0,18⟩
/-- Rotation entry 5055 in the three-prime certificates modulo 17. -/
def o17_5055 : Panels.Entry := ⟨((85,34,-238),(-70,-238,-59),(230,-85,70)),2,5,3⟩
/-- Rotation entry 5056 in the three-prime certificates modulo 17. -/
def o17_5056 : Panels.Entry := ⟨((155,-58,-194),(110,-181,142),(170,170,85)),2,5,8⟩
/-- Rotation entry 5057 in the three-prime certificates modulo 17. -/
def o17_5057 : Panels.Entry := ⟨((5,22,-254),(-110,-229,-22),(230,-110,-5)),4,5,12⟩
/-- Rotation entry 5058 in the three-prime certificates modulo 17. -/
def o17_5058 : Panels.Entry := ⟨((155,110,-170),(58,181,170),(-194,142,-85)),2,4,4⟩
/-- Rotation entry 5059 in the three-prime certificates modulo 17. -/
def o17_5059 : Panels.Entry := ⟨((85,170,-170),(194,58,155),(142,-181,-110)),3,4,11⟩
/-- Rotation entry 5060 in the three-prime certificates modulo 17. -/
def o17_5060 : Panels.Entry := ⟨((107,-26,-230),(226,-43,110),(50,250,-5)),4,4,8⟩
/-- Rotation entry 5061 in the three-prime certificates modulo 17. -/
def o17_5061 : Panels.Entry := ⟨((5,-50,-250),(230,-107,26),(-110,-226,43)),3,6,15⟩
/-- Rotation entry 5062 in the three-prime certificates modulo 17. -/
def o17_5062 : Panels.Entry := ⟨((245,-50,-50),(10,-154,203),(-70,-197,-146)),4,5,8⟩
/-- Rotation entry 5063 in the three-prime certificates modulo 17. -/
def o17_5063 : Panels.Entry := ⟨((85,-230,-70),(238,70,59),(34,85,-238)),2,2,18⟩
/-- Rotation entry 5064 in the three-prime certificates modulo 17. -/
def o17_5064 : Panels.Entry := ⟨((187,-166,-50),(170,190,5),(-34,37,-250)),3,4,17⟩
/-- Rotation entry 5065 in the three-prime certificates modulo 17. -/
def o17_5065 : Panels.Entry := ⟨((149,118,-170),(-82,226,85),(-190,-5,-170)),4,4,1⟩
/-- Rotation entry 5066 in the three-prime certificates modulo 17. -/
def o17_5066 : Panels.Entry := ⟨((5,190,-170),(-230,-70,-85),(110,-155,-170)),4,0,4⟩
/-- Rotation entry 5067 in the three-prime certificates modulo 17. -/
def o17_5067 : Panels.Entry := ⟨((85,82,-226),(170,149,118),(-170,190,5)),2,6,17⟩
/-- Rotation entry 5068 in the three-prime certificates modulo 17. -/
def o17_5068 : Panels.Entry := ⟨((-5,-190,-170),(226,-82,85),(118,149,-170)),3,1,4⟩
/-- Rotation entry 5069 in the three-prime certificates modulo 17. -/
def o17_5069 : Panels.Entry := ⟨((-5,50,-250),(170,187,34),(-190,166,37)),4,6,16⟩
/-- Rotation entry 5070 in the three-prime certificates modulo 17. -/
def o17_5070 : Panels.Entry := ⟨((155,-170,-110),(-190,-170,-5),(70,-85,230)),4,0,2⟩
/-- Rotation entry 5071 in the three-prime certificates modulo 17. -/
def o17_5071 : Panels.Entry := ⟨((231,-108,0),(0,0,255),(-108,-231,0)),0,4,1⟩
/-- Rotation entry 5072 in the three-prime certificates modulo 17. -/
def o17_5072 : Panels.Entry := ⟨((-5,118,-226),(170,170,85),(190,-149,-82)),2,5,15⟩
/-- Rotation entry 5073 in the three-prime certificates modulo 17. -/
def o17_5073 : Panels.Entry := ⟨((85,170,-170),(-82,190,149),(-226,-5,-118)),3,2,11⟩
/-- Rotation entry 5074 in the three-prime certificates modulo 17. -/
def o17_5074 : Panels.Entry := ⟨((-187,166,-50),(170,190,-5),(34,-37,-250)),4,4,18⟩
/-- Rotation entry 5075 in the three-prime certificates modulo 17. -/
def o17_5075 : Panels.Entry := ⟨((85,194,-142),(-170,155,110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 5076 in the three-prime certificates modulo 17. -/
def o17_5076 : Panels.Entry := ⟨((5,118,-226),(-170,170,85),(190,149,82)),3,5,10⟩
/-- Rotation entry 5077 in the three-prime certificates modulo 17. -/
def o17_5077 : Panels.Entry := ⟨((91,62,-230),(238,-34,85),(-10,-245,-70)),3,4,14⟩
/-- Rotation entry 5078 in the three-prime certificates modulo 17. -/
def o17_5078 : Panels.Entry := ⟨((85,-82,-226),(170,-149,118),(170,190,-5)),4,5,18⟩
/-- Rotation entry 5079 in the three-prime certificates modulo 17. -/
def o17_5079 : Panels.Entry := ⟨((5,-190,-170),(-250,-37,34),(50,-166,187)),2,5,1⟩
/-- Rotation entry 5080 in the three-prime certificates modulo 17. -/
def o17_5080 : Panels.Entry := ⟨((-5,-250,-50),(-230,26,-107),(110,43,-226)),3,5,13⟩
/-- Rotation entry 5081 in the three-prime certificates modulo 17. -/
def o17_5081 : Panels.Entry := ⟨((-5,-230,110),(250,-26,-43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 5082 in the three-prime certificates modulo 17. -/
def o17_5082 : Panels.Entry := ⟨((187,170,34),(-34,85,-238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 5083 in the three-prime certificates modulo 17. -/
def o17_5083 : Panels.Entry := ⟨((155,170,-110),(-190,170,-5),(70,85,230)),2,0,2⟩
/-- Rotation entry 5084 in the three-prime certificates modulo 17. -/
def o17_5084 : Panels.Entry := ⟨((235,70,-70),(-70,-10,-245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 5085 in the three-prime certificates modulo 17. -/
def o17_5085 : Panels.Entry := ⟨((153,0,204),(-180,-120,135),(96,-225,-72)),0,2,5⟩
/-- Rotation entry 5086 in the three-prime certificates modulo 17. -/
def o17_5086 : Panels.Entry := ⟨((231,0,-108),(-108,0,-231),(0,255,0)),0,3,2⟩
/-- Rotation entry 5087 in the three-prime certificates modulo 17. -/
def o17_5087 : Panels.Entry := ⟨((225,96,-72),(0,-153,-204),(-120,180,-135)),0,5,16⟩
/-- Rotation entry 5088 in the three-prime certificates modulo 17. -/
def o17_5088 : Panels.Entry := ⟨((255,0,0),(0,-231,-108),(0,108,-231)),0,5,18⟩
/-- Rotation entry 5089 in the three-prime certificates modulo 17. -/
def o17_5089 : Panels.Entry := ⟨((245,-10,-70),(-62,91,-230),(34,238,85)),1,4,12⟩
/-- Rotation entry 5090 in the three-prime certificates modulo 17. -/
def o17_5090 : Panels.Entry := ⟨((235,-98,-14),(-70,-139,-202),(70,190,-155)),1,5,10⟩
/-- Rotation entry 5091 in the three-prime certificates modulo 17. -/
def o17_5091 : Panels.Entry := ⟨((245,-10,70),(-50,-203,146),(50,-154,-197)),2,5,11⟩
/-- Rotation entry 5092 in the three-prime certificates modulo 17. -/
def o17_5092 : Panels.Entry := ⟨((245,50,-50),(-10,-154,-203),(-70,197,-146)),2,6,6⟩
/-- Rotation entry 5093 in the three-prime certificates modulo 17. -/
def o17_5093 : Panels.Entry := ⟨((187,110,-134),(-170,155,-110),(34,170,187)),3,2,17⟩
/-- Rotation entry 5094 in the three-prime certificates modulo 17. -/
def o17_5094 : Panels.Entry := ⟨((5,190,170),(-50,-166,187),(250,-37,34)),3,5,4⟩
/-- Rotation entry 5095 in the three-prime certificates modulo 17. -/
def o17_5095 : Panels.Entry := ⟨((-5,170,190),(-50,-187,166),(250,-34,37)),3,6,2⟩
/-- Rotation entry 5096 in the three-prime certificates modulo 17. -/
def o17_5096 : Panels.Entry := ⟨((181,110,-142),(-170,170,-85),(58,155,194)),4,2,9⟩
/-- Rotation entry 5097 in the three-prime certificates modulo 17. -/
def o17_5097 : Panels.Entry := ⟨((59,70,238),(-70,-230,85),(238,-85,-34)),4,3,1⟩
/-- Rotation entry 5098 in the three-prime certificates modulo 17. -/
def o17_5098 : Panels.Entry := ⟨((91,230,62),(-238,85,34),(-10,70,-245)),4,3,10⟩
/-- Rotation entry 5099 in the three-prime certificates modulo 17. -/
def o17_5099 : Panels.Entry := ⟨((85,170,170),(-226,-5,118),(82,-190,149)),4,3,12⟩
/-- Rotation entry 5100 in the three-prime certificates modulo 17. -/
def o17_5100 : Panels.Entry := ⟨((133,206,-70),(-106,133,190),(190,-70,155)),4,4,7⟩
/-- Rotation entry 5101 in the three-prime certificates modulo 17. -/
def o17_5101 : Panels.Entry := ⟨((229,-22,110),(-22,-254,-5),(110,-5,-230)),4,4,9⟩
/-- Rotation entry 5102 in the three-prime certificates modulo 17. -/
def o17_5102 : Panels.Entry := ⟨((187,170,-34),(34,-85,-238),(-170,170,-85)),4,2,0⟩
/-- Rotation entry 5103 in the three-prime certificates modulo 17. -/
def o17_5103 : Panels.Entry := ⟨((-85,238,34),(-170,-85,170),(170,34,187)),4,5,0⟩
/-- Rotation entry 5104 in the three-prime certificates modulo 17. -/
def o17_5104 : Panels.Entry := ⟨((225,0,120),(0,-255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 5105 in the three-prime certificates modulo 17. -/
def o17_5105 : Panels.Entry := ⟨((-15,180,180),(-180,120,-135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 5106 in the three-prime certificates modulo 17. -/
def o17_5106 : Panels.Entry := ⟨((-85,170,170),(70,-155,190),(230,110,5)),1,0,13⟩
/-- Rotation entry 5107 in the three-prime certificates modulo 17. -/
def o17_5107 : Panels.Entry := ⟨((135,-120,180),(-72,-225,-96),(204,0,-153)),0,2,12⟩
/-- Rotation entry 5108 in the three-prime certificates modulo 17. -/
def o17_5108 : Panels.Entry := ⟨((-39,0,252),(0,-255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 5109 in the three-prime certificates modulo 17. -/
def o17_5109 : Panels.Entry := ⟨((63,216,120),(-120,135,-180),(-216,-12,135)),0,4,11⟩
/-- Rotation entry 5110 in the three-prime certificates modulo 17. -/
def o17_5110 : Panels.Entry := ⟨((-135,216,-12),(-120,-63,216),(180,120,135)),0,5,6⟩
/-- Rotation entry 5111 in the three-prime certificates modulo 17. -/
def o17_5111 : Panels.Entry := ⟨((15,-36,252),(180,-177,-36),(180,180,15)),0,5,11⟩
/-- Rotation entry 5112 in the three-prime certificates modulo 17. -/
def o17_5112 : Panels.Entry := ⟨((255,0,0),(0,231,-108),(0,108,231)),0,6,17⟩
/-- Rotation entry 5113 in the three-prime certificates modulo 17. -/
def o17_5113 : Panels.Entry := ⟨((-59,70,238),(70,-230,85),(238,85,34)),1,2,4⟩
/-- Rotation entry 5114 in the three-prime certificates modulo 17. -/
def o17_5114 : Panels.Entry := ⟨((-85,170,170),(-194,-155,58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 5115 in the three-prime certificates modulo 17. -/
def o17_5115 : Panels.Entry := ⟨((37,250,34),(-166,50,-187),(-190,5,170)),1,3,4⟩
/-- Rotation entry 5116 in the three-prime certificates modulo 17. -/
def o17_5116 : Panels.Entry := ⟨((43,-110,226),(-26,-230,-107),(250,-5,-50)),1,3,11⟩
/-- Rotation entry 5117 in the three-prime certificates modulo 17. -/
def o17_5117 : Panels.Entry := ⟨((-155,70,190),(14,-235,98),(202,70,139)),1,3,14⟩
/-- Rotation entry 5118 in the three-prime certificates modulo 17. -/
def o17_5118 : Panels.Entry := ⟨((245,50,50),(-10,-154,203),(70,-197,-146)),1,5,5⟩
/-- Rotation entry 5119 in the three-prime certificates modulo 17. -/
def o17_5119 : Panels.Entry := ⟨((43,226,110),(26,107,-230),(-250,50,-5)),2,4,10⟩
/-- Rotation entry 5120 in the three-prime certificates modulo 17. -/
def o17_5120 : Panels.Entry := ⟨((85,70,230),(-238,59,70),(-34,-238,85)),2,4,17⟩
/-- Rotation entry 5121 in the three-prime certificates modulo 17. -/
def o17_5121 : Panels.Entry := ⟨((235,-14,98),(70,-155,-190),(70,202,-139)),2,5,14⟩
/-- Rotation entry 5122 in the three-prime certificates modulo 17. -/
def o17_5122 : Panels.Entry := ⟨((245,34,62),(70,-85,-230),(-10,238,-91)),3,5,3⟩
/-- Rotation entry 5123 in the three-prime certificates modulo 17. -/
def o17_5123 : Panels.Entry := ⟨((5,250,50),(-230,26,-107),(-110,-43,226)),3,5,13⟩
/-- Rotation entry 5124 in the three-prime certificates modulo 17. -/
def o17_5124 : Panels.Entry := ⟨((85,170,170),(82,149,-190),(-226,118,-5)),4,4,15⟩
/-- Rotation entry 5125 in the three-prime certificates modulo 17. -/
def o17_5125 : Panels.Entry := ⟨((153,96,180),(0,225,-120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 5126 in the three-prime certificates modulo 17. -/
def o17_5126 : Panels.Entry := ⟨((155,194,58),(-170,85,170),(110,-142,181)),2,6,5⟩
/-- Rotation entry 5127 in the three-prime certificates modulo 17. -/
def o17_5127 : Panels.Entry := ⟨((187,34,-170),(34,238,85),(170,-85,170)),1,4,0⟩
/-- Rotation entry 5128 in the three-prime certificates modulo 17. -/
def o17_5128 : Panels.Entry := ⟨((155,-70,190),(-170,85,170),(-110,-230,5)),2,0,13⟩
/-- Rotation entry 5129 in the three-prime certificates modulo 17. -/
def o17_5129 : Panels.Entry := ⟨((187,34,170),(-50,250,5),(-166,-37,190)),2,4,6⟩
/-- Rotation entry 5130 in the three-prime certificates modulo 17. -/
def o17_5130 : Panels.Entry := ⟨((5,190,-170),(-250,37,34),(50,166,187)),4,6,4⟩
/-- Rotation entry 5131 in the three-prime certificates modulo 17. -/
def o17_5131 : Panels.Entry := ⟨((-135,120,180),(-180,-180,-15),(120,-135,180)),0,0,11⟩
/-- Rotation entry 5132 in the three-prime certificates modulo 17. -/
def o17_5132 : Panels.Entry := ⟨((-107,226,50),(-230,-110,5),(26,-43,250)),2,4,14⟩
/-- Rotation entry 5133 in the three-prime certificates modulo 17. -/
def o17_5133 : Panels.Entry := ⟨((181,-58,170),(-110,155,170),(-142,-194,85)),4,4,4⟩
/-- Rotation entry 5134 in the three-prime certificates modulo 17. -/
def o17_5134 : Panels.Entry := ⟨((155,110,170),(190,-5,-170),(-70,230,-85)),1,0,4⟩
/-- Rotation entry 5135 in the three-prime certificates modulo 17. -/
def o17_5135 : Panels.Entry := ⟨((15,180,180),(-36,180,-177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 5136 in the three-prime certificates modulo 17. -/
def o17_5136 : Panels.Entry := ⟨((-177,36,180),(-36,-252,15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 5137 in the three-prime certificates modulo 17. -/
def o17_5137 : Panels.Entry := ⟨((-149,170,118),(-190,-170,5),(82,-85,226)),3,2,3⟩
/-- Rotation entry 5138 in the three-prime certificates modulo 17. -/
def o17_5138 : Panels.Entry := ⟨((-85,142,194),(-170,110,-155),(-170,-181,58)),3,6,18⟩
/-- Rotation entry 5139 in the three-prime certificates modulo 17. -/
def o17_5139 : Panels.Entry := ⟨((135,120,180),(216,-63,-120),(-12,216,-135)),0,4,14⟩
/-- Rotation entry 5140 in the three-prime certificates modulo 17. -/
def o17_5140 : Panels.Entry := ⟨((-197,70,146),(-50,-245,50),(154,10,203)),2,3,10⟩
/-- Rotation entry 5141 in the three-prime certificates modulo 17. -/
def o17_5141 : Panels.Entry := ⟨((-15,-180,180),(-36,-177,-180),(252,-36,-15)),0,4,6⟩
/-- Rotation entry 5142 in the three-prime certificates modulo 17. -/
def o17_5142 : Panels.Entry := ⟨((153,0,-204),(0,255,0),(204,0,153)),0,3,0⟩
/-- Rotation entry 5143 in the three-prime certificates modulo 17. -/
def o17_5143 : Panels.Entry := ⟨((135,204,72),(-120,0,225),(180,-153,96)),0,5,2⟩
/-- Rotation entry 5144 in the three-prime certificates modulo 17. -/
def o17_5144 : Panels.Entry := ⟨((135,-12,-216),(-180,135,-120),(120,216,63)),0,5,5⟩
/-- Rotation entry 5145 in the three-prime certificates modulo 17. -/
def o17_5145 : Panels.Entry := ⟨((135,204,-72),(-120,0,-225),(-180,153,96)),0,6,3⟩
/-- Rotation entry 5146 in the three-prime certificates modulo 17. -/
def o17_5146 : Panels.Entry := ⟨((225,96,72),(-120,180,135),(0,-153,204)),0,6,15⟩
/-- Rotation entry 5147 in the three-prime certificates modulo 17. -/
def o17_5147 : Panels.Entry := ⟨((187,134,-110),(-34,187,170),(170,-110,155)),3,4,18⟩
/-- Rotation entry 5148 in the three-prime certificates modulo 17. -/
def o17_5148 : Panels.Entry := ⟨((245,-50,50),(-70,-146,197),(-10,-203,-154)),3,5,7⟩
/-- Rotation entry 5149 in the three-prime certificates modulo 17. -/
def o17_5149 : Panels.Entry := ⟨((245,70,-10),(-50,146,-203),(-50,197,154)),3,6,9⟩
/-- Rotation entry 5150 in the three-prime certificates modulo 17. -/
def o17_5150 : Panels.Entry := ⟨((85,-82,226),(-170,-190,-5),(170,-149,-118)),3,6,17⟩
/-- Rotation entry 5151 in the three-prime certificates modulo 17. -/
def o17_5151 : Panels.Entry := ⟨((-5,230,-110),(-190,70,155),(170,85,170)),3,0,8⟩
/-- Rotation entry 5152 in the three-prime certificates modulo 17. -/
def o17_5152 : Panels.Entry := ⟨((255,0,0),(0,0,255),(0,-255,0)),0,0,0⟩
/-- Rotation entry 5153 in the three-prime certificates modulo 17. -/
def o17_5153 : Panels.Entry := ⟨((153,-204,0),(-204,-153,0),(0,0,-255)),0,4,0⟩
/-- Rotation entry 5154 in the three-prime certificates modulo 17. -/
def o17_5154 : Panels.Entry := ⟨((-5,-250,50),(50,-50,-245),(250,5,50)),4,0,14⟩
/-- Rotation entry 5155 in the three-prime certificates modulo 17. -/
def o17_5155 : Panels.Entry := ⟨((135,-72,204),(-180,96,153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 5156 in the three-prime certificates modulo 17. -/
def o17_5156 : Panels.Entry := ⟨((-5,190,170),(-250,-37,34),(50,-166,187)),2,5,1⟩
/-- Rotation entry 5157 in the three-prime certificates modulo 17. -/
def o17_5157 : Panels.Entry := ⟨((37,-190,166),(-34,-170,-187),(250,5,-50)),3,2,13⟩
/-- Rotation entry 5158 in the three-prime certificates modulo 17. -/
def o17_5158 : Panels.Entry := ⟨((-5,-110,230),(190,-155,-70),(170,170,85)),2,0,8⟩
/-- Rotation entry 5159 in the three-prime certificates modulo 17. -/
def o17_5159 : Panels.Entry := ⟨((85,170,-170),(34,170,187),(238,-85,34)),3,2,0⟩
/-- Rotation entry 5160 in the three-prime certificates modulo 17. -/
def o17_5160 : Panels.Entry := ⟨((135,-204,-72),(180,153,-96),(120,0,225)),0,5,3⟩
/-- Rotation entry 5161 in the three-prime certificates modulo 17. -/
def o17_5161 : Panels.Entry := ⟨((-15,252,-36),(-180,15,180),(180,36,177)),0,6,16⟩
/-- Rotation entry 5162 in the three-prime certificates modulo 17. -/
def o17_5162 : Panels.Entry := ⟨((235,70,70),(98,-139,-190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 5163 in the three-prime certificates modulo 17. -/
def o17_5163 : Panels.Entry := ⟨((-5,110,230),(-250,43,-26),(-50,-226,107)),4,5,6⟩
/-- Rotation entry 5164 in the three-prime certificates modulo 17. -/
def o17_5164 : Panels.Entry := ⟨((155,-194,58),(170,85,-170),(110,142,181)),4,5,7⟩
/-- Rotation entry 5165 in the three-prime certificates modulo 17. -/
def o17_5165 : Panels.Entry := ⟨((225,-120,0),(120,225,0),(0,0,255)),0,0,4⟩
/-- Rotation entry 5166 in the three-prime certificates modulo 17. -/
def o17_5166 : Panels.Entry := ⟨((-85,-170,170),(34,-187,-170),(238,-34,85)),3,4,0⟩
/-- Rotation entry 5167 in the three-prime certificates modulo 17. -/
def o17_5167 : Panels.Entry := ⟨((245,50,50),(-70,146,197),(-10,203,-154)),1,6,5⟩
/-- Rotation entry 5168 in the three-prime certificates modulo 17. -/
def o17_5168 : Panels.Entry := ⟨((139,-202,70),(-190,-155,-70),(98,-14,-235)),3,4,5⟩
/-- Rotation entry 5169 in the three-prime certificates modulo 17. -/
def o17_5169 : Panels.Entry := ⟨((155,190,70),(-110,5,230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 5170 in the three-prime certificates modulo 17. -/
def o17_5170 : Panels.Entry := ⟨((155,-190,-70),(70,133,-206),(190,106,133)),1,5,16⟩
/-- Rotation entry 5171 in the three-prime certificates modulo 17. -/
def o17_5171 : Panels.Entry := ⟨((91,-230,62),(-238,-85,34),(-10,-70,-245)),2,3,16⟩
/-- Rotation entry 5172 in the three-prime certificates modulo 17. -/
def o17_5172 : Panels.Entry := ⟨((245,-34,-62),(-70,-85,-230),(10,238,-91)),2,5,2⟩
/-- Rotation entry 5173 in the three-prime certificates modulo 17. -/
def o17_5173 : Panels.Entry := ⟨((229,110,22),(-110,230,-5),(-22,-5,254)),3,2,12⟩
/-- Rotation entry 5174 in the three-prime certificates modulo 17. -/
def o17_5174 : Panels.Entry := ⟨((155,-170,110),(-194,-85,142),(-58,-170,-181)),3,3,3⟩
/-- Rotation entry 5175 in the three-prime certificates modulo 17. -/
def o17_5175 : Panels.Entry := ⟨((203,10,-154),(-50,245,-50),(146,70,197)),3,3,15⟩
/-- Rotation entry 5176 in the three-prime certificates modulo 17. -/
def o17_5176 : Panels.Entry := ⟨((-5,-226,118),(-170,-85,-170),(190,-82,-149)),3,6,12⟩
/-- Rotation entry 5177 in the three-prime certificates modulo 17. -/
def o17_5177 : Panels.Entry := ⟨((203,-146,-50),(-154,-197,-50),(-10,70,-245)),4,1,10⟩
/-- Rotation entry 5178 in the three-prime certificates modulo 17. -/
def o17_5178 : Panels.Entry := ⟨((245,10,70),(62,91,-230),(-34,238,85)),4,1,13⟩
/-- Rotation entry 5179 in the three-prime certificates modulo 17. -/
def o17_5179 : Panels.Entry := ⟨((107,-50,226),(-230,5,110),(-26,-250,-43)),4,2,15⟩
/-- Rotation entry 5180 in the three-prime certificates modulo 17. -/
def o17_5180 : Panels.Entry := ⟨((181,58,170),(-110,-155,170),(-142,194,85)),2,1,1⟩
/-- Rotation entry 5181 in the three-prime certificates modulo 17. -/
def o17_5181 : Panels.Entry := ⟨((85,-170,170),(82,-149,-190),(226,118,5)),2,1,9⟩
/-- Rotation entry 5182 in the three-prime certificates modulo 17. -/
def o17_5182 : Panels.Entry := ⟨((-5,-110,230),(-250,-43,-26),(-50,226,107)),2,6,8⟩
/-- Rotation entry 5183 in the three-prime certificates modulo 17. -/
def o17_5183 : Panels.Entry := ⟨((235,-70,70),(98,139,-190),(14,202,155)),3,1,6⟩
/-- Rotation entry 5184 in the three-prime certificates modulo 17. -/
def o17_5184 : Panels.Entry := ⟨((37,-250,-34),(166,50,-187),(190,5,170)),4,2,1⟩
/-- Rotation entry 5185 in the three-prime certificates modulo 17. -/
def o17_5185 : Panels.Entry := ⟨((187,-34,-170),(34,-238,85),(170,85,170)),3,1,0⟩
/-- Rotation entry 5186 in the three-prime certificates modulo 17. -/
def o17_5186 : Panels.Entry := ⟨((135,12,216),(180,135,-120),(-120,216,63)),0,5,8⟩
/-- Rotation entry 5187 in the three-prime certificates modulo 17. -/
def o17_5187 : Panels.Entry := ⟨((-5,118,226),(-190,149,-82),(-170,-170,85)),1,6,16⟩
/-- Rotation entry 5188 in the three-prime certificates modulo 17. -/
def o17_5188 : Panels.Entry := ⟨((245,10,-70),(50,154,197),(50,-203,146)),3,5,14⟩
/-- Rotation entry 5189 in the three-prime certificates modulo 17. -/
def o17_5189 : Panels.Entry := ⟨((85,-70,230),(34,245,62),(-238,10,91)),4,2,18⟩
/-- Rotation entry 5190 in the three-prime certificates modulo 17. -/
def o17_5190 : Panels.Entry := ⟨((197,146,-70),(50,50,245),(154,-203,10)),1,1,11⟩
/-- Rotation entry 5191 in the three-prime certificates modulo 17. -/
def o17_5191 : Panels.Entry := ⟨((187,-34,170),(110,-170,-155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 5192 in the three-prime certificates modulo 17. -/
def o17_5192 : Panels.Entry := ⟨((139,202,70),(-190,155,-70),(98,14,-235)),1,1,7⟩
/-- Rotation entry 5193 in the three-prime certificates modulo 17. -/
def o17_5193 : Panels.Entry := ⟨((-85,-238,34),(170,-85,-170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 5194 in the three-prime certificates modulo 17. -/
def o17_5194 : Panels.Entry := ⟨((-63,-120,216),(-216,135,12),(-120,-180,-135)),0,2,10⟩
/-- Rotation entry 5195 in the three-prime certificates modulo 17. -/
def o17_5195 : Panels.Entry := ⟨((-153,-180,96),(0,-120,-225),(204,-135,72)),0,2,18⟩
/-- Rotation entry 5196 in the three-prime certificates modulo 17. -/
def o17_5196 : Panels.Entry := ⟨((5,-110,230),(-22,229,110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 5197 in the three-prime certificates modulo 17. -/
def o17_5197 : Panels.Entry := ⟨((-5,-50,250),(50,245,50),(-250,50,5)),1,0,9⟩
/-- Rotation entry 5198 in the three-prime certificates modulo 17. -/
def o17_5198 : Panels.Entry := ⟨((197,-154,50),(-70,-10,245),(-146,-203,-50)),1,1,8⟩
/-- Rotation entry 5199 in the three-prime certificates modulo 17. -/
def o17_5199 : Panels.Entry := ⟨((187,-134,-110),(-34,-187,170),(170,110,155)),1,1,17⟩
/-- Rotation entry 5200 in the three-prime certificates modulo 17. -/
def o17_5200 : Panels.Entry := ⟨((155,58,-194),(110,181,142),(170,-170,85)),4,6,6⟩
/-- Rotation entry 5201 in the three-prime certificates modulo 17. -/
def o17_5201 : Panels.Entry := ⟨((85,-170,-170),(-170,85,-170),(170,170,-85)),1,0,0⟩
/-- Rotation entry 5202 in the three-prime certificates modulo 17. -/
def o17_5202 : Panels.Entry := ⟨((91,-10,238),(-62,245,34),(-230,-70,85)),3,2,4⟩
/-- Rotation entry 5203 in the three-prime certificates modulo 17. -/
def o17_5203 : Panels.Entry := ⟨((85,-238,34),(-170,-34,187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 5204 in the three-prime certificates modulo 17. -/
def o17_5204 : Panels.Entry := ⟨((-5,-190,170),(-230,-70,-85),(110,-155,-170)),4,0,4⟩
/-- Rotation entry 5205 in the three-prime certificates modulo 17. -/
def o17_5205 : Panels.Entry := ⟨((-85,-170,170),(-142,-110,-181),(194,-155,-58)),3,2,16⟩
/-- Rotation entry 5206 in the three-prime certificates modulo 17. -/
def o17_5206 : Panels.Entry := ⟨((15,-252,-36),(-180,15,-180),(180,36,-177)),0,5,15⟩
/-- Rotation entry 5207 in the three-prime certificates modulo 17. -/
def o17_5207 : Panels.Entry := ⟨((187,-134,110),(170,110,-155),(34,187,170)),2,1,18⟩
/-- Rotation entry 5208 in the three-prime certificates modulo 17. -/
def o17_5208 : Panels.Entry := ⟨((5,-230,110),(-254,5,22),(-22,-110,-229)),3,3,8⟩
/-- Rotation entry 5209 in the three-prime certificates modulo 17. -/
def o17_5209 : Panels.Entry := ⟨((-85,-34,238),(-170,187,-34),(-170,-170,-85)),2,5,0⟩
/-- Rotation entry 5210 in the three-prime certificates modulo 17. -/
def o17_5210 : Panels.Entry := ⟨((155,70,190),(170,85,-170),(-110,230,5)),4,0,11⟩
/-- Rotation entry 5211 in the three-prime certificates modulo 17. -/
def o17_5211 : Panels.Entry := ⟨((-153,-204,0),(96,-72,-225),(180,-135,120)),0,1,5⟩
/-- Rotation entry 5212 in the three-prime certificates modulo 17. -/
def o17_5212 : Panels.Entry := ⟨((-107,-226,50),(-230,110,5),(26,43,250)),4,1,12⟩
/-- Rotation entry 5213 in the three-prime certificates modulo 17. -/
def o17_5213 : Panels.Entry := ⟨((-135,180,120),(180,15,180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 5214 in the three-prime certificates modulo 17. -/
def o17_5214 : Panels.Entry := ⟨((-135,-120,180),(120,135,180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 5215 in the three-prime certificates modulo 17. -/
def o17_5215 : Panels.Entry := ⟨((-155,110,-170),(-70,-230,-85),(-190,-5,170)),3,0,1⟩
/-- Rotation entry 5216 in the three-prime certificates modulo 17. -/
def o17_5216 : Panels.Entry := ⟨((-235,70,-70),(70,-10,-245),(-70,-245,-10)),3,0,6⟩
/-- Rotation entry 5217 in the three-prime certificates modulo 17. -/
def o17_5217 : Panels.Entry := ⟨((-225,0,-120),(-72,-204,135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 5218 in the three-prime certificates modulo 17. -/
def o17_5218 : Panels.Entry := ⟨((-187,-170,34),(50,-5,250),(-166,190,37)),4,2,8⟩
/-- Rotation entry 5219 in the three-prime certificates modulo 17. -/
def o17_5219 : Panels.Entry := ⟨((-181,-170,58),(142,-85,194),(-110,170,155)),4,3,3⟩
/-- Rotation entry 5220 in the three-prime certificates modulo 17. -/
def o17_5220 : Panels.Entry := ⟨((-197,-70,146),(50,-245,-50),(154,-10,203)),4,3,16⟩
/-- Rotation entry 5221 in the three-prime certificates modulo 17. -/
def o17_5221 : Panels.Entry := ⟨((-37,166,190),(-34,187,-170),(-250,-50,-5)),4,4,16⟩
/-- Rotation entry 5222 in the three-prime certificates modulo 17. -/
def o17_5222 : Panels.Entry := ⟨((-155,170,110),(170,34,187),(110,187,-134)),4,5,2⟩
/-- Rotation entry 5223 in the three-prime certificates modulo 17. -/
def o17_5223 : Panels.Entry := ⟨((-85,34,238),(70,245,-10),(-230,62,-91)),4,6,5⟩
/-- Rotation entry 5224 in the three-prime certificates modulo 17. -/
def o17_5224 : Panels.Entry := ⟨((-85,230,-70),(-170,-110,-155),(-170,-5,190)),1,0,17⟩
/-- Rotation entry 5225 in the three-prime certificates modulo 17. -/
def o17_5225 : Panels.Entry := ⟨((5,50,250),(250,-50,5),(50,245,-50)),2,0,10⟩
/-- Rotation entry 5226 in the three-prime certificates modulo 17. -/
def o17_5226 : Panels.Entry := ⟨((-155,190,-70),(-170,-170,-85),(-110,-5,230)),2,0,15⟩
/-- Rotation entry 5227 in the three-prime certificates modulo 17. -/
def o17_5227 : Panels.Entry := ⟨((-153,0,204),(-96,-225,-72),(180,-120,135)),0,3,8⟩
/-- Rotation entry 5228 in the three-prime certificates modulo 17. -/
def o17_5228 : Panels.Entry := ⟨((-133,-190,106),(206,-70,133),(-70,155,190)),2,2,14⟩
/-- Rotation entry 5229 in the three-prime certificates modulo 17. -/
def o17_5229 : Panels.Entry := ⟨((5,230,-110),(-50,-107,-226),(-250,26,43)),2,5,5⟩
/-- Rotation entry 5230 in the three-prime certificates modulo 17. -/
def o17_5230 : Panels.Entry := ⟨((-133,70,206),(106,-190,133),(190,155,70)),3,2,5⟩
/-- Rotation entry 5231 in the three-prime certificates modulo 17. -/
def o17_5231 : Panels.Entry := ⟨((-187,34,170),(170,85,170),(-34,238,-85)),3,1,0⟩
/-- Rotation entry 5232 in the three-prime certificates modulo 17. -/
def o17_5232 : Panels.Entry := ⟨((-245,-50,-50),(-50,-5,250),(-50,250,-5)),1,0,5⟩
/-- Rotation entry 5233 in the three-prime certificates modulo 17. -/
def o17_5233 : Panels.Entry := ⟨((-187,170,-34),(110,155,170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 5234 in the three-prime certificates modulo 17. -/
def o17_5234 : Panels.Entry := ⟨((-255,0,0),(0,120,-225),(0,-225,-120)),0,0,17⟩
/-- Rotation entry 5235 in the three-prime certificates modulo 17. -/
def o17_5235 : Panels.Entry := ⟨((-225,72,-96),(120,135,-180),(0,-204,-153)),0,6,14⟩
/-- Rotation entry 5236 in the three-prime certificates modulo 17. -/
def o17_5236 : Panels.Entry := ⟨((85,-170,170),(170,170,85),(-170,85,170)),2,0,0⟩
/-- Rotation entry 5237 in the three-prime certificates modulo 17. -/
def o17_5237 : Panels.Entry := ⟨((15,-180,180),(252,-15,-36),(36,180,177)),0,3,7⟩
/-- Rotation entry 5238 in the three-prime certificates modulo 17. -/
def o17_5238 : Panels.Entry := ⟨((-245,70,10),(70,235,70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 5239 in the three-prime certificates modulo 17. -/
def o17_5239 : Panels.Entry := ⟨((-153,0,-204),(-96,-225,72),(-180,120,135)),0,2,7⟩
/-- Rotation entry 5240 in the three-prime certificates modulo 17. -/
def o17_5240 : Panels.Entry := ⟨((-135,-180,120),(12,135,216),(-216,120,-63)),0,2,15⟩
/-- Rotation entry 5241 in the three-prime certificates modulo 17. -/
def o17_5241 : Panels.Entry := ⟨((-177,-180,36),(36,15,252),(-180,180,15)),0,3,14⟩
/-- Rotation entry 5242 in the three-prime certificates modulo 17. -/
def o17_5242 : Panels.Entry := ⟨((-135,-180,-120),(-12,-135,216),(-216,120,63)),0,3,16⟩
/-- Rotation entry 5243 in the three-prime certificates modulo 17. -/
def o17_5243 : Panels.Entry := ⟨((-107,-26,-230),(50,-250,5),(-226,-43,110)),1,1,5⟩
/-- Rotation entry 5244 in the three-prime certificates modulo 17. -/
def o17_5244 : Panels.Entry := ⟨((-181,-170,-58),(110,-170,155),(-142,85,194)),3,2,2⟩
/-- Rotation entry 5245 in the three-prime certificates modulo 17. -/
def o17_5245 : Panels.Entry := ⟨((-149,-82,-190),(118,-226,5),(-170,-85,170)),4,1,7⟩
/-- Rotation entry 5246 in the three-prime certificates modulo 17. -/
def o17_5246 : Panels.Entry := ⟨((-225,-120,0),(0,0,-255),(120,-225,0)),0,0,1⟩
/-- Rotation entry 5247 in the three-prime certificates modulo 17. -/
def o17_5247 : Panels.Entry := ⟨((-155,190,70),(-110,-5,-230),(170,170,-85)),1,0,16⟩
/-- Rotation entry 5248 in the three-prime certificates modulo 17. -/
def o17_5248 : Panels.Entry := ⟨((-85,34,-238),(170,-170,-85),(-170,-187,34)),3,5,0⟩
/-- Rotation entry 5249 in the three-prime certificates modulo 17. -/
def o17_5249 : Panels.Entry := ⟨((-85,-170,-170),(34,-187,170),(-238,34,85)),4,4,0⟩
/-- Rotation entry 5250 in the three-prime certificates modulo 17. -/
def o17_5250 : Panels.Entry := ⟨((-135,-120,-180),(180,-180,-15),(-120,-135,180)),0,0,14⟩
/-- Rotation entry 5251 in the three-prime certificates modulo 17. -/
def o17_5251 : Panels.Entry := ⟨((-43,-250,26),(110,5,230),(-226,50,107)),1,2,16⟩
/-- Rotation entry 5252 in the three-prime certificates modulo 17. -/
def o17_5252 : Panels.Entry := ⟨((5,170,-190),(118,-170,-149),(-226,-85,-82)),1,3,2⟩
/-- Rotation entry 5253 in the three-prime certificates modulo 17. -/
def o17_5253 : Panels.Entry := ⟨((-5,-230,-110),(22,-110,229),(-254,-5,22)),1,3,6⟩
/-- Rotation entry 5254 in the three-prime certificates modulo 17. -/
def o17_5254 : Panels.Entry := ⟨((15,180,-180),(-180,-120,-135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 5255 in the three-prime certificates modulo 17. -/
def o17_5255 : Panels.Entry := ⟨((-155,58,194),(-170,-170,-85),(110,-181,142)),2,5,8⟩
/-- Rotation entry 5256 in the three-prime certificates modulo 17. -/
def o17_5256 : Panels.Entry := ⟨((-245,-70,-10),(-34,85,238),(-62,230,-91)),4,2,10⟩
/-- Rotation entry 5257 in the three-prime certificates modulo 17. -/
def o17_5257 : Panels.Entry := ⟨((-235,70,70),(-70,10,-245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 5258 in the three-prime certificates modulo 17. -/
def o17_5258 : Panels.Entry := ⟨((-135,180,-120),(204,153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 5259 in the three-prime certificates modulo 17. -/
def o17_5259 : Panels.Entry := ⟨((-139,98,-190),(202,-14,-155),(-70,-235,-70)),1,1,15⟩
/-- Rotation entry 5260 in the three-prime certificates modulo 17. -/
def o17_5260 : Panels.Entry := ⟨((-187,166,50),(34,-37,250),(170,190,5)),3,4,17⟩
/-- Rotation entry 5261 in the three-prime certificates modulo 17. -/
def o17_5261 : Panels.Entry := ⟨((-107,230,26),(-50,5,-250),(226,110,-43)),4,3,8⟩
/-- Rotation entry 5262 in the three-prime certificates modulo 17. -/
def o17_5262 : Panels.Entry := ⟨((-231,0,-108),(-108,0,231),(0,255,0)),0,2,3⟩
/-- Rotation entry 5263 in the three-prime certificates modulo 17. -/
def o17_5263 : Panels.Entry := ⟨((-15,180,-180),(180,-120,-135),(-180,-135,-120)),0,0,7⟩
/-- Rotation entry 5264 in the three-prime certificates modulo 17. -/
def o17_5264 : Panels.Entry := ⟨((-255,0,0),(0,153,204),(0,204,-153)),0,5,0⟩
/-- Rotation entry 5265 in the three-prime certificates modulo 17. -/
def o17_5265 : Panels.Entry := ⟨((-107,-50,226),(-26,250,43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 5266 in the three-prime certificates modulo 17. -/
def o17_5266 : Panels.Entry := ⟨((-225,0,120),(-96,153,-180),(-72,-204,-135)),0,4,3⟩
/-- Rotation entry 5267 in the three-prime certificates modulo 17. -/
def o17_5267 : Panels.Entry := ⟨((-225,-72,96),(0,-204,-153),(-120,135,-180)),0,6,11⟩
/-- Rotation entry 5268 in the three-prime certificates modulo 17. -/
def o17_5268 : Panels.Entry := ⟨((-245,-10,70),(10,245,70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 5269 in the three-prime certificates modulo 17. -/
def o17_5269 : Panels.Entry := ⟨((-245,50,50),(50,250,-5),(-50,5,-250)),4,0,8⟩
/-- Rotation entry 5270 in the three-prime certificates modulo 17. -/
def o17_5270 : Panels.Entry := ⟨((-177,-180,-36),(180,-180,15),(-36,-15,252)),0,2,13⟩
/-- Rotation entry 5271 in the three-prime certificates modulo 17. -/
def o17_5271 : Panels.Entry := ⟨((-225,120,0),(96,180,-153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 5272 in the three-prime certificates modulo 17. -/
def o17_5272 : Panels.Entry := ⟨((-153,-180,-96),(204,-135,-72),(0,-120,225)),0,3,17⟩
/-- Rotation entry 5273 in the three-prime certificates modulo 17. -/
def o17_5273 : Panels.Entry := ⟨((-153,-96,180),(0,225,120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 5274 in the three-prime certificates modulo 17. -/
def o17_5274 : Panels.Entry := ⟨((-181,110,-142),(170,170,-85),(58,-155,-194)),1,3,16⟩
/-- Rotation entry 5275 in the three-prime certificates modulo 17. -/
def o17_5275 : Panels.Entry := ⟨((-245,70,-10),(50,197,154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 5276 in the three-prime certificates modulo 17. -/
def o17_5276 : Panels.Entry := ⟨((-85,-142,-194),(170,-181,58),(-170,-110,155)),2,6,18⟩
/-- Rotation entry 5277 in the three-prime certificates modulo 17. -/
def o17_5277 : Panels.Entry := ⟨((-245,-70,10),(34,-85,238),(-62,230,91)),3,3,9⟩
/-- Rotation entry 5278 in the three-prime certificates modulo 17. -/
def o17_5278 : Panels.Entry := ⟨((-155,-70,190),(14,235,98),(-202,70,-139)),3,3,12⟩
/-- Rotation entry 5279 in the three-prime certificates modulo 17. -/
def o17_5279 : Panels.Entry := ⟨((-197,-154,-50),(146,-203,50),(-70,10,245)),3,4,6⟩
/-- Rotation entry 5280 in the three-prime certificates modulo 17. -/
def o17_5280 : Panels.Entry := ⟨((-155,170,-110),(170,34,-187),(-110,-187,-134)),3,6,3⟩
/-- Rotation entry 5281 in the three-prime certificates modulo 17. -/
def o17_5281 : Panels.Entry := ⟨((-155,-70,-190),(202,-70,-139),(-14,-235,98)),4,2,11⟩
/-- Rotation entry 5282 in the three-prime certificates modulo 17. -/
def o17_5282 : Panels.Entry := ⟨((-155,-170,-110),(70,85,-230),(190,-170,-5)),1,0,3⟩
/-- Rotation entry 5283 in the three-prime certificates modulo 17. -/
def o17_5283 : Panels.Entry := ⟨((-245,50,-50),(-50,5,250),(50,250,5)),3,0,7⟩
/-- Rotation entry 5284 in the three-prime certificates modulo 17. -/
def o17_5284 : Panels.Entry := ⟨((-85,-230,70),(170,-5,190),(-170,110,155)),4,0,17⟩
/-- Rotation entry 5285 in the three-prime certificates modulo 17. -/
def o17_5285 : Panels.Entry := ⟨((-255,0,0),(0,252,39),(0,39,-252)),0,6,18⟩
/-- Rotation entry 5286 in the three-prime certificates modulo 17. -/
def o17_5286 : Panels.Entry := ⟨((-187,50,166),(-34,-250,37),(-170,-5,-190)),2,3,18⟩
/-- Rotation entry 5287 in the three-prime certificates modulo 17. -/
def o17_5287 : Panels.Entry := ⟨((-155,-170,110),(170,-34,187),(110,-187,-134)),2,6,2⟩
/-- Rotation entry 5288 in the three-prime certificates modulo 17. -/
def o17_5288 : Panels.Entry := ⟨((-197,50,154),(70,245,10),(-146,50,-203)),3,2,6⟩
/-- Rotation entry 5289 in the three-prime certificates modulo 17. -/
def o17_5289 : Panels.Entry := ⟨((-245,62,34),(10,-91,238),(70,230,85)),3,6,1⟩
/-- Rotation entry 5290 in the three-prime certificates modulo 17. -/
def o17_5290 : Panels.Entry := ⟨((-149,-82,-190),(118,-226,5),(170,85,-170)),4,1,7⟩
/-- Rotation entry 5291 in the three-prime certificates modulo 17. -/
def o17_5291 : Panels.Entry := ⟨((-155,110,170),(110,-134,187),(-170,-187,-34)),4,6,1⟩
/-- Rotation entry 5292 in the three-prime certificates modulo 17. -/
def o17_5292 : Panels.Entry := ⟨((-187,-50,-166),(34,-250,37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 5293 in the three-prime certificates modulo 17. -/
def o17_5293 : Panels.Entry := ⟨((-5,-170,-190),(-110,-170,155),(-230,85,-70)),2,0,3⟩
/-- Rotation entry 5294 in the three-prime certificates modulo 17. -/
def o17_5294 : Panels.Entry := ⟨((-39,-252,0),(252,-39,0),(0,0,255)),0,1,1⟩
/-- Rotation entry 5295 in the three-prime certificates modulo 17. -/
def o17_5295 : Panels.Entry := ⟨((-85,170,-170),(238,85,-34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 5296 in the three-prime certificates modulo 17. -/
def o17_5296 : Panels.Entry := ⟨((-181,-58,170),(-142,194,-85),(-110,-155,-170)),1,1,1⟩
/-- Rotation entry 5297 in the three-prime certificates modulo 17. -/
def o17_5297 : Panels.Entry := ⟨((-181,58,170),(-142,-194,-85),(-110,155,-170)),3,4,4⟩
/-- Rotation entry 5298 in the three-prime certificates modulo 17. -/
def o17_5298 : Panels.Entry := ⟨((-5,-110,-230),(170,170,-85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 5299 in the three-prime certificates modulo 17. -/
def o17_5299 : Panels.Entry := ⟨((-245,10,-70),(-70,-70,235),(-10,245,70)),2,0,11⟩
/-- Rotation entry 5300 in the three-prime certificates modulo 17. -/
def o17_5300 : Panels.Entry := ⟨((155,-170,-110),(70,-85,230),(-190,-170,-5)),4,0,2⟩
/-- Rotation entry 5301 in the three-prime certificates modulo 17. -/
def o17_5301 : Panels.Entry := ⟨((-85,70,-230),(170,190,-5),(170,-155,-110)),4,0,18⟩
/-- Rotation entry 5302 in the three-prime certificates modulo 17. -/
def o17_5302 : Panels.Entry := ⟨((-235,-70,-70),(-14,-155,202),(-98,190,139)),1,3,8⟩
/-- Rotation entry 5303 in the three-prime certificates modulo 17. -/
def o17_5303 : Panels.Entry := ⟨((-5,-190,-170),(118,149,-170),(226,-82,85)),3,1,4⟩
/-- Rotation entry 5304 in the three-prime certificates modulo 17. -/
def o17_5304 : Panels.Entry := ⟨((-43,-26,-250),(226,107,-50),(110,-230,5)),3,4,12⟩
/-- Rotation entry 5305 in the three-prime certificates modulo 17. -/
def o17_5305 : Panels.Entry := ⟨((133,-190,-106),(-70,-155,190),(-206,-70,-133)),4,2,12⟩
/-- Rotation entry 5306 in the three-prime certificates modulo 17. -/
def o17_5306 : Panels.Entry := ⟨((-85,-170,170),(-230,110,-5),(-70,-155,-190)),3,0,11⟩
/-- Rotation entry 5307 in the three-prime certificates modulo 17. -/
def o17_5307 : Panels.Entry := ⟨((187,-170,-34),(-110,-155,170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 5308 in the three-prime certificates modulo 17. -/
def o17_5308 : Panels.Entry := ⟨((-155,-110,-170),(194,-142,-85),(-58,-181,170)),1,4,4⟩
/-- Rotation entry 5309 in the three-prime certificates modulo 17. -/
def o17_5309 : Panels.Entry := ⟨((-203,154,10),(146,197,-70),(-50,-50,-245)),1,4,11⟩
/-- Rotation entry 5310 in the three-prime certificates modulo 17. -/
def o17_5310 : Panels.Entry := ⟨((-197,146,70),(154,203,10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 5311 in the three-prime certificates modulo 17. -/
def o17_5311 : Panels.Entry := ⟨((-5,190,-170),(226,82,85),(118,-149,-170)),1,4,1⟩
/-- Rotation entry 5312 in the three-prime certificates modulo 17. -/
def o17_5312 : Panels.Entry := ⟨((155,-110,-170),(58,-181,170),(-194,-142,-85)),4,1,1⟩
/-- Rotation entry 5313 in the three-prime certificates modulo 17. -/
def o17_5313 : Panels.Entry := ⟨((-139,-190,98),(202,-155,-14),(70,70,235)),1,2,12⟩
/-- Rotation entry 5314 in the three-prime certificates modulo 17. -/
def o17_5314 : Panels.Entry := ⟨((-203,10,154),(-146,70,-197),(-50,-245,-50)),1,3,9⟩
/-- Rotation entry 5315 in the three-prime certificates modulo 17. -/
def o17_5315 : Panels.Entry := ⟨((-181,-110,142),(58,155,194),(170,-170,85)),4,2,9⟩
/-- Rotation entry 5316 in the three-prime certificates modulo 17. -/
def o17_5316 : Panels.Entry := ⟨((5,-190,170),(110,155,170),(-230,70,85)),1,0,1⟩
/-- Rotation entry 5317 in the three-prime certificates modulo 17. -/
def o17_5317 : Panels.Entry := ⟨((-187,50,166),(-170,-5,-190),(-34,-250,37)),2,3,18⟩
/-- Rotation entry 5318 in the three-prime certificates modulo 17. -/
def o17_5318 : Panels.Entry := ⟨((-85,-170,-170),(-230,110,5),(70,155,-190)),4,0,12⟩
/-- Rotation entry 5319 in the three-prime certificates modulo 17. -/
def o17_5319 : Panels.Entry := ⟨((-187,170,-34),(166,190,37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 5320 in the three-prime certificates modulo 17. -/
def o17_5320 : Panels.Entry := ⟨((-203,-146,-50),(-10,-70,245),(-154,197,50)),1,4,15⟩
/-- Rotation entry 5321 in the three-prime certificates modulo 17. -/
def o17_5321 : Panels.Entry := ⟨((-85,230,70),(238,91,-10),(-34,62,-245)),2,4,18⟩
/-- Rotation entry 5322 in the three-prime certificates modulo 17. -/
def o17_5322 : Panels.Entry := ⟨((-203,50,-146),(154,50,-197),(-10,-245,-70)),3,3,14⟩
/-- Rotation entry 5323 in the three-prime certificates modulo 17. -/
def o17_5323 : Panels.Entry := ⟨((-91,238,-10),(230,85,-70),(-62,-34,-245)),3,4,2⟩
/-- Rotation entry 5324 in the three-prime certificates modulo 17. -/
def o17_5324 : Panels.Entry := ⟨((-187,34,-170),(166,-37,-190),(-50,-250,5)),4,1,8⟩
/-- Rotation entry 5325 in the three-prime certificates modulo 17. -/
def o17_5325 : Panels.Entry := ⟨((-245,-10,-70),(70,-70,-235),(-10,-245,70)),4,0,13⟩
/-- Rotation entry 5326 in the three-prime certificates modulo 17. -/
def o17_5326 : Panels.Entry := ⟨((-187,134,110),(-34,-187,170),(170,110,155)),1,1,17⟩
/-- Rotation entry 5327 in the three-prime certificates modulo 17. -/
def o17_5327 : Panels.Entry := ⟨((-155,190,70),(-14,-98,235),(202,139,70)),1,4,16⟩
/-- Rotation entry 5328 in the three-prime certificates modulo 17. -/
def o17_5328 : Panels.Entry := ⟨((-181,110,142),(58,-155,194),(170,170,85)),2,2,15⟩
/-- Rotation entry 5329 in the three-prime certificates modulo 17. -/
def o17_5329 : Panels.Entry := ⟨((-187,-170,-34),(110,-155,170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 5330 in the three-prime certificates modulo 17. -/
def o17_5330 : Panels.Entry := ⟨((-187,-50,166),(-34,250,37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 5331 in the three-prime certificates modulo 17. -/
def o17_5331 : Panels.Entry := ⟨((133,190,-106),(-70,155,190),(-206,70,-133)),2,2,14⟩
/-- Rotation entry 5332 in the three-prime certificates modulo 17. -/
def o17_5332 : Panels.Entry := ⟨((-197,-70,-146),(154,-10,-203),(50,-245,50)),3,2,15⟩
/-- Rotation entry 5333 in the three-prime certificates modulo 17. -/
def o17_5333 : Panels.Entry := ⟨((-133,206,-70),(-190,-70,155),(106,133,190)),1,1,6⟩
/-- Rotation entry 5334 in the three-prime certificates modulo 17. -/
def o17_5334 : Panels.Entry := ⟨((-63,120,-216),(216,135,12),(120,-180,-135)),0,3,15⟩
/-- Rotation entry 5335 in the three-prime certificates modulo 17. -/
def o17_5335 : Panels.Entry := ⟨((63,216,-120),(120,-135,-180),(-216,-12,-135)),0,4,12⟩
/-- Rotation entry 5336 in the three-prime certificates modulo 17. -/
def o17_5336 : Panels.Entry := ⟨((-149,82,-190),(118,226,5),(170,-85,-170)),2,4,5⟩
/-- Rotation entry 5337 in the three-prime certificates modulo 17. -/
def o17_5337 : Panels.Entry := ⟨((85,230,-70),(238,-70,59),(34,-85,-238)),4,2,17⟩
/-- Rotation entry 5338 in the three-prime certificates modulo 17. -/
def o17_5338 : Panels.Entry := ⟨((85,-70,-230),(-34,-245,62),(-238,10,-91)),3,3,17⟩
/-- Rotation entry 5339 in the three-prime certificates modulo 17. -/
def o17_5339 : Panels.Entry := ⟨((-43,-110,-226),(-250,-5,50),(-26,230,-107)),3,3,13⟩
/-- Rotation entry 5340 in the three-prime certificates modulo 17. -/
def o17_5340 : Panels.Entry := ⟨((-155,-110,170),(110,134,187),(-170,187,-34)),2,5,4⟩
/-- Rotation entry 5341 in the three-prime certificates modulo 17. -/
def o17_5341 : Panels.Entry := ⟨((-91,62,230),(-10,245,-70),(-238,-34,-85)),1,1,12⟩
/-- Rotation entry 5342 in the three-prime certificates modulo 17. -/
def o17_5342 : Panels.Entry := ⟨((5,-250,-50),(170,-34,187),(-190,-37,166)),2,6,12⟩
/-- Rotation entry 5343 in the three-prime certificates modulo 17. -/
def o17_5343 : Panels.Entry := ⟨((-59,-238,70),(238,-34,85),(-70,85,230)),3,4,3⟩
/-- Rotation entry 5344 in the three-prime certificates modulo 17. -/
def o17_5344 : Panels.Entry := ⟨((-5,-250,-50),(190,-37,166),(-170,-34,187)),3,6,13⟩
/-- Rotation entry 5345 in the three-prime certificates modulo 17. -/
def o17_5345 : Panels.Entry := ⟨((-197,-154,50),(146,-203,-50),(70,-10,245)),4,4,5⟩
/-- Rotation entry 5346 in the three-prime certificates modulo 17. -/
def o17_5346 : Panels.Entry := ⟨((-5,-170,190),(230,-85,-70),(110,170,155)),1,0,2⟩
/-- Rotation entry 5347 in the three-prime certificates modulo 17. -/
def o17_5347 : Panels.Entry := ⟨((-245,10,70),(-70,-70,-235),(10,-245,70)),1,0,12⟩
/-- Rotation entry 5348 in the three-prime certificates modulo 17. -/
def o17_5348 : Panels.Entry := ⟨((5,-50,250),(250,50,5),(-50,245,50)),4,0,16⟩
/-- Rotation entry 5349 in the three-prime certificates modulo 17. -/
def o17_5349 : Panels.Entry := ⟨((-225,72,96),(0,204,-153),(-120,-135,-180)),0,5,13⟩
/-- Rotation entry 5350 in the three-prime certificates modulo 17. -/
def o17_5350 : Panels.Entry := ⟨((85,-34,238),(-70,238,59),(-230,-85,70)),3,5,2⟩
/-- Rotation entry 5351 in the three-prime certificates modulo 17. -/
def o17_5351 : Panels.Entry := ⟨((135,-180,120),(120,180,135),(-180,-15,180)),0,0,10⟩
/-- Rotation entry 5352 in the three-prime certificates modulo 17. -/
def o17_5352 : Panels.Entry := ⟨((-155,-190,70),(-110,5,-230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 5353 in the three-prime certificates modulo 17. -/
def o17_5353 : Panels.Entry := ⟨((-107,-230,26),(-50,-5,-250),(226,-110,-43)),2,3,6⟩
/-- Rotation entry 5354 in the three-prime certificates modulo 17. -/
def o17_5354 : Panels.Entry := ⟨((-155,-58,194),(-170,170,-85),(110,181,142)),4,6,6⟩
/-- Rotation entry 5355 in the three-prime certificates modulo 17. -/
def o17_5355 : Panels.Entry := ⟨((-85,170,170),(-238,-34,-85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 5356 in the three-prime certificates modulo 17. -/
def o17_5356 : Panels.Entry := ⟨((135,180,120),(120,-180,135),(180,-15,-180)),0,0,16⟩
/-- Rotation entry 5357 in the three-prime certificates modulo 17. -/
def o17_5357 : Panels.Entry := ⟨((153,204,0),(180,-135,-120),(-96,72,-225)),0,1,6⟩
/-- Rotation entry 5358 in the three-prime certificates modulo 17. -/
def o17_5358 : Panels.Entry := ⟨((135,180,-120),(-72,-96,-225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 5359 in the three-prime certificates modulo 17. -/
def o17_5359 : Panels.Entry := ⟨((-5,250,-50),(-230,-26,-107),(-110,43,226)),1,6,11⟩
/-- Rotation entry 5360 in the three-prime certificates modulo 17. -/
def o17_5360 : Panels.Entry := ⟨((149,170,118),(-82,-85,226),(190,-170,5)),2,3,2⟩
/-- Rotation entry 5361 in the three-prime certificates modulo 17. -/
def o17_5361 : Panels.Entry := ⟨((43,250,26),(110,5,-230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 5362 in the three-prime certificates modulo 17. -/
def o17_5362 : Panels.Entry := ⟨((245,50,-50),(70,-197,146),(10,154,203)),2,6,6⟩
/-- Rotation entry 5363 in the three-prime certificates modulo 17. -/
def o17_5363 : Panels.Entry := ⟨((-177,180,36),(36,-15,252),(180,180,-15)),0,3,12⟩
/-- Rotation entry 5364 in the three-prime certificates modulo 17. -/
def o17_5364 : Panels.Entry := ⟨((-153,180,-96),(-204,-135,72),(0,120,225)),0,3,18⟩
/-- Rotation entry 5365 in the three-prime certificates modulo 17. -/
def o17_5365 : Panels.Entry := ⟨((85,238,34),(230,-91,62),(70,10,-245)),1,5,8⟩
/-- Rotation entry 5366 in the three-prime certificates modulo 17. -/
def o17_5366 : Panels.Entry := ⟨((-59,238,-70),(-238,-34,85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 5367 in the three-prime certificates modulo 17. -/
def o17_5367 : Panels.Entry := ⟨((149,82,-190),(-170,-85,-170),(-118,226,5)),3,1,8⟩
/-- Rotation entry 5368 in the three-prime certificates modulo 17. -/
def o17_5368 : Panels.Entry := ⟨((133,206,70),(106,-133,190),(190,-70,-155)),3,4,8⟩
/-- Rotation entry 5369 in the three-prime certificates modulo 17. -/
def o17_5369 : Panels.Entry := ⟨((-135,120,-180),(-180,-180,15),(-120,135,180)),0,0,12⟩
/-- Rotation entry 5370 in the three-prime certificates modulo 17. -/
def o17_5370 : Panels.Entry := ⟨((-187,170,34),(-166,-190,37),(50,5,250)),2,2,6⟩
/-- Rotation entry 5371 in the three-prime certificates modulo 17. -/
def o17_5371 : Panels.Entry := ⟨((5,254,22),(230,5,-110),(-110,22,-229)),2,5,9⟩
/-- Rotation entry 5372 in the three-prime certificates modulo 17. -/
def o17_5372 : Panels.Entry := ⟨((-149,170,118),(-190,-170,5),(-82,85,-226)),3,2,3⟩
/-- Rotation entry 5373 in the three-prime certificates modulo 17. -/
def o17_5373 : Panels.Entry := ⟨((-85,-70,230),(-34,-238,-85),(238,-59,70)),1,4,18⟩
/-- Rotation entry 5374 in the three-prime certificates modulo 17. -/
def o17_5374 : Panels.Entry := ⟨((-225,96,-72),(-120,-180,135),(0,153,204)),0,5,9⟩
/-- Rotation entry 5375 in the three-prime certificates modulo 17. -/
def o17_5375 : Panels.Entry := ⟨((85,226,-82),(-170,118,149),(170,5,190)),2,5,18⟩
/-- Rotation entry 5376 in the three-prime certificates modulo 17. -/
def o17_5376 : Panels.Entry := ⟨((5,230,110),(170,-85,170),(190,70,-155)),1,0,6⟩
/-- Rotation entry 5377 in the three-prime certificates modulo 17. -/
def o17_5377 : Panels.Entry := ⟨((43,250,-26),(226,-50,-107),(110,5,230)),1,2,16⟩
/-- Rotation entry 5378 in the three-prime certificates modulo 17. -/
def o17_5378 : Panels.Entry := ⟨((5,254,-22),(230,5,110),(110,-22,-229)),1,6,10⟩
/-- Rotation entry 5379 in the three-prime certificates modulo 17. -/
def o17_5379 : Panels.Entry := ⟨((85,226,82),(170,5,-190),(-170,118,-149)),1,6,17⟩
/-- Rotation entry 5380 in the three-prime certificates modulo 17. -/
def o17_5380 : Panels.Entry := ⟨((5,110,-230),(50,-226,-107),(-250,-43,-26)),2,6,8⟩
/-- Rotation entry 5381 in the three-prime certificates modulo 17. -/
def o17_5381 : Panels.Entry := ⟨((-5,254,-22),(110,22,229),(230,-5,-110)),4,6,15⟩
/-- Rotation entry 5382 in the three-prime certificates modulo 17. -/
def o17_5382 : Panels.Entry := ⟨((85,170,-170),(-230,5,-110),(-70,190,155)),3,0,16⟩
/-- Rotation entry 5383 in the three-prime certificates modulo 17. -/
def o17_5383 : Panels.Entry := ⟨((149,118,-170),(-190,-5,-170),(-82,226,85)),4,4,1⟩
/-- Rotation entry 5384 in the three-prime certificates modulo 17. -/
def o17_5384 : Panels.Entry := ⟨((-91,238,10),(-230,-85,-70),(-62,-34,245)),4,4,3⟩
/-- Rotation entry 5385 in the three-prime certificates modulo 17. -/
def o17_5385 : Panels.Entry := ⟨((85,170,170),(170,-170,85),(170,85,-170)),4,0,0⟩
/-- Rotation entry 5386 in the three-prime certificates modulo 17. -/
def o17_5386 : Panels.Entry := ⟨((-135,216,12),(120,63,216),(180,120,-135)),0,6,5⟩
/-- Rotation entry 5387 in the three-prime certificates modulo 17. -/
def o17_5387 : Panels.Entry := ⟨((135,120,-180),(204,0,153),(72,-225,-96)),0,3,13⟩
/-- Rotation entry 5388 in the three-prime certificates modulo 17. -/
def o17_5388 : Panels.Entry := ⟨((39,252,0),(0,0,-255),(252,-39,0)),0,1,1⟩
/-- Rotation entry 5389 in the three-prime certificates modulo 17. -/
def o17_5389 : Panels.Entry := ⟨((155,110,-170),(190,-5,170),(70,-230,-85)),2,0,4⟩
/-- Rotation entry 5390 in the three-prime certificates modulo 17. -/
def o17_5390 : Panels.Entry := ⟨((181,142,-110),(170,-85,170),(58,-194,-155)),1,4,14⟩
/-- Rotation entry 5391 in the three-prime certificates modulo 17. -/
def o17_5391 : Panels.Entry := ⟨((-187,-34,-170),(-134,187,110),(110,170,-155)),2,4,3⟩
/-- Rotation entry 5392 in the three-prime certificates modulo 17. -/
def o17_5392 : Panels.Entry := ⟨((187,-34,-170),(-134,-187,-110),(-110,170,-155)),3,1,2⟩
/-- Rotation entry 5393 in the three-prime certificates modulo 17. -/
def o17_5393 : Panels.Entry := ⟨((-37,190,-166),(-250,-5,50),(-34,-170,-187)),3,2,13⟩
/-- Rotation entry 5394 in the three-prime certificates modulo 17. -/
def o17_5394 : Panels.Entry := ⟨((-133,-106,-190),(-70,-190,155),(-206,133,70)),1,4,10⟩
/-- Rotation entry 5395 in the three-prime certificates modulo 17. -/
def o17_5395 : Panels.Entry := ⟨((155,-70,-190),(-110,-230,-5),(-170,85,-170)),1,0,14⟩
/-- Rotation entry 5396 in the three-prime certificates modulo 17. -/
def o17_5396 : Panels.Entry := ⟨((-85,170,-170),(194,-58,-155),(-142,-181,-110)),2,1,14⟩
/-- Rotation entry 5397 in the three-prime certificates modulo 17. -/
def o17_5397 : Panels.Entry := ⟨((-5,250,50),(250,-5,50),(50,50,-245)),2,0,12⟩
/-- Rotation entry 5398 in the three-prime certificates modulo 17. -/
def o17_5398 : Panels.Entry := ⟨((15,252,-36),(180,-36,-177),(-180,-15,-180)),0,6,9⟩
/-- Rotation entry 5399 in the three-prime certificates modulo 17. -/
def o17_5399 : Panels.Entry := ⟨((-107,226,-50),(26,-43,-250),(230,110,5)),1,4,13⟩
/-- Rotation entry 5400 in the three-prime certificates modulo 17. -/
def o17_5400 : Panels.Entry := ⟨((-37,250,-34),(190,5,-170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 5401 in the three-prime certificates modulo 17. -/
def o17_5401 : Panels.Entry := ⟨((225,120,0),(-72,135,-204),(-96,180,153)),0,3,1⟩
/-- Rotation entry 5402 in the three-prime certificates modulo 17. -/
def o17_5402 : Panels.Entry := ⟨((155,190,-70),(-190,106,-133),(-70,133,206)),3,6,10⟩
/-- Rotation entry 5403 in the three-prime certificates modulo 17. -/
def o17_5403 : Panels.Entry := ⟨((85,238,-34),(-230,91,62),(70,10,245)),2,6,7⟩
/-- Rotation entry 5404 in the three-prime certificates modulo 17. -/
def o17_5404 : Panels.Entry := ⟨((-187,-34,170),(-110,-170,-155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 5405 in the three-prime certificates modulo 17. -/
def o17_5405 : Panels.Entry := ⟨((235,70,70),(-14,202,-155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 5406 in the three-prime certificates modulo 17. -/
def o17_5406 : Panels.Entry := ⟨((-85,170,-170),(-70,-190,-155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 5407 in the three-prime certificates modulo 17. -/
def o17_5407 : Panels.Entry := ⟨((155,170,110),(-58,170,-181),(-194,85,142)),1,3,3⟩
/-- Rotation entry 5408 in the three-prime certificates modulo 17. -/
def o17_5408 : Panels.Entry := ⟨((5,230,-110),(-254,-5,-22),(22,-110,-229)),2,2,5⟩
/-- Rotation entry 5409 in the three-prime certificates modulo 17. -/
def o17_5409 : Panels.Entry := ⟨((-85,-194,-142),(170,58,-181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 5410 in the three-prime certificates modulo 17. -/
def o17_5410 : Panels.Entry := ⟨((-43,-110,226),(-250,-5,-50),(26,-230,-107)),4,2,14⟩
/-- Rotation entry 5411 in the three-prime certificates modulo 17. -/
def o17_5411 : Panels.Entry := ⟨((197,-146,70),(154,203,-10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 5412 in the three-prime certificates modulo 17. -/
def o17_5412 : Panels.Entry := ⟨((245,-50,-50),(70,197,146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 5413 in the three-prime certificates modulo 17. -/
def o17_5413 : Panels.Entry := ⟨((153,-96,-180),(204,72,135),(0,-225,120)),0,1,18⟩
/-- Rotation entry 5414 in the three-prime certificates modulo 17. -/
def o17_5414 : Panels.Entry := ⟨((-139,-202,-70),(-190,155,-70),(98,14,-235)),1,1,7⟩
/-- Rotation entry 5415 in the three-prime certificates modulo 17. -/
def o17_5415 : Panels.Entry := ⟨((149,-82,-190),(-170,85,-170),(-118,-226,5)),1,4,6⟩
/-- Rotation entry 5416 in the three-prime certificates modulo 17. -/
def o17_5416 : Panels.Entry := ⟨((203,-146,50),(-10,70,245),(-154,-197,50)),3,1,9⟩
/-- Rotation entry 5417 in the three-prime certificates modulo 17. -/
def o17_5417 : Panels.Entry := ⟨((5,-170,-190),(118,170,-149),(226,-85,82)),3,3,2⟩
/-- Rotation entry 5418 in the three-prime certificates modulo 17. -/
def o17_5418 : Panels.Entry := ⟨((-59,-238,-70),(-238,34,85),(-70,85,-230)),4,4,2⟩
/-- Rotation entry 5419 in the three-prime certificates modulo 17. -/
def o17_5419 : Panels.Entry := ⟨((59,-238,-70),(238,34,85),(-70,-85,230)),1,1,3⟩
/-- Rotation entry 5420 in the three-prime certificates modulo 17. -/
def o17_5420 : Panels.Entry := ⟨((-197,-50,154),(-146,-50,-203),(70,-245,10)),1,2,8⟩
/-- Rotation entry 5421 in the three-prime certificates modulo 17. -/
def o17_5421 : Panels.Entry := ⟨((85,34,238),(70,238,-59),(-230,85,70)),1,6,2⟩
/-- Rotation entry 5422 in the three-prime certificates modulo 17. -/
def o17_5422 : Panels.Entry := ⟨((5,-254,22),(230,-5,-110),(-110,-22,-229)),4,6,15⟩
/-- Rotation entry 5423 in the three-prime certificates modulo 17. -/
def o17_5423 : Panels.Entry := ⟨((85,-226,-82),(-170,-118,149),(170,-5,190)),4,6,17⟩
/-- Rotation entry 5424 in the three-prime certificates modulo 17. -/
def o17_5424 : Panels.Entry := ⟨((85,-170,-170),(226,118,-5),(82,-149,190)),1,1,10⟩
/-- Rotation entry 5425 in the three-prime certificates modulo 17. -/
def o17_5425 : Panels.Entry := ⟨((5,-250,50),(190,37,166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 5426 in the three-prime certificates modulo 17. -/
def o17_5426 : Panels.Entry := ⟨((43,-250,-26),(226,50,-107),(110,-5,230)),3,2,10⟩
/-- Rotation entry 5427 in the three-prime certificates modulo 17. -/
def o17_5427 : Panels.Entry := ⟨((-15,-252,-36),(180,15,-180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 5428 in the three-prime certificates modulo 17. -/
def o17_5428 : Panels.Entry := ⟨((-187,-110,-134),(-170,155,110),(34,170,-187)),4,3,18⟩
/-- Rotation entry 5429 in the three-prime certificates modulo 17. -/
def o17_5429 : Panels.Entry := ⟨((85,-238,-34),(70,59,-238),(230,70,85)),4,5,4⟩
/-- Rotation entry 5430 in the three-prime certificates modulo 17. -/
def o17_5430 : Panels.Entry := ⟨((85,-82,-226),(170,-149,118),(-170,-190,5)),4,5,18⟩
/-- Rotation entry 5431 in the three-prime certificates modulo 17. -/
def o17_5431 : Panels.Entry := ⟨((5,-110,-230),(-170,170,-85),(190,155,-70)),4,0,6⟩
/-- Rotation entry 5432 in the three-prime certificates modulo 17. -/
def o17_5432 : Panels.Entry := ⟨((-245,-50,50),(-10,203,154),(-70,146,-197)),2,5,6⟩
/-- Rotation entry 5433 in the three-prime certificates modulo 17. -/
def o17_5433 : Panels.Entry := ⟨((-5,50,-250),(230,-107,-26),(-110,-226,-43)),4,5,16⟩
/-- Rotation entry 5434 in the three-prime certificates modulo 17. -/
def o17_5434 : Panels.Entry := ⟨((39,-252,0),(0,0,-255),(252,39,0)),0,4,4⟩
/-- Rotation entry 5435 in the three-prime certificates modulo 17. -/
def o17_5435 : Panels.Entry := ⟨((15,-180,-180),(-36,177,-180),(252,36,-15)),0,1,8⟩
/-- Rotation entry 5436 in the three-prime certificates modulo 17. -/
def o17_5436 : Panels.Entry := ⟨((-37,-190,-166),(-250,5,50),(-34,170,-187)),1,2,11⟩
/-- Rotation entry 5437 in the three-prime certificates modulo 17. -/
def o17_5437 : Panels.Entry := ⟨((187,34,-170),(-134,187,-110),(-110,-170,-155)),1,4,2⟩
/-- Rotation entry 5438 in the three-prime certificates modulo 17. -/
def o17_5438 : Panels.Entry := ⟨((107,26,-230),(226,43,110),(50,-250,-5)),2,1,6⟩
/-- Rotation entry 5439 in the three-prime certificates modulo 17. -/
def o17_5439 : Panels.Entry := ⟨((139,-98,-190),(70,235,-70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 5440 in the three-prime certificates modulo 17. -/
def o17_5440 : Panels.Entry := ⟨((187,-170,34),(-170,-170,85),(-34,-85,-238)),1,3,0⟩
/-- Rotation entry 5441 in the three-prime certificates modulo 17. -/
def o17_5441 : Panels.Entry := ⟨((149,-118,-170),(-82,-226,85),(-190,5,-170)),2,1,4⟩
/-- Rotation entry 5442 in the three-prime certificates modulo 17. -/
def o17_5442 : Panels.Entry := ⟨((-155,70,-190),(-70,206,133),(190,133,-106)),2,5,13⟩
/-- Rotation entry 5443 in the three-prime certificates modulo 17. -/
def o17_5443 : Panels.Entry := ⟨((-85,-230,-70),(-238,91,-10),(34,62,-245)),3,1,18⟩
/-- Rotation entry 5444 in the three-prime certificates modulo 17. -/
def o17_5444 : Panels.Entry := ⟨((149,-190,-82),(118,-5,226),(-170,-170,85)),1,3,7⟩
/-- Rotation entry 5445 in the three-prime certificates modulo 17. -/
def o17_5445 : Panels.Entry := ⟨((-107,-226,-50),(26,43,-250),(230,-110,5)),3,1,11⟩
/-- Rotation entry 5446 in the three-prime certificates modulo 17. -/
def o17_5446 : Panels.Entry := ⟨((133,-190,106),(70,155,190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 5447 in the three-prime certificates modulo 17. -/
def o17_5447 : Panels.Entry := ⟨((5,-230,-110),(-254,5,-22),(22,110,-229)),4,2,7⟩
/-- Rotation entry 5448 in the three-prime certificates modulo 17. -/
def o17_5448 : Panels.Entry := ⟨((-181,142,110),(-58,-194,155),(170,85,170)),3,1,12⟩
/-- Rotation entry 5449 in the three-prime certificates modulo 17. -/
def o17_5449 : Panels.Entry := ⟨((-5,254,22),(-110,-22,229),(230,-5,110)),3,5,16⟩
/-- Rotation entry 5450 in the three-prime certificates modulo 17. -/
def o17_5450 : Panels.Entry := ⟨((5,110,230),(22,229,-110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 5451 in the three-prime certificates modulo 17. -/
def o17_5451 : Panels.Entry := ⟨((-43,-226,110),(250,-50,-5),(26,107,230)),1,4,9⟩
/-- Rotation entry 5452 in the three-prime certificates modulo 17. -/
def o17_5452 : Panels.Entry := ⟨((85,-226,82),(170,-5,-190),(170,118,149)),3,5,18⟩
/-- Rotation entry 5453 in the three-prime certificates modulo 17. -/
def o17_5453 : Panels.Entry := ⟨((235,-70,-70),(-14,155,-202),(98,190,139)),4,2,5⟩
/-- Rotation entry 5454 in the three-prime certificates modulo 17. -/
def o17_5454 : Panels.Entry := ⟨((-181,-142,110),(-58,194,155),(170,-85,170)),1,4,14⟩
/-- Rotation entry 5455 in the three-prime certificates modulo 17. -/
def o17_5455 : Panels.Entry := ⟨((-155,14,202),(-190,-98,-139),(70,-235,70)),3,5,9⟩
/-- Rotation entry 5456 in the three-prime certificates modulo 17. -/
def o17_5456 : Panels.Entry := ⟨((-135,-72,204),(-120,225,0),(-180,-96,-153)),0,5,1⟩
/-- Rotation entry 5457 in the three-prime certificates modulo 17. -/
def o17_5457 : Panels.Entry := ⟨((5,-170,190),(-250,34,37),(-50,-187,-166)),4,5,3⟩
/-- Rotation entry 5458 in the three-prime certificates modulo 17. -/
def o17_5458 : Panels.Entry := ⟨((85,-170,170),(-226,5,118),(-82,-190,-149)),2,3,14⟩
/-- Rotation entry 5459 in the three-prime certificates modulo 17. -/
def o17_5459 : Panels.Entry := ⟨((-235,-98,-14),(70,-139,-202),(70,-190,155)),4,5,15⟩
/-- Rotation entry 5460 in the three-prime certificates modulo 17. -/
def o17_5460 : Panels.Entry := ⟨((5,170,190),(50,-187,166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 5461 in the three-prime certificates modulo 17. -/
def o17_5461 : Panels.Entry := ⟨((-235,98,-14),(-70,-139,202),(70,190,155)),2,6,9⟩
/-- Rotation entry 5462 in the three-prime certificates modulo 17. -/
def o17_5462 : Panels.Entry := ⟨((-85,-238,-34),(230,-70,-85),(70,-59,238)),1,5,1⟩
/-- Rotation entry 5463 in the three-prime certificates modulo 17. -/
def o17_5463 : Panels.Entry := ⟨((-5,50,250),(110,226,-43),(-230,107,-26)),3,6,15⟩
/-- Rotation entry 5464 in the three-prime certificates modulo 17. -/
def o17_5464 : Panels.Entry := ⟨((-139,70,202),(-190,70,-155),(-98,-235,14)),4,3,7⟩
/-- Rotation entry 5465 in the three-prime certificates modulo 17. -/
def o17_5465 : Panels.Entry := ⟨((-155,110,170),(-110,134,-187),(-170,-187,-34)),4,6,1⟩
/-- Rotation entry 5466 in the three-prime certificates modulo 17. -/
def o17_5466 : Panels.Entry := ⟨((-149,-170,118),(-190,170,5),(-82,-85,-226)),1,2,3⟩
/-- Rotation entry 5467 in the three-prime certificates modulo 17. -/
def o17_5467 : Panels.Entry := ⟨((-85,-70,-230),(-170,190,5),(170,155,-110)),2,0,17⟩
/-- Rotation entry 5468 in the three-prime certificates modulo 17. -/
def o17_5468 : Panels.Entry := ⟨((181,-58,-170),(-142,-194,-85),(-110,155,-170)),3,4,4⟩
/-- Rotation entry 5469 in the three-prime certificates modulo 17. -/
def o17_5469 : Panels.Entry := ⟨((85,170,-170),(-142,181,110),(194,58,155)),3,4,11⟩
/-- Rotation entry 5470 in the three-prime certificates modulo 17. -/
def o17_5470 : Panels.Entry := ⟨((-43,-26,-250),(-226,-107,50),(110,-230,5)),3,4,12⟩
/-- Rotation entry 5471 in the three-prime certificates modulo 17. -/
def o17_5471 : Panels.Entry := ⟨((5,-50,-250),(-170,-187,34),(-190,166,-37)),3,5,15⟩
/-- Rotation entry 5472 in the three-prime certificates modulo 17. -/
def o17_5472 : Panels.Entry := ⟨((-153,204,0),(180,135,120),(96,72,-225)),0,4,7⟩
/-- Rotation entry 5473 in the three-prime certificates modulo 17. -/
def o17_5473 : Panels.Entry := ⟨((-85,194,-142),(-170,58,181),(170,155,110)),1,6,18⟩
/-- Rotation entry 5474 in the three-prime certificates modulo 17. -/
def o17_5474 : Panels.Entry := ⟨((-5,-50,-250),(170,-187,34),(-190,-166,37)),2,5,10⟩
/-- Rotation entry 5475 in the three-prime certificates modulo 17. -/
def o17_5475 : Panels.Entry := ⟨((-155,202,14),(190,139,98),(70,70,-235)),2,6,11⟩
/-- Rotation entry 5476 in the three-prime certificates modulo 17. -/
def o17_5476 : Panels.Entry := ⟨((85,70,-230),(-170,-155,-110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 5477 in the three-prime certificates modulo 17. -/
def o17_5477 : Panels.Entry := ⟨((-107,226,-50),(-230,-110,-5),(-26,43,250)),1,4,13⟩
/-- Rotation entry 5478 in the three-prime certificates modulo 17. -/
def o17_5478 : Panels.Entry := ⟨((5,-190,-170),(-230,70,-85),(110,155,-170)),2,0,1⟩
/-- Rotation entry 5479 in the three-prime certificates modulo 17. -/
def o17_5479 : Panels.Entry := ⟨((85,-170,-170),(-82,-190,149),(-226,5,-118)),1,2,13⟩
/-- Rotation entry 5480 in the three-prime certificates modulo 17. -/
def o17_5480 : Panels.Entry := ⟨((-85,-34,-238),(-70,245,-10),(230,62,-91)),1,6,8⟩
/-- Rotation entry 5481 in the three-prime certificates modulo 17. -/
def o17_5481 : Panels.Entry := ⟨((5,50,-250),(-170,187,34),(-190,-166,-37)),1,6,9⟩
/-- Rotation entry 5482 in the three-prime certificates modulo 17. -/
def o17_5482 : Panels.Entry := ⟨((-139,-98,-190),(-70,235,-70),(202,14,-155)),3,4,9⟩
/-- Rotation entry 5483 in the three-prime certificates modulo 17. -/
def o17_5483 : Panels.Entry := ⟨((-15,-180,-180),(-36,-177,180),(-252,36,-15)),0,4,5⟩
/-- Rotation entry 5484 in the three-prime certificates modulo 17. -/
def o17_5484 : Panels.Entry := ⟨((-155,-190,-70),(-190,106,133),(-70,133,-206)),4,5,9⟩
/-- Rotation entry 5485 in the three-prime certificates modulo 17. -/
def o17_5485 : Panels.Entry := ⟨((-5,110,-230),(-50,-226,-107),(-250,43,26)),3,6,5⟩
/-- Rotation entry 5486 in the three-prime certificates modulo 17. -/
def o17_5486 : Panels.Entry := ⟨((155,194,-58),(110,-142,-181),(-170,85,-170)),1,5,6⟩
/-- Rotation entry 5487 in the three-prime certificates modulo 17. -/
def o17_5487 : Panels.Entry := ⟨((-85,238,-34),(230,70,-85),(-70,-59,-238)),3,6,4⟩
/-- Rotation entry 5488 in the three-prime certificates modulo 17. -/
def o17_5488 : Panels.Entry := ⟨((225,0,-120),(72,-204,135),(-96,-153,-180)),0,1,3⟩
/-- Rotation entry 5489 in the three-prime certificates modulo 17. -/
def o17_5489 : Panels.Entry := ⟨((181,58,-170),(-142,194,-85),(-110,-155,-170)),1,1,1⟩
/-- Rotation entry 5490 in the three-prime certificates modulo 17. -/
def o17_5490 : Panels.Entry := ⟨((-43,26,-250),(-226,107,50),(110,230,5)),1,1,14⟩
/-- Rotation entry 5491 in the three-prime certificates modulo 17. -/
def o17_5491 : Panels.Entry := ⟨((5,-22,-254),(-110,229,-22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 5492 in the three-prime certificates modulo 17. -/
def o17_5492 : Panels.Entry := ⟨((85,-34,-238),(-70,238,-59),(230,85,70)),4,6,3⟩
/-- Rotation entry 5493 in the three-prime certificates modulo 17. -/
def o17_5493 : Panels.Entry := ⟨((-85,-194,-142),(-170,-58,181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 5494 in the three-prime certificates modulo 17. -/
def o17_5494 : Panels.Entry := ⟨((133,-106,-190),(-70,190,-155),(206,133,70)),4,1,15⟩
/-- Rotation entry 5495 in the three-prime certificates modulo 17. -/
def o17_5495 : Panels.Entry := ⟨((-37,-34,-250),(-166,-187,50),(190,-170,-5)),1,4,3⟩
/-- Rotation entry 5496 in the three-prime certificates modulo 17. -/
def o17_5496 : Panels.Entry := ⟨((5,50,-250),(190,166,37),(170,-187,-34)),1,6,9⟩
/-- Rotation entry 5497 in the three-prime certificates modulo 17. -/
def o17_5497 : Panels.Entry := ⟨((37,34,-250),(190,-170,5),(166,187,50)),2,4,2⟩
/-- Rotation entry 5498 in the three-prime certificates modulo 17. -/
def o17_5498 : Panels.Entry := ⟨((85,34,-238),(230,-85,70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 5499 in the three-prime certificates modulo 17. -/
def o17_5499 : Panels.Entry := ⟨((5,-22,-254),(110,-229,22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 5500 in the three-prime certificates modulo 17. -/
def o17_5500 : Panels.Entry := ⟨((85,82,-226),(170,149,118),(170,-190,-5)),2,6,17⟩
/-- Rotation entry 5501 in the three-prime certificates modulo 17. -/
def o17_5501 : Panels.Entry := ⟨((85,-34,-238),(230,85,70),(-70,238,-59)),4,6,3⟩
/-- Rotation entry 5502 in the three-prime certificates modulo 17. -/
def o17_5502 : Panels.Entry := ⟨((229,22,-110),(22,-254,-5),(-110,-5,-230)),1,1,16⟩
/-- Rotation entry 5503 in the three-prime certificates modulo 17. -/
def o17_5503 : Panels.Entry := ⟨((187,166,-50),(170,-190,5),(-34,-37,-250)),1,1,18⟩
/-- Rotation entry 5504 in the three-prime certificates modulo 17. -/
def o17_5504 : Panels.Entry := ⟨((37,-34,-250),(190,170,5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 5505 in the three-prime certificates modulo 17. -/
def o17_5505 : Panels.Entry := ⟨((135,-120,-180),(-216,-63,-120),(12,216,-135)),0,1,11⟩
/-- Rotation entry 5506 in the three-prime certificates modulo 17. -/
def o17_5506 : Panels.Entry := ⟨((-37,34,-250),(-166,187,50),(190,170,-5)),3,1,3⟩
/-- Rotation entry 5507 in the three-prime certificates modulo 17. -/
def o17_5507 : Panels.Entry := ⟨((85,-194,-142),(-170,-155,110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 5508 in the three-prime certificates modulo 17. -/
def o17_5508 : Panels.Entry := ⟨((5,22,-254),(110,229,22),(230,-110,-5)),4,5,12⟩
/-- Rotation entry 5509 in the three-prime certificates modulo 17. -/
def o17_5509 : Panels.Entry := ⟨((135,-180,-120),(72,-96,225),(-204,-153,0)),0,4,9⟩
/-- Rotation entry 5510 in the three-prime certificates modulo 17. -/
def o17_5510 : Panels.Entry := ⟨((-155,-58,-194),(110,181,-142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 5511 in the three-prime certificates modulo 17. -/
def o17_5511 : Panels.Entry := ⟨((187,170,-34),(-170,170,-85),(34,-85,-238)),4,2,0⟩
/-- Rotation entry 5512 in the three-prime certificates modulo 17. -/
def o17_5512 : Panels.Entry := ⟨((225,0,120),(0,-255,0),(-120,0,225)),0,0,2⟩
/-- Rotation entry 5513 in the three-prime certificates modulo 17. -/
def o17_5513 : Panels.Entry := ⟨((255,0,0),(0,-225,-120),(0,-120,225)),0,0,17⟩
/-- Rotation entry 5514 in the three-prime certificates modulo 17. -/
def o17_5514 : Panels.Entry := ⟨((245,50,-50),(-50,-5,-250),(50,-250,-5)),2,0,6⟩
/-- Rotation entry 5515 in the three-prime certificates modulo 17. -/
def o17_5515 : Panels.Entry := ⟨((5,250,50),(-50,50,-245),(250,5,-50)),3,0,13⟩
/-- Rotation entry 5516 in the three-prime certificates modulo 17. -/
def o17_5516 : Panels.Entry := ⟨((245,10,-70),(-70,70,-235),(-10,-245,-70)),3,0,14⟩
/-- Rotation entry 5517 in the three-prime certificates modulo 17. -/
def o17_5517 : Panels.Entry := ⟨((235,-70,-70),(-70,-245,10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 5518 in the three-prime certificates modulo 17. -/
def o17_5518 : Panels.Entry := ⟨((245,70,10),(-10,70,-245),(70,-235,-70)),4,0,10⟩
/-- Rotation entry 5519 in the three-prime certificates modulo 17. -/
def o17_5519 : Panels.Entry := ⟨((133,106,190),(-206,133,70),(70,190,-155)),1,4,10⟩
/-- Rotation entry 5520 in the three-prime certificates modulo 17. -/
def o17_5520 : Panels.Entry := ⟨((-5,-50,250),(-170,187,34),(190,166,37)),1,6,9⟩
/-- Rotation entry 5521 in the three-prime certificates modulo 17. -/
def o17_5521 : Panels.Entry := ⟨((149,-190,82),(-118,5,226),(170,170,85)),2,2,8⟩
/-- Rotation entry 5522 in the three-prime certificates modulo 17. -/
def o17_5522 : Panels.Entry := ⟨((197,50,154),(-146,-50,203),(-70,245,10)),2,3,7⟩
/-- Rotation entry 5523 in the three-prime certificates modulo 17. -/
def o17_5523 : Panels.Entry := ⟨((85,238,-34),(-70,-10,-245),(230,-91,-62)),2,6,7⟩
/-- Rotation entry 5524 in the three-prime certificates modulo 17. -/
def o17_5524 : Panels.Entry := ⟨((85,142,194),(-170,-110,155),(170,-181,58)),2,6,18⟩
/-- Rotation entry 5525 in the three-prime certificates modulo 17. -/
def o17_5525 : Panels.Entry := ⟨((107,226,50),(26,43,-250),(230,-110,5)),3,1,11⟩
/-- Rotation entry 5526 in the three-prime certificates modulo 17. -/
def o17_5526 : Panels.Entry := ⟨((91,230,-62),(10,-70,-245),(238,-85,34)),3,2,9⟩
/-- Rotation entry 5527 in the three-prime certificates modulo 17. -/
def o17_5527 : Panels.Entry := ⟨((139,98,190),(-202,-14,155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 5528 in the three-prime certificates modulo 17. -/
def o17_5528 : Panels.Entry := ⟨((43,26,250),(-110,230,-5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 5529 in the three-prime certificates modulo 17. -/
def o17_5529 : Panels.Entry := ⟨((59,70,238),(-238,85,34),(70,230,-85)),4,3,1⟩
/-- Rotation entry 5530 in the three-prime certificates modulo 17. -/
def o17_5530 : Panels.Entry := ⟨((5,-50,250),(-190,166,37),(170,187,34)),4,6,16⟩
/-- Rotation entry 5531 in the three-prime certificates modulo 17. -/
def o17_5531 : Panels.Entry := ⟨((-85,170,170),(-170,85,-170),(170,170,-85)),1,0,0⟩
/-- Rotation entry 5532 in the three-prime certificates modulo 17. -/
def o17_5532 : Panels.Entry := ⟨((135,-180,120),(-180,-15,180),(120,180,135)),0,0,10⟩
/-- Rotation entry 5533 in the three-prime certificates modulo 17. -/
def o17_5533 : Panels.Entry := ⟨((-135,120,180),(-120,135,-180),(180,180,15)),0,0,11⟩
/-- Rotation entry 5534 in the three-prime certificates modulo 17. -/
def o17_5534 : Panels.Entry := ⟨((135,180,120),(-120,180,-135),(180,-15,-180)),0,0,16⟩
/-- Rotation entry 5535 in the three-prime certificates modulo 17. -/
def o17_5535 : Panels.Entry := ⟨((-5,250,50),(-250,5,-50),(50,50,-245)),2,0,12⟩
/-- Rotation entry 5536 in the three-prime certificates modulo 17. -/
def o17_5536 : Panels.Entry := ⟨((155,-110,170),(-70,-230,-85),(-190,-5,170)),3,0,1⟩
/-- Rotation entry 5537 in the three-prime certificates modulo 17. -/
def o17_5537 : Panels.Entry := ⟨((245,70,-10),(70,-235,70),(-10,70,245)),3,0,9⟩
/-- Rotation entry 5538 in the three-prime certificates modulo 17. -/
def o17_5538 : Panels.Entry := ⟨((-15,180,180),(-252,-36,15),(-36,177,-180)),0,1,8⟩
/-- Rotation entry 5539 in the three-prime certificates modulo 17. -/
def o17_5539 : Panels.Entry := ⟨((255,0,0),(0,204,-153),(0,-153,-204)),0,5,0⟩
/-- Rotation entry 5540 in the three-prime certificates modulo 17. -/
def o17_5540 : Panels.Entry := ⟨((85,34,238),(-170,-170,85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 5541 in the three-prime certificates modulo 17. -/
def o17_5541 : Panels.Entry := ⟨((85,-170,170),(-34,170,187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 5542 in the three-prime certificates modulo 17. -/
def o17_5542 : Panels.Entry := ⟨((135,-120,180),(12,216,135),(216,63,-120)),0,1,12⟩
/-- Rotation entry 5543 in the three-prime certificates modulo 17. -/
def o17_5543 : Panels.Entry := ⟨((5,110,230),(22,229,-110),(254,-22,5)),1,4,7⟩
/-- Rotation entry 5544 in the three-prime certificates modulo 17. -/
def o17_5544 : Panels.Entry := ⟨((203,10,-154),(-146,-70,-197),(50,-245,50)),3,3,15⟩
/-- Rotation entry 5545 in the three-prime certificates modulo 17. -/
def o17_5545 : Panels.Entry := ⟨((-15,180,-180),(36,-177,-180),(252,36,15)),0,1,7⟩
/-- Rotation entry 5546 in the three-prime certificates modulo 17. -/
def o17_5546 : Panels.Entry := ⟨((153,-204,0),(96,72,225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 5547 in the three-prime certificates modulo 17. -/
def o17_5547 : Panels.Entry := ⟨((5,-110,230),(-22,229,110),(254,22,5)),3,1,5⟩
/-- Rotation entry 5548 in the three-prime certificates modulo 17. -/
def o17_5548 : Panels.Entry := ⟨((153,96,180),(0,-225,120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 5549 in the three-prime certificates modulo 17. -/
def o17_5549 : Panels.Entry := ⟨((85,70,-230),(-238,-10,-91),(34,-245,-62)),1,3,18⟩
/-- Rotation entry 5550 in the three-prime certificates modulo 17. -/
def o17_5550 : Panels.Entry := ⟨((235,70,70),(14,-202,155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 5551 in the three-prime certificates modulo 17. -/
def o17_5551 : Panels.Entry := ⟨((139,202,-70),(190,-155,-70),(98,14,235)),2,1,8⟩
/-- Rotation entry 5552 in the three-prime certificates modulo 17. -/
def o17_5552 : Panels.Entry := ⟨((187,-34,-170),(-166,37,-190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 5553 in the three-prime certificates modulo 17. -/
def o17_5553 : Panels.Entry := ⟨((5,190,170),(-230,-70,85),(-110,155,-170)),3,0,4⟩
/-- Rotation entry 5554 in the three-prime certificates modulo 17. -/
def o17_5554 : Panels.Entry := ⟨((107,26,230),(50,-250,5),(-226,-43,110)),1,1,5⟩
/-- Rotation entry 5555 in the three-prime certificates modulo 17. -/
def o17_5555 : Panels.Entry := ⟨((235,70,-70),(70,-245,-10),(70,10,245)),2,0,7⟩
/-- Rotation entry 5556 in the three-prime certificates modulo 17. -/
def o17_5556 : Panels.Entry := ⟨((245,-70,10),(-70,-235,70),(10,70,245)),2,0,16⟩
/-- Rotation entry 5557 in the three-prime certificates modulo 17. -/
def o17_5557 : Panels.Entry := ⟨((225,120,0),(96,-180,-153),(72,-135,204)),0,3,1⟩
/-- Rotation entry 5558 in the three-prime certificates modulo 17. -/
def o17_5558 : Panels.Entry := ⟨((181,58,170),(-142,194,85),(110,155,-170)),2,1,1⟩
/-- Rotation entry 5559 in the three-prime certificates modulo 17. -/
def o17_5559 : Panels.Entry := ⟨((-5,50,250),(-190,166,-37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 5560 in the three-prime certificates modulo 17. -/
def o17_5560 : Panels.Entry := ⟨((225,-96,-72),(-120,-180,-135),(0,-153,204)),0,6,10⟩
/-- Rotation entry 5561 in the three-prime certificates modulo 17. -/
def o17_5561 : Panels.Entry := ⟨((63,216,120),(216,12,-135),(120,-135,180)),0,4,11⟩
/-- Rotation entry 5562 in the three-prime certificates modulo 17. -/
def o17_5562 : Panels.Entry := ⟨((187,166,-50),(170,-190,5),(34,37,250)),1,1,18⟩
/-- Rotation entry 5563 in the three-prime certificates modulo 17. -/
def o17_5563 : Panels.Entry := ⟨((15,-180,180),(36,180,177),(252,-15,-36)),0,3,7⟩
/-- Rotation entry 5564 in the three-prime certificates modulo 17. -/
def o17_5564 : Panels.Entry := ⟨((91,-230,-62),(-10,-70,245),(238,85,34)),1,2,15⟩
/-- Rotation entry 5565 in the three-prime certificates modulo 17. -/
def o17_5565 : Panels.Entry := ⟨((245,-50,50),(50,250,5),(50,-5,-250)),3,0,7⟩
/-- Rotation entry 5566 in the three-prime certificates modulo 17. -/
def o17_5566 : Panels.Entry := ⟨((85,-170,-170),(-238,-34,-85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 5567 in the three-prime certificates modulo 17. -/
def o17_5567 : Panels.Entry := ⟨((85,-238,-34),(-170,-85,170),(170,34,187)),4,5,0⟩
/-- Rotation entry 5568 in the three-prime certificates modulo 17. -/
def o17_5568 : Panels.Entry := ⟨((15,-180,-180),(-180,-135,120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 5569 in the three-prime certificates modulo 17. -/
def o17_5569 : Panels.Entry := ⟨((135,-120,-180),(-204,0,-153),(-72,-225,96)),0,3,11⟩
/-- Rotation entry 5570 in the three-prime certificates modulo 17. -/
def o17_5570 : Panels.Entry := ⟨((91,-230,-62),(-238,-85,-34),(10,70,-245)),1,2,15⟩
/-- Rotation entry 5571 in the three-prime certificates modulo 17. -/
def o17_5571 : Panels.Entry := ⟨((245,50,50),(10,154,-203),(70,-197,-146)),1,5,5⟩
/-- Rotation entry 5572 in the three-prime certificates modulo 17. -/
def o17_5572 : Panels.Entry := ⟨((-5,-230,-110),(-50,-107,226),(250,-26,43)),1,6,6⟩
/-- Rotation entry 5573 in the three-prime certificates modulo 17. -/
def o17_5573 : Panels.Entry := ⟨((235,-14,-98),(70,202,139),(-70,155,-190)),1,6,13⟩
/-- Rotation entry 5574 in the three-prime certificates modulo 17. -/
def o17_5574 : Panels.Entry := ⟨((155,14,-202),(-190,98,-139),(-70,-235,-70)),1,6,15⟩
/-- Rotation entry 5575 in the three-prime certificates modulo 17. -/
def o17_5575 : Panels.Entry := ⟨((187,-170,-34),(-166,-190,37),(50,5,250)),2,2,6⟩
/-- Rotation entry 5576 in the three-prime certificates modulo 17. -/
def o17_5576 : Panels.Entry := ⟨((-5,-190,-170),(-118,-149,170),(226,-82,85)),3,1,4⟩
/-- Rotation entry 5577 in the three-prime certificates modulo 17. -/
def o17_5577 : Panels.Entry := ⟨((107,-230,26),(-50,5,250),(226,110,43)),3,2,7⟩
/-- Rotation entry 5578 in the three-prime certificates modulo 17. -/
def o17_5578 : Panels.Entry := ⟨((139,-190,-98),(-202,-155,14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 5579 in the three-prime certificates modulo 17. -/
def o17_5579 : Panels.Entry := ⟨((203,-50,146),(10,245,70),(154,50,-197)),3,3,14⟩
/-- Rotation entry 5580 in the three-prime certificates modulo 17. -/
def o17_5580 : Panels.Entry := ⟨((203,-146,-50),(-154,-197,-50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 5581 in the three-prime certificates modulo 17. -/
def o17_5581 : Panels.Entry := ⟨((245,10,70),(-34,238,85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 5582 in the three-prime certificates modulo 17. -/
def o17_5582 : Panels.Entry := ⟨((187,50,-166),(-34,250,37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 5583 in the three-prime certificates modulo 17. -/
def o17_5583 : Panels.Entry := ⟨((197,154,-50),(-70,10,-245),(146,-203,-50)),4,4,5⟩
/-- Rotation entry 5584 in the three-prime certificates modulo 17. -/
def o17_5584 : Panels.Entry := ⟨((85,-34,-238),(-230,-85,-70),(70,-238,59)),4,6,3⟩
/-- Rotation entry 5585 in the three-prime certificates modulo 17. -/
def o17_5585 : Panels.Entry := ⟨((85,-170,-170),(70,-155,190),(230,110,5)),1,0,13⟩
/-- Rotation entry 5586 in the three-prime certificates modulo 17. -/
def o17_5586 : Panels.Entry := ⟨((153,180,96),(0,120,-225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 5587 in the three-prime certificates modulo 17. -/
def o17_5587 : Panels.Entry := ⟨((135,120,180),(-12,216,-135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 5588 in the three-prime certificates modulo 17. -/
def o17_5588 : Panels.Entry := ⟨((135,12,-216),(-120,216,-63),(-180,-135,-120)),0,6,7⟩
/-- Rotation entry 5589 in the three-prime certificates modulo 17. -/
def o17_5589 : Panels.Entry := ⟨((149,-190,-82),(-118,5,-226),(-170,-170,85)),1,3,7⟩
/-- Rotation entry 5590 in the three-prime certificates modulo 17. -/
def o17_5590 : Panels.Entry := ⟨((245,-10,-70),(-50,154,-197),(-50,-203,-146)),1,6,12⟩
/-- Rotation entry 5591 in the three-prime certificates modulo 17. -/
def o17_5591 : Panels.Entry := ⟨((85,-170,170),(142,181,110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 5592 in the three-prime certificates modulo 17. -/
def o17_5592 : Panels.Entry := ⟨((187,166,50),(34,37,-250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 5593 in the three-prime certificates modulo 17. -/
def o17_5593 : Panels.Entry := ⟨((155,-70,190),(14,-235,-98),(202,70,-139)),2,2,13⟩
/-- Rotation entry 5594 in the three-prime certificates modulo 17. -/
def o17_5594 : Panels.Entry := ⟨((235,-70,70),(14,202,155),(98,139,-190)),3,1,6⟩
/-- Rotation entry 5595 in the three-prime certificates modulo 17. -/
def o17_5595 : Panels.Entry := ⟨((197,-50,154),(-146,50,203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 5596 in the three-prime certificates modulo 17. -/
def o17_5596 : Panels.Entry := ⟨((181,-58,170),(-110,155,170),(142,194,-85)),4,4,4⟩
/-- Rotation entry 5597 in the three-prime certificates modulo 17. -/
def o17_5597 : Panels.Entry := ⟨((187,-166,50),(-34,37,250),(170,190,-5)),4,4,18⟩
/-- Rotation entry 5598 in the three-prime certificates modulo 17. -/
def o17_5598 : Panels.Entry := ⟨((155,-110,-170),(-170,-187,-34),(110,-134,187)),4,6,1⟩
/-- Rotation entry 5599 in the three-prime certificates modulo 17. -/
def o17_5599 : Panels.Entry := ⟨((135,120,-180),(-180,180,-15),(-120,-135,-180)),0,0,13⟩
/-- Rotation entry 5600 in the three-prime certificates modulo 17. -/
def o17_5600 : Panels.Entry := ⟨((187,110,-134),(34,170,187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 5601 in the three-prime certificates modulo 17. -/
def o17_5601 : Panels.Entry := ⟨((85,-230,-70),(-170,-5,-190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 5602 in the three-prime certificates modulo 17. -/
def o17_5602 : Panels.Entry := ⟨((5,-190,170),(110,155,170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 5603 in the three-prime certificates modulo 17. -/
def o17_5603 : Panels.Entry := ⟨((5,-170,-190),(-226,85,-82),(-118,-170,149)),3,3,2⟩
/-- Rotation entry 5604 in the three-prime certificates modulo 17. -/
def o17_5604 : Panels.Entry := ⟨((-5,-22,-254),(-230,110,-5),(-110,-229,22)),3,6,11⟩
/-- Rotation entry 5605 in the three-prime certificates modulo 17. -/
def o17_5605 : Panels.Entry := ⟨((153,-96,180),(-204,-72,135),(0,225,120)),0,1,17⟩
/-- Rotation entry 5606 in the three-prime certificates modulo 17. -/
def o17_5606 : Panels.Entry := ⟨((63,-216,-120),(-216,12,-135),(-120,-135,180)),0,1,14⟩
/-- Rotation entry 5607 in the three-prime certificates modulo 17. -/
def o17_5607 : Panels.Entry := ⟨((85,-194,142),(-170,58,181),(170,155,110)),1,6,18⟩
/-- Rotation entry 5608 in the three-prime certificates modulo 17. -/
def o17_5608 : Panels.Entry := ⟨((-15,-36,-252),(-180,-177,36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 5609 in the three-prime certificates modulo 17. -/
def o17_5609 : Panels.Entry := ⟨((85,70,230),(-170,190,5),(170,155,-110)),2,0,17⟩
/-- Rotation entry 5610 in the three-prime certificates modulo 17. -/
def o17_5610 : Panels.Entry := ⟨((155,70,-190),(14,235,98),(-202,70,-139)),3,3,12⟩
/-- Rotation entry 5611 in the three-prime certificates modulo 17. -/
def o17_5611 : Panels.Entry := ⟨((181,170,58),(142,-85,-194),(110,-170,155)),3,2,2⟩
/-- Rotation entry 5612 in the three-prime certificates modulo 17. -/
def o17_5612 : Panels.Entry := ⟨((-85,-230,-70),(170,-110,155),(170,-5,-190)),3,0,18⟩
/-- Rotation entry 5613 in the three-prime certificates modulo 17. -/
def o17_5613 : Panels.Entry := ⟨((225,-120,0),(72,135,204),(96,180,-153)),0,3,4⟩
/-- Rotation entry 5614 in the three-prime certificates modulo 17. -/
def o17_5614 : Panels.Entry := ⟨((5,-22,-254),(-110,229,-22),(-230,-110,5)),2,6,14⟩
/-- Rotation entry 5615 in the three-prime certificates modulo 17. -/
def o17_5615 : Panels.Entry := ⟨((-85,82,-226),(-170,-190,-5),(170,-149,-118)),3,6,17⟩
/-- Rotation entry 5616 in the three-prime certificates modulo 17. -/
def o17_5616 : Panels.Entry := ⟨((-85,-230,70),(34,62,245),(238,-91,-10)),4,1,17⟩
/-- Rotation entry 5617 in the three-prime certificates modulo 17. -/
def o17_5617 : Panels.Entry := ⟨((85,170,-170),(-70,190,155),(-230,5,-110)),3,0,16⟩
/-- Rotation entry 5618 in the three-prime certificates modulo 17. -/
def o17_5618 : Panels.Entry := ⟨((-181,-170,-58),(-110,170,-155),(142,-85,-194)),3,2,2⟩
/-- Rotation entry 5619 in the three-prime certificates modulo 17. -/
def o17_5619 : Panels.Entry := ⟨((177,36,180),(-36,252,-15),(180,15,-180)),0,1,10⟩
/-- Rotation entry 5620 in the three-prime certificates modulo 17. -/
def o17_5620 : Panels.Entry := ⟨((-85,70,-230),(-238,-59,70),(34,-238,-85)),4,1,18⟩
/-- Rotation entry 5621 in the three-prime certificates modulo 17. -/
def o17_5621 : Panels.Entry := ⟨((177,180,-36),(36,15,252),(-180,180,15)),0,3,14⟩
/-- Rotation entry 5622 in the three-prime certificates modulo 17. -/
def o17_5622 : Panels.Entry := ⟨((255,0,0),(0,39,-252),(0,-252,-39)),0,6,18⟩
/-- Rotation entry 5623 in the three-prime certificates modulo 17. -/
def o17_5623 : Panels.Entry := ⟨((-37,-250,34),(-190,5,-170),(-166,50,187)),2,2,4⟩
/-- Rotation entry 5624 in the three-prime certificates modulo 17. -/
def o17_5624 : Panels.Entry := ⟨((43,-226,110),(250,50,5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 5625 in the three-prime certificates modulo 17. -/
def o17_5625 : Panels.Entry := ⟨((155,70,190),(-202,70,139),(-14,-235,98)),4,2,11⟩
/-- Rotation entry 5626 in the three-prime certificates modulo 17. -/
def o17_5626 : Panels.Entry := ⟨((37,-250,-34),(166,50,-187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 5627 in the three-prime certificates modulo 17. -/
def o17_5627 : Panels.Entry := ⟨((155,-170,-110),(70,-85,230),(190,170,5)),4,0,2⟩
/-- Rotation entry 5628 in the three-prime certificates modulo 17. -/
def o17_5628 : Panels.Entry := ⟨((225,0,-120),(-96,-153,-180),(72,-204,135)),0,1,3⟩
/-- Rotation entry 5629 in the three-prime certificates modulo 17. -/
def o17_5629 : Panels.Entry := ⟨((197,146,70),(-50,-50,245),(-154,203,10)),2,1,12⟩
/-- Rotation entry 5630 in the three-prime certificates modulo 17. -/
def o17_5630 : Panels.Entry := ⟨((37,190,-166),(34,-170,-187),(250,-5,50)),2,3,12⟩
/-- Rotation entry 5631 in the three-prime certificates modulo 17. -/
def o17_5631 : Panels.Entry := ⟨((155,110,-170),(-170,187,-34),(-110,-134,-187)),2,5,4⟩
/-- Rotation entry 5632 in the three-prime certificates modulo 17. -/
def o17_5632 : Panels.Entry := ⟨((-5,230,-110),(-22,-110,-229),(254,-5,-22)),3,3,8⟩
/-- Rotation entry 5633 in the three-prime certificates modulo 17. -/
def o17_5633 : Panels.Entry := ⟨((5,250,-50),(-110,-43,-226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 5634 in the three-prime certificates modulo 17. -/
def o17_5634 : Panels.Entry := ⟨((15,180,-180),(180,-135,-120),(180,120,135)),0,0,6⟩
/-- Rotation entry 5635 in the three-prime certificates modulo 17. -/
def o17_5635 : Panels.Entry := ⟨((-5,250,-50),(-250,5,50),(-50,-50,-245)),1,0,11⟩
/-- Rotation entry 5636 in the three-prime certificates modulo 17. -/
def o17_5636 : Panels.Entry := ⟨((-63,120,-216),(120,-180,-135),(216,135,12)),0,3,15⟩
/-- Rotation entry 5637 in the three-prime certificates modulo 17. -/
def o17_5637 : Panels.Entry := ⟨((-15,252,36),(-180,-36,177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 5638 in the three-prime certificates modulo 17. -/
def o17_5638 : Panels.Entry := ⟨((235,-14,98),(-70,-202,139),(-70,155,190)),2,5,14⟩
/-- Rotation entry 5639 in the three-prime certificates modulo 17. -/
def o17_5639 : Panels.Entry := ⟨((85,230,70),(34,-85,238),(-238,70,59)),3,3,18⟩
/-- Rotation entry 5640 in the three-prime certificates modulo 17. -/
def o17_5640 : Panels.Entry := ⟨((-85,238,-34),(-70,-59,-238),(230,70,-85)),3,6,4⟩
/-- Rotation entry 5641 in the three-prime certificates modulo 17. -/
def o17_5641 : Panels.Entry := ⟨((85,170,170),(-34,-170,187),(-238,85,34)),4,3,0⟩
/-- Rotation entry 5642 in the three-prime certificates modulo 17. -/
def o17_5642 : Panels.Entry := ⟨((39,252,0),(0,0,255),(-252,39,0)),0,1,1⟩
/-- Rotation entry 5643 in the three-prime certificates modulo 17. -/
def o17_5643 : Panels.Entry := ⟨((235,-98,14),(70,139,-202),(70,190,155)),2,6,9⟩
/-- Rotation entry 5644 in the three-prime certificates modulo 17. -/
def o17_5644 : Panels.Entry := ⟨((133,-106,-190),(-206,-133,-70),(-70,190,-155)),4,1,15⟩
/-- Rotation entry 5645 in the three-prime certificates modulo 17. -/
def o17_5645 : Panels.Entry := ⟨((135,-180,-120),(180,15,180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 5646 in the three-prime certificates modulo 17. -/
def o17_5646 : Panels.Entry := ⟨((153,-96,-180),(204,72,135),(0,225,-120)),0,1,18⟩
/-- Rotation entry 5647 in the three-prime certificates modulo 17. -/
def o17_5647 : Panels.Entry := ⟨((-5,-110,-230),(50,-226,107),(250,43,-26)),1,5,7⟩
/-- Rotation entry 5648 in the three-prime certificates modulo 17. -/
def o17_5648 : Panels.Entry := ⟨((5,110,-230),(-250,-43,-26),(50,-226,-107)),2,6,8⟩
/-- Rotation entry 5649 in the three-prime certificates modulo 17. -/
def o17_5649 : Panels.Entry := ⟨((5,190,170),(-118,-149,170),(226,-82,85)),3,1,4⟩
/-- Rotation entry 5650 in the three-prime certificates modulo 17. -/
def o17_5650 : Panels.Entry := ⟨((5,-50,-250),(230,-107,26),(110,226,-43)),3,6,15⟩
/-- Rotation entry 5651 in the three-prime certificates modulo 17. -/
def o17_5651 : Panels.Entry := ⟨((155,190,70),(-14,98,-235),(202,-139,-70)),4,1,9⟩
/-- Rotation entry 5652 in the three-prime certificates modulo 17. -/
def o17_5652 : Panels.Entry := ⟨((245,-70,-10),(70,235,70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 5653 in the three-prime certificates modulo 17. -/
def o17_5653 : Panels.Entry := ⟨((153,0,-204),(-180,120,-135),(-96,-225,-72)),0,3,8⟩
/-- Rotation entry 5654 in the three-prime certificates modulo 17. -/
def o17_5654 : Panels.Entry := ⟨((197,146,-70),(50,50,245),(-154,203,-10)),1,1,11⟩
/-- Rotation entry 5655 in the three-prime certificates modulo 17. -/
def o17_5655 : Panels.Entry := ⟨((133,206,-70),(-106,133,190),(-190,70,-155)),4,4,7⟩
/-- Rotation entry 5656 in the three-prime certificates modulo 17. -/
def o17_5656 : Panels.Entry := ⟨((135,180,-120),(180,-15,180),(-120,180,135)),0,0,15⟩
/-- Rotation entry 5657 in the three-prime certificates modulo 17. -/
def o17_5657 : Panels.Entry := ⟨((153,204,0),(96,-72,225),(-180,135,120)),0,1,6⟩
/-- Rotation entry 5658 in the three-prime certificates modulo 17. -/
def o17_5658 : Panels.Entry := ⟨((59,238,-70),(-70,85,230),(-238,34,-85)),3,4,3⟩
/-- Rotation entry 5659 in the three-prime certificates modulo 17. -/
def o17_5659 : Panels.Entry := ⟨((231,-108,0),(108,231,0),(0,0,-255)),0,4,1⟩
/-- Rotation entry 5660 in the three-prime certificates modulo 17. -/
def o17_5660 : Panels.Entry := ⟨((-135,-72,-204),(120,-225,0),(180,96,-153)),0,6,1⟩
/-- Rotation entry 5661 in the three-prime certificates modulo 17. -/
def o17_5661 : Panels.Entry := ⟨((-135,216,-12),(-180,-120,-135),(120,63,-216)),0,5,6⟩
/-- Rotation entry 5662 in the three-prime certificates modulo 17. -/
def o17_5662 : Panels.Entry := ⟨((-85,170,-170),(-170,85,170),(-170,-170,-85)),2,0,0⟩
/-- Rotation entry 5663 in the three-prime certificates modulo 17. -/
def o17_5663 : Panels.Entry := ⟨((5,-50,-250),(170,187,-34),(190,-166,37)),3,5,15⟩
/-- Rotation entry 5664 in the three-prime certificates modulo 17. -/
def o17_5664 : Panels.Entry := ⟨((-153,180,-96),(0,-120,-225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 5665 in the three-prime certificates modulo 17. -/
def o17_5665 : Panels.Entry := ⟨((91,10,-238),(230,-70,85),(62,245,34)),2,3,1⟩
/-- Rotation entry 5666 in the three-prime certificates modulo 17. -/
def o17_5666 : Panels.Entry := ⟨((-5,-50,-250),(110,-226,43),(230,107,-26)),2,6,10⟩
/-- Rotation entry 5667 in the three-prime certificates modulo 17. -/
def o17_5667 : Panels.Entry := ⟨((155,170,-110),(110,-187,-134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 5668 in the three-prime certificates modulo 17. -/
def o17_5668 : Panels.Entry := ⟨((-135,180,-120),(-216,-120,63),(12,-135,-216)),0,3,10⟩
/-- Rotation entry 5669 in the three-prime certificates modulo 17. -/
def o17_5669 : Panels.Entry := ⟨((149,118,-170),(190,5,170),(-82,226,85)),4,4,1⟩
/-- Rotation entry 5670 in the three-prime certificates modulo 17. -/
def o17_5670 : Panels.Entry := ⟨((5,230,110),(-190,-70,155),(-170,85,-170)),1,0,6⟩
/-- Rotation entry 5671 in the three-prime certificates modulo 17. -/
def o17_5671 : Panels.Entry := ⟨((-5,190,-170),(-50,166,187),(-250,-37,-34)),1,6,1⟩
/-- Rotation entry 5672 in the three-prime certificates modulo 17. -/
def o17_5672 : Panels.Entry := ⟨((-43,110,-226),(-26,-230,-107),(250,-5,-50)),1,3,11⟩
/-- Rotation entry 5673 in the three-prime certificates modulo 17. -/
def o17_5673 : Panels.Entry := ⟨((133,-190,106),(70,155,190),(206,70,-133)),3,3,11⟩
/-- Rotation entry 5674 in the three-prime certificates modulo 17. -/
def o17_5674 : Panels.Entry := ⟨((-5,250,-50),(190,37,166),(170,-34,-187)),1,5,11⟩
/-- Rotation entry 5675 in the three-prime certificates modulo 17. -/
def o17_5675 : Panels.Entry := ⟨((-5,118,-226),(190,-149,-82),(170,170,85)),2,5,15⟩
/-- Rotation entry 5676 in the three-prime certificates modulo 17. -/
def o17_5676 : Panels.Entry := ⟨((177,-36,180),(-180,15,180),(36,252,15)),0,4,16⟩
/-- Rotation entry 5677 in the three-prime certificates modulo 17. -/
def o17_5677 : Panels.Entry := ⟨((155,-190,70),(-202,-139,70),(14,98,235)),2,4,15⟩
/-- Rotation entry 5678 in the three-prime certificates modulo 17. -/
def o17_5678 : Panels.Entry := ⟨((39,0,252),(-252,0,39),(0,255,0)),0,2,2⟩
/-- Rotation entry 5679 in the three-prime certificates modulo 17. -/
def o17_5679 : Panels.Entry := ⟨((187,-134,110),(170,110,-155),(-34,-187,-170)),2,1,18⟩
/-- Rotation entry 5680 in the three-prime certificates modulo 17. -/
def o17_5680 : Panels.Entry := ⟨((245,-10,70),(34,238,-85),(62,-91,-230)),2,4,11⟩
/-- Rotation entry 5681 in the three-prime certificates modulo 17. -/
def o17_5681 : Panels.Entry := ⟨((-155,-110,170),(-70,230,85),(190,-5,170)),2,0,4⟩
/-- Rotation entry 5682 in the three-prime certificates modulo 17. -/
def o17_5682 : Panels.Entry := ⟨((-5,170,190),(-110,170,-155),(230,85,-70)),3,0,2⟩
/-- Rotation entry 5683 in the three-prime certificates modulo 17. -/
def o17_5683 : Panels.Entry := ⟨((-37,-34,250),(-166,-187,-50),(-190,170,-5)),2,4,2⟩
/-- Rotation entry 5684 in the three-prime certificates modulo 17. -/
def o17_5684 : Panels.Entry := ⟨((-5,-230,110),(-254,-5,-22),(22,-110,-229)),2,2,5⟩
/-- Rotation entry 5685 in the three-prime certificates modulo 17. -/
def o17_5685 : Panels.Entry := ⟨((203,-154,10),(-50,-50,245),(-146,-197,-70)),2,4,12⟩
/-- Rotation entry 5686 in the three-prime certificates modulo 17. -/
def o17_5686 : Panels.Entry := ⟨((245,-10,70),(-62,91,230),(-34,-238,85)),2,4,11⟩
/-- Rotation entry 5687 in the three-prime certificates modulo 17. -/
def o17_5687 : Panels.Entry := ⟨((-5,-250,-50),(-190,37,-166),(-170,-34,187)),3,6,13⟩
/-- Rotation entry 5688 in the three-prime certificates modulo 17. -/
def o17_5688 : Panels.Entry := ⟨((43,-250,26),(-226,-50,-107),(-110,5,230)),4,3,9⟩
/-- Rotation entry 5689 in the three-prime certificates modulo 17. -/
def o17_5689 : Panels.Entry := ⟨((197,70,-146),(-154,10,-203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 5690 in the three-prime certificates modulo 17. -/
def o17_5690 : Panels.Entry := ⟨((-155,-170,110),(-58,170,181),(194,-85,142)),2,2,2⟩
/-- Rotation entry 5691 in the three-prime certificates modulo 17. -/
def o17_5691 : Panels.Entry := ⟨((139,-190,98),(70,-70,-235),(-202,-155,-14)),4,3,13⟩
/-- Rotation entry 5692 in the three-prime certificates modulo 17. -/
def o17_5692 : Panels.Entry := ⟨((-135,-120,180),(-72,225,96),(204,0,153)),0,3,13⟩
/-- Rotation entry 5693 in the three-prime certificates modulo 17. -/
def o17_5693 : Panels.Entry := ⟨((-107,-230,-26),(-226,110,-43),(-50,-5,250)),1,2,5⟩
/-- Rotation entry 5694 in the three-prime certificates modulo 17. -/
def o17_5694 : Panels.Entry := ⟨((245,-50,-50),(50,250,-5),(-50,5,-250)),4,0,8⟩
/-- Rotation entry 5695 in the three-prime certificates modulo 17. -/
def o17_5695 : Panels.Entry := ⟨((5,-230,110),(-170,-85,-170),(-190,70,155)),3,0,8⟩
/-- Rotation entry 5696 in the three-prime certificates modulo 17. -/
def o17_5696 : Panels.Entry := ⟨((85,-170,-170),(-194,-155,58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 5697 in the three-prime certificates modulo 17. -/
def o17_5697 : Panels.Entry := ⟨((155,-170,110),(-194,-85,142),(58,170,181)),3,3,3⟩
/-- Rotation entry 5698 in the three-prime certificates modulo 17. -/
def o17_5698 : Panels.Entry := ⟨((5,-170,190),(-118,-170,-149),(-226,85,82)),4,2,3⟩
/-- Rotation entry 5699 in the three-prime certificates modulo 17. -/
def o17_5699 : Panels.Entry := ⟨((155,110,170),(194,-142,-85),(-58,-181,170)),1,4,4⟩
/-- Rotation entry 5700 in the three-prime certificates modulo 17. -/
def o17_5700 : Panels.Entry := ⟨((-15,-180,180),(36,-180,-177),(-252,-15,-36)),0,2,6⟩
/-- Rotation entry 5701 in the three-prime certificates modulo 17. -/
def o17_5701 : Panels.Entry := ⟨((-153,-180,96),(-204,135,-72),(0,120,225)),0,2,18⟩
/-- Rotation entry 5702 in the three-prime certificates modulo 17. -/
def o17_5702 : Panels.Entry := ⟨((-155,-70,190),(-202,70,-139),(-14,-235,-98)),3,3,12⟩
/-- Rotation entry 5703 in the three-prime certificates modulo 17. -/
def o17_5703 : Panels.Entry := ⟨((-153,0,204),(204,0,153),(0,-255,0)),0,3,0⟩
/-- Rotation entry 5704 in the three-prime certificates modulo 17. -/
def o17_5704 : Panels.Entry := ⟨((-187,34,170),(170,85,170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 5705 in the three-prime certificates modulo 17. -/
def o17_5705 : Panels.Entry := ⟨((-155,190,70),(170,170,-85),(110,5,230)),1,0,16⟩
/-- Rotation entry 5706 in the three-prime certificates modulo 17. -/
def o17_5706 : Panels.Entry := ⟨((-155,70,-190),(110,230,-5),(-170,85,170)),2,0,13⟩
/-- Rotation entry 5707 in the three-prime certificates modulo 17. -/
def o17_5707 : Panels.Entry := ⟨((-135,204,72),(180,153,-96),(120,0,225)),0,5,3⟩
/-- Rotation entry 5708 in the three-prime certificates modulo 17. -/
def o17_5708 : Panels.Entry := ⟨((-225,72,-96),(120,135,-180),(0,204,153)),0,6,14⟩
/-- Rotation entry 5709 in the three-prime certificates modulo 17. -/
def o17_5709 : Panels.Entry := ⟨((-255,0,0),(0,-108,-231),(0,231,-108)),0,6,17⟩
/-- Rotation entry 5710 in the three-prime certificates modulo 17. -/
def o17_5710 : Panels.Entry := ⟨((-149,118,-170),(82,226,85),(-190,5,170)),1,1,4⟩
/-- Rotation entry 5711 in the three-prime certificates modulo 17. -/
def o17_5711 : Panels.Entry := ⟨((-85,170,170),(226,118,-5),(82,-149,190)),1,1,10⟩
/-- Rotation entry 5712 in the three-prime certificates modulo 17. -/
def o17_5712 : Panels.Entry := ⟨((-91,62,230),(238,34,85),(10,-245,70)),1,1,12⟩
/-- Rotation entry 5713 in the three-prime certificates modulo 17. -/
def o17_5713 : Panels.Entry := ⟨((-139,-190,98),(-70,-70,-235),(-202,155,14)),1,2,12⟩
/-- Rotation entry 5714 in the three-prime certificates modulo 17. -/
def o17_5714 : Panels.Entry := ⟨((-245,-62,34),(70,-230,85),(-10,-91,-238)),1,5,4⟩
/-- Rotation entry 5715 in the three-prime certificates modulo 17. -/
def o17_5715 : Panels.Entry := ⟨((-203,-50,146),(154,-50,197),(10,-245,-70)),2,2,11⟩
/-- Rotation entry 5716 in the three-prime certificates modulo 17. -/
def o17_5716 : Panels.Entry := ⟨((-245,70,-10),(-62,-230,-91),(34,85,-238)),2,2,16⟩
/-- Rotation entry 5717 in the three-prime certificates modulo 17. -/
def o17_5717 : Panels.Entry := ⟨((-107,226,50),(230,110,-5),(26,-43,250)),2,4,14⟩
/-- Rotation entry 5718 in the three-prime certificates modulo 17. -/
def o17_5718 : Panels.Entry := ⟨((-235,-14,98),(70,-202,139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 5719 in the three-prime certificates modulo 17. -/
def o17_5719 : Panels.Entry := ⟨((-155,-70,190),(-70,-206,-133),(-190,133,-106)),3,5,12⟩
/-- Rotation entry 5720 in the three-prime certificates modulo 17. -/
def o17_5720 : Panels.Entry := ⟨((-203,-154,-10),(50,-50,-245),(-146,197,-70)),4,1,14⟩
/-- Rotation entry 5721 in the three-prime certificates modulo 17. -/
def o17_5721 : Panels.Entry := ⟨((-229,22,-110),(110,-5,-230),(22,254,5)),4,4,9⟩
/-- Rotation entry 5722 in the three-prime certificates modulo 17. -/
def o17_5722 : Panels.Entry := ⟨((5,118,226),(170,-170,85),(-190,-149,82)),4,6,9⟩
/-- Rotation entry 5723 in the three-prime certificates modulo 17. -/
def o17_5723 : Panels.Entry := ⟨((-245,-10,-70),(50,-203,-146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 5724 in the three-prime certificates modulo 17. -/
def o17_5724 : Panels.Entry := ⟨((-225,0,120),(-120,0,-225),(0,255,0)),0,0,3⟩
/-- Rotation entry 5725 in the three-prime certificates modulo 17. -/
def o17_5725 : Panels.Entry := ⟨((5,50,250),(-50,-245,50),(-250,50,-5)),2,0,10⟩
/-- Rotation entry 5726 in the three-prime certificates modulo 17. -/
def o17_5726 : Panels.Entry := ⟨((-135,72,-204),(120,225,0),(-180,96,153)),0,5,4⟩
/-- Rotation entry 5727 in the three-prime certificates modulo 17. -/
def o17_5727 : Panels.Entry := ⟨((-15,-36,252),(180,-180,-15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 5728 in the three-prime certificates modulo 17. -/
def o17_5728 : Panels.Entry := ⟨((-85,170,-170),(226,118,5),(-82,149,190)),2,1,9⟩
/-- Rotation entry 5729 in the three-prime certificates modulo 17. -/
def o17_5729 : Panels.Entry := ⟨((-235,70,70),(-98,-190,-139),(-14,155,-202)),4,2,5⟩
/-- Rotation entry 5730 in the three-prime certificates modulo 17. -/
def o17_5730 : Panels.Entry := ⟨((85,170,170),(142,-181,110),(-194,-58,155)),4,4,12⟩
/-- Rotation entry 5731 in the three-prime certificates modulo 17. -/
def o17_5731 : Panels.Entry := ⟨((-255,0,0),(0,255,0),(0,0,255)),0,0,0⟩
/-- Rotation entry 5732 in the three-prime certificates modulo 17. -/
def o17_5732 : Panels.Entry := ⟨((-153,-204,0),(0,0,-255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 5733 in the three-prime certificates modulo 17. -/
def o17_5733 : Panels.Entry := ⟨((-155,58,194),(-170,-170,-85),(-110,181,-142)),2,5,8⟩
/-- Rotation entry 5734 in the three-prime certificates modulo 17. -/
def o17_5734 : Panels.Entry := ⟨((5,230,-110),(250,-26,-43),(50,107,226)),2,5,5⟩
/-- Rotation entry 5735 in the three-prime certificates modulo 17. -/
def o17_5735 : Panels.Entry := ⟨((-135,180,120),(72,-96,225),(-204,-153,0)),0,4,9⟩
/-- Rotation entry 5736 in the three-prime certificates modulo 17. -/
def o17_5736 : Panels.Entry := ⟨((-203,50,146),(10,245,-70),(154,50,197)),4,2,13⟩
/-- Rotation entry 5737 in the three-prime certificates modulo 17. -/
def o17_5737 : Panels.Entry := ⟨((-187,-134,-110),(170,-110,-155),(-34,187,-170)),4,4,17⟩
/-- Rotation entry 5738 in the three-prime certificates modulo 17. -/
def o17_5738 : Panels.Entry := ⟨((-85,-170,170),(170,-170,-85),(-170,-85,-170)),3,0,0⟩
/-- Rotation entry 5739 in the three-prime certificates modulo 17. -/
def o17_5739 : Panels.Entry := ⟨((-85,-170,-170),(-34,187,-170),(-238,34,85)),4,4,0⟩
/-- Rotation entry 5740 in the three-prime certificates modulo 17. -/
def o17_5740 : Panels.Entry := ⟨((-135,-216,12),(180,-120,-135),(-120,63,-216)),0,5,7⟩
/-- Rotation entry 5741 in the three-prime certificates modulo 17. -/
def o17_5741 : Panels.Entry := ⟨((-225,-72,-96),(0,-204,153),(120,-135,-180)),0,5,12⟩
/-- Rotation entry 5742 in the three-prime certificates modulo 17. -/
def o17_5742 : Panels.Entry := ⟨((-155,170,110),(-58,-170,181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 5743 in the three-prime certificates modulo 17. -/
def o17_5743 : Panels.Entry := ⟨((-85,34,238),(170,187,34),(170,-170,85)),4,6,0⟩
/-- Rotation entry 5744 in the three-prime certificates modulo 17. -/
def o17_5744 : Panels.Entry := ⟨((-245,-70,-10),(-50,197,-154),(-50,146,203)),4,5,10⟩
/-- Rotation entry 5745 in the three-prime certificates modulo 17. -/
def o17_5745 : Panels.Entry := ⟨((85,170,-170),(238,-85,34),(34,170,187)),3,2,0⟩
/-- Rotation entry 5746 in the three-prime certificates modulo 17. -/
def o17_5746 : Panels.Entry := ⟨((-187,34,-170),(34,-238,-85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 5747 in the three-prime certificates modulo 17. -/
def o17_5747 : Panels.Entry := ⟨((-155,-110,-170),(190,-5,-170),(-70,230,-85)),1,0,4⟩
/-- Rotation entry 5748 in the three-prime certificates modulo 17. -/
def o17_5748 : Panels.Entry := ⟨((-235,-70,-70),(70,-245,10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 5749 in the three-prime certificates modulo 17. -/
def o17_5749 : Panels.Entry := ⟨((-231,-108,0),(108,-231,0),(0,0,-255)),0,1,4⟩
/-- Rotation entry 5750 in the three-prime certificates modulo 17. -/
def o17_5750 : Panels.Entry := ⟨((-153,204,0),(180,135,120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 5751 in the three-prime certificates modulo 17. -/
def o17_5751 : Panels.Entry := ⟨((-255,0,0),(0,-108,231),(0,-231,-108)),0,5,18⟩
/-- Rotation entry 5752 in the three-prime certificates modulo 17. -/
def o17_5752 : Panels.Entry := ⟨((-245,70,10),(50,146,203),(-50,-197,154)),1,5,15⟩
/-- Rotation entry 5753 in the three-prime certificates modulo 17. -/
def o17_5753 : Panels.Entry := ⟨((-59,238,-70),(70,85,230),(-238,-34,85)),2,1,2⟩
/-- Rotation entry 5754 in the three-prime certificates modulo 17. -/
def o17_5754 : Panels.Entry := ⟨((-133,-70,-206),(106,190,-133),(-190,155,70)),2,3,8⟩
/-- Rotation entry 5755 in the three-prime certificates modulo 17. -/
def o17_5755 : Panels.Entry := ⟨((-139,-190,-98),(70,70,-235),(-202,155,-14)),2,3,11⟩
/-- Rotation entry 5756 in the three-prime certificates modulo 17. -/
def o17_5756 : Panels.Entry := ⟨((-181,-142,-110),(170,-85,-170),(-58,194,-155)),2,4,13⟩
/-- Rotation entry 5757 in the three-prime certificates modulo 17. -/
def o17_5757 : Panels.Entry := ⟨((-245,-70,10),(62,-230,-91),(-34,85,-238)),3,3,9⟩
/-- Rotation entry 5758 in the three-prime certificates modulo 17. -/
def o17_5758 : Panels.Entry := ⟨((-187,-34,-170),(-34,-238,85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 5759 in the three-prime certificates modulo 17. -/
def o17_5759 : Panels.Entry := ⟨((-225,120,0),(0,0,255),(-120,-225,0)),0,0,4⟩
/-- Rotation entry 5760 in the three-prime certificates modulo 17. -/
def o17_5760 : Panels.Entry := ⟨((-181,170,58),(110,170,-155),(142,85,194)),2,3,3⟩
/-- Rotation entry 5761 in the three-prime certificates modulo 17. -/
def o17_5761 : Panels.Entry := ⟨((-85,70,230),(34,-238,85),(-238,-59,-70)),3,1,17⟩
/-- Rotation entry 5762 in the three-prime certificates modulo 17. -/
def o17_5762 : Panels.Entry := ⟨((-235,70,-70),(14,-155,-202),(98,190,-139)),3,3,6⟩
/-- Rotation entry 5763 in the three-prime certificates modulo 17. -/
def o17_5763 : Panels.Entry := ⟨((85,170,-170),(194,58,155),(-142,181,110)),3,4,11⟩
/-- Rotation entry 5764 in the three-prime certificates modulo 17. -/
def o17_5764 : Panels.Entry := ⟨((85,34,-238),(170,170,85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 5765 in the three-prime certificates modulo 17. -/
def o17_5765 : Panels.Entry := ⟨((-187,-170,-34),(-34,85,-238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 5766 in the three-prime certificates modulo 17. -/
def o17_5766 : Panels.Entry := ⟨((43,110,-226),(-26,230,107),(-250,-5,-50)),4,2,14⟩
/-- Rotation entry 5767 in the three-prime certificates modulo 17. -/
def o17_5767 : Panels.Entry := ⟨((-139,70,202),(190,-70,155),(-98,-235,14)),4,3,7⟩
/-- Rotation entry 5768 in the three-prime certificates modulo 17. -/
def o17_5768 : Panels.Entry := ⟨((-177,180,36),(-180,-180,15),(36,-15,252)),0,3,12⟩
/-- Rotation entry 5769 in the three-prime certificates modulo 17. -/
def o17_5769 : Panels.Entry := ⟨((5,-110,-230),(190,155,-70),(-170,170,-85)),4,0,6⟩
/-- Rotation entry 5770 in the three-prime certificates modulo 17. -/
def o17_5770 : Panels.Entry := ⟨((-85,-170,-170),(230,-110,-5),(70,155,-190)),4,0,12⟩
/-- Rotation entry 5771 in the three-prime certificates modulo 17. -/
def o17_5771 : Panels.Entry := ⟨((-135,-120,-180),(72,-225,96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 5772 in the three-prime certificates modulo 17. -/
def o17_5772 : Panels.Entry := ⟨((-85,230,-70),(238,70,-59),(34,85,238)),1,3,17⟩
/-- Rotation entry 5773 in the three-prime certificates modulo 17. -/
def o17_5773 : Panels.Entry := ⟨((5,170,-190),(250,34,37),(-50,187,166)),1,5,2⟩
/-- Rotation entry 5774 in the three-prime certificates modulo 17. -/
def o17_5774 : Panels.Entry := ⟨((-235,98,14),(-70,-190,155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 5775 in the three-prime certificates modulo 17. -/
def o17_5775 : Panels.Entry := ⟨((-37,34,-250),(166,-187,-50),(190,170,-5)),3,1,3⟩
/-- Rotation entry 5776 in the three-prime certificates modulo 17. -/
def o17_5776 : Panels.Entry := ⟨((-187,-50,-166),(-170,5,190),(34,-250,37)),3,2,18⟩
/-- Rotation entry 5777 in the three-prime certificates modulo 17. -/
def o17_5777 : Panels.Entry := ⟨((-155,-58,-194),(-110,-181,142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 5778 in the three-prime certificates modulo 17. -/
def o17_5778 : Panels.Entry := ⟨((-5,50,-250),(230,-107,-26),(110,226,43)),4,5,16⟩
/-- Rotation entry 5779 in the three-prime certificates modulo 17. -/
def o17_5779 : Panels.Entry := ⟨((-5,110,-230),(-170,170,85),(-190,-155,-70)),3,0,5⟩
/-- Rotation entry 5780 in the three-prime certificates modulo 17. -/
def o17_5780 : Panels.Entry := ⟨((-225,0,-120),(72,-204,-135),(96,153,-180)),0,1,2⟩
/-- Rotation entry 5781 in the three-prime certificates modulo 17. -/
def o17_5781 : Panels.Entry := ⟨((-153,0,-204),(-180,-120,135),(96,-225,-72)),0,2,5⟩
/-- Rotation entry 5782 in the three-prime certificates modulo 17. -/
def o17_5782 : Panels.Entry := ⟨((-43,26,-250),(-110,-230,-5),(226,-107,-50)),1,1,14⟩
/-- Rotation entry 5783 in the three-prime certificates modulo 17. -/
def o17_5783 : Panels.Entry := ⟨((155,190,-70),(-14,98,235),(-202,139,-70)),3,1,10⟩
/-- Rotation entry 5784 in the three-prime certificates modulo 17. -/
def o17_5784 : Panels.Entry := ⟨((-135,120,-180),(-120,135,180),(-180,-180,15)),0,0,12⟩
/-- Rotation entry 5785 in the three-prime certificates modulo 17. -/
def o17_5785 : Panels.Entry := ⟨((-187,110,134),(-170,-155,-110),(-34,170,-187)),1,2,18⟩
/-- Rotation entry 5786 in the three-prime certificates modulo 17. -/
def o17_5786 : Panels.Entry := ⟨((-43,226,110),(26,-107,230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 5787 in the three-prime certificates modulo 17. -/
def o17_5787 : Panels.Entry := ⟨((-245,50,-50),(10,203,154),(-70,-146,197)),3,5,7⟩
/-- Rotation entry 5788 in the three-prime certificates modulo 17. -/
def o17_5788 : Panels.Entry := ⟨((-85,170,170),(-82,-190,149),(-226,5,-118)),1,2,13⟩
/-- Rotation entry 5789 in the three-prime certificates modulo 17. -/
def o17_5789 : Panels.Entry := ⟨((-187,-170,34),(134,-110,187),(-110,155,170)),4,2,4⟩
/-- Rotation entry 5790 in the three-prime certificates modulo 17. -/
def o17_5790 : Panels.Entry := ⟨((-187,-110,-134),(34,170,-187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 5791 in the three-prime certificates modulo 17. -/
def o17_5791 : Panels.Entry := ⟨((-245,10,70),(-10,245,-70),(70,70,235)),1,0,12⟩
/-- Rotation entry 5792 in the three-prime certificates modulo 17. -/
def o17_5792 : Panels.Entry := ⟨((-5,-230,110),(170,-85,-170),(-190,-70,-155)),2,0,5⟩
/-- Rotation entry 5793 in the three-prime certificates modulo 17. -/
def o17_5793 : Panels.Entry := ⟨((-245,10,-70),(-10,245,70),(-70,-70,235)),2,0,11⟩
/-- Rotation entry 5794 in the three-prime certificates modulo 17. -/
def o17_5794 : Panels.Entry := ⟨((-135,-180,120),(216,-120,63),(-12,-135,-216)),0,2,15⟩
/-- Rotation entry 5795 in the three-prime certificates modulo 17. -/
def o17_5795 : Panels.Entry := ⟨((-91,-238,-10),(-62,34,-245),(-230,85,70)),1,1,2⟩
/-- Rotation entry 5796 in the three-prime certificates modulo 17. -/
def o17_5796 : Panels.Entry := ⟨((-187,-34,170),(110,170,155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 5797 in the three-prime certificates modulo 17. -/
def o17_5797 : Panels.Entry := ⟨((-85,-238,34),(70,-59,-238),(-230,70,-85)),2,6,1⟩
/-- Rotation entry 5798 in the three-prime certificates modulo 17. -/
def o17_5798 : Panels.Entry := ⟨((15,180,180),(36,-180,177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 5799 in the three-prime certificates modulo 17. -/
def o17_5799 : Panels.Entry := ⟨((43,110,226),(-250,-5,50),(-26,230,-107)),3,3,13⟩
/-- Rotation entry 5800 in the three-prime certificates modulo 17. -/
def o17_5800 : Panels.Entry := ⟨((85,-34,238),(-230,-85,70),(-70,238,59)),3,5,2⟩
/-- Rotation entry 5801 in the three-prime certificates modulo 17. -/
def o17_5801 : Panels.Entry := ⟨((-91,238,10),(62,34,-245),(230,85,70)),4,4,3⟩
/-- Rotation entry 5802 in the three-prime certificates modulo 17. -/
def o17_5802 : Panels.Entry := ⟨((85,194,-142),(170,-155,-110),(170,58,181)),4,6,18⟩
/-- Rotation entry 5803 in the three-prime certificates modulo 17. -/
def o17_5803 : Panels.Entry := ⟨((43,250,26),(-110,-5,230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 5804 in the three-prime certificates modulo 17. -/
def o17_5804 : Panels.Entry := ⟨((155,202,14),(-70,70,-235),(-190,139,98)),3,6,14⟩
/-- Rotation entry 5805 in the three-prime certificates modulo 17. -/
def o17_5805 : Panels.Entry := ⟨((135,204,72),(120,0,-225),(180,-153,96)),0,5,2⟩
/-- Rotation entry 5806 in the three-prime certificates modulo 17. -/
def o17_5806 : Panels.Entry := ⟨((-197,70,146),(-154,-10,-203),(50,245,-50)),2,3,10⟩
/-- Rotation entry 5807 in the three-prime certificates modulo 17. -/
def o17_5807 : Panels.Entry := ⟨((43,226,110),(250,-50,5),(-26,-107,230)),2,4,10⟩
/-- Rotation entry 5808 in the three-prime certificates modulo 17. -/
def o17_5808 : Panels.Entry := ⟨((155,14,202),(-190,98,139),(70,235,-70)),2,5,16⟩
/-- Rotation entry 5809 in the three-prime certificates modulo 17. -/
def o17_5809 : Panels.Entry := ⟨((155,202,-14),(190,-139,98),(-70,70,235)),4,5,13⟩
/-- Rotation entry 5810 in the three-prime certificates modulo 17. -/
def o17_5810 : Panels.Entry := ⟨((-187,170,34),(-110,-155,170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 5811 in the three-prime certificates modulo 17. -/
def o17_5811 : Panels.Entry := ⟨((5,170,190),(230,-85,70),(-110,-170,155)),2,0,3⟩
/-- Rotation entry 5812 in the three-prime certificates modulo 17. -/
def o17_5812 : Panels.Entry := ⟨((149,118,170),(190,5,-170),(82,-226,85)),3,4,1⟩
/-- Rotation entry 5813 in the three-prime certificates modulo 17. -/
def o17_5813 : Panels.Entry := ⟨((-85,82,226),(-170,-190,5),(-170,149,-118)),4,5,18⟩
/-- Rotation entry 5814 in the three-prime certificates modulo 17. -/
def o17_5814 : Panels.Entry := ⟨((-85,170,-170),(-82,-190,-149),(226,-5,-118)),2,3,14⟩
/-- Rotation entry 5815 in the three-prime certificates modulo 17. -/
def o17_5815 : Panels.Entry := ⟨((187,170,34),(110,-155,170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 5816 in the three-prime certificates modulo 17. -/
def o17_5816 : Panels.Entry := ⟨((203,146,-50),(-10,-70,-245),(154,-197,50)),2,4,16⟩
/-- Rotation entry 5817 in the three-prime certificates modulo 17. -/
def o17_5817 : Panels.Entry := ⟨((-85,230,70),(-34,62,-245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 5818 in the three-prime certificates modulo 17. -/
def o17_5818 : Panels.Entry := ⟨((-155,190,-70),(-170,-170,-85),(110,5,-230)),2,0,15⟩
/-- Rotation entry 5819 in the three-prime certificates modulo 17. -/
def o17_5819 : Panels.Entry := ⟨((225,-72,-96),(120,135,180),(0,204,-153)),0,5,13⟩
/-- Rotation entry 5820 in the three-prime certificates modulo 17. -/
def o17_5820 : Panels.Entry := ⟨((85,170,170),(226,5,-118),(-82,190,-149)),4,3,12⟩
/-- Rotation entry 5821 in the three-prime certificates modulo 17. -/
def o17_5821 : Panels.Entry := ⟨((245,34,-62),(-10,238,91),(-70,85,-230)),4,6,2⟩
/-- Rotation entry 5822 in the three-prime certificates modulo 17. -/
def o17_5822 : Panels.Entry := ⟨((85,230,-70),(34,-85,-238),(238,-70,59)),4,2,17⟩
/-- Rotation entry 5823 in the three-prime certificates modulo 17. -/
def o17_5823 : Panels.Entry := ⟨((-37,166,190),(34,-187,170),(-250,-50,-5)),4,4,16⟩
/-- Rotation entry 5824 in the three-prime certificates modulo 17. -/
def o17_5824 : Panels.Entry := ⟨((-85,226,82),(170,-5,190),(-170,-118,149)),4,6,17⟩
/-- Rotation entry 5825 in the three-prime certificates modulo 17. -/
def o17_5825 : Panels.Entry := ⟨((-155,170,-110),(-190,-170,5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 5826 in the three-prime certificates modulo 17. -/
def o17_5826 : Panels.Entry := ⟨((5,226,-118),(190,-82,-149),(170,85,170)),3,6,12⟩
/-- Rotation entry 5827 in the three-prime certificates modulo 17. -/
def o17_5827 : Panels.Entry := ⟨((85,238,-34),(230,-91,-62),(-70,-10,-245)),2,6,7⟩
/-- Rotation entry 5828 in the three-prime certificates modulo 17. -/
def o17_5828 : Panels.Entry := ⟨((-245,62,-34),(-70,-230,85),(10,-91,-238)),4,5,1⟩
/-- Rotation entry 5829 in the three-prime certificates modulo 17. -/
def o17_5829 : Panels.Entry := ⟨((5,22,-254),(110,229,22),(-230,110,5)),4,5,12⟩
/-- Rotation entry 5830 in the three-prime certificates modulo 17. -/
def o17_5830 : Panels.Entry := ⟨((-5,170,190),(118,170,-149),(-226,85,-82)),3,3,2⟩
/-- Rotation entry 5831 in the three-prime certificates modulo 17. -/
def o17_5831 : Panels.Entry := ⟨((-155,-70,-190),(190,-133,-106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 5832 in the three-prime certificates modulo 17. -/
def o17_5832 : Panels.Entry := ⟨((85,-70,-230),(170,-155,110),(170,190,5)),3,0,17⟩
/-- Rotation entry 5833 in the three-prime certificates modulo 17. -/
def o17_5833 : Panels.Entry := ⟨((85,238,34),(170,-34,-187),(170,-85,170)),1,5,0⟩
/-- Rotation entry 5834 in the three-prime certificates modulo 17. -/
def o17_5834 : Panels.Entry := ⟨((5,226,118),(170,85,-170),(190,-82,149)),4,5,11⟩
/-- Rotation entry 5835 in the three-prime certificates modulo 17. -/
def o17_5835 : Panels.Entry := ⟨((153,0,204),(-96,-225,72),(-180,120,135)),0,2,7⟩
/-- Rotation entry 5836 in the three-prime certificates modulo 17. -/
def o17_5836 : Panels.Entry := ⟨((-135,-72,204),(-180,-96,-153),(-120,225,0)),0,5,1⟩
/-- Rotation entry 5837 in the three-prime certificates modulo 17. -/
def o17_5837 : Panels.Entry := ⟨((15,-36,252),(-180,-180,-15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 5838 in the three-prime certificates modulo 17. -/
def o17_5838 : Panels.Entry := ⟨((-85,238,34),(70,59,-238),(230,70,85)),4,5,4⟩
/-- Rotation entry 5839 in the three-prime certificates modulo 17. -/
def o17_5839 : Panels.Entry := ⟨((-245,-10,70),(-50,203,-146),(50,154,197)),3,5,14⟩
/-- Rotation entry 5840 in the three-prime certificates modulo 17. -/
def o17_5840 : Panels.Entry := ⟨((-149,-170,118),(82,85,226),(190,-170,-5)),1,2,3⟩
/-- Rotation entry 5841 in the three-prime certificates modulo 17. -/
def o17_5841 : Panels.Entry := ⟨((-85,-238,-34),(-230,70,85),(70,-59,238)),1,5,1⟩
/-- Rotation entry 5842 in the three-prime certificates modulo 17. -/
def o17_5842 : Panels.Entry := ⟨((155,-190,-70),(70,133,-206),(-190,-106,-133)),1,5,16⟩
/-- Rotation entry 5843 in the three-prime certificates modulo 17. -/
def o17_5843 : Panels.Entry := ⟨((-133,-106,190),(70,190,155),(206,-133,70)),2,4,9⟩
/-- Rotation entry 5844 in the three-prime certificates modulo 17. -/
def o17_5844 : Panels.Entry := ⟨((-5,-254,-22),(-110,22,-229),(-230,-5,110)),2,5,9⟩
/-- Rotation entry 5845 in the three-prime certificates modulo 17. -/
def o17_5845 : Panels.Entry := ⟨((155,-70,190),(190,133,-106),(70,-206,-133)),2,5,13⟩
/-- Rotation entry 5846 in the three-prime certificates modulo 17. -/
def o17_5846 : Panels.Entry := ⟨((-85,-170,170),(82,149,190),(226,-118,-5)),3,4,16⟩
/-- Rotation entry 5847 in the three-prime certificates modulo 17. -/
def o17_5847 : Panels.Entry := ⟨((85,-238,34),(70,-10,-245),(-230,-91,-62)),3,6,6⟩
/-- Rotation entry 5848 in the three-prime certificates modulo 17. -/
def o17_5848 : Panels.Entry := ⟨((-59,-70,238),(-238,85,-34),(70,230,85)),3,2,1⟩
/-- Rotation entry 5849 in the three-prime certificates modulo 17. -/
def o17_5849 : Panels.Entry := ⟨((85,-70,230),(238,-10,-91),(-34,-245,-62)),4,2,18⟩
/-- Rotation entry 5850 in the three-prime certificates modulo 17. -/
def o17_5850 : Panels.Entry := ⟨((-85,-226,-82),(-170,118,-149),(-170,-5,190)),1,6,17⟩
/-- Rotation entry 5851 in the three-prime certificates modulo 17. -/
def o17_5851 : Panels.Entry := ⟨((-63,-120,-216),(-120,-180,135),(216,-135,12)),0,3,9⟩
/-- Rotation entry 5852 in the three-prime certificates modulo 17. -/
def o17_5852 : Panels.Entry := ⟨((-229,-110,-22),(-22,-5,254),(110,-230,5)),3,2,12⟩
/-- Rotation entry 5853 in the three-prime certificates modulo 17. -/
def o17_5853 : Panels.Entry := ⟨((-155,-170,-110),(-190,170,5),(-70,-85,230)),1,0,3⟩
/-- Rotation entry 5854 in the three-prime certificates modulo 17. -/
def o17_5854 : Panels.Entry := ⟨((-135,-180,-120),(-204,153,0),(-72,-96,225)),0,1,16⟩
/-- Rotation entry 5855 in the three-prime certificates modulo 17. -/
def o17_5855 : Panels.Entry := ⟨((-225,-120,0),(-72,135,204),(96,-180,153)),0,2,1⟩
/-- Rotation entry 5856 in the three-prime certificates modulo 17. -/
def o17_5856 : Panels.Entry := ⟨((5,-22,254),(-230,-110,-5),(110,-229,-22)),1,5,13⟩
/-- Rotation entry 5857 in the three-prime certificates modulo 17. -/
def o17_5857 : Panels.Entry := ⟨((-155,-110,170),(-194,142,-85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 5858 in the three-prime certificates modulo 17. -/
def o17_5858 : Panels.Entry := ⟨((-85,-226,82),(-170,118,149),(170,5,190)),2,5,18⟩
/-- Rotation entry 5859 in the three-prime certificates modulo 17. -/
def o17_5859 : Panels.Entry := ⟨((155,-110,170),(-110,134,187),(-170,-187,34)),3,5,1⟩
/-- Rotation entry 5860 in the three-prime certificates modulo 17. -/
def o17_5860 : Panels.Entry := ⟨((245,10,70),(-34,238,85),(-62,-91,230)),4,1,13⟩
/-- Rotation entry 5861 in the three-prime certificates modulo 17. -/
def o17_5861 : Panels.Entry := ⟨((85,-170,170),(230,5,-110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 5862 in the three-prime certificates modulo 17. -/
def o17_5862 : Panels.Entry := ⟨((187,-170,-34),(50,5,250),(-166,-190,37)),2,2,6⟩
/-- Rotation entry 5863 in the three-prime certificates modulo 17. -/
def o17_5863 : Panels.Entry := ⟨((149,-170,-118),(82,-85,226),(-190,-170,5)),3,2,3⟩
/-- Rotation entry 5864 in the three-prime certificates modulo 17. -/
def o17_5864 : Panels.Entry := ⟨((-187,-170,34),(134,-110,187),(110,-155,-170)),4,2,4⟩
/-- Rotation entry 5865 in the three-prime certificates modulo 17. -/
def o17_5865 : Panels.Entry := ⟨((155,14,202),(70,235,-70),(-190,98,139)),2,5,16⟩
/-- Rotation entry 5866 in the three-prime certificates modulo 17. -/
def o17_5866 : Panels.Entry := ⟨((5,-190,-170),(-226,-82,85),(118,-149,170)),2,4,1⟩
/-- Rotation entry 5867 in the three-prime certificates modulo 17. -/
def o17_5867 : Panels.Entry := ⟨((-85,-34,238),(-230,-62,-91),(70,-245,-10)),2,5,7⟩
/-- Rotation entry 5868 in the three-prime certificates modulo 17. -/
def o17_5868 : Panels.Entry := ⟨((5,-250,-50),(-230,-26,107),(110,-43,226)),2,5,12⟩
/-- Rotation entry 5869 in the three-prime certificates modulo 17. -/
def o17_5869 : Panels.Entry := ⟨((43,-250,-26),(226,50,-107),(-110,5,-230)),3,2,10⟩
/-- Rotation entry 5870 in the three-prime certificates modulo 17. -/
def o17_5870 : Panels.Entry := ⟨((155,-194,58),(-110,-142,-181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 5871 in the three-prime certificates modulo 17. -/
def o17_5871 : Panels.Entry := ⟨((5,-250,50),(-170,34,187),(190,37,166)),1,5,11⟩
/-- Rotation entry 5872 in the three-prime certificates modulo 17. -/
def o17_5872 : Panels.Entry := ⟨((187,34,170),(-50,250,5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 5873 in the three-prime certificates modulo 17. -/
def o17_5873 : Panels.Entry := ⟨((-133,-190,106),(70,-155,-190),(-206,70,-133)),2,2,14⟩
/-- Rotation entry 5874 in the three-prime certificates modulo 17. -/
def o17_5874 : Panels.Entry := ⟨((-85,-70,230),(238,-59,70),(-34,-238,-85)),1,4,18⟩
/-- Rotation entry 5875 in the three-prime certificates modulo 17. -/
def o17_5875 : Panels.Entry := ⟨((85,170,170),(230,-5,-110),(70,-190,155)),4,0,15⟩
/-- Rotation entry 5876 in the three-prime certificates modulo 17. -/
def o17_5876 : Panels.Entry := ⟨((-5,-110,230),(254,-22,-5),(-22,-229,-110)),2,4,8⟩
/-- Rotation entry 5877 in the three-prime certificates modulo 17. -/
def o17_5877 : Panels.Entry := ⟨((155,70,190),(110,-230,-5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 5878 in the three-prime certificates modulo 17. -/
def o17_5878 : Panels.Entry := ⟨((197,-146,70),(-154,-203,10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 5879 in the three-prime certificates modulo 17. -/
def o17_5879 : Panels.Entry := ⟨((-245,50,50),(70,197,146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 5880 in the three-prime certificates modulo 17. -/
def o17_5880 : Panels.Entry := ⟨((-5,-170,190),(230,-85,-70),(-110,-170,-155)),1,0,2⟩
/-- Rotation entry 5881 in the three-prime certificates modulo 17. -/
def o17_5881 : Panels.Entry := ⟨((-155,-190,70),(110,-5,230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 5882 in the three-prime certificates modulo 17. -/
def o17_5882 : Panels.Entry := ⟨((91,-238,10),(62,34,245),(-230,-85,70)),3,4,2⟩
/-- Rotation entry 5883 in the three-prime certificates modulo 17. -/
def o17_5883 : Panels.Entry := ⟨((187,-170,34),(134,110,-187),(-110,-155,-170)),1,3,1⟩
/-- Rotation entry 5884 in the three-prime certificates modulo 17. -/
def o17_5884 : Panels.Entry := ⟨((-85,-142,194),(170,110,155),(170,-181,-58)),1,5,17⟩
/-- Rotation entry 5885 in the three-prime certificates modulo 17. -/
def o17_5885 : Panels.Entry := ⟨((37,-166,190),(250,50,-5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 5886 in the three-prime certificates modulo 17. -/
def o17_5886 : Panels.Entry := ⟨((-181,-170,58),(142,-85,194),(110,-170,-155)),4,3,3⟩
/-- Rotation entry 5887 in the three-prime certificates modulo 17. -/
def o17_5887 : Panels.Entry := ⟨((85,-230,70),(170,5,-190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 5888 in the three-prime certificates modulo 17. -/
def o17_5888 : Panels.Entry := ⟨((-5,22,-254),(-230,-110,-5),(110,-229,-22)),1,5,13⟩
/-- Rotation entry 5889 in the three-prime certificates modulo 17. -/
def o17_5889 : Panels.Entry := ⟨((-5,-110,-230),(250,43,-26),(50,-226,107)),1,5,7⟩
/-- Rotation entry 5890 in the three-prime certificates modulo 17. -/
def o17_5890 : Panels.Entry := ⟨((107,-230,26),(-50,5,250),(-226,-110,-43)),3,2,7⟩
/-- Rotation entry 5891 in the three-prime certificates modulo 17. -/
def o17_5891 : Panels.Entry := ⟨((-85,34,-238),(-230,62,91),(-70,-245,-10)),3,5,6⟩
/-- Rotation entry 5892 in the three-prime certificates modulo 17. -/
def o17_5892 : Panels.Entry := ⟨((85,-226,82),(-170,5,190),(-170,-118,-149)),3,5,18⟩
/-- Rotation entry 5893 in the three-prime certificates modulo 17. -/
def o17_5893 : Panels.Entry := ⟨((-85,-170,-170),(142,110,-181),(-194,155,-58)),4,3,15⟩
/-- Rotation entry 5894 in the three-prime certificates modulo 17. -/
def o17_5894 : Panels.Entry := ⟨((-5,-250,50),(170,34,187),(190,-37,-166)),4,5,14⟩
/-- Rotation entry 5895 in the three-prime certificates modulo 17. -/
def o17_5895 : Panels.Entry := ⟨((-203,-10,-154),(-50,245,50),(-146,-70,197)),4,2,16⟩
/-- Rotation entry 5896 in the three-prime certificates modulo 17. -/
def o17_5896 : Panels.Entry := ⟨((-5,-254,22),(110,-22,-229),(-230,-5,-110)),1,6,10⟩
/-- Rotation entry 5897 in the three-prime certificates modulo 17. -/
def o17_5897 : Panels.Entry := ⟨((-149,-82,-190),(170,85,-170),(-118,226,-5)),4,1,7⟩
/-- Rotation entry 5898 in the three-prime certificates modulo 17. -/
def o17_5898 : Panels.Entry := ⟨((-155,-194,-58),(-110,142,-181),(-170,85,170)),2,6,5⟩
/-- Rotation entry 5899 in the three-prime certificates modulo 17. -/
def o17_5899 : Panels.Entry := ⟨((-85,-170,170),(-226,-5,-118),(-82,190,149)),3,2,11⟩
/-- Rotation entry 5900 in the three-prime certificates modulo 17. -/
def o17_5900 : Panels.Entry := ⟨((107,-50,226),(26,250,43),(-230,5,110)),4,2,15⟩
/-- Rotation entry 5901 in the three-prime certificates modulo 17. -/
def o17_5901 : Panels.Entry := ⟨((-133,-70,206),(190,-155,70),(-106,-190,-133)),1,2,7⟩
/-- Rotation entry 5902 in the three-prime certificates modulo 17. -/
def o17_5902 : Panels.Entry := ⟨((-197,-70,-146),(-50,245,-50),(-154,10,203)),3,2,15⟩
/-- Rotation entry 5903 in the three-prime certificates modulo 17. -/
def o17_5903 : Panels.Entry := ⟨((149,-82,190),(170,-85,-170),(118,226,5)),2,4,5⟩
/-- Rotation entry 5904 in the three-prime certificates modulo 17. -/
def o17_5904 : Panels.Entry := ⟨((-149,-82,190),(-118,226,5),(170,85,170)),3,1,8⟩
/-- Rotation entry 5905 in the three-prime certificates modulo 17. -/
def o17_5905 : Panels.Entry := ⟨((203,154,-10),(146,-197,-70),(50,-50,245)),3,1,13⟩
/-- Rotation entry 5906 in the three-prime certificates modulo 17. -/
def o17_5906 : Panels.Entry := ⟨((139,-70,202),(190,-70,-155),(-98,-235,-14)),3,2,8⟩
/-- Rotation entry 5907 in the three-prime certificates modulo 17. -/
def o17_5907 : Panels.Entry := ⟨((197,154,50),(146,-203,50),(-70,10,245)),3,4,6⟩
/-- Rotation entry 5908 in the three-prime certificates modulo 17. -/
def o17_5908 : Panels.Entry := ⟨((-133,106,190),(-70,190,-155),(206,133,70)),4,1,15⟩
/-- Rotation entry 5909 in the three-prime certificates modulo 17. -/
def o17_5909 : Panels.Entry := ⟨((-5,230,110),(22,110,-229),(254,-5,22)),4,2,7⟩
/-- Rotation entry 5910 in the three-prime certificates modulo 17. -/
def o17_5910 : Panels.Entry := ⟨((107,-50,226),(-26,-250,-43),(-230,5,110)),4,2,15⟩
/-- Rotation entry 5911 in the three-prime certificates modulo 17. -/
def o17_5911 : Panels.Entry := ⟨((-39,0,252),(0,-255,0),(-252,0,-39)),0,3,3⟩
/-- Rotation entry 5912 in the three-prime certificates modulo 17. -/
def o17_5912 : Panels.Entry := ⟨((-85,-34,238),(-70,-238,-59),(-230,85,-70)),2,5,3⟩
/-- Rotation entry 5913 in the three-prime certificates modulo 17. -/
def o17_5913 : Panels.Entry := ⟨((-187,34,170),(-166,37,-190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 5914 in the three-prime certificates modulo 17. -/
def o17_5914 : Panels.Entry := ⟨((-245,-50,50),(-70,146,-197),(-10,203,154)),2,5,6⟩
/-- Rotation entry 5915 in the three-prime certificates modulo 17. -/
def o17_5915 : Panels.Entry := ⟨((-5,110,230),(254,22,-5),(22,-229,110)),4,1,6⟩
/-- Rotation entry 5916 in the three-prime certificates modulo 17. -/
def o17_5916 : Panels.Entry := ⟨((85,-142,194),(-170,-181,-58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 5917 in the three-prime certificates modulo 17. -/
def o17_5917 : Panels.Entry := ⟨((5,-118,226),(-170,-170,-85),(190,-149,-82)),2,5,15⟩
/-- Rotation entry 5918 in the three-prime certificates modulo 17. -/
def o17_5918 : Panels.Entry := ⟨((-15,-180,-180),(180,-135,120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 5919 in the three-prime certificates modulo 17. -/
def o17_5919 : Panels.Entry := ⟨((5,50,-250),(-250,50,5),(-50,-245,-50)),1,0,9⟩
/-- Rotation entry 5920 in the three-prime certificates modulo 17. -/
def o17_5920 : Panels.Entry := ⟨((155,-70,-190),(170,-85,170),(110,230,5)),1,0,14⟩
/-- Rotation entry 5921 in the three-prime certificates modulo 17. -/
def o17_5921 : Panels.Entry := ⟨((245,70,10),(62,-230,91),(34,-85,-238)),4,2,10⟩
/-- Rotation entry 5922 in the three-prime certificates modulo 17. -/
def o17_5922 : Panels.Entry := ⟨((-5,170,-190),(50,187,166),(-250,34,37)),4,5,3⟩
/-- Rotation entry 5923 in the three-prime certificates modulo 17. -/
def o17_5923 : Panels.Entry := ⟨((5,190,-170),(50,166,187),(-250,37,34)),4,6,4⟩
/-- Rotation entry 5924 in the three-prime certificates modulo 17. -/
def o17_5924 : Panels.Entry := ⟨((-85,-34,-238),(230,62,-91),(-70,245,-10)),1,6,8⟩
/-- Rotation entry 5925 in the three-prime certificates modulo 17. -/
def o17_5925 : Panels.Entry := ⟨((85,-142,-194),(170,181,-58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 5926 in the three-prime certificates modulo 17. -/
def o17_5926 : Panels.Entry := ⟨((-91,-62,-230),(-238,34,85),(-10,-245,70)),4,4,13⟩
/-- Rotation entry 5927 in the three-prime certificates modulo 17. -/
def o17_5927 : Panels.Entry := ⟨((91,-10,-238),(-230,-70,-85),(62,-245,34)),4,3,4⟩
/-- Rotation entry 5928 in the three-prime certificates modulo 17. -/
def o17_5928 : Panels.Entry := ⟨((5,-230,-110),(50,-107,226),(250,26,-43)),4,6,7⟩
/-- Rotation entry 5929 in the three-prime certificates modulo 17. -/
def o17_5929 : Panels.Entry := ⟨((107,-50,-226),(230,-5,110),(26,250,-43)),3,3,16⟩
/-- Rotation entry 5930 in the three-prime certificates modulo 17. -/
def o17_5930 : Panels.Entry := ⟨((-149,-170,-118),(190,-170,5),(82,85,-226)),2,3,2⟩
/-- Rotation entry 5931 in the three-prime certificates modulo 17. -/
def o17_5931 : Panels.Entry := ⟨((135,-12,-216),(120,216,63),(-180,135,-120)),0,5,5⟩
/-- Rotation entry 5932 in the three-prime certificates modulo 17. -/
def o17_5932 : Panels.Entry := ⟨((107,50,-226),(230,5,110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 5933 in the three-prime certificates modulo 17. -/
def o17_5933 : Panels.Entry := ⟨((-5,-170,-190),(250,34,-37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 5934 in the three-prime certificates modulo 17. -/
def o17_5934 : Panels.Entry := ⟨((-37,190,-166),(34,170,187),(250,5,-50)),3,2,13⟩
/-- Rotation entry 5935 in the three-prime certificates modulo 17. -/
def o17_5935 : Panels.Entry := ⟨((187,34,-170),(166,37,190),(-50,250,-5)),1,4,5⟩
/-- Rotation entry 5936 in the three-prime certificates modulo 17. -/
def o17_5936 : Panels.Entry := ⟨((181,110,-142),(58,155,194),(-170,170,-85)),4,2,9⟩
/-- Rotation entry 5937 in the three-prime certificates modulo 17. -/
def o17_5937 : Panels.Entry := ⟨((-149,-190,-82),(170,-170,85),(118,5,-226)),4,2,6⟩
/-- Rotation entry 5938 in the three-prime certificates modulo 17. -/
def o17_5938 : Panels.Entry := ⟨((177,36,-180),(-36,252,15),(-180,-15,-180)),0,1,9⟩
/-- Rotation entry 5939 in the three-prime certificates modulo 17. -/
def o17_5939 : Panels.Entry := ⟨((181,142,-110),(-58,194,155),(-170,85,-170)),1,4,14⟩
/-- Rotation entry 5940 in the three-prime certificates modulo 17. -/
def o17_5940 : Panels.Entry := ⟨((-133,70,-206),(-106,190,133),(-190,-155,70)),4,3,6⟩
/-- Rotation entry 5941 in the three-prime certificates modulo 17. -/
def o17_5941 : Panels.Entry := ⟨((-155,-70,-190),(190,-133,-106),(-70,-206,133)),4,6,11⟩
/-- Rotation entry 5942 in the three-prime certificates modulo 17. -/
def o17_5942 : Panels.Entry := ⟨((-85,-82,-226),(170,149,-118),(-170,190,-5)),1,5,18⟩
/-- Rotation entry 5943 in the three-prime certificates modulo 17. -/
def o17_5943 : Panels.Entry := ⟨((-245,70,10),(34,85,238),(62,230,-91)),1,3,15⟩
/-- Rotation entry 5944 in the three-prime certificates modulo 17. -/
def o17_5944 : Panels.Entry := ⟨((155,58,194),(-170,170,85),(-110,-181,142)),3,5,5⟩
/-- Rotation entry 5945 in the three-prime certificates modulo 17. -/
def o17_5945 : Panels.Entry := ⟨((225,72,96),(0,-204,153),(120,-135,-180)),0,5,12⟩
/-- Rotation entry 5946 in the three-prime certificates modulo 17. -/
def o17_5946 : Panels.Entry := ⟨((225,96,-72),(0,-153,-204),(120,-180,135)),0,5,16⟩
/-- Rotation entry 5947 in the three-prime certificates modulo 17. -/
def o17_5947 : Panels.Entry := ⟨((-5,110,-230),(-254,-22,-5),(-22,229,110)),3,1,5⟩
/-- Rotation entry 5948 in the three-prime certificates modulo 17. -/
def o17_5948 : Panels.Entry := ⟨((37,34,250),(-190,170,5),(-166,-187,50)),1,4,3⟩
/-- Rotation entry 5949 in the three-prime certificates modulo 17. -/
def o17_5949 : Panels.Entry := ⟨((133,190,-106),(-206,70,-133),(-70,155,190)),2,2,14⟩
/-- Rotation entry 5950 in the three-prime certificates modulo 17. -/
def o17_5950 : Panels.Entry := ⟨((37,-34,-250),(-190,-170,-5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 5951 in the three-prime certificates modulo 17. -/
def o17_5951 : Panels.Entry := ⟨((43,-250,26),(110,-5,-230),(226,50,107)),4,3,9⟩
/-- Rotation entry 5952 in the three-prime certificates modulo 17. -/
def o17_5952 : Panels.Entry := ⟨((177,-180,36),(180,180,15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 5953 in the three-prime certificates modulo 17. -/
def o17_5953 : Panels.Entry := ⟨((43,26,250),(-226,-107,50),(110,-230,5)),3,4,12⟩
/-- Rotation entry 5954 in the three-prime certificates modulo 17. -/
def o17_5954 : Panels.Entry := ⟨((-85,-70,-230),(-238,59,70),(-34,-238,85)),2,4,17⟩
/-- Rotation entry 5955 in the three-prime certificates modulo 17. -/
def o17_5955 : Panels.Entry := ⟨((133,-70,-206),(190,155,70),(-106,190,-133)),3,2,5⟩
/-- Rotation entry 5956 in the three-prime certificates modulo 17. -/
def o17_5956 : Panels.Entry := ⟨((187,-34,170),(-110,170,155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 5957 in the three-prime certificates modulo 17. -/
def o17_5957 : Panels.Entry := ⟨((139,-202,-70),(98,-14,235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 5958 in the three-prime certificates modulo 17. -/
def o17_5958 : Panels.Entry := ⟨((203,-50,-146),(154,50,197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 5959 in the three-prime certificates modulo 17. -/
def o17_5959 : Panels.Entry := ⟨((155,170,110),(-110,187,-134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 5960 in the three-prime certificates modulo 17. -/
def o17_5960 : Panels.Entry := ⟨((245,62,-34),(10,91,238),(70,-230,85)),1,5,4⟩
/-- Rotation entry 5961 in the three-prime certificates modulo 17. -/
def o17_5961 : Panels.Entry := ⟨((85,34,-238),(-230,-62,-91),(-70,245,10)),2,5,7⟩
/-- Rotation entry 5962 in the three-prime certificates modulo 17. -/
def o17_5962 : Panels.Entry := ⟨((187,-134,-110),(-34,-187,170),(-170,-110,-155)),1,1,17⟩
/-- Rotation entry 5963 in the three-prime certificates modulo 17. -/
def o17_5963 : Panels.Entry := ⟨((181,-142,-110),(-170,-85,-170),(-58,-194,155)),3,1,12⟩
/-- Rotation entry 5964 in the three-prime certificates modulo 17. -/
def o17_5964 : Panels.Entry := ⟨((-5,-190,170),(-118,-149,-170),(-226,82,85)),4,1,4⟩
/-- Rotation entry 5965 in the three-prime certificates modulo 17. -/
def o17_5965 : Panels.Entry := ⟨((-235,-70,70),(14,-202,-155),(-98,139,-190)),2,4,7⟩
/-- Rotation entry 5966 in the three-prime certificates modulo 17. -/
def o17_5966 : Panels.Entry := ⟨((-155,110,170),(194,142,85),(58,-181,170)),4,1,1⟩
/-- Rotation entry 5967 in the three-prime certificates modulo 17. -/
def o17_5967 : Panels.Entry := ⟨((91,62,230),(10,245,-70),(-238,34,85)),4,4,13⟩
/-- Rotation entry 5968 in the three-prime certificates modulo 17. -/
def o17_5968 : Panels.Entry := ⟨((-197,50,154),(70,245,10),(146,-50,203)),3,2,6⟩
/-- Rotation entry 5969 in the three-prime certificates modulo 17. -/
def o17_5969 : Panels.Entry := ⟨((-235,-70,70),(98,-190,139),(14,155,202)),2,2,7⟩
/-- Rotation entry 5970 in the three-prime certificates modulo 17. -/
def o17_5970 : Panels.Entry := ⟨((-107,-50,-226),(26,-250,43),(-230,-5,110)),2,2,9⟩
/-- Rotation entry 5971 in the three-prime certificates modulo 17. -/
def o17_5971 : Panels.Entry := ⟨((-187,-34,-170),(134,-187,-110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 5972 in the three-prime certificates modulo 17. -/
def o17_5972 : Panels.Entry := ⟨((-245,62,-34),(70,230,-85),(10,-91,-238)),4,5,1⟩
/-- Rotation entry 5973 in the three-prime certificates modulo 17. -/
def o17_5973 : Panels.Entry := ⟨((-43,-26,250),(-226,-107,-50),(-110,230,5)),4,4,11⟩
/-- Rotation entry 5974 in the three-prime certificates modulo 17. -/
def o17_5974 : Panels.Entry := ⟨((-187,110,134),(34,-170,187),(170,155,110)),1,2,18⟩
/-- Rotation entry 5975 in the three-prime certificates modulo 17. -/
def o17_5975 : Panels.Entry := ⟨((85,170,-170),(-142,-110,-181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 5976 in the three-prime certificates modulo 17. -/
def o17_5976 : Panels.Entry := ⟨((-135,-180,-120),(-72,-96,225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 5977 in the three-prime certificates modulo 17. -/
def o17_5977 : Panels.Entry := ⟨((-245,-50,-50),(10,-203,154),(70,-146,-197)),1,6,5⟩
/-- Rotation entry 5978 in the three-prime certificates modulo 17. -/
def o17_5978 : Panels.Entry := ⟨((-91,230,-62),(238,85,-34),(-10,-70,-245)),2,3,16⟩
/-- Rotation entry 5979 in the three-prime certificates modulo 17. -/
def o17_5979 : Panels.Entry := ⟨((-91,10,-238),(62,-245,-34),(-230,-70,85)),3,2,4⟩
/-- Rotation entry 5980 in the three-prime certificates modulo 17. -/
def o17_5980 : Panels.Entry := ⟨((-187,-170,-34),(-50,5,250),(-166,190,-37)),3,3,7⟩
/-- Rotation entry 5981 in the three-prime certificates modulo 17. -/
def o17_5981 : Panels.Entry := ⟨((-235,-14,-98),(-70,-155,190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 5982 in the three-prime certificates modulo 17. -/
def o17_5982 : Panels.Entry := ⟨((-155,110,-170),(58,-181,-170),(194,142,-85)),3,1,1⟩
/-- Rotation entry 5983 in the three-prime certificates modulo 17. -/
def o17_5983 : Panels.Entry := ⟨((-155,-190,-70),(70,-133,206),(190,-106,-133)),4,5,9⟩
/-- Rotation entry 5984 in the three-prime certificates modulo 17. -/
def o17_5984 : Panels.Entry := ⟨((15,-36,-252),(180,180,-15),(-180,177,-36)),0,6,12⟩
/-- Rotation entry 5985 in the three-prime certificates modulo 17. -/
def o17_5985 : Panels.Entry := ⟨((139,190,-98),(202,-155,-14),(-70,-70,-235)),1,2,12⟩
/-- Rotation entry 5986 in the three-prime certificates modulo 17. -/
def o17_5986 : Panels.Entry := ⟨((85,194,-142),(170,58,181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 5987 in the three-prime certificates modulo 17. -/
def o17_5987 : Panels.Entry := ⟨((-107,50,226),(-26,-250,43),(230,-5,110)),3,3,16⟩
/-- Rotation entry 5988 in the three-prime certificates modulo 17. -/
def o17_5988 : Panels.Entry := ⟨((-5,190,170),(250,37,-34),(50,-166,187)),2,5,1⟩
/-- Rotation entry 5989 in the three-prime certificates modulo 17. -/
def o17_5989 : Panels.Entry := ⟨((-85,142,-194),(-170,-181,-58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 5990 in the three-prime certificates modulo 17. -/
def o17_5990 : Panels.Entry := ⟨((155,70,-190),(-190,133,-106),(70,206,133)),3,5,12⟩
/-- Rotation entry 5991 in the three-prime certificates modulo 17. -/
def o17_5991 : Panels.Entry := ⟨((-181,170,-58),(-142,-85,194),(110,170,155)),1,2,2⟩
/-- Rotation entry 5992 in the three-prime certificates modulo 17. -/
def o17_5992 : Panels.Entry := ⟨((-91,238,10),(-62,-34,245),(230,85,70)),4,4,3⟩
/-- Rotation entry 5993 in the three-prime certificates modulo 17. -/
def o17_5993 : Panels.Entry := ⟨((-203,10,-154),(-146,70,197),(50,245,-50)),2,2,10⟩
/-- Rotation entry 5994 in the three-prime certificates modulo 17. -/
def o17_5994 : Panels.Entry := ⟨((-133,106,-190),(-206,-133,70),(70,-190,-155)),3,1,16⟩
/-- Rotation entry 5995 in the three-prime certificates modulo 17. -/
def o17_5995 : Panels.Entry := ⟨((139,202,70),(-98,-14,235),(-190,155,-70)),1,1,7⟩
/-- Rotation entry 5996 in the three-prime certificates modulo 17. -/
def o17_5996 : Panels.Entry := ⟨((37,-250,-34),(190,5,170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 5997 in the three-prime certificates modulo 17. -/
def o17_5997 : Panels.Entry := ⟨((245,-50,50),(10,203,154),(-70,-146,197)),3,5,7⟩
/-- Rotation entry 5998 in the three-prime certificates modulo 17. -/
def o17_5998 : Panels.Entry := ⟨((37,-190,-166),(-34,-170,187),(-250,-5,-50)),4,3,14⟩
/-- Rotation entry 5999 in the three-prime certificates modulo 17. -/
def o17_5999 : Panels.Entry := ⟨((91,-230,-62),(238,85,34),(-10,-70,245)),1,2,15⟩
/-- Rotation entry 6000 in the three-prime certificates modulo 17. -/
def o17_6000 : Panels.Entry := ⟨((-187,50,166),(-34,-250,37),(170,5,190)),2,3,18⟩
/-- Rotation entry 6001 in the three-prime certificates modulo 17. -/
def o17_6001 : Panels.Entry := ⟨((197,-50,154),(146,-50,-203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 6002 in the three-prime certificates modulo 17. -/
def o17_6002 : Panels.Entry := ⟨((-5,118,226),(170,170,-85),(-190,149,-82)),1,6,16⟩
/-- Rotation entry 6003 in the three-prime certificates modulo 17. -/
def o17_6003 : Panels.Entry := ⟨((-37,190,166),(250,5,50),(-34,-170,187)),4,3,14⟩
/-- Rotation entry 6004 in the three-prime certificates modulo 17. -/
def o17_6004 : Panels.Entry := ⟨((-245,-50,50),(-10,-154,-203),(70,-197,146)),2,6,6⟩
/-- Rotation entry 6005 in the three-prime certificates modulo 17. -/
def o17_6005 : Panels.Entry := ⟨((59,-70,238),(238,85,-34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 6006 in the three-prime certificates modulo 17. -/
def o17_6006 : Panels.Entry := ⟨((-181,-110,-142),(-170,170,85),(-58,-155,194)),3,3,10⟩
/-- Rotation entry 6007 in the three-prime certificates modulo 17. -/
def o17_6007 : Panels.Entry := ⟨((-229,22,-110),(-22,-254,-5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 6008 in the three-prime certificates modulo 17. -/
def o17_6008 : Panels.Entry := ⟨((187,34,170),(-34,-238,85),(-170,85,170)),2,4,0⟩
/-- Rotation entry 6009 in the three-prime certificates modulo 17. -/
def o17_6009 : Panels.Entry := ⟨((155,-110,170),(-190,-5,170),(70,230,85)),3,0,1⟩
/-- Rotation entry 6010 in the three-prime certificates modulo 17. -/
def o17_6010 : Panels.Entry := ⟨((235,-70,70),(-70,-245,-10),(-70,10,245)),3,0,6⟩
/-- Rotation entry 6011 in the three-prime certificates modulo 17. -/
def o17_6011 : Panels.Entry := ⟨((153,204,0),(-180,135,-120),(96,-72,-225)),0,1,5⟩
/-- Rotation entry 6012 in the three-prime certificates modulo 17. -/
def o17_6012 : Panels.Entry := ⟨((231,-108,0),(-108,-231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 6013 in the three-prime certificates modulo 17. -/
def o17_6013 : Panels.Entry := ⟨((225,-72,96),(0,-204,-153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 6014 in the three-prime certificates modulo 17. -/
def o17_6014 : Panels.Entry := ⟨((255,0,0),(0,-108,-231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 6015 in the three-prime certificates modulo 17. -/
def o17_6015 : Panels.Entry := ⟨((245,-70,-10),(-62,-230,91),(34,85,238)),1,3,15⟩
/-- Rotation entry 6016 in the three-prime certificates modulo 17. -/
def o17_6016 : Panels.Entry := ⟨((235,-14,-98),(-70,-202,-139),(70,-155,190)),1,6,13⟩
/-- Rotation entry 6017 in the three-prime certificates modulo 17. -/
def o17_6017 : Panels.Entry := ⟨((187,-134,110),(-170,-110,155),(34,187,170)),2,1,18⟩
/-- Rotation entry 6018 in the three-prime certificates modulo 17. -/
def o17_6018 : Panels.Entry := ⟨((-5,190,170),(-50,166,-187),(250,37,-34)),2,5,1⟩
/-- Rotation entry 6019 in the three-prime certificates modulo 17. -/
def o17_6019 : Panels.Entry := ⟨((155,-70,190),(-190,-133,106),(-70,206,133)),2,5,13⟩
/-- Rotation entry 6020 in the three-prime certificates modulo 17. -/
def o17_6020 : Panels.Entry := ⟨((235,-14,98),(70,-155,-190),(-70,-202,139)),2,5,14⟩
/-- Rotation entry 6021 in the three-prime certificates modulo 17. -/
def o17_6021 : Panels.Entry := ⟨((5,170,190),(-50,187,-166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 6022 in the three-prime certificates modulo 17. -/
def o17_6022 : Panels.Entry := ⟨((245,-50,50),(-10,-203,-154),(-70,-146,197)),3,5,7⟩
/-- Rotation entry 6023 in the three-prime certificates modulo 17. -/
def o17_6023 : Panels.Entry := ⟨((245,70,-10),(-50,146,-203),(50,-197,-154)),3,6,9⟩
/-- Rotation entry 6024 in the three-prime certificates modulo 17. -/
def o17_6024 : Panels.Entry := ⟨((235,98,-14),(70,-190,-155),(-70,139,-202)),3,6,16⟩
/-- Rotation entry 6025 in the three-prime certificates modulo 17. -/
def o17_6025 : Panels.Entry := ⟨((181,-142,110),(-170,-85,170),(58,194,155)),4,1,11⟩
/-- Rotation entry 6026 in the three-prime certificates modulo 17. -/
def o17_6026 : Panels.Entry := ⟨((133,-70,206),(-106,190,133),(190,155,-70)),4,3,6⟩
/-- Rotation entry 6027 in the three-prime certificates modulo 17. -/
def o17_6027 : Panels.Entry := ⟨((229,110,-22),(-22,-5,-254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 6028 in the three-prime certificates modulo 17. -/
def o17_6028 : Panels.Entry := ⟨((139,-190,98),(-70,70,235),(202,155,14)),4,3,13⟩
/-- Rotation entry 6029 in the three-prime certificates modulo 17. -/
def o17_6029 : Panels.Entry := ⟨((59,238,70),(-70,85,-230),(238,-34,-85)),4,4,2⟩
/-- Rotation entry 6030 in the three-prime certificates modulo 17. -/
def o17_6030 : Panels.Entry := ⟨((139,98,-190),(-70,235,70),(202,14,155)),4,4,10⟩
/-- Rotation entry 6031 in the three-prime certificates modulo 17. -/
def o17_6031 : Panels.Entry := ⟨((85,170,170),(-226,118,-5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 6032 in the three-prime certificates modulo 17. -/
def o17_6032 : Panels.Entry := ⟨((-85,170,170),(-238,-85,-34),(-34,170,-187)),1,2,0⟩
/-- Rotation entry 6033 in the three-prime certificates modulo 17. -/
def o17_6033 : Panels.Entry := ⟨((187,-34,170),(34,-238,-85),(-170,-85,170)),4,1,0⟩
/-- Rotation entry 6034 in the three-prime certificates modulo 17. -/
def o17_6034 : Panels.Entry := ⟨((-85,34,238),(-170,170,-85),(170,187,34)),4,6,0⟩
/-- Rotation entry 6035 in the three-prime certificates modulo 17. -/
def o17_6035 : Panels.Entry := ⟨((225,120,0),(0,0,-255),(120,-225,0)),0,0,1⟩
/-- Rotation entry 6036 in the three-prime certificates modulo 17. -/
def o17_6036 : Panels.Entry := ⟨((-15,180,180),(-180,-135,120),(-180,120,-135)),0,0,8⟩
/-- Rotation entry 6037 in the three-prime certificates modulo 17. -/
def o17_6037 : Panels.Entry := ⟨((-85,170,170),(70,190,-155),(230,5,110)),1,0,10⟩
/-- Rotation entry 6038 in the three-prime certificates modulo 17. -/
def o17_6038 : Panels.Entry := ⟨((135,180,-120),(-72,-96,-225),(204,-153,0)),0,1,15⟩
/-- Rotation entry 6039 in the three-prime certificates modulo 17. -/
def o17_6039 : Panels.Entry := ⟨((63,120,216),(-120,-180,135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 6040 in the three-prime certificates modulo 17. -/
def o17_6040 : Panels.Entry := ⟨((-39,252,0),(0,0,-255),(252,39,0)),0,4,4⟩
/-- Rotation entry 6041 in the three-prime certificates modulo 17. -/
def o17_6041 : Panels.Entry := ⟨((135,-72,204),(-120,-225,0),(-180,96,153)),0,5,4⟩
/-- Rotation entry 6042 in the three-prime certificates modulo 17. -/
def o17_6042 : Panels.Entry := ⟨((-15,-36,252),(-180,180,15),(180,177,36)),0,5,14⟩
/-- Rotation entry 6043 in the three-prime certificates modulo 17. -/
def o17_6043 : Panels.Entry := ⟨((-135,-12,216),(-120,216,-63),(180,135,120)),0,6,7⟩
/-- Rotation entry 6044 in the three-prime certificates modulo 17. -/
def o17_6044 : Panels.Entry := ⟨((15,252,-36),(180,-36,-177),(180,15,180)),0,6,9⟩
/-- Rotation entry 6045 in the three-prime certificates modulo 17. -/
def o17_6045 : Panels.Entry := ⟨((37,34,250),(-166,-187,50),(-190,170,5)),1,4,3⟩
/-- Rotation entry 6046 in the three-prime certificates modulo 17. -/
def o17_6046 : Panels.Entry := ⟨((43,226,-110),(-26,-107,-230),(250,-50,-5)),1,4,9⟩
/-- Rotation entry 6047 in the three-prime certificates modulo 17. -/
def o17_6047 : Panels.Entry := ⟨((-155,190,70),(14,98,-235),(202,139,70)),1,4,16⟩
/-- Rotation entry 6048 in the three-prime certificates modulo 17. -/
def o17_6048 : Panels.Entry := ⟨((245,50,50),(-10,203,-154),(70,-146,-197)),1,6,5⟩
/-- Rotation entry 6049 in the three-prime certificates modulo 17. -/
def o17_6049 : Panels.Entry := ⟨((-181,110,142),(-58,155,-194),(170,170,85)),2,2,15⟩
/-- Rotation entry 6050 in the three-prime certificates modulo 17. -/
def o17_6050 : Panels.Entry := ⟨((245,62,34),(70,-230,-85),(-10,-91,238)),2,6,4⟩
/-- Rotation entry 6051 in the three-prime certificates modulo 17. -/
def o17_6051 : Panels.Entry := ⟨((85,170,-170),(82,-190,-149),(226,5,118)),3,2,11⟩
/-- Rotation entry 6052 in the three-prime certificates modulo 17. -/
def o17_6052 : Panels.Entry := ⟨((85,-170,170),(-230,-110,5),(-70,155,190)),2,0,14⟩
/-- Rotation entry 6053 in the three-prime certificates modulo 17. -/
def o17_6053 : Panels.Entry := ⟨((5,250,50),(250,5,-50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 6054 in the three-prime certificates modulo 17. -/
def o17_6054 : Panels.Entry := ⟨((-149,118,170),(-190,5,-170),(82,226,-85)),2,1,4⟩
/-- Rotation entry 6055 in the three-prime certificates modulo 17. -/
def o17_6055 : Panels.Entry := ⟨((-85,194,142),(-170,-155,110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 6056 in the three-prime certificates modulo 17. -/
def o17_6056 : Panels.Entry := ⟨((-177,180,36),(-36,15,-252),(180,180,-15)),0,3,12⟩
/-- Rotation entry 6057 in the three-prime certificates modulo 17. -/
def o17_6057 : Panels.Entry := ⟨((-85,230,-70),(-34,-85,-238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 6058 in the three-prime certificates modulo 17. -/
def o17_6058 : Panels.Entry := ⟨((153,180,96),(0,-120,225),(-204,135,72)),0,3,17⟩
/-- Rotation entry 6059 in the three-prime certificates modulo 17. -/
def o17_6059 : Panels.Entry := ⟨((155,58,194),(-170,170,85),(110,181,-142)),3,5,5⟩
/-- Rotation entry 6060 in the three-prime certificates modulo 17. -/
def o17_6060 : Panels.Entry := ⟨((155,-190,70),(-70,-133,-206),(190,106,-133)),2,6,15⟩
/-- Rotation entry 6061 in the three-prime certificates modulo 17. -/
def o17_6061 : Panels.Entry := ⟨((155,70,-190),(-70,-206,-133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 6062 in the three-prime certificates modulo 17. -/
def o17_6062 : Panels.Entry := ⟨((-135,180,120),(-180,-15,-180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 6063 in the three-prime certificates modulo 17. -/
def o17_6063 : Panels.Entry := ⟨((-85,-142,194),(-170,181,58),(170,110,155)),1,5,17⟩
/-- Rotation entry 6064 in the three-prime certificates modulo 17. -/
def o17_6064 : Panels.Entry := ⟨((153,-204,0),(0,0,255),(204,153,0)),0,4,0⟩
/-- Rotation entry 6065 in the three-prime certificates modulo 17. -/
def o17_6065 : Panels.Entry := ⟨((155,190,-70),(-170,170,85),(-110,5,-230)),3,0,10⟩
/-- Rotation entry 6066 in the three-prime certificates modulo 17. -/
def o17_6066 : Panels.Entry := ⟨((225,0,-120),(120,0,225),(0,255,0)),0,0,3⟩
/-- Rotation entry 6067 in the three-prime certificates modulo 17. -/
def o17_6067 : Panels.Entry := ⟨((135,-216,-12),(-180,-120,135),(120,63,216)),0,6,5⟩
/-- Rotation entry 6068 in the three-prime certificates modulo 17. -/
def o17_6068 : Panels.Entry := ⟨((155,70,190),(-110,230,5),(170,85,-170)),4,0,11⟩
/-- Rotation entry 6069 in the three-prime certificates modulo 17. -/
def o17_6069 : Panels.Entry := ⟨((225,72,96),(-120,135,180),(0,204,-153)),0,5,12⟩
/-- Rotation entry 6070 in the three-prime certificates modulo 17. -/
def o17_6070 : Panels.Entry := ⟨((135,72,204),(-120,225,0),(180,96,-153)),0,6,1⟩
/-- Rotation entry 6071 in the three-prime certificates modulo 17. -/
def o17_6071 : Panels.Entry := ⟨((-5,-110,230),(-190,155,70),(170,170,85)),2,0,8⟩
/-- Rotation entry 6072 in the three-prime certificates modulo 17. -/
def o17_6072 : Panels.Entry := ⟨((-59,238,70),(70,85,-230),(238,34,85)),1,1,3⟩
/-- Rotation entry 6073 in the three-prime certificates modulo 17. -/
def o17_6073 : Panels.Entry := ⟨((229,-110,22),(22,-5,-254),(-110,-230,-5)),1,2,14⟩
/-- Rotation entry 6074 in the three-prime certificates modulo 17. -/
def o17_6074 : Panels.Entry := ⟨((85,-170,170),(34,187,170),(238,34,-85)),2,1,0⟩
/-- Rotation entry 6075 in the three-prime certificates modulo 17. -/
def o17_6075 : Panels.Entry := ⟨((187,-50,166),(170,5,-190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 6076 in the three-prime certificates modulo 17. -/
def o17_6076 : Panels.Entry := ⟨((155,-58,194),(110,-181,-142),(-170,-170,85)),1,6,7⟩
/-- Rotation entry 6077 in the three-prime certificates modulo 17. -/
def o17_6077 : Panels.Entry := ⟨((255,0,0),(0,255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 6078 in the three-prime certificates modulo 17. -/
def o17_6078 : Panels.Entry := ⟨((-5,230,-110),(190,-70,-155),(170,85,170)),3,0,8⟩
/-- Rotation entry 6079 in the three-prime certificates modulo 17. -/
def o17_6079 : Panels.Entry := ⟨((135,204,-72),(-180,153,96),(-120,0,-225)),0,6,3⟩
/-- Rotation entry 6080 in the three-prime certificates modulo 17. -/
def o17_6080 : Panels.Entry := ⟨((235,70,70),(-14,-155,202),(-98,190,139)),1,3,8⟩
/-- Rotation entry 6081 in the three-prime certificates modulo 17. -/
def o17_6081 : Panels.Entry := ⟨((85,70,-230),(-34,-238,-85),(238,-59,70)),1,4,18⟩
/-- Rotation entry 6082 in the three-prime certificates modulo 17. -/
def o17_6082 : Panels.Entry := ⟨((37,166,-190),(-34,-187,-170),(250,-50,5)),2,1,10⟩
/-- Rotation entry 6083 in the three-prime certificates modulo 17. -/
def o17_6083 : Panels.Entry := ⟨((15,180,180),(-36,-177,180),(-252,36,-15)),0,4,5⟩
/-- Rotation entry 6084 in the three-prime certificates modulo 17. -/
def o17_6084 : Panels.Entry := ⟨((-85,170,-170),(34,-170,-187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 6085 in the three-prime certificates modulo 17. -/
def o17_6085 : Panels.Entry := ⟨((203,154,-10),(50,-50,245),(146,-197,-70)),3,1,13⟩
/-- Rotation entry 6086 in the three-prime certificates modulo 17. -/
def o17_6086 : Panels.Entry := ⟨((85,170,170),(170,85,-170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 6087 in the three-prime certificates modulo 17. -/
def o17_6087 : Panels.Entry := ⟨((85,-230,70),(-34,-85,-238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 6088 in the three-prime certificates modulo 17. -/
def o17_6088 : Panels.Entry := ⟨((155,110,170),(-58,-181,170),(-194,142,85)),1,4,4⟩
/-- Rotation entry 6089 in the three-prime certificates modulo 17. -/
def o17_6089 : Panels.Entry := ⟨((-5,-50,250),(-230,-107,-26),(-110,226,43)),1,5,9⟩
/-- Rotation entry 6090 in the three-prime certificates modulo 17. -/
def o17_6090 : Panels.Entry := ⟨((85,-170,170),(-142,110,181),(194,155,58)),2,3,9⟩
/-- Rotation entry 6091 in the three-prime certificates modulo 17. -/
def o17_6091 : Panels.Entry := ⟨((5,110,230),(170,170,-85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 6092 in the three-prime certificates modulo 17. -/
def o17_6092 : Panels.Entry := ⟨((-181,142,110),(58,194,-155),(170,85,170)),3,1,12⟩
/-- Rotation entry 6093 in the three-prime certificates modulo 17. -/
def o17_6093 : Panels.Entry := ⟨((203,-10,154),(50,245,-50),(146,-70,-197)),2,2,10⟩
/-- Rotation entry 6094 in the three-prime certificates modulo 17. -/
def o17_6094 : Panels.Entry := ⟨((-187,50,166),(34,250,-37),(170,5,190)),2,3,18⟩
/-- Rotation entry 6095 in the three-prime certificates modulo 17. -/
def o17_6095 : Panels.Entry := ⟨((153,0,-204),(-204,0,-153),(0,-255,0)),0,3,0⟩
/-- Rotation entry 6096 in the three-prime certificates modulo 17. -/
def o17_6096 : Panels.Entry := ⟨((245,-70,10),(10,70,245),(-70,-235,70)),2,0,16⟩
/-- Rotation entry 6097 in the three-prime certificates modulo 17. -/
def o17_6097 : Panels.Entry := ⟨((245,10,-70),(10,245,70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 6098 in the three-prime certificates modulo 17. -/
def o17_6098 : Panels.Entry := ⟨((5,-230,-110),(-170,-85,170),(190,-70,155)),4,0,7⟩
/-- Rotation entry 6099 in the three-prime certificates modulo 17. -/
def o17_6099 : Panels.Entry := ⟨((245,70,10),(10,-70,245),(70,-235,-70)),4,0,10⟩
/-- Rotation entry 6100 in the three-prime certificates modulo 17. -/
def o17_6100 : Panels.Entry := ⟨((245,10,70),(10,245,-70),(70,-70,-235)),4,0,13⟩
/-- Rotation entry 6101 in the three-prime certificates modulo 17. -/
def o17_6101 : Panels.Entry := ⟨((15,-180,-180),(-36,-180,177),(252,-15,36)),0,2,8⟩
/-- Rotation entry 6102 in the three-prime certificates modulo 17. -/
def o17_6102 : Panels.Entry := ⟨((135,-180,-120),(-216,-120,-63),(12,-135,216)),0,2,9⟩
/-- Rotation entry 6103 in the three-prime certificates modulo 17. -/
def o17_6103 : Panels.Entry := ⟨((15,-36,-252),(-180,-180,15),(180,-177,36)),0,6,12⟩
/-- Rotation entry 6104 in the three-prime certificates modulo 17. -/
def o17_6104 : Panels.Entry := ⟨((203,50,-146),(-10,245,70),(-154,50,-197)),2,2,11⟩
/-- Rotation entry 6105 in the three-prime certificates modulo 17. -/
def o17_6105 : Panels.Entry := ⟨((85,-230,-70),(-238,-70,-59),(34,85,-238)),2,2,18⟩
/-- Rotation entry 6106 in the three-prime certificates modulo 17. -/
def o17_6106 : Panels.Entry := ⟨((187,-34,-170),(-110,170,-155),(-134,-187,-110)),3,1,2⟩
/-- Rotation entry 6107 in the three-prime certificates modulo 17. -/
def o17_6107 : Panels.Entry := ⟨((85,-70,-230),(-238,-59,-70),(34,-238,85)),3,1,17⟩
/-- Rotation entry 6108 in the three-prime certificates modulo 17. -/
def o17_6108 : Panels.Entry := ⟨((85,-238,-34),(-70,-59,238),(230,70,85)),4,5,4⟩
/-- Rotation entry 6109 in the three-prime certificates modulo 17. -/
def o17_6109 : Panels.Entry := ⟨((-135,180,-120),(120,180,135),(-180,-15,180)),0,0,10⟩
/-- Rotation entry 6110 in the three-prime certificates modulo 17. -/
def o17_6110 : Panels.Entry := ⟨((-135,120,180),(180,180,15),(120,-135,180)),0,0,11⟩
/-- Rotation entry 6111 in the three-prime certificates modulo 17. -/
def o17_6111 : Panels.Entry := ⟨((-155,-170,110),(-70,-85,-230),(-190,170,-5)),2,0,2⟩
/-- Rotation entry 6112 in the three-prime certificates modulo 17. -/
def o17_6112 : Panels.Entry := ⟨((-235,-70,70),(70,-245,-10),(-70,-10,-245)),2,0,7⟩
/-- Rotation entry 6113 in the three-prime certificates modulo 17. -/
def o17_6113 : Panels.Entry := ⟨((-225,-120,0),(-72,135,-204),(-96,180,153)),0,3,1⟩
/-- Rotation entry 6114 in the three-prime certificates modulo 17. -/
def o17_6114 : Panels.Entry := ⟨((-225,0,120),(96,-153,180),(-72,-204,-135)),0,4,3⟩
/-- Rotation entry 6115 in the three-prime certificates modulo 17. -/
def o17_6115 : Panels.Entry := ⟨((5,230,110),(22,-110,229),(-254,-5,22)),1,3,6⟩
/-- Rotation entry 6116 in the three-prime certificates modulo 17. -/
def o17_6116 : Panels.Entry := ⟨((-203,-50,-146),(-10,245,-70),(-154,50,197)),1,3,12⟩
/-- Rotation entry 6117 in the three-prime certificates modulo 17. -/
def o17_6117 : Panels.Entry := ⟨((-235,-70,-70),(-14,202,-155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 6118 in the three-prime certificates modulo 17. -/
def o17_6118 : Panels.Entry := ⟨((-187,-166,-50),(34,37,-250),(-170,190,5)),2,1,17⟩
/-- Rotation entry 6119 in the three-prime certificates modulo 17. -/
def o17_6119 : Panels.Entry := ⟨((-5,250,50),(110,-43,226),(-230,-26,107)),2,5,12⟩
/-- Rotation entry 6120 in the three-prime certificates modulo 17. -/
def o17_6120 : Panels.Entry := ⟨((-85,70,230),(238,-10,91),(-34,-245,62)),3,3,17⟩
/-- Rotation entry 6121 in the three-prime certificates modulo 17. -/
def o17_6121 : Panels.Entry := ⟨((-155,170,-110),(110,187,134),(-170,-34,187)),3,6,3⟩
/-- Rotation entry 6122 in the three-prime certificates modulo 17. -/
def o17_6122 : Panels.Entry := ⟨((-187,34,-170),(50,250,-5),(-166,37,190)),4,1,8⟩
/-- Rotation entry 6123 in the three-prime certificates modulo 17. -/
def o17_6123 : Panels.Entry := ⟨((-37,190,166),(-34,-170,187),(-250,-5,-50)),4,3,14⟩
/-- Rotation entry 6124 in the three-prime certificates modulo 17. -/
def o17_6124 : Panels.Entry := ⟨((-181,58,-170),(142,194,-85),(-110,155,170)),4,4,4⟩
/-- Rotation entry 6125 in the three-prime certificates modulo 17. -/
def o17_6125 : Panels.Entry := ⟨((-197,146,-70),(50,-50,-245),(154,203,-10)),4,4,14⟩
/-- Rotation entry 6126 in the three-prime certificates modulo 17. -/
def o17_6126 : Panels.Entry := ⟨((-85,238,34),(70,-10,245),(-230,-91,62)),4,5,5⟩
/-- Rotation entry 6127 in the three-prime certificates modulo 17. -/
def o17_6127 : Panels.Entry := ⟨((-155,110,170),(170,187,34),(110,-134,187)),4,6,1⟩
/-- Rotation entry 6128 in the three-prime certificates modulo 17. -/
def o17_6128 : Panels.Entry := ⟨((-135,-180,120),(-180,15,-180),(-120,180,135)),0,0,15⟩
/-- Rotation entry 6129 in the three-prime certificates modulo 17. -/
def o17_6129 : Panels.Entry := ⟨((-85,-70,230),(-170,-155,-110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 6130 in the three-prime certificates modulo 17. -/
def o17_6130 : Panels.Entry := ⟨((-235,70,70),(-70,-245,10),(-70,10,-245)),4,0,5⟩
/-- Rotation entry 6131 in the three-prime certificates modulo 17. -/
def o17_6131 : Panels.Entry := ⟨((5,250,-50),(250,5,50),(-50,50,245)),4,0,14⟩
/-- Rotation entry 6132 in the three-prime certificates modulo 17. -/
def o17_6132 : Panels.Entry := ⟨((-153,204,0),(-96,-72,-225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 6133 in the three-prime certificates modulo 17. -/
def o17_6133 : Panels.Entry := ⟨((-153,-96,180),(-204,72,-135),(0,225,120)),0,4,17⟩
/-- Rotation entry 6134 in the three-prime certificates modulo 17. -/
def o17_6134 : Panels.Entry := ⟨((135,216,12),(180,-120,135),(-120,63,216)),0,6,8⟩
/-- Rotation entry 6135 in the three-prime certificates modulo 17. -/
def o17_6135 : Panels.Entry := ⟨((85,238,34),(70,-59,238),(-230,70,85)),1,5,1⟩
/-- Rotation entry 6136 in the three-prime certificates modulo 17. -/
def o17_6136 : Panels.Entry := ⟨((-181,-58,-170),(110,155,-170),(-142,194,85)),2,1,1⟩
/-- Rotation entry 6137 in the three-prime certificates modulo 17. -/
def o17_6137 : Panels.Entry := ⟨((-133,206,70),(106,133,-190),(190,70,155)),2,1,5⟩
/-- Rotation entry 6138 in the three-prime certificates modulo 17. -/
def o17_6138 : Panels.Entry := ⟨((-85,-34,238),(230,-85,70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 6139 in the three-prime certificates modulo 17. -/
def o17_6139 : Panels.Entry := ⟨((-133,106,-190),(206,133,-70),(-70,190,155)),3,1,16⟩
/-- Rotation entry 6140 in the three-prime certificates modulo 17. -/
def o17_6140 : Panels.Entry := ⟨((5,-110,230),(-50,-226,-107),(-250,43,26)),3,6,5⟩
/-- Rotation entry 6141 in the three-prime certificates modulo 17. -/
def o17_6141 : Panels.Entry := ⟨((-5,110,230),(250,-43,26),(-50,-226,107)),4,5,6⟩
/-- Rotation entry 6142 in the three-prime certificates modulo 17. -/
def o17_6142 : Panels.Entry := ⟨((-5,230,110),(250,26,-43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 6143 in the three-prime certificates modulo 17. -/
def o17_6143 : Panels.Entry := ⟨((-187,170,34),(170,170,85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 6144 in the three-prime certificates modulo 17. -/
def o17_6144 : Panels.Entry := ⟨((15,-180,180),(-180,-135,-120),(-180,120,135)),0,0,7⟩
/-- Rotation entry 6145 in the three-prime certificates modulo 17. -/
def o17_6145 : Panels.Entry := ⟨((-255,0,0),(0,-225,120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 6146 in the three-prime certificates modulo 17. -/
def o17_6146 : Panels.Entry := ⟨((155,170,110),(190,-170,-5),(-70,-85,230)),1,0,3⟩
/-- Rotation entry 6147 in the three-prime certificates modulo 17. -/
def o17_6147 : Panels.Entry := ⟨((-225,-96,72),(120,-180,135),(0,-153,-204)),0,5,16⟩
/-- Rotation entry 6148 in the three-prime certificates modulo 17. -/
def o17_6148 : Panels.Entry := ⟨((-177,36,-180),(36,252,15),(-180,15,180)),0,4,16⟩
/-- Rotation entry 6149 in the three-prime certificates modulo 17. -/
def o17_6149 : Panels.Entry := ⟨((-225,0,-120),(0,-255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 6150 in the three-prime certificates modulo 17. -/
def o17_6150 : Panels.Entry := ⟨((5,190,170),(50,166,-187),(250,-37,34)),3,5,4⟩
/-- Rotation entry 6151 in the three-prime certificates modulo 17. -/
def o17_6151 : Panels.Entry := ⟨((-5,190,-170),(230,-70,-85),(110,155,170)),1,0,1⟩
/-- Rotation entry 6152 in the three-prime certificates modulo 17. -/
def o17_6152 : Panels.Entry := ⟨((-245,-50,-50),(-50,250,-5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 6153 in the three-prime certificates modulo 17. -/
def o17_6153 : Panels.Entry := ⟨((-231,-108,0),(-108,231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 6154 in the three-prime certificates modulo 17. -/
def o17_6154 : Panels.Entry := ⟨((-153,-204,0),(-96,72,-225),(-180,135,120)),0,1,6⟩
/-- Rotation entry 6155 in the three-prime certificates modulo 17. -/
def o17_6155 : Panels.Entry := ⟨((-245,10,70),(70,70,235),(10,-245,70)),1,0,12⟩
/-- Rotation entry 6156 in the three-prime certificates modulo 17. -/
def o17_6156 : Panels.Entry := ⟨((-135,120,-180),(12,216,135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 6157 in the three-prime certificates modulo 17. -/
def o17_6157 : Panels.Entry := ⟨((-153,0,204),(180,120,135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 6158 in the three-prime certificates modulo 17. -/
def o17_6158 : Panels.Entry := ⟨((-135,-120,-180),(-12,216,-135),(-216,63,120)),0,4,14⟩
/-- Rotation entry 6159 in the three-prime certificates modulo 17. -/
def o17_6159 : Panels.Entry := ⟨((-107,-230,-26),(50,5,-250),(-226,110,-43)),1,2,5⟩
/-- Rotation entry 6160 in the three-prime certificates modulo 17. -/
def o17_6160 : Panels.Entry := ⟨((-155,190,-70),(14,98,235),(-202,-139,70)),2,4,15⟩
/-- Rotation entry 6161 in the three-prime certificates modulo 17. -/
def o17_6161 : Panels.Entry := ⟨((-149,-190,-82),(118,5,-226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 6162 in the three-prime certificates modulo 17. -/
def o17_6162 : Panels.Entry := ⟨((-235,-14,-98),(70,-202,-139),(70,155,-190)),4,6,12⟩
/-- Rotation entry 6163 in the three-prime certificates modulo 17. -/
def o17_6163 : Panels.Entry := ⟨((-135,12,216),(120,216,63),(180,-135,120)),0,5,5⟩
/-- Rotation entry 6164 in the three-prime certificates modulo 17. -/
def o17_6164 : Panels.Entry := ⟨((-245,-10,70),(50,154,197),(50,-203,146)),3,5,14⟩
/-- Rotation entry 6165 in the three-prime certificates modulo 17. -/
def o17_6165 : Panels.Entry := ⟨((-85,-238,34),(170,-85,-170),(-170,34,-187)),2,6,0⟩
/-- Rotation entry 6166 in the three-prime certificates modulo 17. -/
def o17_6166 : Panels.Entry := ⟨((-135,-180,-120),(180,-15,-180),(-120,180,-135)),0,0,16⟩
/-- Rotation entry 6167 in the three-prime certificates modulo 17. -/
def o17_6167 : Panels.Entry := ⟨((-245,50,50),(50,-5,250),(-50,-250,5)),4,0,8⟩
/-- Rotation entry 6168 in the three-prime certificates modulo 17. -/
def o17_6168 : Panels.Entry := ⟨((-255,0,0),(0,204,153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 6169 in the three-prime certificates modulo 17. -/
def o17_6169 : Panels.Entry := ⟨((-43,26,-250),(110,230,5),(-226,107,50)),1,1,14⟩
/-- Rotation entry 6170 in the three-prime certificates modulo 17. -/
def o17_6170 : Panels.Entry := ⟨((-85,-170,-170),(34,170,-187),(-238,85,34)),4,3,0⟩
/-- Rotation entry 6171 in the three-prime certificates modulo 17. -/
def o17_6171 : Panels.Entry := ⟨((43,26,250),(110,-230,5),(-226,-107,50)),3,4,12⟩
/-- Rotation entry 6172 in the three-prime certificates modulo 17. -/
def o17_6172 : Panels.Entry := ⟨((-155,-170,-110),(194,-85,-142),(-58,170,-181)),1,3,3⟩
/-- Rotation entry 6173 in the three-prime certificates modulo 17. -/
def o17_6173 : Panels.Entry := ⟨((-245,70,10),(-70,-235,-70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 6174 in the three-prime certificates modulo 17. -/
def o17_6174 : Panels.Entry := ⟨((85,170,-170),(170,85,170),(-170,170,85)),3,0,0⟩
/-- Rotation entry 6175 in the three-prime certificates modulo 17. -/
def o17_6175 : Panels.Entry := ⟨((91,238,-10),(-62,34,245),(-230,85,-70)),2,1,3⟩
/-- Rotation entry 6176 in the three-prime certificates modulo 17. -/
def o17_6176 : Panels.Entry := ⟨((-245,70,-10),(10,70,245),(-70,-235,70)),2,0,16⟩
/-- Rotation entry 6177 in the three-prime certificates modulo 17. -/
def o17_6177 : Panels.Entry := ⟨((-5,226,118),(-190,-82,149),(-170,85,-170)),1,5,14⟩
/-- Rotation entry 6178 in the three-prime certificates modulo 17. -/
def o17_6178 : Panels.Entry := ⟨((-155,-70,190),(-170,-85,-170),(-110,230,-5)),3,0,12⟩
/-- Rotation entry 6179 in the three-prime certificates modulo 17. -/
def o17_6179 : Panels.Entry := ⟨((-85,-170,170),(194,-155,-58),(-142,-110,-181)),3,2,16⟩
/-- Rotation entry 6180 in the three-prime certificates modulo 17. -/
def o17_6180 : Panels.Entry := ⟨((-15,-180,180),(180,-135,-120),(-180,-120,-135)),0,0,6⟩
/-- Rotation entry 6181 in the three-prime certificates modulo 17. -/
def o17_6181 : Panels.Entry := ⟨((-177,-36,-180),(180,15,-180),(-36,252,-15)),0,1,10⟩
/-- Rotation entry 6182 in the three-prime certificates modulo 17. -/
def o17_6182 : Panels.Entry := ⟨((-15,-180,-180),(-36,180,-177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 6183 in the three-prime certificates modulo 17. -/
def o17_6183 : Panels.Entry := ⟨((-153,180,-96),(0,120,225),(-204,-135,72)),0,3,18⟩
/-- Rotation entry 6184 in the three-prime certificates modulo 17. -/
def o17_6184 : Panels.Entry := ⟨((-153,-96,-180),(204,-72,-135),(0,225,-120)),0,4,18⟩
/-- Rotation entry 6185 in the three-prime certificates modulo 17. -/
def o17_6185 : Panels.Entry := ⟨((-5,-110,-230),(22,229,-110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 6186 in the three-prime certificates modulo 17. -/
def o17_6186 : Panels.Entry := ⟨((-181,-142,110),(170,-85,170),(58,-194,-155)),1,4,14⟩
/-- Rotation entry 6187 in the three-prime certificates modulo 17. -/
def o17_6187 : Panels.Entry := ⟨((-197,-50,-154),(146,50,-203),(-70,245,10)),2,3,7⟩
/-- Rotation entry 6188 in the three-prime certificates modulo 17. -/
def o17_6188 : Panels.Entry := ⟨((-245,10,-70),(34,238,-85),(-62,91,230)),2,4,11⟩
/-- Rotation entry 6189 in the three-prime certificates modulo 17. -/
def o17_6189 : Panels.Entry := ⟨((-155,-190,-70),(202,-139,-70),(-14,98,-235)),4,1,9⟩
/-- Rotation entry 6190 in the three-prime certificates modulo 17. -/
def o17_6190 : Panels.Entry := ⟨((-155,-110,-170),(70,-230,85),(190,-5,-170)),1,0,4⟩
/-- Rotation entry 6191 in the three-prime certificates modulo 17. -/
def o17_6191 : Panels.Entry := ⟨((-245,-50,50),(-50,250,5),(50,5,250)),2,0,6⟩
/-- Rotation entry 6192 in the three-prime certificates modulo 17. -/
def o17_6192 : Panels.Entry := ⟨((-85,70,-230),(170,190,-5),(-170,155,110)),4,0,18⟩
/-- Rotation entry 6193 in the three-prime certificates modulo 17. -/
def o17_6193 : Panels.Entry := ⟨((-203,10,154),(146,-70,197),(-50,-245,-50)),1,3,9⟩
/-- Rotation entry 6194 in the three-prime certificates modulo 17. -/
def o17_6194 : Panels.Entry := ⟨((-91,62,-230),(10,-245,-70),(-238,-34,85)),2,1,11⟩
/-- Rotation entry 6195 in the three-prime certificates modulo 17. -/
def o17_6195 : Panels.Entry := ⟨((-91,-230,62),(10,-70,-245),(-238,85,-34)),3,2,9⟩
/-- Rotation entry 6196 in the three-prime certificates modulo 17. -/
def o17_6196 : Panels.Entry := ⟨((-85,-170,170),(-70,-155,-190),(-230,110,-5)),3,0,11⟩
/-- Rotation entry 6197 in the three-prime certificates modulo 17. -/
def o17_6197 : Panels.Entry := ⟨((5,-190,170),(118,-149,-170),(-226,-82,-85)),1,4,1⟩
/-- Rotation entry 6198 in the three-prime certificates modulo 17. -/
def o17_6198 : Panels.Entry := ⟨((-85,170,-170),(-230,-5,110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 6199 in the three-prime certificates modulo 17. -/
def o17_6199 : Panels.Entry := ⟨((135,-120,-180),(72,225,-96),(-204,0,-153)),0,3,11⟩
/-- Rotation entry 6200 in the three-prime certificates modulo 17. -/
def o17_6200 : Panels.Entry := ⟨((-85,-170,170),(238,-34,85),(34,-187,-170)),3,4,0⟩
/-- Rotation entry 6201 in the three-prime certificates modulo 17. -/
def o17_6201 : Panels.Entry := ⟨((-37,-34,250),(190,-170,5),(-166,-187,-50)),2,4,2⟩
/-- Rotation entry 6202 in the three-prime certificates modulo 17. -/
def o17_6202 : Panels.Entry := ⟨((-5,-230,-110),(170,-85,170),(190,70,-155)),1,0,6⟩
/-- Rotation entry 6203 in the three-prime certificates modulo 17. -/
def o17_6203 : Panels.Entry := ⟨((-5,-190,-170),(-110,155,-170),(-230,-70,85)),3,0,4⟩
/-- Rotation entry 6204 in the three-prime certificates modulo 17. -/
def o17_6204 : Panels.Entry := ⟨((-245,-70,10),(-70,235,-70),(-10,70,245)),3,0,9⟩
/-- Rotation entry 6205 in the three-prime certificates modulo 17. -/
def o17_6205 : Panels.Entry := ⟨((-39,0,-252),(252,0,-39),(0,255,0)),0,2,2⟩
/-- Rotation entry 6206 in the three-prime certificates modulo 17. -/
def o17_6206 : Panels.Entry := ⟨((-5,-230,110),(-22,110,229),(-254,-5,-22)),2,2,5⟩
/-- Rotation entry 6207 in the three-prime certificates modulo 17. -/
def o17_6207 : Panels.Entry := ⟨((-43,-250,-26),(226,-50,107),(110,5,-230)),2,3,15⟩
/-- Rotation entry 6208 in the three-prime certificates modulo 17. -/
def o17_6208 : Panels.Entry := ⟨((5,-190,-170),(118,-149,170),(226,82,-85)),2,4,1⟩
/-- Rotation entry 6209 in the three-prime certificates modulo 17. -/
def o17_6209 : Panels.Entry := ⟨((-5,110,-230),(-22,229,110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 6210 in the three-prime certificates modulo 17. -/
def o17_6210 : Panels.Entry := ⟨((-63,216,-120),(-216,12,135),(-120,-135,-180)),0,1,13⟩
/-- Rotation entry 6211 in the three-prime certificates modulo 17. -/
def o17_6211 : Panels.Entry := ⟨((-107,226,-50),(-26,43,250),(-230,-110,-5)),1,4,13⟩
/-- Rotation entry 6212 in the three-prime certificates modulo 17. -/
def o17_6212 : Panels.Entry := ⟨((-153,0,-204),(96,-225,-72),(180,120,-135)),0,2,5⟩
/-- Rotation entry 6213 in the three-prime certificates modulo 17. -/
def o17_6213 : Panels.Entry := ⟨((-203,154,10),(-146,-197,70),(-50,-50,-245)),1,4,11⟩
/-- Rotation entry 6214 in the three-prime certificates modulo 17. -/
def o17_6214 : Panels.Entry := ⟨((-153,96,-180),(0,-225,-120),(204,72,-135)),0,1,17⟩
/-- Rotation entry 6215 in the three-prime certificates modulo 17. -/
def o17_6215 : Panels.Entry := ⟨((155,-110,-170),(70,230,-85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 6216 in the three-prime certificates modulo 17. -/
def o17_6216 : Panels.Entry := ⟨((-5,250,-50),(50,50,245),(-250,5,50)),1,0,11⟩
/-- Rotation entry 6217 in the three-prime certificates modulo 17. -/
def o17_6217 : Panels.Entry := ⟨((149,-82,-190),(118,226,-5),(-170,85,-170)),1,4,6⟩
/-- Rotation entry 6218 in the three-prime certificates modulo 17. -/
def o17_6218 : Panels.Entry := ⟨((5,110,-230),(-254,22,5),(-22,-229,-110)),2,4,8⟩
/-- Rotation entry 6219 in the three-prime certificates modulo 17. -/
def o17_6219 : Panels.Entry := ⟨((-139,-70,-202),(-190,-70,155),(98,-235,14)),1,2,6⟩
/-- Rotation entry 6220 in the three-prime certificates modulo 17. -/
def o17_6220 : Panels.Entry := ⟨((-197,154,50),(70,10,245),(-146,-203,50)),2,1,7⟩
/-- Rotation entry 6221 in the three-prime certificates modulo 17. -/
def o17_6221 : Panels.Entry := ⟨((-197,70,146),(154,10,203),(-50,-245,50)),2,3,10⟩
/-- Rotation entry 6222 in the three-prime certificates modulo 17. -/
def o17_6222 : Panels.Entry := ⟨((-181,170,-58),(-142,-85,194),(-110,-170,-155)),1,2,2⟩
/-- Rotation entry 6223 in the three-prime certificates modulo 17. -/
def o17_6223 : Panels.Entry := ⟨((-5,-170,190),(226,85,82),(118,-170,-149)),1,3,2⟩
/-- Rotation entry 6224 in the three-prime certificates modulo 17. -/
def o17_6224 : Panels.Entry := ⟨((149,-170,-118),(-82,85,-226),(-190,-170,5)),3,2,3⟩
/-- Rotation entry 6225 in the three-prime certificates modulo 17. -/
def o17_6225 : Panels.Entry := ⟨((-37,-166,-190),(-250,50,5),(-34,-187,170)),1,1,9⟩
/-- Rotation entry 6226 in the three-prime certificates modulo 17. -/
def o17_6226 : Panels.Entry := ⟨((-91,230,62),(-10,-70,245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 6227 in the three-prime certificates modulo 17. -/
def o17_6227 : Panels.Entry := ⟨((-5,-50,-250),(190,166,-37),(-170,187,-34)),2,5,10⟩
/-- Rotation entry 6228 in the three-prime certificates modulo 17. -/
def o17_6228 : Panels.Entry := ⟨((-197,50,-154),(146,-50,-203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 6229 in the three-prime certificates modulo 17. -/
def o17_6229 : Panels.Entry := ⟨((-245,-70,-10),(70,-235,-70),(-10,70,-245)),4,0,10⟩
/-- Rotation entry 6230 in the three-prime certificates modulo 17. -/
def o17_6230 : Panels.Entry := ⟨((-225,120,0),(-96,-180,153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 6231 in the three-prime certificates modulo 17. -/
def o17_6231 : Panels.Entry := ⟨((85,238,-34),(-70,59,238),(-230,70,-85)),2,6,1⟩
/-- Rotation entry 6232 in the three-prime certificates modulo 17. -/
def o17_6232 : Panels.Entry := ⟨((135,120,-180),(120,135,180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 6233 in the three-prime certificates modulo 17. -/
def o17_6233 : Panels.Entry := ⟨((15,180,-180),(252,-36,-15),(36,177,180)),0,4,6⟩
/-- Rotation entry 6234 in the three-prime certificates modulo 17. -/
def o17_6234 : Panels.Entry := ⟨((133,106,-190),(70,190,155),(-206,133,-70)),2,4,9⟩
/-- Rotation entry 6235 in the three-prime certificates modulo 17. -/
def o17_6235 : Panels.Entry := ⟨((85,82,-226),(170,-190,-5),(170,149,118)),2,6,17⟩
/-- Rotation entry 6236 in the three-prime certificates modulo 17. -/
def o17_6236 : Panels.Entry := ⟨((-255,0,0),(0,39,252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 6237 in the three-prime certificates modulo 17. -/
def o17_6237 : Panels.Entry := ⟨((-5,170,-190),(226,-85,-82),(-118,-170,-149)),4,2,3⟩
/-- Rotation entry 6238 in the three-prime certificates modulo 17. -/
def o17_6238 : Panels.Entry := ⟨((-135,-120,180),(204,0,153),(72,-225,-96)),0,3,13⟩
/-- Rotation entry 6239 in the three-prime certificates modulo 17. -/
def o17_6239 : Panels.Entry := ⟨((-187,-34,170),(166,37,190),(50,-250,5)),1,4,5⟩
/-- Rotation entry 6240 in the three-prime certificates modulo 17. -/
def o17_6240 : Panels.Entry := ⟨((-203,-146,50),(154,-197,50),(-10,-70,-245)),2,4,16⟩
/-- Rotation entry 6241 in the three-prime certificates modulo 17. -/
def o17_6241 : Panels.Entry := ⟨((-245,34,62),(10,238,-91),(70,85,230)),2,5,2⟩
/-- Rotation entry 6242 in the three-prime certificates modulo 17. -/
def o17_6242 : Panels.Entry := ⟨((5,-230,110),(50,-107,-226),(-250,-26,-43)),3,5,8⟩
/-- Rotation entry 6243 in the three-prime certificates modulo 17. -/
def o17_6243 : Panels.Entry := ⟨((-155,14,202),(190,98,139),(70,-235,70)),3,5,9⟩
/-- Rotation entry 6244 in the three-prime certificates modulo 17. -/
def o17_6244 : Panels.Entry := ⟨((-235,-14,98),(-70,202,-139),(70,155,190)),3,5,11⟩
/-- Rotation entry 6245 in the three-prime certificates modulo 17. -/
def o17_6245 : Panels.Entry := ⟨((-245,50,-50),(-10,154,203),(-70,-197,146)),3,6,7⟩
/-- Rotation entry 6246 in the three-prime certificates modulo 17. -/
def o17_6246 : Panels.Entry := ⟨((-5,50,250),(250,50,-5),(50,-245,50)),3,0,15⟩
/-- Rotation entry 6247 in the three-prime certificates modulo 17. -/
def o17_6247 : Panels.Entry := ⟨((-155,70,190),(-14,235,-98),(202,70,139)),1,3,14⟩
/-- Rotation entry 6248 in the three-prime certificates modulo 17. -/
def o17_6248 : Panels.Entry := ⟨((85,82,226),(170,-190,5),(-170,-149,118)),1,5,18⟩
/-- Rotation entry 6249 in the three-prime certificates modulo 17. -/
def o17_6249 : Panels.Entry := ⟨((135,-120,180),(-72,-225,-96),(-204,0,153)),0,2,12⟩
/-- Rotation entry 6250 in the three-prime certificates modulo 17. -/
def o17_6250 : Panels.Entry := ⟨((63,-120,216),(120,-180,-135),(-216,-135,-12)),0,3,15⟩
/-- Rotation entry 6251 in the three-prime certificates modulo 17. -/
def o17_6251 : Panels.Entry := ⟨((-197,-146,-70),(154,-203,-10),(50,50,-245)),2,1,12⟩
/-- Rotation entry 6252 in the three-prime certificates modulo 17. -/
def o17_6252 : Panels.Entry := ⟨((-149,-190,82),(118,5,226),(170,-170,-85)),3,3,5⟩
/-- Rotation entry 6253 in the three-prime certificates modulo 17. -/
def o17_6253 : Panels.Entry := ⟨((-5,-190,170),(226,-82,-85),(-118,-149,-170)),4,1,4⟩
/-- Rotation entry 6254 in the three-prime certificates modulo 17. -/
def o17_6254 : Panels.Entry := ⟨((-133,-70,206),(-190,155,-70),(106,190,133)),1,2,7⟩
/-- Rotation entry 6255 in the three-prime certificates modulo 17. -/
def o17_6255 : Panels.Entry := ⟨((-5,-22,254),(110,229,22),(230,-110,-5)),4,5,12⟩
/-- Rotation entry 6256 in the three-prime certificates modulo 17. -/
def o17_6256 : Panels.Entry := ⟨((153,0,204),(180,-120,-135),(-96,-225,72)),0,2,7⟩
/-- Rotation entry 6257 in the three-prime certificates modulo 17. -/
def o17_6257 : Panels.Entry := ⟨((43,110,226),(26,-230,107),(-250,-5,50)),3,3,13⟩
/-- Rotation entry 6258 in the three-prime certificates modulo 17. -/
def o17_6258 : Panels.Entry := ⟨((-197,146,70),(-50,50,-245),(154,203,10)),3,4,13⟩
/-- Rotation entry 6259 in the three-prime certificates modulo 17. -/
def o17_6259 : Panels.Entry := ⟨((-5,230,110),(-250,-26,43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 6260 in the three-prime certificates modulo 17. -/
def o17_6260 : Panels.Entry := ⟨((5,250,-50),(-110,-43,-226),(-230,26,107)),4,6,14⟩
/-- Rotation entry 6261 in the three-prime certificates modulo 17. -/
def o17_6261 : Panels.Entry := ⟨((-5,22,254),(-110,229,-22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 6262 in the three-prime certificates modulo 17. -/
def o17_6262 : Panels.Entry := ⟨((-43,110,226),(26,230,-107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 6263 in the three-prime certificates modulo 17. -/
def o17_6263 : Panels.Entry := ⟨((135,120,180),(120,135,-180),(180,-180,-15)),0,0,14⟩
/-- Rotation entry 6264 in the three-prime certificates modulo 17. -/
def o17_6264 : Panels.Entry := ⟨((-15,180,-180),(-36,-180,-177),(252,-15,-36)),0,3,7⟩
/-- Rotation entry 6265 in the three-prime certificates modulo 17. -/
def o17_6265 : Panels.Entry := ⟨((85,230,70),(-238,70,59),(-34,85,-238)),3,3,18⟩
/-- Rotation entry 6266 in the three-prime certificates modulo 17. -/
def o17_6266 : Panels.Entry := ⟨((135,-72,-204),(180,-96,153),(120,225,0)),0,6,4⟩
/-- Rotation entry 6267 in the three-prime certificates modulo 17. -/
def o17_6267 : Panels.Entry := ⟨((155,-70,-190),(70,-206,133),(190,133,106)),1,6,14⟩
/-- Rotation entry 6268 in the three-prime certificates modulo 17. -/
def o17_6268 : Panels.Entry := ⟨((-85,238,-34),(-170,-34,187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 6269 in the three-prime certificates modulo 17. -/
def o17_6269 : Panels.Entry := ⟨((-85,170,-170),(-142,-181,-110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 6270 in the three-prime certificates modulo 17. -/
def o17_6270 : Panels.Entry := ⟨((-155,202,14),(-190,-139,-98),(70,70,-235)),2,6,11⟩
/-- Rotation entry 6271 in the three-prime certificates modulo 17. -/
def o17_6271 : Panels.Entry := ⟨((-85,34,-238),(170,-170,-85),(170,187,-34)),3,5,0⟩
/-- Rotation entry 6272 in the three-prime certificates modulo 17. -/
def o17_6272 : Panels.Entry := ⟨((255,0,0),(0,-108,231),(0,231,108)),0,5,18⟩
/-- Rotation entry 6273 in the three-prime certificates modulo 17. -/
def o17_6273 : Panels.Entry := ⟨((155,170,-110),(58,-170,-181),(194,-85,142)),2,2,2⟩
/-- Rotation entry 6274 in the three-prime certificates modulo 17. -/
def o17_6274 : Panels.Entry := ⟨((-85,230,70),(-34,-85,238),(-238,-70,-59)),2,2,18⟩
/-- Rotation entry 6275 in the three-prime certificates modulo 17. -/
def o17_6275 : Panels.Entry := ⟨((133,106,190),(206,-133,-70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 6276 in the three-prime certificates modulo 17. -/
def o17_6276 : Panels.Entry := ⟨((-43,110,-226),(250,-5,-50),(26,230,107)),1,3,11⟩
/-- Rotation entry 6277 in the three-prime certificates modulo 17. -/
def o17_6277 : Panels.Entry := ⟨((225,0,120),(-72,-204,135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 6278 in the three-prime certificates modulo 17. -/
def o17_6278 : Panels.Entry := ⟨((235,70,-70),(98,-190,139),(14,155,202)),2,2,7⟩
/-- Rotation entry 6279 in the three-prime certificates modulo 17. -/
def o17_6279 : Panels.Entry := ⟨((-5,118,-226),(-170,-170,-85),(190,-149,-82)),2,5,15⟩
/-- Rotation entry 6280 in the three-prime certificates modulo 17. -/
def o17_6280 : Panels.Entry := ⟨((-5,226,-118),(-170,85,170),(-190,-82,-149)),2,6,13⟩
/-- Rotation entry 6281 in the three-prime certificates modulo 17. -/
def o17_6281 : Panels.Entry := ⟨((245,-10,70),(-50,-203,146),(-50,154,197)),2,5,11⟩
/-- Rotation entry 6282 in the three-prime certificates modulo 17. -/
def o17_6282 : Panels.Entry := ⟨((187,110,-134),(170,-155,110),(34,170,187)),3,2,17⟩
/-- Rotation entry 6283 in the three-prime certificates modulo 17. -/
def o17_6283 : Panels.Entry := ⟨((-139,202,-70),(98,-14,-235),(190,155,70)),3,4,5⟩
/-- Rotation entry 6284 in the three-prime certificates modulo 17. -/
def o17_6284 : Panels.Entry := ⟨((5,230,-110),(-22,110,229),(-254,-5,-22)),2,2,5⟩
/-- Rotation entry 6285 in the three-prime certificates modulo 17. -/
def o17_6285 : Panels.Entry := ⟨((-187,170,-34),(-110,-155,-170),(134,110,-187)),1,3,1⟩
/-- Rotation entry 6286 in the three-prime certificates modulo 17. -/
def o17_6286 : Panels.Entry := ⟨((149,190,-82),(-170,170,85),(118,5,226)),3,3,5⟩
/-- Rotation entry 6287 in the three-prime certificates modulo 17. -/
def o17_6287 : Panels.Entry := ⟨((-107,26,-230),(-50,-250,-5),(226,-43,-110)),3,4,7⟩
/-- Rotation entry 6288 in the three-prime certificates modulo 17. -/
def o17_6288 : Panels.Entry := ⟨((229,-22,-110),(110,-5,230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 6289 in the three-prime certificates modulo 17. -/
def o17_6289 : Panels.Entry := ⟨((91,62,-230),(-238,34,-85),(-10,-245,-70)),3,4,14⟩
/-- Rotation entry 6290 in the three-prime certificates modulo 17. -/
def o17_6290 : Panels.Entry := ⟨((-197,154,-50),(-146,-203,-50),(70,10,-245)),1,1,8⟩
/-- Rotation entry 6291 in the three-prime certificates modulo 17. -/
def o17_6291 : Panels.Entry := ⟨((-155,70,-190),(-110,-230,5),(170,-85,-170)),2,0,13⟩
/-- Rotation entry 6292 in the three-prime certificates modulo 17. -/
def o17_6292 : Panels.Entry := ⟨((-149,118,-170),(-190,5,170),(-82,-226,-85)),1,1,4⟩
/-- Rotation entry 6293 in the three-prime certificates modulo 17. -/
def o17_6293 : Panels.Entry := ⟨((-135,204,-72),(-120,0,225),(-180,-153,-96)),0,6,2⟩
/-- Rotation entry 6294 in the three-prime certificates modulo 17. -/
def o17_6294 : Panels.Entry := ⟨((5,170,-190),(110,170,155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 6295 in the three-prime certificates modulo 17. -/
def o17_6295 : Panels.Entry := ⟨((-155,110,-170),(-194,-142,85),(58,-181,-170)),3,1,1⟩
/-- Rotation entry 6296 in the three-prime certificates modulo 17. -/
def o17_6296 : Panels.Entry := ⟨((-85,-34,-238),(230,-85,-70),(70,238,-59)),1,6,2⟩
/-- Rotation entry 6297 in the three-prime certificates modulo 17. -/
def o17_6297 : Panels.Entry := ⟨((-139,202,70),(-190,-155,70),(-98,14,-235)),4,4,6⟩
/-- Rotation entry 6298 in the three-prime certificates modulo 17. -/
def o17_6298 : Panels.Entry := ⟨((-43,226,-110),(-250,-50,-5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 6299 in the three-prime certificates modulo 17. -/
def o17_6299 : Panels.Entry := ⟨((197,70,-146),(154,-10,203),(-50,245,50)),4,3,16⟩
/-- Rotation entry 6300 in the three-prime certificates modulo 17. -/
def o17_6300 : Panels.Entry := ⟨((-155,14,-202),(190,98,-139),(-70,235,70)),4,6,10⟩
/-- Rotation entry 6301 in the three-prime certificates modulo 17. -/
def o17_6301 : Panels.Entry := ⟨((-5,50,-250),(50,-245,-50),(250,50,5)),4,0,16⟩
/-- Rotation entry 6302 in the three-prime certificates modulo 17. -/
def o17_6302 : Panels.Entry := ⟨((-5,170,-190),(-230,-85,-70),(110,-170,-155)),4,0,3⟩
/-- Rotation entry 6303 in the three-prime certificates modulo 17. -/
def o17_6303 : Panels.Entry := ⟨((133,190,106),(206,-70,-133),(-70,155,-190)),1,3,13⟩
/-- Rotation entry 6304 in the three-prime certificates modulo 17. -/
def o17_6304 : Panels.Entry := ⟨((-187,34,170),(-166,37,-190),(50,250,5)),3,1,7⟩
/-- Rotation entry 6305 in the three-prime certificates modulo 17. -/
def o17_6305 : Panels.Entry := ⟨((-107,50,226),(-230,5,-110),(26,250,-43)),3,3,16⟩
/-- Rotation entry 6306 in the three-prime certificates modulo 17. -/
def o17_6306 : Panels.Entry := ⟨((-187,166,50),(-170,-190,-5),(-34,37,-250)),3,4,17⟩
/-- Rotation entry 6307 in the three-prime certificates modulo 17. -/
def o17_6307 : Panels.Entry := ⟨((-91,10,238),(-230,-70,-85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 6308 in the three-prime certificates modulo 17. -/
def o17_6308 : Panels.Entry := ⟨((85,170,170),(82,-190,149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 6309 in the three-prime certificates modulo 17. -/
def o17_6309 : Panels.Entry := ⟨((-155,170,110),(-110,-187,134),(-170,-34,-187)),4,5,2⟩
/-- Rotation entry 6310 in the three-prime certificates modulo 17. -/
def o17_6310 : Panels.Entry := ⟨((-139,-70,202),(98,-235,-14),(190,70,155)),2,3,5⟩
/-- Rotation entry 6311 in the three-prime certificates modulo 17. -/
def o17_6311 : Panels.Entry := ⟨((-225,96,72),(0,-153,204),(-120,-180,-135)),0,6,10⟩
/-- Rotation entry 6312 in the three-prime certificates modulo 17. -/
def o17_6312 : Panels.Entry := ⟨((-203,146,50),(10,-70,245),(-154,-197,-50)),4,1,10⟩
/-- Rotation entry 6313 in the three-prime certificates modulo 17. -/
def o17_6313 : Panels.Entry := ⟨((85,230,-70),(34,62,245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 6314 in the three-prime certificates modulo 17. -/
def o17_6314 : Panels.Entry := ⟨((135,180,120),(216,-120,-63),(-12,-135,216)),0,3,16⟩
/-- Rotation entry 6315 in the three-prime certificates modulo 17. -/
def o17_6315 : Panels.Entry := ⟨((-85,-230,-70),(-170,5,190),(170,-110,155)),3,0,18⟩
/-- Rotation entry 6316 in the three-prime certificates modulo 17. -/
def o17_6316 : Panels.Entry := ⟨((5,-22,254),(230,110,5),(110,-229,-22)),1,5,13⟩
/-- Rotation entry 6317 in the three-prime certificates modulo 17. -/
def o17_6317 : Panels.Entry := ⟨((85,34,238),(230,62,-91),(70,-245,10)),1,6,8⟩
/-- Rotation entry 6318 in the three-prime certificates modulo 17. -/
def o17_6318 : Panels.Entry := ⟨((85,-70,230),(238,59,-70),(34,-238,-85)),4,1,18⟩
/-- Rotation entry 6319 in the three-prime certificates modulo 17. -/
def o17_6319 : Panels.Entry := ⟨((155,-190,-70),(-110,-5,-230),(-170,-170,85)),1,0,16⟩
/-- Rotation entry 6320 in the three-prime certificates modulo 17. -/
def o17_6320 : Panels.Entry := ⟨((5,-170,-190),(-230,-85,70),(110,-170,155)),3,0,2⟩
/-- Rotation entry 6321 in the three-prime certificates modulo 17. -/
def o17_6321 : Panels.Entry := ⟨((155,-170,110),(190,170,-5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 6322 in the three-prime certificates modulo 17. -/
def o17_6322 : Panels.Entry := ⟨((-85,-170,-170),(-230,5,110),(70,-190,155)),4,0,15⟩
/-- Rotation entry 6323 in the three-prime certificates modulo 17. -/
def o17_6323 : Panels.Entry := ⟨((-85,-238,-34),(-70,-10,245),(230,-91,62)),1,5,8⟩
/-- Rotation entry 6324 in the three-prime certificates modulo 17. -/
def o17_6324 : Panels.Entry := ⟨((107,-230,26),(226,110,43),(50,-5,-250)),3,2,7⟩
/-- Rotation entry 6325 in the three-prime certificates modulo 17. -/
def o17_6325 : Panels.Entry := ⟨((37,-166,190),(-250,-50,5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 6326 in the three-prime certificates modulo 17. -/
def o17_6326 : Panels.Entry := ⟨((-5,-250,-50),(170,34,-187),(-190,37,-166)),3,6,13⟩
/-- Rotation entry 6327 in the three-prime certificates modulo 17. -/
def o17_6327 : Panels.Entry := ⟨((5,-110,-230),(-254,-22,5),(22,-229,110)),4,1,6⟩
/-- Rotation entry 6328 in the three-prime certificates modulo 17. -/
def o17_6328 : Panels.Entry := ⟨((155,-170,-110),(58,170,-181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 6329 in the three-prime certificates modulo 17. -/
def o17_6329 : Panels.Entry := ⟨((203,-50,-146),(-154,-50,-197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 6330 in the three-prime certificates modulo 17. -/
def o17_6330 : Panels.Entry := ⟨((-187,-134,-110),(-170,110,155),(34,-187,170)),4,4,17⟩
/-- Rotation entry 6331 in the three-prime certificates modulo 17. -/
def o17_6331 : Panels.Entry := ⟨((85,-226,-82),(170,118,-149),(-170,5,-190)),4,6,17⟩
/-- Rotation entry 6332 in the three-prime certificates modulo 17. -/
def o17_6332 : Panels.Entry := ⟨((-85,-170,-170),(-142,181,-110),(-194,-58,155)),4,4,12⟩
/-- Rotation entry 6333 in the three-prime certificates modulo 17. -/
def o17_6333 : Panels.Entry := ⟨((15,-36,252),(180,-177,-36),(-180,-180,-15)),0,5,11⟩
/-- Rotation entry 6334 in the three-prime certificates modulo 17. -/
def o17_6334 : Panels.Entry := ⟨((85,-34,238),(-230,62,91),(70,245,10)),3,5,6⟩
/-- Rotation entry 6335 in the three-prime certificates modulo 17. -/
def o17_6335 : Panels.Entry := ⟨((-63,-216,120),(216,12,135),(120,-135,-180)),0,4,12⟩
/-- Rotation entry 6336 in the three-prime certificates modulo 17. -/
def o17_6336 : Panels.Entry := ⟨((85,-170,-170),(-82,149,-190),(-226,-118,5)),1,1,10⟩
/-- Rotation entry 6337 in the three-prime certificates modulo 17. -/
def o17_6337 : Panels.Entry := ⟨((-133,-190,-106),(-70,155,-190),(-206,70,133)),1,3,13⟩
/-- Rotation entry 6338 in the three-prime certificates modulo 17. -/
def o17_6338 : Panels.Entry := ⟨((-37,-250,34),(-166,50,187),(190,-5,170)),2,2,4⟩
/-- Rotation entry 6339 in the three-prime certificates modulo 17. -/
def o17_6339 : Panels.Entry := ⟨((-187,-170,-34),(-134,110,187),(110,-155,170)),3,3,4⟩
/-- Rotation entry 6340 in the three-prime certificates modulo 17. -/
def o17_6340 : Panels.Entry := ⟨((133,-106,-190),(-70,190,-155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 6341 in the three-prime certificates modulo 17. -/
def o17_6341 : Panels.Entry := ⟨((37,-250,-34),(190,5,170),(166,50,-187)),4,2,1⟩
/-- Rotation entry 6342 in the three-prime certificates modulo 17. -/
def o17_6342 : Panels.Entry := ⟨((-155,-70,-190),(-190,133,106),(-70,-206,133)),4,6,11⟩
/-- Rotation entry 6343 in the three-prime certificates modulo 17. -/
def o17_6343 : Panels.Entry := ⟨((5,-254,22),(110,22,229),(230,-5,-110)),4,6,15⟩
/-- Rotation entry 6344 in the three-prime certificates modulo 17. -/
def o17_6344 : Panels.Entry := ⟨((225,-120,0),(72,135,-204),(-96,-180,-153)),0,2,4⟩
/-- Rotation entry 6345 in the three-prime certificates modulo 17. -/
def o17_6345 : Panels.Entry := ⟨((135,-180,120),(204,153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 6346 in the three-prime certificates modulo 17. -/
def o17_6346 : Panels.Entry := ⟨((-155,-170,110),(-194,85,-142),(58,-170,-181)),2,2,2⟩
/-- Rotation entry 6347 in the three-prime certificates modulo 17. -/
def o17_6347 : Panels.Entry := ⟨((85,-226,82),(170,118,149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 6348 in the three-prime certificates modulo 17. -/
def o17_6348 : Panels.Entry := ⟨((85,-170,-170),(226,-5,118),(82,190,-149)),1,2,13⟩
/-- Rotation entry 6349 in the three-prime certificates modulo 17. -/
def o17_6349 : Panels.Entry := ⟨((85,34,-238),(-170,187,-34),(-170,-170,-85)),2,5,0⟩
/-- Rotation entry 6350 in the three-prime certificates modulo 17. -/
def o17_6350 : Panels.Entry := ⟨((139,-190,-98),(70,-70,235),(202,155,-14)),3,2,14⟩
/-- Rotation entry 6351 in the three-prime certificates modulo 17. -/
def o17_6351 : Panels.Entry := ⟨((155,-194,58),(110,142,181),(170,85,-170)),4,5,7⟩
/-- Rotation entry 6352 in the three-prime certificates modulo 17. -/
def o17_6352 : Panels.Entry := ⟨((-5,-250,50),(230,-26,-107),(-110,-43,-226)),4,6,14⟩
/-- Rotation entry 6353 in the three-prime certificates modulo 17. -/
def o17_6353 : Panels.Entry := ⟨((-5,-170,-190),(118,-170,149),(226,85,-82)),2,2,3⟩
/-- Rotation entry 6354 in the three-prime certificates modulo 17. -/
def o17_6354 : Panels.Entry := ⟨((-155,-194,-58),(110,-142,181),(170,-85,-170)),2,6,5⟩
/-- Rotation entry 6355 in the three-prime certificates modulo 17. -/
def o17_6355 : Panels.Entry := ⟨((85,-230,-70),(-34,62,-245),(-238,-91,10)),2,4,18⟩
/-- Rotation entry 6356 in the three-prime certificates modulo 17. -/
def o17_6356 : Panels.Entry := ⟨((-139,-190,98),(202,-155,-14),(-70,-70,-235)),1,2,12⟩
/-- Rotation entry 6357 in the three-prime certificates modulo 17. -/
def o17_6357 : Panels.Entry := ⟨((5,-50,-250),(170,187,-34),(-190,166,-37)),3,5,15⟩
/-- Rotation entry 6358 in the three-prime certificates modulo 17. -/
def o17_6358 : Panels.Entry := ⟨((5,-226,118),(-190,-82,-149),(170,-85,-170)),2,6,13⟩
/-- Rotation entry 6359 in the three-prime certificates modulo 17. -/
def o17_6359 : Panels.Entry := ⟨((-245,-10,-70),(-34,238,85),(-62,-91,230)),4,1,13⟩
/-- Rotation entry 6360 in the three-prime certificates modulo 17. -/
def o17_6360 : Panels.Entry := ⟨((43,-26,-250),(226,-107,50),(110,230,-5)),2,1,13⟩
/-- Rotation entry 6361 in the three-prime certificates modulo 17. -/
def o17_6361 : Panels.Entry := ⟨((59,-70,-238),(238,85,34),(-70,230,-85)),1,2,4⟩
/-- Rotation entry 6362 in the three-prime certificates modulo 17. -/
def o17_6362 : Panels.Entry := ⟨((5,-250,50),(190,37,166),(170,-34,-187)),1,5,11⟩
/-- Rotation entry 6363 in the three-prime certificates modulo 17. -/
def o17_6363 : Panels.Entry := ⟨((85,-238,34),(230,70,-85),(-70,-59,-238)),3,6,4⟩
/-- Rotation entry 6364 in the three-prime certificates modulo 17. -/
def o17_6364 : Panels.Entry := ⟨((85,-230,70),(-170,-110,-155),(-170,-5,190)),1,0,17⟩
/-- Rotation entry 6365 in the three-prime certificates modulo 17. -/
def o17_6365 : Panels.Entry := ⟨((85,-142,-194),(-170,110,-155),(-170,-181,58)),3,6,18⟩
/-- Rotation entry 6366 in the three-prime certificates modulo 17. -/
def o17_6366 : Panels.Entry := ⟨((5,50,250),(-230,-107,26),(-110,226,-43)),2,6,10⟩
/-- Rotation entry 6367 in the three-prime certificates modulo 17. -/
def o17_6367 : Panels.Entry := ⟨((149,118,170),(-82,226,-85),(190,5,-170)),3,4,1⟩
/-- Rotation entry 6368 in the three-prime certificates modulo 17. -/
def o17_6368 : Panels.Entry := ⟨((-5,170,190),(-250,34,-37),(50,187,-166)),3,6,2⟩
/-- Rotation entry 6369 in the three-prime certificates modulo 17. -/
def o17_6369 : Panels.Entry := ⟨((5,-170,190),(-250,34,37),(50,187,166)),4,5,3⟩
/-- Rotation entry 6370 in the three-prime certificates modulo 17. -/
def o17_6370 : Panels.Entry := ⟨((5,-50,250),(-110,-226,-43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 6371 in the three-prime certificates modulo 17. -/
def o17_6371 : Panels.Entry := ⟨((-43,226,110),(26,-107,230),(250,50,-5)),3,1,15⟩
/-- Rotation entry 6372 in the three-prime certificates modulo 17. -/
def o17_6372 : Panels.Entry := ⟨((235,98,-14),(70,-190,-155),(70,-139,202)),3,6,16⟩
/-- Rotation entry 6373 in the three-prime certificates modulo 17. -/
def o17_6373 : Panels.Entry := ⟨((245,50,-50),(-70,197,-146),(-10,-154,-203)),2,6,6⟩
/-- Rotation entry 6374 in the three-prime certificates modulo 17. -/
def o17_6374 : Panels.Entry := ⟨((-43,-250,26),(-226,50,107),(110,5,230)),1,2,16⟩
/-- Rotation entry 6375 in the three-prime certificates modulo 17. -/
def o17_6375 : Panels.Entry := ⟨((-85,70,230),(-34,238,-85),(-238,-59,-70)),3,1,17⟩
/-- Rotation entry 6376 in the three-prime certificates modulo 17. -/
def o17_6376 : Panels.Entry := ⟨((155,-110,170),(58,-181,-170),(194,142,-85)),3,1,1⟩
/-- Rotation entry 6377 in the three-prime certificates modulo 17. -/
def o17_6377 : Panels.Entry := ⟨((-177,36,180),(36,252,-15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 6378 in the three-prime certificates modulo 17. -/
def o17_6378 : Panels.Entry := ⟨((-107,-50,226),(-230,-5,-110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 6379 in the three-prime certificates modulo 17. -/
def o17_6379 : Panels.Entry := ⟨((149,-190,82),(-170,-170,-85),(-118,5,226)),2,2,8⟩
/-- Rotation entry 6380 in the three-prime certificates modulo 17. -/
def o17_6380 : Panels.Entry := ⟨((-5,-118,226),(-170,170,85),(-190,-149,-82)),3,5,10⟩
/-- Rotation entry 6381 in the three-prime certificates modulo 17. -/
def o17_6381 : Panels.Entry := ⟨((197,-70,146),(50,245,50),(154,10,-203)),1,2,9⟩
/-- Rotation entry 6382 in the three-prime certificates modulo 17. -/
def o17_6382 : Panels.Entry := ⟨((181,-170,-58),(-142,-85,-194),(-110,-170,155)),2,3,3⟩
/-- Rotation entry 6383 in the three-prime certificates modulo 17. -/
def o17_6383 : Panels.Entry := ⟨((229,-110,-22),(110,230,-5),(22,-5,254)),2,3,13⟩
/-- Rotation entry 6384 in the three-prime certificates modulo 17. -/
def o17_6384 : Panels.Entry := ⟨((187,-110,134),(-34,170,187),(170,155,-110)),2,3,17⟩
/-- Rotation entry 6385 in the three-prime certificates modulo 17. -/
def o17_6385 : Panels.Entry := ⟨((149,-82,190),(-170,85,170),(118,226,5)),2,4,5⟩
/-- Rotation entry 6386 in the three-prime certificates modulo 17. -/
def o17_6386 : Panels.Entry := ⟨((-155,-190,70),(-70,133,206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 6387 in the three-prime certificates modulo 17. -/
def o17_6387 : Panels.Entry := ⟨((187,-170,-34),(-134,-110,-187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 6388 in the three-prime certificates modulo 17. -/
def o17_6388 : Panels.Entry := ⟨((-225,-72,96),(-120,135,-180),(0,204,153)),0,6,11⟩
/-- Rotation entry 6389 in the three-prime certificates modulo 17. -/
def o17_6389 : Panels.Entry := ⟨((-85,170,170),(-194,58,-155),(142,181,-110)),1,1,13⟩
/-- Rotation entry 6390 in the three-prime certificates modulo 17. -/
def o17_6390 : Panels.Entry := ⟨((-203,50,146),(10,245,-70),(-154,-50,-197)),4,2,13⟩
/-- Rotation entry 6391 in the three-prime certificates modulo 17. -/
def o17_6391 : Panels.Entry := ⟨((149,-170,118),(-190,-170,-5),(-82,85,226)),4,3,2⟩
/-- Rotation entry 6392 in the three-prime certificates modulo 17. -/
def o17_6392 : Panels.Entry := ⟨((-155,-202,14),(190,-139,98),(-70,70,235)),4,5,13⟩
/-- Rotation entry 6393 in the three-prime certificates modulo 17. -/
def o17_6393 : Panels.Entry := ⟨((-85,-142,-194),(170,-181,58),(170,110,-155)),2,6,18⟩
/-- Rotation entry 6394 in the three-prime certificates modulo 17. -/
def o17_6394 : Panels.Entry := ⟨((107,226,-50),(-230,110,5),(-26,-43,-250)),4,1,12⟩
/-- Rotation entry 6395 in the three-prime certificates modulo 17. -/
def o17_6395 : Panels.Entry := ⟨((155,58,-194),(170,-170,85),(110,181,142)),4,6,6⟩
/-- Rotation entry 6396 in the three-prime certificates modulo 17. -/
def o17_6396 : Panels.Entry := ⟨((245,-50,-50),(70,146,197),(10,203,-154)),4,6,8⟩
/-- Rotation entry 6397 in the three-prime certificates modulo 17. -/
def o17_6397 : Panels.Entry := ⟨((139,70,-202),(-190,-70,-155),(98,-235,-14)),2,3,5⟩
/-- Rotation entry 6398 in the three-prime certificates modulo 17. -/
def o17_6398 : Panels.Entry := ⟨((197,50,-154),(-70,245,-10),(-146,-50,-203)),1,2,8⟩
/-- Rotation entry 6399 in the three-prime certificates modulo 17. -/
def o17_6399 : Panels.Entry := ⟨((-85,-170,-170),(-142,-110,181),(-194,155,-58)),4,3,15⟩
/-- Rotation entry 6400 in the three-prime certificates modulo 17. -/
def o17_6400 : Panels.Entry := ⟨((37,190,-166),(-250,5,-50),(34,-170,-187)),2,3,12⟩
/-- Rotation entry 6401 in the three-prime certificates modulo 17. -/
def o17_6401 : Panels.Entry := ⟨((245,-70,10),(50,197,154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 6402 in the three-prime certificates modulo 17. -/
def o17_6402 : Panels.Entry := ⟨((-59,-70,-238),(-238,85,34),(-70,-230,85)),4,3,1⟩
/-- Rotation entry 6403 in the three-prime certificates modulo 17. -/
def o17_6403 : Panels.Entry := ⟨((-107,-50,-226),(26,-250,43),(230,5,-110)),2,2,9⟩
/-- Rotation entry 6404 in the three-prime certificates modulo 17. -/
def o17_6404 : Panels.Entry := ⟨((39,0,-252),(0,-255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 6405 in the three-prime certificates modulo 17. -/
def o17_6405 : Panels.Entry := ⟨((-85,-70,-230),(-238,-10,91),(34,-245,62)),2,2,17⟩
/-- Rotation entry 6406 in the three-prime certificates modulo 17. -/
def o17_6406 : Panels.Entry := ⟨((5,190,-170),(-250,37,34),(-50,-166,-187)),4,6,4⟩
/-- Rotation entry 6407 in the three-prime certificates modulo 17. -/
def o17_6407 : Panels.Entry := ⟨((5,50,-250),(190,166,37),(-170,187,34)),1,6,9⟩
/-- Rotation entry 6408 in the three-prime certificates modulo 17. -/
def o17_6408 : Panels.Entry := ⟨((153,-180,-96),(204,135,72),(0,120,-225)),0,2,17⟩
/-- Rotation entry 6409 in the three-prime certificates modulo 17. -/
def o17_6409 : Panels.Entry := ⟨((-15,-36,-252),(180,-180,15),(180,177,-36)),0,6,13⟩
/-- Rotation entry 6410 in the three-prime certificates modulo 17. -/
def o17_6410 : Panels.Entry := ⟨((85,-34,-238),(70,-238,59),(230,85,70)),4,6,3⟩
/-- Rotation entry 6411 in the three-prime certificates modulo 17. -/
def o17_6411 : Panels.Entry := ⟨((85,-170,-170),(-170,-170,85),(170,-85,170)),1,0,0⟩
/-- Rotation entry 6412 in the three-prime certificates modulo 17. -/
def o17_6412 : Panels.Entry := ⟨((-85,-230,70),(170,-5,190),(170,-110,-155)),4,0,17⟩
/-- Rotation entry 6413 in the three-prime certificates modulo 17. -/
def o17_6413 : Panels.Entry := ⟨((155,110,-170),(-194,142,-85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 6414 in the three-prime certificates modulo 17. -/
def o17_6414 : Panels.Entry := ⟨((-43,-226,-110),(-250,50,-5),(-26,-107,230)),2,4,10⟩
/-- Rotation entry 6415 in the three-prime certificates modulo 17. -/
def o17_6415 : Panels.Entry := ⟨((5,118,-226),(-190,-149,-82),(170,-170,-85)),3,5,10⟩
end Sun273568.Triples
