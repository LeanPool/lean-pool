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
def o17x0 : Panels.Entry := ⟨((85,170,170),(-170,-85,170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 1 in the three-prime certificates modulo 17. -/
def o17x1 : Panels.Entry := ⟨((153,204,0),(-204,153,0),(0,0,255)),0,1,0⟩
/-- Rotation entry 2 in the three-prime certificates modulo 17. -/
def o17x2 : Panels.Entry := ⟨((255,0,0),(0,-153,-204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 3 in the three-prime certificates modulo 17. -/
def o17x3 : Panels.Entry := ⟨((5,110,230),(-170,-170,85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 4 in the three-prime certificates modulo 17. -/
def o17x4 : Panels.Entry := ⟨((245,-70,-10),(-70,-235,-70),(-10,-70,245)),1,0,15⟩
/-- Rotation entry 5 in the three-prime certificates modulo 17. -/
def o17x5 : Panels.Entry := ⟨((245,70,-10),(10,-70,-245),(-70,235,-70)),3,0,9⟩
/-- Rotation entry 6 in the three-prime certificates modulo 17. -/
def o17x6 : Panels.Entry := ⟨((245,10,-70),(-10,-245,-70),(70,-70,235)),3,0,14⟩
/-- Rotation entry 7 in the three-prime certificates modulo 17. -/
def o17x7 : Panels.Entry := ⟨((177,180,36),(-180,180,-15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 8 in the three-prime certificates modulo 17. -/
def o17x8 : Panels.Entry := ⟨((135,180,-120),(-12,-135,-216),(216,-120,63)),0,2,15⟩
/-- Rotation entry 9 in the three-prime certificates modulo 17. -/
def o17x9 : Panels.Entry := ⟨((225,-120,0),(-96,-180,153),(72,135,204)),0,3,4⟩
/-- Rotation entry 10 in the three-prime certificates modulo 17. -/
def o17x10 : Panels.Entry := ⟨((135,120,-180),(-72,225,96),(204,0,153)),0,3,13⟩
/-- Rotation entry 11 in the three-prime certificates modulo 17. -/
def o17x11 : Panels.Entry := ⟨((153,180,96),(-204,135,72),(0,120,-225)),0,3,17⟩
/-- Rotation entry 12 in the three-prime certificates modulo 17. -/
def o17x12 : Panels.Entry := ⟨((15,180,180),(-36,-177,180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 13 in the three-prime certificates modulo 17. -/
def o17x13 : Panels.Entry := ⟨((135,120,180),(-216,63,120),(12,-216,135)),0,4,14⟩
/-- Rotation entry 14 in the three-prime certificates modulo 17. -/
def o17x14 : Panels.Entry := ⟨((153,96,-180),(0,-225,-120),(204,-72,135)),0,4,17⟩
/-- Rotation entry 15 in the three-prime certificates modulo 17. -/
def o17x15 : Panels.Entry := ⟨((225,-72,96),(-120,-135,180),(0,204,153)),0,6,14⟩
/-- Rotation entry 16 in the three-prime certificates modulo 17. -/
def o17x16 : Panels.Entry := ⟨((5,230,110),(-22,110,-229),(254,5,-22)),1,3,6⟩
/-- Rotation entry 17 in the three-prime certificates modulo 17. -/
def o17x17 : Panels.Entry := ⟨((181,-110,142),(-170,-170,85),(-58,155,194)),1,3,16⟩
/-- Rotation entry 18 in the three-prime certificates modulo 17. -/
def o17x18 : Panels.Entry := ⟨((85,34,238),(-70,-238,59),(230,-85,-70)),1,6,2⟩
/-- Rotation entry 19 in the three-prime certificates modulo 17. -/
def o17x19 : Panels.Entry := ⟨((203,-10,154),(-50,-245,50),(146,-70,-197)),2,2,10⟩
/-- Rotation entry 20 in the three-prime certificates modulo 17. -/
def o17x20 : Panels.Entry := ⟨((203,-154,10),(50,50,-245),(146,197,70)),2,4,12⟩
/-- Rotation entry 21 in the three-prime certificates modulo 17. -/
def o17x21 : Panels.Entry := ⟨((203,146,-50),(-10,-70,-245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 22 in the three-prime certificates modulo 17. -/
def o17x22 : Panels.Entry := ⟨((245,-70,10),(-50,-197,-154),(-50,-146,203)),2,6,16⟩
/-- Rotation entry 23 in the three-prime certificates modulo 17. -/
def o17x23 : Panels.Entry := ⟨((85,142,194),(-170,181,-58),(170,110,-155)),2,6,18⟩
/-- Rotation entry 24 in the three-prime certificates modulo 17. -/
def o17x24 : Panels.Entry := ⟨((91,-10,238),(62,-245,-34),(230,70,-85)),3,2,4⟩
/-- Rotation entry 25 in the three-prime certificates modulo 17. -/
def o17x25 : Panels.Entry := ⟨((155,70,-190),(-14,-235,-98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 26 in the three-prime certificates modulo 17. -/
def o17x26 : Panels.Entry := ⟨((85,230,70),(-238,70,59),(34,-85,238)),3,3,18⟩
/-- Rotation entry 27 in the three-prime certificates modulo 17. -/
def o17x27 : Panels.Entry := ⟨((197,154,50),(-146,203,-50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 28 in the three-prime certificates modulo 17. -/
def o17x28 : Panels.Entry := ⟨((155,-170,110),(-170,-34,187),(110,187,134)),3,6,3⟩
/-- Rotation entry 29 in the three-prime certificates modulo 17. -/
def o17x29 : Panels.Entry := ⟨((255,0,0),(0,0,-255),(0,255,0)),0,0,0⟩
/-- Rotation entry 30 in the three-prime certificates modulo 17. -/
def o17x30 : Panels.Entry := ⟨((187,-170,-34),(-34,-85,238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 31 in the three-prime certificates modulo 17. -/
def o17x31 : Panels.Entry := ⟨((135,-180,-120),(-180,-15,-180),(-120,-180,135)),0,0,9⟩
/-- Rotation entry 32 in the three-prime certificates modulo 17. -/
def o17x32 : Panels.Entry := ⟨((135,120,-180),(-120,-135,-180),(180,-180,15)),0,0,13⟩
/-- Rotation entry 33 in the three-prime certificates modulo 17. -/
def o17x33 : Panels.Entry := ⟨((155,-110,170),(70,230,85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 34 in the three-prime certificates modulo 17. -/
def o17x34 : Panels.Entry := ⟨((155,-170,110),(-190,-170,5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 35 in the three-prime certificates modulo 17. -/
def o17x35 : Panels.Entry := ⟨((235,-70,70),(-70,10,245),(-70,-245,-10)),3,0,6⟩
/-- Rotation entry 36 in the three-prime certificates modulo 17. -/
def o17x36 : Panels.Entry := ⟨((231,0,108),(-108,0,231),(0,-255,0)),0,2,3⟩
/-- Rotation entry 37 in the three-prime certificates modulo 17. -/
def o17x37 : Panels.Entry := ⟨((153,0,-204),(-180,120,-135),(96,225,72)),0,3,8⟩
/-- Rotation entry 38 in the three-prime certificates modulo 17. -/
def o17x38 : Panels.Entry := ⟨((225,0,120),(72,204,-135),(96,-153,-180)),0,4,2⟩
/-- Rotation entry 39 in the three-prime certificates modulo 17. -/
def o17x39 : Panels.Entry := ⟨((255,0,0),(0,231,108),(0,-108,231)),0,5,18⟩
/-- Rotation entry 40 in the three-prime certificates modulo 17. -/
def o17x40 : Panels.Entry := ⟨((133,-206,70),(-106,-133,-190),(190,70,-155)),1,1,6⟩
/-- Rotation entry 41 in the three-prime certificates modulo 17. -/
def o17x41 : Panels.Entry := ⟨((139,-98,190),(-70,-235,-70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 42 in the three-prime certificates modulo 17. -/
def o17x42 : Panels.Entry := ⟨((229,22,-110),(-22,254,5),(110,5,230)),1,1,16⟩
/-- Rotation entry 43 in the three-prime certificates modulo 17. -/
def o17x43 : Panels.Entry := ⟨((59,-70,-238),(-70,230,-85),(238,85,34)),1,2,4⟩
/-- Rotation entry 44 in the three-prime certificates modulo 17. -/
def o17x44 : Panels.Entry := ⟨((181,-110,142),(-170,-170,85),(58,-155,-194)),1,3,16⟩
/-- Rotation entry 45 in the three-prime certificates modulo 17. -/
def o17x45 : Panels.Entry := ⟨((-5,-110,-230),(-22,-229,110),(254,-22,5)),1,4,7⟩
/-- Rotation entry 46 in the three-prime certificates modulo 17. -/
def o17x46 : Panels.Entry := ⟨((203,-154,-10),(-146,-197,70),(50,50,245)),1,4,11⟩
/-- Rotation entry 47 in the three-prime certificates modulo 17. -/
def o17x47 : Panels.Entry := ⟨((203,146,50),(10,70,-245),(154,-197,-50)),1,4,15⟩
/-- Rotation entry 48 in the three-prime certificates modulo 17. -/
def o17x48 : Panels.Entry := ⟨((187,-110,134),(-170,-155,110),(34,-170,-187)),2,3,17⟩
/-- Rotation entry 49 in the three-prime certificates modulo 17. -/
def o17x49 : Panels.Entry := ⟨((155,110,-170),(58,181,170),(194,-142,85)),2,4,4⟩
/-- Rotation entry 50 in the three-prime certificates modulo 17. -/
def o17x50 : Panels.Entry := ⟨((85,-230,-70),(-238,-91,10),(34,-62,245)),2,4,18⟩
/-- Rotation entry 51 in the three-prime certificates modulo 17. -/
def o17x51 : Panels.Entry := ⟨((5,-190,-170),(-50,166,-187),(250,37,-34)),2,5,1⟩
/-- Rotation entry 52 in the three-prime certificates modulo 17. -/
def o17x52 : Panels.Entry := ⟨((155,110,-170),(-110,-134,-187),(170,-187,34)),2,5,4⟩
/-- Rotation entry 53 in the three-prime certificates modulo 17. -/
def o17x53 : Panels.Entry := ⟨((-5,-170,-190),(-50,187,-166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 54 in the three-prime certificates modulo 17. -/
def o17x54 : Panels.Entry := ⟨((155,-190,70),(-190,-106,133),(-70,-133,-206)),2,6,15⟩
/-- Rotation entry 55 in the three-prime certificates modulo 17. -/
def o17x55 : Panels.Entry := ⟨((187,50,166),(-34,250,-37),(170,-5,-190)),3,2,18⟩
/-- Rotation entry 56 in the three-prime certificates modulo 17. -/
def o17x56 : Panels.Entry := ⟨((245,10,-70),(-50,203,-146),(50,154,197)),3,5,14⟩
/-- Rotation entry 57 in the three-prime certificates modulo 17. -/
def o17x57 : Panels.Entry := ⟨((245,-50,50),(-10,154,203),(-70,-197,146)),3,6,7⟩
/-- Rotation entry 58 in the three-prime certificates modulo 17. -/
def o17x58 : Panels.Entry := ⟨((5,-50,-250),(-110,-226,43),(230,-107,26)),3,6,15⟩
/-- Rotation entry 59 in the three-prime certificates modulo 17. -/
def o17x59 : Panels.Entry := ⟨((187,170,-34),(-50,5,-250),(166,-190,-37)),4,2,8⟩
/-- Rotation entry 60 in the three-prime certificates modulo 17. -/
def o17x60 : Panels.Entry := ⟨((181,170,-58),(-142,85,-194),(110,-170,-155)),4,3,3⟩
/-- Rotation entry 61 in the three-prime certificates modulo 17. -/
def o17x61 : Panels.Entry := ⟨((197,70,-146),(-50,245,50),(-154,10,-203)),4,3,16⟩
/-- Rotation entry 62 in the three-prime certificates modulo 17. -/
def o17x62 : Panels.Entry := ⟨((37,-166,-190),(34,-187,170),(250,50,5)),4,4,16⟩
/-- Rotation entry 63 in the three-prime certificates modulo 17. -/
def o17x63 : Panels.Entry := ⟨((155,-170,-110),(-170,-34,-187),(-110,-187,134)),4,5,2⟩
/-- Rotation entry 64 in the three-prime certificates modulo 17. -/
def o17x64 : Panels.Entry := ⟨((235,98,14),(-70,139,202),(70,-190,155)),4,5,15⟩
/-- Rotation entry 65 in the three-prime certificates modulo 17. -/
def o17x65 : Panels.Entry := ⟨((85,-34,-238),(-70,-245,10),(230,-62,91)),4,6,5⟩
/-- Rotation entry 66 in the three-prime certificates modulo 17. -/
def o17x66 : Panels.Entry := ⟨((153,0,204),(0,-255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 67 in the three-prime certificates modulo 17. -/
def o17x67 : Panels.Entry := ⟨((187,-170,34),(34,85,238),(-170,-170,85)),1,3,0⟩
/-- Rotation entry 68 in the three-prime certificates modulo 17. -/
def o17x68 : Panels.Entry := ⟨((187,-34,-170),(-170,-85,-170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 69 in the three-prime certificates modulo 17. -/
def o17x69 : Panels.Entry := ⟨((187,-34,170),(34,-238,-85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 70 in the three-prime certificates modulo 17. -/
def o17x70 : Panels.Entry := ⟨((255,0,0),(0,-120,225),(0,225,120)),0,0,17⟩
/-- Rotation entry 71 in the three-prime certificates modulo 17. -/
def o17x71 : Panels.Entry := ⟨((155,-190,-70),(-110,-5,-230),(170,170,-85)),1,0,16⟩
/-- Rotation entry 72 in the three-prime certificates modulo 17. -/
def o17x72 : Panels.Entry := ⟨((-15,-180,-180),(36,-180,177),(252,15,-36)),0,3,5⟩
/-- Rotation entry 73 in the three-prime certificates modulo 17. -/
def o17x73 : Panels.Entry := ⟨((177,180,-36),(-36,-15,-252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 74 in the three-prime certificates modulo 17. -/
def o17x74 : Panels.Entry := ⟨((135,180,120),(12,135,-216),(216,-120,-63)),0,3,16⟩
/-- Rotation entry 75 in the three-prime certificates modulo 17. -/
def o17x75 : Panels.Entry := ⟨((153,-204,0),(-180,-135,-120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 76 in the three-prime certificates modulo 17. -/
def o17x76 : Panels.Entry := ⟨((135,-204,-72),(-120,0,-225),(180,153,-96)),0,5,3⟩
/-- Rotation entry 77 in the three-prime certificates modulo 17. -/
def o17x77 : Panels.Entry := ⟨((135,12,216),(-180,-135,120),(120,-216,-63)),0,5,8⟩
/-- Rotation entry 78 in the three-prime certificates modulo 17. -/
def o17x78 : Panels.Entry := ⟨((135,-204,72),(-120,0,225),(-180,-153,-96)),0,6,2⟩
/-- Rotation entry 79 in the three-prime certificates modulo 17. -/
def o17x79 : Panels.Entry := ⟨((225,-96,-72),(-120,-180,-135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 80 in the three-prime certificates modulo 17. -/
def o17x80 : Panels.Entry := ⟨((107,26,230),(-50,250,-5),(226,43,-110)),1,1,5⟩
/-- Rotation entry 81 in the three-prime certificates modulo 17. -/
def o17x81 : Panels.Entry := ⟨((91,-62,-230),(10,-245,70),(238,34,85)),1,1,12⟩
/-- Rotation entry 82 in the three-prime certificates modulo 17. -/
def o17x82 : Panels.Entry := ⟨((133,106,190),(-70,-190,155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 83 in the three-prime certificates modulo 17. -/
def o17x83 : Panels.Entry := ⟨((91,-62,230),(-10,245,70),(238,34,-85)),2,1,11⟩
/-- Rotation entry 84 in the three-prime certificates modulo 17. -/
def o17x84 : Panels.Entry := ⟨((85,-170,170),(-142,-181,-110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 85 in the three-prime certificates modulo 17. -/
def o17x85 : Panels.Entry := ⟨((187,-134,110),(-34,-187,-170),(170,110,-155)),2,1,18⟩
/-- Rotation entry 86 in the three-prime certificates modulo 17. -/
def o17x86 : Panels.Entry := ⟨((197,-70,-146),(50,245,-50),(-154,-10,-203)),2,3,10⟩
/-- Rotation entry 87 in the three-prime certificates modulo 17. -/
def o17x87 : Panels.Entry := ⟨((-43,-226,-110),(-26,-107,230),(250,-50,5)),2,4,10⟩
/-- Rotation entry 88 in the three-prime certificates modulo 17. -/
def o17x88 : Panels.Entry := ⟨((245,50,-50),(-70,146,-197),(-10,203,154)),2,5,6⟩
/-- Rotation entry 89 in the three-prime certificates modulo 17. -/
def o17x89 : Panels.Entry := ⟨((155,-202,-14),(-190,-139,-98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 90 in the three-prime certificates modulo 17. -/
def o17x90 : Panels.Entry := ⟨((245,-70,10),(-50,-146,203),(-50,-197,-154)),2,6,16⟩
/-- Rotation entry 91 in the three-prime certificates modulo 17. -/
def o17x91 : Panels.Entry := ⟨((85,170,-170),(82,149,190),(226,-118,-5)),3,4,16⟩
/-- Rotation entry 92 in the three-prime certificates modulo 17. -/
def o17x92 : Panels.Entry := ⟨((155,-194,-58),(-170,-85,-170),(110,142,-181)),3,6,8⟩
/-- Rotation entry 93 in the three-prime certificates modulo 17. -/
def o17x93 : Panels.Entry := ⟨((197,154,-50),(-146,203,50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 94 in the three-prime certificates modulo 17. -/
def o17x94 : Panels.Entry := ⟨((-85,-238,-34),(-170,85,-170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 95 in the three-prime certificates modulo 17. -/
def o17x95 : Panels.Entry := ⟨((225,120,0),(0,0,255),(-120,225,0)),0,0,1⟩
/-- Rotation entry 96 in the three-prime certificates modulo 17. -/
def o17x96 : Panels.Entry := ⟨((225,0,-120),(0,255,0),(120,0,225)),0,0,3⟩
/-- Rotation entry 97 in the three-prime certificates modulo 17. -/
def o17x97 : Panels.Entry := ⟨((15,-180,-180),(180,-120,135),(180,135,-120)),0,0,8⟩
/-- Rotation entry 98 in the three-prime certificates modulo 17. -/
def o17x98 : Panels.Entry := ⟨((135,-120,180),(180,180,-15),(120,-135,-180)),0,0,12⟩
/-- Rotation entry 99 in the three-prime certificates modulo 17. -/
def o17x99 : Panels.Entry := ⟨((-5,-230,110),(-190,-70,-155),(170,-85,-170)),2,0,5⟩
/-- Rotation entry 100 in the three-prime certificates modulo 17. -/
def o17x100 : Panels.Entry := ⟨((155,-190,70),(170,170,85),(110,5,-230)),2,0,15⟩
/-- Rotation entry 101 in the three-prime certificates modulo 17. -/
def o17x101 : Panels.Entry := ⟨((-5,50,-250),(-250,-50,-5),(50,-245,-50)),4,0,16⟩
/-- Rotation entry 102 in the three-prime certificates modulo 17. -/
def o17x102 : Panels.Entry := ⟨((135,-180,120),(-204,-153,0),(-72,96,225)),0,4,10⟩
/-- Rotation entry 103 in the three-prime certificates modulo 17. -/
def o17x103 : Panels.Entry := ⟨((-63,-216,-120),(120,-135,180),(216,12,-135)),0,4,11⟩
/-- Rotation entry 104 in the three-prime certificates modulo 17. -/
def o17x104 : Panels.Entry := ⟨((177,-36,-180),(36,252,-15),(-180,15,-180)),0,4,15⟩
/-- Rotation entry 105 in the three-prime certificates modulo 17. -/
def o17x105 : Panels.Entry := ⟨((135,-216,-12),(-120,-63,-216),(-180,-120,135)),0,6,5⟩
/-- Rotation entry 106 in the three-prime certificates modulo 17. -/
def o17x106 : Panels.Entry := ⟨((149,-118,170),(-190,5,170),(-82,-226,-85)),1,1,4⟩
/-- Rotation entry 107 in the three-prime certificates modulo 17. -/
def o17x107 : Panels.Entry := ⟨((245,-34,-62),(70,85,230),(-10,-238,91)),2,5,2⟩
/-- Rotation entry 108 in the three-prime certificates modulo 17. -/
def o17x108 : Panels.Entry := ⟨((-5,-190,-170),(-250,37,-34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 109 in the three-prime certificates modulo 17. -/
def o17x109 : Panels.Entry := ⟨((235,14,-98),(70,155,190),(70,-202,139)),3,5,11⟩
/-- Rotation entry 110 in the three-prime certificates modulo 17. -/
def o17x110 : Panels.Entry := ⟨((85,-238,34),(-230,-70,85),(70,59,238)),3,6,4⟩
/-- Rotation entry 111 in the three-prime certificates modulo 17. -/
def o17x111 : Panels.Entry := ⟨((-5,-226,-118),(190,-82,149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 112 in the three-prime certificates modulo 17. -/
def o17x112 : Panels.Entry := ⟨((5,-230,-110),(-250,-26,43),(50,-107,226)),4,6,7⟩
/-- Rotation entry 113 in the three-prime certificates modulo 17. -/
def o17x113 : Panels.Entry := ⟨((85,-170,170),(34,-170,-187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 114 in the three-prime certificates modulo 17. -/
def o17x114 : Panels.Entry := ⟨((135,-120,-180),(180,180,15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 115 in the three-prime certificates modulo 17. -/
def o17x115 : Panels.Entry := ⟨((187,-166,50),(170,190,-5),(-34,37,250)),4,4,18⟩
/-- Rotation entry 116 in the three-prime certificates modulo 17. -/
def o17x116 : Panels.Entry := ⟨((155,-194,58),(110,142,181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 117 in the three-prime certificates modulo 17. -/
def o17x117 : Panels.Entry := ⟨((85,170,170),(-34,187,-170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 118 in the three-prime certificates modulo 17. -/
def o17x118 : Panels.Entry := ⟨((135,120,180),(-180,180,15),(120,135,-180)),0,0,14⟩
/-- Rotation entry 119 in the three-prime certificates modulo 17. -/
def o17x119 : Panels.Entry := ⟨((-5,250,-50),(50,50,245),(250,-5,-50)),1,0,11⟩
/-- Rotation entry 120 in the three-prime certificates modulo 17. -/
def o17x120 : Panels.Entry := ⟨((245,-10,-70),(70,70,235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 121 in the three-prime certificates modulo 17. -/
def o17x121 : Panels.Entry := ⟨((155,70,-190),(-170,-85,-170),(-110,230,-5)),3,0,12⟩
/-- Rotation entry 122 in the three-prime certificates modulo 17. -/
def o17x122 : Panels.Entry := ⟨((255,0,0),(0,-252,-39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 123 in the three-prime certificates modulo 17. -/
def o17x123 : Panels.Entry := ⟨((155,194,-58),(170,-85,170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 124 in the three-prime certificates modulo 17. -/
def o17x124 : Panels.Entry := ⟨((37,190,-166),(-34,170,187),(250,-5,50)),2,3,12⟩
/-- Rotation entry 125 in the three-prime certificates modulo 17. -/
def o17x125 : Panels.Entry := ⟨((155,110,170),(-194,142,85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 126 in the three-prime certificates modulo 17. -/
def o17x126 : Panels.Entry := ⟨((155,-58,194),(110,-181,-142),(170,170,-85)),1,6,7⟩
/-- Rotation entry 127 in the three-prime certificates modulo 17. -/
def o17x127 : Panels.Entry := ⟨((-5,110,-230),(190,155,70),(170,-170,-85)),3,0,5⟩
/-- Rotation entry 128 in the three-prime certificates modulo 17. -/
def o17x128 : Panels.Entry := ⟨((-5,-110,-230),(-250,-43,26),(-50,226,-107)),1,5,7⟩
/-- Rotation entry 129 in the three-prime certificates modulo 17. -/
def o17x129 : Panels.Entry := ⟨((85,170,-170),(-34,187,170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 130 in the three-prime certificates modulo 17. -/
def o17x130 : Panels.Entry := ⟨((-85,-170,-170),(-238,34,85),(-34,187,-170)),4,4,0⟩
/-- Rotation entry 131 in the three-prime certificates modulo 17. -/
def o17x131 : Panels.Entry := ⟨((-15,-180,-180),(-180,-120,135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 132 in the three-prime certificates modulo 17. -/
def o17x132 : Panels.Entry := ⟨((85,-230,70),(170,110,155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 133 in the three-prime certificates modulo 17. -/
def o17x133 : Panels.Entry := ⟨((-5,-50,-250),(-250,50,-5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 134 in the three-prime certificates modulo 17. -/
def o17x134 : Panels.Entry := ⟨((63,-216,-120),(-120,-135,180),(-216,12,-135)),0,1,14⟩
/-- Rotation entry 135 in the three-prime certificates modulo 17. -/
def o17x135 : Panels.Entry := ⟨((-39,0,-252),(0,255,0),(252,0,-39)),0,2,2⟩
/-- Rotation entry 136 in the three-prime certificates modulo 17. -/
def o17x136 : Panels.Entry := ⟨((225,-120,0),(-72,-135,204),(-96,-180,-153)),0,2,4⟩
/-- Rotation entry 137 in the three-prime certificates modulo 17. -/
def o17x137 : Panels.Entry := ⟨((153,-180,96),(204,135,-72),(0,-120,-225)),0,3,18⟩
/-- Rotation entry 138 in the three-prime certificates modulo 17. -/
def o17x138 : Panels.Entry := ⟨((153,-204,0),(180,135,120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 139 in the three-prime certificates modulo 17. -/
def o17x139 : Panels.Entry := ⟨((-153,-96,-180),(0,-225,120),(204,-72,-135)),0,4,18⟩
/-- Rotation entry 140 in the three-prime certificates modulo 17. -/
def o17x140 : Panels.Entry := ⟨((-135,-216,12),(-120,63,-216),(180,-120,-135)),0,5,7⟩
/-- Rotation entry 141 in the three-prime certificates modulo 17. -/
def o17x141 : Panels.Entry := ⟨((-135,-12,-216),(-180,-135,120),(120,-216,-63)),0,5,8⟩
/-- Rotation entry 142 in the three-prime certificates modulo 17. -/
def o17x142 : Panels.Entry := ⟨((15,36,-252),(180,177,36),(180,-180,-15)),0,5,14⟩
/-- Rotation entry 143 in the three-prime certificates modulo 17. -/
def o17x143 : Panels.Entry := ⟨((255,0,0),(0,-231,108),(0,-108,-231)),0,6,17⟩
/-- Rotation entry 144 in the three-prime certificates modulo 17. -/
def o17x144 : Panels.Entry := ⟨((85,-170,-170),(82,-149,190),(-226,-118,5)),1,1,10⟩
/-- Rotation entry 145 in the three-prime certificates modulo 17. -/
def o17x145 : Panels.Entry := ⟨((43,-226,-110),(26,-107,230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 146 in the three-prime certificates modulo 17. -/
def o17x146 : Panels.Entry := ⟨((85,-70,-230),(-238,-59,-70),(-34,238,-85)),3,1,17⟩
/-- Rotation entry 147 in the three-prime certificates modulo 17. -/
def o17x147 : Panels.Entry := ⟨((37,-250,-34),(-166,-50,187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 148 in the three-prime certificates modulo 17. -/
def o17x148 : Panels.Entry := ⟨((43,110,-226),(-26,230,107),(250,5,50)),4,2,14⟩
/-- Rotation entry 149 in the three-prime certificates modulo 17. -/
def o17x149 : Panels.Entry := ⟨((-59,-70,-238),(70,230,-85),(238,-85,-34)),4,3,1⟩
/-- Rotation entry 150 in the three-prime certificates modulo 17. -/
def o17x150 : Panels.Entry := ⟨((-85,-170,-170),(-194,155,-58),(142,110,-181)),4,3,15⟩
/-- Rotation entry 151 in the three-prime certificates modulo 17. -/
def o17x151 : Panels.Entry := ⟨((-5,-250,50),(110,43,226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 152 in the three-prime certificates modulo 17. -/
def o17x152 : Panels.Entry := ⟨((-15,-180,180),(180,120,135),(180,-135,-120)),0,0,6⟩
/-- Rotation entry 153 in the three-prime certificates modulo 17. -/
def o17x153 : Panels.Entry := ⟨((153,-96,-180),(0,-225,120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 154 in the three-prime certificates modulo 17. -/
def o17x154 : Panels.Entry := ⟨((153,0,204),(96,225,-72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 155 in the three-prime certificates modulo 17. -/
def o17x155 : Panels.Entry := ⟨((135,-180,120),(-72,96,225),(-204,-153,0)),0,4,10⟩
/-- Rotation entry 156 in the three-prime certificates modulo 17. -/
def o17x156 : Panels.Entry := ⟨((197,50,-154),(146,50,203),(-70,245,-10)),1,2,8⟩
/-- Rotation entry 157 in the three-prime certificates modulo 17. -/
def o17x157 : Panels.Entry := ⟨((155,190,-70),(-70,133,206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 158 in the three-prime certificates modulo 17. -/
def o17x158 : Panels.Entry := ⟨((5,-190,170),(-250,-37,-34),(50,-166,-187)),1,6,1⟩
/-- Rotation entry 159 in the three-prime certificates modulo 17. -/
def o17x159 : Panels.Entry := ⟨((-85,-170,-170),(-170,170,-85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 160 in the three-prime certificates modulo 17. -/
def o17x160 : Panels.Entry := ⟨((-85,-194,142),(-170,-58,-181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 161 in the three-prime certificates modulo 17. -/
def o17x161 : Panels.Entry := ⟨((-135,-120,-180),(-180,180,15),(120,135,-180)),0,0,14⟩
/-- Rotation entry 162 in the three-prime certificates modulo 17. -/
def o17x162 : Panels.Entry := ⟨((-155,-110,-170),(-190,5,170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 163 in the three-prime certificates modulo 17. -/
def o17x163 : Panels.Entry := ⟨((15,-180,-180),(-36,-180,177),(-252,15,-36)),0,2,8⟩
/-- Rotation entry 164 in the three-prime certificates modulo 17. -/
def o17x164 : Panels.Entry := ⟨((-85,-142,-194),(-170,-110,155),(-170,181,-58)),2,6,18⟩
/-- Rotation entry 165 in the three-prime certificates modulo 17. -/
def o17x165 : Panels.Entry := ⟨((43,-250,-26),(110,-5,230),(-226,-50,107)),3,2,10⟩
/-- Rotation entry 166 in the three-prime certificates modulo 17. -/
def o17x166 : Panels.Entry := ⟨((5,110,-230),(-190,155,70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 167 in the three-prime certificates modulo 17. -/
def o17x167 : Panels.Entry := ⟨((155,-110,-170),(190,5,170),(-70,-230,85)),4,0,1⟩
/-- Rotation entry 168 in the three-prime certificates modulo 17. -/
def o17x168 : Panels.Entry := ⟨((-177,-36,-180),(-36,252,-15),(180,15,-180)),0,1,10⟩
/-- Rotation entry 169 in the three-prime certificates modulo 17. -/
def o17x169 : Panels.Entry := ⟨((-149,-170,-118),(-190,170,-5),(82,85,-226)),2,3,2⟩
/-- Rotation entry 170 in the three-prime certificates modulo 17. -/
def o17x170 : Panels.Entry := ⟨((-85,170,-170),(-170,-170,-85),(170,-85,-170)),2,0,0⟩
/-- Rotation entry 171 in the three-prime certificates modulo 17. -/
def o17x171 : Panels.Entry := ⟨((85,-170,-170),(194,155,-58),(-142,110,-181)),1,2,10⟩
/-- Rotation entry 172 in the three-prime certificates modulo 17. -/
def o17x172 : Panels.Entry := ⟨((85,-170,-170),(170,170,-85),(170,-85,170)),1,0,0⟩
/-- Rotation entry 173 in the three-prime certificates modulo 17. -/
def o17x173 : Panels.Entry := ⟨((235,-70,-70),(70,-10,245),(70,245,-10)),4,0,5⟩
/-- Rotation entry 174 in the three-prime certificates modulo 17. -/
def o17x174 : Panels.Entry := ⟨((-15,36,-252),(-180,177,36),(-180,-180,-15)),0,5,11⟩
/-- Rotation entry 175 in the three-prime certificates modulo 17. -/
def o17x175 : Panels.Entry := ⟨((85,70,-230),(34,238,85),(-238,59,-70)),1,4,18⟩
/-- Rotation entry 176 in the three-prime certificates modulo 17. -/
def o17x176 : Panels.Entry := ⟨((-85,-34,-238),(-70,-238,59),(230,-85,-70)),1,6,2⟩
/-- Rotation entry 177 in the three-prime certificates modulo 17. -/
def o17x177 : Panels.Entry := ⟨((235,70,-70),(98,-139,190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 178 in the three-prime certificates modulo 17. -/
def o17x178 : Panels.Entry := ⟨((187,134,-110),(170,-110,155),(34,-187,-170)),3,4,18⟩
/-- Rotation entry 179 in the three-prime certificates modulo 17. -/
def o17x179 : Panels.Entry := ⟨((5,-170,-190),(50,187,-166),(250,-34,37)),3,6,2⟩
/-- Rotation entry 180 in the three-prime certificates modulo 17. -/
def o17x180 : Panels.Entry := ⟨((-15,180,-180),(-252,15,36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 181 in the three-prime certificates modulo 17. -/
def o17x181 : Panels.Entry := ⟨((-15,180,-180),(-36,177,180),(252,36,15)),0,1,7⟩
/-- Rotation entry 182 in the three-prime certificates modulo 17. -/
def o17x182 : Panels.Entry := ⟨((153,180,-96),(0,120,225),(-204,135,-72)),0,2,18⟩
/-- Rotation entry 183 in the three-prime certificates modulo 17. -/
def o17x183 : Panels.Entry := ⟨((5,-250,50),(230,26,107),(110,-43,-226)),1,6,11⟩
/-- Rotation entry 184 in the three-prime certificates modulo 17. -/
def o17x184 : Panels.Entry := ⟨((-155,-70,-190),(14,235,-98),(202,-70,-139)),4,2,11⟩
/-- Rotation entry 185 in the three-prime certificates modulo 17. -/
def o17x185 : Panels.Entry := ⟨((15,180,-180),(252,15,36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 186 in the three-prime certificates modulo 17. -/
def o17x186 : Panels.Entry := ⟨((85,-142,-194),(170,-110,155),(170,181,-58)),3,6,18⟩
/-- Rotation entry 187 in the three-prime certificates modulo 17. -/
def o17x187 : Panels.Entry := ⟨((245,-10,70),(70,70,-235),(10,-245,-70)),2,0,11⟩
/-- Rotation entry 188 in the three-prime certificates modulo 17. -/
def o17x188 : Panels.Entry := ⟨((187,-166,-50),(-34,37,-250),(-170,-190,-5)),3,4,17⟩
/-- Rotation entry 189 in the three-prime certificates modulo 17. -/
def o17x189 : Panels.Entry := ⟨((187,-34,170),(-166,37,190),(50,250,-5)),4,1,8⟩
/-- Rotation entry 190 in the three-prime certificates modulo 17. -/
def o17x190 : Panels.Entry := ⟨((155,-170,-110),(-58,-170,181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 191 in the three-prime certificates modulo 17. -/
def o17x191 : Panels.Entry := ⟨((85,-170,170),(-238,-85,34),(-34,170,187)),2,3,0⟩
/-- Rotation entry 192 in the three-prime certificates modulo 17. -/
def o17x192 : Panels.Entry := ⟨((5,-50,-250),(250,50,-5),(50,-245,50)),3,0,15⟩
/-- Rotation entry 193 in the three-prime certificates modulo 17. -/
def o17x193 : Panels.Entry := ⟨((187,170,-34),(-170,170,-85),(-34,85,238)),4,2,0⟩
/-- Rotation entry 194 in the three-prime certificates modulo 17. -/
def o17x194 : Panels.Entry := ⟨((5,50,-250),(-50,-245,-50),(250,-50,-5)),1,0,9⟩
/-- Rotation entry 195 in the three-prime certificates modulo 17. -/
def o17x195 : Panels.Entry := ⟨((235,-70,70),(-70,10,245),(70,245,10)),3,0,6⟩
/-- Rotation entry 196 in the three-prime certificates modulo 17. -/
def o17x196 : Panels.Entry := ⟨((245,-50,-50),(-50,-250,5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 197 in the three-prime certificates modulo 17. -/
def o17x197 : Panels.Entry := ⟨((139,190,-98),(-202,155,14),(-70,-70,-235)),1,2,12⟩
/-- Rotation entry 198 in the three-prime certificates modulo 17. -/
def o17x198 : Panels.Entry := ⟨((235,70,70),(-14,-155,202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 199 in the three-prime certificates modulo 17. -/
def o17x199 : Panels.Entry := ⟨((107,50,-226),(-230,-5,-110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 200 in the three-prime certificates modulo 17. -/
def o17x200 : Panels.Entry := ⟨((245,-10,-70),(62,-91,230),(-34,-238,-85)),1,4,12⟩
/-- Rotation entry 201 in the three-prime certificates modulo 17. -/
def o17x201 : Panels.Entry := ⟨((155,170,-110),(-194,85,-142),(-58,170,181)),2,2,2⟩
/-- Rotation entry 202 in the three-prime certificates modulo 17. -/
def o17x202 : Panels.Entry := ⟨((133,190,-106),(-206,70,-133),(70,-155,-190)),2,2,14⟩
/-- Rotation entry 203 in the three-prime certificates modulo 17. -/
def o17x203 : Panels.Entry := ⟨((229,-110,-22),(-110,-230,5),(-22,5,-254)),2,3,13⟩
/-- Rotation entry 204 in the three-prime certificates modulo 17. -/
def o17x204 : Panels.Entry := ⟨((-5,250,50),(-170,34,-187),(190,37,-166)),2,6,12⟩
/-- Rotation entry 205 in the three-prime certificates modulo 17. -/
def o17x205 : Panels.Entry := ⟨((-5,226,-118),(-170,85,170),(190,82,149)),2,6,13⟩
/-- Rotation entry 206 in the three-prime certificates modulo 17. -/
def o17x206 : Panels.Entry := ⟨((149,-170,-118),(-82,85,-226),(190,170,-5)),3,2,3⟩
/-- Rotation entry 207 in the three-prime certificates modulo 17. -/
def o17x207 : Panels.Entry := ⟨((91,230,-62),(-238,85,-34),(-10,70,245)),3,2,9⟩
/-- Rotation entry 208 in the three-prime certificates modulo 17. -/
def o17x208 : Panels.Entry := ⟨((85,170,-170),(-226,-5,-118),(-82,190,149)),3,2,11⟩
/-- Rotation entry 209 in the three-prime certificates modulo 17. -/
def o17x209 : Panels.Entry := ⟨((59,238,-70),(-238,34,-85),(70,-85,-230)),3,4,3⟩
/-- Rotation entry 210 in the three-prime certificates modulo 17. -/
def o17x210 : Panels.Entry := ⟨((139,98,190),(70,-235,70),(202,14,-155)),3,4,9⟩
/-- Rotation entry 211 in the three-prime certificates modulo 17. -/
def o17x211 : Panels.Entry := ⟨((245,34,62),(-70,85,230),(10,-238,91)),3,5,3⟩
/-- Rotation entry 212 in the three-prime certificates modulo 17. -/
def o17x212 : Panels.Entry := ⟨((5,250,50),(-190,37,-166),(170,34,-187)),3,6,13⟩
/-- Rotation entry 213 in the three-prime certificates modulo 17. -/
def o17x213 : Panels.Entry := ⟨((155,190,70),(70,-133,206),(190,-106,-133)),4,5,9⟩
/-- Rotation entry 214 in the three-prime certificates modulo 17. -/
def o17x214 : Panels.Entry := ⟨((5,170,-190),(-230,85,70),(-110,-170,-155)),1,0,2⟩
/-- Rotation entry 215 in the three-prime certificates modulo 17. -/
def o17x215 : Panels.Entry := ⟨((245,10,70),(-70,70,235),(10,245,-70)),4,0,13⟩
/-- Rotation entry 216 in the three-prime certificates modulo 17. -/
def o17x216 : Panels.Entry := ⟨((225,0,-120),(96,-153,180),(72,204,135)),0,4,3⟩
/-- Rotation entry 217 in the three-prime certificates modulo 17. -/
def o17x217 : Panels.Entry := ⟨((135,204,72),(180,-153,96),(120,0,-225)),0,5,2⟩
/-- Rotation entry 218 in the three-prime certificates modulo 17. -/
def o17x218 : Panels.Entry := ⟨((85,70,-230),(34,-245,-62),(-238,-10,-91)),1,3,18⟩
/-- Rotation entry 219 in the three-prime certificates modulo 17. -/
def o17x219 : Panels.Entry := ⟨((-133,190,-106),(-70,-155,-190),(206,70,-133)),3,3,11⟩
/-- Rotation entry 220 in the three-prime certificates modulo 17. -/
def o17x220 : Panels.Entry := ⟨((-85,238,-34),(170,85,170),(170,34,-187)),3,6,0⟩
/-- Rotation entry 221 in the three-prime certificates modulo 17. -/
def o17x221 : Panels.Entry := ⟨((-135,180,-120),(-120,-180,-135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 222 in the three-prime certificates modulo 17. -/
def o17x222 : Panels.Entry := ⟨((-5,-118,-226),(-190,-149,82),(-170,170,-85)),4,6,9⟩
/-- Rotation entry 223 in the three-prime certificates modulo 17. -/
def o17x223 : Panels.Entry := ⟨((15,180,-180),(36,177,180),(-252,36,15)),0,4,6⟩
/-- Rotation entry 224 in the three-prime certificates modulo 17. -/
def o17x224 : Panels.Entry := ⟨((-153,180,-96),(0,120,225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 225 in the three-prime certificates modulo 17. -/
def o17x225 : Panels.Entry := ⟨((155,170,110),(-70,-85,230),(-190,170,5)),1,0,3⟩
/-- Rotation entry 226 in the three-prime certificates modulo 17. -/
def o17x226 : Panels.Entry := ⟨((37,250,34),(166,-50,187),(190,-5,-170)),1,3,4⟩
/-- Rotation entry 227 in the three-prime certificates modulo 17. -/
def o17x227 : Panels.Entry := ⟨((245,50,50),(70,-197,-146),(10,154,-203)),1,5,5⟩
/-- Rotation entry 228 in the three-prime certificates modulo 17. -/
def o17x228 : Panels.Entry := ⟨((85,238,-34),(-170,85,170),(-170,34,-187)),2,6,0⟩
/-- Rotation entry 229 in the three-prime certificates modulo 17. -/
def o17x229 : Panels.Entry := ⟨((133,206,70),(-190,70,155),(106,-133,190)),3,4,8⟩
/-- Rotation entry 230 in the three-prime certificates modulo 17. -/
def o17x230 : Panels.Entry := ⟨((187,-170,34),(-166,-190,-37),(-50,-5,250)),1,3,5⟩
/-- Rotation entry 231 in the three-prime certificates modulo 17. -/
def o17x231 : Panels.Entry := ⟨((245,-50,50),(50,-5,-250),(-50,-250,-5)),3,0,7⟩
/-- Rotation entry 232 in the three-prime certificates modulo 17. -/
def o17x232 : Panels.Entry := ⟨((-85,170,170),(170,-85,170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 233 in the three-prime certificates modulo 17. -/
def o17x233 : Panels.Entry := ⟨((-153,204,0),(204,153,0),(0,0,255)),0,4,0⟩
/-- Rotation entry 234 in the three-prime certificates modulo 17. -/
def o17x234 : Panels.Entry := ⟨((-255,0,0),(0,-153,-204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 235 in the three-prime certificates modulo 17. -/
def o17x235 : Panels.Entry := ⟨((-245,10,-70),(10,-245,-70),(-70,-70,235)),2,0,11⟩
/-- Rotation entry 236 in the three-prime certificates modulo 17. -/
def o17x236 : Panels.Entry := ⟨((-245,70,-10),(-10,-70,-245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 237 in the three-prime certificates modulo 17. -/
def o17x237 : Panels.Entry := ⟨((-5,110,230),(170,-170,85),(-190,-155,70)),4,0,6⟩
/-- Rotation entry 238 in the three-prime certificates modulo 17. -/
def o17x238 : Panels.Entry := ⟨((-245,-70,-10),(70,-235,-70),(10,-70,245)),4,0,10⟩
/-- Rotation entry 239 in the three-prime certificates modulo 17. -/
def o17x239 : Panels.Entry := ⟨((-15,180,180),(36,-177,180),(-252,-36,15)),0,1,8⟩
/-- Rotation entry 240 in the three-prime certificates modulo 17. -/
def o17x240 : Panels.Entry := ⟨((-135,120,180),(216,63,120),(-12,-216,135)),0,1,11⟩
/-- Rotation entry 241 in the three-prime certificates modulo 17. -/
def o17x241 : Panels.Entry := ⟨((-153,96,-180),(0,-225,-120),(-204,-72,135)),0,1,17⟩
/-- Rotation entry 242 in the three-prime certificates modulo 17. -/
def o17x242 : Panels.Entry := ⟨((-225,-120,0),(96,-180,153),(-72,135,204)),0,2,1⟩
/-- Rotation entry 243 in the three-prime certificates modulo 17. -/
def o17x243 : Panels.Entry := ⟨((-135,120,-180),(72,225,96),(-204,0,153)),0,2,12⟩
/-- Rotation entry 244 in the three-prime certificates modulo 17. -/
def o17x244 : Panels.Entry := ⟨((-153,180,96),(204,135,72),(0,120,-225)),0,2,17⟩
/-- Rotation entry 245 in the three-prime certificates modulo 17. -/
def o17x245 : Panels.Entry := ⟨((-135,180,-120),(12,-135,-216),(-216,-120,63)),0,3,10⟩
/-- Rotation entry 246 in the three-prime certificates modulo 17. -/
def o17x246 : Panels.Entry := ⟨((-177,180,36),(180,180,-15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 247 in the three-prime certificates modulo 17. -/
def o17x247 : Panels.Entry := ⟨((-225,-72,96),(120,-135,180),(0,204,153)),0,6,11⟩
/-- Rotation entry 248 in the three-prime certificates modulo 17. -/
def o17x248 : Panels.Entry := ⟨((-197,154,50),(146,203,-50),(-70,-10,-245)),2,1,7⟩
/-- Rotation entry 249 in the three-prime certificates modulo 17. -/
def o17x249 : Panels.Entry := ⟨((-155,70,-190),(14,-235,-98),(-202,-70,139)),2,2,13⟩
/-- Rotation entry 250 in the three-prime certificates modulo 17. -/
def o17x250 : Panels.Entry := ⟨((-85,230,70),(238,70,59),(-34,-85,238)),2,2,18⟩
/-- Rotation entry 251 in the three-prime certificates modulo 17. -/
def o17x251 : Panels.Entry := ⟨((-91,-10,238),(-62,-245,-34),(-230,70,-85)),2,3,1⟩
/-- Rotation entry 252 in the three-prime certificates modulo 17. -/
def o17x252 : Panels.Entry := ⟨((-155,-170,110),(170,-34,187),(-110,187,134)),2,6,2⟩
/-- Rotation entry 253 in the three-prime certificates modulo 17. -/
def o17x253 : Panels.Entry := ⟨((-203,146,-50),(10,-70,-245),(154,197,-50)),3,1,9⟩
/-- Rotation entry 254 in the three-prime certificates modulo 17. -/
def o17x254 : Panels.Entry := ⟨((-203,-154,10),(-50,50,-245),(-146,197,70)),3,1,13⟩
/-- Rotation entry 255 in the three-prime certificates modulo 17. -/
def o17x255 : Panels.Entry := ⟨((-203,-10,154),(50,-245,50),(-146,-70,-197)),3,3,15⟩
/-- Rotation entry 256 in the three-prime certificates modulo 17. -/
def o17x256 : Panels.Entry := ⟨((-245,-70,10),(50,-197,-154),(50,-146,203)),3,6,9⟩
/-- Rotation entry 257 in the three-prime certificates modulo 17. -/
def o17x257 : Panels.Entry := ⟨((-85,142,194),(170,181,-58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 258 in the three-prime certificates modulo 17. -/
def o17x258 : Panels.Entry := ⟨((-5,230,110),(22,110,-229),(-254,5,-22)),4,2,7⟩
/-- Rotation entry 259 in the three-prime certificates modulo 17. -/
def o17x259 : Panels.Entry := ⟨((-181,-110,142),(170,-170,85),(58,155,194)),4,2,9⟩
/-- Rotation entry 260 in the three-prime certificates modulo 17. -/
def o17x260 : Panels.Entry := ⟨((-85,34,238),(70,-238,59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 261 in the three-prime certificates modulo 17. -/
def o17x261 : Panels.Entry := ⟨((-255,0,0),(0,0,-255),(0,255,0)),0,0,0⟩
/-- Rotation entry 262 in the three-prime certificates modulo 17. -/
def o17x262 : Panels.Entry := ⟨((-187,-170,-34),(34,-85,238),(170,-170,-85)),3,3,0⟩
/-- Rotation entry 263 in the three-prime certificates modulo 17. -/
def o17x263 : Panels.Entry := ⟨((-135,120,-180),(120,-135,-180),(-180,-180,15)),0,0,12⟩
/-- Rotation entry 264 in the three-prime certificates modulo 17. -/
def o17x264 : Panels.Entry := ⟨((-135,-180,-120),(180,-15,-180),(120,-180,135)),0,0,16⟩
/-- Rotation entry 265 in the three-prime certificates modulo 17. -/
def o17x265 : Panels.Entry := ⟨((-155,-170,110),(190,-170,5),(-70,-85,-230)),2,0,2⟩
/-- Rotation entry 266 in the three-prime certificates modulo 17. -/
def o17x266 : Panels.Entry := ⟨((-155,-110,170),(-70,230,85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 267 in the three-prime certificates modulo 17. -/
def o17x267 : Panels.Entry := ⟨((-235,-70,70),(70,10,245),(70,-245,-10)),2,0,7⟩
/-- Rotation entry 268 in the three-prime certificates modulo 17. -/
def o17x268 : Panels.Entry := ⟨((-225,0,120),(-72,204,-135),(-96,-153,-180)),0,1,3⟩
/-- Rotation entry 269 in the three-prime certificates modulo 17. -/
def o17x269 : Panels.Entry := ⟨((-153,0,-204),(180,120,-135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 270 in the three-prime certificates modulo 17. -/
def o17x270 : Panels.Entry := ⟨((-231,0,108),(108,0,231),(0,-255,0)),0,3,2⟩
/-- Rotation entry 271 in the three-prime certificates modulo 17. -/
def o17x271 : Panels.Entry := ⟨((-255,0,0),(0,231,108),(0,-108,231)),0,5,18⟩
/-- Rotation entry 272 in the three-prime certificates modulo 17. -/
def o17x272 : Panels.Entry := ⟨((-37,-166,-190),(-34,-187,170),(-250,50,5)),1,1,9⟩
/-- Rotation entry 273 in the three-prime certificates modulo 17. -/
def o17x273 : Panels.Entry := ⟨((-181,170,-58),(142,85,-194),(-110,-170,-155)),1,2,2⟩
/-- Rotation entry 274 in the three-prime certificates modulo 17. -/
def o17x274 : Panels.Entry := ⟨((-197,70,-146),(50,245,50),(154,10,-203)),1,2,9⟩
/-- Rotation entry 275 in the three-prime certificates modulo 17. -/
def o17x275 : Panels.Entry := ⟨((-187,170,-34),(50,5,-250),(-166,-190,-37)),1,3,5⟩
/-- Rotation entry 276 in the three-prime certificates modulo 17. -/
def o17x276 : Panels.Entry := ⟨((-155,-170,-110),(170,-34,-187),(110,-187,134)),1,5,3⟩
/-- Rotation entry 277 in the three-prime certificates modulo 17. -/
def o17x277 : Panels.Entry := ⟨((-235,98,14),(70,139,202),(-70,-190,155)),1,5,10⟩
/-- Rotation entry 278 in the three-prime certificates modulo 17. -/
def o17x278 : Panels.Entry := ⟨((-85,-34,-238),(70,-245,10),(-230,-62,91)),1,6,8⟩
/-- Rotation entry 279 in the three-prime certificates modulo 17. -/
def o17x279 : Panels.Entry := ⟨((-187,50,166),(34,250,-37),(-170,-5,-190)),2,3,18⟩
/-- Rotation entry 280 in the three-prime certificates modulo 17. -/
def o17x280 : Panels.Entry := ⟨((-245,10,-70),(50,203,-146),(-50,154,197)),2,5,11⟩
/-- Rotation entry 281 in the three-prime certificates modulo 17. -/
def o17x281 : Panels.Entry := ⟨((-245,-50,50),(10,154,203),(70,-197,146)),2,6,6⟩
/-- Rotation entry 282 in the three-prime certificates modulo 17. -/
def o17x282 : Panels.Entry := ⟨((-5,-50,-250),(110,-226,43),(-230,-107,26)),2,6,10⟩
/-- Rotation entry 283 in the three-prime certificates modulo 17. -/
def o17x283 : Panels.Entry := ⟨((-155,110,-170),(-58,181,170),(-194,-142,85)),3,1,1⟩
/-- Rotation entry 284 in the three-prime certificates modulo 17. -/
def o17x284 : Panels.Entry := ⟨((-85,-230,-70),(238,-91,10),(-34,-62,245)),3,1,18⟩
/-- Rotation entry 285 in the three-prime certificates modulo 17. -/
def o17x285 : Panels.Entry := ⟨((-187,-110,134),(170,-155,110),(-34,-170,-187)),3,2,17⟩
/-- Rotation entry 286 in the three-prime certificates modulo 17. -/
def o17x286 : Panels.Entry := ⟨((-155,110,-170),(110,-134,-187),(-170,-187,34)),3,5,1⟩
/-- Rotation entry 287 in the three-prime certificates modulo 17. -/
def o17x287 : Panels.Entry := ⟨((-5,-190,-170),(50,166,-187),(-250,37,-34)),3,5,4⟩
/-- Rotation entry 288 in the three-prime certificates modulo 17. -/
def o17x288 : Panels.Entry := ⟨((5,-170,-190),(50,187,-166),(-250,34,-37)),3,6,2⟩
/-- Rotation entry 289 in the three-prime certificates modulo 17. -/
def o17x289 : Panels.Entry := ⟨((-155,-190,70),(190,-106,133),(70,-133,-206)),3,6,10⟩
/-- Rotation entry 290 in the three-prime certificates modulo 17. -/
def o17x290 : Panels.Entry := ⟨((5,-110,-230),(22,-229,110),(-254,-22,5)),4,1,6⟩
/-- Rotation entry 291 in the three-prime certificates modulo 17. -/
def o17x291 : Panels.Entry := ⟨((-203,146,50),(-10,70,-245),(-154,-197,-50)),4,1,10⟩
/-- Rotation entry 292 in the three-prime certificates modulo 17. -/
def o17x292 : Panels.Entry := ⟨((-203,-154,-10),(146,-197,70),(-50,50,245)),4,1,14⟩
/-- Rotation entry 293 in the three-prime certificates modulo 17. -/
def o17x293 : Panels.Entry := ⟨((-181,-110,142),(170,-170,85),(-58,-155,-194)),4,2,9⟩
/-- Rotation entry 294 in the three-prime certificates modulo 17. -/
def o17x294 : Panels.Entry := ⟨((-59,-70,-238),(70,230,-85),(-238,85,34)),4,3,1⟩
/-- Rotation entry 295 in the three-prime certificates modulo 17. -/
def o17x295 : Panels.Entry := ⟨((-133,-206,70),(106,-133,-190),(-190,70,-155)),4,4,7⟩
/-- Rotation entry 296 in the three-prime certificates modulo 17. -/
def o17x296 : Panels.Entry := ⟨((-229,22,-110),(22,254,5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 297 in the three-prime certificates modulo 17. -/
def o17x297 : Panels.Entry := ⟨((-139,-98,190),(70,-235,-70),(-202,-14,-155)),4,4,10⟩
/-- Rotation entry 298 in the three-prime certificates modulo 17. -/
def o17x298 : Panels.Entry := ⟨((-153,0,204),(0,-255,0),(-204,0,-153)),0,3,0⟩
/-- Rotation entry 299 in the three-prime certificates modulo 17. -/
def o17x299 : Panels.Entry := ⟨((-187,-34,170),(-34,-238,-85),(-170,85,-170)),1,4,0⟩
/-- Rotation entry 300 in the three-prime certificates modulo 17. -/
def o17x300 : Panels.Entry := ⟨((-187,-34,-170),(170,-85,-170),(-34,-238,85)),2,4,0⟩
/-- Rotation entry 301 in the three-prime certificates modulo 17. -/
def o17x301 : Panels.Entry := ⟨((-187,-170,34),(-34,85,238),(170,-170,85)),4,2,0⟩
/-- Rotation entry 302 in the three-prime certificates modulo 17. -/
def o17x302 : Panels.Entry := ⟨((-255,0,0),(0,-120,225),(0,225,120)),0,0,17⟩
/-- Rotation entry 303 in the three-prime certificates modulo 17. -/
def o17x303 : Panels.Entry := ⟨((-155,-190,-70),(110,-5,-230),(-170,170,-85)),4,0,9⟩
/-- Rotation entry 304 in the three-prime certificates modulo 17. -/
def o17x304 : Panels.Entry := ⟨((-153,-204,0),(180,-135,-120),(96,-72,225)),0,1,6⟩
/-- Rotation entry 305 in the three-prime certificates modulo 17. -/
def o17x305 : Panels.Entry := ⟨((-135,180,120),(-12,135,-216),(-216,-120,-63)),0,2,9⟩
/-- Rotation entry 306 in the three-prime certificates modulo 17. -/
def o17x306 : Panels.Entry := ⟨((-177,180,-36),(36,-15,-252),(-180,-180,-15)),0,2,11⟩
/-- Rotation entry 307 in the three-prime certificates modulo 17. -/
def o17x307 : Panels.Entry := ⟨((-135,-204,-72),(120,0,-225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 308 in the three-prime certificates modulo 17. -/
def o17x308 : Panels.Entry := ⟨((-135,12,216),(180,-135,120),(-120,-216,-63)),0,5,5⟩
/-- Rotation entry 309 in the three-prime certificates modulo 17. -/
def o17x309 : Panels.Entry := ⟨((-135,-204,72),(120,0,225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 310 in the three-prime certificates modulo 17. -/
def o17x310 : Panels.Entry := ⟨((-225,-96,-72),(120,-180,-135),(0,153,-204)),0,6,15⟩
/-- Rotation entry 311 in the three-prime certificates modulo 17. -/
def o17x311 : Panels.Entry := ⟨((-197,154,-50),(146,203,50),(70,10,-245)),1,1,8⟩
/-- Rotation entry 312 in the three-prime certificates modulo 17. -/
def o17x312 : Panels.Entry := ⟨((-85,170,-170),(-82,149,190),(-226,-118,-5)),2,1,9⟩
/-- Rotation entry 313 in the three-prime certificates modulo 17. -/
def o17x313 : Panels.Entry := ⟨((-155,-194,-58),(170,-85,-170),(-110,142,-181)),2,6,5⟩
/-- Rotation entry 314 in the three-prime certificates modulo 17. -/
def o17x314 : Panels.Entry := ⟨((-197,-70,-146),(-50,245,-50),(154,-10,-203)),3,2,15⟩
/-- Rotation entry 315 in the three-prime certificates modulo 17. -/
def o17x315 : Panels.Entry := ⟨((-85,-170,170),(142,-181,-110),(-194,-58,-155)),3,4,11⟩
/-- Rotation entry 316 in the three-prime certificates modulo 17. -/
def o17x316 : Panels.Entry := ⟨((-91,-62,230),(10,245,70),(-238,34,-85)),3,4,14⟩
/-- Rotation entry 317 in the three-prime certificates modulo 17. -/
def o17x317 : Panels.Entry := ⟨((-187,-134,110),(34,-187,-170),(-170,110,-155)),3,4,18⟩
/-- Rotation entry 318 in the three-prime certificates modulo 17. -/
def o17x318 : Panels.Entry := ⟨((-245,50,-50),(70,146,-197),(10,203,154)),3,5,7⟩
/-- Rotation entry 319 in the three-prime certificates modulo 17. -/
def o17x319 : Panels.Entry := ⟨((-245,-70,10),(50,-146,203),(50,-197,-154)),3,6,9⟩
/-- Rotation entry 320 in the three-prime certificates modulo 17. -/
def o17x320 : Panels.Entry := ⟨((-155,-202,-14),(190,-139,-98),(70,-70,235)),3,6,14⟩
/-- Rotation entry 321 in the three-prime certificates modulo 17. -/
def o17x321 : Panels.Entry := ⟨((-133,106,190),(70,-190,155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 322 in the three-prime certificates modulo 17. -/
def o17x322 : Panels.Entry := ⟨((-107,26,230),(50,250,-5),(-226,43,-110)),4,4,8⟩
/-- Rotation entry 323 in the three-prime certificates modulo 17. -/
def o17x323 : Panels.Entry := ⟨((-91,-62,-230),(-10,-245,70),(-238,34,85)),4,4,13⟩
/-- Rotation entry 324 in the three-prime certificates modulo 17. -/
def o17x324 : Panels.Entry := ⟨((85,-238,-34),(170,85,-170),(-170,-34,-187)),4,5,0⟩
/-- Rotation entry 325 in the three-prime certificates modulo 17. -/
def o17x325 : Panels.Entry := ⟨((-225,0,-120),(0,255,0),(-120,0,225)),0,0,2⟩
/-- Rotation entry 326 in the three-prime certificates modulo 17. -/
def o17x326 : Panels.Entry := ⟨((-225,120,0),(0,0,255),(120,225,0)),0,0,4⟩
/-- Rotation entry 327 in the three-prime certificates modulo 17. -/
def o17x327 : Panels.Entry := ⟨((-135,-120,180),(-180,180,-15),(-120,-135,-180)),0,0,13⟩
/-- Rotation entry 328 in the three-prime certificates modulo 17. -/
def o17x328 : Panels.Entry := ⟨((5,50,-250),(250,-50,-5),(-50,-245,-50)),1,0,9⟩
/-- Rotation entry 329 in the three-prime certificates modulo 17. -/
def o17x329 : Panels.Entry := ⟨((5,-230,110),(190,-70,-155),(-170,-85,-170)),3,0,8⟩
/-- Rotation entry 330 in the three-prime certificates modulo 17. -/
def o17x330 : Panels.Entry := ⟨((-155,-190,70),(-170,170,85),(-110,5,-230)),3,0,10⟩
/-- Rotation entry 331 in the three-prime certificates modulo 17. -/
def o17x331 : Panels.Entry := ⟨((-135,-180,120),(204,-153,0),(72,96,225)),0,1,15⟩
/-- Rotation entry 332 in the three-prime certificates modulo 17. -/
def o17x332 : Panels.Entry := ⟨((-135,-216,-12),(120,-63,-216),(180,-120,135)),0,6,8⟩
/-- Rotation entry 333 in the three-prime certificates modulo 17. -/
def o17x333 : Panels.Entry := ⟨((5,-226,-118),(-190,-82,149),(-170,85,-170)),1,5,14⟩
/-- Rotation entry 334 in the three-prime certificates modulo 17. -/
def o17x334 : Panels.Entry := ⟨((-5,-230,-110),(250,-26,43),(-50,-107,226)),1,6,6⟩
/-- Rotation entry 335 in the three-prime certificates modulo 17. -/
def o17x335 : Panels.Entry := ⟨((-235,14,-98),(-70,155,190),(-70,-202,139)),2,5,14⟩
/-- Rotation entry 336 in the three-prime certificates modulo 17. -/
def o17x336 : Panels.Entry := ⟨((-85,-238,34),(230,-70,85),(-70,59,238)),2,6,1⟩
/-- Rotation entry 337 in the three-prime certificates modulo 17. -/
def o17x337 : Panels.Entry := ⟨((-245,-34,-62),(-70,85,230),(10,-238,91)),3,5,3⟩
/-- Rotation entry 338 in the three-prime certificates modulo 17. -/
def o17x338 : Panels.Entry := ⟨((-149,-118,170),(190,5,170),(82,-226,-85)),4,4,1⟩
/-- Rotation entry 339 in the three-prime certificates modulo 17. -/
def o17x339 : Panels.Entry := ⟨((-85,-170,170),(-34,-170,-187),(-238,85,-34)),3,2,0⟩
/-- Rotation entry 340 in the three-prime certificates modulo 17. -/
def o17x340 : Panels.Entry := ⟨((-187,-166,50),(-170,190,-5),(34,37,250)),1,1,18⟩
/-- Rotation entry 341 in the three-prime certificates modulo 17. -/
def o17x341 : Panels.Entry := ⟨((-155,-194,58),(-110,142,181),(170,-85,170)),1,5,6⟩
/-- Rotation entry 342 in the three-prime certificates modulo 17. -/
def o17x342 : Panels.Entry := ⟨((-85,170,170),(34,187,-170),(-238,-34,-85)),1,1,0⟩
/-- Rotation entry 343 in the three-prime certificates modulo 17. -/
def o17x343 : Panels.Entry := ⟨((-135,120,180),(180,180,15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 344 in the three-prime certificates modulo 17. -/
def o17x344 : Panels.Entry := ⟨((-155,70,-190),(170,-85,-170),(110,230,-5)),2,0,13⟩
/-- Rotation entry 345 in the three-prime certificates modulo 17. -/
def o17x345 : Panels.Entry := ⟨((-245,-10,-70),(-70,70,235),(10,245,-70)),4,0,13⟩
/-- Rotation entry 346 in the three-prime certificates modulo 17. -/
def o17x346 : Panels.Entry := ⟨((5,250,-50),(-50,50,245),(-250,-5,-50)),4,0,14⟩
/-- Rotation entry 347 in the three-prime certificates modulo 17. -/
def o17x347 : Panels.Entry := ⟨((-255,0,0),(0,-252,-39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 348 in the three-prime certificates modulo 17. -/
def o17x348 : Panels.Entry := ⟨((5,-190,-170),(250,37,-34),(-50,166,-187)),2,5,1⟩
/-- Rotation entry 349 in the three-prime certificates modulo 17. -/
def o17x349 : Panels.Entry := ⟨((-37,190,-166),(34,170,187),(-250,-5,50)),3,2,13⟩
/-- Rotation entry 350 in the three-prime certificates modulo 17. -/
def o17x350 : Panels.Entry := ⟨((-155,194,-58),(-170,-85,170),(-110,-142,-181)),4,5,7⟩
/-- Rotation entry 351 in the three-prime certificates modulo 17. -/
def o17x351 : Panels.Entry := ⟨((-155,-58,194),(-110,-181,-142),(-170,170,-85)),4,6,6⟩
/-- Rotation entry 352 in the three-prime certificates modulo 17. -/
def o17x352 : Panels.Entry := ⟨((-85,170,-170),(34,187,170),(238,34,-85)),2,1,0⟩
/-- Rotation entry 353 in the three-prime certificates modulo 17. -/
def o17x353 : Panels.Entry := ⟨((5,-110,-230),(250,-43,26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 354 in the three-prime certificates modulo 17. -/
def o17x354 : Panels.Entry := ⟨((85,-170,-170),(238,34,85),(34,187,-170)),1,1,0⟩
/-- Rotation entry 355 in the three-prime certificates modulo 17. -/
def o17x355 : Panels.Entry := ⟨((-85,-230,70),(-170,110,155),(-170,5,-190)),4,0,17⟩
/-- Rotation entry 356 in the three-prime certificates modulo 17. -/
def o17x356 : Panels.Entry := ⟨((-153,-204,0),(-180,135,120),(96,-72,225)),0,1,6⟩
/-- Rotation entry 357 in the three-prime certificates modulo 17. -/
def o17x357 : Panels.Entry := ⟨((-153,-180,96),(-204,135,-72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 358 in the three-prime certificates modulo 17. -/
def o17x358 : Panels.Entry := ⟨((-225,-120,0),(72,-135,204),(96,-180,-153)),0,3,1⟩
/-- Rotation entry 359 in the three-prime certificates modulo 17. -/
def o17x359 : Panels.Entry := ⟨((39,0,-252),(0,255,0),(-252,0,-39)),0,3,3⟩
/-- Rotation entry 360 in the three-prime certificates modulo 17. -/
def o17x360 : Panels.Entry := ⟨((135,-12,-216),(180,-135,120),(-120,-216,-63)),0,5,5⟩
/-- Rotation entry 361 in the three-prime certificates modulo 17. -/
def o17x361 : Panels.Entry := ⟨((135,-216,12),(120,63,-216),(-180,-120,-135)),0,5,6⟩
/-- Rotation entry 362 in the three-prime certificates modulo 17. -/
def o17x362 : Panels.Entry := ⟨((-255,0,0),(0,-231,108),(0,-108,-231)),0,6,17⟩
/-- Rotation entry 363 in the three-prime certificates modulo 17. -/
def o17x363 : Panels.Entry := ⟨((59,-70,-238),(-70,230,-85),(-238,-85,-34)),1,2,4⟩
/-- Rotation entry 364 in the three-prime certificates modulo 17. -/
def o17x364 : Panels.Entry := ⟨((-37,-250,-34),(166,-50,187),(190,-5,-170)),1,3,4⟩
/-- Rotation entry 365 in the three-prime certificates modulo 17. -/
def o17x365 : Panels.Entry := ⟨((-43,110,-226),(26,230,107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 366 in the three-prime certificates modulo 17. -/
def o17x366 : Panels.Entry := ⟨((5,-250,50),(-110,43,226),(-230,-26,-107)),1,6,11⟩
/-- Rotation entry 367 in the three-prime certificates modulo 17. -/
def o17x367 : Panels.Entry := ⟨((-85,-70,-230),(238,-59,-70),(34,238,-85)),2,4,17⟩
/-- Rotation entry 368 in the three-prime certificates modulo 17. -/
def o17x368 : Panels.Entry := ⟨((-85,-170,-170),(-82,-149,190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 369 in the three-prime certificates modulo 17. -/
def o17x369 : Panels.Entry := ⟨((15,-180,180),(-180,120,135),(-180,-135,-120)),0,0,7⟩
/-- Rotation entry 370 in the three-prime certificates modulo 17. -/
def o17x370 : Panels.Entry := ⟨((-135,-180,120),(72,96,225),(204,-153,0)),0,1,15⟩
/-- Rotation entry 371 in the three-prime certificates modulo 17. -/
def o17x371 : Panels.Entry := ⟨((-153,0,204),(-96,225,-72),(-180,-120,-135)),0,3,6⟩
/-- Rotation entry 372 in the three-prime certificates modulo 17. -/
def o17x372 : Panels.Entry := ⟨((-155,190,-70),(70,133,206),(-190,-106,133)),2,6,15⟩
/-- Rotation entry 373 in the three-prime certificates modulo 17. -/
def o17x373 : Panels.Entry := ⟨((-197,50,-154),(-146,50,203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 374 in the three-prime certificates modulo 17. -/
def o17x374 : Panels.Entry := ⟨((-5,-190,170),(250,-37,-34),(-50,-166,-187)),4,6,4⟩
/-- Rotation entry 375 in the three-prime certificates modulo 17. -/
def o17x375 : Panels.Entry := ⟨((85,-194,142),(170,-58,-181),(-170,-155,-110)),1,6,18⟩
/-- Rotation entry 376 in the three-prime certificates modulo 17. -/
def o17x376 : Panels.Entry := ⟨((-43,-250,-26),(-110,-5,230),(226,-50,107)),2,3,15⟩
/-- Rotation entry 377 in the three-prime certificates modulo 17. -/
def o17x377 : Panels.Entry := ⟨((149,-170,-118),(190,170,-5),(-82,85,-226)),3,2,3⟩
/-- Rotation entry 378 in the three-prime certificates modulo 17. -/
def o17x378 : Panels.Entry := ⟨((85,170,-170),(170,-170,-85),(-170,-85,-170)),3,0,0⟩
/-- Rotation entry 379 in the three-prime certificates modulo 17. -/
def o17x379 : Panels.Entry := ⟨((-235,-70,-70),(-70,-10,245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 380 in the three-prime certificates modulo 17. -/
def o17x380 : Panels.Entry := ⟨((-187,134,-110),(-170,-110,155),(-34,-187,-170)),2,1,18⟩
/-- Rotation entry 381 in the three-prime certificates modulo 17. -/
def o17x381 : Panels.Entry := ⟨((-5,-170,-190),(-50,187,-166),(-250,-34,37)),2,6,3⟩
/-- Rotation entry 382 in the three-prime certificates modulo 17. -/
def o17x382 : Panels.Entry := ⟨((-235,70,-70),(-98,-139,190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 383 in the three-prime certificates modulo 17. -/
def o17x383 : Panels.Entry := ⟨((-85,70,-230),(-34,238,85),(238,59,-70)),4,1,18⟩
/-- Rotation entry 384 in the three-prime certificates modulo 17. -/
def o17x384 : Panels.Entry := ⟨((85,-34,-238),(70,-238,59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 385 in the three-prime certificates modulo 17. -/
def o17x385 : Panels.Entry := ⟨((155,-70,-190),(-14,235,-98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 386 in the three-prime certificates modulo 17. -/
def o17x386 : Panels.Entry := ⟨((-5,-250,50),(-230,26,107),(-110,-43,-226)),4,6,14⟩
/-- Rotation entry 387 in the three-prime certificates modulo 17. -/
def o17x387 : Panels.Entry := ⟨((-245,-10,70),(-70,70,-235),(-10,-245,-70)),3,0,14⟩
/-- Rotation entry 388 in the three-prime certificates modulo 17. -/
def o17x388 : Panels.Entry := ⟨((-155,-170,-110),(58,-170,181),(194,-85,-142)),1,3,3⟩
/-- Rotation entry 389 in the three-prime certificates modulo 17. -/
def o17x389 : Panels.Entry := ⟨((-187,-34,170),(166,37,190),(-50,250,-5)),1,4,5⟩
/-- Rotation entry 390 in the three-prime certificates modulo 17. -/
def o17x390 : Panels.Entry := ⟨((-187,-166,-50),(34,37,-250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 391 in the three-prime certificates modulo 17. -/
def o17x391 : Panels.Entry := ⟨((-85,-170,170),(238,-85,34),(34,170,187)),3,2,0⟩
/-- Rotation entry 392 in the three-prime certificates modulo 17. -/
def o17x392 : Panels.Entry := ⟨((-187,170,-34),(170,170,-85),(34,85,238)),1,3,0⟩
/-- Rotation entry 393 in the three-prime certificates modulo 17. -/
def o17x393 : Panels.Entry := ⟨((-245,-50,-50),(50,-250,5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 394 in the three-prime certificates modulo 17. -/
def o17x394 : Panels.Entry := ⟨((-235,-70,70),(70,10,245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 395 in the three-prime certificates modulo 17. -/
def o17x395 : Panels.Entry := ⟨((-5,50,-250),(50,-245,-50),(-250,-50,-5)),4,0,16⟩
/-- Rotation entry 396 in the three-prime certificates modulo 17. -/
def o17x396 : Panels.Entry := ⟨((-155,190,70),(-70,-133,206),(-190,-106,-133)),1,5,16⟩
/-- Rotation entry 397 in the three-prime certificates modulo 17. -/
def o17x397 : Panels.Entry := ⟨((-59,238,-70),(238,34,-85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 398 in the three-prime certificates modulo 17. -/
def o17x398 : Panels.Entry := ⟨((-139,98,190),(-70,-235,70),(-202,14,-155)),2,1,16⟩
/-- Rotation entry 399 in the three-prime certificates modulo 17. -/
def o17x399 : Panels.Entry := ⟨((-149,-170,-118),(82,85,-226),(-190,170,-5)),2,3,2⟩
/-- Rotation entry 400 in the three-prime certificates modulo 17. -/
def o17x400 : Panels.Entry := ⟨((-85,170,-170),(226,-5,-118),(82,190,149)),2,3,14⟩
/-- Rotation entry 401 in the three-prime certificates modulo 17. -/
def o17x401 : Panels.Entry := ⟨((-91,230,-62),(238,85,-34),(10,70,245)),2,3,16⟩
/-- Rotation entry 402 in the three-prime certificates modulo 17. -/
def o17x402 : Panels.Entry := ⟨((-245,34,62),(70,85,230),(-10,-238,91)),2,5,2⟩
/-- Rotation entry 403 in the three-prime certificates modulo 17. -/
def o17x403 : Panels.Entry := ⟨((-5,250,50),(190,37,-166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 404 in the three-prime certificates modulo 17. -/
def o17x404 : Panels.Entry := ⟨((-229,-110,-22),(110,-230,5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 405 in the three-prime certificates modulo 17. -/
def o17x405 : Panels.Entry := ⟨((-155,170,-110),(194,85,-142),(58,170,181)),3,3,3⟩
/-- Rotation entry 406 in the three-prime certificates modulo 17. -/
def o17x406 : Panels.Entry := ⟨((-133,190,-106),(206,70,-133),(-70,-155,-190)),3,3,11⟩
/-- Rotation entry 407 in the three-prime certificates modulo 17. -/
def o17x407 : Panels.Entry := ⟨((5,226,-118),(170,85,170),(-190,82,149)),3,6,12⟩
/-- Rotation entry 408 in the three-prime certificates modulo 17. -/
def o17x408 : Panels.Entry := ⟨((5,250,50),(170,34,-187),(-190,37,-166)),3,6,13⟩
/-- Rotation entry 409 in the three-prime certificates modulo 17. -/
def o17x409 : Panels.Entry := ⟨((-245,-10,-70),(-62,-91,230),(34,-238,-85)),4,1,13⟩
/-- Rotation entry 410 in the three-prime certificates modulo 17. -/
def o17x410 : Panels.Entry := ⟨((-235,70,70),(14,-155,202),(-98,-190,-139)),4,2,5⟩
/-- Rotation entry 411 in the three-prime certificates modulo 17. -/
def o17x411 : Panels.Entry := ⟨((-107,50,-226),(230,-5,-110),(26,250,43)),4,2,15⟩
/-- Rotation entry 412 in the three-prime certificates modulo 17. -/
def o17x412 : Panels.Entry := ⟨((-139,190,-98),(202,155,14),(70,-70,-235)),4,3,13⟩
/-- Rotation entry 413 in the three-prime certificates modulo 17. -/
def o17x413 : Panels.Entry := ⟨((-245,10,70),(70,70,235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 414 in the three-prime certificates modulo 17. -/
def o17x414 : Panels.Entry := ⟨((-5,170,-190),(230,85,70),(110,-170,-155)),4,0,3⟩
/-- Rotation entry 415 in the three-prime certificates modulo 17. -/
def o17x415 : Panels.Entry := ⟨((-225,0,-120),(-96,-153,180),(-72,204,135)),0,1,2⟩
/-- Rotation entry 416 in the three-prime certificates modulo 17. -/
def o17x416 : Panels.Entry := ⟨((-135,204,72),(-180,-153,96),(-120,0,-225)),0,5,3⟩
/-- Rotation entry 417 in the three-prime certificates modulo 17. -/
def o17x417 : Panels.Entry := ⟨((133,190,-106),(70,-155,-190),(-206,70,-133)),2,2,14⟩
/-- Rotation entry 418 in the three-prime certificates modulo 17. -/
def o17x418 : Panels.Entry := ⟨((-155,110,170),(194,142,85),(-58,181,-170)),4,1,1⟩
/-- Rotation entry 419 in the three-prime certificates modulo 17. -/
def o17x419 : Panels.Entry := ⟨((135,180,-120),(120,-180,-135),(-180,15,-180)),0,0,15⟩
/-- Rotation entry 420 in the three-prime certificates modulo 17. -/
def o17x420 : Panels.Entry := ⟨((5,-118,-226),(190,-149,82),(170,170,-85)),1,6,16⟩
/-- Rotation entry 421 in the three-prime certificates modulo 17. -/
def o17x421 : Panels.Entry := ⟨((-155,170,110),(70,-85,230),(190,170,5)),4,0,2⟩
/-- Rotation entry 422 in the three-prime certificates modulo 17. -/
def o17x422 : Panels.Entry := ⟨((91,10,-238),(-62,-245,-34),(-230,70,-85)),2,3,1⟩
/-- Rotation entry 423 in the three-prime certificates modulo 17. -/
def o17x423 : Panels.Entry := ⟨((107,230,-26),(50,5,250),(-226,110,43)),2,3,6⟩
/-- Rotation entry 424 in the three-prime certificates modulo 17. -/
def o17x424 : Panels.Entry := ⟨((-37,250,34),(-166,-50,187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 425 in the three-prime certificates modulo 17. -/
def o17x425 : Panels.Entry := ⟨((-133,206,70),(190,70,155),(-106,-133,190)),2,1,5⟩
/-- Rotation entry 426 in the three-prime certificates modulo 17. -/
def o17x426 : Panels.Entry := ⟨((-187,-170,34),(166,-190,-37),(50,-5,250)),4,2,8⟩
/-- Rotation entry 427 in the three-prime certificates modulo 17. -/
def o17x427 : Panels.Entry := ⟨((-107,-26,230),(-50,250,5),(-226,-43,-110)),2,1,6⟩
/-- Rotation entry 428 in the three-prime certificates modulo 17. -/
def o17x428 : Panels.Entry := ⟨((-245,-50,50),(-50,-5,-250),(50,-250,-5)),2,0,6⟩
/-- Rotation entry 429 in the three-prime certificates modulo 17. -/
def o17x429 : Panels.Entry := ⟨((225,120,0),(120,-225,0),(0,0,-255)),0,0,1⟩
/-- Rotation entry 430 in the three-prime certificates modulo 17. -/
def o17x430 : Panels.Entry := ⟨((-153,204,0),(96,72,225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 431 in the three-prime certificates modulo 17. -/
def o17x431 : Panels.Entry := ⟨((139,202,70),(190,-155,70),(-98,-14,235)),1,1,7⟩
/-- Rotation entry 432 in the three-prime certificates modulo 17. -/
def o17x432 : Panels.Entry := ⟨((197,146,-70),(154,-203,10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 433 in the three-prime certificates modulo 17. -/
def o17x433 : Panels.Entry := ⟨((-149,190,82),(-118,5,-226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 434 in the three-prime certificates modulo 17. -/
def o17x434 : Panels.Entry := ⟨((203,-10,-154),(146,-70,197),(50,245,50)),1,3,9⟩
/-- Rotation entry 435 in the three-prime certificates modulo 17. -/
def o17x435 : Panels.Entry := ⟨((-43,110,-226),(-250,5,50),(26,230,107)),1,3,11⟩
/-- Rotation entry 436 in the three-prime certificates modulo 17. -/
def o17x436 : Panels.Entry := ⟨((153,204,0),(-96,72,225),(-180,135,-120)),0,1,5⟩
/-- Rotation entry 437 in the three-prime certificates modulo 17. -/
def o17x437 : Panels.Entry := ⟨((85,230,-70),(-34,85,238),(238,-70,59)),4,2,17⟩
/-- Rotation entry 438 in the three-prime certificates modulo 17. -/
def o17x438 : Panels.Entry := ⟨((-85,70,-230),(-34,-245,-62),(238,-10,-91)),4,2,18⟩
/-- Rotation entry 439 in the three-prime certificates modulo 17. -/
def o17x439 : Panels.Entry := ⟨((153,96,180),(204,-72,-135),(0,225,-120)),0,4,18⟩
/-- Rotation entry 440 in the three-prime certificates modulo 17. -/
def o17x440 : Panels.Entry := ⟨((-153,0,-204),(-96,225,72),(180,120,-135)),0,2,5⟩
/-- Rotation entry 441 in the three-prime certificates modulo 17. -/
def o17x441 : Panels.Entry := ⟨((153,0,-204),(96,225,72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 442 in the three-prime certificates modulo 17. -/
def o17x442 : Panels.Entry := ⟨((-197,154,-50),(70,10,-245),(146,203,50)),1,1,8⟩
/-- Rotation entry 443 in the three-prime certificates modulo 17. -/
def o17x443 : Panels.Entry := ⟨((-139,202,70),(-190,-155,70),(98,-14,235)),4,4,6⟩
/-- Rotation entry 444 in the three-prime certificates modulo 17. -/
def o17x444 : Panels.Entry := ⟨((-153,96,180),(-204,-72,-135),(0,225,-120)),0,1,18⟩
/-- Rotation entry 445 in the three-prime certificates modulo 17. -/
def o17x445 : Panels.Entry := ⟨((197,154,-50),(-70,10,-245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 446 in the three-prime certificates modulo 17. -/
def o17x446 : Panels.Entry := ⟨((-245,50,50),(-70,-197,-146),(-10,154,-203)),4,5,8⟩
/-- Rotation entry 447 in the three-prime certificates modulo 17. -/
def o17x447 : Panels.Entry := ⟨((-135,180,120),(-72,96,-225),(204,153,0)),0,4,9⟩
/-- Rotation entry 448 in the three-prime certificates modulo 17. -/
def o17x448 : Panels.Entry := ⟨((155,70,190),(-202,70,139),(14,235,-98)),4,2,11⟩
/-- Rotation entry 449 in the three-prime certificates modulo 17. -/
def o17x449 : Panels.Entry := ⟨((-225,120,0),(-120,-225,0),(0,0,-255)),0,0,4⟩
/-- Rotation entry 450 in the three-prime certificates modulo 17. -/
def o17x450 : Panels.Entry := ⟨((149,190,82),(118,5,-226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 451 in the three-prime certificates modulo 17. -/
def o17x451 : Panels.Entry := ⟨((43,110,-226),(250,5,50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 452 in the three-prime certificates modulo 17. -/
def o17x452 : Panels.Entry := ⟨((-203,-10,-154),(-146,-70,197),(-50,245,50)),4,2,16⟩
/-- Rotation entry 453 in the three-prime certificates modulo 17. -/
def o17x453 : Panels.Entry := ⟨((-197,146,-70),(-154,-203,10),(50,-50,-245)),4,4,14⟩
/-- Rotation entry 454 in the three-prime certificates modulo 17. -/
def o17x454 : Panels.Entry := ⟨((135,180,120),(72,96,-225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 455 in the three-prime certificates modulo 17. -/
def o17x455 : Panels.Entry := ⟨((-155,70,190),(202,70,139),(-14,235,-98)),1,3,14⟩
/-- Rotation entry 456 in the three-prime certificates modulo 17. -/
def o17x456 : Panels.Entry := ⟨((-85,230,-70),(34,85,238),(-238,-70,59)),1,3,17⟩
/-- Rotation entry 457 in the three-prime certificates modulo 17. -/
def o17x457 : Panels.Entry := ⟨((15,-180,180),(-180,120,135),(180,135,120)),0,0,7⟩
/-- Rotation entry 458 in the three-prime certificates modulo 17. -/
def o17x458 : Panels.Entry := ⟨((85,-70,230),(-170,155,110),(-170,-190,5)),4,0,18⟩
/-- Rotation entry 459 in the three-prime certificates modulo 17. -/
def o17x459 : Panels.Entry := ⟨((231,0,108),(108,0,-231),(0,-255,0)),0,2,3⟩
/-- Rotation entry 460 in the three-prime certificates modulo 17. -/
def o17x460 : Panels.Entry := ⟨((-177,-180,-36),(36,15,-252),(180,-180,15)),0,2,13⟩
/-- Rotation entry 461 in the three-prime certificates modulo 17. -/
def o17x461 : Panels.Entry := ⟨((-63,-216,120),(-120,135,180),(216,12,135)),0,4,12⟩
/-- Rotation entry 462 in the three-prime certificates modulo 17. -/
def o17x462 : Panels.Entry := ⟨((133,-206,-70),(106,133,-190),(190,70,155)),2,1,5⟩
/-- Rotation entry 463 in the three-prime certificates modulo 17. -/
def o17x463 : Panels.Entry := ⟨((187,-170,-34),(166,190,-37),(-50,-5,-250)),2,2,6⟩
/-- Rotation entry 464 in the three-prime certificates modulo 17. -/
def o17x464 : Panels.Entry := ⟨((149,-82,190),(-170,85,170),(-118,-226,-5)),2,4,5⟩
/-- Rotation entry 465 in the three-prime certificates modulo 17. -/
def o17x465 : Panels.Entry := ⟨((-43,-226,-110),(26,107,-230),(250,-50,5)),2,4,10⟩
/-- Rotation entry 466 in the three-prime certificates modulo 17. -/
def o17x466 : Panels.Entry := ⟨((155,-70,190),(-70,206,133),(-190,-133,106)),2,5,13⟩
/-- Rotation entry 467 in the three-prime certificates modulo 17. -/
def o17x467 : Panels.Entry := ⟨((-85,-230,-70),(-238,70,59),(34,-85,238)),3,3,18⟩
/-- Rotation entry 468 in the three-prime certificates modulo 17. -/
def o17x468 : Panels.Entry := ⟨((5,-110,230),(50,226,107),(250,-43,-26)),3,6,5⟩
/-- Rotation entry 469 in the three-prime certificates modulo 17. -/
def o17x469 : Panels.Entry := ⟨((-107,-226,50),(-230,110,5),(-26,-43,-250)),4,1,12⟩
/-- Rotation entry 470 in the three-prime certificates modulo 17. -/
def o17x470 : Panels.Entry := ⟨((5,-254,22),(-110,-22,-229),(-230,5,110)),4,6,15⟩
/-- Rotation entry 471 in the three-prime certificates modulo 17. -/
def o17x471 : Panels.Entry := ⟨((-5,-250,-50),(250,5,-50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 472 in the three-prime certificates modulo 17. -/
def o17x472 : Panels.Entry := ⟨((155,70,190),(-110,230,5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 473 in the three-prime certificates modulo 17. -/
def o17x473 : Panels.Entry := ⟨((63,-120,216),(-216,-135,-12),(-120,180,135)),0,3,15⟩
/-- Rotation entry 474 in the three-prime certificates modulo 17. -/
def o17x474 : Panels.Entry := ⟨((225,0,120),(72,204,-135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 475 in the three-prime certificates modulo 17. -/
def o17x475 : Panels.Entry := ⟨((181,58,170),(-142,194,85),(-110,-155,170)),2,1,1⟩
/-- Rotation entry 476 in the three-prime certificates modulo 17. -/
def o17x476 : Panels.Entry := ⟨((149,-190,82),(-170,-170,-85),(118,-5,-226)),2,2,8⟩
/-- Rotation entry 477 in the three-prime certificates modulo 17. -/
def o17x477 : Panels.Entry := ⟨((85,-230,-70),(238,70,59),(-34,-85,238)),2,2,18⟩
/-- Rotation entry 478 in the three-prime certificates modulo 17. -/
def o17x478 : Panels.Entry := ⟨((85,-238,34),(-230,-91,-62),(70,-10,-245)),3,6,6⟩
/-- Rotation entry 479 in the three-prime certificates modulo 17. -/
def o17x479 : Panels.Entry := ⟨((-15,-180,180),(180,120,135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 480 in the three-prime certificates modulo 17. -/
def o17x480 : Panels.Entry := ⟨((-85,70,230),(-170,-190,-5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 481 in the three-prime certificates modulo 17. -/
def o17x481 : Panels.Entry := ⟨((-155,-110,170),(-190,5,-170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 482 in the three-prime certificates modulo 17. -/
def o17x482 : Panels.Entry := ⟨((-181,58,170),(142,194,85),(110,-155,170)),3,4,4⟩
/-- Rotation entry 483 in the three-prime certificates modulo 17. -/
def o17x483 : Panels.Entry := ⟨((63,-216,120),(120,135,180),(-216,12,135)),0,1,13⟩
/-- Rotation entry 484 in the three-prime certificates modulo 17. -/
def o17x484 : Panels.Entry := ⟨((85,-170,170),(-194,58,155),(142,181,110)),2,1,14⟩
/-- Rotation entry 485 in the three-prime certificates modulo 17. -/
def o17x485 : Panels.Entry := ⟨((-43,-26,250),(-226,-107,-50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 486 in the three-prime certificates modulo 17. -/
def o17x486 : Panels.Entry := ⟨((197,-146,70),(50,-50,-245),(154,203,-10)),4,4,14⟩
/-- Rotation entry 487 in the three-prime certificates modulo 17. -/
def o17x487 : Panels.Entry := ⟨((107,-226,-50),(230,110,-5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 488 in the three-prime certificates modulo 17. -/
def o17x488 : Panels.Entry := ⟨((-133,-206,-70),(-106,133,-190),(-190,70,155)),3,4,8⟩
/-- Rotation entry 489 in the three-prime certificates modulo 17. -/
def o17x489 : Panels.Entry := ⟨((-135,-120,-180),(-216,63,120),(12,-216,135)),0,4,14⟩
/-- Rotation entry 490 in the three-prime certificates modulo 17. -/
def o17x490 : Panels.Entry := ⟨((5,-230,110),(-50,107,226),(-250,-26,-43)),3,5,8⟩
/-- Rotation entry 491 in the three-prime certificates modulo 17. -/
def o17x491 : Panels.Entry := ⟨((91,-238,-10),(230,85,70),(62,34,-245)),4,4,3⟩
/-- Rotation entry 492 in the three-prime certificates modulo 17. -/
def o17x492 : Panels.Entry := ⟨((-5,-230,110),(50,107,226),(250,-26,-43)),2,5,5⟩
/-- Rotation entry 493 in the three-prime certificates modulo 17. -/
def o17x493 : Panels.Entry := ⟨((-245,-62,-34),(10,91,-238),(70,-230,-85)),2,6,4⟩
/-- Rotation entry 494 in the three-prime certificates modulo 17. -/
def o17x494 : Panels.Entry := ⟨((187,34,170),(-134,187,110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 495 in the three-prime certificates modulo 17. -/
def o17x495 : Panels.Entry := ⟨((85,-226,82),(-170,-118,-149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 496 in the three-prime certificates modulo 17. -/
def o17x496 : Panels.Entry := ⟨((187,34,170),(134,-187,-110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 497 in the three-prime certificates modulo 17. -/
def o17x497 : Panels.Entry := ⟨((-187,34,170),(134,187,110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 498 in the three-prime certificates modulo 17. -/
def o17x498 : Panels.Entry := ⟨((5,190,170),(-230,-70,85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 499 in the three-prime certificates modulo 17. -/
def o17x499 : Panels.Entry := ⟨((-231,0,108),(-108,0,-231),(0,-255,0)),0,3,2⟩
/-- Rotation entry 500 in the three-prime certificates modulo 17. -/
def o17x500 : Panels.Entry := ⟨((-5,-190,170),(226,-82,-85),(118,149,170)),4,1,4⟩
/-- Rotation entry 501 in the three-prime certificates modulo 17. -/
def o17x501 : Panels.Entry := ⟨((-91,-238,10),(230,-85,70),(-62,34,245)),2,1,3⟩
/-- Rotation entry 502 in the three-prime certificates modulo 17. -/
def o17x502 : Panels.Entry := ⟨((-37,190,166),(-250,-5,-50),(-34,-170,187)),4,3,14⟩
/-- Rotation entry 503 in the three-prime certificates modulo 17. -/
def o17x503 : Panels.Entry := ⟨((37,-34,250),(166,-187,-50),(-190,-170,5)),3,1,3⟩
/-- Rotation entry 504 in the three-prime certificates modulo 17. -/
def o17x504 : Panels.Entry := ⟨((135,-180,-120),(120,180,-135),(180,15,180)),0,0,9⟩
/-- Rotation entry 505 in the three-prime certificates modulo 17. -/
def o17x505 : Panels.Entry := ⟨((5,-250,-50),(-250,5,-50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 506 in the three-prime certificates modulo 17. -/
def o17x506 : Panels.Entry := ⟨((-85,-170,-170),(70,155,-190),(230,-110,-5)),4,0,12⟩
/-- Rotation entry 507 in the three-prime certificates modulo 17. -/
def o17x507 : Panels.Entry := ⟨((-91,-238,-10),(-230,85,70),(-62,34,-245)),1,1,2⟩
/-- Rotation entry 508 in the three-prime certificates modulo 17. -/
def o17x508 : Panels.Entry := ⟨((-133,-70,-206),(106,190,-133),(190,-155,-70)),2,3,8⟩
/-- Rotation entry 509 in the three-prime certificates modulo 17. -/
def o17x509 : Panels.Entry := ⟨((133,-70,-206),(-106,190,-133),(-190,-155,-70)),3,2,5⟩
/-- Rotation entry 510 in the three-prime certificates modulo 17. -/
def o17x510 : Panels.Entry := ⟨((37,-250,34),(-190,-5,170),(166,50,187)),3,3,1⟩
/-- Rotation entry 511 in the three-prime certificates modulo 17. -/
def o17x511 : Panels.Entry := ⟨((245,-62,-34),(-10,91,-238),(-70,-230,-85)),3,6,1⟩
/-- Rotation entry 512 in the three-prime certificates modulo 17. -/
def o17x512 : Panels.Entry := ⟨((-181,-142,-110),(-58,194,-155),(170,-85,-170)),2,4,13⟩
/-- Rotation entry 513 in the three-prime certificates modulo 17. -/
def o17x513 : Panels.Entry := ⟨((85,-170,-170),(-70,155,-190),(-230,-110,-5)),1,0,13⟩
/-- Rotation entry 514 in the three-prime certificates modulo 17. -/
def o17x514 : Panels.Entry := ⟨((-135,-180,-120),(-120,180,-135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 515 in the three-prime certificates modulo 17. -/
def o17x515 : Panels.Entry := ⟨((-203,-154,10),(-50,50,-245),(146,-197,-70)),3,1,13⟩
/-- Rotation entry 516 in the three-prime certificates modulo 17. -/
def o17x516 : Panels.Entry := ⟨((-5,-250,-50),(230,-26,107),(110,43,-226)),3,5,13⟩
/-- Rotation entry 517 in the three-prime certificates modulo 17. -/
def o17x517 : Panels.Entry := ⟨((91,-238,10),(-230,-85,70),(62,34,245)),3,4,2⟩
/-- Rotation entry 518 in the three-prime certificates modulo 17. -/
def o17x518 : Panels.Entry := ⟨((-37,-250,34),(190,-5,170),(-166,50,187)),2,2,4⟩
/-- Rotation entry 519 in the three-prime certificates modulo 17. -/
def o17x519 : Panels.Entry := ⟨((135,-120,-180),(216,63,120),(-12,-216,135)),0,1,11⟩
/-- Rotation entry 520 in the three-prime certificates modulo 17. -/
def o17x520 : Panels.Entry := ⟨((177,-180,-36),(-36,15,-252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 521 in the three-prime certificates modulo 17. -/
def o17x521 : Panels.Entry := ⟨((-149,-82,190),(170,85,170),(118,-226,-5)),3,1,8⟩
/-- Rotation entry 522 in the three-prime certificates modulo 17. -/
def o17x522 : Panels.Entry := ⟨((181,-142,-110),(58,194,-155),(-170,-85,-170)),3,1,12⟩
/-- Rotation entry 523 in the three-prime certificates modulo 17. -/
def o17x523 : Panels.Entry := ⟨((-155,-70,190),(70,206,133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 524 in the three-prime certificates modulo 17. -/
def o17x524 : Panels.Entry := ⟨((203,-154,10),(50,50,-245),(-146,-197,-70)),2,4,12⟩
/-- Rotation entry 525 in the three-prime certificates modulo 17. -/
def o17x525 : Panels.Entry := ⟨((5,-250,-50),(-230,-26,107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 526 in the three-prime certificates modulo 17. -/
def o17x526 : Panels.Entry := ⟨((-107,-226,-50),(-230,110,-5),(26,43,-250)),3,1,11⟩
/-- Rotation entry 527 in the three-prime certificates modulo 17. -/
def o17x527 : Panels.Entry := ⟨((-85,-70,230),(170,155,110),(170,-190,5)),1,0,18⟩
/-- Rotation entry 528 in the three-prime certificates modulo 17. -/
def o17x528 : Panels.Entry := ⟨((107,-226,50),(230,110,5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 529 in the three-prime certificates modulo 17. -/
def o17x529 : Panels.Entry := ⟨((-5,-254,22),(110,-22,-229),(230,5,110)),1,6,10⟩
/-- Rotation entry 530 in the three-prime certificates modulo 17. -/
def o17x530 : Panels.Entry := ⟨((-5,-110,230),(-50,226,107),(-250,-43,-26)),2,6,8⟩
/-- Rotation entry 531 in the three-prime certificates modulo 17. -/
def o17x531 : Panels.Entry := ⟨((43,-226,-110),(-26,107,-230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 532 in the three-prime certificates modulo 17. -/
def o17x532 : Panels.Entry := ⟨((-187,-170,-34),(-166,190,-37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 533 in the three-prime certificates modulo 17. -/
def o17x533 : Panels.Entry := ⟨((-155,70,190),(110,230,5),(170,-85,170)),1,0,14⟩
/-- Rotation entry 534 in the three-prime certificates modulo 17. -/
def o17x534 : Panels.Entry := ⟨((155,-110,170),(190,5,-170),(70,230,85)),3,0,1⟩
/-- Rotation entry 535 in the three-prime certificates modulo 17. -/
def o17x535 : Panels.Entry := ⟨((-187,34,170),(-134,-187,-110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 536 in the three-prime certificates modulo 17. -/
def o17x536 : Panels.Entry := ⟨((-85,-170,170),(194,58,155),(-142,181,110)),3,4,11⟩
/-- Rotation entry 537 in the three-prime certificates modulo 17. -/
def o17x537 : Panels.Entry := ⟨((5,-190,170),(-226,-82,-85),(-118,149,170)),1,4,1⟩
/-- Rotation entry 538 in the three-prime certificates modulo 17. -/
def o17x538 : Panels.Entry := ⟨((-37,-34,250),(-166,-187,-50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 539 in the three-prime certificates modulo 17. -/
def o17x539 : Panels.Entry := ⟨((-63,-120,216),(216,-135,-12),(120,180,135)),0,2,10⟩
/-- Rotation entry 540 in the three-prime certificates modulo 17. -/
def o17x540 : Panels.Entry := ⟨((37,190,166),(250,-5,-50),(34,-170,187)),1,2,11⟩
/-- Rotation entry 541 in the three-prime certificates modulo 17. -/
def o17x541 : Panels.Entry := ⟨((85,70,230),(170,-190,-5),(-170,-155,110)),2,0,17⟩
/-- Rotation entry 542 in the three-prime certificates modulo 17. -/
def o17x542 : Panels.Entry := ⟨((-5,190,170),(230,-70,85),(-110,-155,170)),2,0,1⟩
/-- Rotation entry 543 in the three-prime certificates modulo 17. -/
def o17x543 : Panels.Entry := ⟨((43,-26,250),(226,-107,-50),(-110,-230,-5)),1,1,14⟩
/-- Rotation entry 544 in the three-prime certificates modulo 17. -/
def o17x544 : Panels.Entry := ⟨((-85,-226,82),(170,-118,-149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 545 in the three-prime certificates modulo 17. -/
def o17x545 : Panels.Entry := ⟨((-225,0,120),(-72,204,-135),(96,153,180)),0,1,3⟩
/-- Rotation entry 546 in the three-prime certificates modulo 17. -/
def o17x546 : Panels.Entry := ⟨((-197,-146,70),(-50,-50,-245),(-154,203,-10)),1,1,11⟩
/-- Rotation entry 547 in the three-prime certificates modulo 17. -/
def o17x547 : Panels.Entry := ⟨((-149,-190,82),(170,-170,-85),(-118,-5,-226)),3,3,5⟩
/-- Rotation entry 548 in the three-prime certificates modulo 17. -/
def o17x548 : Panels.Entry := ⟨((-85,-238,34),(230,-91,-62),(-70,-10,-245)),2,6,7⟩
/-- Rotation entry 549 in the three-prime certificates modulo 17. -/
def o17x549 : Panels.Entry := ⟨((155,170,110),(70,85,-230),(-190,170,5)),1,0,3⟩
/-- Rotation entry 550 in the three-prime certificates modulo 17. -/
def o17x550 : Panels.Entry := ⟨((5,110,230),(-170,-170,85),(-190,155,-70)),1,0,7⟩
/-- Rotation entry 551 in the three-prime certificates modulo 17. -/
def o17x551 : Panels.Entry := ⟨((-85,170,170),(-230,-110,-5),(70,-155,190)),1,0,13⟩
/-- Rotation entry 552 in the three-prime certificates modulo 17. -/
def o17x552 : Panels.Entry := ⟨((-85,-70,230),(170,-190,5),(170,155,110)),1,0,18⟩
/-- Rotation entry 553 in the three-prime certificates modulo 17. -/
def o17x553 : Panels.Entry := ⟨((-5,170,190),(-110,170,-155),(-230,-85,70)),3,0,2⟩
/-- Rotation entry 554 in the three-prime certificates modulo 17. -/
def o17x554 : Panels.Entry := ⟨((5,230,110),(-254,-5,22),(22,-110,229)),1,3,6⟩
/-- Rotation entry 555 in the three-prime certificates modulo 17. -/
def o17x555 : Panels.Entry := ⟨((133,106,190),(70,190,-155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 556 in the three-prime certificates modulo 17. -/
def o17x556 : Panels.Entry := ⟨((203,146,50),(-154,197,50),(-10,-70,245)),1,4,15⟩
/-- Rotation entry 557 in the three-prime certificates modulo 17. -/
def o17x557 : Panels.Entry := ⟨((85,34,238),(70,-245,10),(-230,-62,91)),1,6,8⟩
/-- Rotation entry 558 in the three-prime certificates modulo 17. -/
def o17x558 : Panels.Entry := ⟨((-5,-50,250),(-190,-166,-37),(-170,187,34)),1,6,9⟩
/-- Rotation entry 559 in the three-prime certificates modulo 17. -/
def o17x559 : Panels.Entry := ⟨((-85,-34,238),(-230,85,-70),(70,238,59)),2,5,3⟩
/-- Rotation entry 560 in the three-prime certificates modulo 17. -/
def o17x560 : Panels.Entry := ⟨((155,-70,190),(70,-206,-133),(-190,-133,106)),2,5,13⟩
/-- Rotation entry 561 in the three-prime certificates modulo 17. -/
def o17x561 : Panels.Entry := ⟨((-85,194,142),(170,155,-110),(170,-58,181)),2,5,17⟩
/-- Rotation entry 562 in the three-prime certificates modulo 17. -/
def o17x562 : Panels.Entry := ⟨((187,170,34),(-110,155,-170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 563 in the three-prime certificates modulo 17. -/
def o17x563 : Panels.Entry := ⟨((43,26,250),(-226,-107,50),(-110,230,-5)),3,4,12⟩
/-- Rotation entry 564 in the three-prime certificates modulo 17. -/
def o17x564 : Panels.Entry := ⟨((5,22,254),(-110,-229,22),(230,-110,5)),3,6,11⟩
/-- Rotation entry 565 in the three-prime certificates modulo 17. -/
def o17x565 : Panels.Entry := ⟨((155,190,70),(190,-106,-133),(70,-133,206)),4,5,9⟩
/-- Rotation entry 566 in the three-prime certificates modulo 17. -/
def o17x566 : Panels.Entry := ⟨((-5,-22,254),(-110,-229,-22),(-230,110,5)),4,5,12⟩
/-- Rotation entry 567 in the three-prime certificates modulo 17. -/
def o17x567 : Panels.Entry := ⟨((-85,34,238),(-70,-245,10),(230,-62,91)),4,6,5⟩
/-- Rotation entry 568 in the three-prime certificates modulo 17. -/
def o17x568 : Panels.Entry := ⟨((85,238,-34),(-170,34,-187),(-170,85,170)),2,6,0⟩
/-- Rotation entry 569 in the three-prime certificates modulo 17. -/
def o17x569 : Panels.Entry := ⟨((-85,238,-34),(170,34,-187),(170,85,170)),3,6,0⟩
/-- Rotation entry 570 in the three-prime certificates modulo 17. -/
def o17x570 : Panels.Entry := ⟨((-155,170,110),(-70,85,-230),(190,170,5)),4,0,2⟩
/-- Rotation entry 571 in the three-prime certificates modulo 17. -/
def o17x571 : Panels.Entry := ⟨((-135,-120,180),(-204,0,-153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 572 in the three-prime certificates modulo 17. -/
def o17x572 : Panels.Entry := ⟨((15,180,180),(36,177,-180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 573 in the three-prime certificates modulo 17. -/
def o17x573 : Panels.Entry := ⟨((155,110,170),(58,181,-170),(-194,142,85)),1,4,4⟩
/-- Rotation entry 574 in the three-prime certificates modulo 17. -/
def o17x574 : Panels.Entry := ⟨((-155,190,70),(-190,-106,-133),(-70,-133,206)),1,5,16⟩
/-- Rotation entry 575 in the three-prime certificates modulo 17. -/
def o17x575 : Panels.Entry := ⟨((-5,230,-110),(254,-5,-22),(22,110,229)),3,3,8⟩
/-- Rotation entry 576 in the three-prime certificates modulo 17. -/
def o17x576 : Panels.Entry := ⟨((203,-50,146),(-154,-50,197),(10,245,70)),3,3,14⟩
/-- Rotation entry 577 in the three-prime certificates modulo 17. -/
def o17x577 : Panels.Entry := ⟨((107,-26,230),(226,-43,-110),(50,250,5)),3,4,7⟩
/-- Rotation entry 578 in the three-prime certificates modulo 17. -/
def o17x578 : Panels.Entry := ⟨((155,58,194),(-110,-181,142),(-170,170,85)),3,5,5⟩
/-- Rotation entry 579 in the three-prime certificates modulo 17. -/
def o17x579 : Panels.Entry := ⟨((-5,250,-50),(-190,-37,-166),(170,-34,-187)),1,5,11⟩
/-- Rotation entry 580 in the three-prime certificates modulo 17. -/
def o17x580 : Panels.Entry := ⟨((15,252,36),(-180,-15,180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 581 in the three-prime certificates modulo 17. -/
def o17x581 : Panels.Entry := ⟨((85,-230,70),(238,70,-59),(34,85,238)),1,3,17⟩
/-- Rotation entry 582 in the three-prime certificates modulo 17. -/
def o17x582 : Panels.Entry := ⟨((5,50,250),(-170,187,-34),(-190,-166,37)),2,5,10⟩
/-- Rotation entry 583 in the three-prime certificates modulo 17. -/
def o17x583 : Panels.Entry := ⟨((-85,-82,226),(-170,-149,-118),(-170,190,5)),2,6,17⟩
/-- Rotation entry 584 in the three-prime certificates modulo 17. -/
def o17x584 : Panels.Entry := ⟨((-155,-70,190),(-70,-206,-133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 585 in the three-prime certificates modulo 17. -/
def o17x585 : Panels.Entry := ⟨((85,170,170),(-82,190,-149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 586 in the three-prime certificates modulo 17. -/
def o17x586 : Panels.Entry := ⟨((-15,252,36),(180,-15,180),(-180,-36,177)),0,5,15⟩
/-- Rotation entry 587 in the three-prime certificates modulo 17. -/
def o17x587 : Panels.Entry := ⟨((-5,50,250),(170,187,-34),(-190,166,-37)),3,5,15⟩
/-- Rotation entry 588 in the three-prime certificates modulo 17. -/
def o17x588 : Panels.Entry := ⟨((5,-50,250),(190,-166,-37),(170,187,34)),4,6,16⟩
/-- Rotation entry 589 in the three-prime certificates modulo 17. -/
def o17x589 : Panels.Entry := ⟨((245,50,50),(50,5,-250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 590 in the three-prime certificates modulo 17. -/
def o17x590 : Panels.Entry := ⟨((5,-254,22),(230,-5,-110),(110,22,229)),4,6,15⟩
/-- Rotation entry 591 in the three-prime certificates modulo 17. -/
def o17x591 : Panels.Entry := ⟨((-5,-254,22),(-230,-5,-110),(-110,22,229)),1,6,10⟩
/-- Rotation entry 592 in the three-prime certificates modulo 17. -/
def o17x592 : Panels.Entry := ⟨((-107,-26,230),(-226,-43,-110),(-50,250,5)),2,1,6⟩
/-- Rotation entry 593 in the three-prime certificates modulo 17. -/
def o17x593 : Panels.Entry := ⟨((-43,110,226),(-250,5,-50),(-26,-230,107)),2,2,12⟩
/-- Rotation entry 594 in the three-prime certificates modulo 17. -/
def o17x594 : Panels.Entry := ⟨((85,70,230),(-34,245,-62),(-238,-10,91)),2,2,17⟩
/-- Rotation entry 595 in the three-prime certificates modulo 17. -/
def o17x595 : Panels.Entry := ⟨((5,50,250),(-170,187,-34),(190,166,-37)),2,5,10⟩
/-- Rotation entry 596 in the three-prime certificates modulo 17. -/
def o17x596 : Panels.Entry := ⟨((149,118,170),(-82,226,-85),(-190,-5,170)),3,4,1⟩
/-- Rotation entry 597 in the three-prime certificates modulo 17. -/
def o17x597 : Panels.Entry := ⟨((187,110,134),(170,-155,-110),(-34,-170,187)),4,3,18⟩
/-- Rotation entry 598 in the three-prime certificates modulo 17. -/
def o17x598 : Panels.Entry := ⟨((229,-22,110),(22,254,5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 599 in the three-prime certificates modulo 17. -/
def o17x599 : Panels.Entry := ⟨((85,-238,-34),(230,91,-62),(70,-10,245)),4,5,5⟩
/-- Rotation entry 600 in the three-prime certificates modulo 17. -/
def o17x600 : Panels.Entry := ⟨((5,-50,250),(-230,107,26),(110,226,43)),4,5,16⟩
/-- Rotation entry 601 in the three-prime certificates modulo 17. -/
def o17x601 : Panels.Entry := ⟨((5,170,190),(110,170,-155),(230,-85,70)),2,0,3⟩
/-- Rotation entry 602 in the three-prime certificates modulo 17. -/
def o17x602 : Panels.Entry := ⟨((-229,-22,110),(-22,254,5),(110,5,230)),1,1,16⟩
/-- Rotation entry 603 in the three-prime certificates modulo 17. -/
def o17x603 : Panels.Entry := ⟨((-187,110,134),(-170,-155,-110),(34,-170,187)),1,2,18⟩
/-- Rotation entry 604 in the three-prime certificates modulo 17. -/
def o17x604 : Panels.Entry := ⟨((85,82,226),(170,149,-118),(-170,190,-5)),1,5,18⟩
/-- Rotation entry 605 in the three-prime certificates modulo 17. -/
def o17x605 : Panels.Entry := ⟨((-139,98,190),(-70,-235,70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 606 in the three-prime certificates modulo 17. -/
def o17x606 : Panels.Entry := ⟨((-149,-82,190),(118,-226,-5),(170,85,170)),3,1,8⟩
/-- Rotation entry 607 in the three-prime certificates modulo 17. -/
def o17x607 : Panels.Entry := ⟨((-37,34,250),(-190,-170,-5),(-166,187,-50)),4,1,2⟩
/-- Rotation entry 608 in the three-prime certificates modulo 17. -/
def o17x608 : Panels.Entry := ⟨((149,82,190),(-118,226,-5),(170,85,-170)),4,1,7⟩
/-- Rotation entry 609 in the three-prime certificates modulo 17. -/
def o17x609 : Panels.Entry := ⟨((-85,-230,70),(-238,70,-59),(-34,85,238)),4,2,17⟩
/-- Rotation entry 610 in the three-prime certificates modulo 17. -/
def o17x610 : Panels.Entry := ⟨((-85,82,226),(-170,149,-118),(170,190,-5)),4,5,18⟩
/-- Rotation entry 611 in the three-prime certificates modulo 17. -/
def o17x611 : Panels.Entry := ⟨((85,-170,170),(-230,-5,110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 612 in the three-prime certificates modulo 17. -/
def o17x612 : Panels.Entry := ⟨((235,70,70),(14,155,-202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 613 in the three-prime certificates modulo 17. -/
def o17x613 : Panels.Entry := ⟨((197,-146,-70),(-154,-203,-10),(50,-50,245)),3,4,13⟩
/-- Rotation entry 614 in the three-prime certificates modulo 17. -/
def o17x614 : Panels.Entry := ⟨((-15,180,180),(-36,177,-180),(-252,-36,15)),0,1,8⟩
/-- Rotation entry 615 in the three-prime certificates modulo 17. -/
def o17x615 : Panels.Entry := ⟨((37,34,250),(190,-170,-5),(166,187,-50)),1,4,3⟩
/-- Rotation entry 616 in the three-prime certificates modulo 17. -/
def o17x616 : Panels.Entry := ⟨((-85,-34,238),(170,170,85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 617 in the three-prime certificates modulo 17. -/
def o17x617 : Panels.Entry := ⟨((85,-34,238),(-170,170,85),(170,187,-34)),3,5,0⟩
/-- Rotation entry 618 in the three-prime certificates modulo 17. -/
def o17x618 : Panels.Entry := ⟨((-15,-252,36),(-180,36,177),(180,15,180)),0,6,9⟩
/-- Rotation entry 619 in the three-prime certificates modulo 17. -/
def o17x619 : Panels.Entry := ⟨((-149,82,190),(118,226,-5),(-170,85,-170)),1,4,6⟩
/-- Rotation entry 620 in the three-prime certificates modulo 17. -/
def o17x620 : Panels.Entry := ⟨((-85,-238,-34),(-230,91,-62),(-70,-10,245)),1,5,8⟩
/-- Rotation entry 621 in the three-prime certificates modulo 17. -/
def o17x621 : Panels.Entry := ⟨((245,-62,34),(10,-91,-238),(-70,-230,85)),4,5,1⟩
/-- Rotation entry 622 in the three-prime certificates modulo 17. -/
def o17x622 : Panels.Entry := ⟨((-15,-252,36),(-180,-15,-180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 623 in the three-prime certificates modulo 17. -/
def o17x623 : Panels.Entry := ⟨((-85,170,170),(-142,110,-181),(-194,-155,58)),1,2,10⟩
/-- Rotation entry 624 in the three-prime certificates modulo 17. -/
def o17x624 : Panels.Entry := ⟨((-155,110,170),(-58,181,-170),(194,142,85)),4,1,1⟩
/-- Rotation entry 625 in the three-prime certificates modulo 17. -/
def o17x625 : Panels.Entry := ⟨((-85,-170,170),(-70,190,155),(-230,5,-110)),3,0,16⟩
/-- Rotation entry 626 in the three-prime certificates modulo 17. -/
def o17x626 : Panels.Entry := ⟨((85,-170,170),(70,190,155),(230,5,-110)),2,0,9⟩
/-- Rotation entry 627 in the three-prime certificates modulo 17. -/
def o17x627 : Panels.Entry := ⟨((15,-252,36),(180,-15,-180),(-180,-36,-177)),0,6,16⟩
/-- Rotation entry 628 in the three-prime certificates modulo 17. -/
def o17x628 : Panels.Entry := ⟨((155,-190,-70),(14,98,-235),(-202,-139,-70)),1,4,16⟩
/-- Rotation entry 629 in the three-prime certificates modulo 17. -/
def o17x629 : Panels.Entry := ⟨((85,170,170),(142,110,-181),(194,-155,58)),4,3,15⟩
/-- Rotation entry 630 in the three-prime certificates modulo 17. -/
def o17x630 : Panels.Entry := ⟨((-5,-230,-110),(-170,85,-170),(-190,-70,155)),1,0,6⟩
/-- Rotation entry 631 in the three-prime certificates modulo 17. -/
def o17x631 : Panels.Entry := ⟨((-5,110,230),(170,-170,85),(190,155,-70)),4,0,6⟩
/-- Rotation entry 632 in the three-prime certificates modulo 17. -/
def o17x632 : Panels.Entry := ⟨((85,170,170),(230,-110,-5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 633 in the three-prime certificates modulo 17. -/
def o17x633 : Panels.Entry := ⟨((85,-70,230),(-170,-190,5),(-170,155,110)),4,0,18⟩
/-- Rotation entry 634 in the three-prime certificates modulo 17. -/
def o17x634 : Panels.Entry := ⟨((5,-22,254),(110,-229,-22),(230,110,5)),1,5,13⟩
/-- Rotation entry 635 in the three-prime certificates modulo 17. -/
def o17x635 : Panels.Entry := ⟨((-43,26,250),(226,-107,50),(110,230,-5)),2,1,13⟩
/-- Rotation entry 636 in the three-prime certificates modulo 17. -/
def o17x636 : Panels.Entry := ⟨((-187,170,34),(110,155,-170),(134,110,187)),2,2,1⟩
/-- Rotation entry 637 in the three-prime certificates modulo 17. -/
def o17x637 : Panels.Entry := ⟨((-5,22,254),(110,-229,22),(-230,-110,5)),2,6,14⟩
/-- Rotation entry 638 in the three-prime certificates modulo 17. -/
def o17x638 : Panels.Entry := ⟨((85,-34,238),(230,85,-70),(-70,238,59)),3,5,2⟩
/-- Rotation entry 639 in the three-prime certificates modulo 17. -/
def o17x639 : Panels.Entry := ⟨((85,194,142),(-170,155,-110),(-170,-58,181)),3,5,17⟩
/-- Rotation entry 640 in the three-prime certificates modulo 17. -/
def o17x640 : Panels.Entry := ⟨((-203,146,50),(154,197,50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 641 in the three-prime certificates modulo 17. -/
def o17x641 : Panels.Entry := ⟨((-133,106,190),(-70,190,-155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 642 in the three-prime certificates modulo 17. -/
def o17x642 : Panels.Entry := ⟨((-5,230,110),(254,-5,22),(-22,-110,229)),4,2,7⟩
/-- Rotation entry 643 in the three-prime certificates modulo 17. -/
def o17x643 : Panels.Entry := ⟨((135,-120,180),(204,0,-153),(72,225,96)),0,2,12⟩
/-- Rotation entry 644 in the three-prime certificates modulo 17. -/
def o17x644 : Panels.Entry := ⟨((-5,-50,250),(230,107,26),(-110,226,43)),1,5,9⟩
/-- Rotation entry 645 in the three-prime certificates modulo 17. -/
def o17x645 : Panels.Entry := ⟨((5,230,-110),(-254,-5,-22),(-22,110,229)),2,2,5⟩
/-- Rotation entry 646 in the three-prime certificates modulo 17. -/
def o17x646 : Panels.Entry := ⟨((-203,-50,146),(154,-50,197),(-10,245,70)),2,2,11⟩
/-- Rotation entry 647 in the three-prime certificates modulo 17. -/
def o17x647 : Panels.Entry := ⟨((-155,58,194),(110,-181,142),(170,170,85)),2,5,8⟩
/-- Rotation entry 648 in the three-prime certificates modulo 17. -/
def o17x648 : Panels.Entry := ⟨((5,250,-50),(190,-37,-166),(-170,-34,-187)),4,5,14⟩
/-- Rotation entry 649 in the three-prime certificates modulo 17. -/
def o17x649 : Panels.Entry := ⟨((-85,170,170),(82,190,-149),(226,-5,118)),1,2,13⟩
/-- Rotation entry 650 in the three-prime certificates modulo 17. -/
def o17x650 : Panels.Entry := ⟨((-5,50,250),(170,187,-34),(190,-166,37)),3,5,15⟩
/-- Rotation entry 651 in the three-prime certificates modulo 17. -/
def o17x651 : Panels.Entry := ⟨((85,-82,226),(170,-149,-118),(170,190,5)),3,6,17⟩
/-- Rotation entry 652 in the three-prime certificates modulo 17. -/
def o17x652 : Panels.Entry := ⟨((-245,50,50),(-50,5,-250),(-50,-250,5)),4,0,8⟩
/-- Rotation entry 653 in the three-prime certificates modulo 17. -/
def o17x653 : Panels.Entry := ⟨((-149,118,170),(82,226,-85),(190,-5,170)),2,1,4⟩
/-- Rotation entry 654 in the three-prime certificates modulo 17. -/
def o17x654 : Panels.Entry := ⟨((43,110,226),(250,5,-50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 655 in the three-prime certificates modulo 17. -/
def o17x655 : Panels.Entry := ⟨((-85,70,230),(34,245,-62),(238,-10,91)),3,3,17⟩
/-- Rotation entry 656 in the three-prime certificates modulo 17. -/
def o17x656 : Panels.Entry := ⟨((149,-82,190),(-118,-226,-5),(-170,85,170)),2,4,5⟩
/-- Rotation entry 657 in the three-prime certificates modulo 17. -/
def o17x657 : Panels.Entry := ⟨((139,98,190),(70,-235,70),(-202,-14,155)),3,4,9⟩
/-- Rotation entry 658 in the three-prime certificates modulo 17. -/
def o17x658 : Panels.Entry := ⟨((15,-252,36),(180,36,177),(-180,15,180)),0,6,16⟩
/-- Rotation entry 659 in the three-prime certificates modulo 17. -/
def o17x659 : Panels.Entry := ⟨((-245,-62,34),(-10,-91,-238),(70,-230,85)),1,5,4⟩
/-- Rotation entry 660 in the three-prime certificates modulo 17. -/
def o17x660 : Panels.Entry := ⟨((-85,-170,170),(230,-5,110),(70,-190,-155)),3,0,16⟩
/-- Rotation entry 661 in the three-prime certificates modulo 17. -/
def o17x661 : Panels.Entry := ⟨((-197,-146,-70),(154,-203,-10),(-50,-50,245)),2,1,12⟩
/-- Rotation entry 662 in the three-prime certificates modulo 17. -/
def o17x662 : Panels.Entry := ⟨((5,-230,-110),(170,85,-170),(190,-70,155)),4,0,7⟩
/-- Rotation entry 663 in the three-prime certificates modulo 17. -/
def o17x663 : Panels.Entry := ⟨((-155,-190,-70),(-14,98,-235),(202,-139,-70)),4,1,9⟩
/-- Rotation entry 664 in the three-prime certificates modulo 17. -/
def o17x664 : Panels.Entry := ⟨((-85,34,-238),(-170,-187,34),(-170,170,85)),3,5,0⟩
/-- Rotation entry 665 in the three-prime certificates modulo 17. -/
def o17x665 : Panels.Entry := ⟨((-63,120,-216),(-216,-135,-12),(-120,180,135)),0,3,15⟩
/-- Rotation entry 666 in the three-prime certificates modulo 17. -/
def o17x666 : Panels.Entry := ⟨((43,226,-110),(-250,50,5),(-26,-107,-230)),1,4,9⟩
/-- Rotation entry 667 in the three-prime certificates modulo 17. -/
def o17x667 : Panels.Entry := ⟨((85,-70,-230),(34,-238,85),(238,59,70)),3,1,17⟩
/-- Rotation entry 668 in the three-prime certificates modulo 17. -/
def o17x668 : Panels.Entry := ⟨((-91,10,-238),(62,-245,-34),(230,70,-85)),3,2,4⟩
/-- Rotation entry 669 in the three-prime certificates modulo 17. -/
def o17x669 : Panels.Entry := ⟨((85,170,-170),(142,110,181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 670 in the three-prime certificates modulo 17. -/
def o17x670 : Panels.Entry := ⟨((139,-70,-202),(190,-70,155),(98,235,-14)),4,3,7⟩
/-- Rotation entry 671 in the three-prime certificates modulo 17. -/
def o17x671 : Panels.Entry := ⟨((-15,252,36),(180,-15,180),(180,36,-177)),0,5,15⟩
/-- Rotation entry 672 in the three-prime certificates modulo 17. -/
def o17x672 : Panels.Entry := ⟨((149,170,-118),(190,-170,-5),(82,85,226)),1,2,3⟩
/-- Rotation entry 673 in the three-prime certificates modulo 17. -/
def o17x673 : Panels.Entry := ⟨((107,226,50),(-26,-43,250),(-230,110,-5)),3,1,11⟩
/-- Rotation entry 674 in the three-prime certificates modulo 17. -/
def o17x674 : Panels.Entry := ⟨((197,-50,-154),(-70,-245,-10),(146,-50,203)),3,2,6⟩
/-- Rotation entry 675 in the three-prime certificates modulo 17. -/
def o17x675 : Panels.Entry := ⟨((229,110,22),(110,-230,5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 676 in the three-prime certificates modulo 17. -/
def o17x676 : Panels.Entry := ⟨((-187,34,-170),(-110,170,155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 677 in the three-prime certificates modulo 17. -/
def o17x677 : Panels.Entry := ⟨((5,190,-170),(110,-155,-170),(-230,-70,-85)),4,0,4⟩
/-- Rotation entry 678 in the three-prime certificates modulo 17. -/
def o17x678 : Panels.Entry := ⟨((-107,50,-226),(-26,-250,-43),(-230,5,110)),4,2,15⟩
/-- Rotation entry 679 in the three-prime certificates modulo 17. -/
def o17x679 : Panels.Entry := ⟨((85,170,170),(226,-118,5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 680 in the three-prime certificates modulo 17. -/
def o17x680 : Panels.Entry := ⟨((5,190,-170),(230,70,85),(-110,155,170)),4,0,4⟩
/-- Rotation entry 681 in the three-prime certificates modulo 17. -/
def o17x681 : Panels.Entry := ⟨((-139,-70,-202),(-190,-70,155),(-98,235,-14)),1,2,6⟩
/-- Rotation entry 682 in the three-prime certificates modulo 17. -/
def o17x682 : Panels.Entry := ⟨((-155,170,-110),(-194,-85,142),(58,170,181)),3,3,3⟩
/-- Rotation entry 683 in the three-prime certificates modulo 17. -/
def o17x683 : Panels.Entry := ⟨((-235,70,-70),(-14,155,202),(98,190,-139)),3,3,6⟩
/-- Rotation entry 684 in the three-prime certificates modulo 17. -/
def o17x684 : Panels.Entry := ⟨((-149,170,-118),(-190,-170,-5),(-82,85,226)),4,3,2⟩
/-- Rotation entry 685 in the three-prime certificates modulo 17. -/
def o17x685 : Panels.Entry := ⟨((155,202,-14),(-190,139,-98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 686 in the three-prime certificates modulo 17. -/
def o17x686 : Panels.Entry := ⟨((85,230,-70),(-170,5,-190),(170,-110,-155)),4,0,17⟩
/-- Rotation entry 687 in the three-prime certificates modulo 17. -/
def o17x687 : Panels.Entry := ⟨((235,98,14),(-70,139,202),(-70,190,-155)),4,5,15⟩
/-- Rotation entry 688 in the three-prime certificates modulo 17. -/
def o17x688 : Panels.Entry := ⟨((187,170,34),(-110,155,-170),(134,-110,-187)),3,3,4⟩
/-- Rotation entry 689 in the three-prime certificates modulo 17. -/
def o17x689 : Panels.Entry := ⟨((187,34,-170),(110,170,155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 690 in the three-prime certificates modulo 17. -/
def o17x690 : Panels.Entry := ⟨((187,-50,-166),(170,5,190),(34,250,-37)),2,3,18⟩
/-- Rotation entry 691 in the three-prime certificates modulo 17. -/
def o17x691 : Panels.Entry := ⟨((155,-14,-202),(190,98,139),(-70,235,-70)),3,5,9⟩
/-- Rotation entry 692 in the three-prime certificates modulo 17. -/
def o17x692 : Panels.Entry := ⟨((225,-72,-96),(0,-204,153),(120,135,180)),0,5,13⟩
/-- Rotation entry 693 in the three-prime certificates modulo 17. -/
def o17x693 : Panels.Entry := ⟨((85,-170,-170),(-226,5,-118),(82,190,-149)),1,2,13⟩
/-- Rotation entry 694 in the three-prime certificates modulo 17. -/
def o17x694 : Panels.Entry := ⟨((245,10,70),(-62,-91,230),(34,-238,-85)),4,1,13⟩
/-- Rotation entry 695 in the three-prime certificates modulo 17. -/
def o17x695 : Panels.Entry := ⟨((203,-50,-146),(-10,-245,70),(154,50,197)),4,2,13⟩
/-- Rotation entry 696 in the three-prime certificates modulo 17. -/
def o17x696 : Panels.Entry := ⟨((-155,-70,-190),(-170,-85,170),(110,-230,-5)),4,0,11⟩
/-- Rotation entry 697 in the three-prime certificates modulo 17. -/
def o17x697 : Panels.Entry := ⟨((-85,34,-238),(70,-238,-59),(230,85,-70)),3,5,2⟩
/-- Rotation entry 698 in the three-prime certificates modulo 17. -/
def o17x698 : Panels.Entry := ⟨((225,-96,72),(120,180,-135),(0,-153,-204)),0,5,9⟩
/-- Rotation entry 699 in the three-prime certificates modulo 17. -/
def o17x699 : Panels.Entry := ⟨((245,70,-10),(-34,85,-238),(62,-230,-91)),3,3,9⟩
/-- Rotation entry 700 in the three-prime certificates modulo 17. -/
def o17x700 : Panels.Entry := ⟨((107,-230,26),(-226,-110,-43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 701 in the three-prime certificates modulo 17. -/
def o17x701 : Panels.Entry := ⟨((-235,-70,-70),(14,-202,155),(98,-139,-190)),1,4,8⟩
/-- Rotation entry 702 in the three-prime certificates modulo 17. -/
def o17x702 : Panels.Entry := ⟨((-187,-50,-166),(-170,5,190),(-34,250,-37)),3,2,18⟩
/-- Rotation entry 703 in the three-prime certificates modulo 17. -/
def o17x703 : Panels.Entry := ⟨((-181,-110,-142),(58,155,-194),(170,-170,-85)),3,3,10⟩
/-- Rotation entry 704 in the three-prime certificates modulo 17. -/
def o17x704 : Panels.Entry := ⟨((133,-190,-106),(206,70,133),(-70,-155,190)),4,2,12⟩
/-- Rotation entry 705 in the three-prime certificates modulo 17. -/
def o17x705 : Panels.Entry := ⟨((-155,-14,-202),(-190,98,139),(70,235,-70)),2,5,16⟩
/-- Rotation entry 706 in the three-prime certificates modulo 17. -/
def o17x706 : Panels.Entry := ⟨((-187,-34,-170),(50,-250,-5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 707 in the three-prime certificates modulo 17. -/
def o17x707 : Panels.Entry := ⟨((-85,-70,-230),(-34,-238,85),(-238,59,70)),2,4,17⟩
/-- Rotation entry 708 in the three-prime certificates modulo 17. -/
def o17x708 : Panels.Entry := ⟨((85,34,-238),(170,-187,34),(170,170,85)),2,5,0⟩
/-- Rotation entry 709 in the three-prime certificates modulo 17. -/
def o17x709 : Panels.Entry := ⟨((63,120,-216),(216,-135,-12),(120,180,135)),0,2,10⟩
/-- Rotation entry 710 in the three-prime certificates modulo 17. -/
def o17x710 : Panels.Entry := ⟨((-85,170,-170),(-142,110,181),(194,155,58)),2,3,9⟩
/-- Rotation entry 711 in the three-prime certificates modulo 17. -/
def o17x711 : Panels.Entry := ⟨((-43,226,-110),(250,50,5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 712 in the three-prime certificates modulo 17. -/
def o17x712 : Panels.Entry := ⟨((-5,190,-170),(-230,70,85),(110,155,170)),1,0,1⟩
/-- Rotation entry 713 in the three-prime certificates modulo 17. -/
def o17x713 : Panels.Entry := ⟨((15,252,36),(-180,-15,180),(-180,36,-177)),0,5,10⟩
/-- Rotation entry 714 in the three-prime certificates modulo 17. -/
def o17x714 : Panels.Entry := ⟨((107,50,-226),(26,-250,-43),(230,5,110)),1,3,10⟩
/-- Rotation entry 715 in the three-prime certificates modulo 17. -/
def o17x715 : Panels.Entry := ⟨((187,34,-170),(110,170,155),(-134,187,-110)),1,4,2⟩
/-- Rotation entry 716 in the three-prime certificates modulo 17. -/
def o17x716 : Panels.Entry := ⟨((155,170,-110),(194,-85,142),(-58,170,181)),2,2,2⟩
/-- Rotation entry 717 in the three-prime certificates modulo 17. -/
def o17x717 : Panels.Entry := ⟨((235,70,-70),(14,155,202),(-98,190,-139)),2,2,7⟩
/-- Rotation entry 718 in the three-prime certificates modulo 17. -/
def o17x718 : Panels.Entry := ⟨((-229,110,22),(-110,-230,5),(-22,5,-254)),2,3,13⟩
/-- Rotation entry 719 in the three-prime certificates modulo 17. -/
def o17x719 : Panels.Entry := ⟨((-155,202,-14),(190,139,-98),(-70,-70,-235)),1,5,12⟩
/-- Rotation entry 720 in the three-prime certificates modulo 17. -/
def o17x720 : Panels.Entry := ⟨((-85,230,-70),(170,5,-190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 721 in the three-prime certificates modulo 17. -/
def o17x721 : Panels.Entry := ⟨((-197,-50,-154),(70,-245,-10),(-146,-50,203)),2,3,7⟩
/-- Rotation entry 722 in the three-prime certificates modulo 17. -/
def o17x722 : Panels.Entry := ⟨((-235,98,14),(70,139,202),(70,190,-155)),1,5,10⟩
/-- Rotation entry 723 in the three-prime certificates modulo 17. -/
def o17x723 : Panels.Entry := ⟨((-187,170,34),(110,155,-170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 724 in the three-prime certificates modulo 17. -/
def o17x724 : Panels.Entry := ⟨((-5,190,-170),(-110,-155,-170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 725 in the three-prime certificates modulo 17. -/
def o17x725 : Panels.Entry := ⟨((-85,170,170),(-226,-118,5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 726 in the three-prime certificates modulo 17. -/
def o17x726 : Panels.Entry := ⟨((-187,34,-170),(-110,170,155),(-134,-187,110)),4,1,3⟩
/-- Rotation entry 727 in the three-prime certificates modulo 17. -/
def o17x727 : Panels.Entry := ⟨((155,-70,-190),(170,-85,170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 728 in the three-prime certificates modulo 17. -/
def o17x728 : Panels.Entry := ⟨((-225,-72,-96),(0,-204,153),(-120,135,180)),0,5,12⟩
/-- Rotation entry 729 in the three-prime certificates modulo 17. -/
def o17x729 : Panels.Entry := ⟨((-133,-190,-106),(-206,70,133),(70,-155,190)),1,3,13⟩
/-- Rotation entry 730 in the three-prime certificates modulo 17. -/
def o17x730 : Panels.Entry := ⟨((-203,-50,-146),(10,-245,70),(-154,50,197)),1,3,12⟩
/-- Rotation entry 731 in the three-prime certificates modulo 17. -/
def o17x731 : Panels.Entry := ⟨((181,-110,-142),(-58,155,-194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 732 in the three-prime certificates modulo 17. -/
def o17x732 : Panels.Entry := ⟨((-85,-170,-170),(226,5,-118),(-82,190,-149)),4,3,12⟩
/-- Rotation entry 733 in the three-prime certificates modulo 17. -/
def o17x733 : Panels.Entry := ⟨((-245,10,70),(62,-91,230),(-34,-238,-85)),1,4,12⟩
/-- Rotation entry 734 in the three-prime certificates modulo 17. -/
def o17x734 : Panels.Entry := ⟨((187,-34,-170),(-50,-250,-5),(-166,37,-190)),3,1,7⟩
/-- Rotation entry 735 in the three-prime certificates modulo 17. -/
def o17x735 : Panels.Entry := ⟨((-225,-96,72),(-120,180,-135),(0,-153,-204)),0,5,16⟩
/-- Rotation entry 736 in the three-prime certificates modulo 17. -/
def o17x736 : Panels.Entry := ⟨((-245,70,-10),(34,85,-238),(-62,-230,-91)),2,2,16⟩
/-- Rotation entry 737 in the three-prime certificates modulo 17. -/
def o17x737 : Panels.Entry := ⟨((235,-70,-70),(-14,-202,155),(-98,-139,-190)),4,1,5⟩
/-- Rotation entry 738 in the three-prime certificates modulo 17. -/
def o17x738 : Panels.Entry := ⟨((-107,-230,26),(226,-110,-43),(50,5,250)),2,3,6⟩
/-- Rotation entry 739 in the three-prime certificates modulo 17. -/
def o17x739 : Panels.Entry := ⟨((187,-170,-34),(-34,-85,238),(170,170,85)),2,2,0⟩
/-- Rotation entry 740 in the three-prime certificates modulo 17. -/
def o17x740 : Panels.Entry := ⟨((187,-34,-170),(-34,238,-85),(170,85,170)),3,1,0⟩
/-- Rotation entry 741 in the three-prime certificates modulo 17. -/
def o17x741 : Panels.Entry := ⟨((155,170,110),(-190,170,5),(-70,-85,230)),1,0,3⟩
/-- Rotation entry 742 in the three-prime certificates modulo 17. -/
def o17x742 : Panels.Entry := ⟨((155,110,170),(-190,5,170),(-70,230,-85)),1,0,4⟩
/-- Rotation entry 743 in the three-prime certificates modulo 17. -/
def o17x743 : Panels.Entry := ⟨((155,190,70),(-170,170,-85),(110,-5,-230)),4,0,9⟩
/-- Rotation entry 744 in the three-prime certificates modulo 17. -/
def o17x744 : Panels.Entry := ⟨((155,70,190),(-170,-85,170),(110,-230,-5)),4,0,11⟩
/-- Rotation entry 745 in the three-prime certificates modulo 17. -/
def o17x745 : Panels.Entry := ⟨((85,170,170),(-230,110,5),(70,155,-190)),4,0,12⟩
/-- Rotation entry 746 in the three-prime certificates modulo 17. -/
def o17x746 : Panels.Entry := ⟨((85,170,170),(-230,5,110),(70,-190,155)),4,0,15⟩
/-- Rotation entry 747 in the three-prime certificates modulo 17. -/
def o17x747 : Panels.Entry := ⟨((225,0,-120),(-72,204,-135),(96,153,180)),0,1,3⟩
/-- Rotation entry 748 in the three-prime certificates modulo 17. -/
def o17x748 : Panels.Entry := ⟨((135,180,-120),(-204,153,0),(72,96,225)),0,1,15⟩
/-- Rotation entry 749 in the three-prime certificates modulo 17. -/
def o17x749 : Panels.Entry := ⟨((225,-120,0),(-72,-135,204),(96,180,153)),0,2,4⟩
/-- Rotation entry 750 in the three-prime certificates modulo 17. -/
def o17x750 : Panels.Entry := ⟨((135,-120,180),(-204,0,153),(72,225,96)),0,2,12⟩
/-- Rotation entry 751 in the three-prime certificates modulo 17. -/
def o17x751 : Panels.Entry := ⟨((135,120,-180),(72,-225,-96),(204,0,153)),0,3,13⟩
/-- Rotation entry 752 in the three-prime certificates modulo 17. -/
def o17x752 : Panels.Entry := ⟨((135,-180,120),(72,-96,-225),(204,153,0)),0,4,10⟩
/-- Rotation entry 753 in the three-prime certificates modulo 17. -/
def o17x753 : Panels.Entry := ⟨((135,12,216),(-180,-135,120),(-120,216,63)),0,5,8⟩
/-- Rotation entry 754 in the three-prime certificates modulo 17. -/
def o17x754 : Panels.Entry := ⟨((225,-96,72),(0,-153,-204),(120,180,-135)),0,5,9⟩
/-- Rotation entry 755 in the three-prime certificates modulo 17. -/
def o17x755 : Panels.Entry := ⟨((135,216,12),(-180,120,-135),(-120,63,216)),0,6,8⟩
/-- Rotation entry 756 in the three-prime certificates modulo 17. -/
def o17x756 : Panels.Entry := ⟨((225,72,-96),(0,-204,-153),(120,-135,180)),0,6,11⟩
/-- Rotation entry 757 in the three-prime certificates modulo 17. -/
def o17x757 : Panels.Entry := ⟨((91,238,10),(-62,34,-245),(230,-85,-70)),1,1,2⟩
/-- Rotation entry 758 in the three-prime certificates modulo 17. -/
def o17x758 : Panels.Entry := ⟨((107,26,230),(-226,-43,110),(50,-250,5)),1,1,5⟩
/-- Rotation entry 759 in the three-prime certificates modulo 17. -/
def o17x759 : Panels.Entry := ⟨((91,10,238),(-62,-245,34),(230,-70,-85)),1,2,1⟩
/-- Rotation entry 760 in the three-prime certificates modulo 17. -/
def o17x760 : Panels.Entry := ⟨((107,230,26),(-226,110,-43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 761 in the three-prime certificates modulo 17. -/
def o17x761 : Panels.Entry := ⟨((187,-170,34),(50,5,-250),(166,190,37)),1,3,5⟩
/-- Rotation entry 762 in the three-prime certificates modulo 17. -/
def o17x762 : Panels.Entry := ⟨((187,34,-170),(50,-250,5),(166,37,190)),1,4,5⟩
/-- Rotation entry 763 in the three-prime certificates modulo 17. -/
def o17x763 : Panels.Entry := ⟨((139,202,-70),(-98,-14,-235),(190,-155,-70)),2,1,8⟩
/-- Rotation entry 764 in the three-prime certificates modulo 17. -/
def o17x764 : Panels.Entry := ⟨((187,166,50),(-170,190,5),(34,37,-250)),2,1,17⟩
/-- Rotation entry 765 in the three-prime certificates modulo 17. -/
def o17x765 : Panels.Entry := ⟨((235,70,-70),(-98,139,-190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 766 in the three-prime certificates modulo 17. -/
def o17x766 : Panels.Entry := ⟨((245,50,-50),(-70,146,-197),(10,-203,-154)),2,5,6⟩
/-- Rotation entry 767 in the three-prime certificates modulo 17. -/
def o17x767 : Panels.Entry := ⟨((245,62,34),(10,91,-238),(70,-230,-85)),2,6,4⟩
/-- Rotation entry 768 in the three-prime certificates modulo 17. -/
def o17x768 : Panels.Entry := ⟨((155,194,58),(-110,142,-181),(170,-85,-170)),2,6,5⟩
/-- Rotation entry 769 in the three-prime certificates modulo 17. -/
def o17x769 : Panels.Entry := ⟨((139,-70,202),(-98,-235,-14),(190,-70,-155)),3,2,8⟩
/-- Rotation entry 770 in the three-prime certificates modulo 17. -/
def o17x770 : Panels.Entry := ⟨((187,50,166),(-170,5,190),(34,-250,37)),3,2,18⟩
/-- Rotation entry 771 in the three-prime certificates modulo 17. -/
def o17x771 : Panels.Entry := ⟨((235,-70,70),(-98,-190,139),(14,-155,-202)),3,3,6⟩
/-- Rotation entry 772 in the three-prime certificates modulo 17. -/
def o17x772 : Panels.Entry := ⟨((245,34,62),(10,-238,91),(70,-85,-230)),3,5,3⟩
/-- Rotation entry 773 in the three-prime certificates modulo 17. -/
def o17x773 : Panels.Entry := ⟨((155,58,194),(-110,-181,142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 774 in the three-prime certificates modulo 17. -/
def o17x774 : Panels.Entry := ⟨((245,-50,50),(-70,-197,146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 775 in the three-prime certificates modulo 17. -/
def o17x775 : Panels.Entry := ⟨((91,230,62),(-238,85,34),(10,-70,245)),4,3,10⟩
/-- Rotation entry 776 in the three-prime certificates modulo 17. -/
def o17x776 : Panels.Entry := ⟨((91,62,230),(-238,34,85),(10,245,-70)),4,4,13⟩
/-- Rotation entry 777 in the three-prime certificates modulo 17. -/
def o17x777 : Panels.Entry := ⟨((153,204,0),(0,0,-255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 778 in the three-prime certificates modulo 17. -/
def o17x778 : Panels.Entry := ⟨((153,0,204),(0,-255,0),(-204,0,153)),0,2,0⟩
/-- Rotation entry 779 in the three-prime certificates modulo 17. -/
def o17x779 : Panels.Entry := ⟨((85,238,-34),(170,-85,-170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 780 in the three-prime certificates modulo 17. -/
def o17x780 : Panels.Entry := ⟨((85,-34,238),(170,-170,-85),(170,187,-34)),3,5,0⟩
/-- Rotation entry 781 in the three-prime certificates modulo 17. -/
def o17x781 : Panels.Entry := ⟨((85,170,170),(34,170,-187),(-238,85,34)),4,3,0⟩
/-- Rotation entry 782 in the three-prime certificates modulo 17. -/
def o17x782 : Panels.Entry := ⟨((85,170,170),(34,-187,170),(-238,34,85)),4,4,0⟩
/-- Rotation entry 783 in the three-prime certificates modulo 17. -/
def o17x783 : Panels.Entry := ⟨((225,120,0),(-120,225,0),(0,0,-255)),0,0,1⟩
/-- Rotation entry 784 in the three-prime certificates modulo 17. -/
def o17x784 : Panels.Entry := ⟨((225,0,120),(-120,0,225),(0,-255,0)),0,0,2⟩
/-- Rotation entry 785 in the three-prime certificates modulo 17. -/
def o17x785 : Panels.Entry := ⟨((-15,180,180),(-180,-135,120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 786 in the three-prime certificates modulo 17. -/
def o17x786 : Panels.Entry := ⟨((135,120,180),(-120,-135,180),(-180,180,15)),0,0,14⟩
/-- Rotation entry 787 in the three-prime certificates modulo 17. -/
def o17x787 : Panels.Entry := ⟨((135,180,120),(-120,180,-135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 788 in the three-prime certificates modulo 17. -/
def o17x788 : Panels.Entry := ⟨((-5,-50,250),(-50,-245,-50),(250,-50,-5)),1,0,9⟩
/-- Rotation entry 789 in the three-prime certificates modulo 17. -/
def o17x789 : Panels.Entry := ⟨((-5,250,-50),(-50,-50,-245),(250,-5,-50)),1,0,11⟩
/-- Rotation entry 790 in the three-prime certificates modulo 17. -/
def o17x790 : Panels.Entry := ⟨((5,170,190),(-110,-170,155),(-230,85,-70)),2,0,3⟩
/-- Rotation entry 791 in the three-prime certificates modulo 17. -/
def o17x791 : Panels.Entry := ⟨((5,50,250),(-250,50,-5),(50,245,-50)),2,0,10⟩
/-- Rotation entry 792 in the three-prime certificates modulo 17. -/
def o17x792 : Panels.Entry := ⟨((-85,230,70),(-170,-110,155),(170,5,190)),2,0,18⟩
/-- Rotation entry 793 in the three-prime certificates modulo 17. -/
def o17x793 : Panels.Entry := ⟨((5,190,170),(-110,155,-170),(-230,-70,85)),3,0,4⟩
/-- Rotation entry 794 in the three-prime certificates modulo 17. -/
def o17x794 : Panels.Entry := ⟨((5,250,50),(-250,-5,50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 795 in the three-prime certificates modulo 17. -/
def o17x795 : Panels.Entry := ⟨((-85,70,230),(-170,155,-110),(170,190,5)),3,0,17⟩
/-- Rotation entry 796 in the three-prime certificates modulo 17. -/
def o17x796 : Panels.Entry := ⟨((245,70,10),(-10,70,-245),(-70,235,70)),4,0,10⟩
/-- Rotation entry 797 in the three-prime certificates modulo 17. -/
def o17x797 : Panels.Entry := ⟨((245,10,70),(-10,-245,70),(-70,70,235)),4,0,13⟩
/-- Rotation entry 798 in the three-prime certificates modulo 17. -/
def o17x798 : Panels.Entry := ⟨((153,0,-204),(-96,225,-72),(180,120,135)),0,3,6⟩
/-- Rotation entry 799 in the three-prime certificates modulo 17. -/
def o17x799 : Panels.Entry := ⟨((63,-120,216),(-120,180,135),(216,135,12)),0,3,15⟩
/-- Rotation entry 800 in the three-prime certificates modulo 17. -/
def o17x800 : Panels.Entry := ⟨((153,-204,0),(-96,-72,225),(180,135,120)),0,4,7⟩
/-- Rotation entry 801 in the three-prime certificates modulo 17. -/
def o17x801 : Panels.Entry := ⟨((63,216,-120),(-120,135,180),(216,12,135)),0,4,12⟩
/-- Rotation entry 802 in the three-prime certificates modulo 17. -/
def o17x802 : Panels.Entry := ⟨((135,216,-12),(180,-120,-135),(120,-63,216)),0,5,7⟩
/-- Rotation entry 803 in the three-prime certificates modulo 17. -/
def o17x803 : Panels.Entry := ⟨((-15,252,36),(180,36,-177),(180,-15,180)),0,5,15⟩
/-- Rotation entry 804 in the three-prime certificates modulo 17. -/
def o17x804 : Panels.Entry := ⟨((135,-12,216),(180,-135,-120),(120,216,-63)),0,6,6⟩
/-- Rotation entry 805 in the three-prime certificates modulo 17. -/
def o17x805 : Panels.Entry := ⟨((-15,36,252),(180,-177,36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 806 in the three-prime certificates modulo 17. -/
def o17x806 : Panels.Entry := ⟨((203,50,146),(154,-50,-197),(10,-245,70)),1,3,12⟩
/-- Rotation entry 807 in the three-prime certificates modulo 17. -/
def o17x807 : Panels.Entry := ⟨((203,146,50),(154,-197,-50),(10,70,-245)),1,4,15⟩
/-- Rotation entry 808 in the three-prime certificates modulo 17. -/
def o17x808 : Panels.Entry := ⟨((85,70,230),(-34,-238,85),(-238,59,70)),2,4,17⟩
/-- Rotation entry 809 in the three-prime certificates modulo 17. -/
def o17x809 : Panels.Entry := ⟨((85,230,70),(-34,85,-238),(-238,70,59)),3,3,18⟩
/-- Rotation entry 810 in the three-prime certificates modulo 17. -/
def o17x810 : Panels.Entry := ⟨((-153,0,204),(0,-255,0),(204,0,153)),0,3,0⟩
/-- Rotation entry 811 in the three-prime certificates modulo 17. -/
def o17x811 : Panels.Entry := ⟨((-135,12,216),(180,-135,120),(120,216,63)),0,5,5⟩
/-- Rotation entry 812 in the three-prime certificates modulo 17. -/
def o17x812 : Panels.Entry := ⟨((255,0,0),(0,-204,153),(0,-153,-204)),0,5,0⟩
/-- Rotation entry 813 in the three-prime certificates modulo 17. -/
def o17x813 : Panels.Entry := ⟨((255,0,0),(0,153,-204),(0,-204,-153)),0,6,0⟩
/-- Rotation entry 814 in the three-prime certificates modulo 17. -/
def o17x814 : Panels.Entry := ⟨((187,34,170),(170,-85,-170),(34,238,-85)),2,4,0⟩
/-- Rotation entry 815 in the three-prime certificates modulo 17. -/
def o17x815 : Panels.Entry := ⟨((-153,204,0),(0,0,-255),(204,153,0)),0,4,0⟩
/-- Rotation entry 816 in the three-prime certificates modulo 17. -/
def o17x816 : Panels.Entry := ⟨((153,-96,180),(-204,-72,135),(0,-225,-120)),0,1,17⟩
/-- Rotation entry 817 in the three-prime certificates modulo 17. -/
def o17x817 : Panels.Entry := ⟨((153,-96,-180),(0,-225,120),(204,72,135)),0,1,18⟩
/-- Rotation entry 818 in the three-prime certificates modulo 17. -/
def o17x818 : Panels.Entry := ⟨((153,-180,-96),(0,120,-225),(204,135,72)),0,2,17⟩
/-- Rotation entry 819 in the three-prime certificates modulo 17. -/
def o17x819 : Panels.Entry := ⟨((153,180,-96),(-204,135,-72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 820 in the three-prime certificates modulo 17. -/
def o17x820 : Panels.Entry := ⟨((85,70,-230),(-34,245,62),(238,10,91)),1,3,18⟩
/-- Rotation entry 821 in the three-prime certificates modulo 17. -/
def o17x821 : Panels.Entry := ⟨((85,-230,70),(-34,62,245),(238,91,10)),1,4,17⟩
/-- Rotation entry 822 in the three-prime certificates modulo 17. -/
def o17x822 : Panels.Entry := ⟨((197,50,154),(70,-245,-10),(-146,-50,203)),2,3,7⟩
/-- Rotation entry 823 in the three-prime certificates modulo 17. -/
def o17x823 : Panels.Entry := ⟨((187,34,170),(50,-250,-5),(-166,-37,190)),2,4,6⟩
/-- Rotation entry 824 in the three-prime certificates modulo 17. -/
def o17x824 : Panels.Entry := ⟨((187,170,34),(50,-5,-250),(-166,190,-37)),3,3,7⟩
/-- Rotation entry 825 in the three-prime certificates modulo 17. -/
def o17x825 : Panels.Entry := ⟨((197,154,50),(70,-10,-245),(-146,203,-50)),3,4,6⟩
/-- Rotation entry 826 in the three-prime certificates modulo 17. -/
def o17x826 : Panels.Entry := ⟨((235,-70,-70),(-98,-139,-190),(-14,-202,155)),4,1,5⟩
/-- Rotation entry 827 in the three-prime certificates modulo 17. -/
def o17x827 : Panels.Entry := ⟨((235,-70,-70),(-98,-190,-139),(-14,155,-202)),4,2,5⟩
/-- Rotation entry 828 in the three-prime certificates modulo 17. -/
def o17x828 : Panels.Entry := ⟨((5,-170,190),(-110,170,155),(230,85,70)),4,0,3⟩
/-- Rotation entry 829 in the three-prime certificates modulo 17. -/
def o17x829 : Panels.Entry := ⟨((5,190,-170),(-110,155,170),(230,70,85)),4,0,4⟩
/-- Rotation entry 830 in the three-prime certificates modulo 17. -/
def o17x830 : Panels.Entry := ⟨((155,110,-170),(194,-142,85),(58,181,170)),2,4,4⟩
/-- Rotation entry 831 in the three-prime certificates modulo 17. -/
def o17x831 : Panels.Entry := ⟨((155,-170,110),(194,85,-142),(58,170,181)),3,3,3⟩
/-- Rotation entry 832 in the three-prime certificates modulo 17. -/
def o17x832 : Panels.Entry := ⟨((135,-180,120),(-216,-120,63),(-12,135,216)),0,3,10⟩
/-- Rotation entry 833 in the three-prime certificates modulo 17. -/
def o17x833 : Panels.Entry := ⟨((135,120,-180),(-216,63,-120),(-12,216,135)),0,4,13⟩
/-- Rotation entry 834 in the three-prime certificates modulo 17. -/
def o17x834 : Panels.Entry := ⟨((149,-190,-82),(118,-5,226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 835 in the three-prime certificates modulo 17. -/
def o17x835 : Panels.Entry := ⟨((149,-82,-190),(118,226,-5),(170,-85,170)),1,4,6⟩
/-- Rotation entry 836 in the three-prime certificates modulo 17. -/
def o17x836 : Panels.Entry := ⟨((85,-230,-70),(34,-62,245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 837 in the three-prime certificates modulo 17. -/
def o17x837 : Panels.Entry := ⟨((85,-70,-230),(34,245,-62),(238,-10,91)),3,3,17⟩
/-- Rotation entry 838 in the three-prime certificates modulo 17. -/
def o17x838 : Panels.Entry := ⟨((85,-170,170),(-238,-85,34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 839 in the three-prime certificates modulo 17. -/
def o17x839 : Panels.Entry := ⟨((85,170,-170),(-238,34,-85),(34,-187,-170)),3,4,0⟩
/-- Rotation entry 840 in the three-prime certificates modulo 17. -/
def o17x840 : Panels.Entry := ⟨((235,70,70),(70,-245,10),(-70,-10,245)),1,0,8⟩
/-- Rotation entry 841 in the three-prime certificates modulo 17. -/
def o17x841 : Panels.Entry := ⟨((133,-206,70),(-190,-70,155),(-106,-133,-190)),1,1,6⟩
/-- Rotation entry 842 in the three-prime certificates modulo 17. -/
def o17x842 : Panels.Entry := ⟨((-15,180,180),(-180,120,-135),(180,135,-120)),0,0,8⟩
/-- Rotation entry 843 in the three-prime certificates modulo 17. -/
def o17x843 : Panels.Entry := ⟨((187,50,-166),(34,-250,-37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 844 in the three-prime certificates modulo 17. -/
def o17x844 : Panels.Entry := ⟨((187,-166,50),(34,-37,-250),(-170,-190,5)),4,4,18⟩
/-- Rotation entry 845 in the three-prime certificates modulo 17. -/
def o17x845 : Panels.Entry := ⟨((231,-108,0),(0,0,255),(108,231,0)),0,4,1⟩
/-- Rotation entry 846 in the three-prime certificates modulo 17. -/
def o17x846 : Panels.Entry := ⟨((135,12,-216),(-120,216,-63),(180,135,120)),0,6,7⟩
/-- Rotation entry 847 in the three-prime certificates modulo 17. -/
def o17x847 : Panels.Entry := ⟨((187,170,34),(170,-170,-85),(34,-85,238)),3,3,0⟩
/-- Rotation entry 848 in the three-prime certificates modulo 17. -/
def o17x848 : Panels.Entry := ⟨((255,0,0),(0,120,225),(0,225,-120)),0,0,18⟩
/-- Rotation entry 849 in the three-prime certificates modulo 17. -/
def o17x849 : Panels.Entry := ⟨((-5,190,-170),(-250,-37,-34),(-50,166,187)),1,6,1⟩
/-- Rotation entry 850 in the three-prime certificates modulo 17. -/
def o17x850 : Panels.Entry := ⟨((231,0,-108),(0,255,0),(108,0,231)),0,3,2⟩
/-- Rotation entry 851 in the three-prime certificates modulo 17. -/
def o17x851 : Panels.Entry := ⟨((63,-120,216),(-216,-135,-12),(120,-180,-135)),0,3,15⟩
/-- Rotation entry 852 in the three-prime certificates modulo 17. -/
def o17x852 : Panels.Entry := ⟨((135,-216,12),(-120,-63,216),(180,120,135)),0,5,6⟩
/-- Rotation entry 853 in the three-prime certificates modulo 17. -/
def o17x853 : Panels.Entry := ⟨((255,0,0),(0,225,120),(0,-120,225)),0,0,17⟩
/-- Rotation entry 854 in the three-prime certificates modulo 17. -/
def o17x854 : Panels.Entry := ⟨((-5,-170,190),(-250,-34,-37),(-50,187,166)),1,5,2⟩
/-- Rotation entry 855 in the three-prime certificates modulo 17. -/
def o17x855 : Panels.Entry := ⟨((-5,-230,-110),(-170,85,-170),(190,70,-155)),1,0,6⟩
/-- Rotation entry 856 in the three-prime certificates modulo 17. -/
def o17x856 : Panels.Entry := ⟨((-5,-110,-230),(-170,-170,85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 857 in the three-prime certificates modulo 17. -/
def o17x857 : Panels.Entry := ⟨((5,-110,-230),(-190,-155,70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 858 in the three-prime certificates modulo 17. -/
def o17x858 : Panels.Entry := ⟨((5,-230,-110),(-190,70,-155),(170,85,-170)),4,0,7⟩
/-- Rotation entry 859 in the three-prime certificates modulo 17. -/
def o17x859 : Panels.Entry := ⟨((177,-180,-36),(-180,-180,15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 860 in the three-prime certificates modulo 17. -/
def o17x860 : Panels.Entry := ⟨((177,180,-36),(36,15,252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 861 in the three-prime certificates modulo 17. -/
def o17x861 : Panels.Entry := ⟨((177,-36,-180),(-180,15,-180),(-36,-252,15)),0,4,15⟩
/-- Rotation entry 862 in the three-prime certificates modulo 17. -/
def o17x862 : Panels.Entry := ⟨((177,-36,180),(36,252,15),(180,-15,-180)),0,4,16⟩
/-- Rotation entry 863 in the three-prime certificates modulo 17. -/
def o17x863 : Panels.Entry := ⟨((85,-170,-170),(-82,149,-190),(226,118,-5)),1,1,10⟩
/-- Rotation entry 864 in the three-prime certificates modulo 17. -/
def o17x864 : Panels.Entry := ⟨((85,-170,-170),(-82,-190,149),(226,-5,118)),1,2,13⟩
/-- Rotation entry 865 in the three-prime certificates modulo 17. -/
def o17x865 : Panels.Entry := ⟨((197,146,70),(-50,-50,245),(154,-203,-10)),2,1,12⟩
/-- Rotation entry 866 in the three-prime certificates modulo 17. -/
def o17x866 : Panels.Entry := ⟨((107,-226,-50),(-230,-110,5),(26,-43,250)),2,4,14⟩
/-- Rotation entry 867 in the three-prime certificates modulo 17. -/
def o17x867 : Panels.Entry := ⟨((245,-10,70),(-50,154,197),(50,203,-146)),2,5,11⟩
/-- Rotation entry 868 in the three-prime certificates modulo 17. -/
def o17x868 : Panels.Entry := ⟨((245,62,34),(-70,230,85),(-10,-91,238)),2,6,4⟩
/-- Rotation entry 869 in the three-prime certificates modulo 17. -/
def o17x869 : Panels.Entry := ⟨((197,70,146),(-50,245,-50),(154,-10,-203)),3,2,15⟩
/-- Rotation entry 870 in the three-prime certificates modulo 17. -/
def o17x870 : Panels.Entry := ⟨((107,-50,-226),(-230,5,-110),(26,250,-43)),3,3,16⟩
/-- Rotation entry 871 in the three-prime certificates modulo 17. -/
def o17x871 : Panels.Entry := ⟨((245,34,62),(-70,85,230),(-10,238,-91)),3,5,3⟩
/-- Rotation entry 872 in the three-prime certificates modulo 17. -/
def o17x872 : Panels.Entry := ⟨((245,70,-10),(-50,197,154),(50,-146,203)),3,6,9⟩
/-- Rotation entry 873 in the three-prime certificates modulo 17. -/
def o17x873 : Panels.Entry := ⟨((43,-250,26),(-226,-50,-107),(110,-5,-230)),4,3,9⟩
/-- Rotation entry 874 in the three-prime certificates modulo 17. -/
def o17x874 : Panels.Entry := ⟨((43,26,-250),(-226,-107,-50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 875 in the three-prime certificates modulo 17. -/
def o17x875 : Panels.Entry := ⟨((235,98,14),(-70,190,-155),(70,-139,-202)),4,5,15⟩
/-- Rotation entry 876 in the three-prime certificates modulo 17. -/
def o17x876 : Panels.Entry := ⟨((235,14,98),(-70,-155,190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 877 in the three-prime certificates modulo 17. -/
def o17x877 : Panels.Entry := ⟨((85,-170,-170),(-170,85,-170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 878 in the three-prime certificates modulo 17. -/
def o17x878 : Panels.Entry := ⟨((85,34,-238),(-170,187,-34),(170,170,85)),2,5,0⟩
/-- Rotation entry 879 in the three-prime certificates modulo 17. -/
def o17x879 : Panels.Entry := ⟨((85,-238,34),(-170,-34,187),(170,85,170)),3,6,0⟩
/-- Rotation entry 880 in the three-prime certificates modulo 17. -/
def o17x880 : Panels.Entry := ⟨((155,-70,190),(110,230,-5),(170,-85,-170)),2,0,13⟩
/-- Rotation entry 881 in the three-prime certificates modulo 17. -/
def o17x881 : Panels.Entry := ⟨((85,-170,170),(-70,155,190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 882 in the three-prime certificates modulo 17. -/
def o17x882 : Panels.Entry := ⟨((155,190,-70),(110,-5,230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 883 in the three-prime certificates modulo 17. -/
def o17x883 : Panels.Entry := ⟨((85,170,-170),(-70,190,155),(230,-5,110)),3,0,16⟩
/-- Rotation entry 884 in the three-prime certificates modulo 17. -/
def o17x884 : Panels.Entry := ⟨((225,-72,-96),(0,204,-153),(-120,-135,-180)),0,5,13⟩
/-- Rotation entry 885 in the three-prime certificates modulo 17. -/
def o17x885 : Panels.Entry := ⟨((225,-96,-72),(0,-153,204),(-120,-180,-135)),0,6,10⟩
/-- Rotation entry 886 in the three-prime certificates modulo 17. -/
def o17x886 : Panels.Entry := ⟨((245,-10,70),(34,238,-85),(-62,91,230)),2,4,11⟩
/-- Rotation entry 887 in the three-prime certificates modulo 17. -/
def o17x887 : Panels.Entry := ⟨((-5,-170,-190),(50,-187,166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 888 in the three-prime certificates modulo 17. -/
def o17x888 : Panels.Entry := ⟨((245,70,-10),(34,-85,238),(-62,230,91)),3,3,9⟩
/-- Rotation entry 889 in the three-prime certificates modulo 17. -/
def o17x889 : Panels.Entry := ⟨((-5,-190,-170),(50,166,-187),(250,-37,34)),3,5,4⟩
/-- Rotation entry 890 in the three-prime certificates modulo 17. -/
def o17x890 : Panels.Entry := ⟨((91,-10,-238),(-230,-70,-85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 891 in the three-prime certificates modulo 17. -/
def o17x891 : Panels.Entry := ⟨((91,-238,-10),(-230,-85,-70),(-62,-34,245)),4,4,3⟩
/-- Rotation entry 892 in the three-prime certificates modulo 17. -/
def o17x892 : Panels.Entry := ⟨((139,-190,98),(-70,70,235),(-202,-155,-14)),4,3,13⟩
/-- Rotation entry 893 in the three-prime certificates modulo 17. -/
def o17x893 : Panels.Entry := ⟨((139,98,-190),(-70,235,70),(-202,-14,-155)),4,4,10⟩
/-- Rotation entry 894 in the three-prime certificates modulo 17. -/
def o17x894 : Panels.Entry := ⟨((5,110,-230),(-50,226,107),(250,43,26)),2,6,8⟩
/-- Rotation entry 895 in the three-prime certificates modulo 17. -/
def o17x895 : Panels.Entry := ⟨((5,230,-110),(190,70,155),(170,-85,-170)),2,0,5⟩
/-- Rotation entry 896 in the three-prime certificates modulo 17. -/
def o17x896 : Panels.Entry := ⟨((5,-230,110),(-50,107,226),(250,26,43)),3,5,8⟩
/-- Rotation entry 897 in the three-prime certificates modulo 17. -/
def o17x897 : Panels.Entry := ⟨((5,-110,230),(190,155,70),(170,-170,-85)),3,0,5⟩
/-- Rotation entry 898 in the three-prime certificates modulo 17. -/
def o17x898 : Panels.Entry := ⟨((153,0,-204),(204,0,153),(0,255,0)),0,3,0⟩
/-- Rotation entry 899 in the three-prime certificates modulo 17. -/
def o17x899 : Panels.Entry := ⟨((153,-204,0),(204,153,0),(0,0,255)),0,4,0⟩
/-- Rotation entry 900 in the three-prime certificates modulo 17. -/
def o17x900 : Panels.Entry := ⟨((-85,-170,-170),(170,85,-170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 901 in the three-prime certificates modulo 17. -/
def o17x901 : Panels.Entry := ⟨((-85,-170,-170),(170,-170,85),(170,85,-170)),4,0,0⟩
/-- Rotation entry 902 in the three-prime certificates modulo 17. -/
def o17x902 : Panels.Entry := ⟨((135,-120,-180),(-12,-216,135),(-216,-63,-120)),0,1,11⟩
/-- Rotation entry 903 in the three-prime certificates modulo 17. -/
def o17x903 : Panels.Entry := ⟨((133,-206,-70),(190,70,155),(106,133,-190)),2,1,5⟩
/-- Rotation entry 904 in the three-prime certificates modulo 17. -/
def o17x904 : Panels.Entry := ⟨((43,-26,-250),(110,230,-5),(226,-107,50)),2,1,13⟩
/-- Rotation entry 905 in the three-prime certificates modulo 17. -/
def o17x905 : Panels.Entry := ⟨((155,-202,-14),(-70,-70,235),(-190,-139,-98)),2,6,11⟩
/-- Rotation entry 906 in the three-prime certificates modulo 17. -/
def o17x906 : Panels.Entry := ⟨((5,-22,-254),(-230,-110,5),(-110,229,-22)),2,6,14⟩
/-- Rotation entry 907 in the three-prime certificates modulo 17. -/
def o17x907 : Panels.Entry := ⟨((229,110,-22),(-110,230,5),(22,5,254)),4,3,11⟩
/-- Rotation entry 908 in the three-prime certificates modulo 17. -/
def o17x908 : Panels.Entry := ⟨((-5,170,-190),(-226,85,82),(118,170,149)),4,2,3⟩
/-- Rotation entry 909 in the three-prime certificates modulo 17. -/
def o17x909 : Panels.Entry := ⟨((-91,-230,-62),(10,-70,245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 910 in the three-prime certificates modulo 17. -/
def o17x910 : Panels.Entry := ⟨((-85,170,-170),(-238,-85,34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 911 in the three-prime certificates modulo 17. -/
def o17x911 : Panels.Entry := ⟨((135,-180,-120),(-12,135,-216),(-216,-120,-63)),0,2,9⟩
/-- Rotation entry 912 in the three-prime certificates modulo 17. -/
def o17x912 : Panels.Entry := ⟨((133,-70,-206),(190,155,70),(106,-190,133)),3,2,5⟩
/-- Rotation entry 913 in the three-prime certificates modulo 17. -/
def o17x913 : Panels.Entry := ⟨((43,-250,-26),(110,-5,230),(226,50,-107)),3,2,10⟩
/-- Rotation entry 914 in the three-prime certificates modulo 17. -/
def o17x914 : Panels.Entry := ⟨((155,-14,-202),(-70,235,-70),(-190,-98,-139)),3,5,9⟩
/-- Rotation entry 915 in the three-prime certificates modulo 17. -/
def o17x915 : Panels.Entry := ⟨((5,-254,-22),(-230,5,-110),(-110,-22,229)),3,5,16⟩
/-- Rotation entry 916 in the three-prime certificates modulo 17. -/
def o17x916 : Panels.Entry := ⟨((229,-22,110),(-110,5,230),(22,254,5)),4,4,9⟩
/-- Rotation entry 917 in the three-prime certificates modulo 17. -/
def o17x917 : Panels.Entry := ⟨((-5,-190,170),(-226,82,85),(118,149,170)),4,1,4⟩
/-- Rotation entry 918 in the three-prime certificates modulo 17. -/
def o17x918 : Panels.Entry := ⟨((-91,-62,-230),(10,245,-70),(238,-34,-85)),4,4,13⟩
/-- Rotation entry 919 in the three-prime certificates modulo 17. -/
def o17x919 : Panels.Entry := ⟨((-85,-170,170),(-238,34,-85),(34,-187,-170)),3,4,0⟩
/-- Rotation entry 920 in the three-prime certificates modulo 17. -/
def o17x920 : Panels.Entry := ⟨((245,50,50),(-50,-5,250),(-50,250,-5)),1,0,5⟩
/-- Rotation entry 921 in the three-prime certificates modulo 17. -/
def o17x921 : Panels.Entry := ⟨((85,70,-230),(-170,-155,-110),(170,-190,5)),1,0,18⟩
/-- Rotation entry 922 in the three-prime certificates modulo 17. -/
def o17x922 : Panels.Entry := ⟨((155,-110,-170),(-70,-230,85),(190,5,170)),4,0,1⟩
/-- Rotation entry 923 in the three-prime certificates modulo 17. -/
def o17x923 : Panels.Entry := ⟨((155,-170,-110),(-70,85,-230),(190,170,5)),4,0,2⟩
/-- Rotation entry 924 in the three-prime certificates modulo 17. -/
def o17x924 : Panels.Entry := ⟨((63,-120,-216),(120,-180,135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 925 in the three-prime certificates modulo 17. -/
def o17x925 : Panels.Entry := ⟨((255,0,0),(0,-39,252),(0,-252,-39)),0,6,18⟩
/-- Rotation entry 926 in the three-prime certificates modulo 17. -/
def o17x926 : Panels.Entry := ⟨((37,250,34),(-166,50,-187),(190,-5,-170)),1,3,4⟩
/-- Rotation entry 927 in the three-prime certificates modulo 17. -/
def o17x927 : Panels.Entry := ⟨((155,-70,-190),(-202,-70,-139),(-14,235,-98)),1,3,14⟩
/-- Rotation entry 928 in the three-prime certificates modulo 17. -/
def o17x928 : Panels.Entry := ⟨((181,-142,110),(-58,-194,-155),(170,85,-170)),4,1,11⟩
/-- Rotation entry 929 in the three-prime certificates modulo 17. -/
def o17x929 : Panels.Entry := ⟨((15,180,-180),(-252,-15,-36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 930 in the three-prime certificates modulo 17. -/
def o17x930 : Panels.Entry := ⟨((-15,252,-36),(-180,15,180),(-180,-36,-177)),0,6,16⟩
/-- Rotation entry 931 in the three-prime certificates modulo 17. -/
def o17x931 : Panels.Entry := ⟨((245,50,-50),(70,-197,146),(-10,-154,-203)),2,6,6⟩
/-- Rotation entry 932 in the three-prime certificates modulo 17. -/
def o17x932 : Panels.Entry := ⟨((155,-110,170),(-58,181,170),(194,142,-85)),3,1,1⟩
/-- Rotation entry 933 in the three-prime certificates modulo 17. -/
def o17x933 : Panels.Entry := ⟨((187,-34,-170),(166,-37,190),(50,250,5)),3,1,7⟩
/-- Rotation entry 934 in the three-prime certificates modulo 17. -/
def o17x934 : Panels.Entry := ⟨((187,110,-134),(-34,-170,-187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 935 in the three-prime certificates modulo 17. -/
def o17x935 : Panels.Entry := ⟨((-5,110,-230),(-250,43,26),(50,226,107)),3,6,5⟩
/-- Rotation entry 936 in the three-prime certificates modulo 17. -/
def o17x936 : Panels.Entry := ⟨((155,-14,202),(70,-235,-70),(190,98,-139)),4,6,10⟩
/-- Rotation entry 937 in the three-prime certificates modulo 17. -/
def o17x937 : Panels.Entry := ⟨((197,-70,146),(154,10,-203),(50,245,50)),1,2,9⟩
/-- Rotation entry 938 in the three-prime certificates modulo 17. -/
def o17x938 : Panels.Entry := ⟨((-85,170,170),(142,-110,181),(194,155,-58)),1,2,10⟩
/-- Rotation entry 939 in the three-prime certificates modulo 17. -/
def o17x939 : Panels.Entry := ⟨((229,110,22),(22,5,-254),(110,-230,5)),3,2,12⟩
/-- Rotation entry 940 in the three-prime certificates modulo 17. -/
def o17x940 : Panels.Entry := ⟨((187,34,-170),(170,-85,170),(-34,-238,-85)),1,4,0⟩
/-- Rotation entry 941 in the three-prime certificates modulo 17. -/
def o17x941 : Panels.Entry := ⟨((-85,-34,-238),(-170,187,34),(170,170,-85)),1,6,0⟩
/-- Rotation entry 942 in the three-prime certificates modulo 17. -/
def o17x942 : Panels.Entry := ⟨((-15,180,-180),(-252,-36,-15),(36,-177,-180)),0,1,7⟩
/-- Rotation entry 943 in the three-prime certificates modulo 17. -/
def o17x943 : Panels.Entry := ⟨((135,180,-120),(12,135,216),(-216,120,-63)),0,2,15⟩
/-- Rotation entry 944 in the three-prime certificates modulo 17. -/
def o17x944 : Panels.Entry := ⟨((-135,180,-120),(-12,135,216),(216,120,-63)),0,3,10⟩
/-- Rotation entry 945 in the three-prime certificates modulo 17. -/
def o17x945 : Panels.Entry := ⟨((15,252,-36),(180,15,180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 946 in the three-prime certificates modulo 17. -/
def o17x946 : Panels.Entry := ⟨((229,22,-110),(110,5,230),(-22,254,5)),1,1,16⟩
/-- Rotation entry 947 in the three-prime certificates modulo 17. -/
def o17x947 : Panels.Entry := ⟨((133,70,-206),(-190,155,-70),(-106,-190,-133)),1,2,7⟩
/-- Rotation entry 948 in the three-prime certificates modulo 17. -/
def o17x948 : Panels.Entry := ⟨((139,70,-202),(98,-235,-14),(-190,-70,-155)),2,3,5⟩
/-- Rotation entry 949 in the three-prime certificates modulo 17. -/
def o17x949 : Panels.Entry := ⟨((139,190,98),(202,-155,14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 950 in the three-prime certificates modulo 17. -/
def o17x950 : Panels.Entry := ⟨((59,70,-238),(-238,85,-34),(-70,-230,-85)),3,2,1⟩
/-- Rotation entry 951 in the three-prime certificates modulo 17. -/
def o17x951 : Panels.Entry := ⟨((187,-34,170),(-134,-187,110),(110,-170,-155)),4,1,3⟩
/-- Rotation entry 952 in the three-prime certificates modulo 17. -/
def o17x952 : Panels.Entry := ⟨((155,58,-194),(-170,170,-85),(-110,-181,-142)),4,6,6⟩
/-- Rotation entry 953 in the three-prime certificates modulo 17. -/
def o17x953 : Panels.Entry := ⟨((-37,34,-250),(-190,-170,5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 954 in the three-prime certificates modulo 17. -/
def o17x954 : Panels.Entry := ⟨((5,170,190),(230,-85,70),(110,170,-155)),2,0,3⟩
/-- Rotation entry 955 in the three-prime certificates modulo 17. -/
def o17x955 : Panels.Entry := ⟨((85,230,-70),(170,-5,190),(170,-110,-155)),4,0,17⟩
/-- Rotation entry 956 in the three-prime certificates modulo 17. -/
def o17x956 : Panels.Entry := ⟨((225,0,-120),(96,153,180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 957 in the three-prime certificates modulo 17. -/
def o17x957 : Panels.Entry := ⟨((-203,146,-50),(-10,70,245),(154,197,-50)),3,1,9⟩
/-- Rotation entry 958 in the three-prime certificates modulo 17. -/
def o17x958 : Panels.Entry := ⟨((225,120,0),(-96,180,-153),(-72,135,204)),0,2,1⟩
/-- Rotation entry 959 in the three-prime certificates modulo 17. -/
def o17x959 : Panels.Entry := ⟨((153,0,204),(180,-120,-135),(96,225,-72)),0,2,7⟩
/-- Rotation entry 960 in the three-prime certificates modulo 17. -/
def o17x960 : Panels.Entry := ⟨((245,-70,-10),(-34,-85,-238),(-62,-230,91)),1,3,15⟩
/-- Rotation entry 961 in the three-prime certificates modulo 17. -/
def o17x961 : Panels.Entry := ⟨((155,70,-190),(14,235,98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 962 in the three-prime certificates modulo 17. -/
def o17x962 : Panels.Entry := ⟨((85,-170,-170),(-170,-170,85),(-170,85,-170)),1,0,0⟩
/-- Rotation entry 963 in the three-prime certificates modulo 17. -/
def o17x963 : Panels.Entry := ⟨((-85,170,-170),(-70,155,190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 964 in the three-prime certificates modulo 17. -/
def o17x964 : Panels.Entry := ⟨((135,-204,72),(-180,-153,-96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 965 in the three-prime certificates modulo 17. -/
def o17x965 : Panels.Entry := ⟨((203,146,-50),(10,70,245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 966 in the three-prime certificates modulo 17. -/
def o17x966 : Panels.Entry := ⟨((203,154,-10),(-146,197,70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 967 in the three-prime certificates modulo 17. -/
def o17x967 : Panels.Entry := ⟨((-139,70,-202),(-98,-235,-14),(190,-70,-155)),3,2,8⟩
/-- Rotation entry 968 in the three-prime certificates modulo 17. -/
def o17x968 : Panels.Entry := ⟨((107,226,-50),(-26,-43,-250),(230,-110,-5)),4,1,12⟩
/-- Rotation entry 969 in the three-prime certificates modulo 17. -/
def o17x969 : Panels.Entry := ⟨((-5,170,-190),(-226,85,82),(-118,-170,-149)),4,2,3⟩
/-- Rotation entry 970 in the three-prime certificates modulo 17. -/
def o17x970 : Panels.Entry := ⟨((-5,230,-110),(-190,70,155),(-170,-85,-170)),3,0,8⟩
/-- Rotation entry 971 in the three-prime certificates modulo 17. -/
def o17x971 : Panels.Entry := ⟨((85,170,-170),(70,155,190),(-230,110,-5)),3,0,11⟩
/-- Rotation entry 972 in the three-prime certificates modulo 17. -/
def o17x972 : Panels.Entry := ⟨((-5,50,-250),(190,-166,-37),(170,187,34)),4,6,16⟩
/-- Rotation entry 973 in the three-prime certificates modulo 17. -/
def o17x973 : Panels.Entry := ⟨((15,-180,-180),(-252,-36,15),(-36,177,-180)),0,1,8⟩
/-- Rotation entry 974 in the three-prime certificates modulo 17. -/
def o17x974 : Panels.Entry := ⟨((155,70,190),(-190,133,106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 975 in the three-prime certificates modulo 17. -/
def o17x975 : Panels.Entry := ⟨((5,250,-50),(50,-50,-245),(250,5,50)),4,0,14⟩
/-- Rotation entry 976 in the three-prime certificates modulo 17. -/
def o17x976 : Panels.Entry := ⟨((-135,204,-72),(-180,-153,-96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 977 in the three-prime certificates modulo 17. -/
def o17x977 : Panels.Entry := ⟨((37,166,-190),(-34,-187,-170),(-250,50,-5)),2,1,10⟩
/-- Rotation entry 978 in the three-prime certificates modulo 17. -/
def o17x978 : Panels.Entry := ⟨((245,10,-70),(-62,-91,-230),(-34,238,-85)),3,1,14⟩
/-- Rotation entry 979 in the three-prime certificates modulo 17. -/
def o17x979 : Panels.Entry := ⟨((139,-202,-70),(98,-14,235),(190,155,-70)),4,4,6⟩
/-- Rotation entry 980 in the three-prime certificates modulo 17. -/
def o17x980 : Panels.Entry := ⟨((107,-50,226),(-26,-250,-43),(230,-5,-110)),4,2,15⟩
/-- Rotation entry 981 in the three-prime certificates modulo 17. -/
def o17x981 : Panels.Entry := ⟨((43,226,110),(26,107,-230),(250,-50,5)),2,4,10⟩
/-- Rotation entry 982 in the three-prime certificates modulo 17. -/
def o17x982 : Panels.Entry := ⟨((139,-70,-202),(98,235,-14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 983 in the three-prime certificates modulo 17. -/
def o17x983 : Panels.Entry := ⟨((245,50,50),(-50,250,-5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 984 in the three-prime certificates modulo 17. -/
def o17x984 : Panels.Entry := ⟨((85,-230,70),(-170,-110,-155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 985 in the three-prime certificates modulo 17. -/
def o17x985 : Panels.Entry := ⟨((63,-216,-120),(120,135,-180),(216,-12,135)),0,1,14⟩
/-- Rotation entry 986 in the three-prime certificates modulo 17. -/
def o17x986 : Panels.Entry := ⟨((255,0,0),(0,252,-39),(0,-39,-252)),0,5,17⟩
/-- Rotation entry 987 in the three-prime certificates modulo 17. -/
def o17x987 : Panels.Entry := ⟨((37,34,250),(-166,-187,50),(190,-170,-5)),1,4,3⟩
/-- Rotation entry 988 in the three-prime certificates modulo 17. -/
def o17x988 : Panels.Entry := ⟨((155,-190,-70),(-202,-139,-70),(-14,-98,235)),1,4,16⟩
/-- Rotation entry 989 in the three-prime certificates modulo 17. -/
def o17x989 : Panels.Entry := ⟨((181,110,-142),(-58,-155,-194),(170,-170,85)),4,2,9⟩
/-- Rotation entry 990 in the three-prime certificates modulo 17. -/
def o17x990 : Panels.Entry := ⟨((15,-180,180),(-252,-36,-15),(36,-177,-180)),0,1,7⟩
/-- Rotation entry 991 in the three-prime certificates modulo 17. -/
def o17x991 : Panels.Entry := ⟨((-15,-36,252),(-180,180,15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 992 in the three-prime certificates modulo 17. -/
def o17x992 : Panels.Entry := ⟨((187,-134,110),(-34,-187,-170),(-170,-110,155)),2,1,18⟩
/-- Rotation entry 993 in the three-prime certificates modulo 17. -/
def o17x993 : Panels.Entry := ⟨((155,170,-110),(-58,170,181),(194,-85,142)),2,2,2⟩
/-- Rotation entry 994 in the three-prime certificates modulo 17. -/
def o17x994 : Panels.Entry := ⟨((187,-170,-34),(166,190,-37),(50,5,250)),2,2,6⟩
/-- Rotation entry 995 in the three-prime certificates modulo 17. -/
def o17x995 : Panels.Entry := ⟨((-5,-230,110),(-250,26,43),(50,107,226)),2,5,5⟩
/-- Rotation entry 996 in the three-prime certificates modulo 17. -/
def o17x996 : Panels.Entry := ⟨((245,-50,50),(70,146,-197),(-10,-203,-154)),3,5,7⟩
/-- Rotation entry 997 in the three-prime certificates modulo 17. -/
def o17x997 : Panels.Entry := ⟨((155,202,-14),(70,-70,-235),(190,-139,98)),4,5,13⟩
/-- Rotation entry 998 in the three-prime certificates modulo 17. -/
def o17x998 : Panels.Entry := ⟨((197,146,-70),(154,-203,10),(50,50,245)),1,1,11⟩
/-- Rotation entry 999 in the three-prime certificates modulo 17. -/
def o17x999 : Panels.Entry := ⟨((-85,170,170),(142,181,-110),(194,-58,155)),1,1,13⟩
/-- Rotation entry 1000 in the three-prime certificates modulo 17. -/
def o17x1000 : Panels.Entry := ⟨((229,22,110),(22,-254,5),(110,5,-230)),2,1,15⟩
/-- Rotation entry 1001 in the three-prime certificates modulo 17. -/
def o17x1001 : Panels.Entry := ⟨((187,-170,34),(170,170,-85),(-34,-85,-238)),1,3,0⟩
/-- Rotation entry 1002 in the three-prime certificates modulo 17. -/
def o17x1002 : Panels.Entry := ⟨((-85,-238,-34),(-170,34,187),(170,-85,170)),1,5,0⟩
/-- Rotation entry 1003 in the three-prime certificates modulo 17. -/
def o17x1003 : Panels.Entry := ⟨((135,-120,180),(12,216,135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 1004 in the three-prime certificates modulo 17. -/
def o17x1004 : Panels.Entry := ⟨((-15,-180,180),(-252,-15,-36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 1005 in the three-prime certificates modulo 17. -/
def o17x1005 : Panels.Entry := ⟨((-135,-120,180),(-12,216,135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 1006 in the three-prime certificates modulo 17. -/
def o17x1006 : Panels.Entry := ⟨((15,-36,252),(180,180,15),(180,-177,-36)),0,5,11⟩
/-- Rotation entry 1007 in the three-prime certificates modulo 17. -/
def o17x1007 : Panels.Entry := ⟨((229,-110,22),(110,230,5),(-22,5,254)),1,2,14⟩
/-- Rotation entry 1008 in the three-prime certificates modulo 17. -/
def o17x1008 : Panels.Entry := ⟨((59,-238,70),(-238,-34,85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 1009 in the three-prime certificates modulo 17. -/
def o17x1009 : Panels.Entry := ⟨((139,-202,70),(98,-14,-235),(-190,-155,-70)),3,4,5⟩
/-- Rotation entry 1010 in the three-prime certificates modulo 17. -/
def o17x1010 : Panels.Entry := ⟨((139,98,190),(202,14,-155),(70,-235,70)),3,4,9⟩
/-- Rotation entry 1011 in the three-prime certificates modulo 17. -/
def o17x1011 : Panels.Entry := ⟨((187,170,-34),(-134,110,-187),(110,-155,-170)),4,2,4⟩
/-- Rotation entry 1012 in the three-prime certificates modulo 17. -/
def o17x1012 : Panels.Entry := ⟨((155,-194,58),(-170,-85,170),(-110,-142,-181)),4,5,7⟩
/-- Rotation entry 1013 in the three-prime certificates modulo 17. -/
def o17x1013 : Panels.Entry := ⟨((-37,-250,34),(-190,5,-170),(166,-50,-187)),2,2,4⟩
/-- Rotation entry 1014 in the three-prime certificates modulo 17. -/
def o17x1014 : Panels.Entry := ⟨((225,0,120),(-96,-153,180),(-72,204,135)),0,1,2⟩
/-- Rotation entry 1015 in the three-prime certificates modulo 17. -/
def o17x1015 : Panels.Entry := ⟨((153,204,0),(180,-135,-120),(96,-72,225)),0,1,6⟩
/-- Rotation entry 1016 in the three-prime certificates modulo 17. -/
def o17x1016 : Panels.Entry := ⟨((245,-10,-70),(-34,-238,-85),(-62,91,-230)),1,4,12⟩
/-- Rotation entry 1017 in the three-prime certificates modulo 17. -/
def o17x1017 : Panels.Entry := ⟨((5,190,170),(230,70,-85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 1018 in the three-prime certificates modulo 17. -/
def o17x1018 : Panels.Entry := ⟨((155,-190,70),(14,98,235),(202,139,-70)),2,4,15⟩
/-- Rotation entry 1019 in the three-prime certificates modulo 17. -/
def o17x1019 : Panels.Entry := ⟨((225,-72,-96),(120,135,180),(0,-204,153)),0,5,13⟩
/-- Rotation entry 1020 in the three-prime certificates modulo 17. -/
def o17x1020 : Panels.Entry := ⟨((85,-70,230),(170,190,-5),(170,-155,-110)),4,0,18⟩
/-- Rotation entry 1021 in the three-prime certificates modulo 17. -/
def o17x1021 : Panels.Entry := ⟨((225,-120,0),(96,180,153),(-72,-135,204)),0,2,4⟩
/-- Rotation entry 1022 in the three-prime certificates modulo 17. -/
def o17x1022 : Panels.Entry := ⟨((-203,-50,146),(-10,245,70),(154,-50,197)),2,2,11⟩
/-- Rotation entry 1023 in the three-prime certificates modulo 17. -/
def o17x1023 : Panels.Entry := ⟨((-85,-170,170),(-70,190,155),(230,-5,110)),3,0,16⟩
/-- Rotation entry 1024 in the three-prime certificates modulo 17. -/
def o17x1024 : Panels.Entry := ⟨((135,72,-204),(-180,-96,-153),(120,-225,0)),0,5,1⟩
/-- Rotation entry 1025 in the three-prime certificates modulo 17. -/
def o17x1025 : Panels.Entry := ⟨((-139,-202,70),(-98,-14,-235),(190,-155,-70)),2,1,8⟩
/-- Rotation entry 1026 in the three-prime certificates modulo 17. -/
def o17x1026 : Panels.Entry := ⟨((203,-10,154),(-146,70,197),(-50,-245,50)),2,2,10⟩
/-- Rotation entry 1027 in the three-prime certificates modulo 17. -/
def o17x1027 : Panels.Entry := ⟨((203,-50,146),(10,245,70),(-154,-50,197)),3,3,14⟩
/-- Rotation entry 1028 in the three-prime certificates modulo 17. -/
def o17x1028 : Panels.Entry := ⟨((-5,-190,170),(-226,82,85),(-118,-149,-170)),4,1,4⟩
/-- Rotation entry 1029 in the three-prime certificates modulo 17. -/
def o17x1029 : Panels.Entry := ⟨((-5,-110,230),(-190,155,70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 1030 in the three-prime certificates modulo 17. -/
def o17x1030 : Panels.Entry := ⟨((85,-170,170),(70,190,155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 1031 in the three-prime certificates modulo 17. -/
def o17x1031 : Panels.Entry := ⟨((-5,-250,50),(190,-37,-166),(170,34,187)),4,5,14⟩
/-- Rotation entry 1032 in the three-prime certificates modulo 17. -/
def o17x1032 : Panels.Entry := ⟨((15,-180,-180),(-252,15,-36),(-36,-180,177)),0,2,8⟩
/-- Rotation entry 1033 in the three-prime certificates modulo 17. -/
def o17x1033 : Panels.Entry := ⟨((155,190,70),(-190,106,133),(70,-133,206)),4,5,9⟩
/-- Rotation entry 1034 in the three-prime certificates modulo 17. -/
def o17x1034 : Panels.Entry := ⟨((235,70,70),(70,10,-245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 1035 in the three-prime certificates modulo 17. -/
def o17x1035 : Panels.Entry := ⟨((5,-50,250),(50,-245,-50),(250,50,5)),4,0,16⟩
/-- Rotation entry 1036 in the three-prime certificates modulo 17. -/
def o17x1036 : Panels.Entry := ⟨((43,110,226),(26,-230,107),(250,5,-50)),3,3,13⟩
/-- Rotation entry 1037 in the three-prime certificates modulo 17. -/
def o17x1037 : Panels.Entry := ⟨((-135,-72,204),(-180,-96,-153),(120,-225,0)),0,5,1⟩
/-- Rotation entry 1038 in the three-prime certificates modulo 17. -/
def o17x1038 : Panels.Entry := ⟨((245,-70,10),(-62,-230,-91),(-34,-85,238)),2,2,16⟩
/-- Rotation entry 1039 in the three-prime certificates modulo 17. -/
def o17x1039 : Panels.Entry := ⟨((37,-190,166),(-34,-170,-187),(-250,-5,50)),3,2,13⟩
/-- Rotation entry 1040 in the three-prime certificates modulo 17. -/
def o17x1040 : Panels.Entry := ⟨((-187,-34,-170),(34,238,-85),(-170,85,170)),2,4,0⟩
/-- Rotation entry 1041 in the three-prime certificates modulo 17. -/
def o17x1041 : Panels.Entry := ⟨((-187,-170,-34),(34,-85,238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 1042 in the three-prime certificates modulo 17. -/
def o17x1042 : Panels.Entry := ⟨((-85,170,170),(230,5,110),(-70,-190,155)),1,0,10⟩
/-- Rotation entry 1043 in the three-prime certificates modulo 17. -/
def o17x1043 : Panels.Entry := ⟨((-85,170,170),(230,110,5),(-70,155,-190)),1,0,13⟩
/-- Rotation entry 1044 in the three-prime certificates modulo 17. -/
def o17x1044 : Panels.Entry := ⟨((-155,70,190),(170,-85,170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 1045 in the three-prime certificates modulo 17. -/
def o17x1045 : Panels.Entry := ⟨((-155,190,70),(170,170,-85),(-110,-5,-230)),1,0,16⟩
/-- Rotation entry 1046 in the three-prime certificates modulo 17. -/
def o17x1046 : Panels.Entry := ⟨((-155,110,170),(190,5,170),(70,230,-85)),4,0,1⟩
/-- Rotation entry 1047 in the three-prime certificates modulo 17. -/
def o17x1047 : Panels.Entry := ⟨((-155,170,110),(190,170,5),(70,-85,230)),4,0,2⟩
/-- Rotation entry 1048 in the three-prime certificates modulo 17. -/
def o17x1048 : Panels.Entry := ⟨((-135,-180,120),(-72,-96,-225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 1049 in the three-prime certificates modulo 17. -/
def o17x1049 : Panels.Entry := ⟨((-135,120,-180),(-72,-225,-96),(-204,0,153)),0,2,12⟩
/-- Rotation entry 1050 in the three-prime certificates modulo 17. -/
def o17x1050 : Panels.Entry := ⟨((-225,-120,0),(72,-135,204),(-96,180,153)),0,3,1⟩
/-- Rotation entry 1051 in the three-prime certificates modulo 17. -/
def o17x1051 : Panels.Entry := ⟨((-135,-120,180),(204,0,153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 1052 in the three-prime certificates modulo 17. -/
def o17x1052 : Panels.Entry := ⟨((-225,0,-120),(72,204,-135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 1053 in the three-prime certificates modulo 17. -/
def o17x1053 : Panels.Entry := ⟨((-135,180,-120),(204,153,0),(-72,96,225)),0,4,10⟩
/-- Rotation entry 1054 in the three-prime certificates modulo 17. -/
def o17x1054 : Panels.Entry := ⟨((-225,-96,72),(0,-153,-204),(-120,180,-135)),0,5,16⟩
/-- Rotation entry 1055 in the three-prime certificates modulo 17. -/
def o17x1055 : Panels.Entry := ⟨((-135,216,12),(180,120,-135),(120,63,216)),0,6,5⟩
/-- Rotation entry 1056 in the three-prime certificates modulo 17. -/
def o17x1056 : Panels.Entry := ⟨((-225,72,-96),(0,-204,-153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 1057 in the three-prime certificates modulo 17. -/
def o17x1057 : Panels.Entry := ⟨((-91,62,230),(238,34,85),(-10,245,-70)),1,1,12⟩
/-- Rotation entry 1058 in the three-prime certificates modulo 17. -/
def o17x1058 : Panels.Entry := ⟨((-91,230,62),(238,85,34),(-10,-70,245)),1,2,15⟩
/-- Rotation entry 1059 in the three-prime certificates modulo 17. -/
def o17x1059 : Panels.Entry := ⟨((-235,-70,70),(98,-190,139),(-14,-155,-202)),2,2,7⟩
/-- Rotation entry 1060 in the three-prime certificates modulo 17. -/
def o17x1060 : Panels.Entry := ⟨((-139,-70,202),(98,-235,-14),(-190,-70,-155)),2,3,5⟩
/-- Rotation entry 1061 in the three-prime certificates modulo 17. -/
def o17x1061 : Panels.Entry := ⟨((-187,50,166),(170,5,190),(-34,-250,37)),2,3,18⟩
/-- Rotation entry 1062 in the three-prime certificates modulo 17. -/
def o17x1062 : Panels.Entry := ⟨((-245,34,62),(-10,-238,91),(-70,-85,-230)),2,5,2⟩
/-- Rotation entry 1063 in the three-prime certificates modulo 17. -/
def o17x1063 : Panels.Entry := ⟨((-155,58,194),(110,-181,142),(-170,-170,-85)),2,5,8⟩
/-- Rotation entry 1064 in the three-prime certificates modulo 17. -/
def o17x1064 : Panels.Entry := ⟨((-245,-50,50),(70,-197,146),(-10,-154,-203)),2,6,6⟩
/-- Rotation entry 1065 in the three-prime certificates modulo 17. -/
def o17x1065 : Panels.Entry := ⟨((-235,70,-70),(98,139,-190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 1066 in the three-prime certificates modulo 17. -/
def o17x1066 : Panels.Entry := ⟨((-139,202,-70),(98,-14,-235),(-190,-155,-70)),3,4,5⟩
/-- Rotation entry 1067 in the three-prime certificates modulo 17. -/
def o17x1067 : Panels.Entry := ⟨((-187,166,50),(170,190,5),(-34,37,-250)),3,4,17⟩
/-- Rotation entry 1068 in the three-prime certificates modulo 17. -/
def o17x1068 : Panels.Entry := ⟨((-245,50,-50),(70,146,-197),(-10,-203,-154)),3,5,7⟩
/-- Rotation entry 1069 in the three-prime certificates modulo 17. -/
def o17x1069 : Panels.Entry := ⟨((-245,62,34),(-10,91,-238),(-70,-230,-85)),3,6,1⟩
/-- Rotation entry 1070 in the three-prime certificates modulo 17. -/
def o17x1070 : Panels.Entry := ⟨((-155,194,58),(110,142,-181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 1071 in the three-prime certificates modulo 17. -/
def o17x1071 : Panels.Entry := ⟨((-187,34,-170),(-50,-250,5),(-166,37,190)),4,1,8⟩
/-- Rotation entry 1072 in the three-prime certificates modulo 17. -/
def o17x1072 : Panels.Entry := ⟨((-187,-170,34),(-50,5,-250),(-166,190,37)),4,2,8⟩
/-- Rotation entry 1073 in the three-prime certificates modulo 17. -/
def o17x1073 : Panels.Entry := ⟨((-91,10,238),(62,-245,34),(-230,-70,-85)),4,3,4⟩
/-- Rotation entry 1074 in the three-prime certificates modulo 17. -/
def o17x1074 : Panels.Entry := ⟨((-107,230,26),(226,110,-43),(-50,5,-250)),4,3,8⟩
/-- Rotation entry 1075 in the three-prime certificates modulo 17. -/
def o17x1075 : Panels.Entry := ⟨((-91,238,10),(62,34,-245),(-230,-85,-70)),4,4,3⟩
/-- Rotation entry 1076 in the three-prime certificates modulo 17. -/
def o17x1076 : Panels.Entry := ⟨((-107,26,230),(226,-43,110),(-50,-250,5)),4,4,8⟩
/-- Rotation entry 1077 in the three-prime certificates modulo 17. -/
def o17x1077 : Panels.Entry := ⟨((-85,170,170),(-34,-187,170),(238,34,85)),1,1,0⟩
/-- Rotation entry 1078 in the three-prime certificates modulo 17. -/
def o17x1078 : Panels.Entry := ⟨((-85,170,170),(-34,170,-187),(238,85,34)),1,2,0⟩
/-- Rotation entry 1079 in the three-prime certificates modulo 17. -/
def o17x1079 : Panels.Entry := ⟨((-85,-34,238),(-170,-170,-85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 1080 in the three-prime certificates modulo 17. -/
def o17x1080 : Panels.Entry := ⟨((-85,238,-34),(-170,-85,-170),(-170,-34,187)),3,6,0⟩
/-- Rotation entry 1081 in the three-prime certificates modulo 17. -/
def o17x1081 : Panels.Entry := ⟨((-225,0,120),(120,0,225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 1082 in the three-prime certificates modulo 17. -/
def o17x1082 : Panels.Entry := ⟨((-225,120,0),(120,225,0),(0,0,-255)),0,0,4⟩
/-- Rotation entry 1083 in the three-prime certificates modulo 17. -/
def o17x1083 : Panels.Entry := ⟨((15,180,180),(180,-135,120),(-180,-120,135)),0,0,5⟩
/-- Rotation entry 1084 in the three-prime certificates modulo 17. -/
def o17x1084 : Panels.Entry := ⟨((-135,180,120),(120,180,-135),(180,15,180)),0,0,9⟩
/-- Rotation entry 1085 in the three-prime certificates modulo 17. -/
def o17x1085 : Panels.Entry := ⟨((-135,120,180),(120,-135,180),(180,180,15)),0,0,11⟩
/-- Rotation entry 1086 in the three-prime certificates modulo 17. -/
def o17x1086 : Panels.Entry := ⟨((-245,10,70),(10,-245,70),(70,70,235)),1,0,12⟩
/-- Rotation entry 1087 in the three-prime certificates modulo 17. -/
def o17x1087 : Panels.Entry := ⟨((-245,70,10),(10,70,-245),(70,235,70)),1,0,15⟩
/-- Rotation entry 1088 in the three-prime certificates modulo 17. -/
def o17x1088 : Panels.Entry := ⟨((-5,190,170),(110,155,-170),(230,-70,85)),2,0,1⟩
/-- Rotation entry 1089 in the three-prime certificates modulo 17. -/
def o17x1089 : Panels.Entry := ⟨((-5,250,50),(250,-5,50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 1090 in the three-prime certificates modulo 17. -/
def o17x1090 : Panels.Entry := ⟨((85,70,230),(170,155,-110),(-170,190,5)),2,0,17⟩
/-- Rotation entry 1091 in the three-prime certificates modulo 17. -/
def o17x1091 : Panels.Entry := ⟨((-5,170,190),(110,-170,155),(230,85,-70)),3,0,2⟩
/-- Rotation entry 1092 in the three-prime certificates modulo 17. -/
def o17x1092 : Panels.Entry := ⟨((-5,50,250),(250,50,-5),(-50,245,-50)),3,0,15⟩
/-- Rotation entry 1093 in the three-prime certificates modulo 17. -/
def o17x1093 : Panels.Entry := ⟨((85,230,70),(170,-110,155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 1094 in the three-prime certificates modulo 17. -/
def o17x1094 : Panels.Entry := ⟨((5,250,-50),(50,-50,-245),(-250,-5,-50)),4,0,14⟩
/-- Rotation entry 1095 in the three-prime certificates modulo 17. -/
def o17x1095 : Panels.Entry := ⟨((5,-50,250),(50,-245,-50),(-250,-50,-5)),4,0,16⟩
/-- Rotation entry 1096 in the three-prime certificates modulo 17. -/
def o17x1096 : Panels.Entry := ⟨((-153,-204,0),(96,-72,225),(-180,135,120)),0,1,6⟩
/-- Rotation entry 1097 in the three-prime certificates modulo 17. -/
def o17x1097 : Panels.Entry := ⟨((-63,216,-120),(120,135,180),(-216,12,135)),0,1,13⟩
/-- Rotation entry 1098 in the three-prime certificates modulo 17. -/
def o17x1098 : Panels.Entry := ⟨((-153,0,-204),(96,225,-72),(-180,120,135)),0,2,7⟩
/-- Rotation entry 1099 in the three-prime certificates modulo 17. -/
def o17x1099 : Panels.Entry := ⟨((-63,-120,216),(120,180,135),(-216,135,12)),0,2,10⟩
/-- Rotation entry 1100 in the three-prime certificates modulo 17. -/
def o17x1100 : Panels.Entry := ⟨((-135,216,-12),(-180,-120,-135),(-120,-63,216)),0,5,6⟩
/-- Rotation entry 1101 in the three-prime certificates modulo 17. -/
def o17x1101 : Panels.Entry := ⟨((15,252,36),(-180,36,-177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 1102 in the three-prime certificates modulo 17. -/
def o17x1102 : Panels.Entry := ⟨((-135,-12,216),(-180,-135,-120),(-120,216,-63)),0,6,7⟩
/-- Rotation entry 1103 in the three-prime certificates modulo 17. -/
def o17x1103 : Panels.Entry := ⟨((15,36,252),(-180,-177,36),(-180,180,-15)),0,6,13⟩
/-- Rotation entry 1104 in the three-prime certificates modulo 17. -/
def o17x1104 : Panels.Entry := ⟨((-85,230,70),(34,85,-238),(238,70,59)),2,2,18⟩
/-- Rotation entry 1105 in the three-prime certificates modulo 17. -/
def o17x1105 : Panels.Entry := ⟨((-85,70,230),(34,-238,85),(238,59,70)),3,1,17⟩
/-- Rotation entry 1106 in the three-prime certificates modulo 17. -/
def o17x1106 : Panels.Entry := ⟨((-203,146,50),(-154,-197,-50),(-10,70,-245)),4,1,10⟩
/-- Rotation entry 1107 in the three-prime certificates modulo 17. -/
def o17x1107 : Panels.Entry := ⟨((-203,50,146),(-154,-50,-197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 1108 in the three-prime certificates modulo 17. -/
def o17x1108 : Panels.Entry := ⟨((-255,0,0),(0,-204,153),(0,-153,-204)),0,5,0⟩
/-- Rotation entry 1109 in the three-prime certificates modulo 17. -/
def o17x1109 : Panels.Entry := ⟨((-255,0,0),(0,153,-204),(0,-204,-153)),0,6,0⟩
/-- Rotation entry 1110 in the three-prime certificates modulo 17. -/
def o17x1110 : Panels.Entry := ⟨((-187,170,34),(-170,-170,-85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 1111 in the three-prime certificates modulo 17. -/
def o17x1111 : Panels.Entry := ⟨((-153,-180,-96),(0,120,-225),(-204,135,72)),0,3,17⟩
/-- Rotation entry 1112 in the three-prime certificates modulo 17. -/
def o17x1112 : Panels.Entry := ⟨((-153,180,-96),(204,135,-72),(0,-120,-225)),0,3,18⟩
/-- Rotation entry 1113 in the three-prime certificates modulo 17. -/
def o17x1113 : Panels.Entry := ⟨((-153,-96,180),(204,-72,135),(0,-225,-120)),0,4,17⟩
/-- Rotation entry 1114 in the three-prime certificates modulo 17. -/
def o17x1114 : Panels.Entry := ⟨((-153,-96,-180),(0,-225,120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 1115 in the three-prime certificates modulo 17. -/
def o17x1115 : Panels.Entry := ⟨((-235,-70,-70),(98,-190,-139),(14,155,-202)),1,3,8⟩
/-- Rotation entry 1116 in the three-prime certificates modulo 17. -/
def o17x1116 : Panels.Entry := ⟨((-235,-70,-70),(98,-139,-190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 1117 in the three-prime certificates modulo 17. -/
def o17x1117 : Panels.Entry := ⟨((-197,154,50),(-70,-10,-245),(146,203,-50)),2,1,7⟩
/-- Rotation entry 1118 in the three-prime certificates modulo 17. -/
def o17x1118 : Panels.Entry := ⟨((-187,170,34),(-50,-5,-250),(166,190,-37)),2,2,6⟩
/-- Rotation entry 1119 in the three-prime certificates modulo 17. -/
def o17x1119 : Panels.Entry := ⟨((-187,34,170),(-50,-250,-5),(166,-37,190)),3,1,7⟩
/-- Rotation entry 1120 in the three-prime certificates modulo 17. -/
def o17x1120 : Panels.Entry := ⟨((-197,50,154),(-70,-245,-10),(146,-50,203)),3,2,6⟩
/-- Rotation entry 1121 in the three-prime certificates modulo 17. -/
def o17x1121 : Panels.Entry := ⟨((-85,-230,70),(34,62,245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 1122 in the three-prime certificates modulo 17. -/
def o17x1122 : Panels.Entry := ⟨((-85,70,-230),(34,245,62),(-238,10,91)),4,2,18⟩
/-- Rotation entry 1123 in the three-prime certificates modulo 17. -/
def o17x1123 : Panels.Entry := ⟨((-5,190,-170),(110,155,170),(-230,70,85)),1,0,1⟩
/-- Rotation entry 1124 in the three-prime certificates modulo 17. -/
def o17x1124 : Panels.Entry := ⟨((-5,-170,190),(110,170,155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 1125 in the three-prime certificates modulo 17. -/
def o17x1125 : Panels.Entry := ⟨((-155,-170,110),(-194,85,-142),(-58,170,181)),2,2,2⟩
/-- Rotation entry 1126 in the three-prime certificates modulo 17. -/
def o17x1126 : Panels.Entry := ⟨((-155,110,-170),(-194,-142,85),(-58,181,170)),3,1,1⟩
/-- Rotation entry 1127 in the three-prime certificates modulo 17. -/
def o17x1127 : Panels.Entry := ⟨((-177,-36,-180),(180,15,-180),(36,-252,15)),0,1,10⟩
/-- Rotation entry 1128 in the three-prime certificates modulo 17. -/
def o17x1128 : Panels.Entry := ⟨((-177,-180,-36),(180,-180,15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 1129 in the three-prime certificates modulo 17. -/
def o17x1129 : Panels.Entry := ⟨((-139,-202,-70),(-98,-14,235),(-190,155,-70)),1,1,7⟩
/-- Rotation entry 1130 in the three-prime certificates modulo 17. -/
def o17x1130 : Panels.Entry := ⟨((-139,-70,-202),(-98,235,-14),(-190,-70,155)),1,2,6⟩
/-- Rotation entry 1131 in the three-prime certificates modulo 17. -/
def o17x1131 : Panels.Entry := ⟨((-85,-70,-230),(-34,245,-62),(-238,-10,91)),2,2,17⟩
/-- Rotation entry 1132 in the three-prime certificates modulo 17. -/
def o17x1132 : Panels.Entry := ⟨((-85,-230,-70),(-34,-62,245),(-238,91,-10)),3,1,18⟩
/-- Rotation entry 1133 in the three-prime certificates modulo 17. -/
def o17x1133 : Panels.Entry := ⟨((-85,170,-170),(238,34,-85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 1134 in the three-prime certificates modulo 17. -/
def o17x1134 : Panels.Entry := ⟨((-85,-170,170),(238,-85,34),(-34,-170,-187)),3,2,0⟩
/-- Rotation entry 1135 in the three-prime certificates modulo 17. -/
def o17x1135 : Panels.Entry := ⟨((-235,70,70),(-70,-245,10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 1136 in the three-prime certificates modulo 17. -/
def o17x1136 : Panels.Entry := ⟨((-133,70,-206),(190,155,-70),(106,-190,-133)),4,3,6⟩
/-- Rotation entry 1137 in the three-prime certificates modulo 17. -/
def o17x1137 : Panels.Entry := ⟨((15,180,180),(180,120,-135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 1138 in the three-prime certificates modulo 17. -/
def o17x1138 : Panels.Entry := ⟨((-187,50,-166),(-34,-250,-37),(170,5,-190)),1,2,17⟩
/-- Rotation entry 1139 in the three-prime certificates modulo 17. -/
def o17x1139 : Panels.Entry := ⟨((-187,-166,50),(-34,-37,-250),(170,-190,5)),1,1,18⟩
/-- Rotation entry 1140 in the three-prime certificates modulo 17. -/
def o17x1140 : Panels.Entry := ⟨((-187,34,170),(-170,-85,-170),(-34,238,-85)),3,1,0⟩
/-- Rotation entry 1141 in the three-prime certificates modulo 17. -/
def o17x1141 : Panels.Entry := ⟨((-231,-108,0),(0,0,255),(-108,231,0)),0,1,4⟩
/-- Rotation entry 1142 in the three-prime certificates modulo 17. -/
def o17x1142 : Panels.Entry := ⟨((-135,12,-216),(120,216,-63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 1143 in the three-prime certificates modulo 17. -/
def o17x1143 : Panels.Entry := ⟨((-255,0,0),(0,120,225),(0,225,-120)),0,0,18⟩
/-- Rotation entry 1144 in the three-prime certificates modulo 17. -/
def o17x1144 : Panels.Entry := ⟨((-231,0,-108),(0,255,0),(-108,0,231)),0,2,3⟩
/-- Rotation entry 1145 in the three-prime certificates modulo 17. -/
def o17x1145 : Panels.Entry := ⟨((-63,-120,216),(216,-135,-12),(-120,-180,-135)),0,2,10⟩
/-- Rotation entry 1146 in the three-prime certificates modulo 17. -/
def o17x1146 : Panels.Entry := ⟨((-135,-216,12),(120,-63,216),(-180,120,135)),0,5,7⟩
/-- Rotation entry 1147 in the three-prime certificates modulo 17. -/
def o17x1147 : Panels.Entry := ⟨((-255,0,0),(0,225,120),(0,-120,225)),0,0,17⟩
/-- Rotation entry 1148 in the three-prime certificates modulo 17. -/
def o17x1148 : Panels.Entry := ⟨((-5,-230,-110),(190,70,-155),(-170,85,-170)),1,0,6⟩
/-- Rotation entry 1149 in the three-prime certificates modulo 17. -/
def o17x1149 : Panels.Entry := ⟨((-5,-110,-230),(190,-155,70),(-170,-170,85)),1,0,7⟩
/-- Rotation entry 1150 in the three-prime certificates modulo 17. -/
def o17x1150 : Panels.Entry := ⟨((5,-110,-230),(170,-170,85),(-190,-155,70)),4,0,6⟩
/-- Rotation entry 1151 in the three-prime certificates modulo 17. -/
def o17x1151 : Panels.Entry := ⟨((5,-230,-110),(170,85,-170),(-190,70,-155)),4,0,7⟩
/-- Rotation entry 1152 in the three-prime certificates modulo 17. -/
def o17x1152 : Panels.Entry := ⟨((-177,-36,180),(-36,252,15),(-180,-15,-180)),0,1,9⟩
/-- Rotation entry 1153 in the three-prime certificates modulo 17. -/
def o17x1153 : Panels.Entry := ⟨((-177,180,-36),(-36,15,252),(-180,-180,-15)),0,2,11⟩
/-- Rotation entry 1154 in the three-prime certificates modulo 17. -/
def o17x1154 : Panels.Entry := ⟨((-43,26,-250),(226,-107,-50),(-110,-230,-5)),1,1,14⟩
/-- Rotation entry 1155 in the three-prime certificates modulo 17. -/
def o17x1155 : Panels.Entry := ⟨((-43,-250,26),(226,-50,-107),(-110,-5,-230)),1,2,16⟩
/-- Rotation entry 1156 in the three-prime certificates modulo 17. -/
def o17x1156 : Panels.Entry := ⟨((-235,98,14),(70,190,-155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 1157 in the three-prime certificates modulo 17. -/
def o17x1157 : Panels.Entry := ⟨((-235,14,98),(70,-155,190),(-70,-202,-139)),1,6,13⟩
/-- Rotation entry 1158 in the three-prime certificates modulo 17. -/
def o17x1158 : Panels.Entry := ⟨((-107,-50,-226),(230,5,-110),(-26,250,-43)),2,2,9⟩
/-- Rotation entry 1159 in the three-prime certificates modulo 17. -/
def o17x1159 : Panels.Entry := ⟨((-197,70,146),(50,245,-50),(-154,-10,-203)),2,3,10⟩
/-- Rotation entry 1160 in the three-prime certificates modulo 17. -/
def o17x1160 : Panels.Entry := ⟨((-245,34,62),(70,85,230),(10,238,-91)),2,5,2⟩
/-- Rotation entry 1161 in the three-prime certificates modulo 17. -/
def o17x1161 : Panels.Entry := ⟨((-245,70,-10),(50,197,154),(-50,-146,203)),2,6,16⟩
/-- Rotation entry 1162 in the three-prime certificates modulo 17. -/
def o17x1162 : Panels.Entry := ⟨((-107,-226,-50),(230,-110,5),(-26,-43,250)),3,1,11⟩
/-- Rotation entry 1163 in the three-prime certificates modulo 17. -/
def o17x1163 : Panels.Entry := ⟨((-197,146,70),(50,-50,245),(-154,-203,-10)),3,4,13⟩
/-- Rotation entry 1164 in the three-prime certificates modulo 17. -/
def o17x1164 : Panels.Entry := ⟨((-245,-10,70),(50,154,197),(-50,203,-146)),3,5,14⟩
/-- Rotation entry 1165 in the three-prime certificates modulo 17. -/
def o17x1165 : Panels.Entry := ⟨((-245,62,34),(70,230,85),(10,-91,238)),3,6,1⟩
/-- Rotation entry 1166 in the three-prime certificates modulo 17. -/
def o17x1166 : Panels.Entry := ⟨((-85,-170,-170),(82,-190,149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 1167 in the three-prime certificates modulo 17. -/
def o17x1167 : Panels.Entry := ⟨((-85,-170,-170),(82,149,-190),(-226,118,-5)),4,4,15⟩
/-- Rotation entry 1168 in the three-prime certificates modulo 17. -/
def o17x1168 : Panels.Entry := ⟨((-85,-238,34),(170,-34,187),(-170,85,170)),2,6,0⟩
/-- Rotation entry 1169 in the three-prime certificates modulo 17. -/
def o17x1169 : Panels.Entry := ⟨((-85,34,-238),(170,187,-34),(-170,170,85)),3,5,0⟩
/-- Rotation entry 1170 in the three-prime certificates modulo 17. -/
def o17x1170 : Panels.Entry := ⟨((-85,170,-170),(70,190,155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 1171 in the three-prime certificates modulo 17. -/
def o17x1171 : Panels.Entry := ⟨((-155,190,-70),(-110,-5,230),(-170,-170,-85)),2,0,15⟩
/-- Rotation entry 1172 in the three-prime certificates modulo 17. -/
def o17x1172 : Panels.Entry := ⟨((-85,-170,170),(70,155,190),(-230,110,-5)),3,0,11⟩
/-- Rotation entry 1173 in the three-prime certificates modulo 17. -/
def o17x1173 : Panels.Entry := ⟨((-155,-70,190),(-110,230,-5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 1174 in the three-prime certificates modulo 17. -/
def o17x1174 : Panels.Entry := ⟨((-225,-72,-96),(0,204,-153),(120,-135,-180)),0,5,12⟩
/-- Rotation entry 1175 in the three-prime certificates modulo 17. -/
def o17x1175 : Panels.Entry := ⟨((-225,-96,-72),(0,-153,204),(120,-180,-135)),0,6,15⟩
/-- Rotation entry 1176 in the three-prime certificates modulo 17. -/
def o17x1176 : Panels.Entry := ⟨((-91,-238,-10),(230,-85,-70),(62,-34,245)),1,1,2⟩
/-- Rotation entry 1177 in the three-prime certificates modulo 17. -/
def o17x1177 : Panels.Entry := ⟨((-91,-10,-238),(230,-70,-85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 1178 in the three-prime certificates modulo 17. -/
def o17x1178 : Panels.Entry := ⟨((-245,70,-10),(-34,-85,238),(62,230,91)),2,2,16⟩
/-- Rotation entry 1179 in the three-prime certificates modulo 17. -/
def o17x1179 : Panels.Entry := ⟨((5,-190,-170),(-50,166,-187),(-250,-37,34)),2,5,1⟩
/-- Rotation entry 1180 in the three-prime certificates modulo 17. -/
def o17x1180 : Panels.Entry := ⟨((-245,-10,70),(-34,238,-85),(62,91,230)),3,1,14⟩
/-- Rotation entry 1181 in the three-prime certificates modulo 17. -/
def o17x1181 : Panels.Entry := ⟨((5,-170,-190),(-50,-187,166),(-250,34,-37)),3,6,2⟩
/-- Rotation entry 1182 in the three-prime certificates modulo 17. -/
def o17x1182 : Panels.Entry := ⟨((-139,98,-190),(70,235,70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 1183 in the three-prime certificates modulo 17. -/
def o17x1183 : Panels.Entry := ⟨((-139,-190,98),(70,70,235),(202,-155,-14)),1,2,12⟩
/-- Rotation entry 1184 in the three-prime certificates modulo 17. -/
def o17x1184 : Panels.Entry := ⟨((-5,110,-230),(50,226,107),(-250,43,26)),3,6,5⟩
/-- Rotation entry 1185 in the three-prime certificates modulo 17. -/
def o17x1185 : Panels.Entry := ⟨((-5,-230,110),(50,107,226),(-250,26,43)),2,5,5⟩
/-- Rotation entry 1186 in the three-prime certificates modulo 17. -/
def o17x1186 : Panels.Entry := ⟨((-153,-204,0),(-204,153,0),(0,0,255)),0,1,0⟩
/-- Rotation entry 1187 in the three-prime certificates modulo 17. -/
def o17x1187 : Panels.Entry := ⟨((-153,0,-204),(-204,0,153),(0,255,0)),0,2,0⟩
/-- Rotation entry 1188 in the three-prime certificates modulo 17. -/
def o17x1188 : Panels.Entry := ⟨((-135,120,-180),(216,63,-120),(12,216,135)),0,1,12⟩
/-- Rotation entry 1189 in the three-prime certificates modulo 17. -/
def o17x1189 : Panels.Entry := ⟨((-135,-120,-180),(12,-216,135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 1190 in the three-prime certificates modulo 17. -/
def o17x1190 : Panels.Entry := ⟨((-229,110,-22),(110,230,5),(-22,5,254)),1,2,14⟩
/-- Rotation entry 1191 in the three-prime certificates modulo 17. -/
def o17x1191 : Panels.Entry := ⟨((-133,-206,-70),(-190,70,155),(-106,133,-190)),3,4,8⟩
/-- Rotation entry 1192 in the three-prime certificates modulo 17. -/
def o17x1192 : Panels.Entry := ⟨((-43,-26,-250),(-110,230,-5),(-226,-107,50)),3,4,12⟩
/-- Rotation entry 1193 in the three-prime certificates modulo 17. -/
def o17x1193 : Panels.Entry := ⟨((-5,-22,-254),(230,-110,5),(110,229,-22)),3,6,11⟩
/-- Rotation entry 1194 in the three-prime certificates modulo 17. -/
def o17x1194 : Panels.Entry := ⟨((-155,-202,-14),(70,-70,235),(190,-139,-98)),3,6,14⟩
/-- Rotation entry 1195 in the three-prime certificates modulo 17. -/
def o17x1195 : Panels.Entry := ⟨((5,170,-190),(226,85,82),(-118,170,149)),1,3,2⟩
/-- Rotation entry 1196 in the three-prime certificates modulo 17. -/
def o17x1196 : Panels.Entry := ⟨((91,-230,-62),(-10,-70,245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 1197 in the three-prime certificates modulo 17. -/
def o17x1197 : Panels.Entry := ⟨((85,170,-170),(238,-85,34),(-34,-170,-187)),3,2,0⟩
/-- Rotation entry 1198 in the three-prime certificates modulo 17. -/
def o17x1198 : Panels.Entry := ⟨((-135,-180,120),(216,-120,63),(12,135,216)),0,2,15⟩
/-- Rotation entry 1199 in the three-prime certificates modulo 17. -/
def o17x1199 : Panels.Entry := ⟨((-135,-180,-120),(12,135,-216),(216,-120,-63)),0,3,16⟩
/-- Rotation entry 1200 in the three-prime certificates modulo 17. -/
def o17x1200 : Panels.Entry := ⟨((-229,-22,110),(110,5,230),(-22,254,5)),1,1,16⟩
/-- Rotation entry 1201 in the three-prime certificates modulo 17. -/
def o17x1201 : Panels.Entry := ⟨((-133,-70,-206),(-190,155,70),(-106,-190,133)),2,3,8⟩
/-- Rotation entry 1202 in the three-prime certificates modulo 17. -/
def o17x1202 : Panels.Entry := ⟨((-43,-250,-26),(-110,-5,230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 1203 in the three-prime certificates modulo 17. -/
def o17x1203 : Panels.Entry := ⟨((-5,-254,-22),(230,5,-110),(110,-22,229)),2,5,9⟩
/-- Rotation entry 1204 in the three-prime certificates modulo 17. -/
def o17x1204 : Panels.Entry := ⟨((-155,-14,-202),(70,235,-70),(190,-98,-139)),2,5,16⟩
/-- Rotation entry 1205 in the three-prime certificates modulo 17. -/
def o17x1205 : Panels.Entry := ⟨((5,-190,170),(226,82,85),(-118,149,170)),1,4,1⟩
/-- Rotation entry 1206 in the three-prime certificates modulo 17. -/
def o17x1206 : Panels.Entry := ⟨((91,-62,-230),(-10,245,-70),(-238,-34,-85)),1,1,12⟩
/-- Rotation entry 1207 in the three-prime certificates modulo 17. -/
def o17x1207 : Panels.Entry := ⟨((85,-170,170),(238,34,-85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 1208 in the three-prime certificates modulo 17. -/
def o17x1208 : Panels.Entry := ⟨((-155,-170,-110),(70,85,-230),(-190,170,5)),1,0,3⟩
/-- Rotation entry 1209 in the three-prime certificates modulo 17. -/
def o17x1209 : Panels.Entry := ⟨((-155,-110,-170),(70,-230,85),(-190,5,170)),1,0,4⟩
/-- Rotation entry 1210 in the three-prime certificates modulo 17. -/
def o17x1210 : Panels.Entry := ⟨((-245,50,50),(50,-5,250),(50,250,-5)),4,0,8⟩
/-- Rotation entry 1211 in the three-prime certificates modulo 17. -/
def o17x1211 : Panels.Entry := ⟨((-85,70,-230),(170,-155,-110),(-170,-190,5)),4,0,18⟩
/-- Rotation entry 1212 in the three-prime certificates modulo 17. -/
def o17x1212 : Panels.Entry := ⟨((-63,-120,-216),(-120,-180,135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 1213 in the three-prime certificates modulo 17. -/
def o17x1213 : Panels.Entry := ⟨((-255,0,0),(0,-39,252),(0,-252,-39)),0,6,18⟩
/-- Rotation entry 1214 in the three-prime certificates modulo 17. -/
def o17x1214 : Panels.Entry := ⟨((-181,-142,110),(58,-194,-155),(-170,85,-170)),1,4,14⟩
/-- Rotation entry 1215 in the three-prime certificates modulo 17. -/
def o17x1215 : Panels.Entry := ⟨((-37,250,34),(166,50,-187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 1216 in the three-prime certificates modulo 17. -/
def o17x1216 : Panels.Entry := ⟨((-155,-70,-190),(202,-70,-139),(14,235,-98)),4,2,11⟩
/-- Rotation entry 1217 in the three-prime certificates modulo 17. -/
def o17x1217 : Panels.Entry := ⟨((-15,180,-180),(252,-15,-36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 1218 in the three-prime certificates modulo 17. -/
def o17x1218 : Panels.Entry := ⟨((-155,-14,202),(-70,-235,-70),(-190,98,-139)),1,6,15⟩
/-- Rotation entry 1219 in the three-prime certificates modulo 17. -/
def o17x1219 : Panels.Entry := ⟨((-187,110,-134),(34,-170,-187),(170,155,-110)),2,3,17⟩
/-- Rotation entry 1220 in the three-prime certificates modulo 17. -/
def o17x1220 : Panels.Entry := ⟨((-155,-110,170),(58,181,170),(-194,142,-85)),2,4,4⟩
/-- Rotation entry 1221 in the three-prime certificates modulo 17. -/
def o17x1221 : Panels.Entry := ⟨((-187,-34,-170),(-166,-37,190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 1222 in the three-prime certificates modulo 17. -/
def o17x1222 : Panels.Entry := ⟨((5,110,-230),(250,43,26),(-50,226,107)),2,6,8⟩
/-- Rotation entry 1223 in the three-prime certificates modulo 17. -/
def o17x1223 : Panels.Entry := ⟨((-245,50,-50),(-70,-197,146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 1224 in the three-prime certificates modulo 17. -/
def o17x1224 : Panels.Entry := ⟨((5,190,-170),(250,-37,-34),(50,166,187)),4,6,4⟩
/-- Rotation entry 1225 in the three-prime certificates modulo 17. -/
def o17x1225 : Panels.Entry := ⟨((-229,110,22),(-22,5,-254),(-110,-230,5)),2,3,13⟩
/-- Rotation entry 1226 in the three-prime certificates modulo 17. -/
def o17x1226 : Panels.Entry := ⟨((85,170,170),(-142,-110,181),(-194,155,-58)),4,3,15⟩
/-- Rotation entry 1227 in the three-prime certificates modulo 17. -/
def o17x1227 : Panels.Entry := ⟨((-197,-70,146),(-154,10,-203),(-50,245,50)),4,3,16⟩
/-- Rotation entry 1228 in the three-prime certificates modulo 17. -/
def o17x1228 : Panels.Entry := ⟨((-187,34,-170),(-170,-85,170),(34,-238,-85)),4,1,0⟩
/-- Rotation entry 1229 in the three-prime certificates modulo 17. -/
def o17x1229 : Panels.Entry := ⟨((85,-34,-238),(170,187,34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 1230 in the three-prime certificates modulo 17. -/
def o17x1230 : Panels.Entry := ⟨((15,180,-180),(252,-36,-15),(-36,-177,-180)),0,4,6⟩
/-- Rotation entry 1231 in the three-prime certificates modulo 17. -/
def o17x1231 : Panels.Entry := ⟨((-187,-34,170),(134,-187,110),(-110,-170,-155)),1,4,2⟩
/-- Rotation entry 1232 in the three-prime certificates modulo 17. -/
def o17x1232 : Panels.Entry := ⟨((-155,58,-194),(170,170,-85),(110,-181,-142)),1,6,7⟩
/-- Rotation entry 1233 in the three-prime certificates modulo 17. -/
def o17x1233 : Panels.Entry := ⟨((-59,70,-238),(238,85,-34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 1234 in the three-prime certificates modulo 17. -/
def o17x1234 : Panels.Entry := ⟨((-139,190,98),(-202,-155,14),(-70,70,-235)),3,2,14⟩
/-- Rotation entry 1235 in the three-prime certificates modulo 17. -/
def o17x1235 : Panels.Entry := ⟨((-149,-190,-82),(-118,-5,226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 1236 in the three-prime certificates modulo 17. -/
def o17x1236 : Panels.Entry := ⟨((-229,22,-110),(-110,5,230),(22,254,5)),4,4,9⟩
/-- Rotation entry 1237 in the three-prime certificates modulo 17. -/
def o17x1237 : Panels.Entry := ⟨((37,34,-250),(190,-170,5),(-166,-187,-50)),2,4,2⟩
/-- Rotation entry 1238 in the three-prime certificates modulo 17. -/
def o17x1238 : Panels.Entry := ⟨((-5,170,190),(-230,-85,70),(-110,170,-155)),3,0,2⟩
/-- Rotation entry 1239 in the three-prime certificates modulo 17. -/
def o17x1239 : Panels.Entry := ⟨((-153,0,204),(-180,-120,-135),(-96,225,-72)),0,3,6⟩
/-- Rotation entry 1240 in the three-prime certificates modulo 17. -/
def o17x1240 : Panels.Entry := ⟨((-85,230,-70),(-170,-5,190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 1241 in the three-prime certificates modulo 17. -/
def o17x1241 : Panels.Entry := ⟨((-225,0,-120),(-96,153,180),(72,204,-135)),0,4,2⟩
/-- Rotation entry 1242 in the three-prime certificates modulo 17. -/
def o17x1242 : Panels.Entry := ⟨((-225,120,0),(96,180,-153),(72,135,204)),0,3,4⟩
/-- Rotation entry 1243 in the three-prime certificates modulo 17. -/
def o17x1243 : Panels.Entry := ⟨((-245,-70,-10),(34,-85,-238),(62,-230,91)),4,2,10⟩
/-- Rotation entry 1244 in the three-prime certificates modulo 17. -/
def o17x1244 : Panels.Entry := ⟨((-155,70,-190),(-14,235,98),(-202,-70,139)),2,2,13⟩
/-- Rotation entry 1245 in the three-prime certificates modulo 17. -/
def o17x1245 : Panels.Entry := ⟨((-135,-204,72),(180,-153,-96),(-120,0,-225)),0,6,3⟩
/-- Rotation entry 1246 in the three-prime certificates modulo 17. -/
def o17x1246 : Panels.Entry := ⟨((5,170,-190),(226,85,82),(118,-170,-149)),1,3,2⟩
/-- Rotation entry 1247 in the three-prime certificates modulo 17. -/
def o17x1247 : Panels.Entry := ⟨((-107,226,-50),(26,-43,-250),(-230,-110,-5)),1,4,13⟩
/-- Rotation entry 1248 in the three-prime certificates modulo 17. -/
def o17x1248 : Panels.Entry := ⟨((-203,154,-10),(146,197,70),(50,50,-245)),2,4,12⟩
/-- Rotation entry 1249 in the three-prime certificates modulo 17. -/
def o17x1249 : Panels.Entry := ⟨((5,50,-250),(-190,-166,-37),(-170,187,34)),1,6,9⟩
/-- Rotation entry 1250 in the three-prime certificates modulo 17. -/
def o17x1250 : Panels.Entry := ⟨((-15,-180,-180),(252,-36,15),(36,177,-180)),0,4,5⟩
/-- Rotation entry 1251 in the three-prime certificates modulo 17. -/
def o17x1251 : Panels.Entry := ⟨((-5,250,-50),(-50,-50,-245),(-250,5,50)),1,0,11⟩
/-- Rotation entry 1252 in the three-prime certificates modulo 17. -/
def o17x1252 : Panels.Entry := ⟨((-155,70,190),(190,133,106),(-70,206,-133)),1,6,14⟩
/-- Rotation entry 1253 in the three-prime certificates modulo 17. -/
def o17x1253 : Panels.Entry := ⟨((135,204,-72),(180,-153,-96),(-120,0,-225)),0,6,3⟩
/-- Rotation entry 1254 in the three-prime certificates modulo 17. -/
def o17x1254 : Panels.Entry := ⟨((-245,10,-70),(62,-91,-230),(34,238,-85)),2,4,11⟩
/-- Rotation entry 1255 in the three-prime certificates modulo 17. -/
def o17x1255 : Panels.Entry := ⟨((-107,-50,226),(26,-250,-43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 1256 in the three-prime certificates modulo 17. -/
def o17x1256 : Panels.Entry := ⟨((-43,226,110),(-26,107,-230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 1257 in the three-prime certificates modulo 17. -/
def o17x1257 : Panels.Entry := ⟨((-245,50,50),(50,250,-5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 1258 in the three-prime certificates modulo 17. -/
def o17x1258 : Panels.Entry := ⟨((-85,-230,70),(170,-110,-155),(-170,5,-190)),4,0,17⟩
/-- Rotation entry 1259 in the three-prime certificates modulo 17. -/
def o17x1259 : Panels.Entry := ⟨((-63,-216,-120),(-120,135,-180),(-216,-12,135)),0,4,11⟩
/-- Rotation entry 1260 in the three-prime certificates modulo 17. -/
def o17x1260 : Panels.Entry := ⟨((-255,0,0),(0,252,-39),(0,-39,-252)),0,5,17⟩
/-- Rotation entry 1261 in the three-prime certificates modulo 17. -/
def o17x1261 : Panels.Entry := ⟨((-181,110,-142),(58,-155,-194),(-170,-170,85)),1,3,16⟩
/-- Rotation entry 1262 in the three-prime certificates modulo 17. -/
def o17x1262 : Panels.Entry := ⟨((-37,34,250),(166,-187,50),(-190,-170,-5)),4,1,2⟩
/-- Rotation entry 1263 in the three-prime certificates modulo 17. -/
def o17x1263 : Panels.Entry := ⟨((-155,-190,-70),(202,-139,-70),(14,-98,235)),4,1,9⟩
/-- Rotation entry 1264 in the three-prime certificates modulo 17. -/
def o17x1264 : Panels.Entry := ⟨((-15,-180,180),(252,-36,-15),(-36,-177,-180)),0,4,6⟩
/-- Rotation entry 1265 in the three-prime certificates modulo 17. -/
def o17x1265 : Panels.Entry := ⟨((-155,202,-14),(-70,-70,-235),(-190,-139,98)),1,5,12⟩
/-- Rotation entry 1266 in the three-prime certificates modulo 17. -/
def o17x1266 : Panels.Entry := ⟨((-245,-50,50),(-70,146,-197),(10,-203,-154)),2,5,6⟩
/-- Rotation entry 1267 in the three-prime certificates modulo 17. -/
def o17x1267 : Panels.Entry := ⟨((-155,170,-110),(58,170,181),(-194,-85,142)),3,3,3⟩
/-- Rotation entry 1268 in the three-prime certificates modulo 17. -/
def o17x1268 : Panels.Entry := ⟨((-187,-170,-34),(-166,190,-37),(-50,5,250)),3,3,7⟩
/-- Rotation entry 1269 in the three-prime certificates modulo 17. -/
def o17x1269 : Panels.Entry := ⟨((-187,-134,110),(34,-187,-170),(170,-110,155)),3,4,18⟩
/-- Rotation entry 1270 in the three-prime certificates modulo 17. -/
def o17x1270 : Panels.Entry := ⟨((5,-230,110),(250,26,43),(-50,107,226)),3,5,8⟩
/-- Rotation entry 1271 in the three-prime certificates modulo 17. -/
def o17x1271 : Panels.Entry := ⟨((5,-170,190),(250,-34,-37),(50,187,166)),4,5,3⟩
/-- Rotation entry 1272 in the three-prime certificates modulo 17. -/
def o17x1272 : Panels.Entry := ⟨((-229,22,110),(-22,-254,5),(-110,5,-230)),3,4,10⟩
/-- Rotation entry 1273 in the three-prime certificates modulo 17. -/
def o17x1273 : Panels.Entry := ⟨((85,170,170),(-142,181,-110),(-194,-58,155)),4,4,12⟩
/-- Rotation entry 1274 in the three-prime certificates modulo 17. -/
def o17x1274 : Panels.Entry := ⟨((-197,146,-70),(-154,-203,10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 1275 in the three-prime certificates modulo 17. -/
def o17x1275 : Panels.Entry := ⟨((-187,-170,34),(-170,170,-85),(34,-85,-238)),4,2,0⟩
/-- Rotation entry 1276 in the three-prime certificates modulo 17. -/
def o17x1276 : Panels.Entry := ⟨((85,-238,-34),(170,34,187),(-170,-85,170)),4,5,0⟩
/-- Rotation entry 1277 in the three-prime certificates modulo 17. -/
def o17x1277 : Panels.Entry := ⟨((15,-180,180),(252,-15,-36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 1278 in the three-prime certificates modulo 17. -/
def o17x1278 : Panels.Entry := ⟨((-187,170,-34),(134,110,-187),(-110,-155,-170)),1,3,1⟩
/-- Rotation entry 1279 in the three-prime certificates modulo 17. -/
def o17x1279 : Panels.Entry := ⟨((-155,-194,58),(170,-85,170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 1280 in the three-prime certificates modulo 17. -/
def o17x1280 : Panels.Entry := ⟨((-139,98,190),(-202,14,-155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 1281 in the three-prime certificates modulo 17. -/
def o17x1281 : Panels.Entry := ⟨((-59,-238,70),(238,-34,85),(70,-85,-230)),3,4,3⟩
/-- Rotation entry 1282 in the three-prime certificates modulo 17. -/
def o17x1282 : Panels.Entry := ⟨((-149,-82,-190),(-118,226,-5),(-170,-85,170)),4,1,7⟩
/-- Rotation entry 1283 in the three-prime certificates modulo 17. -/
def o17x1283 : Panels.Entry := ⟨((-229,-110,22),(-110,230,5),(22,5,254)),4,3,11⟩
/-- Rotation entry 1284 in the three-prime certificates modulo 17. -/
def o17x1284 : Panels.Entry := ⟨((37,-250,34),(190,5,-170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 1285 in the three-prime certificates modulo 17. -/
def o17x1285 : Panels.Entry := ⟨((-225,0,120),(96,-153,180),(72,204,135)),0,4,3⟩
/-- Rotation entry 1286 in the three-prime certificates modulo 17. -/
def o17x1286 : Panels.Entry := ⟨((-153,204,0),(-180,-135,-120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 1287 in the three-prime certificates modulo 17. -/
def o17x1287 : Panels.Entry := ⟨((-245,-10,-70),(34,-238,-85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 1288 in the three-prime certificates modulo 17. -/
def o17x1288 : Panels.Entry := ⟨((-5,190,170),(-230,70,-85),(-110,-155,170)),2,0,1⟩
/-- Rotation entry 1289 in the three-prime certificates modulo 17. -/
def o17x1289 : Panels.Entry := ⟨((-155,-190,70),(-14,98,235),(-202,139,-70)),3,1,10⟩
/-- Rotation entry 1290 in the three-prime certificates modulo 17. -/
def o17x1290 : Panels.Entry := ⟨((-225,-72,-96),(-120,135,180),(0,-204,153)),0,5,12⟩
/-- Rotation entry 1291 in the three-prime certificates modulo 17. -/
def o17x1291 : Panels.Entry := ⟨((-85,-70,230),(-170,190,-5),(-170,-155,-110)),1,0,18⟩
/-- Rotation entry 1292 in the three-prime certificates modulo 17. -/
def o17x1292 : Panels.Entry := ⟨((-225,-120,0),(-96,180,153),(72,-135,204)),0,3,1⟩
/-- Rotation entry 1293 in the three-prime certificates modulo 17. -/
def o17x1293 : Panels.Entry := ⟨((-135,72,-204),(180,-96,-153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 1294 in the three-prime certificates modulo 17. -/
def o17x1294 : Panels.Entry := ⟨((5,-190,170),(226,82,85),(118,-149,-170)),1,4,1⟩
/-- Rotation entry 1295 in the three-prime certificates modulo 17. -/
def o17x1295 : Panels.Entry := ⟨((-203,-10,154),(146,70,197),(50,-245,50)),3,3,15⟩
/-- Rotation entry 1296 in the three-prime certificates modulo 17. -/
def o17x1296 : Panels.Entry := ⟨((5,-250,50),(-190,-37,-166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 1297 in the three-prime certificates modulo 17. -/
def o17x1297 : Panels.Entry := ⟨((-15,-180,-180),(252,15,-36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 1298 in the three-prime certificates modulo 17. -/
def o17x1298 : Panels.Entry := ⟨((-5,-50,250),(-50,-245,-50),(-250,50,5)),1,0,9⟩
/-- Rotation entry 1299 in the three-prime certificates modulo 17. -/
def o17x1299 : Panels.Entry := ⟨((-155,190,70),(190,106,133),(-70,-133,206)),1,5,16⟩
/-- Rotation entry 1300 in the three-prime certificates modulo 17. -/
def o17x1300 : Panels.Entry := ⟨((-133,-206,70),(190,-70,155),(106,-133,-190)),4,4,7⟩
/-- Rotation entry 1301 in the three-prime certificates modulo 17. -/
def o17x1301 : Panels.Entry := ⟨((-235,70,70),(-70,10,-245),(70,245,-10)),4,0,5⟩
/-- Rotation entry 1302 in the three-prime certificates modulo 17. -/
def o17x1302 : Panels.Entry := ⟨((-43,110,226),(-26,-230,107),(-250,5,-50)),2,2,12⟩
/-- Rotation entry 1303 in the three-prime certificates modulo 17. -/
def o17x1303 : Panels.Entry := ⟨((135,-72,204),(180,-96,-153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 1304 in the three-prime certificates modulo 17. -/
def o17x1304 : Panels.Entry := ⟨((-245,-70,10),(62,-230,-91),(34,-85,238)),3,3,9⟩
/-- Rotation entry 1305 in the three-prime certificates modulo 17. -/
def o17x1305 : Panels.Entry := ⟨((135,180,120),(204,-153,0),(-72,-96,225)),0,1,16⟩
/-- Rotation entry 1306 in the three-prime certificates modulo 17. -/
def o17x1306 : Panels.Entry := ⟨((245,62,-34),(70,-230,85),(10,91,238)),1,5,4⟩
/-- Rotation entry 1307 in the three-prime certificates modulo 17. -/
def o17x1307 : Panels.Entry := ⟨((5,110,230),(-250,-43,26),(-50,226,-107)),1,5,7⟩
/-- Rotation entry 1308 in the three-prime certificates modulo 17. -/
def o17x1308 : Panels.Entry := ⟨((107,230,-26),(-50,-5,-250),(-226,110,43)),2,3,6⟩
/-- Rotation entry 1309 in the three-prime certificates modulo 17. -/
def o17x1309 : Panels.Entry := ⟨((85,238,-34),(-70,-10,-245),(-230,91,62)),2,6,7⟩
/-- Rotation entry 1310 in the three-prime certificates modulo 17. -/
def o17x1310 : Panels.Entry := ⟨((-155,190,-70),(-190,-106,133),(70,133,206)),2,6,15⟩
/-- Rotation entry 1311 in the three-prime certificates modulo 17. -/
def o17x1311 : Panels.Entry := ⟨((-149,170,118),(-82,85,-226),(190,170,-5)),3,2,3⟩
/-- Rotation entry 1312 in the three-prime certificates modulo 17. -/
def o17x1312 : Panels.Entry := ⟨((-85,226,-82),(170,-5,-190),(170,118,149)),3,5,18⟩
/-- Rotation entry 1313 in the three-prime certificates modulo 17. -/
def o17x1313 : Panels.Entry := ⟨((155,170,110),(170,-34,-187),(110,-187,134)),1,5,3⟩
/-- Rotation entry 1314 in the three-prime certificates modulo 17. -/
def o17x1314 : Panels.Entry := ⟨((149,170,118),(82,85,-226),(-190,170,-5)),2,3,2⟩
/-- Rotation entry 1315 in the three-prime certificates modulo 17. -/
def o17x1315 : Panels.Entry := ⟨((-85,194,142),(-170,58,-181),(-170,-155,110)),2,5,17⟩
/-- Rotation entry 1316 in the three-prime certificates modulo 17. -/
def o17x1316 : Panels.Entry := ⟨((-155,170,110),(-170,-34,-187),(-110,-187,134)),4,5,2⟩
/-- Rotation entry 1317 in the three-prime certificates modulo 17. -/
def o17x1317 : Panels.Entry := ⟨((-85,-70,230),(-238,-10,-91),(-34,245,62)),1,3,18⟩
/-- Rotation entry 1318 in the three-prime certificates modulo 17. -/
def o17x1318 : Panels.Entry := ⟨((203,10,154),(146,70,-197),(-50,245,50)),4,2,16⟩
/-- Rotation entry 1319 in the three-prime certificates modulo 17. -/
def o17x1319 : Panels.Entry := ⟨((-5,110,230),(250,-43,26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 1320 in the three-prime certificates modulo 17. -/
def o17x1320 : Panels.Entry := ⟨((-85,142,-194),(-170,110,155),(170,181,58)),4,5,17⟩
/-- Rotation entry 1321 in the three-prime certificates modulo 17. -/
def o17x1321 : Panels.Entry := ⟨((149,170,118),(82,85,-226),(190,-170,5)),2,3,2⟩
/-- Rotation entry 1322 in the three-prime certificates modulo 17. -/
def o17x1322 : Panels.Entry := ⟨((245,-62,34),(-10,91,238),(70,230,-85)),4,5,1⟩
/-- Rotation entry 1323 in the three-prime certificates modulo 17. -/
def o17x1323 : Panels.Entry := ⟨((-155,202,-14),(-190,-139,98),(-70,-70,-235)),1,5,12⟩
/-- Rotation entry 1324 in the three-prime certificates modulo 17. -/
def o17x1324 : Panels.Entry := ⟨((155,110,-170),(-110,-134,-187),(-170,187,-34)),2,5,4⟩
/-- Rotation entry 1325 in the three-prime certificates modulo 17. -/
def o17x1325 : Panels.Entry := ⟨((63,120,216),(216,-135,12),(-120,-180,135)),0,3,9⟩
/-- Rotation entry 1326 in the three-prime certificates modulo 17. -/
def o17x1326 : Panels.Entry := ⟨((-63,120,216),(-216,-135,12),(120,-180,135)),0,2,16⟩
/-- Rotation entry 1327 in the three-prime certificates modulo 17. -/
def o17x1327 : Panels.Entry := ⟨((5,230,110),(254,5,-22),(22,-110,229)),1,3,6⟩
/-- Rotation entry 1328 in the three-prime certificates modulo 17. -/
def o17x1328 : Panels.Entry := ⟨((-155,110,-170),(110,-134,-187),(170,187,-34)),3,5,1⟩
/-- Rotation entry 1329 in the three-prime certificates modulo 17. -/
def o17x1329 : Panels.Entry := ⟨((187,170,-34),(134,-110,187),(110,-155,-170)),4,2,4⟩
/-- Rotation entry 1330 in the three-prime certificates modulo 17. -/
def o17x1330 : Panels.Entry := ⟨((-133,190,106),(206,70,133),(70,155,-190)),4,2,12⟩
/-- Rotation entry 1331 in the three-prime certificates modulo 17. -/
def o17x1331 : Panels.Entry := ⟨((-5,230,110),(250,26,-43),(50,-107,226)),4,6,7⟩
/-- Rotation entry 1332 in the three-prime certificates modulo 17. -/
def o17x1332 : Panels.Entry := ⟨((85,-70,230),(238,-10,-91),(34,245,62)),4,2,18⟩
/-- Rotation entry 1333 in the three-prime certificates modulo 17. -/
def o17x1333 : Panels.Entry := ⟨((-63,216,120),(-216,12,-135),(120,135,-180)),0,1,14⟩
/-- Rotation entry 1334 in the three-prime certificates modulo 17. -/
def o17x1334 : Panels.Entry := ⟨((37,190,166),(-250,5,50),(-34,170,-187)),1,2,11⟩
/-- Rotation entry 1335 in the three-prime certificates modulo 17. -/
def o17x1335 : Panels.Entry := ⟨((245,-10,-70),(62,-91,230),(34,238,85)),1,4,12⟩
/-- Rotation entry 1336 in the three-prime certificates modulo 17. -/
def o17x1336 : Panels.Entry := ⟨((-85,230,-70),(-238,-91,-10),(-34,62,245)),1,4,17⟩
/-- Rotation entry 1337 in the three-prime certificates modulo 17. -/
def o17x1337 : Panels.Entry := ⟨((5,50,-250),(110,-226,-43),(230,107,26)),1,5,9⟩
/-- Rotation entry 1338 in the three-prime certificates modulo 17. -/
def o17x1338 : Panels.Entry := ⟨((203,146,-50),(154,-197,50),(-10,-70,-245)),2,4,16⟩
/-- Rotation entry 1339 in the three-prime certificates modulo 17. -/
def o17x1339 : Panels.Entry := ⟨((181,170,58),(110,-170,155),(-142,85,194)),3,2,2⟩
/-- Rotation entry 1340 in the three-prime certificates modulo 17. -/
def o17x1340 : Panels.Entry := ⟨((-91,238,-10),(-230,-85,70),(62,34,245)),3,4,2⟩
/-- Rotation entry 1341 in the three-prime certificates modulo 17. -/
def o17x1341 : Panels.Entry := ⟨((-155,170,-110),(-170,-34,187),(110,187,134)),3,6,3⟩
/-- Rotation entry 1342 in the three-prime certificates modulo 17. -/
def o17x1342 : Panels.Entry := ⟨((181,110,-142),(170,-170,85),(-58,-155,-194)),4,2,9⟩
/-- Rotation entry 1343 in the three-prime certificates modulo 17. -/
def o17x1343 : Panels.Entry := ⟨((155,202,-14),(190,-139,98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 1344 in the three-prime certificates modulo 17. -/
def o17x1344 : Panels.Entry := ⟨((43,-110,-226),(-250,5,-50),(26,230,-107)),2,2,12⟩
/-- Rotation entry 1345 in the three-prime certificates modulo 17. -/
def o17x1345 : Panels.Entry := ⟨((135,-120,-180),(216,63,120),(12,216,-135)),0,1,11⟩
/-- Rotation entry 1346 in the three-prime certificates modulo 17. -/
def o17x1346 : Panels.Entry := ⟨((-155,70,-190),(-202,-70,139),(-14,235,98)),2,2,13⟩
/-- Rotation entry 1347 in the three-prime certificates modulo 17. -/
def o17x1347 : Panels.Entry := ⟨((235,70,-70),(98,-190,139),(-14,-155,-202)),2,2,7⟩
/-- Rotation entry 1348 in the three-prime certificates modulo 17. -/
def o17x1348 : Panels.Entry := ⟨((-149,82,-190),(-170,85,170),(118,226,5)),2,4,5⟩
/-- Rotation entry 1349 in the three-prime certificates modulo 17. -/
def o17x1349 : Panels.Entry := ⟨((181,142,110),(58,-194,155),(170,-85,-170)),2,4,13⟩
/-- Rotation entry 1350 in the three-prime certificates modulo 17. -/
def o17x1350 : Panels.Entry := ⟨((225,-96,-72),(120,180,135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 1351 in the three-prime certificates modulo 17. -/
def o17x1351 : Panels.Entry := ⟨((-107,230,-26),(50,-5,-250),(226,110,43)),3,2,7⟩
/-- Rotation entry 1352 in the three-prime certificates modulo 17. -/
def o17x1352 : Panels.Entry := ⟨((39,252,0),(252,-39,0),(0,0,-255)),0,1,1⟩
/-- Rotation entry 1353 in the three-prime certificates modulo 17. -/
def o17x1353 : Panels.Entry := ⟨((-39,252,0),(-252,-39,0),(0,0,-255)),0,4,4⟩
/-- Rotation entry 1354 in the three-prime certificates modulo 17. -/
def o17x1354 : Panels.Entry := ⟨((63,216,120),(216,12,-135),(-120,135,-180)),0,4,11⟩
/-- Rotation entry 1355 in the three-prime certificates modulo 17. -/
def o17x1355 : Panels.Entry := ⟨((107,26,-230),(226,43,110),(-50,250,5)),2,1,6⟩
/-- Rotation entry 1356 in the three-prime certificates modulo 17. -/
def o17x1356 : Panels.Entry := ⟨((85,34,-238),(230,62,91),(-70,245,10)),2,5,7⟩
/-- Rotation entry 1357 in the three-prime certificates modulo 17. -/
def o17x1357 : Panels.Entry := ⟨((-203,146,-50),(-154,-197,50),(10,-70,-245)),3,1,9⟩
/-- Rotation entry 1358 in the three-prime certificates modulo 17. -/
def o17x1358 : Panels.Entry := ⟨((-107,26,-230),(-226,43,110),(50,250,5)),3,4,7⟩
/-- Rotation entry 1359 in the three-prime certificates modulo 17. -/
def o17x1359 : Panels.Entry := ⟨((-85,34,-238),(-230,62,91),(70,245,10)),3,5,6⟩
/-- Rotation entry 1360 in the three-prime certificates modulo 17. -/
def o17x1360 : Panels.Entry := ⟨((155,-14,-202),(70,-235,70),(-190,-98,-139)),3,5,9⟩
/-- Rotation entry 1361 in the three-prime certificates modulo 17. -/
def o17x1361 : Panels.Entry := ⟨((-5,50,-250),(-110,-226,-43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 1362 in the three-prime certificates modulo 17. -/
def o17x1362 : Panels.Entry := ⟨((15,252,36),(-180,36,-177),(180,15,-180)),0,5,10⟩
/-- Rotation entry 1363 in the three-prime certificates modulo 17. -/
def o17x1363 : Panels.Entry := ⟨((245,10,-70),(50,-203,146),(50,154,197)),3,5,14⟩
/-- Rotation entry 1364 in the three-prime certificates modulo 17. -/
def o17x1364 : Panels.Entry := ⟨((-135,-120,-180),(-216,63,120),(-12,216,-135)),0,4,14⟩
/-- Rotation entry 1365 in the three-prime certificates modulo 17. -/
def o17x1365 : Panels.Entry := ⟨((-177,180,-36),(-180,-180,-15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 1366 in the three-prime certificates modulo 17. -/
def o17x1366 : Panels.Entry := ⟨((245,70,10),(50,-197,154),(-50,146,203)),4,5,10⟩
/-- Rotation entry 1367 in the three-prime certificates modulo 17. -/
def o17x1367 : Panels.Entry := ⟨((-187,170,-34),(-134,-110,187),(-110,-155,-170)),1,3,1⟩
/-- Rotation entry 1368 in the three-prime certificates modulo 17. -/
def o17x1368 : Panels.Entry := ⟨((-181,110,-142),(-170,-170,85),(58,-155,-194)),1,3,16⟩
/-- Rotation entry 1369 in the three-prime certificates modulo 17. -/
def o17x1369 : Panels.Entry := ⟨((85,142,-194),(170,110,155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 1370 in the three-prime certificates modulo 17. -/
def o17x1370 : Panels.Entry := ⟨((91,238,-10),(230,-85,70),(-62,34,245)),2,1,3⟩
/-- Rotation entry 1371 in the three-prime certificates modulo 17. -/
def o17x1371 : Panels.Entry := ⟨((-181,170,58),(-110,-170,155),(142,85,194)),2,3,3⟩
/-- Rotation entry 1372 in the three-prime certificates modulo 17. -/
def o17x1372 : Panels.Entry := ⟨((155,170,-110),(170,-34,187),(-110,187,134)),2,6,2⟩
/-- Rotation entry 1373 in the three-prime certificates modulo 17. -/
def o17x1373 : Panels.Entry := ⟨((-37,166,-190),(34,-187,-170),(250,50,-5)),3,4,15⟩
/-- Rotation entry 1374 in the three-prime certificates modulo 17. -/
def o17x1374 : Panels.Entry := ⟨((-245,-10,-70),(-62,-91,230),(-34,238,85)),4,1,13⟩
/-- Rotation entry 1375 in the three-prime certificates modulo 17. -/
def o17x1375 : Panels.Entry := ⟨((85,230,-70),(238,-91,-10),(34,62,245)),4,1,17⟩
/-- Rotation entry 1376 in the three-prime certificates modulo 17. -/
def o17x1376 : Panels.Entry := ⟨((-37,190,166),(250,5,50),(34,170,-187)),4,3,14⟩
/-- Rotation entry 1377 in the three-prime certificates modulo 17. -/
def o17x1377 : Panels.Entry := ⟨((177,180,-36),(180,-180,-15),(36,15,252)),0,3,14⟩
/-- Rotation entry 1378 in the three-prime certificates modulo 17. -/
def o17x1378 : Panels.Entry := ⟨((-135,180,120),(-204,-153,0),(72,-96,225)),0,4,9⟩
/-- Rotation entry 1379 in the three-prime certificates modulo 17. -/
def o17x1379 : Panels.Entry := ⟨((-245,70,10),(-50,-197,154),(50,146,203)),1,5,15⟩
/-- Rotation entry 1380 in the three-prime certificates modulo 17. -/
def o17x1380 : Panels.Entry := ⟨((155,70,-190),(202,-70,139),(14,235,98)),3,3,12⟩
/-- Rotation entry 1381 in the three-prime certificates modulo 17. -/
def o17x1381 : Panels.Entry := ⟨((-155,-14,-202),(-70,-235,70),(190,-98,-139)),2,5,16⟩
/-- Rotation entry 1382 in the three-prime certificates modulo 17. -/
def o17x1382 : Panels.Entry := ⟨((149,82,-190),(170,85,170),(-118,226,5)),3,1,8⟩
/-- Rotation entry 1383 in the three-prime certificates modulo 17. -/
def o17x1383 : Panels.Entry := ⟨((-15,252,36),(180,36,-177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 1384 in the three-prime certificates modulo 17. -/
def o17x1384 : Panels.Entry := ⟨((-245,62,-34),(-70,-230,85),(-10,91,238)),4,5,1⟩
/-- Rotation entry 1385 in the three-prime certificates modulo 17. -/
def o17x1385 : Panels.Entry := ⟨((-245,10,-70),(-50,-203,146),(-50,154,197)),2,5,11⟩
/-- Rotation entry 1386 in the three-prime certificates modulo 17. -/
def o17x1386 : Panels.Entry := ⟨((-181,142,110),(-58,-194,155),(-170,-85,-170)),3,1,12⟩
/-- Rotation entry 1387 in the three-prime certificates modulo 17. -/
def o17x1387 : Panels.Entry := ⟨((-235,70,-70),(-98,-190,139),(14,-155,-202)),3,3,6⟩
/-- Rotation entry 1388 in the three-prime certificates modulo 17. -/
def o17x1388 : Panels.Entry := ⟨((-43,-110,-226),(250,5,-50),(-26,230,-107)),3,3,13⟩
/-- Rotation entry 1389 in the three-prime certificates modulo 17. -/
def o17x1389 : Panels.Entry := ⟨((-225,-96,-72),(-120,180,135),(0,153,-204)),0,6,15⟩
/-- Rotation entry 1390 in the three-prime certificates modulo 17. -/
def o17x1390 : Panels.Entry := ⟨((155,190,-70),(190,-106,133),(-70,133,206)),3,6,10⟩
/-- Rotation entry 1391 in the three-prime certificates modulo 17. -/
def o17x1391 : Panels.Entry := ⟨((85,226,-82),(-170,-5,-190),(-170,118,149)),2,5,18⟩
/-- Rotation entry 1392 in the three-prime certificates modulo 17. -/
def o17x1392 : Panels.Entry := ⟨((-85,238,-34),(70,-10,-245),(230,91,62)),3,6,6⟩
/-- Rotation entry 1393 in the three-prime certificates modulo 17. -/
def o17x1393 : Panels.Entry := ⟨((-203,10,154),(-146,70,-197),(50,245,50)),1,3,9⟩
/-- Rotation entry 1394 in the three-prime certificates modulo 17. -/
def o17x1394 : Panels.Entry := ⟨((133,190,106),(-206,70,133),(-70,155,-190)),1,3,13⟩
/-- Rotation entry 1395 in the three-prime certificates modulo 17. -/
def o17x1395 : Panels.Entry := ⟨((5,230,110),(-250,26,-43),(-50,-107,226)),1,6,6⟩
/-- Rotation entry 1396 in the three-prime certificates modulo 17. -/
def o17x1396 : Panels.Entry := ⟨((-5,230,110),(-254,5,-22),(-22,-110,229)),4,2,7⟩
/-- Rotation entry 1397 in the three-prime certificates modulo 17. -/
def o17x1397 : Panels.Entry := ⟨((-149,170,118),(-82,85,-226),(-190,-170,5)),3,2,3⟩
/-- Rotation entry 1398 in the three-prime certificates modulo 17. -/
def o17x1398 : Panels.Entry := ⟨((85,194,142),(170,58,-181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 1399 in the three-prime certificates modulo 17. -/
def o17x1399 : Panels.Entry := ⟨((-245,-62,34),(10,91,238),(-70,230,-85)),1,5,4⟩
/-- Rotation entry 1400 in the three-prime certificates modulo 17. -/
def o17x1400 : Panels.Entry := ⟨((197,-154,-50),(146,203,-50),(70,10,245)),2,1,7⟩
/-- Rotation entry 1401 in the three-prime certificates modulo 17. -/
def o17x1401 : Panels.Entry := ⟨((-107,-230,26),(-226,110,43),(50,5,250)),2,3,6⟩
/-- Rotation entry 1402 in the three-prime certificates modulo 17. -/
def o17x1402 : Panels.Entry := ⟨((155,-190,70),(202,139,-70),(14,98,235)),2,4,15⟩
/-- Rotation entry 1403 in the three-prime certificates modulo 17. -/
def o17x1403 : Panels.Entry := ⟨((155,-202,-14),(70,70,-235),(-190,-139,-98)),2,6,11⟩
/-- Rotation entry 1404 in the three-prime certificates modulo 17. -/
def o17x1404 : Panels.Entry := ⟨((-85,-82,226),(170,149,118),(170,-190,-5)),2,6,17⟩
/-- Rotation entry 1405 in the three-prime certificates modulo 17. -/
def o17x1405 : Panels.Entry := ⟨((235,-70,70),(98,139,-190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 1406 in the three-prime certificates modulo 17. -/
def o17x1406 : Panels.Entry := ⟨((43,-226,-110),(-250,-50,5),(26,-107,230)),3,1,15⟩
/-- Rotation entry 1407 in the three-prime certificates modulo 17. -/
def o17x1407 : Panels.Entry := ⟨((177,-180,-36),(180,180,-15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 1408 in the three-prime certificates modulo 17. -/
def o17x1408 : Panels.Entry := ⟨((5,-250,-50),(230,26,-107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 1409 in the three-prime certificates modulo 17. -/
def o17x1409 : Panels.Entry := ⟨((-85,-238,34),(-230,91,62),(70,10,245)),2,6,7⟩
/-- Rotation entry 1410 in the three-prime certificates modulo 17. -/
def o17x1410 : Panels.Entry := ⟨((107,-230,26),(226,110,43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 1411 in the three-prime certificates modulo 17. -/
def o17x1411 : Panels.Entry := ⟨((-229,-110,-22),(22,5,-254),(110,-230,5)),3,2,12⟩
/-- Rotation entry 1412 in the three-prime certificates modulo 17. -/
def o17x1412 : Panels.Entry := ⟨((85,-70,-230),(-238,10,-91),(-34,-245,62)),3,3,17⟩
/-- Rotation entry 1413 in the three-prime certificates modulo 17. -/
def o17x1413 : Panels.Entry := ⟨((135,-204,-72),(120,0,225),(-180,-153,96)),0,5,3⟩
/-- Rotation entry 1414 in the three-prime certificates modulo 17. -/
def o17x1414 : Panels.Entry := ⟨((85,-238,34),(230,91,62),(-70,10,245)),3,6,6⟩
/-- Rotation entry 1415 in the three-prime certificates modulo 17. -/
def o17x1415 : Panels.Entry := ⟨((155,-170,110),(-110,-187,-134),(-170,-34,187)),3,6,3⟩
/-- Rotation entry 1416 in the three-prime certificates modulo 17. -/
def o17x1416 : Panels.Entry := ⟨((-135,-204,-72),(-120,0,225),(180,-153,96)),0,5,2⟩
/-- Rotation entry 1417 in the three-prime certificates modulo 17. -/
def o17x1417 : Panels.Entry := ⟨((187,-134,-110),(34,187,-170),(170,110,155)),1,1,17⟩
/-- Rotation entry 1418 in the three-prime certificates modulo 17. -/
def o17x1418 : Panels.Entry := ⟨((181,-170,58),(110,170,155),(142,85,-194)),1,2,2⟩
/-- Rotation entry 1419 in the three-prime certificates modulo 17. -/
def o17x1419 : Panels.Entry := ⟨((85,-170,170),(-194,58,155),(-142,-181,-110)),2,1,14⟩
/-- Rotation entry 1420 in the three-prime certificates modulo 17. -/
def o17x1420 : Panels.Entry := ⟨((149,-190,82),(170,170,85),(118,-5,-226)),2,2,8⟩
/-- Rotation entry 1421 in the three-prime certificates modulo 17. -/
def o17x1421 : Panels.Entry := ⟨((-91,-230,62),(-238,85,-34),(10,-70,-245)),3,2,9⟩
/-- Rotation entry 1422 in the three-prime certificates modulo 17. -/
def o17x1422 : Panels.Entry := ⟨((37,-250,34),(-190,-5,170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 1423 in the three-prime certificates modulo 17. -/
def o17x1423 : Panels.Entry := ⟨((181,-142,110),(170,85,-170),(-58,-194,-155)),4,1,11⟩
/-- Rotation entry 1424 in the three-prime certificates modulo 17. -/
def o17x1424 : Panels.Entry := ⟨((-85,-170,-170),(-226,-5,118),(82,-190,149)),4,3,12⟩
/-- Rotation entry 1425 in the three-prime certificates modulo 17. -/
def o17x1425 : Panels.Entry := ⟨((5,-250,-50),(110,-43,226),(-230,-26,107)),2,5,12⟩
/-- Rotation entry 1426 in the three-prime certificates modulo 17. -/
def o17x1426 : Panels.Entry := ⟨((85,-170,-170),(226,-5,118),(-82,-190,149)),1,2,13⟩
/-- Rotation entry 1427 in the three-prime certificates modulo 17. -/
def o17x1427 : Panels.Entry := ⟨((-181,-142,110),(-170,85,-170),(58,-194,-155)),1,4,14⟩
/-- Rotation entry 1428 in the three-prime certificates modulo 17. -/
def o17x1428 : Panels.Entry := ⟨((-37,-250,34),(190,-5,170),(166,-50,-187)),2,2,4⟩
/-- Rotation entry 1429 in the three-prime certificates modulo 17. -/
def o17x1429 : Panels.Entry := ⟨((91,-230,62),(238,85,-34),(-10,-70,-245)),2,3,16⟩
/-- Rotation entry 1430 in the three-prime certificates modulo 17. -/
def o17x1430 : Panels.Entry := ⟨((-235,-70,70),(-98,139,-190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 1431 in the three-prime certificates modulo 17. -/
def o17x1431 : Panels.Entry := ⟨((-149,-190,82),(-170,170,85),(-118,-5,-226)),3,3,5⟩
/-- Rotation entry 1432 in the three-prime certificates modulo 17. -/
def o17x1432 : Panels.Entry := ⟨((-85,-170,170),(194,58,155),(142,-181,-110)),3,4,11⟩
/-- Rotation entry 1433 in the three-prime certificates modulo 17. -/
def o17x1433 : Panels.Entry := ⟨((-181,-170,58),(-110,170,155),(-142,85,-194)),4,3,3⟩
/-- Rotation entry 1434 in the three-prime certificates modulo 17. -/
def o17x1434 : Panels.Entry := ⟨((-187,-134,-110),(-34,187,-170),(-170,110,155)),4,4,17⟩
/-- Rotation entry 1435 in the three-prime certificates modulo 17. -/
def o17x1435 : Panels.Entry := ⟨((229,-110,-22),(-22,5,-254),(-110,-230,5)),2,3,13⟩
/-- Rotation entry 1436 in the three-prime certificates modulo 17. -/
def o17x1436 : Panels.Entry := ⟨((-43,-226,-110),(250,-50,5),(-26,-107,230)),2,4,10⟩
/-- Rotation entry 1437 in the three-prime certificates modulo 17. -/
def o17x1437 : Panels.Entry := ⟨((-155,-190,70),(-202,139,-70),(-14,98,235)),3,1,10⟩
/-- Rotation entry 1438 in the three-prime certificates modulo 17. -/
def o17x1438 : Panels.Entry := ⟨((-197,-154,-50),(-146,203,-50),(-70,10,245)),3,4,6⟩
/-- Rotation entry 1439 in the three-prime certificates modulo 17. -/
def o17x1439 : Panels.Entry := ⟨((-155,-202,-14),(-70,70,-235),(190,-139,-98)),3,6,14⟩
/-- Rotation entry 1440 in the three-prime certificates modulo 17. -/
def o17x1440 : Panels.Entry := ⟨((-177,-180,-36),(-180,180,-15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 1441 in the three-prime certificates modulo 17. -/
def o17x1441 : Panels.Entry := ⟨((-155,-170,110),(110,-187,-134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 1442 in the three-prime certificates modulo 17. -/
def o17x1442 : Panels.Entry := ⟨((-85,-70,-230),(238,10,-91),(34,-245,62)),2,2,17⟩
/-- Rotation entry 1443 in the three-prime certificates modulo 17. -/
def o17x1443 : Panels.Entry := ⟨((5,-226,118),(-170,85,170),(190,82,149)),2,6,13⟩
/-- Rotation entry 1444 in the three-prime certificates modulo 17. -/
def o17x1444 : Panels.Entry := ⟨((135,120,180),(204,0,-153),(-72,225,-96)),0,2,14⟩
/-- Rotation entry 1445 in the three-prime certificates modulo 17. -/
def o17x1445 : Panels.Entry := ⟨((15,36,252),(-180,-177,36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 1446 in the three-prime certificates modulo 17. -/
def o17x1446 : Panels.Entry := ⟨((245,-34,62),(70,85,-230),(10,238,91)),1,6,3⟩
/-- Rotation entry 1447 in the three-prime certificates modulo 17. -/
def o17x1447 : Panels.Entry := ⟨((-149,118,170),(-82,-226,85),(190,-5,170)),2,1,4⟩
/-- Rotation entry 1448 in the three-prime certificates modulo 17. -/
def o17x1448 : Panels.Entry := ⟨((-85,-82,226),(170,-190,-5),(170,149,118)),2,6,17⟩
/-- Rotation entry 1449 in the three-prime certificates modulo 17. -/
def o17x1449 : Panels.Entry := ⟨((107,-26,230),(-50,-250,-5),(-226,43,110)),3,4,7⟩
/-- Rotation entry 1450 in the three-prime certificates modulo 17. -/
def o17x1450 : Panels.Entry := ⟨((85,-34,238),(-70,-245,-10),(-230,62,91)),3,5,6⟩
/-- Rotation entry 1451 in the three-prime certificates modulo 17. -/
def o17x1451 : Panels.Entry := ⟨((-155,-70,190),(-190,133,-106),(70,206,133)),3,5,12⟩
/-- Rotation entry 1452 in the three-prime certificates modulo 17. -/
def o17x1452 : Panels.Entry := ⟨((155,110,170),(170,-187,-34),(110,134,-187)),1,6,4⟩
/-- Rotation entry 1453 in the three-prime certificates modulo 17. -/
def o17x1453 : Panels.Entry := ⟨((149,118,170),(82,-226,85),(190,5,-170)),3,4,1⟩
/-- Rotation entry 1454 in the three-prime certificates modulo 17. -/
def o17x1454 : Panels.Entry := ⟨((-85,142,194),(-170,-181,58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 1455 in the three-prime certificates modulo 17. -/
def o17x1455 : Panels.Entry := ⟨((-155,110,170),(-170,-187,-34),(-110,134,-187)),4,6,1⟩
/-- Rotation entry 1456 in the three-prime certificates modulo 17. -/
def o17x1456 : Panels.Entry := ⟨((203,154,10),(146,-197,70),(-50,50,245)),4,1,14⟩
/-- Rotation entry 1457 in the three-prime certificates modulo 17. -/
def o17x1457 : Panels.Entry := ⟨((-85,-194,142),(-170,155,110),(170,58,181)),4,6,18⟩
/-- Rotation entry 1458 in the three-prime certificates modulo 17. -/
def o17x1458 : Panels.Entry := ⟨((-15,36,252),(180,-177,36),(-180,-180,15)),0,6,12⟩
/-- Rotation entry 1459 in the three-prime certificates modulo 17. -/
def o17x1459 : Panels.Entry := ⟨((245,34,-62),(-10,238,91),(70,-85,230)),4,6,2⟩
/-- Rotation entry 1460 in the three-prime certificates modulo 17. -/
def o17x1460 : Panels.Entry := ⟨((-155,-14,202),(-190,98,-139),(-70,-235,-70)),1,6,15⟩
/-- Rotation entry 1461 in the three-prime certificates modulo 17. -/
def o17x1461 : Panels.Entry := ⟨((5,110,230),(254,-22,5),(22,229,-110)),1,4,7⟩
/-- Rotation entry 1462 in the three-prime certificates modulo 17. -/
def o17x1462 : Panels.Entry := ⟨((149,118,170),(82,-226,85),(-190,-5,170)),3,4,1⟩
/-- Rotation entry 1463 in the three-prime certificates modulo 17. -/
def o17x1463 : Panels.Entry := ⟨((187,-34,170),(134,187,-110),(110,-170,-155)),4,1,3⟩
/-- Rotation entry 1464 in the three-prime certificates modulo 17. -/
def o17x1464 : Panels.Entry := ⟨((-133,106,190),(206,133,70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 1465 in the three-prime certificates modulo 17. -/
def o17x1465 : Panels.Entry := ⟨((37,166,190),(-250,50,5),(-34,-187,170)),1,1,9⟩
/-- Rotation entry 1466 in the three-prime certificates modulo 17. -/
def o17x1466 : Panels.Entry := ⟨((245,-70,-10),(62,230,-91),(34,85,238)),1,3,15⟩
/-- Rotation entry 1467 in the three-prime certificates modulo 17. -/
def o17x1467 : Panels.Entry := ⟨((5,-250,50),(110,-43,-226),(230,26,107)),1,6,11⟩
/-- Rotation entry 1468 in the three-prime certificates modulo 17. -/
def o17x1468 : Panels.Entry := ⟨((181,58,170),(110,155,-170),(-142,194,85)),2,1,1⟩
/-- Rotation entry 1469 in the three-prime certificates modulo 17. -/
def o17x1469 : Panels.Entry := ⟨((-91,-10,238),(-230,70,-85),(62,245,34)),2,3,1⟩
/-- Rotation entry 1470 in the three-prime certificates modulo 17. -/
def o17x1470 : Panels.Entry := ⟨((-155,-110,170),(-170,187,-34),(110,134,187)),2,5,4⟩
/-- Rotation entry 1471 in the three-prime certificates modulo 17. -/
def o17x1471 : Panels.Entry := ⟨((203,-50,146),(154,50,-197),(-10,-245,-70)),3,3,14⟩
/-- Rotation entry 1472 in the three-prime certificates modulo 17. -/
def o17x1472 : Panels.Entry := ⟨((155,-14,202),(190,98,-139),(70,-235,-70)),4,6,10⟩
/-- Rotation entry 1473 in the three-prime certificates modulo 17. -/
def o17x1473 : Panels.Entry := ⟨((135,-180,-120),(216,120,63),(12,-135,216)),0,2,9⟩
/-- Rotation entry 1474 in the three-prime certificates modulo 17. -/
def o17x1474 : Panels.Entry := ⟨((-149,-190,82),(-170,170,85),(118,5,226)),3,3,5⟩
/-- Rotation entry 1475 in the three-prime certificates modulo 17. -/
def o17x1475 : Panels.Entry := ⟨((181,110,142),(58,155,-194),(170,-170,-85)),3,3,10⟩
/-- Rotation entry 1476 in the three-prime certificates modulo 17. -/
def o17x1476 : Panels.Entry := ⟨((-107,-26,230),(50,-250,-5),(226,43,110)),2,1,6⟩
/-- Rotation entry 1477 in the three-prime certificates modulo 17. -/
def o17x1477 : Panels.Entry := ⟨((-177,-36,180),(-180,-15,-180),(-36,252,15)),0,1,9⟩
/-- Rotation entry 1478 in the three-prime certificates modulo 17. -/
def o17x1478 : Panels.Entry := ⟨((245,10,70),(50,154,-197),(-50,203,146)),4,6,13⟩
/-- Rotation entry 1479 in the three-prime certificates modulo 17. -/
def o17x1479 : Panels.Entry := ⟨((39,0,252),(252,0,-39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 1480 in the three-prime certificates modulo 17. -/
def o17x1480 : Panels.Entry := ⟨((-39,0,252),(-252,0,-39),(0,-255,0)),0,3,3⟩
/-- Rotation entry 1481 in the three-prime certificates modulo 17. -/
def o17x1481 : Panels.Entry := ⟨((-5,-250,50),(-110,-43,-226),(-230,26,107)),4,6,14⟩
/-- Rotation entry 1482 in the three-prime certificates modulo 17. -/
def o17x1482 : Panels.Entry := ⟨((245,-70,10),(50,146,-203),(50,197,154)),2,6,16⟩
/-- Rotation entry 1483 in the three-prime certificates modulo 17. -/
def o17x1483 : Panels.Entry := ⟨((-135,-180,-120),(-216,120,63),(-12,-135,216)),0,3,16⟩
/-- Rotation entry 1484 in the three-prime certificates modulo 17. -/
def o17x1484 : Panels.Entry := ⟨((-135,120,180),(-204,0,-153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 1485 in the three-prime certificates modulo 17. -/
def o17x1485 : Panels.Entry := ⟨((-85,-34,238),(70,-245,-10),(230,62,91)),2,5,7⟩
/-- Rotation entry 1486 in the three-prime certificates modulo 17. -/
def o17x1486 : Panels.Entry := ⟨((155,-70,190),(190,133,-106),(-70,206,133)),2,5,13⟩
/-- Rotation entry 1487 in the three-prime certificates modulo 17. -/
def o17x1487 : Panels.Entry := ⟨((85,-82,226),(-170,-190,-5),(-170,149,118)),3,6,17⟩
/-- Rotation entry 1488 in the three-prime certificates modulo 17. -/
def o17x1488 : Panels.Entry := ⟨((-245,-34,62),(-70,85,-230),(-10,238,91)),4,6,2⟩
/-- Rotation entry 1489 in the three-prime certificates modulo 17. -/
def o17x1489 : Panels.Entry := ⟨((-203,154,10),(-146,-197,70),(50,50,245)),1,4,11⟩
/-- Rotation entry 1490 in the three-prime certificates modulo 17. -/
def o17x1490 : Panels.Entry := ⟨((-149,118,170),(-82,-226,85),(-190,5,-170)),2,1,4⟩
/-- Rotation entry 1491 in the three-prime certificates modulo 17. -/
def o17x1491 : Panels.Entry := ⟨((-187,-34,170),(-134,187,-110),(-110,-170,-155)),1,4,2⟩
/-- Rotation entry 1492 in the three-prime certificates modulo 17. -/
def o17x1492 : Panels.Entry := ⟨((133,106,190),(-206,133,70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 1493 in the three-prime certificates modulo 17. -/
def o17x1493 : Panels.Entry := ⟨((-5,110,230),(-254,-22,5),(-22,229,-110)),4,1,6⟩
/-- Rotation entry 1494 in the three-prime certificates modulo 17. -/
def o17x1494 : Panels.Entry := ⟨((85,142,194),(170,-181,58),(170,110,-155)),2,6,18⟩
/-- Rotation entry 1495 in the three-prime certificates modulo 17. -/
def o17x1495 : Panels.Entry := ⟨((85,-194,142),(170,155,110),(-170,58,181)),1,6,18⟩
/-- Rotation entry 1496 in the three-prime certificates modulo 17. -/
def o17x1496 : Panels.Entry := ⟨((-245,34,-62),(10,238,91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 1497 in the three-prime certificates modulo 17. -/
def o17x1497 : Panels.Entry := ⟨((-203,-50,146),(-154,50,-197),(10,-245,-70)),2,2,11⟩
/-- Rotation entry 1498 in the three-prime certificates modulo 17. -/
def o17x1498 : Panels.Entry := ⟨((-37,-190,166),(34,-170,-187),(250,-5,50)),2,3,12⟩
/-- Rotation entry 1499 in the three-prime certificates modulo 17. -/
def o17x1499 : Panels.Entry := ⟨((91,-10,238),(230,70,-85),(-62,245,34)),3,2,4⟩
/-- Rotation entry 1500 in the three-prime certificates modulo 17. -/
def o17x1500 : Panels.Entry := ⟨((-181,58,170),(-110,155,-170),(142,194,85)),3,4,4⟩
/-- Rotation entry 1501 in the three-prime certificates modulo 17. -/
def o17x1501 : Panels.Entry := ⟨((155,-110,170),(170,187,-34),(-110,134,187)),3,5,1⟩
/-- Rotation entry 1502 in the three-prime certificates modulo 17. -/
def o17x1502 : Panels.Entry := ⟨((-245,-70,-10),(-62,230,-91),(-34,85,238)),4,2,10⟩
/-- Rotation entry 1503 in the three-prime certificates modulo 17. -/
def o17x1503 : Panels.Entry := ⟨((-37,166,190),(250,50,5),(34,-187,170)),4,4,16⟩
/-- Rotation entry 1504 in the three-prime certificates modulo 17. -/
def o17x1504 : Panels.Entry := ⟨((177,-36,180),(180,-15,-180),(36,252,15)),0,4,16⟩
/-- Rotation entry 1505 in the three-prime certificates modulo 17. -/
def o17x1505 : Panels.Entry := ⟨((-245,10,70),(-50,154,-197),(50,203,146)),1,6,12⟩
/-- Rotation entry 1506 in the three-prime certificates modulo 17. -/
def o17x1506 : Panels.Entry := ⟨((149,-190,82),(170,170,85),(-118,5,226)),2,2,8⟩
/-- Rotation entry 1507 in the three-prime certificates modulo 17. -/
def o17x1507 : Panels.Entry := ⟨((-245,-70,10),(-50,146,-203),(-50,197,154)),3,6,9⟩
/-- Rotation entry 1508 in the three-prime certificates modulo 17. -/
def o17x1508 : Panels.Entry := ⟨((-181,110,142),(-58,155,-194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 1509 in the three-prime certificates modulo 17. -/
def o17x1509 : Panels.Entry := ⟨((85,226,-82),(-170,118,149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 1510 in the three-prime certificates modulo 17. -/
def o17x1510 : Panels.Entry := ⟨((197,-50,-154),(146,-50,203),(70,245,10)),3,2,6⟩
/-- Rotation entry 1511 in the three-prime certificates modulo 17. -/
def o17x1511 : Panels.Entry := ⟨((177,-36,-180),(180,-15,180),(-36,-252,15)),0,4,15⟩
/-- Rotation entry 1512 in the three-prime certificates modulo 17. -/
def o17x1512 : Panels.Entry := ⟨((135,-72,-204),(120,225,0),(-180,96,-153)),0,6,4⟩
/-- Rotation entry 1513 in the three-prime certificates modulo 17. -/
def o17x1513 : Panels.Entry := ⟨((-229,-22,-110),(22,-254,5),(110,5,-230)),2,1,15⟩
/-- Rotation entry 1514 in the three-prime certificates modulo 17. -/
def o17x1514 : Panels.Entry := ⟨((85,-230,-70),(-238,-91,10),(-34,62,-245)),2,4,18⟩
/-- Rotation entry 1515 in the three-prime certificates modulo 17. -/
def o17x1515 : Panels.Entry := ⟨((-5,118,-226),(170,170,85),(-190,149,82)),2,5,15⟩
/-- Rotation entry 1516 in the three-prime certificates modulo 17. -/
def o17x1516 : Panels.Entry := ⟨((-135,-72,-204),(-120,225,0),(180,96,-153)),0,6,1⟩
/-- Rotation entry 1517 in the three-prime certificates modulo 17. -/
def o17x1517 : Panels.Entry := ⟨((181,58,-170),(110,155,170),(142,-194,85)),1,1,1⟩
/-- Rotation entry 1518 in the three-prime certificates modulo 17. -/
def o17x1518 : Panels.Entry := ⟨((187,-110,-134),(34,-170,187),(170,155,110)),1,2,18⟩
/-- Rotation entry 1519 in the three-prime certificates modulo 17. -/
def o17x1519 : Panels.Entry := ⟨((-91,62,-230),(-10,245,70),(238,34,-85)),2,1,11⟩
/-- Rotation entry 1520 in the three-prime certificates modulo 17. -/
def o17x1520 : Panels.Entry := ⟨((37,34,-250),(-190,170,-5),(-166,-187,-50)),2,4,2⟩
/-- Rotation entry 1521 in the three-prime certificates modulo 17. -/
def o17x1521 : Panels.Entry := ⟨((149,82,-190),(170,85,170),(118,-226,-5)),3,1,8⟩
/-- Rotation entry 1522 in the three-prime certificates modulo 17. -/
def o17x1522 : Panels.Entry := ⟨((85,170,-170),(-194,155,58),(-142,-110,-181)),3,2,16⟩
/-- Rotation entry 1523 in the three-prime certificates modulo 17. -/
def o17x1523 : Panels.Entry := ⟨((-85,-170,-170),(-226,118,-5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 1524 in the three-prime certificates modulo 17. -/
def o17x1524 : Panels.Entry := ⟨((-197,-50,-154),(-146,-50,203),(-70,245,10)),2,3,7⟩
/-- Rotation entry 1525 in the three-prime certificates modulo 17. -/
def o17x1525 : Panels.Entry := ⟨((-177,-36,-180),(-180,-15,180),(36,-252,15)),0,1,10⟩
/-- Rotation entry 1526 in the three-prime certificates modulo 17. -/
def o17x1526 : Panels.Entry := ⟨((-5,-50,-250),(-230,-107,26),(110,-226,43)),2,6,10⟩
/-- Rotation entry 1527 in the three-prime certificates modulo 17. -/
def o17x1527 : Panels.Entry := ⟨((-85,-230,-70),(238,-91,10),(34,62,-245)),3,1,18⟩
/-- Rotation entry 1528 in the three-prime certificates modulo 17. -/
def o17x1528 : Panels.Entry := ⟨((229,-22,-110),(-22,-254,5),(-110,5,-230)),3,4,10⟩
/-- Rotation entry 1529 in the three-prime certificates modulo 17. -/
def o17x1529 : Panels.Entry := ⟨((85,-170,-170),(226,118,-5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 1530 in the three-prime certificates modulo 17. -/
def o17x1530 : Panels.Entry := ⟨((-85,170,-170),(194,155,58),(142,-110,-181)),2,3,9⟩
/-- Rotation entry 1531 in the three-prime certificates modulo 17. -/
def o17x1531 : Panels.Entry := ⟨((-149,82,-190),(-170,85,170),(-118,-226,-5)),2,4,5⟩
/-- Rotation entry 1532 in the three-prime certificates modulo 17. -/
def o17x1532 : Panels.Entry := ⟨((-37,34,-250),(190,170,-5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 1533 in the three-prime certificates modulo 17. -/
def o17x1533 : Panels.Entry := ⟨((91,62,-230),(10,245,70),(-238,34,-85)),3,4,14⟩
/-- Rotation entry 1534 in the three-prime certificates modulo 17. -/
def o17x1534 : Panels.Entry := ⟨((-187,-110,-134),(-34,-170,187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 1535 in the three-prime certificates modulo 17. -/
def o17x1535 : Panels.Entry := ⟨((-181,58,-170),(-110,155,170),(-142,-194,85)),4,4,4⟩
/-- Rotation entry 1536 in the three-prime certificates modulo 17. -/
def o17x1536 : Panels.Entry := ⟨((-5,-50,-250),(-110,226,-43),(230,107,-26)),2,6,10⟩
/-- Rotation entry 1537 in the three-prime certificates modulo 17. -/
def o17x1537 : Panels.Entry := ⟨((255,0,0),(0,-204,-153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 1538 in the three-prime certificates modulo 17. -/
def o17x1538 : Panels.Entry := ⟨((225,0,-120),(-120,0,-225),(0,255,0)),0,0,3⟩
/-- Rotation entry 1539 in the three-prime certificates modulo 17. -/
def o17x1539 : Panels.Entry := ⟨((255,0,0),(0,-225,-120),(0,120,-225)),0,0,17⟩
/-- Rotation entry 1540 in the three-prime certificates modulo 17. -/
def o17x1540 : Panels.Entry := ⟨((5,230,110),(-190,-70,155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 1541 in the three-prime certificates modulo 17. -/
def o17x1541 : Panels.Entry := ⟨((5,190,170),(-110,155,-170),(230,70,-85)),3,0,4⟩
/-- Rotation entry 1542 in the three-prime certificates modulo 17. -/
def o17x1542 : Panels.Entry := ⟨((-5,230,110),(-170,-85,170),(190,-70,155)),4,0,7⟩
/-- Rotation entry 1543 in the three-prime certificates modulo 17. -/
def o17x1543 : Panels.Entry := ⟨((85,170,170),(-70,190,-155),(230,-5,-110)),4,0,15⟩
/-- Rotation entry 1544 in the three-prime certificates modulo 17. -/
def o17x1544 : Panels.Entry := ⟨((231,108,0),(0,0,-255),(-108,231,0)),0,1,4⟩
/-- Rotation entry 1545 in the three-prime certificates modulo 17. -/
def o17x1545 : Panels.Entry := ⟨((135,180,120),(-204,153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 1546 in the three-prime certificates modulo 17. -/
def o17x1546 : Panels.Entry := ⟨((153,0,204),(-96,-225,72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 1547 in the three-prime certificates modulo 17. -/
def o17x1547 : Panels.Entry := ⟨((177,-180,36),(36,-15,-252),(180,180,15)),0,2,11⟩
/-- Rotation entry 1548 in the three-prime certificates modulo 17. -/
def o17x1548 : Panels.Entry := ⟨((177,180,36),(-180,180,-15),(-36,-15,252)),0,2,13⟩
/-- Rotation entry 1549 in the three-prime certificates modulo 17. -/
def o17x1549 : Panels.Entry := ⟨((225,0,120),(-72,-204,135),(96,-153,-180)),0,4,2⟩
/-- Rotation entry 1550 in the three-prime certificates modulo 17. -/
def o17x1550 : Panels.Entry := ⟨((63,216,120),(-120,135,-180),(216,12,-135)),0,4,11⟩
/-- Rotation entry 1551 in the three-prime certificates modulo 17. -/
def o17x1551 : Panels.Entry := ⟨((135,120,180),(-216,63,120),(-12,216,-135)),0,4,14⟩
/-- Rotation entry 1552 in the three-prime certificates modulo 17. -/
def o17x1552 : Panels.Entry := ⟨((135,12,216),(-120,216,63),(180,135,-120)),0,5,8⟩
/-- Rotation entry 1553 in the three-prime certificates modulo 17. -/
def o17x1553 : Panels.Entry := ⟨((197,146,-70),(-50,-50,-245),(154,-203,10)),1,1,11⟩
/-- Rotation entry 1554 in the three-prime certificates modulo 17. -/
def o17x1554 : Panels.Entry := ⟨((43,250,-26),(-226,50,107),(110,5,230)),1,2,16⟩
/-- Rotation entry 1555 in the three-prime certificates modulo 17. -/
def o17x1555 : Panels.Entry := ⟨((5,110,230),(-50,226,-107),(250,43,-26)),1,5,7⟩
/-- Rotation entry 1556 in the three-prime certificates modulo 17. -/
def o17x1556 : Panels.Entry := ⟨((107,50,226),(-230,-5,110),(26,-250,43)),2,2,9⟩
/-- Rotation entry 1557 in the three-prime certificates modulo 17. -/
def o17x1557 : Panels.Entry := ⟨((59,-70,238),(70,-230,-85),(238,85,-34)),2,3,4⟩
/-- Rotation entry 1558 in the three-prime certificates modulo 17. -/
def o17x1558 : Panels.Entry := ⟨((139,70,-202),(-98,235,14),(190,70,155)),2,3,5⟩
/-- Rotation entry 1559 in the three-prime certificates modulo 17. -/
def o17x1559 : Panels.Entry := ⟨((181,-142,-110),(-58,-194,155),(170,85,170)),3,1,12⟩
/-- Rotation entry 1560 in the three-prime certificates modulo 17. -/
def o17x1560 : Panels.Entry := ⟨((85,230,70),(-238,91,-10),(-34,-62,245)),3,1,18⟩
/-- Rotation entry 1561 in the three-prime certificates modulo 17. -/
def o17x1561 : Panels.Entry := ⟨((197,-146,-70),(-50,50,-245),(154,203,10)),3,4,13⟩
/-- Rotation entry 1562 in the three-prime certificates modulo 17. -/
def o17x1562 : Panels.Entry := ⟨((235,14,-98),(-70,-155,-190),(70,-202,139)),3,5,11⟩
/-- Rotation entry 1563 in the three-prime certificates modulo 17. -/
def o17x1563 : Panels.Entry := ⟨((235,-70,-70),(-98,-190,-139),(14,-155,202)),4,2,5⟩
/-- Rotation entry 1564 in the three-prime certificates modulo 17. -/
def o17x1564 : Panels.Entry := ⟨((85,-70,230),(-34,-245,-62),(238,-10,-91)),4,2,18⟩
/-- Rotation entry 1565 in the three-prime certificates modulo 17. -/
def o17x1565 : Panels.Entry := ⟨((149,118,-170),(82,-226,-85),(190,5,170)),4,4,1⟩
/-- Rotation entry 1566 in the three-prime certificates modulo 17. -/
def o17x1566 : Panels.Entry := ⟨((229,-22,110),(-22,-254,-5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 1567 in the three-prime certificates modulo 17. -/
def o17x1567 : Panels.Entry := ⟨((85,170,170),(-170,170,-85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 1568 in the three-prime certificates modulo 17. -/
def o17x1568 : Panels.Entry := ⟨((255,0,0),(0,204,-153),(0,153,204)),0,5,0⟩
/-- Rotation entry 1569 in the three-prime certificates modulo 17. -/
def o17x1569 : Panels.Entry := ⟨((187,34,170),(170,-85,-170),(-34,-238,85)),2,4,0⟩
/-- Rotation entry 1570 in the three-prime certificates modulo 17. -/
def o17x1570 : Panels.Entry := ⟨((85,170,-170),(-238,85,-34),(34,170,187)),3,2,0⟩
/-- Rotation entry 1571 in the three-prime certificates modulo 17. -/
def o17x1571 : Panels.Entry := ⟨((-85,170,170),(-70,155,-190),(230,110,5)),1,0,13⟩
/-- Rotation entry 1572 in the three-prime certificates modulo 17. -/
def o17x1572 : Panels.Entry := ⟨((155,-190,70),(110,5,-230),(170,170,85)),2,0,15⟩
/-- Rotation entry 1573 in the three-prime certificates modulo 17. -/
def o17x1573 : Panels.Entry := ⟨((85,230,70),(170,-5,-190),(170,-110,155)),3,0,18⟩
/-- Rotation entry 1574 in the three-prime certificates modulo 17. -/
def o17x1574 : Panels.Entry := ⟨((225,120,0),(96,-180,-153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 1575 in the three-prime certificates modulo 17. -/
def o17x1575 : Panels.Entry := ⟨((15,180,180),(-252,36,-15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 1576 in the three-prime certificates modulo 17. -/
def o17x1576 : Panels.Entry := ⟨((37,166,190),(-34,-187,170),(-250,50,5)),1,1,9⟩
/-- Rotation entry 1577 in the three-prime certificates modulo 17. -/
def o17x1577 : Panels.Entry := ⟨((-85,170,170),(-226,-118,5),(82,-149,190)),1,1,10⟩
/-- Rotation entry 1578 in the three-prime certificates modulo 17. -/
def o17x1578 : Panels.Entry := ⟨((-91,62,230),(10,-245,70),(238,34,85)),1,1,12⟩
/-- Rotation entry 1579 in the three-prime certificates modulo 17. -/
def o17x1579 : Panels.Entry := ⟨((91,10,238),(-230,70,85),(-62,-245,34)),1,2,1⟩
/-- Rotation entry 1580 in the three-prime certificates modulo 17. -/
def o17x1580 : Panels.Entry := ⟨((139,190,-98),(202,-155,-14),(70,70,235)),1,2,12⟩
/-- Rotation entry 1581 in the three-prime certificates modulo 17. -/
def o17x1581 : Panels.Entry := ⟨((235,70,70),(98,-190,-139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 1582 in the three-prime certificates modulo 17. -/
def o17x1582 : Panels.Entry := ⟨((85,-170,170),(194,-58,-155),(142,181,110)),2,1,14⟩
/-- Rotation entry 1583 in the three-prime certificates modulo 17. -/
def o17x1583 : Panels.Entry := ⟨((-5,170,190),(-226,85,-82),(118,170,-149)),3,3,2⟩
/-- Rotation entry 1584 in the three-prime certificates modulo 17. -/
def o17x1584 : Panels.Entry := ⟨((235,-70,70),(-98,-190,139),(-14,155,202)),3,3,6⟩
/-- Rotation entry 1585 in the three-prime certificates modulo 17. -/
def o17x1585 : Panels.Entry := ⟨((187,170,34),(166,-190,37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 1586 in the three-prime certificates modulo 17. -/
def o17x1586 : Panels.Entry := ⟨((181,110,142),(170,-170,-85),(-58,-155,194)),3,3,10⟩
/-- Rotation entry 1587 in the three-prime certificates modulo 17. -/
def o17x1587 : Panels.Entry := ⟨((43,110,226),(-250,-5,50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 1588 in the three-prime certificates modulo 17. -/
def o17x1588 : Panels.Entry := ⟨((43,26,250),(110,-230,5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 1589 in the three-prime certificates modulo 17. -/
def o17x1589 : Panels.Entry := ⟨((-85,170,170),(170,-85,170),(170,170,-85)),1,0,0⟩
/-- Rotation entry 1590 in the three-prime certificates modulo 17. -/
def o17x1590 : Panels.Entry := ⟨((153,204,0),(204,-153,0),(0,0,-255)),0,1,0⟩
/-- Rotation entry 1591 in the three-prime certificates modulo 17. -/
def o17x1591 : Panels.Entry := ⟨((63,120,-216),(-216,135,12),(120,180,135)),0,2,10⟩
/-- Rotation entry 1592 in the three-prime certificates modulo 17. -/
def o17x1592 : Panels.Entry := ⟨((229,-110,22),(-110,-230,-5),(22,-5,-254)),1,2,14⟩
/-- Rotation entry 1593 in the three-prime certificates modulo 17. -/
def o17x1593 : Panels.Entry := ⟨((203,10,-154),(-146,-70,-197),(-50,245,-50)),3,3,15⟩
/-- Rotation entry 1594 in the three-prime certificates modulo 17. -/
def o17x1594 : Panels.Entry := ⟨((255,0,0),(0,225,-120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 1595 in the three-prime certificates modulo 17. -/
def o17x1595 : Panels.Entry := ⟨((177,-36,180),(180,-15,-180),(-36,-252,-15)),0,4,16⟩
/-- Rotation entry 1596 in the three-prime certificates modulo 17. -/
def o17x1596 : Panels.Entry := ⟨((85,-170,170),(-170,-170,-85),(-170,85,170)),2,0,0⟩
/-- Rotation entry 1597 in the three-prime certificates modulo 17. -/
def o17x1597 : Panels.Entry := ⟨((5,-230,110),(-190,70,155),(170,85,170)),3,0,8⟩
/-- Rotation entry 1598 in the three-prime certificates modulo 17. -/
def o17x1598 : Panels.Entry := ⟨((39,252,0),(252,-39,0),(0,0,255)),0,1,1⟩
/-- Rotation entry 1599 in the three-prime certificates modulo 17. -/
def o17x1599 : Panels.Entry := ⟨((15,-180,180),(-252,-36,-15),(-36,177,180)),0,1,7⟩
/-- Rotation entry 1600 in the three-prime certificates modulo 17. -/
def o17x1600 : Panels.Entry := ⟨((135,180,120),(216,-120,-63),(12,135,-216)),0,3,16⟩
/-- Rotation entry 1601 in the three-prime certificates modulo 17. -/
def o17x1601 : Panels.Entry := ⟨((203,146,50),(154,-197,-50),(-10,-70,245)),1,4,15⟩
/-- Rotation entry 1602 in the three-prime certificates modulo 17. -/
def o17x1602 : Panels.Entry := ⟨((187,34,170),(-34,-238,85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 1603 in the three-prime certificates modulo 17. -/
def o17x1603 : Panels.Entry := ⟨((85,-34,238),(-170,-187,34),(170,-170,-85)),3,5,0⟩
/-- Rotation entry 1604 in the three-prime certificates modulo 17. -/
def o17x1604 : Panels.Entry := ⟨((155,-70,-190),(-170,85,-170),(110,230,5)),1,0,14⟩
/-- Rotation entry 1605 in the three-prime certificates modulo 17. -/
def o17x1605 : Panels.Entry := ⟨((155,170,-110),(-190,170,-5),(-70,-85,-230)),2,0,2⟩
/-- Rotation entry 1606 in the three-prime certificates modulo 17. -/
def o17x1606 : Panels.Entry := ⟨((245,50,-50),(-50,250,5),(-50,-5,-250)),2,0,6⟩
/-- Rotation entry 1607 in the three-prime certificates modulo 17. -/
def o17x1607 : Panels.Entry := ⟨((85,-170,170),(-70,-190,-155),(230,5,-110)),2,0,9⟩
/-- Rotation entry 1608 in the three-prime certificates modulo 17. -/
def o17x1608 : Panels.Entry := ⟨((155,70,-190),(-170,-85,-170),(110,-230,5)),3,0,12⟩
/-- Rotation entry 1609 in the three-prime certificates modulo 17. -/
def o17x1609 : Panels.Entry := ⟨((153,0,204),(-96,225,72),(180,120,-135)),0,2,5⟩
/-- Rotation entry 1610 in the three-prime certificates modulo 17. -/
def o17x1610 : Panels.Entry := ⟨((225,120,0),(-96,180,153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 1611 in the three-prime certificates modulo 17. -/
def o17x1611 : Panels.Entry := ⟨((153,-180,96),(0,120,225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 1612 in the three-prime certificates modulo 17. -/
def o17x1612 : Panels.Entry := ⟨((235,70,70),(-98,190,139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 1613 in the three-prime certificates modulo 17. -/
def o17x1613 : Panels.Entry := ⟨((203,-10,-154),(-146,70,-197),(-50,-245,-50)),1,3,9⟩
/-- Rotation entry 1614 in the three-prime certificates modulo 17. -/
def o17x1614 : Panels.Entry := ⟨((107,50,-226),(-26,250,43),(230,5,110)),1,3,10⟩
/-- Rotation entry 1615 in the three-prime certificates modulo 17. -/
def o17x1615 : Panels.Entry := ⟨((245,62,-34),(-70,230,-85),(-10,-91,-238)),1,5,4⟩
/-- Rotation entry 1616 in the three-prime certificates modulo 17. -/
def o17x1616 : Panels.Entry := ⟨((235,-98,-14),(-70,-190,155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 1617 in the three-prime certificates modulo 17. -/
def o17x1617 : Panels.Entry := ⟨((-5,190,170),(50,-166,187),(250,37,-34)),2,5,1⟩
/-- Rotation entry 1618 in the three-prime certificates modulo 17. -/
def o17x1618 : Panels.Entry := ⟨((187,-34,-170),(-134,-187,-110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 1619 in the three-prime certificates modulo 17. -/
def o17x1619 : Panels.Entry := ⟨((245,10,-70),(34,-238,85),(-62,-91,-230)),3,1,14⟩
/-- Rotation entry 1620 in the three-prime certificates modulo 17. -/
def o17x1620 : Panels.Entry := ⟨((187,50,166),(34,-250,37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 1621 in the three-prime certificates modulo 17. -/
def o17x1621 : Panels.Entry := ⟨((107,-50,-226),(-26,-250,43),(230,-5,110)),3,3,16⟩
/-- Rotation entry 1622 in the three-prime certificates modulo 17. -/
def o17x1622 : Panels.Entry := ⟨((135,-120,180),(-216,-63,120),(-12,-216,-135)),0,1,12⟩
/-- Rotation entry 1623 in the three-prime certificates modulo 17. -/
def o17x1623 : Panels.Entry := ⟨((231,-108,0),(0,0,-255),(-108,-231,0)),0,4,1⟩
/-- Rotation entry 1624 in the three-prime certificates modulo 17. -/
def o17x1624 : Panels.Entry := ⟨((229,-22,-110),(22,254,-5),(110,-5,230)),3,4,10⟩
/-- Rotation entry 1625 in the three-prime certificates modulo 17. -/
def o17x1625 : Panels.Entry := ⟨((153,204,0),(0,0,255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 1626 in the three-prime certificates modulo 17. -/
def o17x1626 : Panels.Entry := ⟨((135,180,-120),(72,96,225),(204,-153,0)),0,1,15⟩
/-- Rotation entry 1627 in the three-prime certificates modulo 17. -/
def o17x1627 : Panels.Entry := ⟨((245,-70,-10),(-10,-70,245),(-70,-235,-70)),1,0,15⟩
/-- Rotation entry 1628 in the three-prime certificates modulo 17. -/
def o17x1628 : Panels.Entry := ⟨((245,70,-10),(-10,70,245),(-70,235,-70)),3,0,9⟩
/-- Rotation entry 1629 in the three-prime certificates modulo 17. -/
def o17x1629 : Panels.Entry := ⟨((63,-216,120),(-120,-135,-180),(216,-12,-135)),0,1,13⟩
/-- Rotation entry 1630 in the three-prime certificates modulo 17. -/
def o17x1630 : Panels.Entry := ⟨((135,-180,120),(-204,-153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 1631 in the three-prime certificates modulo 17. -/
def o17x1631 : Panels.Entry := ⟨((155,-190,-70),(-190,-106,-133),(70,133,-206)),1,5,16⟩
/-- Rotation entry 1632 in the three-prime certificates modulo 17. -/
def o17x1632 : Panels.Entry := ⟨((153,0,-204),(180,-120,135),(96,225,72)),0,3,8⟩
/-- Rotation entry 1633 in the three-prime certificates modulo 17. -/
def o17x1633 : Panels.Entry := ⟨((-5,-50,-250),(-50,-245,50),(250,-50,5)),2,0,10⟩
/-- Rotation entry 1634 in the three-prime certificates modulo 17. -/
def o17x1634 : Panels.Entry := ⟨((139,190,-98),(-70,-70,-235),(-202,155,14)),1,2,12⟩
/-- Rotation entry 1635 in the three-prime certificates modulo 17. -/
def o17x1635 : Panels.Entry := ⟨((-5,250,50),(-230,-26,107),(110,-43,226)),2,5,12⟩
/-- Rotation entry 1636 in the three-prime certificates modulo 17. -/
def o17x1636 : Panels.Entry := ⟨((187,34,-170),(170,-85,170),(34,238,85)),1,4,0⟩
/-- Rotation entry 1637 in the three-prime certificates modulo 17. -/
def o17x1637 : Panels.Entry := ⟨((43,-110,226),(-250,5,50),(26,230,107)),1,3,11⟩
/-- Rotation entry 1638 in the three-prime certificates modulo 17. -/
def o17x1638 : Panels.Entry := ⟨((5,-190,170),(-110,-155,-170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 1639 in the three-prime certificates modulo 17. -/
def o17x1639 : Panels.Entry := ⟨((135,-180,-120),(72,-96,225),(204,153,0)),0,4,9⟩
/-- Rotation entry 1640 in the three-prime certificates modulo 17. -/
def o17x1640 : Panels.Entry := ⟨((43,-250,-26),(-226,-50,107),(110,-5,230)),3,2,10⟩
/-- Rotation entry 1641 in the three-prime certificates modulo 17. -/
def o17x1641 : Panels.Entry := ⟨((135,216,-12),(-180,120,135),(-120,63,-216)),0,5,7⟩
/-- Rotation entry 1642 in the three-prime certificates modulo 17. -/
def o17x1642 : Panels.Entry := ⟨((245,50,50),(70,-197,-146),(-10,-154,203)),1,5,5⟩
/-- Rotation entry 1643 in the three-prime certificates modulo 17. -/
def o17x1643 : Panels.Entry := ⟨((37,250,-34),(-190,5,-170),(-166,50,187)),2,2,4⟩
/-- Rotation entry 1644 in the three-prime certificates modulo 17. -/
def o17x1644 : Panels.Entry := ⟨((133,70,206),(190,-155,-70),(106,190,-133)),2,3,8⟩
/-- Rotation entry 1645 in the three-prime certificates modulo 17. -/
def o17x1645 : Panels.Entry := ⟨((187,-50,-166),(-170,-5,-190),(34,250,-37)),2,3,18⟩
/-- Rotation entry 1646 in the three-prime certificates modulo 17. -/
def o17x1646 : Panels.Entry := ⟨((-5,190,170),(-250,-37,34),(-50,166,-187)),2,5,1⟩
/-- Rotation entry 1647 in the three-prime certificates modulo 17. -/
def o17x1647 : Panels.Entry := ⟨((155,-14,-202),(70,-235,70),(190,98,139)),3,5,9⟩
/-- Rotation entry 1648 in the three-prime certificates modulo 17. -/
def o17x1648 : Panels.Entry := ⟨((135,180,-120),(-120,180,135),(-180,15,-180)),0,0,15⟩
/-- Rotation entry 1649 in the three-prime certificates modulo 17. -/
def o17x1649 : Panels.Entry := ⟨((85,170,-170),(-230,5,-110),(70,-190,-155)),3,0,16⟩
/-- Rotation entry 1650 in the three-prime certificates modulo 17. -/
def o17x1650 : Panels.Entry := ⟨((225,-96,72),(0,-153,-204),(-120,-180,135)),0,5,9⟩
/-- Rotation entry 1651 in the three-prime certificates modulo 17. -/
def o17x1651 : Panels.Entry := ⟨((15,252,36),(180,15,-180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 1652 in the three-prime certificates modulo 17. -/
def o17x1652 : Panels.Entry := ⟨((85,-170,170),(-82,149,190),(226,118,5)),2,1,9⟩
/-- Rotation entry 1653 in the three-prime certificates modulo 17. -/
def o17x1653 : Panels.Entry := ⟨((229,110,22),(-110,230,-5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 1654 in the three-prime certificates modulo 17. -/
def o17x1654 : Panels.Entry := ⟨((-135,180,120),(-12,135,-216),(216,120,63)),0,2,9⟩
/-- Rotation entry 1655 in the three-prime certificates modulo 17. -/
def o17x1655 : Panels.Entry := ⟨((-85,170,170),(194,155,-58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 1656 in the three-prime certificates modulo 17. -/
def o17x1656 : Panels.Entry := ⟨((203,-146,50),(154,197,-50),(-10,70,245)),3,1,9⟩
/-- Rotation entry 1657 in the three-prime certificates modulo 17. -/
def o17x1657 : Panels.Entry := ⟨((43,-26,250),(110,230,5),(226,-107,-50)),1,1,14⟩
/-- Rotation entry 1658 in the three-prime certificates modulo 17. -/
def o17x1658 : Panels.Entry := ⟨((177,36,180),(180,15,-180),(-36,252,-15)),0,1,10⟩
/-- Rotation entry 1659 in the three-prime certificates modulo 17. -/
def o17x1659 : Panels.Entry := ⟨((225,0,120),(-72,204,135),(96,153,-180)),0,1,2⟩
/-- Rotation entry 1660 in the three-prime certificates modulo 17. -/
def o17x1660 : Panels.Entry := ⟨((85,-170,-170),(-238,-85,-34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 1661 in the three-prime certificates modulo 17. -/
def o17x1661 : Panels.Entry := ⟨((187,-34,170),(-34,238,85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 1662 in the three-prime certificates modulo 17. -/
def o17x1662 : Panels.Entry := ⟨((85,-170,-170),(-230,-5,-110),(70,190,-155)),1,0,10⟩
/-- Rotation entry 1663 in the three-prime certificates modulo 17. -/
def o17x1663 : Panels.Entry := ⟨((85,-230,-70),(-170,-110,155),(170,5,190)),2,0,18⟩
/-- Rotation entry 1664 in the three-prime certificates modulo 17. -/
def o17x1664 : Panels.Entry := ⟨((155,-170,110),(-70,85,230),(190,170,-5)),3,0,3⟩
/-- Rotation entry 1665 in the three-prime certificates modulo 17. -/
def o17x1665 : Panels.Entry := ⟨((155,-170,-110),(-190,-170,-5),(-70,85,-230)),4,0,2⟩
/-- Rotation entry 1666 in the three-prime certificates modulo 17. -/
def o17x1666 : Panels.Entry := ⟨((63,-216,120),(120,135,180),(216,-12,-135)),0,1,13⟩
/-- Rotation entry 1667 in the three-prime certificates modulo 17. -/
def o17x1667 : Panels.Entry := ⟨((153,-96,-180),(-204,-72,-135),(0,-225,120)),0,1,18⟩
/-- Rotation entry 1668 in the three-prime certificates modulo 17. -/
def o17x1668 : Panels.Entry := ⟨((231,0,108),(0,255,0),(108,0,-231)),0,2,3⟩
/-- Rotation entry 1669 in the three-prime certificates modulo 17. -/
def o17x1669 : Panels.Entry := ⟨((63,-120,-216),(-216,-135,12),(120,-180,135)),0,2,16⟩
/-- Rotation entry 1670 in the three-prime certificates modulo 17. -/
def o17x1670 : Panels.Entry := ⟨((135,-204,-72),(-180,-153,96),(120,0,225)),0,5,3⟩
/-- Rotation entry 1671 in the three-prime certificates modulo 17. -/
def o17x1671 : Panels.Entry := ⟨((15,36,-252),(-180,-177,-36),(180,-180,-15)),0,5,14⟩
/-- Rotation entry 1672 in the three-prime certificates modulo 17. -/
def o17x1672 : Panels.Entry := ⟨((225,96,-72),(0,153,204),(120,-180,135)),0,5,16⟩
/-- Rotation entry 1673 in the three-prime certificates modulo 17. -/
def o17x1673 : Panels.Entry := ⟨((135,-216,-12),(-180,-120,135),(-120,-63,-216)),0,6,5⟩
/-- Rotation entry 1674 in the three-prime certificates modulo 17. -/
def o17x1674 : Panels.Entry := ⟨((245,-10,-70),(34,238,85),(-62,91,-230)),1,4,12⟩
/-- Rotation entry 1675 in the three-prime certificates modulo 17. -/
def o17x1675 : Panels.Entry := ⟨((235,70,-70),(-98,190,-139),(14,155,202)),2,2,7⟩
/-- Rotation entry 1676 in the three-prime certificates modulo 17. -/
def o17x1676 : Panels.Entry := ⟨((43,-110,-226),(26,230,-107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 1677 in the three-prime certificates modulo 17. -/
def o17x1677 : Panels.Entry := ⟨((91,10,-238),(-62,-245,-34),(230,-70,85)),2,3,1⟩
/-- Rotation entry 1678 in the three-prime certificates modulo 17. -/
def o17x1678 : Panels.Entry := ⟨((245,-34,-62),(10,238,-91),(70,85,230)),2,5,2⟩
/-- Rotation entry 1679 in the three-prime certificates modulo 17. -/
def o17x1679 : Panels.Entry := ⟨((155,-58,-194),(-110,181,-142),(170,170,85)),2,5,8⟩
/-- Rotation entry 1680 in the three-prime certificates modulo 17. -/
def o17x1680 : Panels.Entry := ⟨((235,98,-14),(-70,190,155),(-70,139,-202)),3,6,16⟩
/-- Rotation entry 1681 in the three-prime certificates modulo 17. -/
def o17x1681 : Panels.Entry := ⟨((187,170,-34),(50,-5,250),(166,-190,-37)),4,2,8⟩
/-- Rotation entry 1682 in the three-prime certificates modulo 17. -/
def o17x1682 : Panels.Entry := ⟨((91,-10,-238),(-62,245,-34),(230,70,85)),4,3,4⟩
/-- Rotation entry 1683 in the three-prime certificates modulo 17. -/
def o17x1683 : Panels.Entry := ⟨((107,-26,-230),(-226,43,-110),(50,250,-5)),4,4,8⟩
/-- Rotation entry 1684 in the three-prime certificates modulo 17. -/
def o17x1684 : Panels.Entry := ⟨((85,-238,-34),(-230,-91,62),(-70,10,-245)),4,5,5⟩
/-- Rotation entry 1685 in the three-prime certificates modulo 17. -/
def o17x1685 : Panels.Entry := ⟨((245,70,10),(-50,197,-154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 1686 in the three-prime certificates modulo 17. -/
def o17x1686 : Panels.Entry := ⟨((135,-180,-120),(-120,-180,135),(-180,-15,-180)),0,0,9⟩
/-- Rotation entry 1687 in the three-prime certificates modulo 17. -/
def o17x1687 : Panels.Entry := ⟨((177,-180,36),(-180,-180,-15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 1688 in the three-prime certificates modulo 17. -/
def o17x1688 : Panels.Entry := ⟨((177,180,36),(36,15,-252),(180,-180,15)),0,2,13⟩
/-- Rotation entry 1689 in the three-prime certificates modulo 17. -/
def o17x1689 : Panels.Entry := ⟨((225,-120,0),(-96,-180,153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 1690 in the three-prime certificates modulo 17. -/
def o17x1690 : Panels.Entry := ⟨((153,180,96),(0,-120,225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 1691 in the three-prime certificates modulo 17. -/
def o17x1691 : Panels.Entry := ⟨((153,96,-180),(-204,72,-135),(0,225,120)),0,4,17⟩
/-- Rotation entry 1692 in the three-prime certificates modulo 17. -/
def o17x1692 : Panels.Entry := ⟨((135,-12,216),(-120,-216,63),(180,-135,-120)),0,6,6⟩
/-- Rotation entry 1693 in the three-prime certificates modulo 17. -/
def o17x1693 : Panels.Entry := ⟨((235,-14,-98),(-70,155,-190),(70,202,139)),1,6,13⟩
/-- Rotation entry 1694 in the three-prime certificates modulo 17. -/
def o17x1694 : Panels.Entry := ⟨((181,58,170),(110,155,-170),(142,-194,-85)),2,1,1⟩
/-- Rotation entry 1695 in the three-prime certificates modulo 17. -/
def o17x1695 : Panels.Entry := ⟨((197,-154,-50),(70,10,245),(-146,-203,50)),2,1,7⟩
/-- Rotation entry 1696 in the three-prime certificates modulo 17. -/
def o17x1696 : Panels.Entry := ⟨((139,-70,202),(98,235,14),(190,-70,-155)),3,2,8⟩
/-- Rotation entry 1697 in the three-prime certificates modulo 17. -/
def o17x1697 : Panels.Entry := ⟨((155,-194,-58),(-170,-85,-170),(-110,-142,181)),3,6,8⟩
/-- Rotation entry 1698 in the three-prime certificates modulo 17. -/
def o17x1698 : Panels.Entry := ⟨((155,190,-70),(-190,106,-133),(70,-133,-206)),3,6,10⟩
/-- Rotation entry 1699 in the three-prime certificates modulo 17. -/
def o17x1699 : Panels.Entry := ⟨((139,-70,-202),(-98,-235,14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 1700 in the three-prime certificates modulo 17. -/
def o17x1700 : Panels.Entry := ⟨((235,70,-70),(70,10,245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 1701 in the three-prime certificates modulo 17. -/
def o17x1701 : Panels.Entry := ⟨((245,-50,-50),(-50,-250,5),(-50,5,-250)),4,0,8⟩
/-- Rotation entry 1702 in the three-prime certificates modulo 17. -/
def o17x1702 : Panels.Entry := ⟨((-5,50,-250),(-50,245,50),(250,50,5)),4,0,16⟩
/-- Rotation entry 1703 in the three-prime certificates modulo 17. -/
def o17x1703 : Panels.Entry := ⟨((85,230,-70),(-170,110,155),(170,-5,190)),4,0,17⟩
/-- Rotation entry 1704 in the three-prime certificates modulo 17. -/
def o17x1704 : Panels.Entry := ⟨((15,-36,-252),(-180,177,-36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 1705 in the three-prime certificates modulo 17. -/
def o17x1705 : Panels.Entry := ⟨((85,70,230),(34,-245,62),(238,10,-91)),2,2,17⟩
/-- Rotation entry 1706 in the three-prime certificates modulo 17. -/
def o17x1706 : Panels.Entry := ⟨((245,-62,-34),(-70,-230,-85),(-10,91,-238)),3,6,1⟩
/-- Rotation entry 1707 in the three-prime certificates modulo 17. -/
def o17x1707 : Panels.Entry := ⟨((43,110,-226),(26,-230,-107),(250,5,50)),4,2,14⟩
/-- Rotation entry 1708 in the three-prime certificates modulo 17. -/
def o17x1708 : Panels.Entry := ⟨((-5,-190,170),(50,166,187),(250,-37,-34)),4,6,4⟩
/-- Rotation entry 1709 in the three-prime certificates modulo 17. -/
def o17x1709 : Panels.Entry := ⟨((235,-70,-70),(70,-10,245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 1710 in the three-prime certificates modulo 17. -/
def o17x1710 : Panels.Entry := ⟨((153,-204,0),(0,0,255),(-204,-153,0)),0,4,0⟩
/-- Rotation entry 1711 in the three-prime certificates modulo 17. -/
def o17x1711 : Panels.Entry := ⟨((-15,-180,-180),(-180,135,-120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 1712 in the three-prime certificates modulo 17. -/
def o17x1712 : Panels.Entry := ⟨((15,-180,-180),(-252,-36,15),(36,-177,180)),0,1,8⟩
/-- Rotation entry 1713 in the three-prime certificates modulo 17. -/
def o17x1713 : Panels.Entry := ⟨((135,-120,-180),(12,216,-135),(-216,-63,-120)),0,1,11⟩
/-- Rotation entry 1714 in the three-prime certificates modulo 17. -/
def o17x1714 : Panels.Entry := ⟨((135,12,-216),(180,135,120),(120,-216,63)),0,6,7⟩
/-- Rotation entry 1715 in the three-prime certificates modulo 17. -/
def o17x1715 : Panels.Entry := ⟨((139,-190,-98),(-70,70,-235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 1716 in the three-prime certificates modulo 17. -/
def o17x1716 : Panels.Entry := ⟨((85,34,238),(-170,187,34),(170,170,-85)),1,6,0⟩
/-- Rotation entry 1717 in the three-prime certificates modulo 17. -/
def o17x1717 : Panels.Entry := ⟨((5,-250,-50),(-250,5,-50),(50,50,-245)),2,0,12⟩
/-- Rotation entry 1718 in the three-prime certificates modulo 17. -/
def o17x1718 : Panels.Entry := ⟨((-5,-190,-170),(-230,-70,85),(-110,155,-170)),3,0,4⟩
/-- Rotation entry 1719 in the three-prime certificates modulo 17. -/
def o17x1719 : Panels.Entry := ⟨((5,-50,-250),(50,-245,50),(250,50,-5)),3,0,15⟩
/-- Rotation entry 1720 in the three-prime certificates modulo 17. -/
def o17x1720 : Panels.Entry := ⟨((-15,-36,-252),(180,177,-36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 1721 in the three-prime certificates modulo 17. -/
def o17x1721 : Panels.Entry := ⟨((149,-118,-170),(82,226,-85),(190,-5,170)),2,1,4⟩
/-- Rotation entry 1722 in the three-prime certificates modulo 17. -/
def o17x1722 : Panels.Entry := ⟨((85,70,230),(-34,245,-62),(238,10,-91)),2,2,17⟩
/-- Rotation entry 1723 in the three-prime certificates modulo 17. -/
def o17x1723 : Panels.Entry := ⟨((5,-190,-170),(-110,-155,170),(-230,70,-85)),2,0,1⟩
/-- Rotation entry 1724 in the three-prime certificates modulo 17. -/
def o17x1724 : Panels.Entry := ⟨((225,-72,96),(120,135,-180),(0,-204,-153)),0,6,14⟩
/-- Rotation entry 1725 in the three-prime certificates modulo 17. -/
def o17x1725 : Panels.Entry := ⟨((37,-250,-34),(-190,-5,-170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 1726 in the three-prime certificates modulo 17. -/
def o17x1726 : Panels.Entry := ⟨((-5,-170,190),(-226,-85,-82),(118,-170,-149)),1,3,2⟩
/-- Rotation entry 1727 in the three-prime certificates modulo 17. -/
def o17x1727 : Panels.Entry := ⟨((-15,180,-180),(-180,-135,-120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 1728 in the three-prime certificates modulo 17. -/
def o17x1728 : Panels.Entry := ⟨((181,58,-170),(110,155,170),(-142,194,-85)),1,1,1⟩
/-- Rotation entry 1729 in the three-prime certificates modulo 17. -/
def o17x1729 : Panels.Entry := ⟨((197,-154,50),(146,203,50),(70,10,-245)),1,1,8⟩
/-- Rotation entry 1730 in the three-prime certificates modulo 17. -/
def o17x1730 : Panels.Entry := ⟨((85,82,-226),(-170,-149,-118),(-170,190,5)),2,6,17⟩
/-- Rotation entry 1731 in the three-prime certificates modulo 17. -/
def o17x1731 : Panels.Entry := ⟨((5,250,-50),(110,43,226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 1732 in the three-prime certificates modulo 17. -/
def o17x1732 : Panels.Entry := ⟨((225,96,72),(0,153,-204),(-120,180,135)),0,6,15⟩
/-- Rotation entry 1733 in the three-prime certificates modulo 17. -/
def o17x1733 : Panels.Entry := ⟨((229,-110,-22),(110,230,-5),(-22,5,-254)),2,3,13⟩
/-- Rotation entry 1734 in the three-prime certificates modulo 17. -/
def o17x1734 : Panels.Entry := ⟨((245,-70,10),(-50,-197,-154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 1735 in the three-prime certificates modulo 17. -/
def o17x1735 : Panels.Entry := ⟨((-5,-250,50),(-230,26,107),(110,43,226)),4,6,14⟩
/-- Rotation entry 1736 in the three-prime certificates modulo 17. -/
def o17x1736 : Panels.Entry := ⟨((-5,-190,-170),(-226,82,-85),(-118,-149,170)),3,1,4⟩
/-- Rotation entry 1737 in the three-prime certificates modulo 17. -/
def o17x1737 : Panels.Entry := ⟨((-85,-170,170),(-70,-155,-190),(230,-110,5)),3,0,11⟩
/-- Rotation entry 1738 in the three-prime certificates modulo 17. -/
def o17x1738 : Panels.Entry := ⟨((15,-252,36),(180,-15,-180),(180,36,177)),0,6,16⟩
/-- Rotation entry 1739 in the three-prime certificates modulo 17. -/
def o17x1739 : Panels.Entry := ⟨((153,-204,0),(204,153,0),(0,0,-255)),0,4,0⟩
/-- Rotation entry 1740 in the three-prime certificates modulo 17. -/
def o17x1740 : Panels.Entry := ⟨((85,34,-238),(170,170,85),(170,-187,34)),2,5,0⟩
/-- Rotation entry 1741 in the three-prime certificates modulo 17. -/
def o17x1741 : Panels.Entry := ⟨((-5,-110,-230),(-190,155,-70),(-170,-170,85)),1,0,7⟩
/-- Rotation entry 1742 in the three-prime certificates modulo 17. -/
def o17x1742 : Panels.Entry := ⟨((-39,0,-252),(-252,0,39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 1743 in the three-prime certificates modulo 17. -/
def o17x1743 : Panels.Entry := ⟨((153,0,-204),(180,120,135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 1744 in the three-prime certificates modulo 17. -/
def o17x1744 : Panels.Entry := ⟨((135,-180,120),(216,120,-63),(12,-135,-216)),0,3,10⟩
/-- Rotation entry 1745 in the three-prime certificates modulo 17. -/
def o17x1745 : Panels.Entry := ⟨((-135,-72,-204),(-180,-96,153),(120,-225,0)),0,6,1⟩
/-- Rotation entry 1746 in the three-prime certificates modulo 17. -/
def o17x1746 : Panels.Entry := ⟨((225,-96,-72),(0,-153,204),(120,180,135)),0,6,10⟩
/-- Rotation entry 1747 in the three-prime certificates modulo 17. -/
def o17x1747 : Panels.Entry := ⟨((-85,34,-238),(70,245,10),(230,-62,-91)),3,5,6⟩
/-- Rotation entry 1748 in the three-prime certificates modulo 17. -/
def o17x1748 : Panels.Entry := ⟨((85,-238,34),(-70,10,245),(-230,-91,-62)),3,6,6⟩
/-- Rotation entry 1749 in the three-prime certificates modulo 17. -/
def o17x1749 : Panels.Entry := ⟨((203,-50,-146),(10,245,-70),(-154,-50,-197)),4,2,13⟩
/-- Rotation entry 1750 in the three-prime certificates modulo 17. -/
def o17x1750 : Panels.Entry := ⟨((-85,-170,-170),(142,110,-181),(194,-155,58)),4,3,15⟩
/-- Rotation entry 1751 in the three-prime certificates modulo 17. -/
def o17x1751 : Panels.Entry := ⟨((187,50,-166),(-170,5,-190),(34,-250,-37)),4,3,17⟩
/-- Rotation entry 1752 in the three-prime certificates modulo 17. -/
def o17x1752 : Panels.Entry := ⟨((-5,-226,-118),(-190,82,-149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 1753 in the three-prime certificates modulo 17. -/
def o17x1753 : Panels.Entry := ⟨((155,58,-194),(-110,-181,-142),(170,-170,85)),4,6,6⟩
/-- Rotation entry 1754 in the three-prime certificates modulo 17. -/
def o17x1754 : Panels.Entry := ⟨((-153,0,-204),(0,255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 1755 in the three-prime certificates modulo 17. -/
def o17x1755 : Panels.Entry := ⟨((-135,-180,-120),(-204,153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 1756 in the three-prime certificates modulo 17. -/
def o17x1756 : Panels.Entry := ⟨((-139,-190,-98),(-202,155,-14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 1757 in the three-prime certificates modulo 17. -/
def o17x1757 : Panels.Entry := ⟨((-85,-70,-230),(-170,190,5),(-170,-155,110)),2,0,17⟩
/-- Rotation entry 1758 in the three-prime certificates modulo 17. -/
def o17x1758 : Panels.Entry := ⟨((-135,-12,-216),(180,135,-120),(120,-216,-63)),0,5,8⟩
/-- Rotation entry 1759 in the three-prime certificates modulo 17. -/
def o17x1759 : Panels.Entry := ⟨((-85,-34,-238),(230,62,-91),(70,-245,10)),1,6,8⟩
/-- Rotation entry 1760 in the three-prime certificates modulo 17. -/
def o17x1760 : Panels.Entry := ⟨((-85,-194,-142),(-170,-58,181),(-170,155,-110)),3,5,17⟩
/-- Rotation entry 1761 in the three-prime certificates modulo 17. -/
def o17x1761 : Panels.Entry := ⟨((-85,82,-226),(170,190,5),(170,-149,-118)),3,6,17⟩
/-- Rotation entry 1762 in the three-prime certificates modulo 17. -/
def o17x1762 : Panels.Entry := ⟨((5,-250,50),(50,50,245),(-250,5,50)),1,0,11⟩
/-- Rotation entry 1763 in the three-prime certificates modulo 17. -/
def o17x1763 : Panels.Entry := ⟨((155,-202,14),(190,139,-98),(70,70,235)),1,5,12⟩
/-- Rotation entry 1764 in the three-prime certificates modulo 17. -/
def o17x1764 : Panels.Entry := ⟨((135,-120,-180),(204,0,153),(-72,-225,96)),0,3,11⟩
/-- Rotation entry 1765 in the three-prime certificates modulo 17. -/
def o17x1765 : Panels.Entry := ⟨((5,170,-190),(250,34,37),(50,-187,-166)),1,5,2⟩
/-- Rotation entry 1766 in the three-prime certificates modulo 17. -/
def o17x1766 : Panels.Entry := ⟨((-85,-34,-238),(70,-245,10),(230,62,-91)),1,6,8⟩
/-- Rotation entry 1767 in the three-prime certificates modulo 17. -/
def o17x1767 : Panels.Entry := ⟨((15,-180,-180),(180,-120,135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 1768 in the three-prime certificates modulo 17. -/
def o17x1768 : Panels.Entry := ⟨((-85,-170,170),(170,85,170),(170,-170,-85)),3,0,0⟩
/-- Rotation entry 1769 in the three-prime certificates modulo 17. -/
def o17x1769 : Panels.Entry := ⟨((187,-110,134),(-34,170,187),(-170,-155,110)),2,3,17⟩
/-- Rotation entry 1770 in the three-prime certificates modulo 17. -/
def o17x1770 : Panels.Entry := ⟨((-15,-36,-252),(-180,180,-15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 1771 in the three-prime certificates modulo 17. -/
def o17x1771 : Panels.Entry := ⟨((155,170,110),(-58,170,-181),(194,-85,-142)),1,3,3⟩
/-- Rotation entry 1772 in the three-prime certificates modulo 17. -/
def o17x1772 : Panels.Entry := ⟨((-5,-230,-110),(-254,-5,22),(-22,110,-229)),1,3,6⟩
/-- Rotation entry 1773 in the three-prime certificates modulo 17. -/
def o17x1773 : Panels.Entry := ⟨((245,-34,62),(-10,-238,-91),(70,85,-230)),1,6,3⟩
/-- Rotation entry 1774 in the three-prime certificates modulo 17. -/
def o17x1774 : Panels.Entry := ⟨((187,-34,-170),(170,85,170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 1775 in the three-prime certificates modulo 17. -/
def o17x1775 : Panels.Entry := ⟨((139,-98,-190),(202,-14,155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 1776 in the three-prime certificates modulo 17. -/
def o17x1776 : Panels.Entry := ⟨((-5,190,-170),(-230,70,85),(-110,-155,-170)),1,0,1⟩
/-- Rotation entry 1777 in the three-prime certificates modulo 17. -/
def o17x1777 : Panels.Entry := ⟨((135,120,-180),(204,0,153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 1778 in the three-prime certificates modulo 17. -/
def o17x1778 : Panels.Entry := ⟨((-15,36,-252),(-180,-180,-15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 1779 in the three-prime certificates modulo 17. -/
def o17x1779 : Panels.Entry := ⟨((135,204,-72),(-180,153,96),(120,0,225)),0,6,3⟩
/-- Rotation entry 1780 in the three-prime certificates modulo 17. -/
def o17x1780 : Panels.Entry := ⟨((229,22,-110),(22,-254,-5),(110,5,230)),1,1,16⟩
/-- Rotation entry 1781 in the three-prime certificates modulo 17. -/
def o17x1781 : Panels.Entry := ⟨((-5,230,-110),(-254,5,22),(-22,-110,-229)),3,3,8⟩
/-- Rotation entry 1782 in the three-prime certificates modulo 17. -/
def o17x1782 : Panels.Entry := ⟨((-139,-202,-70),(-98,-14,235),(190,-155,70)),1,1,7⟩
/-- Rotation entry 1783 in the three-prime certificates modulo 17. -/
def o17x1783 : Panels.Entry := ⟨((-37,-250,-34),(-190,5,170),(166,-50,187)),1,3,4⟩
/-- Rotation entry 1784 in the three-prime certificates modulo 17. -/
def o17x1784 : Panels.Entry := ⟨((155,14,-202),(70,235,70),(190,-98,139)),1,6,15⟩
/-- Rotation entry 1785 in the three-prime certificates modulo 17. -/
def o17x1785 : Panels.Entry := ⟨((197,70,-146),(154,-10,203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 1786 in the three-prime certificates modulo 17. -/
def o17x1786 : Panels.Entry := ⟨((5,-170,-190),(230,85,-70),(110,-170,155)),3,0,2⟩
/-- Rotation entry 1787 in the three-prime certificates modulo 17. -/
def o17x1787 : Panels.Entry := ⟨((181,-110,142),(170,170,-85),(-58,155,194)),1,3,16⟩
/-- Rotation entry 1788 in the three-prime certificates modulo 17. -/
def o17x1788 : Panels.Entry := ⟨((-5,-110,230),(-250,-43,-26),(50,-226,-107)),2,6,8⟩
/-- Rotation entry 1789 in the three-prime certificates modulo 17. -/
def o17x1789 : Panels.Entry := ⟨((107,-50,226),(-230,5,110),(26,250,43)),4,2,15⟩
/-- Rotation entry 1790 in the three-prime certificates modulo 17. -/
def o17x1790 : Panels.Entry := ⟨((-135,-180,120),(12,135,216),(216,-120,63)),0,2,15⟩
/-- Rotation entry 1791 in the three-prime certificates modulo 17. -/
def o17x1791 : Panels.Entry := ⟨((-187,-166,-50),(-34,-37,250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 1792 in the three-prime certificates modulo 17. -/
def o17x1792 : Panels.Entry := ⟨((-85,-238,34),(-170,85,170),(-170,34,-187)),2,6,0⟩
/-- Rotation entry 1793 in the three-prime certificates modulo 17. -/
def o17x1793 : Panels.Entry := ⟨((91,-230,62),(-10,-70,-245),(-238,-85,34)),2,3,16⟩
/-- Rotation entry 1794 in the three-prime certificates modulo 17. -/
def o17x1794 : Panels.Entry := ⟨((155,170,110),(-70,-85,230),(190,-170,-5)),1,0,3⟩
/-- Rotation entry 1795 in the three-prime certificates modulo 17. -/
def o17x1795 : Panels.Entry := ⟨((231,0,108),(0,-255,0),(108,0,-231)),0,2,3⟩
/-- Rotation entry 1796 in the three-prime certificates modulo 17. -/
def o17x1796 : Panels.Entry := ⟨((63,216,120),(120,-135,180),(216,12,-135)),0,4,11⟩
/-- Rotation entry 1797 in the three-prime certificates modulo 17. -/
def o17x1797 : Panels.Entry := ⟨((107,26,-230),(-226,-43,-110),(50,-250,-5)),2,1,6⟩
/-- Rotation entry 1798 in the three-prime certificates modulo 17. -/
def o17x1798 : Panels.Entry := ⟨((187,-170,-34),(50,5,250),(166,190,-37)),2,2,6⟩
/-- Rotation entry 1799 in the three-prime certificates modulo 17. -/
def o17x1799 : Panels.Entry := ⟨((85,238,-34),(-230,91,62),(-70,-10,-245)),2,6,7⟩
/-- Rotation entry 1800 in the three-prime certificates modulo 17. -/
def o17x1800 : Panels.Entry := ⟨((245,34,-62),(10,-238,-91),(70,-85,230)),4,6,2⟩
/-- Rotation entry 1801 in the three-prime certificates modulo 17. -/
def o17x1801 : Panels.Entry := ⟨((5,250,-50),(-250,-5,-50),(50,-50,-245)),4,0,14⟩
/-- Rotation entry 1802 in the three-prime certificates modulo 17. -/
def o17x1802 : Panels.Entry := ⟨((15,180,-180),(-252,36,15),(36,177,180)),0,4,6⟩
/-- Rotation entry 1803 in the three-prime certificates modulo 17. -/
def o17x1803 : Panels.Entry := ⟨((135,120,-180),(12,-216,-135),(-216,63,-120)),0,4,13⟩
/-- Rotation entry 1804 in the three-prime certificates modulo 17. -/
def o17x1804 : Panels.Entry := ⟨((135,-12,-216),(180,-135,120),(120,216,63)),0,5,5⟩
/-- Rotation entry 1805 in the three-prime certificates modulo 17. -/
def o17x1805 : Panels.Entry := ⟨((225,72,96),(120,-135,-180),(0,204,-153)),0,5,12⟩
/-- Rotation entry 1806 in the three-prime certificates modulo 17. -/
def o17x1806 : Panels.Entry := ⟨((203,50,-146),(10,-245,-70),(-154,50,-197)),2,2,11⟩
/-- Rotation entry 1807 in the three-prime certificates modulo 17. -/
def o17x1807 : Panels.Entry := ⟨((197,-70,-146),(154,10,203),(50,245,-50)),2,3,10⟩
/-- Rotation entry 1808 in the three-prime certificates modulo 17. -/
def o17x1808 : Panels.Entry := ⟨((-37,250,-34),(-190,-5,170),(166,50,187)),3,3,1⟩
/-- Rotation entry 1809 in the three-prime certificates modulo 17. -/
def o17x1809 : Panels.Entry := ⟨((-139,202,-70),(-98,14,235),(190,155,70)),3,4,5⟩
/-- Rotation entry 1810 in the three-prime certificates modulo 17. -/
def o17x1810 : Panels.Entry := ⟨((229,110,-22),(110,-230,-5),(-22,-5,-254)),4,3,11⟩
/-- Rotation entry 1811 in the three-prime certificates modulo 17. -/
def o17x1811 : Panels.Entry := ⟨((187,110,134),(-34,-170,187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 1812 in the three-prime certificates modulo 17. -/
def o17x1812 : Panels.Entry := ⟨((-135,180,120),(12,-135,216),(216,120,63)),0,2,9⟩
/-- Rotation entry 1813 in the three-prime certificates modulo 17. -/
def o17x1813 : Panels.Entry := ⟨((-85,170,-170),(142,-110,-181),(194,155,58)),2,3,9⟩
/-- Rotation entry 1814 in the three-prime certificates modulo 17. -/
def o17x1814 : Panels.Entry := ⟨((91,230,62),(-10,70,-245),(-238,85,34)),4,3,10⟩
/-- Rotation entry 1815 in the three-prime certificates modulo 17. -/
def o17x1815 : Panels.Entry := ⟨((-187,166,-50),(-34,37,250),(170,190,-5)),4,4,18⟩
/-- Rotation entry 1816 in the three-prime certificates modulo 17. -/
def o17x1816 : Panels.Entry := ⟨((-5,110,230),(-250,43,-26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 1817 in the three-prime certificates modulo 17. -/
def o17x1817 : Panels.Entry := ⟨((5,250,50),(50,-50,245),(-250,-5,50)),3,0,13⟩
/-- Rotation entry 1818 in the three-prime certificates modulo 17. -/
def o17x1818 : Panels.Entry := ⟨((5,50,-250),(50,245,50),(250,-50,-5)),1,0,9⟩
/-- Rotation entry 1819 in the three-prime certificates modulo 17. -/
def o17x1819 : Panels.Entry := ⟨((-15,36,-252),(180,-177,-36),(180,180,15)),0,5,11⟩
/-- Rotation entry 1820 in the three-prime certificates modulo 17. -/
def o17x1820 : Panels.Entry := ⟨((5,190,-170),(-110,155,170),(-230,-70,-85)),4,0,4⟩
/-- Rotation entry 1821 in the three-prime certificates modulo 17. -/
def o17x1821 : Panels.Entry := ⟨((-85,238,34),(-170,-85,170),(-170,-34,-187)),4,5,0⟩
/-- Rotation entry 1822 in the three-prime certificates modulo 17. -/
def o17x1822 : Panels.Entry := ⟨((-139,190,-98),(-202,-155,-14),(70,-70,-235)),4,3,13⟩
/-- Rotation entry 1823 in the three-prime certificates modulo 17. -/
def o17x1823 : Panels.Entry := ⟨((5,170,-190),(230,-85,-70),(110,170,155)),1,0,2⟩
/-- Rotation entry 1824 in the three-prime certificates modulo 17. -/
def o17x1824 : Panels.Entry := ⟨((85,-34,-238),(170,-170,85),(170,187,34)),4,6,0⟩
/-- Rotation entry 1825 in the three-prime certificates modulo 17. -/
def o17x1825 : Panels.Entry := ⟨((-5,226,-118),(-190,-82,-149),(170,-85,-170)),2,6,13⟩
/-- Rotation entry 1826 in the three-prime certificates modulo 17. -/
def o17x1826 : Panels.Entry := ⟨((155,-170,110),(-58,-170,-181),(194,85,-142)),3,3,3⟩
/-- Rotation entry 1827 in the three-prime certificates modulo 17. -/
def o17x1827 : Panels.Entry := ⟨((181,-58,-170),(110,-155,170),(-142,-194,-85)),3,4,4⟩
/-- Rotation entry 1828 in the three-prime certificates modulo 17. -/
def o17x1828 : Panels.Entry := ⟨((245,34,62),(-10,238,-91),(70,-85,-230)),3,5,3⟩
/-- Rotation entry 1829 in the three-prime certificates modulo 17. -/
def o17x1829 : Panels.Entry := ⟨((225,0,-120),(-120,0,-225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 1830 in the three-prime certificates modulo 17. -/
def o17x1830 : Panels.Entry := ⟨((139,70,202),(98,-235,14),(190,70,-155)),1,2,6⟩
/-- Rotation entry 1831 in the three-prime certificates modulo 17. -/
def o17x1831 : Panels.Entry := ⟨((155,194,-58),(-170,85,-170),(-110,142,181)),1,5,6⟩
/-- Rotation entry 1832 in the three-prime certificates modulo 17. -/
def o17x1832 : Panels.Entry := ⟨((-85,-82,-226),(170,-190,5),(170,149,-118)),1,5,18⟩
/-- Rotation entry 1833 in the three-prime certificates modulo 17. -/
def o17x1833 : Panels.Entry := ⟨((-153,0,-204),(0,-255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 1834 in the three-prime certificates modulo 17. -/
def o17x1834 : Panels.Entry := ⟨((85,-82,-226),(-170,149,-118),(-170,-190,5)),4,5,18⟩
/-- Rotation entry 1835 in the three-prime certificates modulo 17. -/
def o17x1835 : Panels.Entry := ⟨((5,-250,-50),(110,-43,226),(230,26,-107)),2,5,12⟩
/-- Rotation entry 1836 in the three-prime certificates modulo 17. -/
def o17x1836 : Panels.Entry := ⟨((-135,72,-204),(-180,96,153),(120,225,0)),0,5,4⟩
/-- Rotation entry 1837 in the three-prime certificates modulo 17. -/
def o17x1837 : Panels.Entry := ⟨((-85,70,-230),(-170,-190,5),(-170,155,110)),4,0,18⟩
/-- Rotation entry 1838 in the three-prime certificates modulo 17. -/
def o17x1838 : Panels.Entry := ⟨((-135,180,-120),(-204,-153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 1839 in the three-prime certificates modulo 17. -/
def o17x1839 : Panels.Entry := ⟨((5,-170,-190),(250,-34,37),(50,187,-166)),3,6,2⟩
/-- Rotation entry 1840 in the three-prime certificates modulo 17. -/
def o17x1840 : Panels.Entry := ⟨((139,98,-190),(202,14,155),(-70,235,70)),4,4,10⟩
/-- Rotation entry 1841 in the three-prime certificates modulo 17. -/
def o17x1841 : Panels.Entry := ⟨((-5,110,-230),(-190,-155,-70),(-170,170,85)),3,0,5⟩
/-- Rotation entry 1842 in the three-prime certificates modulo 17. -/
def o17x1842 : Panels.Entry := ⟨((-39,0,-252),(-252,0,39),(0,255,0)),0,2,2⟩
/-- Rotation entry 1843 in the three-prime certificates modulo 17. -/
def o17x1843 : Panels.Entry := ⟨((85,238,34),(-70,-10,245),(-230,91,-62)),1,5,8⟩
/-- Rotation entry 1844 in the three-prime certificates modulo 17. -/
def o17x1844 : Panels.Entry := ⟨((197,154,-50),(70,-10,245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 1845 in the three-prime certificates modulo 17. -/
def o17x1845 : Panels.Entry := ⟨((-85,194,-142),(-170,58,181),(-170,-155,-110)),1,6,18⟩
/-- Rotation entry 1846 in the three-prime certificates modulo 17. -/
def o17x1846 : Panels.Entry := ⟨((15,180,-180),(180,120,135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 1847 in the three-prime certificates modulo 17. -/
def o17x1847 : Panels.Entry := ⟨((-135,12,-216),(180,-135,-120),(120,216,-63)),0,6,6⟩
/-- Rotation entry 1848 in the three-prime certificates modulo 17. -/
def o17x1848 : Panels.Entry := ⟨((-85,34,-238),(230,-62,-91),(70,245,10)),3,5,6⟩
/-- Rotation entry 1849 in the three-prime certificates modulo 17. -/
def o17x1849 : Panels.Entry := ⟨((155,202,14),(190,-139,-98),(70,-70,235)),3,6,14⟩
/-- Rotation entry 1850 in the three-prime certificates modulo 17. -/
def o17x1850 : Panels.Entry := ⟨((181,-58,170),(110,-155,-170),(142,194,-85)),4,4,4⟩
/-- Rotation entry 1851 in the three-prime certificates modulo 17. -/
def o17x1851 : Panels.Entry := ⟨((-5,190,-170),(-226,-82,-85),(-118,149,170)),1,4,1⟩
/-- Rotation entry 1852 in the three-prime certificates modulo 17. -/
def o17x1852 : Panels.Entry := ⟨((197,154,50),(146,-203,50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 1853 in the three-prime certificates modulo 17. -/
def o17x1853 : Panels.Entry := ⟨((-5,-230,110),(-170,85,170),(190,70,155)),2,0,5⟩
/-- Rotation entry 1854 in the three-prime certificates modulo 17. -/
def o17x1854 : Panels.Entry := ⟨((181,142,-110),(-58,194,155),(170,-85,170)),1,4,14⟩
/-- Rotation entry 1855 in the three-prime certificates modulo 17. -/
def o17x1855 : Panels.Entry := ⟨((85,-230,70),(-238,-91,-10),(-34,62,245)),1,4,17⟩
/-- Rotation entry 1856 in the three-prime certificates modulo 17. -/
def o17x1856 : Panels.Entry := ⟨((229,22,110),(-22,254,-5),(-110,-5,230)),2,1,15⟩
/-- Rotation entry 1857 in the three-prime certificates modulo 17. -/
def o17x1857 : Panels.Entry := ⟨((5,-110,230),(-50,-226,-107),(250,-43,-26)),3,6,5⟩
/-- Rotation entry 1858 in the three-prime certificates modulo 17. -/
def o17x1858 : Panels.Entry := ⟨((59,70,238),(70,230,-85),(238,-85,-34)),4,3,1⟩
/-- Rotation entry 1859 in the three-prime certificates modulo 17. -/
def o17x1859 : Panels.Entry := ⟨((225,-120,0),(96,180,-153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 1860 in the three-prime certificates modulo 17. -/
def o17x1860 : Panels.Entry := ⟨((91,-10,238),(-230,-70,85),(-62,245,34)),3,2,4⟩
/-- Rotation entry 1861 in the three-prime certificates modulo 17. -/
def o17x1861 : Panels.Entry := ⟨((-85,-170,170),(194,-155,-58),(142,110,181)),3,2,16⟩
/-- Rotation entry 1862 in the three-prime certificates modulo 17. -/
def o17x1862 : Panels.Entry := ⟨((-135,-180,120),(-12,-135,-216),(216,-120,63)),0,2,15⟩
/-- Rotation entry 1863 in the three-prime certificates modulo 17. -/
def o17x1863 : Panels.Entry := ⟨((187,34,-170),(-134,187,-110),(110,170,155)),1,4,2⟩
/-- Rotation entry 1864 in the three-prime certificates modulo 17. -/
def o17x1864 : Panels.Entry := ⟨((-85,-170,170),(-226,118,5),(82,149,190)),3,4,16⟩
/-- Rotation entry 1865 in the three-prime certificates modulo 17. -/
def o17x1865 : Panels.Entry := ⟨((37,-166,190),(-34,187,170),(-250,-50,5)),3,4,15⟩
/-- Rotation entry 1866 in the three-prime certificates modulo 17. -/
def o17x1866 : Panels.Entry := ⟨((187,-170,34),(166,190,37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 1867 in the three-prime certificates modulo 17. -/
def o17x1867 : Panels.Entry := ⟨((235,-70,70),(98,190,-139),(-14,155,202)),3,3,6⟩
/-- Rotation entry 1868 in the three-prime certificates modulo 17. -/
def o17x1868 : Panels.Entry := ⟨((245,-50,50),(70,197,-146),(-10,154,203)),3,6,7⟩
/-- Rotation entry 1869 in the three-prime certificates modulo 17. -/
def o17x1869 : Panels.Entry := ⟨((133,-70,206),(190,155,-70),(106,-190,-133)),4,3,6⟩
/-- Rotation entry 1870 in the three-prime certificates modulo 17. -/
def o17x1870 : Panels.Entry := ⟨((-5,-190,170),(-250,37,34),(-50,-166,-187)),4,6,4⟩
/-- Rotation entry 1871 in the three-prime certificates modulo 17. -/
def o17x1871 : Panels.Entry := ⟨((155,190,70),(110,-5,-230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 1872 in the three-prime certificates modulo 17. -/
def o17x1872 : Panels.Entry := ⟨((-91,-62,230),(10,245,70),(238,-34,85)),3,4,14⟩
/-- Rotation entry 1873 in the three-prime certificates modulo 17. -/
def o17x1873 : Panels.Entry := ⟨((85,170,170),(-82,-149,190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 1874 in the three-prime certificates modulo 17. -/
def o17x1874 : Panels.Entry := ⟨((187,-50,166),(34,250,37),(-170,-5,190)),1,2,17⟩
/-- Rotation entry 1875 in the three-prime certificates modulo 17. -/
def o17x1875 : Panels.Entry := ⟨((187,-34,170),(170,85,-170),(-34,238,85)),4,1,0⟩
/-- Rotation entry 1876 in the three-prime certificates modulo 17. -/
def o17x1876 : Panels.Entry := ⟨((85,-230,70),(170,5,-190),(170,110,155)),1,0,17⟩
/-- Rotation entry 1877 in the three-prime certificates modulo 17. -/
def o17x1877 : Panels.Entry := ⟨((139,-190,-98),(202,155,-14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 1878 in the three-prime certificates modulo 17. -/
def o17x1878 : Panels.Entry := ⟨((-91,-62,230),(-10,-245,-70),(238,-34,85)),3,4,14⟩
/-- Rotation entry 1879 in the three-prime certificates modulo 17. -/
def o17x1879 : Panels.Entry := ⟨((85,170,170),(194,58,-155),(142,-181,110)),4,4,12⟩
/-- Rotation entry 1880 in the three-prime certificates modulo 17. -/
def o17x1880 : Panels.Entry := ⟨((-85,170,170),(238,34,85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 1881 in the three-prime certificates modulo 17. -/
def o17x1881 : Panels.Entry := ⟨((-187,-170,34),(34,-85,-238),(-170,170,-85)),4,2,0⟩
/-- Rotation entry 1882 in the three-prime certificates modulo 17. -/
def o17x1882 : Panels.Entry := ⟨((-225,-120,0),(120,-225,0),(0,0,255)),0,0,1⟩
/-- Rotation entry 1883 in the three-prime certificates modulo 17. -/
def o17x1883 : Panels.Entry := ⟨((-255,0,0),(0,-120,-225),(0,-225,120)),0,0,18⟩
/-- Rotation entry 1884 in the three-prime certificates modulo 17. -/
def o17x1884 : Panels.Entry := ⟨((5,110,230),(170,170,-85),(-190,155,-70)),1,0,7⟩
/-- Rotation entry 1885 in the three-prime certificates modulo 17. -/
def o17x1885 : Panels.Entry := ⟨((-155,-110,170),(70,-230,-85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 1886 in the three-prime certificates modulo 17. -/
def o17x1886 : Panels.Entry := ⟨((-155,190,-70),(170,170,85),(-110,-5,230)),2,0,15⟩
/-- Rotation entry 1887 in the three-prime certificates modulo 17. -/
def o17x1887 : Panels.Entry := ⟨((-245,50,-50),(50,-5,-250),(50,250,5)),3,0,7⟩
/-- Rotation entry 1888 in the three-prime certificates modulo 17. -/
def o17x1888 : Panels.Entry := ⟨((-85,70,230),(170,-155,110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 1889 in the three-prime certificates modulo 17. -/
def o17x1889 : Panels.Entry := ⟨((-5,110,230),(190,155,-70),(-170,170,-85)),4,0,6⟩
/-- Rotation entry 1890 in the three-prime certificates modulo 17. -/
def o17x1890 : Panels.Entry := ⟨((-231,-108,0),(0,0,-255),(-108,231,0)),0,1,4⟩
/-- Rotation entry 1891 in the three-prime certificates modulo 17. -/
def o17x1891 : Panels.Entry := ⟨((-63,216,120),(216,-12,135),(-120,-135,180)),0,1,14⟩
/-- Rotation entry 1892 in the three-prime certificates modulo 17. -/
def o17x1892 : Panels.Entry := ⟨((-225,120,0),(72,135,-204),(-96,-180,-153)),0,2,4⟩
/-- Rotation entry 1893 in the three-prime certificates modulo 17. -/
def o17x1893 : Panels.Entry := ⟨((-63,-120,216),(-120,-180,-135),(-216,135,12)),0,2,10⟩
/-- Rotation entry 1894 in the three-prime certificates modulo 17. -/
def o17x1894 : Panels.Entry := ⟨((-153,180,96),(204,135,72),(0,-120,225)),0,2,17⟩
/-- Rotation entry 1895 in the three-prime certificates modulo 17. -/
def o17x1895 : Panels.Entry := ⟨((-231,0,108),(0,-255,0),(108,0,231)),0,3,2⟩
/-- Rotation entry 1896 in the three-prime certificates modulo 17. -/
def o17x1896 : Panels.Entry := ⟨((-153,204,0),(96,72,-225),(-180,-135,-120)),0,4,7⟩
/-- Rotation entry 1897 in the three-prime certificates modulo 17. -/
def o17x1897 : Panels.Entry := ⟨((-177,36,180),(180,-15,180),(36,252,-15)),0,4,15⟩
/-- Rotation entry 1898 in the three-prime certificates modulo 17. -/
def o17x1898 : Panels.Entry := ⟨((-177,36,-180),(-36,-252,-15),(-180,15,180)),0,4,16⟩
/-- Rotation entry 1899 in the three-prime certificates modulo 17. -/
def o17x1899 : Panels.Entry := ⟨((-153,-96,180),(0,-225,-120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 1900 in the three-prime certificates modulo 17. -/
def o17x1900 : Panels.Entry := ⟨((-135,216,-12),(120,63,-216),(-180,-120,-135)),0,5,6⟩
/-- Rotation entry 1901 in the three-prime certificates modulo 17. -/
def o17x1901 : Panels.Entry := ⟨((-135,72,204),(180,-96,153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 1902 in the three-prime certificates modulo 17. -/
def o17x1902 : Panels.Entry := ⟨((-15,252,-36),(180,36,177),(-180,15,180)),0,6,16⟩
/-- Rotation entry 1903 in the three-prime certificates modulo 17. -/
def o17x1903 : Panels.Entry := ⟨((-85,170,170),(82,190,-149),(-226,5,-118)),1,2,13⟩
/-- Rotation entry 1904 in the three-prime certificates modulo 17. -/
def o17x1904 : Panels.Entry := ⟨((-245,70,10),(-34,-85,-238),(62,230,-91)),1,3,15⟩
/-- Rotation entry 1905 in the three-prime certificates modulo 17. -/
def o17x1905 : Panels.Entry := ⟨((-59,238,-70),(-70,-85,-230),(-238,-34,85)),2,1,2⟩
/-- Rotation entry 1906 in the three-prime certificates modulo 17. -/
def o17x1906 : Panels.Entry := ⟨((-139,-202,70),(98,14,235),(-190,155,70)),2,1,8⟩
/-- Rotation entry 1907 in the three-prime certificates modulo 17. -/
def o17x1907 : Panels.Entry := ⟨((-107,226,50),(230,110,-5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 1908 in the three-prime certificates modulo 17. -/
def o17x1908 : Panels.Entry := ⟨((-245,10,-70),(50,-154,-197),(-50,-203,146)),2,5,11⟩
/-- Rotation entry 1909 in the three-prime certificates modulo 17. -/
def o17x1909 : Panels.Entry := ⟨((-235,14,-98),(70,-155,-190),(70,202,-139)),2,5,14⟩
/-- Rotation entry 1910 in the three-prime certificates modulo 17. -/
def o17x1910 : Panels.Entry := ⟨((-85,194,142),(170,155,-110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 1911 in the three-prime certificates modulo 17. -/
def o17x1911 : Panels.Entry := ⟨((-197,-70,-146),(50,-245,50),(-154,10,203)),3,2,15⟩
/-- Rotation entry 1912 in the three-prime certificates modulo 17. -/
def o17x1912 : Panels.Entry := ⟨((-91,238,-10),(62,34,245),(-230,-85,70)),3,4,2⟩
/-- Rotation entry 1913 in the three-prime certificates modulo 17. -/
def o17x1913 : Panels.Entry := ⟨((-245,-34,-62),(70,-85,-230),(10,-238,91)),3,5,3⟩
/-- Rotation entry 1914 in the three-prime certificates modulo 17. -/
def o17x1914 : Panels.Entry := ⟨((-43,-26,250),(226,107,50),(-110,230,5)),4,4,11⟩
/-- Rotation entry 1915 in the three-prime certificates modulo 17. -/
def o17x1915 : Panels.Entry := ⟨((-235,-98,-14),(70,-190,155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 1916 in the three-prime certificates modulo 17. -/
def o17x1916 : Panels.Entry := ⟨((-245,-10,-70),(50,154,-197),(-50,203,146)),4,6,13⟩
/-- Rotation entry 1917 in the three-prime certificates modulo 17. -/
def o17x1917 : Panels.Entry := ⟨((-153,0,204),(-204,0,-153),(0,255,0)),0,3,0⟩
/-- Rotation entry 1918 in the three-prime certificates modulo 17. -/
def o17x1918 : Panels.Entry := ⟨((-255,0,0),(0,-153,204),(0,204,153)),0,6,0⟩
/-- Rotation entry 1919 in the three-prime certificates modulo 17. -/
def o17x1919 : Panels.Entry := ⟨((-187,170,34),(34,85,-238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 1920 in the three-prime certificates modulo 17. -/
def o17x1920 : Panels.Entry := ⟨((-85,-170,170),(238,-34,85),(-34,187,170)),3,4,0⟩
/-- Rotation entry 1921 in the three-prime certificates modulo 17. -/
def o17x1921 : Panels.Entry := ⟨((-5,250,50),(-50,-50,245),(-250,5,-50)),2,0,12⟩
/-- Rotation entry 1922 in the three-prime certificates modulo 17. -/
def o17x1922 : Panels.Entry := ⟨((-155,70,-190),(-110,-230,5),(-170,85,170)),2,0,13⟩
/-- Rotation entry 1923 in the three-prime certificates modulo 17. -/
def o17x1923 : Panels.Entry := ⟨((-225,0,120),(-96,-153,-180),(72,-204,135)),0,1,3⟩
/-- Rotation entry 1924 in the three-prime certificates modulo 17. -/
def o17x1924 : Panels.Entry := ⟨((-177,-36,180),(180,15,180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 1925 in the three-prime certificates modulo 17. -/
def o17x1925 : Panels.Entry := ⟨((15,180,180),(252,-36,15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 1926 in the three-prime certificates modulo 17. -/
def o17x1926 : Panels.Entry := ⟨((135,204,72),(180,-153,96),(-120,0,225)),0,5,2⟩
/-- Rotation entry 1927 in the three-prime certificates modulo 17. -/
def o17x1927 : Panels.Entry := ⟨((-225,-96,72),(-120,180,-135),(0,153,204)),0,5,16⟩
/-- Rotation entry 1928 in the three-prime certificates modulo 17. -/
def o17x1928 : Panels.Entry := ⟨((-155,58,194),(170,170,85),(110,-181,142)),2,5,8⟩
/-- Rotation entry 1929 in the three-prime certificates modulo 17. -/
def o17x1929 : Panels.Entry := ⟨((-91,238,10),(230,85,70),(62,34,-245)),4,4,3⟩
/-- Rotation entry 1930 in the three-prime certificates modulo 17. -/
def o17x1930 : Panels.Entry := ⟨((-155,194,-58),(110,142,181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 1931 in the three-prime certificates modulo 17. -/
def o17x1931 : Panels.Entry := ⟨((-5,230,-110),(50,-107,-226),(-250,-26,-43)),3,5,8⟩
/-- Rotation entry 1932 in the three-prime certificates modulo 17. -/
def o17x1932 : Panels.Entry := ⟨((-153,-204,0),(96,-72,-225),(-180,135,-120)),0,1,5⟩
/-- Rotation entry 1933 in the three-prime certificates modulo 17. -/
def o17x1933 : Panels.Entry := ⟨((-135,120,180),(-216,-63,-120),(-12,-216,135)),0,1,11⟩
/-- Rotation entry 1934 in the three-prime certificates modulo 17. -/
def o17x1934 : Panels.Entry := ⟨((-85,238,-34),(170,34,-187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 1935 in the three-prime certificates modulo 17. -/
def o17x1935 : Panels.Entry := ⟨((-225,120,0),(120,225,0),(0,0,255)),0,0,4⟩
/-- Rotation entry 1936 in the three-prime certificates modulo 17. -/
def o17x1936 : Panels.Entry := ⟨((-245,10,-70),(10,-245,-70),(70,70,-235)),2,0,11⟩
/-- Rotation entry 1937 in the three-prime certificates modulo 17. -/
def o17x1937 : Panels.Entry := ⟨((-85,170,-170),(70,-155,-190),(-230,-110,5)),2,0,14⟩
/-- Rotation entry 1938 in the three-prime certificates modulo 17. -/
def o17x1938 : Panels.Entry := ⟨((-155,-190,-70),(170,-170,85),(-110,5,230)),4,0,9⟩
/-- Rotation entry 1939 in the three-prime certificates modulo 17. -/
def o17x1939 : Panels.Entry := ⟨((-225,0,-120),(96,153,-180),(72,-204,-135)),0,1,2⟩
/-- Rotation entry 1940 in the three-prime certificates modulo 17. -/
def o17x1940 : Panels.Entry := ⟨((-177,-36,-180),(-36,252,-15),(-180,-15,180)),0,1,10⟩
/-- Rotation entry 1941 in the three-prime certificates modulo 17. -/
def o17x1941 : Panels.Entry := ⟨((-135,120,180),(-72,-225,96),(-204,0,-153)),0,3,11⟩
/-- Rotation entry 1942 in the three-prime certificates modulo 17. -/
def o17x1942 : Panels.Entry := ⟨((-225,0,-120),(96,-153,-180),(72,204,-135)),0,4,2⟩
/-- Rotation entry 1943 in the three-prime certificates modulo 17. -/
def o17x1943 : Panels.Entry := ⟨((-187,-166,-50),(170,-190,-5),(-34,-37,250)),2,1,17⟩
/-- Rotation entry 1944 in the three-prime certificates modulo 17. -/
def o17x1944 : Panels.Entry := ⟨((5,170,190),(-50,187,-166),(-250,-34,37)),2,6,3⟩
/-- Rotation entry 1945 in the three-prime certificates modulo 17. -/
def o17x1945 : Panels.Entry := ⟨((-155,-194,-58),(110,-142,181),(-170,85,170)),2,6,5⟩
/-- Rotation entry 1946 in the three-prime certificates modulo 17. -/
def o17x1946 : Panels.Entry := ⟨((-149,-190,82),(-118,-5,-226),(-170,170,85)),3,3,5⟩
/-- Rotation entry 1947 in the three-prime certificates modulo 17. -/
def o17x1947 : Panels.Entry := ⟨((-245,-70,10),(34,-85,238),(62,-230,-91)),3,3,9⟩
/-- Rotation entry 1948 in the three-prime certificates modulo 17. -/
def o17x1948 : Panels.Entry := ⟨((-181,-110,-142),(-58,-155,194),(-170,170,85)),3,3,10⟩
/-- Rotation entry 1949 in the three-prime certificates modulo 17. -/
def o17x1949 : Panels.Entry := ⟨((-155,14,202),(70,-235,70),(190,98,139)),3,5,9⟩
/-- Rotation entry 1950 in the three-prime certificates modulo 17. -/
def o17x1950 : Panels.Entry := ⟨((-107,-226,50),(26,43,250),(-230,110,5)),4,1,12⟩
/-- Rotation entry 1951 in the three-prime certificates modulo 17. -/
def o17x1951 : Panels.Entry := ⟨((-235,-14,-98),(70,155,-190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 1952 in the three-prime certificates modulo 17. -/
def o17x1952 : Panels.Entry := ⟨((-85,226,82),(170,118,-149),(170,-5,190)),4,6,17⟩
/-- Rotation entry 1953 in the three-prime certificates modulo 17. -/
def o17x1953 : Panels.Entry := ⟨((-235,70,-70),(-70,-245,-10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 1954 in the three-prime certificates modulo 17. -/
def o17x1954 : Panels.Entry := ⟨((-135,180,-120),(216,120,-63),(12,-135,-216)),0,3,10⟩
/-- Rotation entry 1955 in the three-prime certificates modulo 17. -/
def o17x1955 : Panels.Entry := ⟨((-139,98,190),(70,235,-70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 1956 in the three-prime certificates modulo 17. -/
def o17x1956 : Panels.Entry := ⟨((-43,226,110),(250,50,-5),(-26,107,-230)),3,1,15⟩
/-- Rotation entry 1957 in the three-prime certificates modulo 17. -/
def o17x1957 : Panels.Entry := ⟨((-43,226,-110),(-26,107,230),(-250,-50,-5)),4,1,16⟩
/-- Rotation entry 1958 in the three-prime certificates modulo 17. -/
def o17x1958 : Panels.Entry := ⟨((5,-170,190),(-50,-187,-166),(-250,34,37)),4,5,3⟩
/-- Rotation entry 1959 in the three-prime certificates modulo 17. -/
def o17x1959 : Panels.Entry := ⟨((-245,-10,70),(-50,203,-146),(-50,-154,-197)),3,5,14⟩
/-- Rotation entry 1960 in the three-prime certificates modulo 17. -/
def o17x1960 : Panels.Entry := ⟨((-135,120,-180),(120,-135,-180),(180,180,-15)),0,0,12⟩
/-- Rotation entry 1961 in the three-prime certificates modulo 17. -/
def o17x1961 : Panels.Entry := ⟨((-5,254,22),(230,-5,110),(110,22,-229)),3,5,16⟩
/-- Rotation entry 1962 in the three-prime certificates modulo 17. -/
def o17x1962 : Panels.Entry := ⟨((-63,120,-216),(120,-180,-135),(-216,-135,-12)),0,3,15⟩
/-- Rotation entry 1963 in the three-prime certificates modulo 17. -/
def o17x1963 : Panels.Entry := ⟨((-135,-216,-12),(120,-63,-216),(-180,120,-135)),0,6,8⟩
/-- Rotation entry 1964 in the three-prime certificates modulo 17. -/
def o17x1964 : Panels.Entry := ⟨((-139,-98,190),(70,-235,-70),(202,14,155)),4,4,10⟩
/-- Rotation entry 1965 in the three-prime certificates modulo 17. -/
def o17x1965 : Panels.Entry := ⟨((-245,-70,-10),(-50,197,-154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 1966 in the three-prime certificates modulo 17. -/
def o17x1966 : Panels.Entry := ⟨((-5,170,-190),(110,-170,-155),(-230,-85,-70)),4,0,3⟩
/-- Rotation entry 1967 in the three-prime certificates modulo 17. -/
def o17x1967 : Panels.Entry := ⟨((-135,-180,-120),(216,-120,-63),(12,135,-216)),0,3,16⟩
/-- Rotation entry 1968 in the three-prime certificates modulo 17. -/
def o17x1968 : Panels.Entry := ⟨((-255,0,0),(0,153,204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 1969 in the three-prime certificates modulo 17. -/
def o17x1969 : Panels.Entry := ⟨((-197,50,-154),(-70,-245,10),(146,-50,-203)),4,3,5⟩
/-- Rotation entry 1970 in the three-prime certificates modulo 17. -/
def o17x1970 : Panels.Entry := ⟨((-5,-110,230),(190,-155,-70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 1971 in the three-prime certificates modulo 17. -/
def o17x1971 : Panels.Entry := ⟨((5,118,-226),(190,149,82),(-170,170,85)),3,5,10⟩
/-- Rotation entry 1972 in the three-prime certificates modulo 17. -/
def o17x1972 : Panels.Entry := ⟨((-155,-70,-190),(-110,230,5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 1973 in the three-prime certificates modulo 17. -/
def o17x1973 : Panels.Entry := ⟨((-63,-216,120),(216,12,135),(-120,135,180)),0,4,12⟩
/-- Rotation entry 1974 in the three-prime certificates modulo 17. -/
def o17x1974 : Panels.Entry := ⟨((5,50,250),(230,107,-26),(-110,226,-43)),2,6,10⟩
/-- Rotation entry 1975 in the three-prime certificates modulo 17. -/
def o17x1975 : Panels.Entry := ⟨((5,-50,250),(230,-107,-26),(-110,-226,-43)),4,5,16⟩
/-- Rotation entry 1976 in the three-prime certificates modulo 17. -/
def o17x1976 : Panels.Entry := ⟨((-85,-170,-170),(70,155,-190),(-230,110,5)),4,0,12⟩
/-- Rotation entry 1977 in the three-prime certificates modulo 17. -/
def o17x1977 : Panels.Entry := ⟨((-149,-82,190),(-170,-85,-170),(118,-226,-5)),3,1,8⟩
/-- Rotation entry 1978 in the three-prime certificates modulo 17. -/
def o17x1978 : Panels.Entry := ⟨((-255,0,0),(0,120,-225),(0,225,120)),0,0,17⟩
/-- Rotation entry 1979 in the three-prime certificates modulo 17. -/
def o17x1979 : Panels.Entry := ⟨((-85,170,-170),(-194,-155,-58),(-142,110,181)),2,3,9⟩
/-- Rotation entry 1980 in the three-prime certificates modulo 17. -/
def o17x1980 : Panels.Entry := ⟨((-133,106,-190),(-206,-133,70),(-70,190,155)),3,1,16⟩
/-- Rotation entry 1981 in the three-prime certificates modulo 17. -/
def o17x1981 : Panels.Entry := ⟨((-235,70,70),(98,139,190),(-14,-202,155)),4,1,5⟩
/-- Rotation entry 1982 in the three-prime certificates modulo 17. -/
def o17x1982 : Panels.Entry := ⟨((-229,22,-110),(110,-5,-230),(-22,-254,-5)),4,4,9⟩
/-- Rotation entry 1983 in the three-prime certificates modulo 17. -/
def o17x1983 : Panels.Entry := ⟨((-155,170,110),(-110,-187,134),(170,34,187)),4,5,2⟩
/-- Rotation entry 1984 in the three-prime certificates modulo 17. -/
def o17x1984 : Panels.Entry := ⟨((135,120,180),(-12,216,-135),(-216,63,120)),0,4,14⟩
/-- Rotation entry 1985 in the three-prime certificates modulo 17. -/
def o17x1985 : Panels.Entry := ⟨((-229,22,110),(-110,5,-230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 1986 in the three-prime certificates modulo 17. -/
def o17x1986 : Panels.Entry := ⟨((5,-110,230),(170,-170,-85),(-190,-155,-70)),3,0,5⟩
/-- Rotation entry 1987 in the three-prime certificates modulo 17. -/
def o17x1987 : Panels.Entry := ⟨((-133,206,70),(-190,-70,-155),(-106,-133,190)),2,1,5⟩
/-- Rotation entry 1988 in the three-prime certificates modulo 17. -/
def o17x1988 : Panels.Entry := ⟨((-43,26,250),(226,-107,50),(-110,-230,5)),2,1,13⟩
/-- Rotation entry 1989 in the three-prime certificates modulo 17. -/
def o17x1989 : Panels.Entry := ⟨((-37,-34,250),(190,-170,5),(166,187,50)),2,4,2⟩
/-- Rotation entry 1990 in the three-prime certificates modulo 17. -/
def o17x1990 : Panels.Entry := ⟨((-245,-70,10),(-34,85,-238),(62,-230,-91)),3,3,9⟩
/-- Rotation entry 1991 in the three-prime certificates modulo 17. -/
def o17x1991 : Panels.Entry := ⟨((-5,50,250),(-110,-226,43),(-230,107,-26)),3,6,15⟩
/-- Rotation entry 1992 in the three-prime certificates modulo 17. -/
def o17x1992 : Panels.Entry := ⟨((-37,34,250),(190,170,5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 1993 in the three-prime certificates modulo 17. -/
def o17x1993 : Panels.Entry := ⟨((-203,146,50),(-10,70,-245),(154,197,50)),4,1,10⟩
/-- Rotation entry 1994 in the three-prime certificates modulo 17. -/
def o17x1994 : Panels.Entry := ⟨((15,-180,180),(252,36,15),(-36,177,180)),0,1,7⟩
/-- Rotation entry 1995 in the three-prime certificates modulo 17. -/
def o17x1995 : Panels.Entry := ⟨((-155,170,110),(-170,-34,-187),(110,187,-134)),4,5,2⟩
/-- Rotation entry 1996 in the three-prime certificates modulo 17. -/
def o17x1996 : Panels.Entry := ⟨((-133,190,-106),(206,70,-133),(70,155,190)),3,3,11⟩
/-- Rotation entry 1997 in the three-prime certificates modulo 17. -/
def o17x1997 : Panels.Entry := ⟨((5,50,250),(-190,-166,37),(-170,187,-34)),2,5,10⟩
/-- Rotation entry 1998 in the three-prime certificates modulo 17. -/
def o17x1998 : Panels.Entry := ⟨((85,170,170),(238,-85,-34),(-34,-170,187)),4,3,0⟩
/-- Rotation entry 1999 in the three-prime certificates modulo 17. -/
def o17x1999 : Panels.Entry := ⟨((-155,-110,-170),(190,-5,-170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 2000 in the three-prime certificates modulo 17. -/
def o17x2000 : Panels.Entry := ⟨((-5,-170,-190),(110,170,-155),(-230,85,-70)),2,0,3⟩
/-- Rotation entry 2001 in the three-prime certificates modulo 17. -/
def o17x2001 : Panels.Entry := ⟨((-135,120,-180),(204,0,-153),(-72,-225,-96)),0,2,12⟩
/-- Rotation entry 2002 in the three-prime certificates modulo 17. -/
def o17x2002 : Panels.Entry := ⟨((-135,-120,-180),(204,0,-153),(-72,225,-96)),0,2,14⟩
/-- Rotation entry 2003 in the three-prime certificates modulo 17. -/
def o17x2003 : Panels.Entry := ⟨((-63,-120,-216),(120,180,-135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 2004 in the three-prime certificates modulo 17. -/
def o17x2004 : Panels.Entry := ⟨((-135,-120,180),(-72,225,96),(-204,0,-153)),0,3,13⟩
/-- Rotation entry 2005 in the three-prime certificates modulo 17. -/
def o17x2005 : Panels.Entry := ⟨((-225,-72,96),(0,204,153),(-120,135,-180)),0,6,11⟩
/-- Rotation entry 2006 in the three-prime certificates modulo 17. -/
def o17x2006 : Panels.Entry := ⟨((-255,0,0),(0,252,39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 2007 in the three-prime certificates modulo 17. -/
def o17x2007 : Panels.Entry := ⟨((-91,-238,-10),(62,-34,245),(-230,85,70)),1,1,2⟩
/-- Rotation entry 2008 in the three-prime certificates modulo 17. -/
def o17x2008 : Panels.Entry := ⟨((-107,-230,-26),(226,-110,43),(-50,-5,250)),1,2,5⟩
/-- Rotation entry 2009 in the three-prime certificates modulo 17. -/
def o17x2009 : Panels.Entry := ⟨((-197,70,-146),(50,245,50),(-154,-10,203)),1,2,9⟩
/-- Rotation entry 2010 in the three-prime certificates modulo 17. -/
def o17x2010 : Panels.Entry := ⟨((-187,-34,170),(-50,250,-5),(-166,-37,-190)),1,4,5⟩
/-- Rotation entry 2011 in the three-prime certificates modulo 17. -/
def o17x2011 : Panels.Entry := ⟨((-5,-230,-110),(50,107,-226),(-250,26,-43)),1,6,6⟩
/-- Rotation entry 2012 in the three-prime certificates modulo 17. -/
def o17x2012 : Panels.Entry := ⟨((-235,-70,70),(98,-139,190),(-14,202,155)),2,4,7⟩
/-- Rotation entry 2013 in the three-prime certificates modulo 17. -/
def o17x2013 : Panels.Entry := ⟨((-43,-226,-110),(-26,-107,230),(-250,50,-5)),2,4,10⟩
/-- Rotation entry 2014 in the three-prime certificates modulo 17. -/
def o17x2014 : Panels.Entry := ⟨((-235,98,-14),(70,190,155),(-70,-139,202)),2,6,9⟩
/-- Rotation entry 2015 in the three-prime certificates modulo 17. -/
def o17x2015 : Panels.Entry := ⟨((-155,-190,70),(202,-139,70),(14,-98,-235)),3,1,10⟩
/-- Rotation entry 2016 in the three-prime certificates modulo 17. -/
def o17x2016 : Panels.Entry := ⟨((-149,170,-118),(-82,85,226),(-190,-170,-5)),4,3,2⟩
/-- Rotation entry 2017 in the three-prime certificates modulo 17. -/
def o17x2017 : Panels.Entry := ⟨((-229,-110,22),(22,5,254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 2018 in the three-prime certificates modulo 17. -/
def o17x2018 : Panels.Entry := ⟨((-91,-62,-230),(238,-34,-85),(-10,-245,70)),4,4,13⟩
/-- Rotation entry 2019 in the three-prime certificates modulo 17. -/
def o17x2019 : Panels.Entry := ⟨((-135,-120,-180),(120,135,-180),(180,-180,-15)),0,0,14⟩
/-- Rotation entry 2020 in the three-prime certificates modulo 17. -/
def o17x2020 : Panels.Entry := ⟨((-153,96,180),(0,225,-120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 2021 in the three-prime certificates modulo 17. -/
def o17x2021 : Panels.Entry := ⟨((-153,-180,96),(204,-135,72),(0,120,225)),0,2,18⟩
/-- Rotation entry 2022 in the three-prime certificates modulo 17. -/
def o17x2022 : Panels.Entry := ⟨((-203,154,10),(146,197,-70),(50,50,245)),1,4,11⟩
/-- Rotation entry 2023 in the three-prime certificates modulo 17. -/
def o17x2023 : Panels.Entry := ⟨((-197,-50,-154),(-70,245,10),(146,50,-203)),2,3,7⟩
/-- Rotation entry 2024 in the three-prime certificates modulo 17. -/
def o17x2024 : Panels.Entry := ⟨((-187,-34,-170),(-50,250,5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 2025 in the three-prime certificates modulo 17. -/
def o17x2025 : Panels.Entry := ⟨((-203,-154,10),(146,-197,-70),(50,-50,245)),3,1,13⟩
/-- Rotation entry 2026 in the three-prime certificates modulo 17. -/
def o17x2026 : Panels.Entry := ⟨((-85,-170,170),(82,-190,-149),(-226,-5,-118)),3,2,11⟩
/-- Rotation entry 2027 in the three-prime certificates modulo 17. -/
def o17x2027 : Panels.Entry := ⟨((-85,-230,70),(-34,-62,-245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 2028 in the three-prime certificates modulo 17. -/
def o17x2028 : Panels.Entry := ⟨((-139,202,70),(98,-14,235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 2029 in the three-prime certificates modulo 17. -/
def o17x2029 : Panels.Entry := ⟨((-187,166,-50),(170,190,-5),(-34,37,250)),4,4,18⟩
/-- Rotation entry 2030 in the three-prime certificates modulo 17. -/
def o17x2030 : Panels.Entry := ⟨((-85,-70,230),(170,155,110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 2031 in the three-prime certificates modulo 17. -/
def o17x2031 : Panels.Entry := ⟨((-149,190,82),(-118,5,-226),(-170,-170,85)),1,3,7⟩
/-- Rotation entry 2032 in the three-prime certificates modulo 17. -/
def o17x2032 : Panels.Entry := ⟨((-85,230,70),(-34,62,-245),(-238,-91,10)),2,4,18⟩
/-- Rotation entry 2033 in the three-prime certificates modulo 17. -/
def o17x2033 : Panels.Entry := ⟨((-235,-70,-70),(-70,245,-10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 2034 in the three-prime certificates modulo 17. -/
def o17x2034 : Panels.Entry := ⟨((-63,120,216),(-120,180,-135),(-216,-135,12)),0,2,16⟩
/-- Rotation entry 2035 in the three-prime certificates modulo 17. -/
def o17x2035 : Panels.Entry := ⟨((-153,204,0),(-180,-135,120),(-96,-72,-225)),0,4,8⟩
/-- Rotation entry 2036 in the three-prime certificates modulo 17. -/
def o17x2036 : Panels.Entry := ⟨((-187,34,-170),(-50,-250,5),(166,-37,-190)),4,1,8⟩
/-- Rotation entry 2037 in the three-prime certificates modulo 17. -/
def o17x2037 : Panels.Entry := ⟨((85,-170,-170),(70,190,-155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 2038 in the three-prime certificates modulo 17. -/
def o17x2038 : Panels.Entry := ⟨((-153,-204,0),(-180,135,120),(-96,72,-225)),0,1,6⟩
/-- Rotation entry 2039 in the three-prime certificates modulo 17. -/
def o17x2039 : Panels.Entry := ⟨((-139,98,-190),(-202,14,155),(-70,-235,-70)),1,1,15⟩
/-- Rotation entry 2040 in the three-prime certificates modulo 17. -/
def o17x2040 : Panels.Entry := ⟨((-245,10,70),(-62,91,-230),(-34,-238,-85)),1,4,12⟩
/-- Rotation entry 2041 in the three-prime certificates modulo 17. -/
def o17x2041 : Panels.Entry := ⟨((-91,62,-230),(238,34,-85),(-10,245,70)),2,1,11⟩
/-- Rotation entry 2042 in the three-prime certificates modulo 17. -/
def o17x2042 : Panels.Entry := ⟨((-187,-170,-34),(-170,170,85),(34,-85,238)),3,3,0⟩
/-- Rotation entry 2043 in the three-prime certificates modulo 17. -/
def o17x2043 : Panels.Entry := ⟨((-181,-142,-110),(-170,85,170),(58,-194,155)),2,4,13⟩
/-- Rotation entry 2044 in the three-prime certificates modulo 17. -/
def o17x2044 : Panels.Entry := ⟨((-155,190,70),(202,139,70),(14,98,-235)),1,4,16⟩
/-- Rotation entry 2045 in the three-prime certificates modulo 17. -/
def o17x2045 : Panels.Entry := ⟨((-187,170,-34),(-170,-170,85),(-34,-85,-238)),1,3,0⟩
/-- Rotation entry 2046 in the three-prime certificates modulo 17. -/
def o17x2046 : Panels.Entry := ⟨((-225,0,120),(-96,153,-180),(72,204,135)),0,4,3⟩
/-- Rotation entry 2047 in the three-prime certificates modulo 17. -/
def o17x2047 : Panels.Entry := ⟨((85,-238,34),(170,34,-187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 2048 in the three-prime certificates modulo 17. -/
def o17x2048 : Panels.Entry := ⟨((-85,-170,-170),(-34,187,-170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 2049 in the three-prime certificates modulo 17. -/
def o17x2049 : Panels.Entry := ⟨((-5,-50,-250),(250,-50,5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 2050 in the three-prime certificates modulo 17. -/
def o17x2050 : Panels.Entry := ⟨((85,-70,-230),(170,-155,110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 2051 in the three-prime certificates modulo 17. -/
def o17x2051 : Panels.Entry := ⟨((-245,-10,-70),(10,245,-70),(70,-70,-235)),4,0,13⟩
/-- Rotation entry 2052 in the three-prime certificates modulo 17. -/
def o17x2052 : Panels.Entry := ⟨((85,-170,-170),(-142,-181,110),(-194,58,-155)),1,1,13⟩
/-- Rotation entry 2053 in the three-prime certificates modulo 17. -/
def o17x2053 : Panels.Entry := ⟨((-203,-50,-146),(-154,50,197),(-10,245,-70)),1,3,12⟩
/-- Rotation entry 2054 in the three-prime certificates modulo 17. -/
def o17x2054 : Panels.Entry := ⟨((-43,-226,110),(250,-50,-5),(-26,-107,-230)),1,4,9⟩
/-- Rotation entry 2055 in the three-prime certificates modulo 17. -/
def o17x2055 : Panels.Entry := ⟨((-245,-50,-50),(-70,146,197),(10,-203,154)),1,6,5⟩
/-- Rotation entry 2056 in the three-prime certificates modulo 17. -/
def o17x2056 : Panels.Entry := ⟨((5,-118,-226),(190,-149,82),(-170,-170,85)),1,6,16⟩
/-- Rotation entry 2057 in the three-prime certificates modulo 17. -/
def o17x2057 : Panels.Entry := ⟨((-229,-22,-110),(110,5,-230),(-22,254,-5)),2,1,15⟩
/-- Rotation entry 2058 in the three-prime certificates modulo 17. -/
def o17x2058 : Panels.Entry := ⟨((-149,-170,-118),(-82,-85,226),(-190,170,-5)),2,3,2⟩
/-- Rotation entry 2059 in the three-prime certificates modulo 17. -/
def o17x2059 : Panels.Entry := ⟨((-85,-230,70),(-238,91,10),(-34,-62,-245)),4,1,17⟩
/-- Rotation entry 2060 in the three-prime certificates modulo 17. -/
def o17x2060 : Panels.Entry := ⟨((-187,-166,50),(170,-190,5),(34,37,250)),1,1,18⟩
/-- Rotation entry 2061 in the three-prime certificates modulo 17. -/
def o17x2061 : Panels.Entry := ⟨((-187,134,-110),(34,187,170),(170,110,-155)),2,1,18⟩
/-- Rotation entry 2062 in the three-prime certificates modulo 17. -/
def o17x2062 : Panels.Entry := ⟨((-245,34,-62),(70,85,-230),(10,238,91)),1,6,3⟩
/-- Rotation entry 2063 in the three-prime certificates modulo 17. -/
def o17x2063 : Panels.Entry := ⟨((-187,-170,-34),(-170,170,85),(-34,85,-238)),3,3,0⟩
/-- Rotation entry 2064 in the three-prime certificates modulo 17. -/
def o17x2064 : Panels.Entry := ⟨((-5,50,-250),(250,50,5),(-50,245,50)),4,0,16⟩
/-- Rotation entry 2065 in the three-prime certificates modulo 17. -/
def o17x2065 : Panels.Entry := ⟨((-197,-146,70),(-154,203,-10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 2066 in the three-prime certificates modulo 17. -/
def o17x2066 : Panels.Entry := ⟨((-85,-230,-70),(34,62,-245),(-238,91,-10)),3,1,18⟩
/-- Rotation entry 2067 in the three-prime certificates modulo 17. -/
def o17x2067 : Panels.Entry := ⟨((-187,-134,-110),(34,-187,170),(170,-110,-155)),4,4,17⟩
/-- Rotation entry 2068 in the three-prime certificates modulo 17. -/
def o17x2068 : Panels.Entry := ⟨((85,170,-170),(70,-190,-155),(-230,5,-110)),3,0,16⟩
/-- Rotation entry 2069 in the three-prime certificates modulo 17. -/
def o17x2069 : Panels.Entry := ⟨((85,170,-170),(-142,181,110),(-194,-58,-155)),3,4,11⟩
/-- Rotation entry 2070 in the three-prime certificates modulo 17. -/
def o17x2070 : Panels.Entry := ⟨((-231,0,108),(0,255,0),(108,0,231)),0,3,2⟩
/-- Rotation entry 2071 in the three-prime certificates modulo 17. -/
def o17x2071 : Panels.Entry := ⟨((-231,108,0),(0,0,-255),(-108,-231,0)),0,4,1⟩
/-- Rotation entry 2072 in the three-prime certificates modulo 17. -/
def o17x2072 : Panels.Entry := ⟨((5,-110,-230),(254,22,-5),(22,-229,110)),4,1,6⟩
/-- Rotation entry 2073 in the three-prime certificates modulo 17. -/
def o17x2073 : Panels.Entry := ⟨((-59,-238,-70),(-70,85,-230),(-238,34,85)),4,4,2⟩
/-- Rotation entry 2074 in the three-prime certificates modulo 17. -/
def o17x2074 : Panels.Entry := ⟨((-153,0,204),(-204,0,-153),(0,-255,0)),0,3,0⟩
/-- Rotation entry 2075 in the three-prime certificates modulo 17. -/
def o17x2075 : Panels.Entry := ⟨((-245,-50,-50),(50,5,-250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 2076 in the three-prime certificates modulo 17. -/
def o17x2076 : Panels.Entry := ⟨((-203,-50,-146),(-154,50,197),(10,-245,70)),1,3,12⟩
/-- Rotation entry 2077 in the three-prime certificates modulo 17. -/
def o17x2077 : Panels.Entry := ⟨((-181,-58,-170),(-142,194,85),(110,155,-170)),2,1,1⟩
/-- Rotation entry 2078 in the three-prime certificates modulo 17. -/
def o17x2078 : Panels.Entry := ⟨((-155,110,-170),(190,5,-170),(70,230,85)),3,0,1⟩
/-- Rotation entry 2079 in the three-prime certificates modulo 17. -/
def o17x2079 : Panels.Entry := ⟨((-155,110,170),(70,230,-85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 2080 in the three-prime certificates modulo 17. -/
def o17x2080 : Panels.Entry := ⟨((-225,-120,0),(72,-135,-204),(-96,180,-153)),0,2,1⟩
/-- Rotation entry 2081 in the three-prime certificates modulo 17. -/
def o17x2081 : Panels.Entry := ⟨((-225,72,96),(0,-204,153),(-120,-135,-180)),0,5,13⟩
/-- Rotation entry 2082 in the three-prime certificates modulo 17. -/
def o17x2082 : Panels.Entry := ⟨((-255,0,0),(0,-252,39),(0,39,252)),0,5,17⟩
/-- Rotation entry 2083 in the three-prime certificates modulo 17. -/
def o17x2083 : Panels.Entry := ⟨((-229,110,22),(22,-5,254),(110,230,-5)),2,3,13⟩
/-- Rotation entry 2084 in the three-prime certificates modulo 17. -/
def o17x2084 : Panels.Entry := ⟨((-187,34,170),(-50,-250,-5),(-166,37,-190)),3,1,7⟩
/-- Rotation entry 2085 in the three-prime certificates modulo 17. -/
def o17x2085 : Panels.Entry := ⟨((-107,230,-26),(226,110,43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 2086 in the three-prime certificates modulo 17. -/
def o17x2086 : Panels.Entry := ⟨((5,110,-230),(254,-22,-5),(22,229,110)),2,4,8⟩
/-- Rotation entry 2087 in the three-prime certificates modulo 17. -/
def o17x2087 : Panels.Entry := ⟨((-245,50,-50),(-70,-146,197),(10,203,154)),3,5,7⟩
/-- Rotation entry 2088 in the three-prime certificates modulo 17. -/
def o17x2088 : Panels.Entry := ⟨((-203,50,-146),(-154,-50,197),(10,245,70)),3,3,14⟩
/-- Rotation entry 2089 in the three-prime certificates modulo 17. -/
def o17x2089 : Panels.Entry := ⟨((-139,-98,-190),(-202,-14,155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 2090 in the three-prime certificates modulo 17. -/
def o17x2090 : Panels.Entry := ⟨((-181,58,-170),(-142,-194,85),(110,-155,-170)),4,4,4⟩
/-- Rotation entry 2091 in the three-prime certificates modulo 17. -/
def o17x2091 : Panels.Entry := ⟨((-85,170,-170),(-34,-187,-170),(238,34,-85)),2,1,0⟩
/-- Rotation entry 2092 in the three-prime certificates modulo 17. -/
def o17x2092 : Panels.Entry := ⟨((-203,50,-146),(-154,-50,197),(-10,-245,-70)),3,3,14⟩
/-- Rotation entry 2093 in the three-prime certificates modulo 17. -/
def o17x2093 : Panels.Entry := ⟨((-181,142,-110),(-170,-85,170),(58,194,155)),4,1,11⟩
/-- Rotation entry 2094 in the three-prime certificates modulo 17. -/
def o17x2094 : Panels.Entry := ⟨((85,70,-230),(170,155,110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 2095 in the three-prime certificates modulo 17. -/
def o17x2095 : Panels.Entry := ⟨((-85,230,-70),(34,-62,-245),(-238,-91,-10)),1,4,17⟩
/-- Rotation entry 2096 in the three-prime certificates modulo 17. -/
def o17x2096 : Panels.Entry := ⟨((-197,146,70),(-154,-203,-10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 2097 in the three-prime certificates modulo 17. -/
def o17x2097 : Panels.Entry := ⟨((-245,-10,70),(-62,-91,-230),(-34,238,-85)),3,1,14⟩
/-- Rotation entry 2098 in the three-prime certificates modulo 17. -/
def o17x2098 : Panels.Entry := ⟨((-187,170,-34),(-170,-170,85),(34,85,238)),1,3,0⟩
/-- Rotation entry 2099 in the three-prime certificates modulo 17. -/
def o17x2099 : Panels.Entry := ⟨((85,238,34),(170,-34,-187),(-170,85,-170)),1,5,0⟩
/-- Rotation entry 2100 in the three-prime certificates modulo 17. -/
def o17x2100 : Panels.Entry := ⟨((-85,230,70),(-238,-91,10),(-34,62,-245)),2,4,18⟩
/-- Rotation entry 2101 in the three-prime certificates modulo 17. -/
def o17x2101 : Panels.Entry := ⟨((-187,166,50),(170,190,5),(34,-37,250)),3,4,17⟩
/-- Rotation entry 2102 in the three-prime certificates modulo 17. -/
def o17x2102 : Panels.Entry := ⟨((85,-70,-230),(238,-10,91),(34,245,-62)),3,3,17⟩
/-- Rotation entry 2103 in the three-prime certificates modulo 17. -/
def o17x2103 : Panels.Entry := ⟨((-107,226,-50),(-26,43,250),(230,110,5)),1,4,13⟩
/-- Rotation entry 2104 in the three-prime certificates modulo 17. -/
def o17x2104 : Panels.Entry := ⟨((-135,-72,204),(180,96,153),(-120,225,0)),0,5,1⟩
/-- Rotation entry 2105 in the three-prime certificates modulo 17. -/
def o17x2105 : Panels.Entry := ⟨((-15,-252,-36),(180,-36,177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 2106 in the three-prime certificates modulo 17. -/
def o17x2106 : Panels.Entry := ⟨((-107,-226,50),(230,-110,-5),(-26,-43,-250)),4,1,12⟩
/-- Rotation entry 2107 in the three-prime certificates modulo 17. -/
def o17x2107 : Panels.Entry := ⟨((-85,-194,142),(170,-155,-110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 2108 in the three-prime certificates modulo 17. -/
def o17x2108 : Panels.Entry := ⟨((-225,96,72),(-120,-180,-135),(0,-153,204)),0,6,10⟩
/-- Rotation entry 2109 in the three-prime certificates modulo 17. -/
def o17x2109 : Panels.Entry := ⟨((-5,-50,250),(-110,226,43),(-230,-107,-26)),1,5,9⟩
/-- Rotation entry 2110 in the three-prime certificates modulo 17. -/
def o17x2110 : Panels.Entry := ⟨((-245,10,70),(-50,-203,-146),(-50,154,-197)),1,6,12⟩
/-- Rotation entry 2111 in the three-prime certificates modulo 17. -/
def o17x2111 : Panels.Entry := ⟨((-155,-14,202),(70,235,70),(190,-98,139)),1,6,15⟩
/-- Rotation entry 2112 in the three-prime certificates modulo 17. -/
def o17x2112 : Panels.Entry := ⟨((-203,-146,50),(-10,-70,-245),(154,-197,50)),2,4,16⟩
/-- Rotation entry 2113 in the three-prime certificates modulo 17. -/
def o17x2113 : Panels.Entry := ⟨((-133,-206,70),(-190,70,-155),(-106,133,190)),4,4,7⟩
/-- Rotation entry 2114 in the three-prime certificates modulo 17. -/
def o17x2114 : Panels.Entry := ⟨((-5,-250,50),(-50,50,245),(-250,-5,-50)),4,0,14⟩
/-- Rotation entry 2115 in the three-prime certificates modulo 17. -/
def o17x2115 : Panels.Entry := ⟨((-133,-190,-106),(206,-70,-133),(70,-155,190)),1,3,13⟩
/-- Rotation entry 2116 in the three-prime certificates modulo 17. -/
def o17x2116 : Panels.Entry := ⟨((-181,110,-142),(-58,155,194),(-170,-170,85)),1,3,16⟩
/-- Rotation entry 2117 in the three-prime certificates modulo 17. -/
def o17x2117 : Panels.Entry := ⟨((85,-170,170),(238,85,-34),(-34,170,187)),2,3,0⟩
/-- Rotation entry 2118 in the three-prime certificates modulo 17. -/
def o17x2118 : Panels.Entry := ⟨((-107,226,50),(26,-43,250),(-230,-110,5)),2,4,14⟩
/-- Rotation entry 2119 in the three-prime certificates modulo 17. -/
def o17x2119 : Panels.Entry := ⟨((-149,82,190),(-170,85,-170),(118,226,-5)),1,4,6⟩
/-- Rotation entry 2120 in the three-prime certificates modulo 17. -/
def o17x2120 : Panels.Entry := ⟨((-155,-170,110),(-170,34,-187),(110,-187,-134)),2,6,2⟩
/-- Rotation entry 2121 in the three-prime certificates modulo 17. -/
def o17x2121 : Panels.Entry := ⟨((-245,70,-10),(-50,-197,-154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 2122 in the three-prime certificates modulo 17. -/
def o17x2122 : Panels.Entry := ⟨((-85,-238,-34),(170,-34,-187),(-170,85,-170)),1,5,0⟩
/-- Rotation entry 2123 in the three-prime certificates modulo 17. -/
def o17x2123 : Panels.Entry := ⟨((-133,-106,-190),(-206,133,70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 2124 in the three-prime certificates modulo 17. -/
def o17x2124 : Panels.Entry := ⟨((-5,-254,22),(230,5,110),(110,-22,-229)),1,6,10⟩
/-- Rotation entry 2125 in the three-prime certificates modulo 17. -/
def o17x2125 : Panels.Entry := ⟨((-91,-238,10),(230,-85,70),(62,-34,-245)),2,1,3⟩
/-- Rotation entry 2126 in the three-prime certificates modulo 17. -/
def o17x2126 : Panels.Entry := ⟨((-155,-170,110),(-110,187,134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 2127 in the three-prime certificates modulo 17. -/
def o17x2127 : Panels.Entry := ⟨((-85,-170,-170),(-194,155,-58),(-142,-110,181)),4,3,15⟩
/-- Rotation entry 2128 in the three-prime certificates modulo 17. -/
def o17x2128 : Panels.Entry := ⟨((-229,-22,110),(-110,-5,-230),(22,-254,-5)),1,1,16⟩
/-- Rotation entry 2129 in the three-prime certificates modulo 17. -/
def o17x2129 : Panels.Entry := ⟨((-155,-58,194),(170,-170,85),(110,181,142)),4,6,6⟩
/-- Rotation entry 2130 in the three-prime certificates modulo 17. -/
def o17x2130 : Panels.Entry := ⟨((135,-120,180),(-12,-216,-135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 2131 in the three-prime certificates modulo 17. -/
def o17x2131 : Panels.Entry := ⟨((-85,-226,82),(170,-118,-149),(170,5,190)),2,5,18⟩
/-- Rotation entry 2132 in the three-prime certificates modulo 17. -/
def o17x2132 : Panels.Entry := ⟨((-135,216,-12),(-120,-63,216),(-180,-120,-135)),0,5,6⟩
/-- Rotation entry 2133 in the three-prime certificates modulo 17. -/
def o17x2133 : Panels.Entry := ⟨((135,-204,72),(180,153,96),(-120,0,225)),0,6,2⟩
/-- Rotation entry 2134 in the three-prime certificates modulo 17. -/
def o17x2134 : Panels.Entry := ⟨((-135,-120,180),(-216,63,-120),(-12,216,135)),0,4,13⟩
/-- Rotation entry 2135 in the three-prime certificates modulo 17. -/
def o17x2135 : Panels.Entry := ⟨((-15,180,-180),(-252,15,36),(36,180,177)),0,3,7⟩
/-- Rotation entry 2136 in the three-prime certificates modulo 17. -/
def o17x2136 : Panels.Entry := ⟨((-91,230,-62),(-238,-85,34),(10,70,245)),2,3,16⟩
/-- Rotation entry 2137 in the three-prime certificates modulo 17. -/
def o17x2137 : Panels.Entry := ⟨((203,146,-50),(154,-197,50),(10,70,245)),2,4,16⟩
/-- Rotation entry 2138 in the three-prime certificates modulo 17. -/
def o17x2138 : Panels.Entry := ⟨((-155,202,14),(-70,-70,235),(190,139,98)),2,6,11⟩
/-- Rotation entry 2139 in the three-prime certificates modulo 17. -/
def o17x2139 : Panels.Entry := ⟨((187,170,34),(134,-110,-187),(110,-155,170)),3,3,4⟩
/-- Rotation entry 2140 in the three-prime certificates modulo 17. -/
def o17x2140 : Panels.Entry := ⟨((59,238,-70),(-238,34,-85),(-70,85,230)),3,4,3⟩
/-- Rotation entry 2141 in the three-prime certificates modulo 17. -/
def o17x2141 : Panels.Entry := ⟨((85,170,-170),(-194,-58,-155),(-142,181,110)),3,4,11⟩
/-- Rotation entry 2142 in the three-prime certificates modulo 17. -/
def o17x2142 : Panels.Entry := ⟨((5,226,-118),(-170,-85,-170),(-190,82,149)),3,6,12⟩
/-- Rotation entry 2143 in the three-prime certificates modulo 17. -/
def o17x2143 : Panels.Entry := ⟨((-85,142,194),(-170,110,-155),(170,181,-58)),3,6,18⟩
/-- Rotation entry 2144 in the three-prime certificates modulo 17. -/
def o17x2144 : Panels.Entry := ⟨((-91,238,10),(-230,-85,-70),(62,34,-245)),4,4,3⟩
/-- Rotation entry 2145 in the three-prime certificates modulo 17. -/
def o17x2145 : Panels.Entry := ⟨((133,206,-70),(-190,70,-155),(-106,133,190)),4,4,7⟩
/-- Rotation entry 2146 in the three-prime certificates modulo 17. -/
def o17x2146 : Panels.Entry := ⟨((187,134,110),(34,-187,170),(170,-110,-155)),4,4,17⟩
/-- Rotation entry 2147 in the three-prime certificates modulo 17. -/
def o17x2147 : Panels.Entry := ⟨((-85,238,34),(-230,-70,-85),(-70,-59,238)),4,5,4⟩
/-- Rotation entry 2148 in the three-prime certificates modulo 17. -/
def o17x2148 : Panels.Entry := ⟨((149,190,-82),(170,-170,-85),(-118,-5,-226)),3,3,5⟩
/-- Rotation entry 2149 in the three-prime certificates modulo 17. -/
def o17x2149 : Panels.Entry := ⟨((-5,170,-190),(110,-170,-155),(230,85,70)),4,0,3⟩
/-- Rotation entry 2150 in the three-prime certificates modulo 17. -/
def o17x2150 : Panels.Entry := ⟨((-135,216,12),(-180,-120,135),(-120,-63,-216)),0,6,5⟩
/-- Rotation entry 2151 in the three-prime certificates modulo 17. -/
def o17x2151 : Panels.Entry := ⟨((255,0,0),(0,39,-252),(0,252,39)),0,6,18⟩
/-- Rotation entry 2152 in the three-prime certificates modulo 17. -/
def o17x2152 : Panels.Entry := ⟨((-149,190,-82),(-170,-170,-85),(-118,5,226)),2,2,8⟩
/-- Rotation entry 2153 in the three-prime certificates modulo 17. -/
def o17x2153 : Panels.Entry := ⟨((107,230,-26),(226,-110,-43),(-50,-5,-250)),2,3,6⟩
/-- Rotation entry 2154 in the three-prime certificates modulo 17. -/
def o17x2154 : Panels.Entry := ⟨((155,110,-170),(170,-187,34),(110,134,187)),2,5,4⟩
/-- Rotation entry 2155 in the three-prime certificates modulo 17. -/
def o17x2155 : Panels.Entry := ⟨((-5,226,-118),(170,-85,-170),(-190,-82,-149)),2,6,13⟩
/-- Rotation entry 2156 in the three-prime certificates modulo 17. -/
def o17x2156 : Panels.Entry := ⟨((5,250,50),(110,43,-226),(-230,26,-107)),3,5,13⟩
/-- Rotation entry 2157 in the three-prime certificates modulo 17. -/
def o17x2157 : Panels.Entry := ⟨((245,50,-50),(-70,197,-146),(10,154,203)),2,6,6⟩
/-- Rotation entry 2158 in the three-prime certificates modulo 17. -/
def o17x2158 : Panels.Entry := ⟨((155,170,-110),(194,-85,142),(58,-170,-181)),2,2,2⟩
/-- Rotation entry 2159 in the three-prime certificates modulo 17. -/
def o17x2159 : Panels.Entry := ⟨((-135,72,204),(-120,-225,0),(180,-96,153)),0,6,4⟩
/-- Rotation entry 2160 in the three-prime certificates modulo 17. -/
def o17x2160 : Panels.Entry := ⟨((-85,34,238),(-170,-187,-34),(170,-170,85)),4,6,0⟩
/-- Rotation entry 2161 in the three-prime certificates modulo 17. -/
def o17x2161 : Panels.Entry := ⟨((-85,-34,238),(-170,187,-34),(170,170,85)),2,5,0⟩
/-- Rotation entry 2162 in the three-prime certificates modulo 17. -/
def o17x2162 : Panels.Entry := ⟨((-85,230,-70),(-170,-110,-155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 2163 in the three-prime certificates modulo 17. -/
def o17x2163 : Panels.Entry := ⟨((-225,72,96),(0,-204,153),(120,135,180)),0,5,13⟩
/-- Rotation entry 2164 in the three-prime certificates modulo 17. -/
def o17x2164 : Panels.Entry := ⟨((-107,26,230),(-226,43,-110),(50,250,-5)),4,4,8⟩
/-- Rotation entry 2165 in the three-prime certificates modulo 17. -/
def o17x2165 : Panels.Entry := ⟨((-15,180,180),(252,-15,36),(-36,-180,177)),0,2,8⟩
/-- Rotation entry 2166 in the three-prime certificates modulo 17. -/
def o17x2166 : Panels.Entry := ⟨((15,252,-36),(-180,36,177),(-180,-15,-180)),0,6,9⟩
/-- Rotation entry 2167 in the three-prime certificates modulo 17. -/
def o17x2167 : Panels.Entry := ⟨((155,190,-70),(202,-139,70),(14,-98,-235)),3,1,10⟩
/-- Rotation entry 2168 in the three-prime certificates modulo 17. -/
def o17x2168 : Panels.Entry := ⟨((-85,70,-230),(34,-238,-85),(238,59,-70)),4,1,18⟩
/-- Rotation entry 2169 in the three-prime certificates modulo 17. -/
def o17x2169 : Panels.Entry := ⟨((187,50,-166),(-170,5,-190),(-34,250,37)),4,3,17⟩
/-- Rotation entry 2170 in the three-prime certificates modulo 17. -/
def o17x2170 : Panels.Entry := ⟨((85,194,-142),(170,-155,-110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 2171 in the three-prime certificates modulo 17. -/
def o17x2171 : Panels.Entry := ⟨((-15,180,180),(252,-15,36),(36,180,-177)),0,2,8⟩
/-- Rotation entry 2172 in the three-prime certificates modulo 17. -/
def o17x2172 : Panels.Entry := ⟨((177,-36,-180),(180,-15,180),(36,252,-15)),0,4,15⟩
/-- Rotation entry 2173 in the three-prime certificates modulo 17. -/
def o17x2173 : Panels.Entry := ⟨((-63,120,-216),(-216,-135,-12),(120,-180,-135)),0,3,15⟩
/-- Rotation entry 2174 in the three-prime certificates modulo 17. -/
def o17x2174 : Panels.Entry := ⟨((245,10,-70),(50,154,197),(-50,203,-146)),3,5,14⟩
/-- Rotation entry 2175 in the three-prime certificates modulo 17. -/
def o17x2175 : Panels.Entry := ⟨((37,34,-250),(-166,-187,-50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 2176 in the three-prime certificates modulo 17. -/
def o17x2176 : Panels.Entry := ⟨((133,106,-190),(-206,133,-70),(-70,-190,-155)),2,4,9⟩
/-- Rotation entry 2177 in the three-prime certificates modulo 17. -/
def o17x2177 : Panels.Entry := ⟨((91,-10,-238),(230,70,85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 2178 in the three-prime certificates modulo 17. -/
def o17x2178 : Panels.Entry := ⟨((-5,254,-22),(230,-5,-110),(-110,-22,-229)),4,6,15⟩
/-- Rotation entry 2179 in the three-prime certificates modulo 17. -/
def o17x2179 : Panels.Entry := ⟨((135,204,72),(120,0,-225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 2180 in the three-prime certificates modulo 17. -/
def o17x2180 : Panels.Entry := ⟨((5,230,-110),(250,-26,-43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 2181 in the three-prime certificates modulo 17. -/
def o17x2181 : Panels.Entry := ⟨((-37,250,-34),(166,50,187),(-190,-5,170)),3,3,1⟩
/-- Rotation entry 2182 in the three-prime certificates modulo 17. -/
def o17x2182 : Panels.Entry := ⟨((-245,62,34),(-70,-230,-85),(-10,91,-238)),3,6,1⟩
/-- Rotation entry 2183 in the three-prime certificates modulo 17. -/
def o17x2183 : Panels.Entry := ⟨((-155,14,-202),(-190,-98,139),(-70,235,70)),4,6,10⟩
/-- Rotation entry 2184 in the three-prime certificates modulo 17. -/
def o17x2184 : Panels.Entry := ⟨((-155,190,-70),(-14,-98,-235),(-202,-139,70)),2,4,15⟩
/-- Rotation entry 2185 in the three-prime certificates modulo 17. -/
def o17x2185 : Panels.Entry := ⟨((-85,70,230),(238,-10,91),(34,245,-62)),3,3,17⟩
/-- Rotation entry 2186 in the three-prime certificates modulo 17. -/
def o17x2186 : Panels.Entry := ⟨((-155,170,-110),(-170,-34,187),(-110,-187,-134)),3,6,3⟩
/-- Rotation entry 2187 in the three-prime certificates modulo 17. -/
def o17x2187 : Panels.Entry := ⟨((-245,50,50),(-10,-203,154),(70,146,197)),4,6,8⟩
/-- Rotation entry 2188 in the three-prime certificates modulo 17. -/
def o17x2188 : Panels.Entry := ⟨((85,170,-170),(34,170,187),(-238,85,-34)),3,2,0⟩
/-- Rotation entry 2189 in the three-prime certificates modulo 17. -/
def o17x2189 : Panels.Entry := ⟨((85,230,-70),(-34,85,238),(-238,70,-59)),4,2,17⟩
/-- Rotation entry 2190 in the three-prime certificates modulo 17. -/
def o17x2190 : Panels.Entry := ⟨((-187,170,34),(134,110,187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 2191 in the three-prime certificates modulo 17. -/
def o17x2191 : Panels.Entry := ⟨((-37,166,-190),(-250,-50,5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 2192 in the three-prime certificates modulo 17. -/
def o17x2192 : Panels.Entry := ⟨((155,110,-170),(170,-187,34),(-110,-134,-187)),2,5,4⟩
/-- Rotation entry 2193 in the three-prime certificates modulo 17. -/
def o17x2193 : Panels.Entry := ⟨((5,-190,-170),(226,82,-85),(-118,149,-170)),2,4,1⟩
/-- Rotation entry 2194 in the three-prime certificates modulo 17. -/
def o17x2194 : Panels.Entry := ⟨((-181,110,142),(58,-155,194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 2195 in the three-prime certificates modulo 17. -/
def o17x2195 : Panels.Entry := ⟨((5,230,110),(190,70,-155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 2196 in the three-prime certificates modulo 17. -/
def o17x2196 : Panels.Entry := ⟨((-85,170,-170),(230,110,-5),(-70,155,190)),2,0,14⟩
/-- Rotation entry 2197 in the three-prime certificates modulo 17. -/
def o17x2197 : Panels.Entry := ⟨((63,216,-120),(216,12,135),(-120,135,180)),0,4,12⟩
/-- Rotation entry 2198 in the three-prime certificates modulo 17. -/
def o17x2198 : Panels.Entry := ⟨((-181,170,-58),(-110,-170,-155),(142,85,-194)),1,2,2⟩
/-- Rotation entry 2199 in the three-prime certificates modulo 17. -/
def o17x2199 : Panels.Entry := ⟨((-235,70,-70),(-98,-139,190),(14,202,155)),3,1,6⟩
/-- Rotation entry 2200 in the three-prime certificates modulo 17. -/
def o17x2200 : Panels.Entry := ⟨((91,230,-62),(10,-70,-245),(-238,85,-34)),3,2,9⟩
/-- Rotation entry 2201 in the three-prime certificates modulo 17. -/
def o17x2201 : Panels.Entry := ⟨((-37,190,-166),(250,5,-50),(34,170,187)),3,2,13⟩
/-- Rotation entry 2202 in the three-prime certificates modulo 17. -/
def o17x2202 : Panels.Entry := ⟨((-59,-70,238),(238,-85,34),(70,230,85)),3,2,1⟩
/-- Rotation entry 2203 in the three-prime certificates modulo 17. -/
def o17x2203 : Panels.Entry := ⟨((-139,202,70),(-98,14,-235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 2204 in the three-prime certificates modulo 17. -/
def o17x2204 : Panels.Entry := ⟨((-133,70,206),(190,155,70),(106,-190,133)),3,2,5⟩
/-- Rotation entry 2205 in the three-prime certificates modulo 17. -/
def o17x2205 : Panels.Entry := ⟨((-139,-202,70),(-98,-14,-235),(-190,155,70)),2,1,8⟩
/-- Rotation entry 2206 in the three-prime certificates modulo 17. -/
def o17x2206 : Panels.Entry := ⟨((-15,-180,-180),(-252,-15,36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 2207 in the three-prime certificates modulo 17. -/
def o17x2207 : Panels.Entry := ⟨((59,-238,-70),(-238,-34,-85),(-70,-85,230)),1,1,3⟩
/-- Rotation entry 2208 in the three-prime certificates modulo 17. -/
def o17x2208 : Panels.Entry := ⟨((85,-170,-170),(-194,58,-155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 2209 in the three-prime certificates modulo 17. -/
def o17x2209 : Panels.Entry := ⟨((187,-170,34),(134,110,-187),(110,155,170)),1,3,1⟩
/-- Rotation entry 2210 in the three-prime certificates modulo 17. -/
def o17x2210 : Panels.Entry := ⟨((5,-226,-118),(-170,85,-170),(-190,-82,149)),1,5,14⟩
/-- Rotation entry 2211 in the three-prime certificates modulo 17. -/
def o17x2211 : Panels.Entry := ⟨((-85,-142,194),(-170,-110,-155),(170,-181,-58)),1,5,17⟩
/-- Rotation entry 2212 in the three-prime certificates modulo 17. -/
def o17x2212 : Panels.Entry := ⟨((-91,-238,10),(-230,85,-70),(62,-34,-245)),2,1,3⟩
/-- Rotation entry 2213 in the three-prime certificates modulo 17. -/
def o17x2213 : Panels.Entry := ⟨((133,-206,-70),(-190,-70,-155),(-106,-133,190)),2,1,5⟩
/-- Rotation entry 2214 in the three-prime certificates modulo 17. -/
def o17x2214 : Panels.Entry := ⟨((187,-134,110),(34,187,170),(170,110,-155)),2,1,18⟩
/-- Rotation entry 2215 in the three-prime certificates modulo 17. -/
def o17x2215 : Panels.Entry := ⟨((-85,-238,34),(-230,70,-85),(-70,59,238)),2,6,1⟩
/-- Rotation entry 2216 in the three-prime certificates modulo 17. -/
def o17x2216 : Panels.Entry := ⟨((203,-146,-50),(154,197,50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 2217 in the three-prime certificates modulo 17. -/
def o17x2217 : Panels.Entry := ⟨((85,-70,230),(34,245,62),(238,-10,-91)),4,2,18⟩
/-- Rotation entry 2218 in the three-prime certificates modulo 17. -/
def o17x2218 : Panels.Entry := ⟨((-91,-230,-62),(-238,85,34),(10,-70,245)),4,3,10⟩
/-- Rotation entry 2219 in the three-prime certificates modulo 17. -/
def o17x2219 : Panels.Entry := ⟨((-155,-202,14),(-70,70,235),(190,-139,98)),4,5,13⟩
/-- Rotation entry 2220 in the three-prime certificates modulo 17. -/
def o17x2220 : Panels.Entry := ⟨((149,-190,-82),(170,170,-85),(-118,5,-226)),1,3,7⟩
/-- Rotation entry 2221 in the three-prime certificates modulo 17. -/
def o17x2221 : Panels.Entry := ⟨((-5,-170,-190),(110,170,-155),(230,-85,70)),2,0,3⟩
/-- Rotation entry 2222 in the three-prime certificates modulo 17. -/
def o17x2222 : Panels.Entry := ⟨((-135,-216,12),(-180,120,135),(-120,63,-216)),0,5,7⟩
/-- Rotation entry 2223 in the three-prime certificates modulo 17. -/
def o17x2223 : Panels.Entry := ⟨((255,0,0),(0,-39,-252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 2224 in the three-prime certificates modulo 17. -/
def o17x2224 : Panels.Entry := ⟨((5,-250,50),(110,-43,-226),(-230,-26,-107)),1,6,11⟩
/-- Rotation entry 2225 in the three-prime certificates modulo 17. -/
def o17x2225 : Panels.Entry := ⟨((-149,-190,-82),(-170,170,-85),(-118,-5,226)),4,2,6⟩
/-- Rotation entry 2226 in the three-prime certificates modulo 17. -/
def o17x2226 : Panels.Entry := ⟨((107,-230,-26),(226,110,-43),(-50,5,-250)),4,3,8⟩
/-- Rotation entry 2227 in the three-prime certificates modulo 17. -/
def o17x2227 : Panels.Entry := ⟨((-5,-226,-118),(170,85,-170),(-190,82,-149)),4,5,11⟩
/-- Rotation entry 2228 in the three-prime certificates modulo 17. -/
def o17x2228 : Panels.Entry := ⟨((155,-110,-170),(170,187,34),(110,-134,187)),4,6,1⟩
/-- Rotation entry 2229 in the three-prime certificates modulo 17. -/
def o17x2229 : Panels.Entry := ⟨((5,-50,250),(-190,166,37),(-170,-187,-34)),4,6,16⟩
/-- Rotation entry 2230 in the three-prime certificates modulo 17. -/
def o17x2230 : Panels.Entry := ⟨((245,-50,-50),(-70,-197,-146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 2231 in the three-prime certificates modulo 17. -/
def o17x2231 : Panels.Entry := ⟨((155,-170,-110),(194,85,142),(58,170,-181)),4,2,2⟩
/-- Rotation entry 2232 in the three-prime certificates modulo 17. -/
def o17x2232 : Panels.Entry := ⟨((-135,-72,204),(-120,225,0),(180,96,153)),0,5,1⟩
/-- Rotation entry 2233 in the three-prime certificates modulo 17. -/
def o17x2233 : Panels.Entry := ⟨((-85,-230,-70),(-170,110,-155),(170,-5,-190)),3,0,18⟩
/-- Rotation entry 2234 in the three-prime certificates modulo 17. -/
def o17x2234 : Panels.Entry := ⟨((-225,-72,96),(0,204,153),(120,-135,180)),0,6,11⟩
/-- Rotation entry 2235 in the three-prime certificates modulo 17. -/
def o17x2235 : Panels.Entry := ⟨((-107,-26,230),(-226,-43,-110),(50,-250,-5)),2,1,6⟩
/-- Rotation entry 2236 in the three-prime certificates modulo 17. -/
def o17x2236 : Panels.Entry := ⟨((-15,-180,180),(252,15,36),(-36,180,177)),0,2,6⟩
/-- Rotation entry 2237 in the three-prime certificates modulo 17. -/
def o17x2237 : Panels.Entry := ⟨((15,-252,-36),(-180,-36,177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 2238 in the three-prime certificates modulo 17. -/
def o17x2238 : Panels.Entry := ⟨((155,-190,-70),(202,139,70),(14,98,-235)),1,4,16⟩
/-- Rotation entry 2239 in the three-prime certificates modulo 17. -/
def o17x2239 : Panels.Entry := ⟨((187,-50,-166),(-170,-5,-190),(-34,-250,37)),2,3,18⟩
/-- Rotation entry 2240 in the three-prime certificates modulo 17. -/
def o17x2240 : Panels.Entry := ⟨((-85,-70,-230),(34,238,-85),(238,-59,-70)),2,4,17⟩
/-- Rotation entry 2241 in the three-prime certificates modulo 17. -/
def o17x2241 : Panels.Entry := ⟨((85,-194,-142),(170,155,-110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 2242 in the three-prime certificates modulo 17. -/
def o17x2242 : Panels.Entry := ⟨((177,36,-180),(180,15,180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 2243 in the three-prime certificates modulo 17. -/
def o17x2243 : Panels.Entry := ⟨((-15,-180,180),(252,15,36),(36,-180,-177)),0,2,6⟩
/-- Rotation entry 2244 in the three-prime certificates modulo 17. -/
def o17x2244 : Panels.Entry := ⟨((-63,-120,-216),(-216,135,-12),(120,180,-135)),0,3,9⟩
/-- Rotation entry 2245 in the three-prime certificates modulo 17. -/
def o17x2245 : Panels.Entry := ⟨((-135,-216,-12),(-120,63,216),(-180,120,-135)),0,6,8⟩
/-- Rotation entry 2246 in the three-prime certificates modulo 17. -/
def o17x2246 : Panels.Entry := ⟨((245,-10,-70),(50,-154,197),(-50,-203,-146)),1,6,12⟩
/-- Rotation entry 2247 in the three-prime certificates modulo 17. -/
def o17x2247 : Panels.Entry := ⟨((37,-34,-250),(-166,187,-50),(190,170,5)),4,1,2⟩
/-- Rotation entry 2248 in the three-prime certificates modulo 17. -/
def o17x2248 : Panels.Entry := ⟨((91,10,-238),(230,-70,85),(-62,-245,-34)),2,3,1⟩
/-- Rotation entry 2249 in the three-prime certificates modulo 17. -/
def o17x2249 : Panels.Entry := ⟨((-5,-254,-22),(230,5,-110),(-110,22,-229)),2,5,9⟩
/-- Rotation entry 2250 in the three-prime certificates modulo 17. -/
def o17x2250 : Panels.Entry := ⟨((-155,-14,-202),(-190,98,139),(-70,-235,70)),2,5,16⟩
/-- Rotation entry 2251 in the three-prime certificates modulo 17. -/
def o17x2251 : Panels.Entry := ⟨((135,-204,72),(120,0,-225),(-180,-153,-96)),0,6,2⟩
/-- Rotation entry 2252 in the three-prime certificates modulo 17. -/
def o17x2252 : Panels.Entry := ⟨((-37,-250,-34),(166,-50,187),(-190,5,170)),1,3,4⟩
/-- Rotation entry 2253 in the three-prime certificates modulo 17. -/
def o17x2253 : Panels.Entry := ⟨((-245,-62,34),(-70,230,-85),(-10,-91,-238)),1,5,4⟩
/-- Rotation entry 2254 in the three-prime certificates modulo 17. -/
def o17x2254 : Panels.Entry := ⟨((-155,-202,14),(-70,70,235),(-190,139,-98)),4,5,13⟩
/-- Rotation entry 2255 in the three-prime certificates modulo 17. -/
def o17x2255 : Panels.Entry := ⟨((5,-230,-110),(250,26,-43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 2256 in the three-prime certificates modulo 17. -/
def o17x2256 : Panels.Entry := ⟨((-85,-70,230),(238,10,91),(34,-245,-62)),1,3,18⟩
/-- Rotation entry 2257 in the three-prime certificates modulo 17. -/
def o17x2257 : Panels.Entry := ⟨((-155,-170,-110),(-170,34,187),(-110,187,-134)),1,5,3⟩
/-- Rotation entry 2258 in the three-prime certificates modulo 17. -/
def o17x2258 : Panels.Entry := ⟨((-155,-190,-70),(-14,98,-235),(-202,139,70)),4,1,9⟩
/-- Rotation entry 2259 in the three-prime certificates modulo 17. -/
def o17x2259 : Panels.Entry := ⟨((-245,-50,50),(-10,203,154),(70,-146,197)),2,5,6⟩
/-- Rotation entry 2260 in the three-prime certificates modulo 17. -/
def o17x2260 : Panels.Entry := ⟨((85,-170,-170),(34,-170,187),(-238,-85,-34)),1,2,0⟩
/-- Rotation entry 2261 in the three-prime certificates modulo 17. -/
def o17x2261 : Panels.Entry := ⟨((85,-230,-70),(-34,-85,238),(-238,-70,-59)),2,2,18⟩
/-- Rotation entry 2262 in the three-prime certificates modulo 17. -/
def o17x2262 : Panels.Entry := ⟨((-37,-166,-190),(-250,50,5),(34,187,-170)),1,1,9⟩
/-- Rotation entry 2263 in the three-prime certificates modulo 17. -/
def o17x2263 : Panels.Entry := ⟨((85,70,-230),(238,10,91),(34,-245,-62)),1,3,18⟩
/-- Rotation entry 2264 in the three-prime certificates modulo 17. -/
def o17x2264 : Panels.Entry := ⟨((155,-110,-170),(170,187,34),(-110,134,-187)),4,6,1⟩
/-- Rotation entry 2265 in the three-prime certificates modulo 17. -/
def o17x2265 : Panels.Entry := ⟨((5,190,-170),(226,-82,-85),(-118,-149,-170)),4,1,4⟩
/-- Rotation entry 2266 in the three-prime certificates modulo 17. -/
def o17x2266 : Panels.Entry := ⟨((-181,-110,142),(58,155,194),(-170,170,-85)),4,2,9⟩
/-- Rotation entry 2267 in the three-prime certificates modulo 17. -/
def o17x2267 : Panels.Entry := ⟨((5,-230,110),(190,-70,-155),(170,85,170)),3,0,8⟩
/-- Rotation entry 2268 in the three-prime certificates modulo 17. -/
def o17x2268 : Panels.Entry := ⟨((-85,-170,-170),(230,-110,-5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 2269 in the three-prime certificates modulo 17. -/
def o17x2269 : Panels.Entry := ⟨((63,-216,-120),(216,-12,135),(-120,-135,180)),0,1,14⟩
/-- Rotation entry 2270 in the three-prime certificates modulo 17. -/
def o17x2270 : Panels.Entry := ⟨((-37,-190,-166),(250,-5,-50),(34,-170,187)),1,2,11⟩
/-- Rotation entry 2271 in the three-prime certificates modulo 17. -/
def o17x2271 : Panels.Entry := ⟨((91,-230,-62),(10,70,-245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 2272 in the three-prime certificates modulo 17. -/
def o17x2272 : Panels.Entry := ⟨((-235,-70,-70),(-98,139,190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 2273 in the three-prime certificates modulo 17. -/
def o17x2273 : Panels.Entry := ⟨((-181,-170,-58),(-110,170,-155),(-142,85,194)),3,2,2⟩
/-- Rotation entry 2274 in the three-prime certificates modulo 17. -/
def o17x2274 : Panels.Entry := ⟨((-59,70,238),(238,85,34),(70,-230,85)),1,2,4⟩
/-- Rotation entry 2275 in the three-prime certificates modulo 17. -/
def o17x2275 : Panels.Entry := ⟨((-133,-70,206),(190,-155,70),(106,190,133)),1,2,7⟩
/-- Rotation entry 2276 in the three-prime certificates modulo 17. -/
def o17x2276 : Panels.Entry := ⟨((5,22,254),(-230,110,-5),(-110,-229,22)),3,6,11⟩
/-- Rotation entry 2277 in the three-prime certificates modulo 17. -/
def o17x2277 : Panels.Entry := ⟨((5,-170,190),(226,-85,-82),(118,170,149)),4,2,3⟩
/-- Rotation entry 2278 in the three-prime certificates modulo 17. -/
def o17x2278 : Panels.Entry := ⟨((37,34,250),(190,-170,-5),(-166,-187,50)),1,4,3⟩
/-- Rotation entry 2279 in the three-prime certificates modulo 17. -/
def o17x2279 : Panels.Entry := ⟨((-155,70,190),(-202,-70,-139),(14,-235,98)),1,3,14⟩
/-- Rotation entry 2280 in the three-prime certificates modulo 17. -/
def o17x2280 : Panels.Entry := ⟨((85,34,238),(230,-85,-70),(70,238,-59)),1,6,2⟩
/-- Rotation entry 2281 in the three-prime certificates modulo 17. -/
def o17x2281 : Panels.Entry := ⟨((-43,250,26),(-110,5,-230),(-226,-50,107)),3,2,10⟩
/-- Rotation entry 2282 in the three-prime certificates modulo 17. -/
def o17x2282 : Panels.Entry := ⟨((-197,-50,154),(-146,-50,-203),(-70,245,-10)),1,2,8⟩
/-- Rotation entry 2283 in the three-prime certificates modulo 17. -/
def o17x2283 : Panels.Entry := ⟨((37,-34,250),(190,170,-5),(-166,187,50)),3,1,3⟩
/-- Rotation entry 2284 in the three-prime certificates modulo 17. -/
def o17x2284 : Panels.Entry := ⟨((-181,170,-58),(-110,-170,-155),(-142,-85,194)),1,2,2⟩
/-- Rotation entry 2285 in the three-prime certificates modulo 17. -/
def o17x2285 : Panels.Entry := ⟨((-5,118,226),(170,170,-85),(190,-149,82)),1,6,16⟩
/-- Rotation entry 2286 in the three-prime certificates modulo 17. -/
def o17x2286 : Panels.Entry := ⟨((-91,62,230),(-10,245,-70),(238,34,85)),1,1,12⟩
/-- Rotation entry 2287 in the three-prime certificates modulo 17. -/
def o17x2287 : Panels.Entry := ⟨((5,-22,254),(-230,-110,-5),(-110,229,22)),1,5,13⟩
/-- Rotation entry 2288 in the three-prime certificates modulo 17. -/
def o17x2288 : Panels.Entry := ⟨((5,170,190),(226,85,-82),(118,-170,149)),2,2,3⟩
/-- Rotation entry 2289 in the three-prime certificates modulo 17. -/
def o17x2289 : Panels.Entry := ⟨((-155,-70,190),(-202,70,-139),(14,235,98)),3,3,12⟩
/-- Rotation entry 2290 in the three-prime certificates modulo 17. -/
def o17x2290 : Panels.Entry := ⟨((39,-252,0),(252,39,0),(0,0,255)),0,4,4⟩
/-- Rotation entry 2291 in the three-prime certificates modulo 17. -/
def o17x2291 : Panels.Entry := ⟨((85,-34,238),(230,85,-70),(70,-238,-59)),3,5,2⟩
/-- Rotation entry 2292 in the three-prime certificates modulo 17. -/
def o17x2292 : Panels.Entry := ⟨((-5,-118,226),(170,-170,-85),(190,149,82)),3,5,10⟩
/-- Rotation entry 2293 in the three-prime certificates modulo 17. -/
def o17x2293 : Panels.Entry := ⟨((-43,-250,26),(-110,-5,-230),(-226,50,107)),1,2,16⟩
/-- Rotation entry 2294 in the three-prime certificates modulo 17. -/
def o17x2294 : Panels.Entry := ⟨((-197,50,154),(-146,50,-203),(-70,-245,-10)),3,2,6⟩
/-- Rotation entry 2295 in the three-prime certificates modulo 17. -/
def o17x2295 : Panels.Entry := ⟨((-187,110,134),(-34,170,-187),(-170,-155,-110)),1,2,18⟩
/-- Rotation entry 2296 in the three-prime certificates modulo 17. -/
def o17x2296 : Panels.Entry := ⟨((139,-70,202),(98,235,14),(-190,70,155)),3,2,8⟩
/-- Rotation entry 2297 in the three-prime certificates modulo 17. -/
def o17x2297 : Panels.Entry := ⟨((-5,50,250),(-110,-226,43),(230,-107,26)),3,6,15⟩
/-- Rotation entry 2298 in the three-prime certificates modulo 17. -/
def o17x2298 : Panels.Entry := ⟨((139,70,202),(98,-235,14),(-190,-70,155)),1,2,6⟩
/-- Rotation entry 2299 in the three-prime certificates modulo 17. -/
def o17x2299 : Panels.Entry := ⟨((-187,-110,134),(-34,-170,-187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 2300 in the three-prime certificates modulo 17. -/
def o17x2300 : Panels.Entry := ⟨((-5,-50,250),(-110,226,43),(230,107,26)),1,5,9⟩
/-- Rotation entry 2301 in the three-prime certificates modulo 17. -/
def o17x2301 : Panels.Entry := ⟨((135,12,-216),(120,-216,63),(180,135,120)),0,6,7⟩
/-- Rotation entry 2302 in the three-prime certificates modulo 17. -/
def o17x2302 : Panels.Entry := ⟨((245,-34,-62),(70,85,230),(10,238,-91)),2,5,2⟩
/-- Rotation entry 2303 in the three-prime certificates modulo 17. -/
def o17x2303 : Panels.Entry := ⟨((5,230,-110),(-250,26,43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 2304 in the three-prime certificates modulo 17. -/
def o17x2304 : Panels.Entry := ⟨((-155,170,-110),(110,187,134),(170,34,-187)),3,6,3⟩
/-- Rotation entry 2305 in the three-prime certificates modulo 17. -/
def o17x2305 : Panels.Entry := ⟨((37,-166,-190),(-250,-50,-5),(-34,187,-170)),4,4,16⟩
/-- Rotation entry 2306 in the three-prime certificates modulo 17. -/
def o17x2306 : Panels.Entry := ⟨((181,170,-58),(142,-85,194),(-110,170,155)),4,3,3⟩
/-- Rotation entry 2307 in the three-prime certificates modulo 17. -/
def o17x2307 : Panels.Entry := ⟨((-149,-118,-170),(-82,226,-85),(190,5,-170)),3,4,1⟩
/-- Rotation entry 2308 in the three-prime certificates modulo 17. -/
def o17x2308 : Panels.Entry := ⟨((-155,-170,-110),(110,-187,134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 2309 in the three-prime certificates modulo 17. -/
def o17x2309 : Panels.Entry := ⟨((-155,190,70),(-190,-106,-133),(70,133,-206)),1,5,16⟩
/-- Rotation entry 2310 in the three-prime certificates modulo 17. -/
def o17x2310 : Panels.Entry := ⟨((37,190,-166),(250,-5,50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 2311 in the three-prime certificates modulo 17. -/
def o17x2311 : Panels.Entry := ⟨((155,70,-190),(190,-133,106),(-70,-206,-133)),3,5,12⟩
/-- Rotation entry 2312 in the three-prime certificates modulo 17. -/
def o17x2312 : Panels.Entry := ⟨((155,-70,-190),(190,133,106),(-70,206,-133)),1,6,14⟩
/-- Rotation entry 2313 in the three-prime certificates modulo 17. -/
def o17x2313 : Panels.Entry := ⟨((-177,180,36),(-180,-180,15),(-36,15,-252)),0,3,12⟩
/-- Rotation entry 2314 in the three-prime certificates modulo 17. -/
def o17x2314 : Panels.Entry := ⟨((135,-12,-216),(120,216,63),(180,-135,120)),0,5,5⟩
/-- Rotation entry 2315 in the three-prime certificates modulo 17. -/
def o17x2315 : Panels.Entry := ⟨((37,166,-190),(-250,50,-5),(-34,-187,-170)),2,1,10⟩
/-- Rotation entry 2316 in the three-prime certificates modulo 17. -/
def o17x2316 : Panels.Entry := ⟨((245,34,-62),(70,-85,230),(10,-238,-91)),4,6,2⟩
/-- Rotation entry 2317 in the three-prime certificates modulo 17. -/
def o17x2317 : Panels.Entry := ⟨((5,-230,-110),(-250,-26,43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 2318 in the three-prime certificates modulo 17. -/
def o17x2318 : Panels.Entry := ⟨((181,-170,-58),(142,85,194),(-110,-170,155)),2,3,3⟩
/-- Rotation entry 2319 in the three-prime certificates modulo 17. -/
def o17x2319 : Panels.Entry := ⟨((-149,118,-170),(-82,-226,-85),(190,-5,-170)),1,1,4⟩
/-- Rotation entry 2320 in the three-prime certificates modulo 17. -/
def o17x2320 : Panels.Entry := ⟨((-177,-180,36),(-180,180,15),(-36,-15,-252)),0,3,14⟩
/-- Rotation entry 2321 in the three-prime certificates modulo 17. -/
def o17x2321 : Panels.Entry := ⟨((-155,-190,70),(-190,106,-133),(70,-133,-206)),3,6,10⟩
/-- Rotation entry 2322 in the three-prime certificates modulo 17. -/
def o17x2322 : Panels.Entry := ⟨((37,-190,-166),(250,5,50),(-34,-170,187)),4,3,14⟩
/-- Rotation entry 2323 in the three-prime certificates modulo 17. -/
def o17x2323 : Panels.Entry := ⟨((-107,-26,-230),(50,-250,5),(226,43,-110)),1,1,5⟩
/-- Rotation entry 2324 in the three-prime certificates modulo 17. -/
def o17x2324 : Panels.Entry := ⟨((-91,-10,-238),(-62,-245,34),(230,-70,-85)),1,2,1⟩
/-- Rotation entry 2325 in the three-prime certificates modulo 17. -/
def o17x2325 : Panels.Entry := ⟨((-245,70,-10),(62,230,91),(34,85,-238)),2,2,16⟩
/-- Rotation entry 2326 in the three-prime certificates modulo 17. -/
def o17x2326 : Panels.Entry := ⟨((-187,34,-170),(-134,-187,110),(-110,170,155)),4,1,3⟩
/-- Rotation entry 2327 in the three-prime certificates modulo 17. -/
def o17x2327 : Panels.Entry := ⟨((-85,170,-170),(-238,-34,85),(34,187,170)),2,1,0⟩
/-- Rotation entry 2328 in the three-prime certificates modulo 17. -/
def o17x2328 : Panels.Entry := ⟨((-203,154,-10),(-146,-197,-70),(50,50,-245)),2,4,12⟩
/-- Rotation entry 2329 in the three-prime certificates modulo 17. -/
def o17x2329 : Panels.Entry := ⟨((-245,-62,-34),(-10,-91,238),(-70,230,85)),2,6,4⟩
/-- Rotation entry 2330 in the three-prime certificates modulo 17. -/
def o17x2330 : Panels.Entry := ⟨((-107,26,-230),(50,250,5),(226,-43,-110)),3,4,7⟩
/-- Rotation entry 2331 in the three-prime certificates modulo 17. -/
def o17x2331 : Panels.Entry := ⟨((-155,110,-170),(58,-181,-170),(-194,-142,85)),3,1,1⟩
/-- Rotation entry 2332 in the three-prime certificates modulo 17. -/
def o17x2332 : Panels.Entry := ⟨((-235,70,70),(98,139,190),(14,202,-155)),4,1,5⟩
/-- Rotation entry 2333 in the three-prime certificates modulo 17. -/
def o17x2333 : Panels.Entry := ⟨((-187,-34,-170),(-134,187,110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 2334 in the three-prime certificates modulo 17. -/
def o17x2334 : Panels.Entry := ⟨((-91,10,-238),(-62,245,34),(230,70,-85)),3,2,4⟩
/-- Rotation entry 2335 in the three-prime certificates modulo 17. -/
def o17x2335 : Panels.Entry := ⟨((-245,-70,-10),(62,-230,91),(34,-85,-238)),4,2,10⟩
/-- Rotation entry 2336 in the three-prime certificates modulo 17. -/
def o17x2336 : Panels.Entry := ⟨((-85,-170,-170),(-238,34,85),(34,-187,170)),4,4,0⟩
/-- Rotation entry 2337 in the three-prime certificates modulo 17. -/
def o17x2337 : Panels.Entry := ⟨((-203,-154,-10),(-146,197,-70),(50,-50,-245)),4,1,14⟩
/-- Rotation entry 2338 in the three-prime certificates modulo 17. -/
def o17x2338 : Panels.Entry := ⟨((-245,62,-34),(-10,91,238),(-70,-230,85)),4,5,1⟩
/-- Rotation entry 2339 in the three-prime certificates modulo 17. -/
def o17x2339 : Panels.Entry := ⟨((-235,-70,70),(98,-139,190),(14,-202,-155)),2,4,7⟩
/-- Rotation entry 2340 in the three-prime certificates modulo 17. -/
def o17x2340 : Panels.Entry := ⟨((-155,-110,-170),(58,181,-170),(-194,142,85)),1,4,4⟩
/-- Rotation entry 2341 in the three-prime certificates modulo 17. -/
def o17x2341 : Panels.Entry := ⟨((255,0,0),(0,0,-255),(0,-255,0)),0,0,0⟩
/-- Rotation entry 2342 in the three-prime certificates modulo 17. -/
def o17x2342 : Panels.Entry := ⟨((153,-204,0),(-204,-153,0),(0,0,255)),0,4,0⟩
/-- Rotation entry 2343 in the three-prime certificates modulo 17. -/
def o17x2343 : Panels.Entry := ⟨((187,-170,-34),(-170,-170,-85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 2344 in the three-prime certificates modulo 17. -/
def o17x2344 : Panels.Entry := ⟨((135,-180,120),(-120,-180,-135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 2345 in the three-prime certificates modulo 17. -/
def o17x2345 : Panels.Entry := ⟨((135,-120,-180),(-180,-180,-15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 2346 in the three-prime certificates modulo 17. -/
def o17x2346 : Panels.Entry := ⟨((155,-70,-190),(-170,85,-170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 2347 in the three-prime certificates modulo 17. -/
def o17x2347 : Panels.Entry := ⟨((155,170,-110),(70,85,230),(190,-170,5)),2,0,2⟩
/-- Rotation entry 2348 in the three-prime certificates modulo 17. -/
def o17x2348 : Panels.Entry := ⟨((235,70,-70),(-70,245,10),(70,10,245)),2,0,7⟩
/-- Rotation entry 2349 in the three-prime certificates modulo 17. -/
def o17x2349 : Panels.Entry := ⟨((225,120,0),(72,-135,204),(96,-180,-153)),0,3,1⟩
/-- Rotation entry 2350 in the three-prime certificates modulo 17. -/
def o17x2350 : Panels.Entry := ⟨((225,96,-72),(-120,180,-135),(0,-153,-204)),0,5,16⟩
/-- Rotation entry 2351 in the three-prime certificates modulo 17. -/
def o17x2351 : Panels.Entry := ⟨((255,0,0),(0,231,108),(0,108,-231)),0,5,18⟩
/-- Rotation entry 2352 in the three-prime certificates modulo 17. -/
def o17x2352 : Panels.Entry := ⟨((135,-72,-204),(-180,96,-153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 2353 in the three-prime certificates modulo 17. -/
def o17x2353 : Panels.Entry := ⟨((139,-98,190),(70,235,70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 2354 in the three-prime certificates modulo 17. -/
def o17x2354 : Panels.Entry := ⟨((149,170,-118),(-82,-85,-226),(190,-170,-5)),1,2,3⟩
/-- Rotation entry 2355 in the three-prime certificates modulo 17. -/
def o17x2355 : Panels.Entry := ⟨((85,-170,-170),(-226,5,-118),(-82,-190,149)),1,2,13⟩
/-- Rotation entry 2356 in the three-prime certificates modulo 17. -/
def o17x2356 : Panels.Entry := ⟨((91,-230,-62),(-238,-85,-34),(-10,-70,245)),1,2,15⟩
/-- Rotation entry 2357 in the three-prime certificates modulo 17. -/
def o17x2357 : Panels.Entry := ⟨((-5,-230,-110),(-22,110,-229),(254,5,-22)),1,3,6⟩
/-- Rotation entry 2358 in the three-prime certificates modulo 17. -/
def o17x2358 : Panels.Entry := ⟨((203,-10,-154),(-146,70,-197),(50,245,50)),1,3,9⟩
/-- Rotation entry 2359 in the three-prime certificates modulo 17. -/
def o17x2359 : Panels.Entry := ⟨((203,50,146),(10,-245,70),(154,-50,-197)),1,3,12⟩
/-- Rotation entry 2360 in the three-prime certificates modulo 17. -/
def o17x2360 : Panels.Entry := ⟨((245,-34,62),(-70,-85,230),(10,238,91)),1,6,3⟩
/-- Rotation entry 2361 in the three-prime certificates modulo 17. -/
def o17x2361 : Panels.Entry := ⟨((187,166,50),(-34,-37,250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 2362 in the three-prime certificates modulo 17. -/
def o17x2362 : Panels.Entry := ⟨((5,-250,-50),(-110,43,-226),(230,26,-107)),2,5,12⟩
/-- Rotation entry 2363 in the three-prime certificates modulo 17. -/
def o17x2363 : Panels.Entry := ⟨((235,-98,14),(-70,-139,202),(70,190,155)),2,6,9⟩
/-- Rotation entry 2364 in the three-prime certificates modulo 17. -/
def o17x2364 : Panels.Entry := ⟨((155,-190,70),(70,133,206),(190,106,-133)),2,6,15⟩
/-- Rotation entry 2365 in the three-prime certificates modulo 17. -/
def o17x2365 : Panels.Entry := ⟨((203,-146,50),(-154,-197,50),(-10,70,245)),3,1,9⟩
/-- Rotation entry 2366 in the three-prime certificates modulo 17. -/
def o17x2366 : Panels.Entry := ⟨((245,10,-70),(62,91,230),(-34,238,-85)),3,1,14⟩
/-- Rotation entry 2367 in the three-prime certificates modulo 17. -/
def o17x2367 : Panels.Entry := ⟨((235,-70,70),(-14,155,202),(98,190,-139)),3,3,6⟩
/-- Rotation entry 2368 in the three-prime certificates modulo 17. -/
def o17x2368 : Panels.Entry := ⟨((107,-50,-226),(-230,5,-110),(-26,-250,43)),3,3,16⟩
/-- Rotation entry 2369 in the three-prime certificates modulo 17. -/
def o17x2369 : Panels.Entry := ⟨((85,-70,-230),(-238,10,-91),(34,245,-62)),3,3,17⟩
/-- Rotation entry 2370 in the three-prime certificates modulo 17. -/
def o17x2370 : Panels.Entry := ⟨((155,-170,110),(-110,-187,-134),(170,34,-187)),3,6,3⟩
/-- Rotation entry 2371 in the three-prime certificates modulo 17. -/
def o17x2371 : Panels.Entry := ⟨((187,-34,170),(-50,-250,5),(166,-37,-190)),4,1,8⟩
/-- Rotation entry 2372 in the three-prime certificates modulo 17. -/
def o17x2372 : Panels.Entry := ⟨((155,-170,-110),(-194,-85,-142),(-58,-170,181)),4,2,2⟩
/-- Rotation entry 2373 in the three-prime certificates modulo 17. -/
def o17x2373 : Panels.Entry := ⟨((203,10,154),(-50,245,50),(146,70,-197)),4,2,16⟩
/-- Rotation entry 2374 in the three-prime certificates modulo 17. -/
def o17x2374 : Panels.Entry := ⟨((37,-190,-166),(-34,-170,187),(250,5,50)),4,3,14⟩
/-- Rotation entry 2375 in the three-prime certificates modulo 17. -/
def o17x2375 : Panels.Entry := ⟨((85,-238,-34),(-70,10,-245),(230,91,-62)),4,5,5⟩
/-- Rotation entry 2376 in the three-prime certificates modulo 17. -/
def o17x2376 : Panels.Entry := ⟨((155,-110,-170),(-170,-187,-34),(-110,134,-187)),4,6,1⟩
/-- Rotation entry 2377 in the three-prime certificates modulo 17. -/
def o17x2377 : Panels.Entry := ⟨((153,0,204),(0,255,0),(204,0,-153)),0,2,0⟩
/-- Rotation entry 2378 in the three-prime certificates modulo 17. -/
def o17x2378 : Panels.Entry := ⟨((255,0,0),(0,225,-120),(0,120,225)),0,0,18⟩
/-- Rotation entry 2379 in the three-prime certificates modulo 17. -/
def o17x2379 : Panels.Entry := ⟨((235,70,70),(-70,-10,245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 2380 in the three-prime certificates modulo 17. -/
def o17x2380 : Panels.Entry := ⟨((245,-10,-70),(-70,-70,-235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 2381 in the three-prime certificates modulo 17. -/
def o17x2381 : Panels.Entry := ⟨((-5,-250,-50),(50,-50,245),(250,5,-50)),3,0,13⟩
/-- Rotation entry 2382 in the three-prime certificates modulo 17. -/
def o17x2382 : Panels.Entry := ⟨((153,204,0),(96,-72,225),(180,-135,-120)),0,1,6⟩
/-- Rotation entry 2383 in the three-prime certificates modulo 17. -/
def o17x2383 : Panels.Entry := ⟨((135,-120,180),(-12,-216,-135),(216,63,-120)),0,1,12⟩
/-- Rotation entry 2384 in the three-prime certificates modulo 17. -/
def o17x2384 : Panels.Entry := ⟨((153,0,-204),(-180,-120,-135),(-96,225,-72)),0,3,6⟩
/-- Rotation entry 2385 in the three-prime certificates modulo 17. -/
def o17x2385 : Panels.Entry := ⟨((135,204,-72),(-120,0,-225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 2386 in the three-prime certificates modulo 17. -/
def o17x2386 : Panels.Entry := ⟨((133,190,106),(70,-155,190),(206,-70,-133)),1,3,13⟩
/-- Rotation entry 2387 in the three-prime certificates modulo 17. -/
def o17x2387 : Panels.Entry := ⟨((245,50,50),(-10,-154,203),(-70,197,146)),1,5,5⟩
/-- Rotation entry 2388 in the three-prime certificates modulo 17. -/
def o17x2388 : Panels.Entry := ⟨((155,194,-58),(-170,85,-170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 2389 in the three-prime certificates modulo 17. -/
def o17x2389 : Panels.Entry := ⟨((181,58,170),(-110,-155,170),(142,-194,-85)),2,1,1⟩
/-- Rotation entry 2390 in the three-prime certificates modulo 17. -/
def o17x2390 : Panels.Entry := ⟨((133,-206,-70),(-106,-133,190),(-190,-70,-155)),2,1,5⟩
/-- Rotation entry 2391 in the three-prime certificates modulo 17. -/
def o17x2391 : Panels.Entry := ⟨((155,110,-170),(-170,187,-34),(110,134,187)),2,5,4⟩
/-- Rotation entry 2392 in the three-prime certificates modulo 17. -/
def o17x2392 : Panels.Entry := ⟨((133,-106,190),(-206,-133,70),(70,-190,-155)),3,1,16⟩
/-- Rotation entry 2393 in the three-prime certificates modulo 17. -/
def o17x2393 : Panels.Entry := ⟨((155,-14,-202),(-190,-98,-139),(-70,235,-70)),3,5,9⟩
/-- Rotation entry 2394 in the three-prime certificates modulo 17. -/
def o17x2394 : Panels.Entry := ⟨((197,-50,154),(-146,50,203),(-70,-245,10)),4,3,5⟩
/-- Rotation entry 2395 in the three-prime certificates modulo 17. -/
def o17x2395 : Panels.Entry := ⟨((235,14,98),(-70,202,139),(-70,-155,190)),4,6,12⟩
/-- Rotation entry 2396 in the three-prime certificates modulo 17. -/
def o17x2396 : Panels.Entry := ⟨((85,-170,170),(-170,85,170),(170,170,85)),2,0,0⟩
/-- Rotation entry 2397 in the three-prime certificates modulo 17. -/
def o17x2397 : Panels.Entry := ⟨((85,170,170),(34,170,-187),(238,-85,-34)),4,3,0⟩
/-- Rotation entry 2398 in the three-prime certificates modulo 17. -/
def o17x2398 : Panels.Entry := ⟨((225,0,120),(0,255,0),(-120,0,225)),0,0,2⟩
/-- Rotation entry 2399 in the three-prime certificates modulo 17. -/
def o17x2399 : Panels.Entry := ⟨((135,180,-120),(120,-180,-135),(180,-15,180)),0,0,15⟩
/-- Rotation entry 2400 in the three-prime certificates modulo 17. -/
def o17x2400 : Panels.Entry := ⟨((135,180,120),(-180,15,180),(120,-180,135)),0,0,16⟩
/-- Rotation entry 2401 in the three-prime certificates modulo 17. -/
def o17x2401 : Panels.Entry := ⟨((155,170,110),(-190,170,5),(70,85,-230)),1,0,3⟩
/-- Rotation entry 2402 in the three-prime certificates modulo 17. -/
def o17x2402 : Panels.Entry := ⟨((245,-50,-50),(-50,5,-250),(50,250,-5)),4,0,8⟩
/-- Rotation entry 2403 in the three-prime certificates modulo 17. -/
def o17x2403 : Panels.Entry := ⟨((15,-180,180),(-36,177,180),(252,36,15)),0,1,7⟩
/-- Rotation entry 2404 in the three-prime certificates modulo 17. -/
def o17x2404 : Panels.Entry := ⟨((135,-12,216),(-180,135,120),(120,216,-63)),0,6,6⟩
/-- Rotation entry 2405 in the three-prime certificates modulo 17. -/
def o17x2405 : Panels.Entry := ⟨((255,0,0),(0,-231,108),(0,108,231)),0,6,17⟩
/-- Rotation entry 2406 in the three-prime certificates modulo 17. -/
def o17x2406 : Panels.Entry := ⟨((245,10,-70),(-50,-154,-197),(-50,203,-146)),3,5,14⟩
/-- Rotation entry 2407 in the three-prime certificates modulo 17. -/
def o17x2407 : Panels.Entry := ⟨((-5,110,-230),(50,226,107),(250,-43,-26)),3,6,5⟩
/-- Rotation entry 2408 in the three-prime certificates modulo 17. -/
def o17x2408 : Panels.Entry := ⟨((155,-110,-170),(58,-181,170),(194,142,85)),4,1,1⟩
/-- Rotation entry 2409 in the three-prime certificates modulo 17. -/
def o17x2409 : Panels.Entry := ⟨((187,-34,170),(-134,-187,110),(-110,170,155)),4,1,3⟩
/-- Rotation entry 2410 in the three-prime certificates modulo 17. -/
def o17x2410 : Panels.Entry := ⟨((155,190,70),(-202,139,70),(14,-98,235)),4,1,9⟩
/-- Rotation entry 2411 in the three-prime certificates modulo 17. -/
def o17x2411 : Panels.Entry := ⟨((155,190,70),(-190,106,133),(-70,133,-206)),4,5,9⟩
/-- Rotation entry 2412 in the three-prime certificates modulo 17. -/
def o17x2412 : Panels.Entry := ⟨((85,-238,-34),(-170,-34,-187),(-170,-85,170)),4,5,0⟩
/-- Rotation entry 2413 in the three-prime certificates modulo 17. -/
def o17x2413 : Panels.Entry := ⟨((-5,-190,-170),(-230,-70,85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 2414 in the three-prime certificates modulo 17. -/
def o17x2414 : Panels.Entry := ⟨((235,-70,-70),(70,245,-10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 2415 in the three-prime certificates modulo 17. -/
def o17x2415 : Panels.Entry := ⟨((255,0,0),(0,-39,-252),(0,252,-39)),0,5,17⟩
/-- Rotation entry 2416 in the three-prime certificates modulo 17. -/
def o17x2416 : Panels.Entry := ⟨((15,180,180),(36,-180,177),(252,15,-36)),0,3,5⟩
/-- Rotation entry 2417 in the three-prime certificates modulo 17. -/
def o17x2417 : Panels.Entry := ⟨((85,194,142),(-170,-58,181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 2418 in the three-prime certificates modulo 17. -/
def o17x2418 : Panels.Entry := ⟨((15,-180,-180),(180,135,-120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 2419 in the three-prime certificates modulo 17. -/
def o17x2419 : Panels.Entry := ⟨((135,180,-120),(180,-15,180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 2420 in the three-prime certificates modulo 17. -/
def o17x2420 : Panels.Entry := ⟨((155,70,-190),(170,85,170),(110,-230,5)),3,0,12⟩
/-- Rotation entry 2421 in the three-prime certificates modulo 17. -/
def o17x2421 : Panels.Entry := ⟨((-5,-250,50),(-250,-5,-50),(50,-50,-245)),4,0,14⟩
/-- Rotation entry 2422 in the three-prime certificates modulo 17. -/
def o17x2422 : Panels.Entry := ⟨((-63,-120,-216),(120,180,-135),(216,-135,12)),0,3,9⟩
/-- Rotation entry 2423 in the three-prime certificates modulo 17. -/
def o17x2423 : Panels.Entry := ⟨((135,120,-180),(-204,0,-153),(-72,225,96)),0,3,13⟩
/-- Rotation entry 2424 in the three-prime certificates modulo 17. -/
def o17x2424 : Panels.Entry := ⟨((135,-12,-216),(-120,-216,-63),(-180,135,-120)),0,5,5⟩
/-- Rotation entry 2425 in the three-prime certificates modulo 17. -/
def o17x2425 : Panels.Entry := ⟨((-15,-252,36),(180,15,180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 2426 in the three-prime certificates modulo 17. -/
def o17x2426 : Panels.Entry := ⟨((15,-252,36),(-180,15,180),(180,36,177)),0,6,16⟩
/-- Rotation entry 2427 in the three-prime certificates modulo 17. -/
def o17x2427 : Panels.Entry := ⟨((59,-238,-70),(-70,-85,230),(-238,-34,-85)),1,1,3⟩
/-- Rotation entry 2428 in the three-prime certificates modulo 17. -/
def o17x2428 : Panels.Entry := ⟨((85,-230,70),(-238,-70,59),(34,85,238)),1,3,17⟩
/-- Rotation entry 2429 in the three-prime certificates modulo 17. -/
def o17x2429 : Panels.Entry := ⟨((-85,-238,-34),(-70,59,-238),(230,-70,-85)),1,5,1⟩
/-- Rotation entry 2430 in the three-prime certificates modulo 17. -/
def o17x2430 : Panels.Entry := ⟨((85,34,-238),(-230,85,-70),(70,238,59)),2,5,3⟩
/-- Rotation entry 2431 in the three-prime certificates modulo 17. -/
def o17x2431 : Panels.Entry := ⟨((245,-50,50),(70,197,-146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 2432 in the three-prime certificates modulo 17. -/
def o17x2432 : Panels.Entry := ⟨((-5,-190,170),(118,149,170),(226,-82,-85)),4,1,4⟩
/-- Rotation entry 2433 in the three-prime certificates modulo 17. -/
def o17x2433 : Panels.Entry := ⟨((245,10,70),(50,154,-197),(50,-203,-146)),4,6,13⟩
/-- Rotation entry 2434 in the three-prime certificates modulo 17. -/
def o17x2434 : Panels.Entry := ⟨((225,-120,0),(120,225,0),(0,0,-255)),0,0,4⟩
/-- Rotation entry 2435 in the three-prime certificates modulo 17. -/
def o17x2435 : Panels.Entry := ⟨((-15,180,-180),(180,135,120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 2436 in the three-prime certificates modulo 17. -/
def o17x2436 : Panels.Entry := ⟨((135,-180,-120),(180,15,180),(-120,-180,135)),0,0,9⟩
/-- Rotation entry 2437 in the three-prime certificates modulo 17. -/
def o17x2437 : Panels.Entry := ⟨((85,170,170),(-34,-170,187),(238,-85,-34)),4,3,0⟩
/-- Rotation entry 2438 in the three-prime certificates modulo 17. -/
def o17x2438 : Panels.Entry := ⟨((245,50,50),(50,-250,5),(50,5,-250)),1,0,5⟩
/-- Rotation entry 2439 in the three-prime certificates modulo 17. -/
def o17x2439 : Panels.Entry := ⟨((177,-180,-36),(36,-15,252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 2440 in the three-prime certificates modulo 17. -/
def o17x2440 : Panels.Entry := ⟨((135,-204,72),(180,153,96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 2441 in the three-prime certificates modulo 17. -/
def o17x2441 : Panels.Entry := ⟨((235,-14,-98),(70,-155,190),(70,202,139)),1,6,13⟩
/-- Rotation entry 2442 in the three-prime certificates modulo 17. -/
def o17x2442 : Panels.Entry := ⟨((155,-194,-58),(170,85,170),(110,142,-181)),3,6,8⟩
/-- Rotation entry 2443 in the three-prime certificates modulo 17. -/
def o17x2443 : Panels.Entry := ⟨((-5,170,-190),(-50,-187,-166),(250,-34,-37)),4,5,3⟩
/-- Rotation entry 2444 in the three-prime certificates modulo 17. -/
def o17x2444 : Panels.Entry := ⟨((5,-110,-230),(-250,43,-26),(50,226,-107)),4,5,6⟩
/-- Rotation entry 2445 in the three-prime certificates modulo 17. -/
def o17x2445 : Panels.Entry := ⟨((245,-50,-50),(-70,-146,-197),(-10,-203,154)),4,6,8⟩
/-- Rotation entry 2446 in the three-prime certificates modulo 17. -/
def o17x2446 : Panels.Entry := ⟨((85,238,-34),(-170,85,170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 2447 in the three-prime certificates modulo 17. -/
def o17x2447 : Panels.Entry := ⟨((225,0,-120),(0,-255,0),(120,0,225)),0,0,3⟩
/-- Rotation entry 2448 in the three-prime certificates modulo 17. -/
def o17x2448 : Panels.Entry := ⟨((245,10,70),(34,-238,-85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 2449 in the three-prime certificates modulo 17. -/
def o17x2449 : Panels.Entry := ⟨((203,154,10),(50,-50,-245),(146,-197,70)),4,1,14⟩
/-- Rotation entry 2450 in the three-prime certificates modulo 17. -/
def o17x2450 : Panels.Entry := ⟨((5,170,-190),(50,-187,-166),(250,34,37)),1,5,2⟩
/-- Rotation entry 2451 in the three-prime certificates modulo 17. -/
def o17x2451 : Panels.Entry := ⟨((85,-34,238),(-70,238,59),(230,85,-70)),3,5,2⟩
/-- Rotation entry 2452 in the three-prime certificates modulo 17. -/
def o17x2452 : Panels.Entry := ⟨((-5,230,-110),(-50,107,226),(250,26,43)),3,5,8⟩
/-- Rotation entry 2453 in the three-prime certificates modulo 17. -/
def o17x2453 : Panels.Entry := ⟨((245,-70,-10),(70,235,70),(-10,-70,245)),1,0,15⟩
/-- Rotation entry 2454 in the three-prime certificates modulo 17. -/
def o17x2454 : Panels.Entry := ⟨((153,-96,180),(0,225,120),(-204,-72,135)),0,1,17⟩
/-- Rotation entry 2455 in the three-prime certificates modulo 17. -/
def o17x2455 : Panels.Entry := ⟨((5,-110,230),(22,-229,-110),(254,22,5)),3,1,5⟩
/-- Rotation entry 2456 in the three-prime certificates modulo 17. -/
def o17x2456 : Panels.Entry := ⟨((-85,-238,-34),(170,-85,170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 2457 in the three-prime certificates modulo 17. -/
def o17x2457 : Panels.Entry := ⟨((85,70,-230),(170,155,110),(170,-190,5)),1,0,18⟩
/-- Rotation entry 2458 in the three-prime certificates modulo 17. -/
def o17x2458 : Panels.Entry := ⟨((-5,-250,-50),(-250,-5,50),(-50,50,-245)),3,0,13⟩
/-- Rotation entry 2459 in the three-prime certificates modulo 17. -/
def o17x2459 : Panels.Entry := ⟨((153,0,-204),(-180,-120,-135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 2460 in the three-prime certificates modulo 17. -/
def o17x2460 : Panels.Entry := ⟨((-153,-180,-96),(0,120,-225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 2461 in the three-prime certificates modulo 17. -/
def o17x2461 : Panels.Entry := ⟨((-135,-216,-12),(-180,120,-135),(120,-63,-216)),0,6,8⟩
/-- Rotation entry 2462 in the three-prime certificates modulo 17. -/
def o17x2462 : Panels.Entry := ⟨((133,-206,70),(-190,-70,155),(106,133,190)),1,1,6⟩
/-- Rotation entry 2463 in the three-prime certificates modulo 17. -/
def o17x2463 : Panels.Entry := ⟨((187,-134,-110),(170,110,155),(34,187,-170)),1,1,17⟩
/-- Rotation entry 2464 in the three-prime certificates modulo 17. -/
def o17x2464 : Panels.Entry := ⟨((-107,-230,-26),(-50,-5,250),(226,-110,43)),1,2,5⟩
/-- Rotation entry 2465 in the three-prime certificates modulo 17. -/
def o17x2465 : Panels.Entry := ⟨((235,-70,70),(14,202,155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 2466 in the three-prime certificates modulo 17. -/
def o17x2466 : Panels.Entry := ⟨((59,70,-238),(-70,-230,-85),(238,-85,34)),3,2,1⟩
/-- Rotation entry 2467 in the three-prime certificates modulo 17. -/
def o17x2467 : Panels.Entry := ⟨((5,-230,-110),(-254,5,-22),(-22,-110,229)),4,2,7⟩
/-- Rotation entry 2468 in the three-prime certificates modulo 17. -/
def o17x2468 : Panels.Entry := ⟨((-85,-170,-170),(-170,-85,170),(-170,170,-85)),4,0,0⟩
/-- Rotation entry 2469 in the three-prime certificates modulo 17. -/
def o17x2469 : Panels.Entry := ⟨((-85,-34,-238),(-170,187,34),(-170,-170,85)),1,6,0⟩
/-- Rotation entry 2470 in the three-prime certificates modulo 17. -/
def o17x2470 : Panels.Entry := ⟨((-39,0,-252),(0,-255,0),(252,0,-39)),0,2,2⟩
/-- Rotation entry 2471 in the three-prime certificates modulo 17. -/
def o17x2471 : Panels.Entry := ⟨((85,-170,-170),(194,-58,155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 2472 in the three-prime certificates modulo 17. -/
def o17x2472 : Panels.Entry := ⟨((5,-190,-170),(50,-166,187),(-250,-37,34)),2,5,1⟩
/-- Rotation entry 2473 in the three-prime certificates modulo 17. -/
def o17x2473 : Panels.Entry := ⟨((187,-34,-170),(110,-170,155),(134,187,110)),3,1,2⟩
/-- Rotation entry 2474 in the three-prime certificates modulo 17. -/
def o17x2474 : Panels.Entry := ⟨((-135,-180,-120),(-216,120,63),(12,135,-216)),0,3,16⟩
/-- Rotation entry 2475 in the three-prime certificates modulo 17. -/
def o17x2475 : Panels.Entry := ⟨((245,50,-50),(50,-250,-5),(-50,-5,-250)),2,0,6⟩
/-- Rotation entry 2476 in the three-prime certificates modulo 17. -/
def o17x2476 : Panels.Entry := ⟨((245,70,-10),(70,-235,70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 2477 in the three-prime certificates modulo 17. -/
def o17x2477 : Panels.Entry := ⟨((187,-50,-166),(-34,-250,37),(-170,-5,-190)),2,3,18⟩
/-- Rotation entry 2478 in the three-prime certificates modulo 17. -/
def o17x2478 : Panels.Entry := ⟨((-5,110,-230),(-250,43,26),(-50,-226,-107)),3,6,5⟩
/-- Rotation entry 2479 in the three-prime certificates modulo 17. -/
def o17x2479 : Panels.Entry := ⟨((15,180,-180),(-180,135,120),(180,120,135)),0,0,6⟩
/-- Rotation entry 2480 in the three-prime certificates modulo 17. -/
def o17x2480 : Panels.Entry := ⟨((-5,22,-254),(-230,-110,-5),(-110,229,22)),1,5,13⟩
/-- Rotation entry 2481 in the three-prime certificates modulo 17. -/
def o17x2481 : Panels.Entry := ⟨((-5,190,-170),(-250,-37,-34),(50,-166,-187)),1,6,1⟩
/-- Rotation entry 2482 in the three-prime certificates modulo 17. -/
def o17x2482 : Panels.Entry := ⟨((-85,170,-170),(-194,-155,-58),(142,-110,-181)),2,3,9⟩
/-- Rotation entry 2483 in the three-prime certificates modulo 17. -/
def o17x2483 : Panels.Entry := ⟨((-153,-180,-96),(0,-120,225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 2484 in the three-prime certificates modulo 17. -/
def o17x2484 : Panels.Entry := ⟨((-135,120,-180),(-180,-180,15),(120,-135,-180)),0,0,12⟩
/-- Rotation entry 2485 in the three-prime certificates modulo 17. -/
def o17x2485 : Panels.Entry := ⟨((255,0,0),(0,-204,-153),(0,153,-204)),0,6,0⟩
/-- Rotation entry 2486 in the three-prime certificates modulo 17. -/
def o17x2486 : Panels.Entry := ⟨((-187,34,-170),(-34,238,85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 2487 in the three-prime certificates modulo 17. -/
def o17x2487 : Panels.Entry := ⟨((85,170,-170),(-238,34,-85),(-34,187,170)),3,4,0⟩
/-- Rotation entry 2488 in the three-prime certificates modulo 17. -/
def o17x2488 : Panels.Entry := ⟨((187,170,-34),(-34,85,238),(-170,170,-85)),4,2,0⟩
/-- Rotation entry 2489 in the three-prime certificates modulo 17. -/
def o17x2489 : Panels.Entry := ⟨((231,0,108),(-108,0,231),(0,255,0)),0,2,3⟩
/-- Rotation entry 2490 in the three-prime certificates modulo 17. -/
def o17x2490 : Panels.Entry := ⟨((135,120,180),(12,-216,135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 2491 in the three-prime certificates modulo 17. -/
def o17x2491 : Panels.Entry := ⟨((225,96,72),(0,-153,204),(-120,180,135)),0,6,15⟩
/-- Rotation entry 2492 in the three-prime certificates modulo 17. -/
def o17x2492 : Panels.Entry := ⟨((107,230,26),(-50,-5,250),(226,-110,43)),1,2,5⟩
/-- Rotation entry 2493 in the three-prime certificates modulo 17. -/
def o17x2493 : Panels.Entry := ⟨((139,190,-98),(-202,155,14),(70,70,235)),1,2,12⟩
/-- Rotation entry 2494 in the three-prime certificates modulo 17. -/
def o17x2494 : Panels.Entry := ⟨((-5,190,-170),(-118,149,170),(226,82,85)),1,4,1⟩
/-- Rotation entry 2495 in the three-prime certificates modulo 17. -/
def o17x2495 : Panels.Entry := ⟨((187,34,-170),(-166,-37,-190),(-50,250,-5)),1,4,5⟩
/-- Rotation entry 2496 in the three-prime certificates modulo 17. -/
def o17x2496 : Panels.Entry := ⟨((245,-10,-70),(-50,-203,-146),(50,-154,197)),1,6,12⟩
/-- Rotation entry 2497 in the three-prime certificates modulo 17. -/
def o17x2497 : Panels.Entry := ⟨((197,-154,-50),(-70,-10,-245),(146,203,-50)),2,1,7⟩
/-- Rotation entry 2498 in the three-prime certificates modulo 17. -/
def o17x2498 : Panels.Entry := ⟨((91,10,-238),(-230,70,-85),(62,245,34)),2,3,1⟩
/-- Rotation entry 2499 in the three-prime certificates modulo 17. -/
def o17x2499 : Panels.Entry := ⟨((37,34,-250),(-190,170,-5),(166,187,50)),2,4,2⟩
/-- Rotation entry 2500 in the three-prime certificates modulo 17. -/
def o17x2500 : Panels.Entry := ⟨((245,-10,70),(-62,91,230),(34,238,-85)),2,4,11⟩
/-- Rotation entry 2501 in the three-prime certificates modulo 17. -/
def o17x2501 : Panels.Entry := ⟨((203,146,-50),(-154,197,-50),(10,70,245)),2,4,16⟩
/-- Rotation entry 2502 in the three-prime certificates modulo 17. -/
def o17x2502 : Panels.Entry := ⟨((245,-34,-62),(-10,-238,91),(-70,-85,-230)),2,5,2⟩
/-- Rotation entry 2503 in the three-prime certificates modulo 17. -/
def o17x2503 : Panels.Entry := ⟨((91,230,-62),(-10,70,245),(238,-85,34)),3,2,9⟩
/-- Rotation entry 2504 in the three-prime certificates modulo 17. -/
def o17x2504 : Panels.Entry := ⟨((85,170,-170),(-226,-5,-118),(82,-190,-149)),3,2,11⟩
/-- Rotation entry 2505 in the three-prime certificates modulo 17. -/
def o17x2505 : Panels.Entry := ⟨((85,170,-170),(-194,155,58),(142,110,181)),3,2,16⟩
/-- Rotation entry 2506 in the three-prime certificates modulo 17. -/
def o17x2506 : Panels.Entry := ⟨((181,110,142),(-170,170,85),(58,155,-194)),3,3,10⟩
/-- Rotation entry 2507 in the three-prime certificates modulo 17. -/
def o17x2507 : Panels.Entry := ⟨((235,14,-98),(70,-202,139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 2508 in the three-prime certificates modulo 17. -/
def o17x2508 : Panels.Entry := ⟨((245,-50,50),(10,-154,-203),(70,197,-146)),3,6,7⟩
/-- Rotation entry 2509 in the three-prime certificates modulo 17. -/
def o17x2509 : Panels.Entry := ⟨((187,110,134),(-170,155,110),(34,170,-187)),4,3,18⟩
/-- Rotation entry 2510 in the three-prime certificates modulo 17. -/
def o17x2510 : Panels.Entry := ⟨((235,98,14),(70,-190,155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 2511 in the three-prime certificates modulo 17. -/
def o17x2511 : Panels.Entry := ⟨((5,190,-170),(-50,-166,-187),(250,-37,-34)),4,6,4⟩
/-- Rotation entry 2512 in the three-prime certificates modulo 17. -/
def o17x2512 : Panels.Entry := ⟨((85,170,-170),(170,-170,-85),(170,85,170)),3,0,0⟩
/-- Rotation entry 2513 in the three-prime certificates modulo 17. -/
def o17x2513 : Panels.Entry := ⟨((-85,170,-170),(70,-155,-190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 2514 in the three-prime certificates modulo 17. -/
def o17x2514 : Panels.Entry := ⟨((-5,230,110),(-190,70,-155),(170,85,-170)),4,0,7⟩
/-- Rotation entry 2515 in the three-prime certificates modulo 17. -/
def o17x2515 : Panels.Entry := ⟨((85,230,-70),(-170,5,-190),(-170,110,155)),4,0,17⟩
/-- Rotation entry 2516 in the three-prime certificates modulo 17. -/
def o17x2516 : Panels.Entry := ⟨((231,108,0),(108,-231,0),(0,0,-255)),0,1,4⟩
/-- Rotation entry 2517 in the three-prime certificates modulo 17. -/
def o17x2517 : Panels.Entry := ⟨((-63,120,-216),(-120,180,135),(216,135,12)),0,3,15⟩
/-- Rotation entry 2518 in the three-prime certificates modulo 17. -/
def o17x2518 : Panels.Entry := ⟨((63,216,-120),(-216,-12,-135),(-120,135,180)),0,4,12⟩
/-- Rotation entry 2519 in the three-prime certificates modulo 17. -/
def o17x2519 : Panels.Entry := ⟨((177,-36,-180),(-36,-252,15),(-180,15,-180)),0,4,15⟩
/-- Rotation entry 2520 in the three-prime certificates modulo 17. -/
def o17x2520 : Panels.Entry := ⟨((153,96,180),(-204,72,135),(0,-225,120)),0,4,18⟩
/-- Rotation entry 2521 in the three-prime certificates modulo 17. -/
def o17x2521 : Panels.Entry := ⟨((135,204,72),(-120,0,225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 2522 in the three-prime certificates modulo 17. -/
def o17x2522 : Panels.Entry := ⟨((-15,36,-252),(-180,177,36),(180,180,15)),0,5,11⟩
/-- Rotation entry 2523 in the three-prime certificates modulo 17. -/
def o17x2523 : Panels.Entry := ⟨((-15,252,36),(-180,15,-180),(180,36,-177)),0,5,15⟩
/-- Rotation entry 2524 in the three-prime certificates modulo 17. -/
def o17x2524 : Panels.Entry := ⟨((5,170,-190),(-226,-85,-82),(-118,170,149)),1,3,2⟩
/-- Rotation entry 2525 in the three-prime certificates modulo 17. -/
def o17x2525 : Panels.Entry := ⟨((197,146,70),(-154,203,10),(-50,-50,245)),2,1,12⟩
/-- Rotation entry 2526 in the three-prime certificates modulo 17. -/
def o17x2526 : Panels.Entry := ⟨((229,22,110),(22,-254,5),(-110,-5,230)),2,1,15⟩
/-- Rotation entry 2527 in the three-prime certificates modulo 17. -/
def o17x2527 : Panels.Entry := ⟨((155,170,-110),(-58,170,181),(-194,85,-142)),2,2,2⟩
/-- Rotation entry 2528 in the three-prime certificates modulo 17. -/
def o17x2528 : Panels.Entry := ⟨((37,250,-34),(-166,50,187),(-190,5,-170)),2,2,4⟩
/-- Rotation entry 2529 in the three-prime certificates modulo 17. -/
def o17x2529 : Panels.Entry := ⟨((-59,70,-238),(70,-230,-85),(238,85,-34)),2,3,4⟩
/-- Rotation entry 2530 in the three-prime certificates modulo 17. -/
def o17x2530 : Panels.Entry := ⟨((197,50,154),(-146,-50,203),(70,-245,-10)),2,3,7⟩
/-- Rotation entry 2531 in the three-prime certificates modulo 17. -/
def o17x2531 : Panels.Entry := ⟨((197,-70,-146),(-154,-10,-203),(50,245,-50)),2,3,10⟩
/-- Rotation entry 2532 in the three-prime certificates modulo 17. -/
def o17x2532 : Panels.Entry := ⟨((203,-146,-50),(-10,70,-245),(154,197,50)),4,1,10⟩
/-- Rotation entry 2533 in the three-prime certificates modulo 17. -/
def o17x2533 : Panels.Entry := ⟨((-15,180,-180),(-180,120,135),(-180,-135,-120)),0,0,7⟩
/-- Rotation entry 2534 in the three-prime certificates modulo 17. -/
def o17x2534 : Panels.Entry := ⟨((5,50,-250),(250,-50,-5),(50,245,50)),1,0,9⟩
/-- Rotation entry 2535 in the three-prime certificates modulo 17. -/
def o17x2535 : Panels.Entry := ⟨((-85,230,-70),(170,110,155),(170,5,-190)),1,0,17⟩
/-- Rotation entry 2536 in the three-prime certificates modulo 17. -/
def o17x2536 : Panels.Entry := ⟨((225,120,0),(-72,135,204),(-96,180,-153)),0,2,1⟩
/-- Rotation entry 2537 in the three-prime certificates modulo 17. -/
def o17x2537 : Panels.Entry := ⟨((85,-170,-170),(82,-149,190),(226,118,-5)),1,1,10⟩
/-- Rotation entry 2538 in the three-prime certificates modulo 17. -/
def o17x2538 : Panels.Entry := ⟨((-107,226,-50),(-230,-110,-5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 2539 in the three-prime certificates modulo 17. -/
def o17x2539 : Panels.Entry := ⟨((43,226,110),(250,-50,5),(26,107,-230)),2,4,10⟩
/-- Rotation entry 2540 in the three-prime certificates modulo 17. -/
def o17x2540 : Panels.Entry := ⟨((245,70,10),(-50,146,203),(-50,197,-154)),4,5,10⟩
/-- Rotation entry 2541 in the three-prime certificates modulo 17. -/
def o17x2541 : Panels.Entry := ⟨((-177,180,-36),(36,-15,-252),(180,180,15)),0,2,11⟩
/-- Rotation entry 2542 in the three-prime certificates modulo 17. -/
def o17x2542 : Panels.Entry := ⟨((63,216,120),(120,-135,180),(-216,-12,135)),0,4,11⟩
/-- Rotation entry 2543 in the three-prime certificates modulo 17. -/
def o17x2543 : Panels.Entry := ⟨((-85,170,-170),(-238,-34,85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 2544 in the three-prime certificates modulo 17. -/
def o17x2544 : Panels.Entry := ⟨((187,-170,-34),(-170,-170,-85),(34,85,-238)),2,2,0⟩
/-- Rotation entry 2545 in the three-prime certificates modulo 17. -/
def o17x2545 : Panels.Entry := ⟨((187,170,34),(34,-85,238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 2546 in the three-prime certificates modulo 17. -/
def o17x2546 : Panels.Entry := ⟨((155,190,-70),(-110,5,-230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 2547 in the three-prime certificates modulo 17. -/
def o17x2547 : Panels.Entry := ⟨((5,-50,-250),(-250,-50,5),(-50,245,-50)),3,0,15⟩
/-- Rotation entry 2548 in the three-prime certificates modulo 17. -/
def o17x2548 : Panels.Entry := ⟨((245,70,10),(-70,235,70),(10,-70,245)),4,0,10⟩
/-- Rotation entry 2549 in the three-prime certificates modulo 17. -/
def o17x2549 : Panels.Entry := ⟨((63,216,-120),(-120,135,180),(-216,-12,-135)),0,4,12⟩
/-- Rotation entry 2550 in the three-prime certificates modulo 17. -/
def o17x2550 : Panels.Entry := ⟨((177,-36,180),(-36,-252,-15),(180,-15,-180)),0,4,16⟩
/-- Rotation entry 2551 in the three-prime certificates modulo 17. -/
def o17x2551 : Panels.Entry := ⟨((153,96,-180),(0,225,120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 2552 in the three-prime certificates modulo 17. -/
def o17x2552 : Panels.Entry := ⟨((225,96,-72),(-120,180,-135),(0,153,204)),0,5,16⟩
/-- Rotation entry 2553 in the three-prime certificates modulo 17. -/
def o17x2553 : Panels.Entry := ⟨((187,-110,-134),(34,-170,187),(-170,-155,-110)),1,2,18⟩
/-- Rotation entry 2554 in the three-prime certificates modulo 17. -/
def o17x2554 : Panels.Entry := ⟨((85,70,-230),(-238,59,-70),(-34,-238,-85)),1,4,18⟩
/-- Rotation entry 2555 in the three-prime certificates modulo 17. -/
def o17x2555 : Panels.Entry := ⟨((181,-142,-110),(-58,-194,155),(-170,-85,-170)),3,1,12⟩
/-- Rotation entry 2556 in the three-prime certificates modulo 17. -/
def o17x2556 : Panels.Entry := ⟨((235,-70,-70),(98,139,190),(14,202,-155)),4,1,5⟩
/-- Rotation entry 2557 in the three-prime certificates modulo 17. -/
def o17x2557 : Panels.Entry := ⟨((187,34,170),(34,238,-85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 2558 in the three-prime certificates modulo 17. -/
def o17x2558 : Panels.Entry := ⟨((-85,-170,-170),(34,-187,170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 2559 in the three-prime certificates modulo 17. -/
def o17x2559 : Panels.Entry := ⟨((85,-170,-170),(-70,-190,155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 2560 in the three-prime certificates modulo 17. -/
def o17x2560 : Panels.Entry := ⟨((-15,-180,-180),(-36,-177,180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 2561 in the three-prime certificates modulo 17. -/
def o17x2561 : Panels.Entry := ⟨((-85,142,-194),(-170,110,155),(-170,-181,-58)),4,5,17⟩
/-- Rotation entry 2562 in the three-prime certificates modulo 17. -/
def o17x2562 : Panels.Entry := ⟨((91,-10,-238),(-62,245,-34),(-230,-70,-85)),4,3,4⟩
/-- Rotation entry 2563 in the three-prime certificates modulo 17. -/
def o17x2563 : Panels.Entry := ⟨((245,-70,10),(-10,-70,-245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 2564 in the three-prime certificates modulo 17. -/
def o17x2564 : Panels.Entry := ⟨((153,204,0),(180,-135,120),(-96,72,225)),0,1,5⟩
/-- Rotation entry 2565 in the three-prime certificates modulo 17. -/
def o17x2565 : Panels.Entry := ⟨((155,-70,-190),(14,-235,98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 2566 in the three-prime certificates modulo 17. -/
def o17x2566 : Panels.Entry := ⟨((43,226,-110),(26,107,230),(-250,50,5)),1,4,9⟩
/-- Rotation entry 2567 in the three-prime certificates modulo 17. -/
def o17x2567 : Panels.Entry := ⟨((-43,226,-110),(26,-107,-230),(250,50,5)),4,1,16⟩
/-- Rotation entry 2568 in the three-prime certificates modulo 17. -/
def o17x2568 : Panels.Entry := ⟨((5,190,170),(110,-155,170),(230,70,-85)),3,0,4⟩
/-- Rotation entry 2569 in the three-prime certificates modulo 17. -/
def o17x2569 : Panels.Entry := ⟨((155,110,-170),(190,-5,170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 2570 in the three-prime certificates modulo 17. -/
def o17x2570 : Panels.Entry := ⟨((155,-190,-70),(-70,-133,206),(190,106,133)),1,5,16⟩
/-- Rotation entry 2571 in the three-prime certificates modulo 17. -/
def o17x2571 : Panels.Entry := ⟨((135,120,-180),(216,-63,120),(-12,216,135)),0,4,13⟩
/-- Rotation entry 2572 in the three-prime certificates modulo 17. -/
def o17x2572 : Panels.Entry := ⟨((85,170,-170),(70,155,190),(230,-110,5)),3,0,11⟩
/-- Rotation entry 2573 in the three-prime certificates modulo 17. -/
def o17x2573 : Panels.Entry := ⟨((135,-120,-180),(-72,-225,96),(204,0,153)),0,3,11⟩
/-- Rotation entry 2574 in the three-prime certificates modulo 17. -/
def o17x2574 : Panels.Entry := ⟨((181,-58,170),(-142,-194,85),(110,-155,-170)),4,4,4⟩
/-- Rotation entry 2575 in the three-prime certificates modulo 17. -/
def o17x2575 : Panels.Entry := ⟨((85,170,170),(-142,181,-110),(194,58,-155)),4,4,12⟩
/-- Rotation entry 2576 in the three-prime certificates modulo 17. -/
def o17x2576 : Panels.Entry := ⟨((187,134,110),(-34,187,-170),(170,-110,-155)),4,4,17⟩
/-- Rotation entry 2577 in the three-prime certificates modulo 17. -/
def o17x2577 : Panels.Entry := ⟨((85,-82,-226),(-170,-190,5),(170,-149,118)),4,5,18⟩
/-- Rotation entry 2578 in the three-prime certificates modulo 17. -/
def o17x2578 : Panels.Entry := ⟨((5,190,-170),(-226,82,85),(118,149,170)),4,1,4⟩
/-- Rotation entry 2579 in the three-prime certificates modulo 17. -/
def o17x2579 : Panels.Entry := ⟨((245,34,-62),(70,-85,230),(-10,238,91)),4,6,2⟩
/-- Rotation entry 2580 in the three-prime certificates modulo 17. -/
def o17x2580 : Panels.Entry := ⟨((5,-250,50),(-50,-50,-245),(250,-5,-50)),1,0,11⟩
/-- Rotation entry 2581 in the three-prime certificates modulo 17. -/
def o17x2581 : Panels.Entry := ⟨((245,-70,-10),(10,70,-245),(-70,-235,-70)),1,0,15⟩
/-- Rotation entry 2582 in the three-prime certificates modulo 17. -/
def o17x2582 : Panels.Entry := ⟨((5,-110,230),(-170,170,85),(190,155,70)),3,0,5⟩
/-- Rotation entry 2583 in the three-prime certificates modulo 17. -/
def o17x2583 : Panels.Entry := ⟨((245,70,-10),(10,-70,-245),(70,-235,70)),3,0,9⟩
/-- Rotation entry 2584 in the three-prime certificates modulo 17. -/
def o17x2584 : Panels.Entry := ⟨((135,-120,180),(-216,-63,120),(12,216,135)),0,1,12⟩
/-- Rotation entry 2585 in the three-prime certificates modulo 17. -/
def o17x2585 : Panels.Entry := ⟨((153,0,204),(-96,225,72),(-180,-120,135)),0,2,5⟩
/-- Rotation entry 2586 in the three-prime certificates modulo 17. -/
def o17x2586 : Panels.Entry := ⟨((43,-26,250),(-110,-230,-5),(226,-107,-50)),1,1,14⟩
/-- Rotation entry 2587 in the three-prime certificates modulo 17. -/
def o17x2587 : Panels.Entry := ⟨((91,10,238),(62,245,-34),(230,-70,-85)),1,2,1⟩
/-- Rotation entry 2588 in the three-prime certificates modulo 17. -/
def o17x2588 : Panels.Entry := ⟨((187,-170,34),(-110,-155,-170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 2589 in the three-prime certificates modulo 17. -/
def o17x2589 : Panels.Entry := ⟨((-5,50,250),(-170,-187,34),(190,-166,37)),3,5,15⟩
/-- Rotation entry 2590 in the three-prime certificates modulo 17. -/
def o17x2590 : Panels.Entry := ⟨((203,-146,-50),(-10,70,-245),(-154,-197,-50)),4,1,10⟩
/-- Rotation entry 2591 in the three-prime certificates modulo 17. -/
def o17x2591 : Panels.Entry := ⟨((149,190,82),(-118,-5,226),(170,-170,85)),4,2,6⟩
/-- Rotation entry 2592 in the three-prime certificates modulo 17. -/
def o17x2592 : Panels.Entry := ⟨((-85,170,170),(170,170,-85),(-170,85,-170)),1,0,0⟩
/-- Rotation entry 2593 in the three-prime certificates modulo 17. -/
def o17x2593 : Panels.Entry := ⟨((-153,0,204),(204,0,153),(0,255,0)),0,3,0⟩
/-- Rotation entry 2594 in the three-prime certificates modulo 17. -/
def o17x2594 : Panels.Entry := ⟨((-85,34,238),(170,-170,85),(-170,-187,-34)),4,6,0⟩
/-- Rotation entry 2595 in the three-prime certificates modulo 17. -/
def o17x2595 : Panels.Entry := ⟨((-15,180,180),(180,-120,135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 2596 in the three-prime certificates modulo 17. -/
def o17x2596 : Panels.Entry := ⟨((-245,-10,70),(-10,-245,-70),(70,-70,235)),3,0,14⟩
/-- Rotation entry 2597 in the three-prime certificates modulo 17. -/
def o17x2597 : Panels.Entry := ⟨((-5,230,110),(170,85,-170),(-190,70,-155)),4,0,7⟩
/-- Rotation entry 2598 in the three-prime certificates modulo 17. -/
def o17x2598 : Panels.Entry := ⟨((-245,-10,-70),(-10,-245,70),(-70,70,235)),4,0,13⟩
/-- Rotation entry 2599 in the three-prime certificates modulo 17. -/
def o17x2599 : Panels.Entry := ⟨((-135,-180,120),(72,96,225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 2600 in the three-prime certificates modulo 17. -/
def o17x2600 : Panels.Entry := ⟨((-135,180,120),(216,120,63),(-12,135,-216)),0,2,9⟩
/-- Rotation entry 2601 in the three-prime certificates modulo 17. -/
def o17x2601 : Panels.Entry := ⟨((-135,-180,120),(-12,-135,-216),(-216,120,-63)),0,2,15⟩
/-- Rotation entry 2602 in the three-prime certificates modulo 17. -/
def o17x2602 : Panels.Entry := ⟨((-135,180,120),(204,153,0),(72,-96,225)),0,4,9⟩
/-- Rotation entry 2603 in the three-prime certificates modulo 17. -/
def o17x2603 : Panels.Entry := ⟨((-135,216,12),(180,120,-135),(-120,-63,-216)),0,6,5⟩
/-- Rotation entry 2604 in the three-prime certificates modulo 17. -/
def o17x2604 : Panels.Entry := ⟨((-15,36,252),(180,180,-15),(-180,177,-36)),0,6,12⟩
/-- Rotation entry 2605 in the three-prime certificates modulo 17. -/
def o17x2605 : Panels.Entry := ⟨((-107,-26,230),(50,-250,-5),(-226,-43,-110)),2,1,6⟩
/-- Rotation entry 2606 in the three-prime certificates modulo 17. -/
def o17x2606 : Panels.Entry := ⟨((-139,98,190),(202,-14,155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 2607 in the three-prime certificates modulo 17. -/
def o17x2607 : Panels.Entry := ⟨((5,170,190),(118,-170,149),(-226,-85,82)),2,2,3⟩
/-- Rotation entry 2608 in the three-prime certificates modulo 17. -/
def o17x2608 : Panels.Entry := ⟨((-187,170,34),(166,190,-37),(50,5,250)),2,2,6⟩
/-- Rotation entry 2609 in the three-prime certificates modulo 17. -/
def o17x2609 : Panels.Entry := ⟨((-203,10,-154),(-50,-245,50),(-146,70,197)),2,2,10⟩
/-- Rotation entry 2610 in the three-prime certificates modulo 17. -/
def o17x2610 : Panels.Entry := ⟨((-203,-50,146),(10,-245,-70),(154,-50,197)),2,2,11⟩
/-- Rotation entry 2611 in the three-prime certificates modulo 17. -/
def o17x2611 : Panels.Entry := ⟨((-203,154,-10),(50,50,-245),(-146,-197,-70)),2,4,12⟩
/-- Rotation entry 2612 in the three-prime certificates modulo 17. -/
def o17x2612 : Panels.Entry := ⟨((-203,-146,50),(-10,-70,-245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 2613 in the three-prime certificates modulo 17. -/
def o17x2613 : Panels.Entry := ⟨((-187,34,170),(110,-170,155),(134,187,110)),3,1,2⟩
/-- Rotation entry 2614 in the three-prime certificates modulo 17. -/
def o17x2614 : Panels.Entry := ⟨((-187,34,170),(166,-37,190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 2615 in the three-prime certificates modulo 17. -/
def o17x2615 : Panels.Entry := ⟨((-85,70,230),(238,59,70),(-34,238,-85)),3,1,17⟩
/-- Rotation entry 2616 in the three-prime certificates modulo 17. -/
def o17x2616 : Panels.Entry := ⟨((-91,238,-10),(-62,-34,-245),(-230,-85,70)),3,4,2⟩
/-- Rotation entry 2617 in the three-prime certificates modulo 17. -/
def o17x2617 : Panels.Entry := ⟨((-245,-70,10),(50,-146,203),(-50,197,154)),3,6,9⟩
/-- Rotation entry 2618 in the three-prime certificates modulo 17. -/
def o17x2618 : Panels.Entry := ⟨((-37,250,34),(190,5,170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 2619 in the three-prime certificates modulo 17. -/
def o17x2619 : Panels.Entry := ⟨((-245,-70,-10),(34,-85,-238),(-62,230,-91)),4,2,10⟩
/-- Rotation entry 2620 in the three-prime certificates modulo 17. -/
def o17x2620 : Panels.Entry := ⟨((-91,238,10),(230,85,70),(-62,-34,245)),4,4,3⟩
/-- Rotation entry 2621 in the three-prime certificates modulo 17. -/
def o17x2621 : Panels.Entry := ⟨((-187,166,-50),(34,-37,-250),(170,190,-5)),4,4,18⟩
/-- Rotation entry 2622 in the three-prime certificates modulo 17. -/
def o17x2622 : Panels.Entry := ⟨((-245,62,-34),(10,-91,-238),(70,230,-85)),4,5,1⟩
/-- Rotation entry 2623 in the three-prime certificates modulo 17. -/
def o17x2623 : Panels.Entry := ⟨((-85,238,34),(70,59,-238),(-230,-70,-85)),4,5,4⟩
/-- Rotation entry 2624 in the three-prime certificates modulo 17. -/
def o17x2624 : Panels.Entry := ⟨((-255,0,0),(0,-255,0),(0,0,255)),0,0,0⟩
/-- Rotation entry 2625 in the three-prime certificates modulo 17. -/
def o17x2625 : Panels.Entry := ⟨((-187,-34,-170),(34,238,-85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 2626 in the three-prime certificates modulo 17. -/
def o17x2626 : Panels.Entry := ⟨((-187,34,-170),(170,85,-170),(-34,238,85)),4,1,0⟩
/-- Rotation entry 2627 in the three-prime certificates modulo 17. -/
def o17x2627 : Panels.Entry := ⟨((-225,-120,0),(0,0,255),(120,-225,0)),0,0,1⟩
/-- Rotation entry 2628 in the three-prime certificates modulo 17. -/
def o17x2628 : Panels.Entry := ⟨((-255,0,0),(0,120,225),(0,-225,120)),0,0,18⟩
/-- Rotation entry 2629 in the three-prime certificates modulo 17. -/
def o17x2629 : Panels.Entry := ⟨((-5,-50,-250),(50,245,-50),(-250,50,-5)),2,0,10⟩
/-- Rotation entry 2630 in the three-prime certificates modulo 17. -/
def o17x2630 : Panels.Entry := ⟨((-245,70,-10),(70,235,-70),(10,70,245)),2,0,16⟩
/-- Rotation entry 2631 in the three-prime certificates modulo 17. -/
def o17x2631 : Panels.Entry := ⟨((-235,70,-70),(70,245,10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 2632 in the three-prime certificates modulo 17. -/
def o17x2632 : Panels.Entry := ⟨((-245,50,-50),(50,250,5),(-50,5,250)),3,0,7⟩
/-- Rotation entry 2633 in the three-prime certificates modulo 17. -/
def o17x2633 : Panels.Entry := ⟨((-235,70,70),(70,-10,245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 2634 in the three-prime certificates modulo 17. -/
def o17x2634 : Panels.Entry := ⟨((-245,-10,-70),(10,245,-70),(-70,70,235)),4,0,13⟩
/-- Rotation entry 2635 in the three-prime certificates modulo 17. -/
def o17x2635 : Panels.Entry := ⟨((-153,-204,0),(180,-135,120),(-96,72,225)),0,1,5⟩
/-- Rotation entry 2636 in the three-prime certificates modulo 17. -/
def o17x2636 : Panels.Entry := ⟨((-153,-204,0),(96,-72,225),(180,-135,-120)),0,1,6⟩
/-- Rotation entry 2637 in the three-prime certificates modulo 17. -/
def o17x2637 : Panels.Entry := ⟨((-225,72,-96),(0,204,153),(120,135,-180)),0,6,14⟩
/-- Rotation entry 2638 in the three-prime certificates modulo 17. -/
def o17x2638 : Panels.Entry := ⟨((-255,0,0),(0,108,231),(0,231,-108)),0,6,17⟩
/-- Rotation entry 2639 in the three-prime certificates modulo 17. -/
def o17x2639 : Panels.Entry := ⟨((-133,-190,-106),(206,-70,-133),(-70,155,-190)),1,3,13⟩
/-- Rotation entry 2640 in the three-prime certificates modulo 17. -/
def o17x2640 : Panels.Entry := ⟨((-245,70,10),(62,230,-91),(-34,-85,-238)),1,3,15⟩
/-- Rotation entry 2641 in the three-prime certificates modulo 17. -/
def o17x2641 : Panels.Entry := ⟨((5,-250,50),(170,-34,-187),(-190,-37,-166)),1,5,11⟩
/-- Rotation entry 2642 in the three-prime certificates modulo 17. -/
def o17x2642 : Panels.Entry := ⟨((-235,14,98),(70,202,139),(-70,155,-190)),1,6,13⟩
/-- Rotation entry 2643 in the three-prime certificates modulo 17. -/
def o17x2643 : Panels.Entry := ⟨((-91,62,-230),(-10,245,70),(-238,-34,85)),2,1,11⟩
/-- Rotation entry 2644 in the three-prime certificates modulo 17. -/
def o17x2644 : Panels.Entry := ⟨((-155,-170,110),(-58,170,181),(-194,85,-142)),2,2,2⟩
/-- Rotation entry 2645 in the three-prime certificates modulo 17. -/
def o17x2645 : Panels.Entry := ⟨((-107,-50,-226),(-26,250,-43),(-230,-5,110)),2,2,9⟩
/-- Rotation entry 2646 in the three-prime certificates modulo 17. -/
def o17x2646 : Panels.Entry := ⟨((-139,-190,-98),(202,-155,14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 2647 in the three-prime certificates modulo 17. -/
def o17x2647 : Panels.Entry := ⟨((-43,-250,-26),(110,5,-230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 2648 in the three-prime certificates modulo 17. -/
def o17x2648 : Panels.Entry := ⟨((-155,70,-190),(190,133,-106),(70,-206,-133)),2,5,13⟩
/-- Rotation entry 2649 in the three-prime certificates modulo 17. -/
def o17x2649 : Panels.Entry := ⟨((-235,14,-98),(-70,155,190),(70,202,-139)),2,5,14⟩
/-- Rotation entry 2650 in the three-prime certificates modulo 17. -/
def o17x2650 : Panels.Entry := ⟨((-5,-170,-190),(50,-187,166),(-250,-34,37)),2,6,3⟩
/-- Rotation entry 2651 in the three-prime certificates modulo 17. -/
def o17x2651 : Panels.Entry := ⟨((-149,-82,190),(118,-226,-5),(-170,-85,-170)),3,1,8⟩
/-- Rotation entry 2652 in the three-prime certificates modulo 17. -/
def o17x2652 : Panels.Entry := ⟨((-133,70,-206),(106,-190,-133),(-190,-155,70)),4,3,6⟩
/-- Rotation entry 2653 in the three-prime certificates modulo 17. -/
def o17x2653 : Panels.Entry := ⟨((-229,-110,22),(22,5,254),(-110,230,5)),4,3,11⟩
/-- Rotation entry 2654 in the three-prime certificates modulo 17. -/
def o17x2654 : Panels.Entry := ⟨((-59,-238,-70),(70,-85,230),(-238,34,85)),4,4,2⟩
/-- Rotation entry 2655 in the three-prime certificates modulo 17. -/
def o17x2655 : Panels.Entry := ⟨((-85,-170,-170),(226,-118,5),(-82,-149,190)),4,4,15⟩
/-- Rotation entry 2656 in the three-prime certificates modulo 17. -/
def o17x2656 : Panels.Entry := ⟨((-5,-250,50),(190,-37,-166),(-170,-34,-187)),4,5,14⟩
/-- Rotation entry 2657 in the three-prime certificates modulo 17. -/
def o17x2657 : Panels.Entry := ⟨((-153,204,0),(0,0,-255),(-204,-153,0)),0,4,0⟩
/-- Rotation entry 2658 in the three-prime certificates modulo 17. -/
def o17x2658 : Panels.Entry := ⟨((-255,0,0),(0,153,-204),(0,204,153)),0,6,0⟩
/-- Rotation entry 2659 in the three-prime certificates modulo 17. -/
def o17x2659 : Panels.Entry := ⟨((-187,170,-34),(-34,-85,-238),(-170,-170,85)),1,3,0⟩
/-- Rotation entry 2660 in the three-prime certificates modulo 17. -/
def o17x2660 : Panels.Entry := ⟨((-135,-120,180),(180,-180,15),(-120,-135,-180)),0,0,13⟩
/-- Rotation entry 2661 in the three-prime certificates modulo 17. -/
def o17x2661 : Panels.Entry := ⟨((-135,-120,-180),(120,135,-180),(-180,180,15)),0,0,14⟩
/-- Rotation entry 2662 in the three-prime certificates modulo 17. -/
def o17x2662 : Panels.Entry := ⟨((-155,-170,110),(70,85,230),(190,-170,5)),2,0,2⟩
/-- Rotation entry 2663 in the three-prime certificates modulo 17. -/
def o17x2663 : Panels.Entry := ⟨((-155,-70,-190),(110,-230,-5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 2664 in the three-prime certificates modulo 17. -/
def o17x2664 : Panels.Entry := ⟨((-225,120,0),(96,180,153),(-72,-135,204)),0,2,4⟩
/-- Rotation entry 2665 in the three-prime certificates modulo 17. -/
def o17x2665 : Panels.Entry := ⟨((-135,-180,-120),(12,135,-216),(-216,120,63)),0,3,16⟩
/-- Rotation entry 2666 in the three-prime certificates modulo 17. -/
def o17x2666 : Panels.Entry := ⟨((-135,72,-204),(120,225,0),(180,-96,-153)),0,5,4⟩
/-- Rotation entry 2667 in the three-prime certificates modulo 17. -/
def o17x2667 : Panels.Entry := ⟨((-225,-72,-96),(120,-135,-180),(0,-204,153)),0,5,12⟩
/-- Rotation entry 2668 in the three-prime certificates modulo 17. -/
def o17x2668 : Panels.Entry := ⟨((-255,0,0),(0,252,-39),(0,39,252)),0,5,17⟩
/-- Rotation entry 2669 in the three-prime certificates modulo 17. -/
def o17x2669 : Panels.Entry := ⟨((-85,170,-170),(142,-110,-181),(-194,-155,-58)),2,3,9⟩
/-- Rotation entry 2670 in the three-prime certificates modulo 17. -/
def o17x2670 : Panels.Entry := ⟨((-187,110,-134),(34,-170,-187),(-170,-155,110)),2,3,17⟩
/-- Rotation entry 2671 in the three-prime certificates modulo 17. -/
def o17x2671 : Panels.Entry := ⟨((-245,10,-70),(50,203,-146),(50,-154,-197)),2,5,11⟩
/-- Rotation entry 2672 in the three-prime certificates modulo 17. -/
def o17x2672 : Panels.Entry := ⟨((-181,-170,-58),(142,-85,-194),(-110,170,-155)),3,2,2⟩
/-- Rotation entry 2673 in the three-prime certificates modulo 17. -/
def o17x2673 : Panels.Entry := ⟨((-85,-170,170),(-82,190,149),(-226,-5,-118)),3,2,11⟩
/-- Rotation entry 2674 in the three-prime certificates modulo 17. -/
def o17x2674 : Panels.Entry := ⟨((-155,-70,190),(202,-70,139),(-14,-235,-98)),3,3,12⟩
/-- Rotation entry 2675 in the three-prime certificates modulo 17. -/
def o17x2675 : Panels.Entry := ⟨((-155,-58,-194),(170,-170,-85),(-110,-181,142)),3,5,5⟩
/-- Rotation entry 2676 in the three-prime certificates modulo 17. -/
def o17x2676 : Panels.Entry := ⟨((-133,190,106),(70,155,-190),(-206,-70,-133)),4,2,12⟩
/-- Rotation entry 2677 in the three-prime certificates modulo 17. -/
def o17x2677 : Panels.Entry := ⟨((-181,-170,58),(110,-170,-155),(-142,85,-194)),4,3,3⟩
/-- Rotation entry 2678 in the three-prime certificates modulo 17. -/
def o17x2678 : Panels.Entry := ⟨((-187,-50,166),(34,-250,-37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 2679 in the three-prime certificates modulo 17. -/
def o17x2679 : Panels.Entry := ⟨((85,-170,-170),(170,170,-85),(-170,85,-170)),1,0,0⟩
/-- Rotation entry 2680 in the three-prime certificates modulo 17. -/
def o17x2680 : Panels.Entry := ⟨((-5,-170,-190),(230,-85,70),(110,170,-155)),2,0,3⟩
/-- Rotation entry 2681 in the three-prime certificates modulo 17. -/
def o17x2681 : Panels.Entry := ⟨((5,110,-230),(190,-155,-70),(-170,-170,-85)),2,0,8⟩
/-- Rotation entry 2682 in the three-prime certificates modulo 17. -/
def o17x2682 : Panels.Entry := ⟨((-155,-190,70),(170,-170,-85),(110,-5,230)),3,0,10⟩
/-- Rotation entry 2683 in the three-prime certificates modulo 17. -/
def o17x2683 : Panels.Entry := ⟨((-155,-190,-70),(-110,5,230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 2684 in the three-prime certificates modulo 17. -/
def o17x2684 : Panels.Entry := ⟨((15,-180,-180),(252,-15,36),(36,180,-177)),0,2,8⟩
/-- Rotation entry 2685 in the three-prime certificates modulo 17. -/
def o17x2685 : Panels.Entry := ⟨((-135,120,-180),(72,225,96),(204,0,-153)),0,2,12⟩
/-- Rotation entry 2686 in the three-prime certificates modulo 17. -/
def o17x2686 : Panels.Entry := ⟨((-235,-70,70),(-98,190,-139),(-14,-155,-202)),2,2,7⟩
/-- Rotation entry 2687 in the three-prime certificates modulo 17. -/
def o17x2687 : Panels.Entry := ⟨((-149,170,-118),(190,170,5),(82,-85,-226)),4,3,2⟩
/-- Rotation entry 2688 in the three-prime certificates modulo 17. -/
def o17x2688 : Panels.Entry := ⟨((-5,50,-250),(110,226,43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 2689 in the three-prime certificates modulo 17. -/
def o17x2689 : Panels.Entry := ⟨((5,-50,250),(-50,245,50),(-250,-50,-5)),4,0,16⟩
/-- Rotation entry 2690 in the three-prime certificates modulo 17. -/
def o17x2690 : Panels.Entry := ⟨((-91,62,230),(10,-245,70),(-238,-34,-85)),1,1,12⟩
/-- Rotation entry 2691 in the three-prime certificates modulo 17. -/
def o17x2691 : Panels.Entry := ⟨((-139,70,-202),(-190,70,155),(-98,-235,-14)),3,2,8⟩
/-- Rotation entry 2692 in the three-prime certificates modulo 17. -/
def o17x2692 : Panels.Entry := ⟨((-85,170,-170),(-34,-187,-170),(-238,-34,85)),2,1,0⟩
/-- Rotation entry 2693 in the three-prime certificates modulo 17. -/
def o17x2693 : Panels.Entry := ⟨((-245,50,50),(-50,5,-250),(50,250,-5)),4,0,8⟩
/-- Rotation entry 2694 in the three-prime certificates modulo 17. -/
def o17x2694 : Panels.Entry := ⟨((-197,70,-146),(-50,-245,-50),(-154,-10,203)),1,2,9⟩
/-- Rotation entry 2695 in the three-prime certificates modulo 17. -/
def o17x2695 : Panels.Entry := ⟨((-155,194,-58),(-110,-142,-181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 2696 in the three-prime certificates modulo 17. -/
def o17x2696 : Panels.Entry := ⟨((-187,50,-166),(-170,-5,190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 2697 in the three-prime certificates modulo 17. -/
def o17x2697 : Panels.Entry := ⟨((-197,-50,154),(70,-245,10),(146,50,203)),1,2,8⟩
/-- Rotation entry 2698 in the three-prime certificates modulo 17. -/
def o17x2698 : Panels.Entry := ⟨((-91,-238,10),(62,-34,-245),(230,-85,70)),2,1,3⟩
/-- Rotation entry 2699 in the three-prime certificates modulo 17. -/
def o17x2699 : Panels.Entry := ⟨((85,-34,-238),(170,-170,85),(-170,-187,-34)),4,6,0⟩
/-- Rotation entry 2700 in the three-prime certificates modulo 17. -/
def o17x2700 : Panels.Entry := ⟨((135,-180,-120),(120,180,-135),(-180,-15,-180)),0,0,9⟩
/-- Rotation entry 2701 in the three-prime certificates modulo 17. -/
def o17x2701 : Panels.Entry := ⟨((-245,10,-70),(-70,-70,235),(10,-245,-70)),2,0,11⟩
/-- Rotation entry 2702 in the three-prime certificates modulo 17. -/
def o17x2702 : Panels.Entry := ⟨((5,-50,-250),(250,50,-5),(-50,245,-50)),3,0,15⟩
/-- Rotation entry 2703 in the three-prime certificates modulo 17. -/
def o17x2703 : Panels.Entry := ⟨((43,-110,-226),(-26,-230,107),(-250,5,-50)),2,2,12⟩
/-- Rotation entry 2704 in the three-prime certificates modulo 17. -/
def o17x2704 : Panels.Entry := ⟨((181,-110,-142),(58,-155,194),(-170,-170,-85)),2,2,15⟩
/-- Rotation entry 2705 in the three-prime certificates modulo 17. -/
def o17x2705 : Panels.Entry := ⟨((-245,-62,-34),(-70,230,85),(10,91,-238)),2,6,4⟩
/-- Rotation entry 2706 in the three-prime certificates modulo 17. -/
def o17x2706 : Panels.Entry := ⟨((5,-250,-50),(190,37,-166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 2707 in the three-prime certificates modulo 17. -/
def o17x2707 : Panels.Entry := ⟨((-187,-110,134),(-170,155,-110),(-34,-170,-187)),3,2,17⟩
/-- Rotation entry 2708 in the three-prime certificates modulo 17. -/
def o17x2708 : Panels.Entry := ⟨((-187,-170,34),(-110,155,170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 2709 in the three-prime certificates modulo 17. -/
def o17x2709 : Panels.Entry := ⟨((-245,-70,-10),(-62,230,-91),(34,-85,-238)),4,2,10⟩
/-- Rotation entry 2710 in the three-prime certificates modulo 17. -/
def o17x2710 : Panels.Entry := ⟨((133,-190,-106),(70,155,-190),(-206,-70,-133)),4,2,12⟩
/-- Rotation entry 2711 in the three-prime certificates modulo 17. -/
def o17x2711 : Panels.Entry := ⟨((-85,-170,-170),(-82,190,-149),(226,5,-118)),4,3,12⟩
/-- Rotation entry 2712 in the three-prime certificates modulo 17. -/
def o17x2712 : Panels.Entry := ⟨((-197,-70,146),(154,-10,203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 2713 in the three-prime certificates modulo 17. -/
def o17x2713 : Panels.Entry := ⟨((-5,170,-190),(250,-34,-37),(-50,-187,-166)),4,5,3⟩
/-- Rotation entry 2714 in the three-prime certificates modulo 17. -/
def o17x2714 : Panels.Entry := ⟨((-225,0,120),(-120,0,-225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 2715 in the three-prime certificates modulo 17. -/
def o17x2715 : Panels.Entry := ⟨((-85,170,-170),(230,110,-5),(70,-155,-190)),2,0,14⟩
/-- Rotation entry 2716 in the three-prime certificates modulo 17. -/
def o17x2716 : Panels.Entry := ⟨((5,-170,-190),(250,-34,37),(-50,-187,166)),3,6,2⟩
/-- Rotation entry 2717 in the three-prime certificates modulo 17. -/
def o17x2717 : Panels.Entry := ⟨((-85,-170,170),(34,-187,-170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 2718 in the three-prime certificates modulo 17. -/
def o17x2718 : Panels.Entry := ⟨((5,-230,110),(-190,70,155),(-170,-85,-170)),3,0,8⟩
/-- Rotation entry 2719 in the three-prime certificates modulo 17. -/
def o17x2719 : Panels.Entry := ⟨((-63,-120,-216),(-216,135,-12),(-120,-180,135)),0,3,9⟩
/-- Rotation entry 2720 in the three-prime certificates modulo 17. -/
def o17x2720 : Panels.Entry := ⟨((39,-252,0),(0,0,255),(-252,-39,0)),0,4,4⟩
/-- Rotation entry 2721 in the three-prime certificates modulo 17. -/
def o17x2721 : Panels.Entry := ⟨((-5,-230,-110),(-22,110,-229),(-254,-5,22)),1,3,6⟩
/-- Rotation entry 2722 in the three-prime certificates modulo 17. -/
def o17x2722 : Panels.Entry := ⟨((-235,-70,-70),(14,155,-202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 2723 in the three-prime certificates modulo 17. -/
def o17x2723 : Panels.Entry := ⟨((-43,-226,110),(26,107,230),(-250,50,5)),1,4,9⟩
/-- Rotation entry 2724 in the three-prime certificates modulo 17. -/
def o17x2724 : Panels.Entry := ⟨((-5,-230,110),(22,-110,-229),(-254,-5,-22)),2,2,5⟩
/-- Rotation entry 2725 in the three-prime certificates modulo 17. -/
def o17x2725 : Panels.Entry := ⟨((-5,-190,-170),(-50,-166,187),(-250,37,-34)),3,5,4⟩
/-- Rotation entry 2726 in the three-prime certificates modulo 17. -/
def o17x2726 : Panels.Entry := ⟨((-155,-70,190),(70,206,133),(-190,133,-106)),3,5,12⟩
/-- Rotation entry 2727 in the three-prime certificates modulo 17. -/
def o17x2727 : Panels.Entry := ⟨((-181,-170,58),(110,-170,-155),(142,-85,194)),4,3,3⟩
/-- Rotation entry 2728 in the three-prime certificates modulo 17. -/
def o17x2728 : Panels.Entry := ⟨((85,-170,170),(-34,170,187),(-238,-85,34)),2,3,0⟩
/-- Rotation entry 2729 in the three-prime certificates modulo 17. -/
def o17x2729 : Panels.Entry := ⟨((-139,-202,70),(-190,155,70),(98,14,235)),2,1,8⟩
/-- Rotation entry 2730 in the three-prime certificates modulo 17. -/
def o17x2730 : Panels.Entry := ⟨((-245,-50,50),(-50,-5,-250),(-50,250,5)),2,0,6⟩
/-- Rotation entry 2731 in the three-prime certificates modulo 17. -/
def o17x2731 : Panels.Entry := ⟨((-155,-190,-70),(-170,170,-85),(110,-5,-230)),4,0,9⟩
/-- Rotation entry 2732 in the three-prime certificates modulo 17. -/
def o17x2732 : Panels.Entry := ⟨((15,-180,180),(36,180,177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 2733 in the three-prime certificates modulo 17. -/
def o17x2733 : Panels.Entry := ⟨((-5,118,-226),(-190,149,82),(-170,-170,-85)),2,5,15⟩
/-- Rotation entry 2734 in the three-prime certificates modulo 17. -/
def o17x2734 : Panels.Entry := ⟨((-85,-170,-170),(-230,110,5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 2735 in the three-prime certificates modulo 17. -/
def o17x2735 : Panels.Entry := ⟨((-187,-34,170),(170,-85,170),(34,238,85)),1,4,0⟩
/-- Rotation entry 2736 in the three-prime certificates modulo 17. -/
def o17x2736 : Panels.Entry := ⟨((-153,-180,96),(204,-135,72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 2737 in the three-prime certificates modulo 17. -/
def o17x2737 : Panels.Entry := ⟨((-15,-180,180),(-36,-177,-180),(-252,36,15)),0,4,6⟩
/-- Rotation entry 2738 in the three-prime certificates modulo 17. -/
def o17x2738 : Panels.Entry := ⟨((-153,-96,-180),(0,225,-120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 2739 in the three-prime certificates modulo 17. -/
def o17x2739 : Panels.Entry := ⟨((-225,72,96),(120,135,180),(0,-204,153)),0,5,13⟩
/-- Rotation entry 2740 in the three-prime certificates modulo 17. -/
def o17x2740 : Panels.Entry := ⟨((-255,0,0),(0,108,-231),(0,-231,-108)),0,5,18⟩
/-- Rotation entry 2741 in the three-prime certificates modulo 17. -/
def o17x2741 : Panels.Entry := ⟨((-245,70,10),(50,197,-154),(50,146,203)),1,5,15⟩
/-- Rotation entry 2742 in the three-prime certificates modulo 17. -/
def o17x2742 : Panels.Entry := ⟨((-85,-142,194),(170,-181,-58),(-170,-110,-155)),1,5,17⟩
/-- Rotation entry 2743 in the three-prime certificates modulo 17. -/
def o17x2743 : Panels.Entry := ⟨((-37,-166,190),(34,187,170),(-250,50,-5)),2,1,10⟩
/-- Rotation entry 2744 in the three-prime certificates modulo 17. -/
def o17x2744 : Panels.Entry := ⟨((-229,-22,-110),(110,5,-230),(22,-254,5)),2,1,15⟩
/-- Rotation entry 2745 in the three-prime certificates modulo 17. -/
def o17x2745 : Panels.Entry := ⟨((-181,110,142),(170,170,85),(58,-155,194)),2,2,15⟩
/-- Rotation entry 2746 in the three-prime certificates modulo 17. -/
def o17x2746 : Panels.Entry := ⟨((-155,-110,170),(194,-142,85),(58,181,170)),2,4,4⟩
/-- Rotation entry 2747 in the three-prime certificates modulo 17. -/
def o17x2747 : Panels.Entry := ⟨((5,-118,226),(170,170,85),(-190,149,82)),2,5,15⟩
/-- Rotation entry 2748 in the three-prime certificates modulo 17. -/
def o17x2748 : Panels.Entry := ⟨((-139,190,98),(-70,70,-235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 2749 in the three-prime certificates modulo 17. -/
def o17x2749 : Panels.Entry := ⟨((-235,70,70),(14,202,-155),(-98,-139,-190)),4,1,5⟩
/-- Rotation entry 2750 in the three-prime certificates modulo 17. -/
def o17x2750 : Panels.Entry := ⟨((-107,-226,50),(230,-110,-5),(26,43,250)),4,1,12⟩
/-- Rotation entry 2751 in the three-prime certificates modulo 17. -/
def o17x2751 : Panels.Entry := ⟨((-197,-154,50),(146,-203,-50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 2752 in the three-prime certificates modulo 17. -/
def o17x2752 : Panels.Entry := ⟨((-155,170,110),(170,34,187),(-110,-187,134)),4,5,2⟩
/-- Rotation entry 2753 in the three-prime certificates modulo 17. -/
def o17x2753 : Panels.Entry := ⟨((-39,-252,0),(252,-39,0),(0,0,-255)),0,1,1⟩
/-- Rotation entry 2754 in the three-prime certificates modulo 17. -/
def o17x2754 : Panels.Entry := ⟨((-203,10,-154),(-146,70,197),(-50,-245,50)),2,2,10⟩
/-- Rotation entry 2755 in the three-prime certificates modulo 17. -/
def o17x2755 : Panels.Entry := ⟨((-187,-110,134),(-170,155,-110),(34,170,187)),3,2,17⟩
/-- Rotation entry 2756 in the three-prime certificates modulo 17. -/
def o17x2756 : Panels.Entry := ⟨((-37,34,250),(-166,187,-50),(-190,-170,-5)),4,1,2⟩
/-- Rotation entry 2757 in the three-prime certificates modulo 17. -/
def o17x2757 : Panels.Entry := ⟨((-5,-170,190),(-110,-170,-155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 2758 in the three-prime certificates modulo 17. -/
def o17x2758 : Panels.Entry := ⟨((-245,10,70),(-70,-70,-235),(-10,245,-70)),1,0,12⟩
/-- Rotation entry 2759 in the three-prime certificates modulo 17. -/
def o17x2759 : Panels.Entry := ⟨((-5,-110,230),(170,170,85),(190,-155,-70)),2,0,8⟩
/-- Rotation entry 2760 in the three-prime certificates modulo 17. -/
def o17x2760 : Panels.Entry := ⟨((-155,110,-170),(-110,134,187),(-170,-187,34)),3,5,1⟩
/-- Rotation entry 2761 in the three-prime certificates modulo 17. -/
def o17x2761 : Panels.Entry := ⟨((-85,-230,70),(-34,-62,-245),(238,-91,-10)),4,1,17⟩
/-- Rotation entry 2762 in the three-prime certificates modulo 17. -/
def o17x2762 : Panels.Entry := ⟨((-85,170,170),(238,85,34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 2763 in the three-prime certificates modulo 17. -/
def o17x2763 : Panels.Entry := ⟨((-85,-34,238),(170,-187,34),(170,170,85)),2,5,0⟩
/-- Rotation entry 2764 in the three-prime certificates modulo 17. -/
def o17x2764 : Panels.Entry := ⟨((85,-34,238),(-170,170,85),(-170,-187,34)),3,5,0⟩
/-- Rotation entry 2765 in the three-prime certificates modulo 17. -/
def o17x2765 : Panels.Entry := ⟨((-225,-120,0),(0,0,255),(-120,225,0)),0,0,1⟩
/-- Rotation entry 2766 in the three-prime certificates modulo 17. -/
def o17x2766 : Panels.Entry := ⟨((85,-170,-170),(238,85,34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 2767 in the three-prime certificates modulo 17. -/
def o17x2767 : Panels.Entry := ⟨((-133,70,206),(190,155,70),(-106,190,-133)),3,2,5⟩
/-- Rotation entry 2768 in the three-prime certificates modulo 17. -/
def o17x2768 : Panels.Entry := ⟨((5,-170,190),(230,85,70),(-110,170,155)),4,0,3⟩
/-- Rotation entry 2769 in the three-prime certificates modulo 17. -/
def o17x2769 : Panels.Entry := ⟨((-85,-170,170),(-142,-110,-181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 2770 in the three-prime certificates modulo 17. -/
def o17x2770 : Panels.Entry := ⟨((-235,-70,70),(-14,-155,-202),(-98,190,-139)),2,2,7⟩
/-- Rotation entry 2771 in the three-prime certificates modulo 17. -/
def o17x2771 : Panels.Entry := ⟨((-15,180,180),(36,180,-177),(-252,15,-36)),0,2,8⟩
/-- Rotation entry 2772 in the three-prime certificates modulo 17. -/
def o17x2772 : Panels.Entry := ⟨((-85,70,230),(170,190,5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 2773 in the three-prime certificates modulo 17. -/
def o17x2773 : Panels.Entry := ⟨((5,110,230),(50,-226,107),(-250,-43,26)),1,5,7⟩
/-- Rotation entry 2774 in the three-prime certificates modulo 17. -/
def o17x2774 : Panels.Entry := ⟨((63,-216,120),(216,-12,-135),(120,135,180)),0,1,13⟩
/-- Rotation entry 2775 in the three-prime certificates modulo 17. -/
def o17x2775 : Panels.Entry := ⟨((85,-170,170),(142,181,110),(-194,58,155)),2,1,14⟩
/-- Rotation entry 2776 in the three-prime certificates modulo 17. -/
def o17x2776 : Panels.Entry := ⟨((-85,-34,238),(-70,245,10),(230,62,91)),2,5,7⟩
/-- Rotation entry 2777 in the three-prime certificates modulo 17. -/
def o17x2777 : Panels.Entry := ⟨((85,-170,170),(230,5,-110),(70,190,155)),2,0,9⟩
/-- Rotation entry 2778 in the three-prime certificates modulo 17. -/
def o17x2778 : Panels.Entry := ⟨((-63,120,216),(216,135,-12),(120,-180,135)),0,2,16⟩
/-- Rotation entry 2779 in the three-prime certificates modulo 17. -/
def o17x2779 : Panels.Entry := ⟨((15,180,180),(-180,-120,135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 2780 in the three-prime certificates modulo 17. -/
def o17x2780 : Panels.Entry := ⟨((5,230,110),(-170,85,-170),(-190,-70,155)),1,0,6⟩
/-- Rotation entry 2781 in the three-prime certificates modulo 17. -/
def o17x2781 : Panels.Entry := ⟨((85,70,230),(-170,-155,110),(-170,190,5)),2,0,17⟩
/-- Rotation entry 2782 in the three-prime certificates modulo 17. -/
def o17x2782 : Panels.Entry := ⟨((-135,216,-12),(120,63,-216),(180,120,135)),0,5,6⟩
/-- Rotation entry 2783 in the three-prime certificates modulo 17. -/
def o17x2783 : Panels.Entry := ⟨((-85,170,170),(82,-149,190),(226,118,-5)),1,1,10⟩
/-- Rotation entry 2784 in the three-prime certificates modulo 17. -/
def o17x2784 : Panels.Entry := ⟨((5,110,230),(-22,-229,110),(254,-22,5)),1,4,7⟩
/-- Rotation entry 2785 in the three-prime certificates modulo 17. -/
def o17x2785 : Panels.Entry := ⟨((85,238,34),(70,10,-245),(-230,91,-62)),1,5,8⟩
/-- Rotation entry 2786 in the three-prime certificates modulo 17. -/
def o17x2786 : Panels.Entry := ⟨((-5,250,-50),(-190,-37,-166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 2787 in the three-prime certificates modulo 17. -/
def o17x2787 : Panels.Entry := ⟨((37,250,-34),(166,-50,-187),(-190,5,-170)),2,2,4⟩
/-- Rotation entry 2788 in the three-prime certificates modulo 17. -/
def o17x2788 : Panels.Entry := ⟨((-5,250,50),(-230,-26,107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 2789 in the three-prime certificates modulo 17. -/
def o17x2789 : Panels.Entry := ⟨((149,82,190),(-170,-85,170),(-118,226,-5)),4,1,7⟩
/-- Rotation entry 2790 in the three-prime certificates modulo 17. -/
def o17x2790 : Panels.Entry := ⟨((-37,250,34),(-190,-5,-170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 2791 in the three-prime certificates modulo 17. -/
def o17x2791 : Panels.Entry := ⟨((-155,170,110),(-58,-170,181),(194,85,142)),4,2,2⟩
/-- Rotation entry 2792 in the three-prime certificates modulo 17. -/
def o17x2792 : Panels.Entry := ⟨((133,206,-70),(106,-133,-190),(190,-70,155)),4,4,7⟩
/-- Rotation entry 2793 in the three-prime certificates modulo 17. -/
def o17x2793 : Panels.Entry := ⟨((155,70,190),(190,-133,-106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 2794 in the three-prime certificates modulo 17. -/
def o17x2794 : Panels.Entry := ⟨((-135,180,-120),(180,15,-180),(120,180,135)),0,0,10⟩
/-- Rotation entry 2795 in the three-prime certificates modulo 17. -/
def o17x2795 : Panels.Entry := ⟨((155,110,170),(190,-5,-170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 2796 in the three-prime certificates modulo 17. -/
def o17x2796 : Panels.Entry := ⟨((-5,250,-50),(250,-5,-50),(50,50,245)),1,0,11⟩
/-- Rotation entry 2797 in the three-prime certificates modulo 17. -/
def o17x2797 : Panels.Entry := ⟨((155,-70,190),(-110,-230,5),(-170,85,170)),2,0,13⟩
/-- Rotation entry 2798 in the three-prime certificates modulo 17. -/
def o17x2798 : Panels.Entry := ⟨((-155,110,170),(-70,-230,85),(190,5,170)),4,0,1⟩
/-- Rotation entry 2799 in the three-prime certificates modulo 17. -/
def o17x2799 : Panels.Entry := ⟨((225,0,120),(72,-204,-135),(-96,-153,180)),0,1,2⟩
/-- Rotation entry 2800 in the three-prime certificates modulo 17. -/
def o17x2800 : Panels.Entry := ⟨((135,120,180),(204,0,-153),(72,-225,96)),0,2,14⟩
/-- Rotation entry 2801 in the three-prime certificates modulo 17. -/
def o17x2801 : Panels.Entry := ⟨((197,50,-154),(70,-245,10),(146,50,203)),1,2,8⟩
/-- Rotation entry 2802 in the three-prime certificates modulo 17. -/
def o17x2802 : Panels.Entry := ⟨((-85,170,170),(-226,5,-118),(-82,-190,149)),1,2,13⟩
/-- Rotation entry 2803 in the three-prime certificates modulo 17. -/
def o17x2803 : Panels.Entry := ⟨((235,70,70),(14,-202,155),(98,-139,-190)),1,4,8⟩
/-- Rotation entry 2804 in the three-prime certificates modulo 17. -/
def o17x2804 : Panels.Entry := ⟨((5,-22,254),(-110,229,22),(230,110,5)),1,5,13⟩
/-- Rotation entry 2805 in the three-prime certificates modulo 17. -/
def o17x2805 : Panels.Entry := ⟨((-5,190,170),(-118,149,-170),(-226,-82,85)),2,4,1⟩
/-- Rotation entry 2806 in the three-prime certificates modulo 17. -/
def o17x2806 : Panels.Entry := ⟨((245,-10,70),(-34,-238,85),(62,-91,-230)),2,4,11⟩
/-- Rotation entry 2807 in the three-prime certificates modulo 17. -/
def o17x2807 : Panels.Entry := ⟨((149,190,82),(-170,170,-85),(118,5,-226)),4,2,6⟩
/-- Rotation entry 2808 in the three-prime certificates modulo 17. -/
def o17x2808 : Panels.Entry := ⟨((39,0,252),(-252,0,39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 2809 in the three-prime certificates modulo 17. -/
def o17x2809 : Panels.Entry := ⟨((-187,-34,170),(-134,187,-110),(110,170,155)),1,4,2⟩
/-- Rotation entry 2810 in the three-prime certificates modulo 17. -/
def o17x2810 : Panels.Entry := ⟨((-85,230,70),(-170,-110,155),(-170,-5,-190)),2,0,18⟩
/-- Rotation entry 2811 in the three-prime certificates modulo 17. -/
def o17x2811 : Panels.Entry := ⟨((197,146,70),(50,50,-245),(154,-203,-10)),2,1,12⟩
/-- Rotation entry 2812 in the three-prime certificates modulo 17. -/
def o17x2812 : Panels.Entry := ⟨((-43,26,250),(-226,107,-50),(110,230,-5)),2,1,13⟩
/-- Rotation entry 2813 in the three-prime certificates modulo 17. -/
def o17x2813 : Panels.Entry := ⟨((37,166,190),(250,-50,-5),(34,187,-170)),1,1,9⟩
/-- Rotation entry 2814 in the three-prime certificates modulo 17. -/
def o17x2814 : Panels.Entry := ⟨((181,-58,170),(-142,-194,85),(-110,155,170)),4,4,4⟩
/-- Rotation entry 2815 in the three-prime certificates modulo 17. -/
def o17x2815 : Panels.Entry := ⟨((-229,110,-22),(-22,5,254),(110,230,5)),1,2,14⟩
/-- Rotation entry 2816 in the three-prime certificates modulo 17. -/
def o17x2816 : Panels.Entry := ⟨((-135,120,180),(-180,-180,-15),(-120,135,-180)),0,0,11⟩
/-- Rotation entry 2817 in the three-prime certificates modulo 17. -/
def o17x2817 : Panels.Entry := ⟨((-225,120,0),(-72,-135,204),(96,180,153)),0,2,4⟩
/-- Rotation entry 2818 in the three-prime certificates modulo 17. -/
def o17x2818 : Panels.Entry := ⟨((-153,180,96),(-204,-135,-72),(0,120,-225)),0,2,17⟩
/-- Rotation entry 2819 in the three-prime certificates modulo 17. -/
def o17x2819 : Panels.Entry := ⟨((187,134,110),(170,-110,-155),(-34,187,-170)),4,4,17⟩
/-- Rotation entry 2820 in the three-prime certificates modulo 17. -/
def o17x2820 : Panels.Entry := ⟨((5,250,-50),(-230,26,107),(-110,-43,-226)),4,6,14⟩
/-- Rotation entry 2821 in the three-prime certificates modulo 17. -/
def o17x2821 : Panels.Entry := ⟨((-85,226,82),(-170,-118,149),(170,-5,190)),4,6,17⟩
/-- Rotation entry 2822 in the three-prime certificates modulo 17. -/
def o17x2822 : Panels.Entry := ⟨((225,0,-120),(-96,153,-180),(72,204,135)),0,4,3⟩
/-- Rotation entry 2823 in the three-prime certificates modulo 17. -/
def o17x2823 : Panels.Entry := ⟨((-37,34,250),(-166,187,-50),(190,170,5)),4,1,2⟩
/-- Rotation entry 2824 in the three-prime certificates modulo 17. -/
def o17x2824 : Panels.Entry := ⟨((155,170,110),(-194,85,142),(58,-170,181)),1,3,3⟩
/-- Rotation entry 2825 in the three-prime certificates modulo 17. -/
def o17x2825 : Panels.Entry := ⟨((-187,170,34),(134,110,187),(110,155,-170)),2,2,1⟩
/-- Rotation entry 2826 in the three-prime certificates modulo 17. -/
def o17x2826 : Panels.Entry := ⟨((-85,70,-230),(-238,-59,70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 2827 in the three-prime certificates modulo 17. -/
def o17x2827 : Panels.Entry := ⟨((-181,170,58),(142,85,194),(110,170,-155)),2,3,3⟩
/-- Rotation entry 2828 in the three-prime certificates modulo 17. -/
def o17x2828 : Panels.Entry := ⟨((85,238,-34),(230,-91,-62),(70,10,245)),2,6,7⟩
/-- Rotation entry 2829 in the three-prime certificates modulo 17. -/
def o17x2829 : Panels.Entry := ⟨((-203,50,146),(154,50,197),(10,245,-70)),4,2,13⟩
/-- Rotation entry 2830 in the three-prime certificates modulo 17. -/
def o17x2830 : Panels.Entry := ⟨((5,254,22),(230,5,-110),(110,-22,229)),2,5,9⟩
/-- Rotation entry 2831 in the three-prime certificates modulo 17. -/
def o17x2831 : Panels.Entry := ⟨((-85,170,170),(194,-58,155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 2832 in the three-prime certificates modulo 17. -/
def o17x2832 : Panels.Entry := ⟨((-155,202,-14),(190,139,-98),(70,70,235)),1,5,12⟩
/-- Rotation entry 2833 in the three-prime certificates modulo 17. -/
def o17x2833 : Panels.Entry := ⟨((-155,190,70),(-170,-170,85),(-110,-5,-230)),1,0,16⟩
/-- Rotation entry 2834 in the three-prime certificates modulo 17. -/
def o17x2834 : Panels.Entry := ⟨((-155,70,190),(-70,206,-133),(190,133,106)),1,6,14⟩
/-- Rotation entry 2835 in the three-prime certificates modulo 17. -/
def o17x2835 : Panels.Entry := ⟨((5,-50,250),(-170,-187,-34),(-190,166,37)),4,6,16⟩
/-- Rotation entry 2836 in the three-prime certificates modulo 17. -/
def o17x2836 : Panels.Entry := ⟨((85,34,238),(230,-85,-70),(-70,-238,59)),1,6,2⟩
/-- Rotation entry 2837 in the three-prime certificates modulo 17. -/
def o17x2837 : Panels.Entry := ⟨((-5,-50,250),(-190,-166,-37),(170,-187,-34)),1,6,9⟩
/-- Rotation entry 2838 in the three-prime certificates modulo 17. -/
def o17x2838 : Panels.Entry := ⟨((-5,110,230),(254,22,-5),(-22,229,-110)),4,1,6⟩
/-- Rotation entry 2839 in the three-prime certificates modulo 17. -/
def o17x2839 : Panels.Entry := ⟨((-85,-70,230),(-170,190,-5),(170,155,110)),1,0,18⟩
/-- Rotation entry 2840 in the three-prime certificates modulo 17. -/
def o17x2840 : Panels.Entry := ⟨((-85,238,-34),(-170,-85,-170),(170,34,-187)),3,6,0⟩
/-- Rotation entry 2841 in the three-prime certificates modulo 17. -/
def o17x2841 : Panels.Entry := ⟨((-155,190,70),(110,5,230),(170,170,-85)),1,0,16⟩
/-- Rotation entry 2842 in the three-prime certificates modulo 17. -/
def o17x2842 : Panels.Entry := ⟨((135,180,120),(-72,-96,225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 2843 in the three-prime certificates modulo 17. -/
def o17x2843 : Panels.Entry := ⟨((-135,216,12),(-120,-63,-216),(180,120,-135)),0,6,5⟩
/-- Rotation entry 2844 in the three-prime certificates modulo 17. -/
def o17x2844 : Panels.Entry := ⟨((-85,230,70),(34,-62,245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 2845 in the three-prime certificates modulo 17. -/
def o17x2845 : Panels.Entry := ⟨((-107,230,-26),(-226,-110,-43),(-50,5,250)),3,2,7⟩
/-- Rotation entry 2846 in the three-prime certificates modulo 17. -/
def o17x2846 : Panels.Entry := ⟨((-91,238,-10),(-230,-85,70),(-62,-34,-245)),3,4,2⟩
/-- Rotation entry 2847 in the three-prime certificates modulo 17. -/
def o17x2847 : Panels.Entry := ⟨((5,190,170),(-250,37,-34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 2848 in the three-prime certificates modulo 17. -/
def o17x2848 : Panels.Entry := ⟨((5,250,50),(-110,-43,226),(-230,26,-107)),3,5,13⟩
/-- Rotation entry 2849 in the three-prime certificates modulo 17. -/
def o17x2849 : Panels.Entry := ⟨((-85,226,-82),(-170,-118,-149),(-170,5,190)),3,5,18⟩
/-- Rotation entry 2850 in the three-prime certificates modulo 17. -/
def o17x2850 : Panels.Entry := ⟨((5,250,-50),(-230,26,107),(110,43,226)),4,6,14⟩
/-- Rotation entry 2851 in the three-prime certificates modulo 17. -/
def o17x2851 : Panels.Entry := ⟨((177,36,180),(-180,-15,180),(36,-252,15)),0,1,10⟩
/-- Rotation entry 2852 in the three-prime certificates modulo 17. -/
def o17x2852 : Panels.Entry := ⟨((-135,180,-120),(-204,-153,0),(-72,96,225)),0,4,10⟩
/-- Rotation entry 2853 in the three-prime certificates modulo 17. -/
def o17x2853 : Panels.Entry := ⟨((15,36,-252),(180,-180,-15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 2854 in the three-prime certificates modulo 17. -/
def o17x2854 : Panels.Entry := ⟨((-177,36,-180),(-36,-252,-15),(180,-15,-180)),0,4,16⟩
/-- Rotation entry 2855 in the three-prime certificates modulo 17. -/
def o17x2855 : Panels.Entry := ⟨((15,252,36),(180,-36,177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 2856 in the three-prime certificates modulo 17. -/
def o17x2856 : Panels.Entry := ⟨((-203,154,10),(-50,-50,-245),(146,197,-70)),1,4,11⟩
/-- Rotation entry 2857 in the three-prime certificates modulo 17. -/
def o17x2857 : Panels.Entry := ⟨((-181,142,-110),(-58,-194,-155),(170,85,-170)),4,1,11⟩
/-- Rotation entry 2858 in the three-prime certificates modulo 17. -/
def o17x2858 : Panels.Entry := ⟨((5,230,110),(-50,-107,226),(-250,26,-43)),1,6,6⟩
/-- Rotation entry 2859 in the three-prime certificates modulo 17. -/
def o17x2859 : Panels.Entry := ⟨((85,170,170),(142,-181,110),(194,58,-155)),4,4,12⟩
/-- Rotation entry 2860 in the three-prime certificates modulo 17. -/
def o17x2860 : Panels.Entry := ⟨((-85,238,34),(230,70,85),(-70,-59,238)),4,5,4⟩
/-- Rotation entry 2861 in the three-prime certificates modulo 17. -/
def o17x2861 : Panels.Entry := ⟨((139,70,202),(190,70,-155),(-98,235,-14)),1,2,6⟩
/-- Rotation entry 2862 in the three-prime certificates modulo 17. -/
def o17x2862 : Panels.Entry := ⟨((-155,70,-190),(14,-235,-98),(202,70,-139)),2,2,13⟩
/-- Rotation entry 2863 in the three-prime certificates modulo 17. -/
def o17x2863 : Panels.Entry := ⟨((85,230,70),(170,-5,-190),(-170,110,-155)),3,0,18⟩
/-- Rotation entry 2864 in the three-prime certificates modulo 17. -/
def o17x2864 : Panels.Entry := ⟨((-225,96,72),(-120,-180,-135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 2865 in the three-prime certificates modulo 17. -/
def o17x2865 : Panels.Entry := ⟨((-85,-34,-238),(-230,-62,91),(-70,245,-10)),1,6,8⟩
/-- Rotation entry 2866 in the three-prime certificates modulo 17. -/
def o17x2866 : Panels.Entry := ⟨((133,190,-106),(206,-70,133),(-70,155,190)),2,2,14⟩
/-- Rotation entry 2867 in the three-prime certificates modulo 17. -/
def o17x2867 : Panels.Entry := ⟨((-149,170,118),(82,-85,226),(190,170,-5)),3,2,3⟩
/-- Rotation entry 2868 in the three-prime certificates modulo 17. -/
def o17x2868 : Panels.Entry := ⟨((85,170,-170),(82,149,190),(-226,118,5)),3,4,16⟩
/-- Rotation entry 2869 in the three-prime certificates modulo 17. -/
def o17x2869 : Panels.Entry := ⟨((-149,170,-118),(-190,-170,-5),(82,-85,-226)),4,3,2⟩
/-- Rotation entry 2870 in the three-prime certificates modulo 17. -/
def o17x2870 : Panels.Entry := ⟨((-133,70,-206),(106,-190,-133),(190,155,-70)),4,3,6⟩
/-- Rotation entry 2871 in the three-prime certificates modulo 17. -/
def o17x2871 : Panels.Entry := ⟨((-85,170,170),(-70,-190,155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 2872 in the three-prime certificates modulo 17. -/
def o17x2872 : Panels.Entry := ⟨((85,142,-194),(170,-181,-58),(-170,-110,-155)),1,5,17⟩
/-- Rotation entry 2873 in the three-prime certificates modulo 17. -/
def o17x2873 : Panels.Entry := ⟨((-5,110,230),(-50,-226,107),(-250,43,-26)),4,5,6⟩
/-- Rotation entry 2874 in the three-prime certificates modulo 17. -/
def o17x2874 : Panels.Entry := ⟨((-245,70,-10),(-50,-197,-154),(-50,-146,203)),2,6,16⟩
/-- Rotation entry 2875 in the three-prime certificates modulo 17. -/
def o17x2875 : Panels.Entry := ⟨((-153,0,-204),(-180,120,135),(96,225,-72)),0,2,7⟩
/-- Rotation entry 2876 in the three-prime certificates modulo 17. -/
def o17x2876 : Panels.Entry := ⟨((135,12,-216),(180,135,120),(-120,216,-63)),0,6,7⟩
/-- Rotation entry 2877 in the three-prime certificates modulo 17. -/
def o17x2877 : Panels.Entry := ⟨((-155,110,170),(-70,-230,85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 2878 in the three-prime certificates modulo 17. -/
def o17x2878 : Panels.Entry := ⟨((-225,0,120),(-72,-204,-135),(-96,153,-180)),0,4,3⟩
/-- Rotation entry 2879 in the three-prime certificates modulo 17. -/
def o17x2879 : Panels.Entry := ⟨((-139,-70,-202),(98,-235,14),(190,70,-155)),1,2,6⟩
/-- Rotation entry 2880 in the three-prime certificates modulo 17. -/
def o17x2880 : Panels.Entry := ⟨((-107,226,50),(-230,-110,5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 2881 in the three-prime certificates modulo 17. -/
def o17x2881 : Panels.Entry := ⟨((-231,108,0),(108,231,0),(0,0,-255)),0,4,1⟩
/-- Rotation entry 2882 in the three-prime certificates modulo 17. -/
def o17x2882 : Panels.Entry := ⟨((85,238,34),(-230,91,-62),(70,10,-245)),1,5,8⟩
/-- Rotation entry 2883 in the three-prime certificates modulo 17. -/
def o17x2883 : Panels.Entry := ⟨((-135,-120,-180),(-120,-135,180),(-180,180,15)),0,0,14⟩
/-- Rotation entry 2884 in the three-prime certificates modulo 17. -/
def o17x2884 : Panels.Entry := ⟨((-135,-72,-204),(120,-225,0),(-180,-96,153)),0,6,1⟩
/-- Rotation entry 2885 in the three-prime certificates modulo 17. -/
def o17x2885 : Panels.Entry := ⟨((5,230,-110),(170,-85,-170),(190,70,155)),2,0,5⟩
/-- Rotation entry 2886 in the three-prime certificates modulo 17. -/
def o17x2886 : Panels.Entry := ⟨((-155,170,-110),(-190,-170,5),(-70,85,230)),3,0,3⟩
/-- Rotation entry 2887 in the three-prime certificates modulo 17. -/
def o17x2887 : Panels.Entry := ⟨((85,170,170),(230,-5,-110),(-70,190,-155)),4,0,15⟩
/-- Rotation entry 2888 in the three-prime certificates modulo 17. -/
def o17x2888 : Panels.Entry := ⟨((-153,180,96),(-204,-135,-72),(0,-120,225)),0,2,17⟩
/-- Rotation entry 2889 in the three-prime certificates modulo 17. -/
def o17x2889 : Panels.Entry := ⟨((85,226,-82),(170,5,190),(-170,118,149)),2,5,18⟩
/-- Rotation entry 2890 in the three-prime certificates modulo 17. -/
def o17x2890 : Panels.Entry := ⟨((-5,254,22),(110,22,-229),(230,-5,110)),3,5,16⟩
/-- Rotation entry 2891 in the three-prime certificates modulo 17. -/
def o17x2891 : Panels.Entry := ⟨((-5,170,190),(230,85,-70),(-110,170,-155)),3,0,2⟩
/-- Rotation entry 2892 in the three-prime certificates modulo 17. -/
def o17x2892 : Panels.Entry := ⟨((155,-110,170),(194,142,-85),(-58,181,170)),3,1,1⟩
/-- Rotation entry 2893 in the three-prime certificates modulo 17. -/
def o17x2893 : Panels.Entry := ⟨((-5,250,50),(170,-34,187),(190,37,-166)),2,6,12⟩
/-- Rotation entry 2894 in the three-prime certificates modulo 17. -/
def o17x2894 : Panels.Entry := ⟨((153,-204,0),(96,72,225),(-180,-135,120)),0,4,8⟩
/-- Rotation entry 2895 in the three-prime certificates modulo 17. -/
def o17x2895 : Panels.Entry := ⟨((-5,-50,-250),(230,107,-26),(110,-226,43)),2,6,10⟩
/-- Rotation entry 2896 in the three-prime certificates modulo 17. -/
def o17x2896 : Panels.Entry := ⟨((155,-202,-14),(190,139,98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 2897 in the three-prime certificates modulo 17. -/
def o17x2897 : Panels.Entry := ⟨((187,-34,-170),(166,-37,190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 2898 in the three-prime certificates modulo 17. -/
def o17x2898 : Panels.Entry := ⟨((107,-50,-226),(230,-5,110),(-26,-250,43)),3,3,16⟩
/-- Rotation entry 2899 in the three-prime certificates modulo 17. -/
def o17x2899 : Panels.Entry := ⟨((187,-166,-50),(170,190,5),(34,-37,250)),3,4,17⟩
/-- Rotation entry 2900 in the three-prime certificates modulo 17. -/
def o17x2900 : Panels.Entry := ⟨((-85,-170,-170),(-142,-110,181),(194,-155,58)),4,3,15⟩
/-- Rotation entry 2901 in the three-prime certificates modulo 17. -/
def o17x2901 : Panels.Entry := ⟨((197,-146,70),(-50,50,245),(-154,-203,10)),4,4,14⟩
/-- Rotation entry 2902 in the three-prime certificates modulo 17. -/
def o17x2902 : Panels.Entry := ⟨((155,-170,-110),(110,187,-134),(170,34,187)),4,5,2⟩
/-- Rotation entry 2903 in the three-prime certificates modulo 17. -/
def o17x2903 : Panels.Entry := ⟨((-85,-194,142),(170,58,181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 2904 in the three-prime certificates modulo 17. -/
def o17x2904 : Panels.Entry := ⟨((59,-238,70),(238,34,-85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 2905 in the three-prime certificates modulo 17. -/
def o17x2905 : Panels.Entry := ⟨((85,-230,-70),(-34,-85,238),(238,70,59)),2,2,18⟩
/-- Rotation entry 2906 in the three-prime certificates modulo 17. -/
def o17x2906 : Panels.Entry := ⟨((-149,-170,-118),(-190,170,-5),(-82,-85,226)),2,3,2⟩
/-- Rotation entry 2907 in the three-prime certificates modulo 17. -/
def o17x2907 : Panels.Entry := ⟨((-197,-50,-154),(-146,-50,203),(70,-245,-10)),2,3,7⟩
/-- Rotation entry 2908 in the three-prime certificates modulo 17. -/
def o17x2908 : Panels.Entry := ⟨((85,34,-238),(70,238,59),(-230,85,-70)),2,5,3⟩
/-- Rotation entry 2909 in the three-prime certificates modulo 17. -/
def o17x2909 : Panels.Entry := ⟨((85,-194,-142),(170,155,-110),(170,-58,181)),2,5,17⟩
/-- Rotation entry 2910 in the three-prime certificates modulo 17. -/
def o17x2910 : Panels.Entry := ⟨((-153,0,-204),(-96,-225,72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 2911 in the three-prime certificates modulo 17. -/
def o17x2911 : Panels.Entry := ⟨((-85,34,-238),(70,245,10),(-230,62,91)),3,5,6⟩
/-- Rotation entry 2912 in the three-prime certificates modulo 17. -/
def o17x2912 : Panels.Entry := ⟨((153,-96,180),(204,72,-135),(0,-225,-120)),0,1,17⟩
/-- Rotation entry 2913 in the three-prime certificates modulo 17. -/
def o17x2913 : Panels.Entry := ⟨((-85,34,-238),(230,-62,-91),(-70,-245,-10)),3,5,6⟩
/-- Rotation entry 2914 in the three-prime certificates modulo 17. -/
def o17x2914 : Panels.Entry := ⟨((-85,-170,170),(-170,-85,-170),(170,-170,-85)),3,0,0⟩
/-- Rotation entry 2915 in the three-prime certificates modulo 17. -/
def o17x2915 : Panels.Entry := ⟨((-15,-180,180),(-252,36,15),(-36,-177,-180)),0,4,6⟩
/-- Rotation entry 2916 in the three-prime certificates modulo 17. -/
def o17x2916 : Panels.Entry := ⟨((85,-230,-70),(34,85,-238),(238,70,59)),2,2,18⟩
/-- Rotation entry 2917 in the three-prime certificates modulo 17. -/
def o17x2917 : Panels.Entry := ⟨((5,-170,190),(118,170,149),(226,-85,-82)),4,2,3⟩
/-- Rotation entry 2918 in the three-prime certificates modulo 17. -/
def o17x2918 : Panels.Entry := ⟨((37,-166,-190),(-250,-50,-5),(34,-187,170)),4,4,16⟩
/-- Rotation entry 2919 in the three-prime certificates modulo 17. -/
def o17x2919 : Panels.Entry := ⟨((-225,0,-120),(-96,153,180),(-72,-204,135)),0,4,2⟩
/-- Rotation entry 2920 in the three-prime certificates modulo 17. -/
def o17x2920 : Panels.Entry := ⟨((-15,-180,-180),(36,177,-180),(252,-36,15)),0,4,5⟩
/-- Rotation entry 2921 in the three-prime certificates modulo 17. -/
def o17x2921 : Panels.Entry := ⟨((-235,-98,14),(70,-139,202),(70,-190,-155)),3,6,16⟩
/-- Rotation entry 2922 in the three-prime certificates modulo 17. -/
def o17x2922 : Panels.Entry := ⟨((5,-110,-230),(-22,229,-110),(-254,-22,5)),4,1,6⟩
/-- Rotation entry 2923 in the three-prime certificates modulo 17. -/
def o17x2923 : Panels.Entry := ⟨((-107,-226,50),(26,43,250),(230,-110,-5)),4,1,12⟩
/-- Rotation entry 2924 in the three-prime certificates modulo 17. -/
def o17x2924 : Panels.Entry := ⟨((37,-190,-166),(34,170,-187),(250,5,50)),4,3,14⟩
/-- Rotation entry 2925 in the three-prime certificates modulo 17. -/
def o17x2925 : Panels.Entry := ⟨((5,-230,-110),(250,26,-43),(50,-107,226)),4,6,7⟩
/-- Rotation entry 2926 in the three-prime certificates modulo 17. -/
def o17x2926 : Panels.Entry := ⟨((155,-170,110),(70,-85,-230),(-190,-170,5)),3,0,3⟩
/-- Rotation entry 2927 in the three-prime certificates modulo 17. -/
def o17x2927 : Panels.Entry := ⟨((39,-252,0),(0,0,255),(252,39,0)),0,4,4⟩
/-- Rotation entry 2928 in the three-prime certificates modulo 17. -/
def o17x2928 : Panels.Entry := ⟨((135,-180,120),(72,-96,-225),(-204,-153,0)),0,4,10⟩
/-- Rotation entry 2929 in the three-prime certificates modulo 17. -/
def o17x2929 : Panels.Entry := ⟨((149,-118,-170),(190,-5,170),(-82,-226,85)),2,1,4⟩
/-- Rotation entry 2930 in the three-prime certificates modulo 17. -/
def o17x2930 : Panels.Entry := ⟨((197,-154,-50),(-70,-10,-245),(-146,-203,50)),2,1,7⟩
/-- Rotation entry 2931 in the three-prime certificates modulo 17. -/
def o17x2931 : Panels.Entry := ⟨((43,-226,110),(250,50,5),(-26,107,230)),4,1,16⟩
/-- Rotation entry 2932 in the three-prime certificates modulo 17. -/
def o17x2932 : Panels.Entry := ⟨((-85,-230,70),(-238,91,10),(34,62,245)),4,1,17⟩
/-- Rotation entry 2933 in the three-prime certificates modulo 17. -/
def o17x2933 : Panels.Entry := ⟨((85,-226,-82),(170,-5,190),(170,118,-149)),4,6,17⟩
/-- Rotation entry 2934 in the three-prime certificates modulo 17. -/
def o17x2934 : Panels.Entry := ⟨((-155,-58,194),(-170,170,-85),(-110,-181,-142)),4,6,6⟩
/-- Rotation entry 2935 in the three-prime certificates modulo 17. -/
def o17x2935 : Panels.Entry := ⟨((-235,70,-70),(-70,10,245),(-70,-245,-10)),3,0,6⟩
/-- Rotation entry 2936 in the three-prime certificates modulo 17. -/
def o17x2936 : Panels.Entry := ⟨((85,-238,34),(170,34,-187),(170,85,170)),3,6,0⟩
/-- Rotation entry 2937 in the three-prime certificates modulo 17. -/
def o17x2937 : Panels.Entry := ⟨((-155,-58,194),(110,181,142),(170,-170,85)),4,6,6⟩
/-- Rotation entry 2938 in the three-prime certificates modulo 17. -/
def o17x2938 : Panels.Entry := ⟨((-85,-170,170),(-230,110,-5),(70,155,190)),3,0,11⟩
/-- Rotation entry 2939 in the three-prime certificates modulo 17. -/
def o17x2939 : Panels.Entry := ⟨((91,-10,-238),(230,70,85),(62,-245,34)),4,3,4⟩
/-- Rotation entry 2940 in the three-prime certificates modulo 17. -/
def o17x2940 : Panels.Entry := ⟨((135,12,-216),(120,-216,63),(-180,-135,-120)),0,6,7⟩
/-- Rotation entry 2941 in the three-prime certificates modulo 17. -/
def o17x2941 : Panels.Entry := ⟨((85,-70,-230),(34,245,-62),(-238,10,-91)),3,3,17⟩
/-- Rotation entry 2942 in the three-prime certificates modulo 17. -/
def o17x2942 : Panels.Entry := ⟨((-85,-230,-70),(238,-70,-59),(34,-85,238)),3,3,18⟩
/-- Rotation entry 2943 in the three-prime certificates modulo 17. -/
def o17x2943 : Panels.Entry := ⟨((-245,50,-50),(10,203,154),(70,146,-197)),3,5,7⟩
/-- Rotation entry 2944 in the three-prime certificates modulo 17. -/
def o17x2944 : Panels.Entry := ⟨((-197,50,-154),(70,245,-10),(-146,50,203)),4,3,5⟩
/-- Rotation entry 2945 in the three-prime certificates modulo 17. -/
def o17x2945 : Panels.Entry := ⟨((-85,-82,226),(-170,190,5),(-170,-149,-118)),2,6,17⟩
/-- Rotation entry 2946 in the three-prime certificates modulo 17. -/
def o17x2946 : Panels.Entry := ⟨((-155,-190,70),(-190,106,-133),(-70,133,206)),3,6,10⟩
/-- Rotation entry 2947 in the three-prime certificates modulo 17. -/
def o17x2947 : Panels.Entry := ⟨((5,-226,-118),(190,82,-149),(170,-85,170)),1,5,14⟩
/-- Rotation entry 2948 in the three-prime certificates modulo 17. -/
def o17x2948 : Panels.Entry := ⟨((5,-226,118),(170,-85,-170),(190,82,149)),2,6,13⟩
/-- Rotation entry 2949 in the three-prime certificates modulo 17. -/
def o17x2949 : Panels.Entry := ⟨((-43,-26,250),(226,107,50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 2950 in the three-prime certificates modulo 17. -/
def o17x2950 : Panels.Entry := ⟨((-177,-180,-36),(36,15,-252),(-180,180,-15)),0,2,13⟩
/-- Rotation entry 2951 in the three-prime certificates modulo 17. -/
def o17x2951 : Panels.Entry := ⟨((-135,72,204),(-180,96,-153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 2952 in the three-prime certificates modulo 17. -/
def o17x2952 : Panels.Entry := ⟨((15,36,252),(-180,180,-15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 2953 in the three-prime certificates modulo 17. -/
def o17x2953 : Panels.Entry := ⟨((149,-118,170),(190,-5,-170),(82,226,85)),1,1,4⟩
/-- Rotation entry 2954 in the three-prime certificates modulo 17. -/
def o17x2954 : Panels.Entry := ⟨((107,26,230),(226,43,-110),(50,-250,5)),1,1,5⟩
/-- Rotation entry 2955 in the three-prime certificates modulo 17. -/
def o17x2955 : Panels.Entry := ⟨((197,-154,50),(146,203,50),(-70,-10,245)),1,1,8⟩
/-- Rotation entry 2956 in the three-prime certificates modulo 17. -/
def o17x2956 : Panels.Entry := ⟨((187,-170,34),(110,155,170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 2957 in the three-prime certificates modulo 17. -/
def o17x2957 : Panels.Entry := ⟨((107,-226,50),(26,-43,-250),(230,110,5)),1,4,13⟩
/-- Rotation entry 2958 in the three-prime certificates modulo 17. -/
def o17x2958 : Panels.Entry := ⟨((5,50,250),(190,166,-37),(170,-187,34)),2,5,10⟩
/-- Rotation entry 2959 in the three-prime certificates modulo 17. -/
def o17x2959 : Panels.Entry := ⟨((-85,-238,34),(70,-59,-238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 2960 in the three-prime certificates modulo 17. -/
def o17x2960 : Panels.Entry := ⟨((37,-250,34),(166,50,187),(190,5,-170)),3,3,1⟩
/-- Rotation entry 2961 in the three-prime certificates modulo 17. -/
def o17x2961 : Panels.Entry := ⟨((107,-26,230),(50,250,5),(-226,43,110)),3,4,7⟩
/-- Rotation entry 2962 in the three-prime certificates modulo 17. -/
def o17x2962 : Panels.Entry := ⟨((139,-202,-70),(190,155,-70),(98,-14,235)),4,4,6⟩
/-- Rotation entry 2963 in the three-prime certificates modulo 17. -/
def o17x2963 : Panels.Entry := ⟨((-135,-120,180),(-120,-135,-180),(180,-180,15)),0,0,13⟩
/-- Rotation entry 2964 in the three-prime certificates modulo 17. -/
def o17x2964 : Panels.Entry := ⟨((133,-106,190),(-70,190,155),(206,133,-70)),3,1,16⟩
/-- Rotation entry 2965 in the three-prime certificates modulo 17. -/
def o17x2965 : Panels.Entry := ⟨((-245,-10,70),(70,-70,235),(-10,-245,-70)),3,0,14⟩
/-- Rotation entry 2966 in the three-prime certificates modulo 17. -/
def o17x2966 : Panels.Entry := ⟨((-149,82,190),(118,226,-5),(170,-85,170)),1,4,6⟩
/-- Rotation entry 2967 in the three-prime certificates modulo 17. -/
def o17x2967 : Panels.Entry := ⟨((-155,70,190),(-70,206,-133),(-190,-133,-106)),1,6,14⟩
/-- Rotation entry 2968 in the three-prime certificates modulo 17. -/
def o17x2968 : Panels.Entry := ⟨((-85,-170,170),(226,-118,-5),(82,149,190)),3,4,16⟩
/-- Rotation entry 2969 in the three-prime certificates modulo 17. -/
def o17x2969 : Panels.Entry := ⟨((-245,-50,-50),(-10,203,-154),(-70,146,197)),1,6,5⟩
/-- Rotation entry 2970 in the three-prime certificates modulo 17. -/
def o17x2970 : Panels.Entry := ⟨((-59,-238,-70),(238,-34,-85),(-70,85,-230)),4,4,2⟩
/-- Rotation entry 2971 in the three-prime certificates modulo 17. -/
def o17x2971 : Panels.Entry := ⟨((-5,-190,170),(250,-37,-34),(50,166,187)),4,6,4⟩
/-- Rotation entry 2972 in the three-prime certificates modulo 17. -/
def o17x2972 : Panels.Entry := ⟨((-5,-230,110),(22,-110,-229),(254,5,22)),2,2,5⟩
/-- Rotation entry 2973 in the three-prime certificates modulo 17. -/
def o17x2973 : Panels.Entry := ⟨((-155,-110,-170),(58,181,-170),(194,-142,-85)),1,4,4⟩
/-- Rotation entry 2974 in the three-prime certificates modulo 17. -/
def o17x2974 : Panels.Entry := ⟨((-155,-70,-190),(14,235,-98),(-202,70,139)),4,2,11⟩
/-- Rotation entry 2975 in the three-prime certificates modulo 17. -/
def o17x2975 : Panels.Entry := ⟨((5,-190,170),(-230,70,85),(-110,-155,-170)),1,0,1⟩
/-- Rotation entry 2976 in the three-prime certificates modulo 17. -/
def o17x2976 : Panels.Entry := ⟨((5,-190,-170),(110,155,-170),(-230,70,-85)),2,0,1⟩
/-- Rotation entry 2977 in the three-prime certificates modulo 17. -/
def o17x2977 : Panels.Entry := ⟨((139,-202,70),(-98,14,235),(-190,-155,-70)),3,4,5⟩
/-- Rotation entry 2978 in the three-prime certificates modulo 17. -/
def o17x2978 : Panels.Entry := ⟨((-177,-180,36),(180,-180,-15),(-36,-15,-252)),0,3,14⟩
/-- Rotation entry 2979 in the three-prime certificates modulo 17. -/
def o17x2979 : Panels.Entry := ⟨((-91,-62,230),(238,-34,85),(10,245,70)),3,4,14⟩
/-- Rotation entry 2980 in the three-prime certificates modulo 17. -/
def o17x2980 : Panels.Entry := ⟨((-231,0,108),(-108,0,-231),(0,255,0)),0,3,2⟩
/-- Rotation entry 2981 in the three-prime certificates modulo 17. -/
def o17x2981 : Panels.Entry := ⟨((-149,-118,-170),(82,-226,85),(-190,-5,170)),3,4,1⟩
/-- Rotation entry 2982 in the three-prime certificates modulo 17. -/
def o17x2982 : Panels.Entry := ⟨((-135,120,180),(-72,-225,96),(204,0,153)),0,3,11⟩
/-- Rotation entry 2983 in the three-prime certificates modulo 17. -/
def o17x2983 : Panels.Entry := ⟨((-59,70,238),(-238,-85,-34),(70,-230,85)),1,2,4⟩
/-- Rotation entry 2984 in the three-prime certificates modulo 17. -/
def o17x2984 : Panels.Entry := ⟨((-43,26,250),(-226,107,-50),(-110,-230,5)),2,1,13⟩
/-- Rotation entry 2985 in the three-prime certificates modulo 17. -/
def o17x2985 : Panels.Entry := ⟨((187,166,50),(170,-190,-5),(-34,-37,250)),2,1,17⟩
/-- Rotation entry 2986 in the three-prime certificates modulo 17. -/
def o17x2986 : Panels.Entry := ⟨((5,170,190),(-118,170,-149),(-226,-85,82)),2,2,3⟩
/-- Rotation entry 2987 in the three-prime certificates modulo 17. -/
def o17x2987 : Panels.Entry := ⟨((43,250,26),(-226,50,-107),(-110,-5,230)),2,3,15⟩
/-- Rotation entry 2988 in the three-prime certificates modulo 17. -/
def o17x2988 : Panels.Entry := ⟨((155,194,58),(-110,142,-181),(-170,85,170)),2,6,5⟩
/-- Rotation entry 2989 in the three-prime certificates modulo 17. -/
def o17x2989 : Panels.Entry := ⟨((-43,-110,226),(-250,-5,-50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 2990 in the three-prime certificates modulo 17. -/
def o17x2990 : Panels.Entry := ⟨((-153,0,204),(-96,-225,-72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 2991 in the three-prime certificates modulo 17. -/
def o17x2991 : Panels.Entry := ⟨((-153,204,0),(180,135,-120),(96,72,225)),0,4,8⟩
/-- Rotation entry 2992 in the three-prime certificates modulo 17. -/
def o17x2992 : Panels.Entry := ⟨((-37,-190,166),(-250,5,-50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 2993 in the three-prime certificates modulo 17. -/
def o17x2993 : Panels.Entry := ⟨((187,170,34),(134,-110,-187),(-110,155,-170)),3,3,4⟩
/-- Rotation entry 2994 in the three-prime certificates modulo 17. -/
def o17x2994 : Panels.Entry := ⟨((5,-190,170),(-230,70,85),(110,155,170)),1,0,1⟩
/-- Rotation entry 2995 in the three-prime certificates modulo 17. -/
def o17x2995 : Panels.Entry := ⟨((85,-170,170),(-82,-190,-149),(-226,5,118)),2,3,14⟩
/-- Rotation entry 2996 in the three-prime certificates modulo 17. -/
def o17x2996 : Panels.Entry := ⟨((-245,62,34),(-10,91,-238),(70,230,85)),3,6,1⟩
/-- Rotation entry 2997 in the three-prime certificates modulo 17. -/
def o17x2997 : Panels.Entry := ⟨((187,34,170),(-110,-170,155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 2998 in the three-prime certificates modulo 17. -/
def o17x2998 : Panels.Entry := ⟨((37,-34,250),(190,170,-5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 2999 in the three-prime certificates modulo 17. -/
def o17x2999 : Panels.Entry := ⟨((-139,-98,190),(-70,235,70),(202,14,155)),4,4,10⟩
/-- Rotation entry 3000 in the three-prime certificates modulo 17. -/
def o17x3000 : Panels.Entry := ⟨((59,-70,238),(-238,-85,34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 3001 in the three-prime certificates modulo 17. -/
def o17x3001 : Panels.Entry := ⟨((-37,-190,166),(250,-5,50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 3002 in the three-prime certificates modulo 17. -/
def o17x3002 : Panels.Entry := ⟨((-5,-110,230),(254,-22,-5),(22,229,110)),2,4,8⟩
/-- Rotation entry 3003 in the three-prime certificates modulo 17. -/
def o17x3003 : Panels.Entry := ⟨((155,-110,170),(58,-181,-170),(-194,-142,85)),3,1,1⟩
/-- Rotation entry 3004 in the three-prime certificates modulo 17. -/
def o17x3004 : Panels.Entry := ⟨((5,-230,110),(-254,5,22),(22,110,229)),3,3,8⟩
/-- Rotation entry 3005 in the three-prime certificates modulo 17. -/
def o17x3005 : Panels.Entry := ⟨((155,58,194),(110,181,-142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 3006 in the three-prime certificates modulo 17. -/
def o17x3006 : Panels.Entry := ⟨((85,-82,226),(170,-149,-118),(-170,-190,-5)),3,6,17⟩
/-- Rotation entry 3007 in the three-prime certificates modulo 17. -/
def o17x3007 : Panels.Entry := ⟨((-85,34,238),(-70,238,-59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 3008 in the three-prime certificates modulo 17. -/
def o17x3008 : Panels.Entry := ⟨((-39,0,252),(0,255,0),(-252,0,-39)),0,3,3⟩
/-- Rotation entry 3009 in the three-prime certificates modulo 17. -/
def o17x3009 : Panels.Entry := ⟨((-135,-204,72),(180,-153,-96),(120,0,225)),0,6,3⟩
/-- Rotation entry 3010 in the three-prime certificates modulo 17. -/
def o17x3010 : Panels.Entry := ⟨((225,-120,0),(96,180,-153),(72,135,204)),0,3,4⟩
/-- Rotation entry 3011 in the three-prime certificates modulo 17. -/
def o17x3011 : Panels.Entry := ⟨((153,-180,96),(0,-120,-225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 3012 in the three-prime certificates modulo 17. -/
def o17x3012 : Panels.Entry := ⟨((85,142,194),(-170,181,-58),(-170,-110,155)),2,6,18⟩
/-- Rotation entry 3013 in the three-prime certificates modulo 17. -/
def o17x3013 : Panels.Entry := ⟨((-5,-50,250),(170,-187,-34),(-190,-166,-37)),1,6,9⟩
/-- Rotation entry 3014 in the three-prime certificates modulo 17. -/
def o17x3014 : Panels.Entry := ⟨((-245,50,50),(-70,-146,-197),(-10,-203,154)),4,6,8⟩
/-- Rotation entry 3015 in the three-prime certificates modulo 17. -/
def o17x3015 : Panels.Entry := ⟨((-139,-70,202),(190,70,155),(-98,235,14)),2,3,5⟩
/-- Rotation entry 3016 in the three-prime certificates modulo 17. -/
def o17x3016 : Panels.Entry := ⟨((149,-118,170),(-82,-226,-85),(-190,5,170)),1,1,4⟩
/-- Rotation entry 3017 in the three-prime certificates modulo 17. -/
def o17x3017 : Panels.Entry := ⟨((85,-194,142),(-170,-155,-110),(-170,58,181)),1,6,18⟩
/-- Rotation entry 3018 in the three-prime certificates modulo 17. -/
def o17x3018 : Panels.Entry := ⟨((-197,-70,146),(-154,10,-203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 3019 in the three-prime certificates modulo 17. -/
def o17x3019 : Panels.Entry := ⟨((85,82,226),(170,149,-118),(170,-190,5)),1,5,18⟩
/-- Rotation entry 3020 in the three-prime certificates modulo 17. -/
def o17x3020 : Panels.Entry := ⟨((59,70,238),(238,-85,-34),(70,230,-85)),4,3,1⟩
/-- Rotation entry 3021 in the three-prime certificates modulo 17. -/
def o17x3021 : Panels.Entry := ⟨((-197,70,-146),(-50,-245,-50),(154,10,-203)),1,2,9⟩
/-- Rotation entry 3022 in the three-prime certificates modulo 17. -/
def o17x3022 : Panels.Entry := ⟨((-133,-106,-190),(-206,133,70),(70,190,-155)),1,4,10⟩
/-- Rotation entry 3023 in the three-prime certificates modulo 17. -/
def o17x3023 : Panels.Entry := ⟨((-85,-82,-226),(-170,190,-5),(170,149,-118)),1,5,18⟩
/-- Rotation entry 3024 in the three-prime certificates modulo 17. -/
def o17x3024 : Panels.Entry := ⟨((-85,-70,-230),(-238,59,70),(34,238,-85)),2,4,17⟩
/-- Rotation entry 3025 in the three-prime certificates modulo 17. -/
def o17x3025 : Panels.Entry := ⟨((5,230,-110),(50,107,226),(250,-26,-43)),2,5,5⟩
/-- Rotation entry 3026 in the three-prime certificates modulo 17. -/
def o17x3026 : Panels.Entry := ⟨((-37,166,-190),(-34,187,170),(-250,-50,5)),3,4,15⟩
/-- Rotation entry 3027 in the three-prime certificates modulo 17. -/
def o17x3027 : Panels.Entry := ⟨((-181,110,-142),(58,-155,-194),(170,170,-85)),1,3,16⟩
/-- Rotation entry 3028 in the three-prime certificates modulo 17. -/
def o17x3028 : Panels.Entry := ⟨((43,250,-26),(110,5,230),(-226,50,107)),1,2,16⟩
/-- Rotation entry 3029 in the three-prime certificates modulo 17. -/
def o17x3029 : Panels.Entry := ⟨((107,50,-226),(230,5,110),(26,-250,-43)),1,3,10⟩
/-- Rotation entry 3030 in the three-prime certificates modulo 17. -/
def o17x3030 : Panels.Entry := ⟨((-155,-170,-110),(-190,170,5),(70,85,-230)),1,0,3⟩
/-- Rotation entry 3031 in the three-prime certificates modulo 17. -/
def o17x3031 : Panels.Entry := ⟨((-133,-70,-206),(-106,-190,133),(-190,155,70)),2,3,8⟩
/-- Rotation entry 3032 in the three-prime certificates modulo 17. -/
def o17x3032 : Panels.Entry := ⟨((5,110,-230),(22,229,110),(-254,22,5)),2,4,8⟩
/-- Rotation entry 3033 in the three-prime certificates modulo 17. -/
def o17x3033 : Panels.Entry := ⟨((-43,-110,-226),(-250,-5,50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 3034 in the three-prime certificates modulo 17. -/
def o17x3034 : Panels.Entry := ⟨((-135,-72,-204),(-120,225,0),(-180,-96,153)),0,6,1⟩
/-- Rotation entry 3035 in the three-prime certificates modulo 17. -/
def o17x3035 : Panels.Entry := ⟨((225,72,-96),(120,-135,180),(0,-204,-153)),0,6,11⟩
/-- Rotation entry 3036 in the three-prime certificates modulo 17. -/
def o17x3036 : Panels.Entry := ⟨((155,-190,-70),(-14,-98,235),(-202,-139,-70)),1,4,16⟩
/-- Rotation entry 3037 in the three-prime certificates modulo 17. -/
def o17x3037 : Panels.Entry := ⟨((85,-34,-238),(-70,238,-59),(-230,-85,-70)),4,6,3⟩
/-- Rotation entry 3038 in the three-prime certificates modulo 17. -/
def o17x3038 : Panels.Entry := ⟨((245,-70,10),(50,146,-203),(-50,-197,-154)),2,6,16⟩
/-- Rotation entry 3039 in the three-prime certificates modulo 17. -/
def o17x3039 : Panels.Entry := ⟨((229,-110,22),(110,230,5),(22,-5,-254)),1,2,14⟩
/-- Rotation entry 3040 in the three-prime certificates modulo 17. -/
def o17x3040 : Panels.Entry := ⟨((-235,-70,-70),(-14,-155,202),(98,-190,-139)),1,3,8⟩
/-- Rotation entry 3041 in the three-prime certificates modulo 17. -/
def o17x3041 : Panels.Entry := ⟨((-197,-154,-50),(146,-203,50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 3042 in the three-prime certificates modulo 17. -/
def o17x3042 : Panels.Entry := ⟨((5,-170,-190),(-250,34,-37),(-50,-187,166)),3,6,2⟩
/-- Rotation entry 3043 in the three-prime certificates modulo 17. -/
def o17x3043 : Panels.Entry := ⟨((-225,0,-120),(72,204,-135),(96,-153,-180)),0,4,2⟩
/-- Rotation entry 3044 in the three-prime certificates modulo 17. -/
def o17x3044 : Panels.Entry := ⟨((15,-36,-252),(180,-177,36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 3045 in the three-prime certificates modulo 17. -/
def o17x3045 : Panels.Entry := ⟨((-187,170,-34),(-166,-190,-37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 3046 in the three-prime certificates modulo 17. -/
def o17x3046 : Panels.Entry := ⟨((-149,190,-82),(170,170,85),(118,-5,-226)),2,2,8⟩
/-- Rotation entry 3047 in the three-prime certificates modulo 17. -/
def o17x3047 : Panels.Entry := ⟨((-187,-34,-170),(-110,-170,155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 3048 in the three-prime certificates modulo 17. -/
def o17x3048 : Panels.Entry := ⟨((-155,190,-70),(70,133,206),(190,106,-133)),2,6,15⟩
/-- Rotation entry 3049 in the three-prime certificates modulo 17. -/
def o17x3049 : Panels.Entry := ⟨((-197,-70,-146),(50,-245,50),(154,-10,-203)),3,2,15⟩
/-- Rotation entry 3050 in the three-prime certificates modulo 17. -/
def o17x3050 : Panels.Entry := ⟨((-43,-226,-110),(250,-50,5),(26,107,-230)),2,4,10⟩
/-- Rotation entry 3051 in the three-prime certificates modulo 17. -/
def o17x3051 : Panels.Entry := ⟨((-235,-98,14),(-70,190,155),(-70,139,-202)),3,6,16⟩
/-- Rotation entry 3052 in the three-prime certificates modulo 17. -/
def o17x3052 : Panels.Entry := ⟨((-85,-230,-70),(170,-5,-190),(-170,110,-155)),3,0,18⟩
/-- Rotation entry 3053 in the three-prime certificates modulo 17. -/
def o17x3053 : Panels.Entry := ⟨((15,180,-180),(-36,180,177),(-252,-15,-36)),0,2,6⟩
/-- Rotation entry 3054 in the three-prime certificates modulo 17. -/
def o17x3054 : Panels.Entry := ⟨((-235,98,14),(-70,-139,-202),(70,190,-155)),1,5,10⟩
/-- Rotation entry 3055 in the three-prime certificates modulo 17. -/
def o17x3055 : Panels.Entry := ⟨((-149,82,-190),(170,-85,-170),(-118,-226,-5)),2,4,5⟩
/-- Rotation entry 3056 in the three-prime certificates modulo 17. -/
def o17x3056 : Panels.Entry := ⟨((-5,254,22),(110,22,-229),(-230,5,-110)),3,5,16⟩
/-- Rotation entry 3057 in the three-prime certificates modulo 17. -/
def o17x3057 : Panels.Entry := ⟨((155,70,-190),(170,85,170),(-110,230,-5)),3,0,12⟩
/-- Rotation entry 3058 in the three-prime certificates modulo 17. -/
def o17x3058 : Panels.Entry := ⟨((-85,-238,34),(230,-70,85),(70,-59,-238)),2,6,1⟩
/-- Rotation entry 3059 in the three-prime certificates modulo 17. -/
def o17x3059 : Panels.Entry := ⟨((-43,-26,-250),(-110,230,-5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 3060 in the three-prime certificates modulo 17. -/
def o17x3060 : Panels.Entry := ⟨((-5,50,-250),(110,226,43),(230,-107,-26)),4,5,16⟩
/-- Rotation entry 3061 in the three-prime certificates modulo 17. -/
def o17x3061 : Panels.Entry := ⟨((-155,110,-170),(190,5,-170),(-70,-230,-85)),3,0,1⟩
/-- Rotation entry 3062 in the three-prime certificates modulo 17. -/
def o17x3062 : Panels.Entry := ⟨((-85,-70,-230),(-34,-238,85),(238,-59,-70)),2,4,17⟩
/-- Rotation entry 3063 in the three-prime certificates modulo 17. -/
def o17x3063 : Panels.Entry := ⟨((187,-170,34),(-34,-85,-238),(170,170,-85)),1,3,0⟩
/-- Rotation entry 3064 in the three-prime certificates modulo 17. -/
def o17x3064 : Panels.Entry := ⟨((85,238,34),(-170,85,-170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 3065 in the three-prime certificates modulo 17. -/
def o17x3065 : Panels.Entry := ⟨((85,170,170),(-238,34,85),(-34,187,-170)),4,4,0⟩
/-- Rotation entry 3066 in the three-prime certificates modulo 17. -/
def o17x3066 : Panels.Entry := ⟨((15,180,180),(-180,135,-120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 3067 in the three-prime certificates modulo 17. -/
def o17x3067 : Panels.Entry := ⟨((245,50,-50),(-50,-5,-250),(-50,250,5)),2,0,6⟩
/-- Rotation entry 3068 in the three-prime certificates modulo 17. -/
def o17x3068 : Panels.Entry := ⟨((85,70,230),(-170,-155,110),(170,-190,-5)),2,0,17⟩
/-- Rotation entry 3069 in the three-prime certificates modulo 17. -/
def o17x3069 : Panels.Entry := ⟨((155,-110,170),(-70,-230,-85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 3070 in the three-prime certificates modulo 17. -/
def o17x3070 : Panels.Entry := ⟨((155,190,-70),(-170,170,85),(110,-5,230)),3,0,10⟩
/-- Rotation entry 3071 in the three-prime certificates modulo 17. -/
def o17x3071 : Panels.Entry := ⟨((153,-96,180),(0,-225,-120),(204,72,-135)),0,1,17⟩
/-- Rotation entry 3072 in the three-prime certificates modulo 17. -/
def o17x3072 : Panels.Entry := ⟨((135,120,180),(-204,0,153),(-72,225,-96)),0,2,14⟩
/-- Rotation entry 3073 in the three-prime certificates modulo 17. -/
def o17x3073 : Panels.Entry := ⟨((225,-120,0),(-72,-135,-204),(96,180,-153)),0,3,4⟩
/-- Rotation entry 3074 in the three-prime certificates modulo 17. -/
def o17x3074 : Panels.Entry := ⟨((63,-120,216),(120,-180,-135),(216,135,12)),0,3,15⟩
/-- Rotation entry 3075 in the three-prime certificates modulo 17. -/
def o17x3075 : Panels.Entry := ⟨((153,180,96),(-204,135,72),(0,-120,225)),0,3,17⟩
/-- Rotation entry 3076 in the three-prime certificates modulo 17. -/
def o17x3076 : Panels.Entry := ⟨((231,-108,0),(0,0,-255),(108,231,0)),0,4,1⟩
/-- Rotation entry 3077 in the three-prime certificates modulo 17. -/
def o17x3077 : Panels.Entry := ⟨((63,216,120),(-216,-12,135),(120,-135,180)),0,4,11⟩
/-- Rotation entry 3078 in the three-prime certificates modulo 17. -/
def o17x3078 : Panels.Entry := ⟨((135,120,-180),(12,-216,-135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 3079 in the three-prime certificates modulo 17. -/
def o17x3079 : Panels.Entry := ⟨((135,72,204),(-180,-96,153),(120,-225,0)),0,6,1⟩
/-- Rotation entry 3080 in the three-prime certificates modulo 17. -/
def o17x3080 : Panels.Entry := ⟨((15,252,-36),(-180,36,177),(180,15,180)),0,6,9⟩
/-- Rotation entry 3081 in the three-prime certificates modulo 17. -/
def o17x3081 : Panels.Entry := ⟨((197,-154,50),(-70,-10,245),(146,203,50)),1,1,8⟩
/-- Rotation entry 3082 in the three-prime certificates modulo 17. -/
def o17x3082 : Panels.Entry := ⟨((91,10,238),(-230,70,85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 3083 in the three-prime certificates modulo 17. -/
def o17x3083 : Panels.Entry := ⟨((187,-50,166),(-34,-250,-37),(-170,-5,190)),1,2,17⟩
/-- Rotation entry 3084 in the three-prime certificates modulo 17. -/
def o17x3084 : Panels.Entry := ⟨((37,34,250),(-190,170,5),(166,187,-50)),1,4,3⟩
/-- Rotation entry 3085 in the three-prime certificates modulo 17. -/
def o17x3085 : Panels.Entry := ⟨((245,-10,-70),(-34,-238,-85),(62,-91,230)),1,4,12⟩
/-- Rotation entry 3086 in the three-prime certificates modulo 17. -/
def o17x3086 : Panels.Entry := ⟨((203,146,50),(-154,197,50),(10,70,-245)),1,4,15⟩
/-- Rotation entry 3087 in the three-prime certificates modulo 17. -/
def o17x3087 : Panels.Entry := ⟨((85,34,238),(-230,85,70),(70,238,-59)),1,6,2⟩
/-- Rotation entry 3088 in the three-prime certificates modulo 17. -/
def o17x3088 : Panels.Entry := ⟨((245,-34,62),(-10,-238,-91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 3089 in the three-prime certificates modulo 17. -/
def o17x3089 : Panels.Entry := ⟨((245,-10,-70),(-50,154,-197),(50,203,146)),1,6,12⟩
/-- Rotation entry 3090 in the three-prime certificates modulo 17. -/
def o17x3090 : Panels.Entry := ⟨((91,238,-10),(-62,34,245),(230,-85,70)),2,1,3⟩
/-- Rotation entry 3091 in the three-prime certificates modulo 17. -/
def o17x3091 : Panels.Entry := ⟨((37,250,-34),(-166,50,187),(190,-5,170)),2,2,4⟩
/-- Rotation entry 3092 in the three-prime certificates modulo 17. -/
def o17x3092 : Panels.Entry := ⟨((203,50,-146),(10,-245,-70),(154,-50,197)),2,2,11⟩
/-- Rotation entry 3093 in the three-prime certificates modulo 17. -/
def o17x3093 : Panels.Entry := ⟨((139,190,98),(-202,155,-14),(70,70,-235)),2,3,11⟩
/-- Rotation entry 3094 in the three-prime certificates modulo 17. -/
def o17x3094 : Panels.Entry := ⟨((187,170,34),(-166,190,-37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 3095 in the three-prime certificates modulo 17. -/
def o17x3095 : Panels.Entry := ⟨((235,14,-98),(-70,-155,-190),(-70,202,-139)),3,5,11⟩
/-- Rotation entry 3096 in the three-prime certificates modulo 17. -/
def o17x3096 : Panels.Entry := ⟨((245,70,10),(34,-85,-238),(-62,230,-91)),4,2,10⟩
/-- Rotation entry 3097 in the three-prime certificates modulo 17. -/
def o17x3097 : Panels.Entry := ⟨((85,-70,230),(-238,10,91),(34,245,62)),4,2,18⟩
/-- Rotation entry 3098 in the three-prime certificates modulo 17. -/
def o17x3098 : Panels.Entry := ⟨((91,230,62),(-10,70,-245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 3099 in the three-prime certificates modulo 17. -/
def o17x3099 : Panels.Entry := ⟨((245,-50,-50),(10,-154,203),(70,197,146)),4,5,8⟩
/-- Rotation entry 3100 in the three-prime certificates modulo 17. -/
def o17x3100 : Panels.Entry := ⟨((-5,230,110),(-50,107,-226),(250,26,-43)),4,6,7⟩
/-- Rotation entry 3101 in the three-prime certificates modulo 17. -/
def o17x3101 : Panels.Entry := ⟨((155,-14,202),(-190,-98,139),(-70,235,70)),4,6,10⟩
/-- Rotation entry 3102 in the three-prime certificates modulo 17. -/
def o17x3102 : Panels.Entry := ⟨((235,14,98),(70,-202,-139),(-70,-155,190)),4,6,12⟩
/-- Rotation entry 3103 in the three-prime certificates modulo 17. -/
def o17x3103 : Panels.Entry := ⟨((153,0,204),(204,0,-153),(0,255,0)),0,2,0⟩
/-- Rotation entry 3104 in the three-prime certificates modulo 17. -/
def o17x3104 : Panels.Entry := ⟨((255,0,0),(0,-204,153),(0,153,204)),0,5,0⟩
/-- Rotation entry 3105 in the three-prime certificates modulo 17. -/
def o17x3105 : Panels.Entry := ⟨((135,-120,180),(-180,-180,15),(-120,135,180)),0,0,12⟩
/-- Rotation entry 3106 in the three-prime certificates modulo 17. -/
def o17x3106 : Panels.Entry := ⟨((255,0,0),(0,120,-225),(0,225,120)),0,0,17⟩
/-- Rotation entry 3107 in the three-prime certificates modulo 17. -/
def o17x3107 : Panels.Entry := ⟨((245,-70,-10),(-10,-70,245),(70,235,70)),1,0,15⟩
/-- Rotation entry 3108 in the three-prime certificates modulo 17. -/
def o17x3108 : Panels.Entry := ⟨((245,-10,70),(-70,-70,235),(-10,245,70)),2,0,11⟩
/-- Rotation entry 3109 in the three-prime certificates modulo 17. -/
def o17x3109 : Panels.Entry := ⟨((-85,230,70),(170,110,-155),(170,5,190)),2,0,18⟩
/-- Rotation entry 3110 in the three-prime certificates modulo 17. -/
def o17x3110 : Panels.Entry := ⟨((245,-50,50),(-50,5,250),(50,250,5)),3,0,7⟩
/-- Rotation entry 3111 in the three-prime certificates modulo 17. -/
def o17x3111 : Panels.Entry := ⟨((85,170,-170),(-230,110,-5),(70,155,190)),3,0,11⟩
/-- Rotation entry 3112 in the three-prime certificates modulo 17. -/
def o17x3112 : Panels.Entry := ⟨((5,250,50),(50,-50,245),(250,5,-50)),3,0,13⟩
/-- Rotation entry 3113 in the three-prime certificates modulo 17. -/
def o17x3113 : Panels.Entry := ⟨((245,10,-70),(-10,-245,-70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 3114 in the three-prime certificates modulo 17. -/
def o17x3114 : Panels.Entry := ⟨((85,230,70),(-170,5,190),(-170,110,-155)),3,0,18⟩
/-- Rotation entry 3115 in the three-prime certificates modulo 17. -/
def o17x3115 : Panels.Entry := ⟨((-5,230,110),(-190,70,-155),(-170,-85,170)),4,0,7⟩
/-- Rotation entry 3116 in the three-prime certificates modulo 17. -/
def o17x3116 : Panels.Entry := ⟨((5,-50,250),(-250,-50,-5),(-50,245,50)),4,0,16⟩
/-- Rotation entry 3117 in the three-prime certificates modulo 17. -/
def o17x3117 : Panels.Entry := ⟨((231,108,0),(108,-231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 3118 in the three-prime certificates modulo 17. -/
def o17x3118 : Panels.Entry := ⟨((-15,180,180),(-252,-36,15),(36,-177,180)),0,1,8⟩
/-- Rotation entry 3119 in the three-prime certificates modulo 17. -/
def o17x3119 : Panels.Entry := ⟨((135,180,120),(12,135,-216),(-216,120,63)),0,3,16⟩
/-- Rotation entry 3120 in the three-prime certificates modulo 17. -/
def o17x3120 : Panels.Entry := ⟨((-39,252,0),(-252,-39,0),(0,0,255)),0,4,4⟩
/-- Rotation entry 3121 in the three-prime certificates modulo 17. -/
def o17x3121 : Panels.Entry := ⟨((177,-36,180),(-180,15,180),(-36,-252,-15)),0,4,16⟩
/-- Rotation entry 3122 in the three-prime certificates modulo 17. -/
def o17x3122 : Panels.Entry := ⟨((135,-12,216),(-120,-216,63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 3123 in the three-prime certificates modulo 17. -/
def o17x3123 : Panels.Entry := ⟨((187,166,-50),(-34,-37,-250),(170,-190,5)),1,1,18⟩
/-- Rotation entry 3124 in the three-prime certificates modulo 17. -/
def o17x3124 : Panels.Entry := ⟨((229,22,110),(110,5,-230),(-22,254,-5)),2,1,15⟩
/-- Rotation entry 3125 in the three-prime certificates modulo 17. -/
def o17x3125 : Panels.Entry := ⟨((133,70,206),(190,-155,-70),(-106,-190,133)),2,3,8⟩
/-- Rotation entry 3126 in the three-prime certificates modulo 17. -/
def o17x3126 : Panels.Entry := ⟨((235,70,-70),(14,-202,-155),(98,-139,190)),2,4,7⟩
/-- Rotation entry 3127 in the three-prime certificates modulo 17. -/
def o17x3127 : Panels.Entry := ⟨((5,50,250),(110,-226,43),(230,107,-26)),2,6,10⟩
/-- Rotation entry 3128 in the three-prime certificates modulo 17. -/
def o17x3128 : Panels.Entry := ⟨((-5,22,254),(-230,-110,5),(-110,229,-22)),2,6,14⟩
/-- Rotation entry 3129 in the three-prime certificates modulo 17. -/
def o17x3129 : Panels.Entry := ⟨((-5,170,190),(-226,85,-82),(-118,-170,149)),3,3,2⟩
/-- Rotation entry 3130 in the three-prime certificates modulo 17. -/
def o17x3130 : Panels.Entry := ⟨((139,98,190),(-70,235,-70),(-202,-14,155)),3,4,9⟩
/-- Rotation entry 3131 in the three-prime certificates modulo 17. -/
def o17x3131 : Panels.Entry := ⟨((-37,34,250),(-190,-170,-5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 3132 in the three-prime certificates modulo 17. -/
def o17x3132 : Panels.Entry := ⟨((203,154,10),(-146,197,-70),(-50,50,245)),4,1,14⟩
/-- Rotation entry 3133 in the three-prime certificates modulo 17. -/
def o17x3133 : Panels.Entry := ⟨((59,70,238),(-238,85,34),(-70,-230,85)),4,3,1⟩
/-- Rotation entry 3134 in the three-prime certificates modulo 17. -/
def o17x3134 : Panels.Entry := ⟨((181,170,-58),(110,-170,-155),(-142,85,-194)),4,3,3⟩
/-- Rotation entry 3135 in the three-prime certificates modulo 17. -/
def o17x3135 : Panels.Entry := ⟨((245,34,-62),(-70,85,-230),(-10,238,91)),4,6,2⟩
/-- Rotation entry 3136 in the three-prime certificates modulo 17. -/
def o17x3136 : Panels.Entry := ⟨((245,10,70),(50,-203,-146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 3137 in the three-prime certificates modulo 17. -/
def o17x3137 : Panels.Entry := ⟨((135,180,-120),(-180,15,-180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 3138 in the three-prime certificates modulo 17. -/
def o17x3138 : Panels.Entry := ⟨((135,180,120),(180,-15,-180),(120,-180,135)),0,0,16⟩
/-- Rotation entry 3139 in the three-prime certificates modulo 17. -/
def o17x3139 : Panels.Entry := ⟨((225,0,120),(96,153,-180),(-72,204,135)),0,1,2⟩
/-- Rotation entry 3140 in the three-prime certificates modulo 17. -/
def o17x3140 : Panels.Entry := ⟨((-63,216,-120),(-216,12,135),(120,135,180)),0,1,13⟩
/-- Rotation entry 3141 in the three-prime certificates modulo 17. -/
def o17x3141 : Panels.Entry := ⟨((43,226,-110),(250,-50,-5),(26,107,230)),1,4,9⟩
/-- Rotation entry 3142 in the three-prime certificates modulo 17. -/
def o17x3142 : Panels.Entry := ⟨((-187,34,170),(-34,238,-85),(170,85,170)),3,1,0⟩
/-- Rotation entry 3143 in the three-prime certificates modulo 17. -/
def o17x3143 : Panels.Entry := ⟨((-15,180,180),(180,135,-120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 3144 in the three-prime certificates modulo 17. -/
def o17x3144 : Panels.Entry := ⟨((245,70,-10),(-70,235,-70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 3145 in the three-prime certificates modulo 17. -/
def o17x3145 : Panels.Entry := ⟨((-85,-170,170),(170,-170,-85),(170,85,170)),3,0,0⟩
/-- Rotation entry 3146 in the three-prime certificates modulo 17. -/
def o17x3146 : Panels.Entry := ⟨((-15,180,-180),(-180,120,135),(180,135,120)),0,0,7⟩
/-- Rotation entry 3147 in the three-prime certificates modulo 17. -/
def o17x3147 : Panels.Entry := ⟨((187,34,-170),(-110,-170,-155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 3148 in the three-prime certificates modulo 17. -/
def o17x3148 : Panels.Entry := ⟨((43,226,-110),(26,107,230),(250,-50,-5)),1,4,9⟩
/-- Rotation entry 3149 in the three-prime certificates modulo 17. -/
def o17x3149 : Panels.Entry := ⟨((225,0,120),(-96,153,180),(72,204,-135)),0,4,2⟩
/-- Rotation entry 3150 in the three-prime certificates modulo 17. -/
def o17x3150 : Panels.Entry := ⟨((-153,204,0),(0,0,255),(204,153,0)),0,4,0⟩
/-- Rotation entry 3151 in the three-prime certificates modulo 17. -/
def o17x3151 : Panels.Entry := ⟨((-85,170,170),(-194,58,-155),(-142,-181,110)),1,1,13⟩
/-- Rotation entry 3152 in the three-prime certificates modulo 17. -/
def o17x3152 : Panels.Entry := ⟨((85,-170,170),(-70,-190,-155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 3153 in the three-prime certificates modulo 17. -/
def o17x3153 : Panels.Entry := ⟨((85,170,-170),(-34,-170,-187),(238,-85,34)),3,2,0⟩
/-- Rotation entry 3154 in the three-prime certificates modulo 17. -/
def o17x3154 : Panels.Entry := ⟨((225,120,0),(-120,225,0),(0,0,255)),0,0,1⟩
/-- Rotation entry 3155 in the three-prime certificates modulo 17. -/
def o17x3155 : Panels.Entry := ⟨((135,-180,-120),(-120,-180,135),(180,15,180)),0,0,9⟩
/-- Rotation entry 3156 in the three-prime certificates modulo 17. -/
def o17x3156 : Panels.Entry := ⟨((-5,250,50),(-50,-50,245),(250,-5,50)),2,0,12⟩
/-- Rotation entry 3157 in the three-prime certificates modulo 17. -/
def o17x3157 : Panels.Entry := ⟨((85,170,170),(70,155,-190),(230,-110,-5)),4,0,12⟩
/-- Rotation entry 3158 in the three-prime certificates modulo 17. -/
def o17x3158 : Panels.Entry := ⟨((225,0,-120),(-96,-153,-180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 3159 in the three-prime certificates modulo 17. -/
def o17x3159 : Panels.Entry := ⟨((135,-120,-180),(-12,-216,135),(216,63,120)),0,1,11⟩
/-- Rotation entry 3160 in the three-prime certificates modulo 17. -/
def o17x3160 : Panels.Entry := ⟨((153,-204,0),(-96,-72,-225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 3161 in the three-prime certificates modulo 17. -/
def o17x3161 : Panels.Entry := ⟨((139,202,70),(-98,-14,235),(190,-155,70)),1,1,7⟩
/-- Rotation entry 3162 in the three-prime certificates modulo 17. -/
def o17x3162 : Panels.Entry := ⟨((197,50,-154),(-146,-50,-203),(70,-245,10)),1,2,8⟩
/-- Rotation entry 3163 in the three-prime certificates modulo 17. -/
def o17x3163 : Panels.Entry := ⟨((85,-230,70),(34,-62,-245),(238,91,10)),1,4,17⟩
/-- Rotation entry 3164 in the three-prime certificates modulo 17. -/
def o17x3164 : Panels.Entry := ⟨((155,110,170),(-170,187,34),(110,134,-187)),1,6,4⟩
/-- Rotation entry 3165 in the three-prime certificates modulo 17. -/
def o17x3165 : Panels.Entry := ⟨((155,170,-110),(-194,85,-142),(58,-170,-181)),2,2,2⟩
/-- Rotation entry 3166 in the three-prime certificates modulo 17. -/
def o17x3166 : Panels.Entry := ⟨((149,-190,82),(118,-5,-226),(170,170,85)),2,2,8⟩
/-- Rotation entry 3167 in the three-prime certificates modulo 17. -/
def o17x3167 : Panels.Entry := ⟨((203,-10,154),(-146,70,197),(50,245,-50)),2,2,10⟩
/-- Rotation entry 3168 in the three-prime certificates modulo 17. -/
def o17x3168 : Panels.Entry := ⟨((245,-70,10),(-34,-85,238),(-62,-230,-91)),2,2,16⟩
/-- Rotation entry 3169 in the three-prime certificates modulo 17. -/
def o17x3169 : Panels.Entry := ⟨((181,-170,-58),(110,170,-155),(142,85,194)),2,3,3⟩
/-- Rotation entry 3170 in the three-prime certificates modulo 17. -/
def o17x3170 : Panels.Entry := ⟨((133,70,206),(-190,155,70),(-106,-190,133)),2,3,8⟩
/-- Rotation entry 3171 in the three-prime certificates modulo 17. -/
def o17x3171 : Panels.Entry := ⟨((85,-170,170),(-82,-190,-149),(226,-5,-118)),2,3,14⟩
/-- Rotation entry 3172 in the three-prime certificates modulo 17. -/
def o17x3172 : Panels.Entry := ⟨((235,-70,70),(-98,-139,190),(-14,-202,-155)),3,1,6⟩
/-- Rotation entry 3173 in the three-prime certificates modulo 17. -/
def o17x3173 : Panels.Entry := ⟨((187,-34,-170),(-50,-250,-5),(166,-37,190)),3,1,7⟩
/-- Rotation entry 3174 in the three-prime certificates modulo 17. -/
def o17x3174 : Panels.Entry := ⟨((181,-58,-170),(-142,-194,-85),(110,-155,170)),3,4,4⟩
/-- Rotation entry 3175 in the three-prime certificates modulo 17. -/
def o17x3175 : Panels.Entry := ⟨((149,190,82),(-118,-5,226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 3176 in the three-prime certificates modulo 17. -/
def o17x3176 : Panels.Entry := ⟨((203,10,154),(50,-245,-50),(-146,-70,197)),4,2,16⟩
/-- Rotation entry 3177 in the three-prime certificates modulo 17. -/
def o17x3177 : Panels.Entry := ⟨((197,70,-146),(-50,245,50),(154,-10,203)),4,3,16⟩
/-- Rotation entry 3178 in the three-prime certificates modulo 17. -/
def o17x3178 : Panels.Entry := ⟨((155,-170,-110),(-110,-187,134),(170,34,187)),4,5,2⟩
/-- Rotation entry 3179 in the three-prime certificates modulo 17. -/
def o17x3179 : Panels.Entry := ⟨((-5,110,230),(50,226,-107),(250,-43,26)),4,5,6⟩
/-- Rotation entry 3180 in the three-prime certificates modulo 17. -/
def o17x3180 : Panels.Entry := ⟨((245,10,70),(-50,-154,197),(-50,203,146)),4,6,13⟩
/-- Rotation entry 3181 in the three-prime certificates modulo 17. -/
def o17x3181 : Panels.Entry := ⟨((155,110,-170),(-190,5,-170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 3182 in the three-prime certificates modulo 17. -/
def o17x3182 : Panels.Entry := ⟨((235,70,-70),(70,-245,-10),(-70,-10,-245)),2,0,7⟩
/-- Rotation entry 3183 in the three-prime certificates modulo 17. -/
def o17x3183 : Panels.Entry := ⟨((5,190,-170),(110,-155,-170),(230,70,85)),4,0,4⟩
/-- Rotation entry 3184 in the three-prime certificates modulo 17. -/
def o17x3184 : Panels.Entry := ⟨((155,-70,190),(14,-235,-98),(-202,-70,139)),2,2,13⟩
/-- Rotation entry 3185 in the three-prime certificates modulo 17. -/
def o17x3185 : Panels.Entry := ⟨((85,194,-142),(-170,-58,-181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 3186 in the three-prime certificates modulo 17. -/
def o17x3186 : Panels.Entry := ⟨((135,120,-180),(-120,-135,-180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 3187 in the three-prime certificates modulo 17. -/
def o17x3187 : Panels.Entry := ⟨((107,-226,-50),(26,-43,250),(230,110,-5)),2,4,14⟩
/-- Rotation entry 3188 in the three-prime certificates modulo 17. -/
def o17x3188 : Panels.Entry := ⟨((255,0,0),(0,-39,252),(0,252,39)),0,6,18⟩
/-- Rotation entry 3189 in the three-prime certificates modulo 17. -/
def o17x3189 : Panels.Entry := ⟨((225,0,-120),(0,255,0),(-120,0,-225)),0,0,3⟩
/-- Rotation entry 3190 in the three-prime certificates modulo 17. -/
def o17x3190 : Panels.Entry := ⟨((155,-70,-190),(110,230,5),(170,-85,170)),1,0,14⟩
/-- Rotation entry 3191 in the three-prime certificates modulo 17. -/
def o17x3191 : Panels.Entry := ⟨((85,-194,142),(-170,-155,-110),(170,-58,-181)),1,6,18⟩
/-- Rotation entry 3192 in the three-prime certificates modulo 17. -/
def o17x3192 : Panels.Entry := ⟨((91,-230,62),(10,70,245),(238,85,-34)),2,3,16⟩
/-- Rotation entry 3193 in the three-prime certificates modulo 17. -/
def o17x3193 : Panels.Entry := ⟨((235,98,-14),(-70,190,155),(70,-139,202)),3,6,16⟩
/-- Rotation entry 3194 in the three-prime certificates modulo 17. -/
def o17x3194 : Panels.Entry := ⟨((139,-98,-190),(-202,14,-155),(-70,-235,70)),2,1,16⟩
/-- Rotation entry 3195 in the three-prime certificates modulo 17. -/
def o17x3195 : Panels.Entry := ⟨((-5,-110,230),(-170,-170,-85),(190,-155,-70)),2,0,8⟩
/-- Rotation entry 3196 in the three-prime certificates modulo 17. -/
def o17x3196 : Panels.Entry := ⟨((85,-230,-70),(-34,62,-245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 3197 in the three-prime certificates modulo 17. -/
def o17x3197 : Panels.Entry := ⟨((187,-34,170),(166,-37,-190),(50,250,-5)),4,1,8⟩
/-- Rotation entry 3198 in the three-prime certificates modulo 17. -/
def o17x3198 : Panels.Entry := ⟨((231,0,108),(0,255,0),(-108,0,231)),0,2,3⟩
/-- Rotation entry 3199 in the three-prime certificates modulo 17. -/
def o17x3199 : Panels.Entry := ⟨((245,62,34),(70,-230,-85),(10,91,-238)),2,6,4⟩
/-- Rotation entry 3200 in the three-prime certificates modulo 17. -/
def o17x3200 : Panels.Entry := ⟨((5,190,170),(-226,82,-85),(118,149,-170)),3,1,4⟩
/-- Rotation entry 3201 in the three-prime certificates modulo 17. -/
def o17x3201 : Panels.Entry := ⟨((85,-238,-34),(-170,-34,-187),(170,85,-170)),4,5,0⟩
/-- Rotation entry 3202 in the three-prime certificates modulo 17. -/
def o17x3202 : Panels.Entry := ⟨((85,-170,-170),(-70,155,-190),(230,110,5)),1,0,13⟩
/-- Rotation entry 3203 in the three-prime certificates modulo 17. -/
def o17x3203 : Panels.Entry := ⟨((135,-120,-180),(-204,0,-153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 3204 in the three-prime certificates modulo 17. -/
def o17x3204 : Panels.Entry := ⟨((245,34,62),(10,-238,91),(-70,85,230)),3,5,3⟩
/-- Rotation entry 3205 in the three-prime certificates modulo 17. -/
def o17x3205 : Panels.Entry := ⟨((245,70,10),(70,-235,-70),(10,-70,245)),4,0,10⟩
/-- Rotation entry 3206 in the three-prime certificates modulo 17. -/
def o17x3206 : Panels.Entry := ⟨((255,0,0),(0,252,39),(0,-39,252)),0,6,18⟩
/-- Rotation entry 3207 in the three-prime certificates modulo 17. -/
def o17x3207 : Panels.Entry := ⟨((225,120,0),(72,-135,-204),(96,-180,153)),0,2,1⟩
/-- Rotation entry 3208 in the three-prime certificates modulo 17. -/
def o17x3208 : Panels.Entry := ⟨((15,180,-180),(36,-180,-177),(252,15,36)),0,2,6⟩
/-- Rotation entry 3209 in the three-prime certificates modulo 17. -/
def o17x3209 : Panels.Entry := ⟨((-63,120,216),(-120,180,-135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 3210 in the three-prime certificates modulo 17. -/
def o17x3210 : Panels.Entry := ⟨((177,-36,180),(-36,-252,-15),(-180,15,180)),0,4,16⟩
/-- Rotation entry 3211 in the three-prime certificates modulo 17. -/
def o17x3211 : Panels.Entry := ⟨((197,146,-70),(-154,203,-10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 3212 in the three-prime certificates modulo 17. -/
def o17x3212 : Panels.Entry := ⟨((197,-70,146),(-154,-10,203),(50,245,50)),1,2,9⟩
/-- Rotation entry 3213 in the three-prime certificates modulo 17. -/
def o17x3213 : Panels.Entry := ⟨((235,70,70),(-98,139,190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 3214 in the three-prime certificates modulo 17. -/
def o17x3214 : Panels.Entry := ⟨((5,170,190),(-226,-85,82),(-118,170,-149)),2,2,3⟩
/-- Rotation entry 3215 in the three-prime certificates modulo 17. -/
def o17x3215 : Panels.Entry := ⟨((203,-146,50),(-10,70,245),(154,197,-50)),3,1,9⟩
/-- Rotation entry 3216 in the three-prime certificates modulo 17. -/
def o17x3216 : Panels.Entry := ⟨((155,-110,-170),(-58,181,-170),(194,142,85)),4,1,1⟩
/-- Rotation entry 3217 in the three-prime certificates modulo 17. -/
def o17x3217 : Panels.Entry := ⟨((-85,170,-170),(82,-149,-190),(226,118,5)),2,1,9⟩
/-- Rotation entry 3218 in the three-prime certificates modulo 17. -/
def o17x3218 : Panels.Entry := ⟨((177,36,-180),(-180,-15,-180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 3219 in the three-prime certificates modulo 17. -/
def o17x3219 : Panels.Entry := ⟨((153,0,-204),(0,-255,0),(-204,0,-153)),0,3,0⟩
/-- Rotation entry 3220 in the three-prime certificates modulo 17. -/
def o17x3220 : Panels.Entry := ⟨((-149,170,-118),(82,-85,-226),(190,170,5)),4,3,2⟩
/-- Rotation entry 3221 in the three-prime certificates modulo 17. -/
def o17x3221 : Panels.Entry := ⟨((-107,230,26),(50,-5,250),(226,110,-43)),4,3,8⟩
/-- Rotation entry 3222 in the three-prime certificates modulo 17. -/
def o17x3222 : Panels.Entry := ⟨((-85,170,-170),(-34,170,187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 3223 in the three-prime certificates modulo 17. -/
def o17x3223 : Panels.Entry := ⟨((155,170,110),(70,85,-230),(190,-170,-5)),1,0,3⟩
/-- Rotation entry 3224 in the three-prime certificates modulo 17. -/
def o17x3224 : Panels.Entry := ⟨((177,-36,-180),(-36,-252,15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 3225 in the three-prime certificates modulo 17. -/
def o17x3225 : Panels.Entry := ⟨((225,96,72),(-120,180,135),(0,153,-204)),0,6,15⟩
/-- Rotation entry 3226 in the three-prime certificates modulo 17. -/
def o17x3226 : Panels.Entry := ⟨((133,-206,70),(190,70,-155),(106,133,190)),1,1,6⟩
/-- Rotation entry 3227 in the three-prime certificates modulo 17. -/
def o17x3227 : Panels.Entry := ⟨((107,226,50),(-26,-43,250),(230,-110,5)),3,1,11⟩
/-- Rotation entry 3228 in the three-prime certificates modulo 17. -/
def o17x3228 : Panels.Entry := ⟨((245,10,-70),(34,-238,85),(62,91,230)),3,1,14⟩
/-- Rotation entry 3229 in the three-prime certificates modulo 17. -/
def o17x3229 : Panels.Entry := ⟨((181,-142,110),(-58,-194,-155),(-170,-85,170)),4,1,11⟩
/-- Rotation entry 3230 in the three-prime certificates modulo 17. -/
def o17x3230 : Panels.Entry := ⟨((-139,70,202),(-98,-235,14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 3231 in the three-prime certificates modulo 17. -/
def o17x3231 : Panels.Entry := ⟨((-85,170,170),(-238,-85,-34),(34,-170,187)),1,2,0⟩
/-- Rotation entry 3232 in the three-prime certificates modulo 17. -/
def o17x3232 : Panels.Entry := ⟨((-135,120,180),(72,225,-96),(204,0,153)),0,3,11⟩
/-- Rotation entry 3233 in the three-prime certificates modulo 17. -/
def o17x3233 : Panels.Entry := ⟨((5,-250,50),(-110,43,226),(230,26,107)),1,6,11⟩
/-- Rotation entry 3234 in the three-prime certificates modulo 17. -/
def o17x3234 : Panels.Entry := ⟨((37,-190,166),(34,170,187),(250,5,-50)),3,2,13⟩
/-- Rotation entry 3235 in the three-prime certificates modulo 17. -/
def o17x3235 : Panels.Entry := ⟨((5,-170,190),(-118,-170,-149),(226,-85,-82)),4,2,3⟩
/-- Rotation entry 3236 in the three-prime certificates modulo 17. -/
def o17x3236 : Panels.Entry := ⟨((255,0,0),(0,153,204),(0,-204,153)),0,5,0⟩
/-- Rotation entry 3237 in the three-prime certificates modulo 17. -/
def o17x3237 : Panels.Entry := ⟨((187,-170,34),(-170,-170,85),(34,85,238)),1,3,0⟩
/-- Rotation entry 3238 in the three-prime certificates modulo 17. -/
def o17x3238 : Panels.Entry := ⟨((255,0,0),(0,225,120),(0,120,-225)),0,0,17⟩
/-- Rotation entry 3239 in the three-prime certificates modulo 17. -/
def o17x3239 : Panels.Entry := ⟨((235,70,70),(-70,245,-10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 3240 in the three-prime certificates modulo 17. -/
def o17x3240 : Panels.Entry := ⟨((5,-250,-50),(-50,-50,245),(250,-5,50)),2,0,12⟩
/-- Rotation entry 3241 in the three-prime certificates modulo 17. -/
def o17x3241 : Panels.Entry := ⟨((5,-170,-190),(-110,170,-155),(230,85,-70)),3,0,2⟩
/-- Rotation entry 3242 in the three-prime certificates modulo 17. -/
def o17x3242 : Panels.Entry := ⟨((135,-180,-120),(-216,-120,-63),(-12,135,-216)),0,2,9⟩
/-- Rotation entry 3243 in the three-prime certificates modulo 17. -/
def o17x3243 : Panels.Entry := ⟨((63,-120,-216),(-120,180,-135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 3244 in the three-prime certificates modulo 17. -/
def o17x3244 : Panels.Entry := ⟨((153,0,-204),(-96,225,-72),(-180,-120,-135)),0,3,6⟩
/-- Rotation entry 3245 in the three-prime certificates modulo 17. -/
def o17x3245 : Panels.Entry := ⟨((135,-216,-12),(-120,-63,-216),(180,120,-135)),0,6,5⟩
/-- Rotation entry 3246 in the three-prime certificates modulo 17. -/
def o17x3246 : Panels.Entry := ⟨((59,-70,-238),(-238,-85,-34),(70,-230,85)),1,2,4⟩
/-- Rotation entry 3247 in the three-prime certificates modulo 17. -/
def o17x3247 : Panels.Entry := ⟨((229,-110,22),(-22,5,254),(-110,-230,-5)),1,2,14⟩
/-- Rotation entry 3248 in the three-prime certificates modulo 17. -/
def o17x3248 : Panels.Entry := ⟨((5,50,-250),(-190,-166,-37),(170,-187,-34)),1,6,9⟩
/-- Rotation entry 3249 in the three-prime certificates modulo 17. -/
def o17x3249 : Panels.Entry := ⟨((43,-26,-250),(-110,-230,5),(226,-107,50)),2,1,13⟩
/-- Rotation entry 3250 in the three-prime certificates modulo 17. -/
def o17x3250 : Panels.Entry := ⟨((155,-190,70),(-202,-139,70),(-14,-98,-235)),2,4,15⟩
/-- Rotation entry 3251 in the three-prime certificates modulo 17. -/
def o17x3251 : Panels.Entry := ⟨((197,-50,-154),(-146,50,-203),(-70,-245,-10)),3,2,6⟩
/-- Rotation entry 3252 in the three-prime certificates modulo 17. -/
def o17x3252 : Panels.Entry := ⟨((149,190,-82),(-118,-5,-226),(170,-170,-85)),3,3,5⟩
/-- Rotation entry 3253 in the three-prime certificates modulo 17. -/
def o17x3253 : Panels.Entry := ⟨((181,110,142),(-58,-155,194),(170,-170,-85)),3,3,10⟩
/-- Rotation entry 3254 in the three-prime certificates modulo 17. -/
def o17x3254 : Panels.Entry := ⟨((85,-238,34),(-70,10,245),(230,91,62)),3,6,6⟩
/-- Rotation entry 3255 in the three-prime certificates modulo 17. -/
def o17x3255 : Panels.Entry := ⟨((133,-106,-190),(-206,-133,-70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 3256 in the three-prime certificates modulo 17. -/
def o17x3256 : Panels.Entry := ⟨((5,-230,-110),(-50,107,-226),(250,26,-43)),4,6,7⟩
/-- Rotation entry 3257 in the three-prime certificates modulo 17. -/
def o17x3257 : Panels.Entry := ⟨((-5,50,-250),(-170,-187,-34),(190,-166,-37)),4,6,16⟩
/-- Rotation entry 3258 in the three-prime certificates modulo 17. -/
def o17x3258 : Panels.Entry := ⟨((85,-34,-238),(-170,170,-85),(-170,-187,-34)),4,6,0⟩
/-- Rotation entry 3259 in the three-prime certificates modulo 17. -/
def o17x3259 : Panels.Entry := ⟨((225,-72,96),(0,204,153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 3260 in the three-prime certificates modulo 17. -/
def o17x3260 : Panels.Entry := ⟨((187,170,34),(-134,110,187),(110,-155,170)),3,3,4⟩
/-- Rotation entry 3261 in the three-prime certificates modulo 17. -/
def o17x3261 : Panels.Entry := ⟨((5,-110,-230),(22,-229,110),(254,22,-5)),4,1,6⟩
/-- Rotation entry 3262 in the three-prime certificates modulo 17. -/
def o17x3262 : Panels.Entry := ⟨((153,204,0),(96,-72,-225),(180,-135,120)),0,1,5⟩
/-- Rotation entry 3263 in the three-prime certificates modulo 17. -/
def o17x3263 : Panels.Entry := ⟨((153,0,204),(-180,-120,135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 3264 in the three-prime certificates modulo 17. -/
def o17x3264 : Panels.Entry := ⟨((-15,-180,180),(36,177,180),(252,-36,-15)),0,4,6⟩
/-- Rotation entry 3265 in the three-prime certificates modulo 17. -/
def o17x3265 : Panels.Entry := ⟨((135,12,-216),(-180,-135,-120),(-120,216,-63)),0,6,7⟩
/-- Rotation entry 3266 in the three-prime certificates modulo 17. -/
def o17x3266 : Panels.Entry := ⟨((155,70,190),(170,85,-170),(110,-230,-5)),4,0,11⟩
/-- Rotation entry 3267 in the three-prime certificates modulo 17. -/
def o17x3267 : Panels.Entry := ⟨((153,-96,-180),(0,225,-120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 3268 in the three-prime certificates modulo 17. -/
def o17x3268 : Panels.Entry := ⟨((155,170,-110),(170,-34,187),(110,-187,-134)),2,6,2⟩
/-- Rotation entry 3269 in the three-prime certificates modulo 17. -/
def o17x3269 : Panels.Entry := ⟨((85,-170,170),(-170,85,170),(-170,-170,-85)),2,0,0⟩
/-- Rotation entry 3270 in the three-prime certificates modulo 17. -/
def o17x3270 : Panels.Entry := ⟨((85,-170,-170),(194,155,-58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 3271 in the three-prime certificates modulo 17. -/
def o17x3271 : Panels.Entry := ⟨((85,-70,230),(-238,10,91),(-34,-245,-62)),4,2,18⟩
/-- Rotation entry 3272 in the three-prime certificates modulo 17. -/
def o17x3272 : Panels.Entry := ⟨((-85,-170,-170),(-170,-85,170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 3273 in the three-prime certificates modulo 17. -/
def o17x3273 : Panels.Entry := ⟨((85,-170,-170),(-34,170,-187),(-238,-85,-34)),1,2,0⟩
/-- Rotation entry 3274 in the three-prime certificates modulo 17. -/
def o17x3274 : Panels.Entry := ⟨((-15,-180,-180),(-252,36,-15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 3275 in the three-prime certificates modulo 17. -/
def o17x3275 : Panels.Entry := ⟨((-91,-238,-10),(62,-34,245),(230,-85,-70)),1,1,2⟩
/-- Rotation entry 3276 in the three-prime certificates modulo 17. -/
def o17x3276 : Panels.Entry := ⟨((5,-226,118),(190,82,149),(170,-85,-170)),2,6,13⟩
/-- Rotation entry 3277 in the three-prime certificates modulo 17. -/
def o17x3277 : Panels.Entry := ⟨((153,204,0),(180,-135,120),(96,-72,-225)),0,1,5⟩
/-- Rotation entry 3278 in the three-prime certificates modulo 17. -/
def o17x3278 : Panels.Entry := ⟨((63,-216,-120),(216,-12,135),(120,135,-180)),0,1,14⟩
/-- Rotation entry 3279 in the three-prime certificates modulo 17. -/
def o17x3279 : Panels.Entry := ⟨((-5,-110,-230),(-254,22,-5),(22,229,-110)),1,4,7⟩
/-- Rotation entry 3280 in the three-prime certificates modulo 17. -/
def o17x3280 : Panels.Entry := ⟨((245,50,50),(50,-250,5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 3281 in the three-prime certificates modulo 17. -/
def o17x3281 : Panels.Entry := ⟨((187,170,-34),(170,-170,85),(34,-85,-238)),4,2,0⟩
/-- Rotation entry 3282 in the three-prime certificates modulo 17. -/
def o17x3282 : Panels.Entry := ⟨((139,98,-190),(202,14,155),(70,-235,-70)),4,4,10⟩
/-- Rotation entry 3283 in the three-prime certificates modulo 17. -/
def o17x3283 : Panels.Entry := ⟨((107,230,26),(50,5,-250),(226,-110,43)),1,2,5⟩
/-- Rotation entry 3284 in the three-prime certificates modulo 17. -/
def o17x3284 : Panels.Entry := ⟨((-5,-230,110),(-22,110,229),(254,5,22)),2,2,5⟩
/-- Rotation entry 3285 in the three-prime certificates modulo 17. -/
def o17x3285 : Panels.Entry := ⟨((15,-180,180),(180,135,120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 3286 in the three-prime certificates modulo 17. -/
def o17x3286 : Panels.Entry := ⟨((5,-110,230),(-190,-155,-70),(170,-170,-85)),3,0,5⟩
/-- Rotation entry 3287 in the three-prime certificates modulo 17. -/
def o17x3287 : Panels.Entry := ⟨((-5,-250,-50),(-250,-5,50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 3288 in the three-prime certificates modulo 17. -/
def o17x3288 : Panels.Entry := ⟨((235,-70,-70),(14,202,-155),(-98,-139,-190)),4,1,5⟩
/-- Rotation entry 3289 in the three-prime certificates modulo 17. -/
def o17x3289 : Panels.Entry := ⟨((91,62,-230),(-238,34,-85),(10,245,70)),3,4,14⟩
/-- Rotation entry 3290 in the three-prime certificates modulo 17. -/
def o17x3290 : Panels.Entry := ⟨((187,-170,-34),(170,170,85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 3291 in the three-prime certificates modulo 17. -/
def o17x3291 : Panels.Entry := ⟨((-85,-238,34),(-170,34,-187),(170,-85,-170)),2,6,0⟩
/-- Rotation entry 3292 in the three-prime certificates modulo 17. -/
def o17x3292 : Panels.Entry := ⟨((-135,-120,-180),(-120,-135,180),(180,-180,-15)),0,0,14⟩
/-- Rotation entry 3293 in the three-prime certificates modulo 17. -/
def o17x3293 : Panels.Entry := ⟨((5,-190,-170),(-230,70,-85),(-110,-155,170)),2,0,1⟩
/-- Rotation entry 3294 in the three-prime certificates modulo 17. -/
def o17x3294 : Panels.Entry := ⟨((155,110,-170),(-70,230,85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 3295 in the three-prime certificates modulo 17. -/
def o17x3295 : Panels.Entry := ⟨((235,-70,70),(70,245,10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 3296 in the three-prime certificates modulo 17. -/
def o17x3296 : Panels.Entry := ⟨((15,-36,-252),(180,180,-15),(180,-177,36)),0,6,12⟩
/-- Rotation entry 3297 in the three-prime certificates modulo 17. -/
def o17x3297 : Panels.Entry := ⟨((-133,-106,-190),(-70,-190,155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 3298 in the three-prime certificates modulo 17. -/
def o17x3298 : Panels.Entry := ⟨((155,-190,-70),(-14,-98,235),(202,139,70)),1,4,16⟩
/-- Rotation entry 3299 in the three-prime certificates modulo 17. -/
def o17x3299 : Panels.Entry := ⟨((-5,-190,-170),(-226,82,-85),(118,149,-170)),3,1,4⟩
/-- Rotation entry 3300 in the three-prime certificates modulo 17. -/
def o17x3300 : Panels.Entry := ⟨((229,-22,-110),(-110,5,-230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 3301 in the three-prime certificates modulo 17. -/
def o17x3301 : Panels.Entry := ⟨((85,-170,170),(238,85,-34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 3302 in the three-prime certificates modulo 17. -/
def o17x3302 : Panels.Entry := ⟨((187,166,-50),(-170,190,-5),(34,37,250)),1,1,18⟩
/-- Rotation entry 3303 in the three-prime certificates modulo 17. -/
def o17x3303 : Panels.Entry := ⟨((-5,-230,-110),(-250,26,-43),(50,107,-226)),1,6,6⟩
/-- Rotation entry 3304 in the three-prime certificates modulo 17. -/
def o17x3304 : Panels.Entry := ⟨((181,-142,-110),(170,85,170),(-58,-194,155)),3,1,12⟩
/-- Rotation entry 3305 in the three-prime certificates modulo 17. -/
def o17x3305 : Panels.Entry := ⟨((139,-202,70),(190,155,70),(98,-14,-235)),3,4,5⟩
/-- Rotation entry 3306 in the three-prime certificates modulo 17. -/
def o17x3306 : Panels.Entry := ⟨((155,202,14),(70,-70,235),(190,-139,-98)),3,6,14⟩
/-- Rotation entry 3307 in the three-prime certificates modulo 17. -/
def o17x3307 : Panels.Entry := ⟨((235,-70,-70),(98,139,190),(-14,-202,155)),4,1,5⟩
/-- Rotation entry 3308 in the three-prime certificates modulo 17. -/
def o17x3308 : Panels.Entry := ⟨((187,-166,50),(170,190,-5),(34,-37,-250)),4,4,18⟩
/-- Rotation entry 3309 in the three-prime certificates modulo 17. -/
def o17x3309 : Panels.Entry := ⟨((187,34,170),(50,-250,-5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 3310 in the three-prime certificates modulo 17. -/
def o17x3310 : Panels.Entry := ⟨((5,190,-170),(230,70,85),(110,-155,-170)),4,0,4⟩
/-- Rotation entry 3311 in the three-prime certificates modulo 17. -/
def o17x3311 : Panels.Entry := ⟨((85,-170,-170),(230,5,110),(70,190,-155)),1,0,10⟩
/-- Rotation entry 3312 in the three-prime certificates modulo 17. -/
def o17x3312 : Panels.Entry := ⟨((245,50,-50),(50,-250,-5),(50,5,250)),2,0,6⟩
/-- Rotation entry 3313 in the three-prime certificates modulo 17. -/
def o17x3313 : Panels.Entry := ⟨((135,120,180),(72,-225,96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 3314 in the three-prime certificates modulo 17. -/
def o17x3314 : Panels.Entry := ⟨((153,-180,-96),(0,-120,225),(204,135,72)),0,2,17⟩
/-- Rotation entry 3315 in the three-prime certificates modulo 17. -/
def o17x3315 : Panels.Entry := ⟨((153,96,-180),(-204,72,-135),(0,-225,-120)),0,4,17⟩
/-- Rotation entry 3316 in the three-prime certificates modulo 17. -/
def o17x3316 : Panels.Entry := ⟨((245,50,50),(-70,146,197),(10,-203,154)),1,6,5⟩
/-- Rotation entry 3317 in the three-prime certificates modulo 17. -/
def o17x3317 : Panels.Entry := ⟨((107,230,-26),(-226,110,43),(50,5,250)),2,3,6⟩
/-- Rotation entry 3318 in the three-prime certificates modulo 17. -/
def o17x3318 : Panels.Entry := ⟨((5,110,-230),(-22,-229,-110),(254,-22,-5)),2,4,8⟩
/-- Rotation entry 3319 in the three-prime certificates modulo 17. -/
def o17x3319 : Panels.Entry := ⟨((181,142,110),(-170,85,170),(-58,194,-155)),2,4,13⟩
/-- Rotation entry 3320 in the three-prime certificates modulo 17. -/
def o17x3320 : Panels.Entry := ⟨((-5,170,-190),(-230,-85,-70),(-110,170,155)),4,0,3⟩
/-- Rotation entry 3321 in the three-prime certificates modulo 17. -/
def o17x3321 : Panels.Entry := ⟨((181,58,-170),(-110,-155,-170),(142,-194,85)),1,1,1⟩
/-- Rotation entry 3322 in the three-prime certificates modulo 17. -/
def o17x3322 : Panels.Entry := ⟨((43,250,-26),(-226,50,107),(-110,-5,-230)),1,2,16⟩
/-- Rotation entry 3323 in the three-prime certificates modulo 17. -/
def o17x3323 : Panels.Entry := ⟨((5,110,-230),(-250,-43,-26),(-50,226,107)),2,6,8⟩
/-- Rotation entry 3324 in the three-prime certificates modulo 17. -/
def o17x3324 : Panels.Entry := ⟨((245,-62,-34),(-10,91,-238),(70,230,85)),3,6,1⟩
/-- Rotation entry 3325 in the three-prime certificates modulo 17. -/
def o17x3325 : Panels.Entry := ⟨((5,170,-190),(-110,-170,-155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 3326 in the three-prime certificates modulo 17. -/
def o17x3326 : Panels.Entry := ⟨((-15,36,252),(-180,177,-36),(180,180,-15)),0,6,12⟩
/-- Rotation entry 3327 in the three-prime certificates modulo 17. -/
def o17x3327 : Panels.Entry := ⟨((5,230,110),(50,107,-226),(250,-26,43)),1,6,6⟩
/-- Rotation entry 3328 in the three-prime certificates modulo 17. -/
def o17x3328 : Panels.Entry := ⟨((-133,106,-190),(70,-190,-155),(206,133,-70)),3,1,16⟩
/-- Rotation entry 3329 in the three-prime certificates modulo 17. -/
def o17x3329 : Panels.Entry := ⟨((-15,252,-36),(180,36,177),(180,-15,-180)),0,6,16⟩
/-- Rotation entry 3330 in the three-prime certificates modulo 17. -/
def o17x3330 : Panels.Entry := ⟨((-85,70,-230),(-170,155,110),(170,190,-5)),4,0,18⟩
/-- Rotation entry 3331 in the three-prime certificates modulo 17. -/
def o17x3331 : Panels.Entry := ⟨((135,216,12),(180,-120,135),(120,-63,-216)),0,6,8⟩
/-- Rotation entry 3332 in the three-prime certificates modulo 17. -/
def o17x3332 : Panels.Entry := ⟨((139,190,-98),(70,70,235),(-202,155,14)),1,2,12⟩
/-- Rotation entry 3333 in the three-prime certificates modulo 17. -/
def o17x3333 : Panels.Entry := ⟨((85,70,-230),(-34,-238,-85),(-238,59,-70)),1,4,18⟩
/-- Rotation entry 3334 in the three-prime certificates modulo 17. -/
def o17x3334 : Panels.Entry := ⟨((-85,-34,-238),(170,-187,-34),(170,170,-85)),1,6,0⟩
/-- Rotation entry 3335 in the three-prime certificates modulo 17. -/
def o17x3335 : Panels.Entry := ⟨((-135,120,-180),(-72,-225,-96),(204,0,-153)),0,2,12⟩
/-- Rotation entry 3336 in the three-prime certificates modulo 17. -/
def o17x3336 : Panels.Entry := ⟨((149,170,-118),(82,85,226),(190,-170,-5)),1,2,3⟩
/-- Rotation entry 3337 in the three-prime certificates modulo 17. -/
def o17x3337 : Panels.Entry := ⟨((187,34,-170),(50,-250,5),(-166,-37,-190)),1,4,5⟩
/-- Rotation entry 3338 in the three-prime certificates modulo 17. -/
def o17x3338 : Panels.Entry := ⟨((197,146,70),(154,-203,-10),(50,50,-245)),2,1,12⟩
/-- Rotation entry 3339 in the three-prime certificates modulo 17. -/
def o17x3339 : Panels.Entry := ⟨((203,-154,10),(146,197,70),(50,50,-245)),2,4,12⟩
/-- Rotation entry 3340 in the three-prime certificates modulo 17. -/
def o17x3340 : Panels.Entry := ⟨((-85,170,-170),(142,181,110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 3341 in the three-prime certificates modulo 17. -/
def o17x3341 : Panels.Entry := ⟨((85,170,-170),(34,-187,-170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 3342 in the three-prime certificates modulo 17. -/
def o17x3342 : Panels.Entry := ⟨((85,170,-170),(230,-5,110),(-70,190,155)),3,0,16⟩
/-- Rotation entry 3343 in the three-prime certificates modulo 17. -/
def o17x3343 : Panels.Entry := ⟨((5,230,-110),(-170,85,170),(-190,-70,-155)),2,0,5⟩
/-- Rotation entry 3344 in the three-prime certificates modulo 17. -/
def o17x3344 : Panels.Entry := ⟨((139,-202,70),(98,-14,-235),(190,155,70)),3,4,5⟩
/-- Rotation entry 3345 in the three-prime certificates modulo 17. -/
def o17x3345 : Panels.Entry := ⟨((85,170,170),(-238,34,85),(34,-187,170)),4,4,0⟩
/-- Rotation entry 3346 in the three-prime certificates modulo 17. -/
def o17x3346 : Panels.Entry := ⟨((177,-36,-180),(36,252,-15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 3347 in the three-prime certificates modulo 17. -/
def o17x3347 : Panels.Entry := ⟨((107,-226,50),(-230,-110,-5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 3348 in the three-prime certificates modulo 17. -/
def o17x3348 : Panels.Entry := ⟨((197,-146,-70),(-50,50,-245),(-154,-203,-10)),3,4,13⟩
/-- Rotation entry 3349 in the three-prime certificates modulo 17. -/
def o17x3349 : Panels.Entry := ⟨((177,-180,36),(36,-15,-252),(-180,-180,-15)),0,2,11⟩
/-- Rotation entry 3350 in the three-prime certificates modulo 17. -/
def o17x3350 : Panels.Entry := ⟨((15,-180,180),(-252,15,36),(-36,-180,-177)),0,3,7⟩
/-- Rotation entry 3351 in the three-prime certificates modulo 17. -/
def o17x3351 : Panels.Entry := ⟨((133,-206,70),(-106,-133,-190),(-190,-70,155)),1,1,6⟩
/-- Rotation entry 3352 in the three-prime certificates modulo 17. -/
def o17x3352 : Panels.Entry := ⟨((-5,-170,190),(50,-187,-166),(250,34,37)),1,5,2⟩
/-- Rotation entry 3353 in the three-prime certificates modulo 17. -/
def o17x3353 : Panels.Entry := ⟨((155,194,-58),(-110,142,181),(170,-85,170)),1,5,6⟩
/-- Rotation entry 3354 in the three-prime certificates modulo 17. -/
def o17x3354 : Panels.Entry := ⟨((235,-14,-98),(70,202,139),(70,-155,190)),1,6,13⟩
/-- Rotation entry 3355 in the three-prime certificates modulo 17. -/
def o17x3355 : Panels.Entry := ⟨((235,14,-98),(-70,202,-139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 3356 in the three-prime certificates modulo 17. -/
def o17x3356 : Panels.Entry := ⟨((85,-238,34),(230,70,-85),(70,59,238)),3,6,4⟩
/-- Rotation entry 3357 in the three-prime certificates modulo 17. -/
def o17x3357 : Panels.Entry := ⟨((-5,-250,50),(-250,-5,-50),(-50,50,245)),4,0,14⟩
/-- Rotation entry 3358 in the three-prime certificates modulo 17. -/
def o17x3358 : Panels.Entry := ⟨((153,-204,0),(96,72,-225),(-180,-135,-120)),0,4,7⟩
/-- Rotation entry 3359 in the three-prime certificates modulo 17. -/
def o17x3359 : Panels.Entry := ⟨((-5,-250,50),(-110,-43,-226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 3360 in the three-prime certificates modulo 17. -/
def o17x3360 : Panels.Entry := ⟨((135,-72,204),(120,225,0),(-180,96,153)),0,5,4⟩
/-- Rotation entry 3361 in the three-prime certificates modulo 17. -/
def o17x3361 : Panels.Entry := ⟨((225,-120,0),(96,180,153),(72,135,-204)),0,2,4⟩
/-- Rotation entry 3362 in the three-prime certificates modulo 17. -/
def o17x3362 : Panels.Entry := ⟨((-63,-120,216),(120,180,135),(216,-135,-12)),0,2,10⟩
/-- Rotation entry 3363 in the three-prime certificates modulo 17. -/
def o17x3363 : Panels.Entry := ⟨((135,-180,120),(-12,135,216),(-216,-120,63)),0,3,10⟩
/-- Rotation entry 3364 in the three-prime certificates modulo 17. -/
def o17x3364 : Panels.Entry := ⟨((133,-106,-190),(206,133,70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 3365 in the three-prime certificates modulo 17. -/
def o17x3365 : Panels.Entry := ⟨((43,-226,110),(-250,-50,-5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 3366 in the three-prime certificates modulo 17. -/
def o17x3366 : Panels.Entry := ⟨((245,-50,-50),(70,146,197),(-10,-203,154)),4,6,8⟩
/-- Rotation entry 3367 in the three-prime certificates modulo 17. -/
def o17x3367 : Panels.Entry := ⟨((155,-14,202),(-70,235,70),(-190,-98,139)),4,6,10⟩
/-- Rotation entry 3368 in the three-prime certificates modulo 17. -/
def o17x3368 : Panels.Entry := ⟨((85,-170,-170),(238,34,85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 3369 in the three-prime certificates modulo 17. -/
def o17x3369 : Panels.Entry := ⟨((-43,-110,226),(-26,230,107),(250,5,50)),4,2,14⟩
/-- Rotation entry 3370 in the three-prime certificates modulo 17. -/
def o17x3370 : Panels.Entry := ⟨((197,-146,70),(50,-50,-245),(-154,-203,10)),4,4,14⟩
/-- Rotation entry 3371 in the three-prime certificates modulo 17. -/
def o17x3371 : Panels.Entry := ⟨((135,-180,120),(180,15,-180),(-120,-180,-135)),0,0,10⟩
/-- Rotation entry 3372 in the three-prime certificates modulo 17. -/
def o17x3372 : Panels.Entry := ⟨((-153,-180,96),(0,120,225),(204,-135,72)),0,2,18⟩
/-- Rotation entry 3373 in the three-prime certificates modulo 17. -/
def o17x3373 : Panels.Entry := ⟨((91,-10,238),(230,70,-85),(62,-245,-34)),3,2,4⟩
/-- Rotation entry 3374 in the three-prime certificates modulo 17. -/
def o17x3374 : Panels.Entry := ⟨((-5,50,250),(110,226,-43),(230,-107,26)),3,6,15⟩
/-- Rotation entry 3375 in the three-prime certificates modulo 17. -/
def o17x3375 : Panels.Entry := ⟨((-85,-170,170),(-170,-85,-170),(-170,170,85)),3,0,0⟩
/-- Rotation entry 3376 in the three-prime certificates modulo 17. -/
def o17x3376 : Panels.Entry := ⟨((-135,-204,72),(-120,0,-225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 3377 in the three-prime certificates modulo 17. -/
def o17x3377 : Panels.Entry := ⟨((-255,0,0),(0,-255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 3378 in the three-prime certificates modulo 17. -/
def o17x3378 : Panels.Entry := ⟨((-153,0,-204),(204,0,-153),(0,255,0)),0,2,0⟩
/-- Rotation entry 3379 in the three-prime certificates modulo 17. -/
def o17x3379 : Panels.Entry := ⟨((-187,-34,170),(34,238,85),(-170,85,-170)),1,4,0⟩
/-- Rotation entry 3380 in the three-prime certificates modulo 17. -/
def o17x3380 : Panels.Entry := ⟨((-187,-34,-170),(170,-85,-170),(34,238,-85)),2,4,0⟩
/-- Rotation entry 3381 in the three-prime certificates modulo 17. -/
def o17x3381 : Panels.Entry := ⟨((-85,-170,-170),(238,-85,-34),(-34,-170,187)),4,3,0⟩
/-- Rotation entry 3382 in the three-prime certificates modulo 17. -/
def o17x3382 : Panels.Entry := ⟨((-155,-170,110),(70,85,230),(-190,170,-5)),2,0,2⟩
/-- Rotation entry 3383 in the three-prime certificates modulo 17. -/
def o17x3383 : Panels.Entry := ⟨((-155,70,-190),(170,-85,-170),(-110,-230,5)),2,0,13⟩
/-- Rotation entry 3384 in the three-prime certificates modulo 17. -/
def o17x3384 : Panels.Entry := ⟨((-245,50,-50),(50,250,5),(50,-5,-250)),3,0,7⟩
/-- Rotation entry 3385 in the three-prime certificates modulo 17. -/
def o17x3385 : Panels.Entry := ⟨((-155,-70,190),(110,-230,5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 3386 in the three-prime certificates modulo 17. -/
def o17x3386 : Panels.Entry := ⟨((-85,-230,-70),(170,-110,155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 3387 in the three-prime certificates modulo 17. -/
def o17x3387 : Panels.Entry := ⟨((-155,-190,-70),(170,-170,85),(110,-5,-230)),4,0,9⟩
/-- Rotation entry 3388 in the three-prime certificates modulo 17. -/
def o17x3388 : Panels.Entry := ⟨((-231,0,108),(0,255,0),(-108,0,-231)),0,3,2⟩
/-- Rotation entry 3389 in the three-prime certificates modulo 17. -/
def o17x3389 : Panels.Entry := ⟨((-63,-120,-216),(216,-135,12),(-120,-180,135)),0,3,9⟩
/-- Rotation entry 3390 in the three-prime certificates modulo 17. -/
def o17x3390 : Panels.Entry := ⟨((-225,0,120),(72,204,135),(-96,153,-180)),0,4,3⟩
/-- Rotation entry 3391 in the three-prime certificates modulo 17. -/
def o17x3391 : Panels.Entry := ⟨((-135,-204,-72),(180,-153,96),(120,0,-225)),0,5,2⟩
/-- Rotation entry 3392 in the three-prime certificates modulo 17. -/
def o17x3392 : Panels.Entry := ⟨((-15,36,-252),(180,-177,-36),(-180,-180,-15)),0,5,11⟩
/-- Rotation entry 3393 in the three-prime certificates modulo 17. -/
def o17x3393 : Panels.Entry := ⟨((-225,-72,96),(120,-135,180),(0,-204,-153)),0,6,11⟩
/-- Rotation entry 3394 in the three-prime certificates modulo 17. -/
def o17x3394 : Panels.Entry := ⟨((-255,0,0),(0,108,231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 3395 in the three-prime certificates modulo 17. -/
def o17x3395 : Panels.Entry := ⟨((-37,-166,-190),(34,187,-170),(-250,50,5)),1,1,9⟩
/-- Rotation entry 3396 in the three-prime certificates modulo 17. -/
def o17x3396 : Panels.Entry := ⟨((-229,-22,110),(110,5,230),(22,-254,-5)),1,1,16⟩
/-- Rotation entry 3397 in the three-prime certificates modulo 17. -/
def o17x3397 : Panels.Entry := ⟨((-245,70,10),(50,197,-154),(-50,-146,-203)),1,5,15⟩
/-- Rotation entry 3398 in the three-prime certificates modulo 17. -/
def o17x3398 : Panels.Entry := ⟨((-245,10,70),(50,203,146),(50,-154,197)),1,6,12⟩
/-- Rotation entry 3399 in the three-prime certificates modulo 17. -/
def o17x3399 : Panels.Entry := ⟨((5,-118,-226),(170,170,-85),(-190,149,-82)),1,6,16⟩
/-- Rotation entry 3400 in the three-prime certificates modulo 17. -/
def o17x3400 : Panels.Entry := ⟨((-235,14,-98),(70,202,-139),(-70,155,190)),2,5,14⟩
/-- Rotation entry 3401 in the three-prime certificates modulo 17. -/
def o17x3401 : Panels.Entry := ⟨((-235,98,-14),(70,190,155),(70,139,-202)),2,6,9⟩
/-- Rotation entry 3402 in the three-prime certificates modulo 17. -/
def o17x3402 : Panels.Entry := ⟨((-37,34,-250),(166,-187,-50),(-190,-170,5)),3,1,3⟩
/-- Rotation entry 3403 in the three-prime certificates modulo 17. -/
def o17x3403 : Panels.Entry := ⟨((-235,70,-70),(14,202,155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 3404 in the three-prime certificates modulo 17. -/
def o17x3404 : Panels.Entry := ⟨((-107,-226,-50),(230,-110,5),(26,43,-250)),3,1,11⟩
/-- Rotation entry 3405 in the three-prime certificates modulo 17. -/
def o17x3405 : Panels.Entry := ⟨((-203,50,-146),(154,50,-197),(10,245,70)),3,3,14⟩
/-- Rotation entry 3406 in the three-prime certificates modulo 17. -/
def o17x3406 : Panels.Entry := ⟨((-245,-10,-70),(-34,238,85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 3407 in the three-prime certificates modulo 17. -/
def o17x3407 : Panels.Entry := ⟨((-149,-118,170),(82,-226,-85),(-190,-5,-170)),4,4,1⟩
/-- Rotation entry 3408 in the three-prime certificates modulo 17. -/
def o17x3408 : Panels.Entry := ⟨((-91,-62,-230),(238,-34,-85),(10,245,-70)),4,4,13⟩
/-- Rotation entry 3409 in the three-prime certificates modulo 17. -/
def o17x3409 : Panels.Entry := ⟨((-85,-170,-170),(226,-118,5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 3410 in the three-prime certificates modulo 17. -/
def o17x3410 : Panels.Entry := ⟨((-245,62,-34),(70,230,-85),(-10,91,238)),4,5,1⟩
/-- Rotation entry 3411 in the three-prime certificates modulo 17. -/
def o17x3411 : Panels.Entry := ⟨((-153,204,0),(0,0,255),(-204,-153,0)),0,4,0⟩
/-- Rotation entry 3412 in the three-prime certificates modulo 17. -/
def o17x3412 : Panels.Entry := ⟨((-225,0,-120),(120,0,-225),(0,-255,0)),0,0,2⟩
/-- Rotation entry 3413 in the three-prime certificates modulo 17. -/
def o17x3413 : Panels.Entry := ⟨((-245,70,-10),(10,70,245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 3414 in the three-prime certificates modulo 17. -/
def o17x3414 : Panels.Entry := ⟨((5,-50,-250),(-50,245,-50),(-250,-50,5)),3,0,15⟩
/-- Rotation entry 3415 in the three-prime certificates modulo 17. -/
def o17x3415 : Panels.Entry := ⟨((-235,70,70),(70,245,-10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 3416 in the three-prime certificates modulo 17. -/
def o17x3416 : Panels.Entry := ⟨((-153,-204,0),(180,-135,-120),(-96,72,-225)),0,1,6⟩
/-- Rotation entry 3417 in the three-prime certificates modulo 17. -/
def o17x3417 : Panels.Entry := ⟨((-135,-180,-120),(72,96,-225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 3418 in the three-prime certificates modulo 17. -/
def o17x3418 : Panels.Entry := ⟨((-153,0,204),(96,225,72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 3419 in the three-prime certificates modulo 17. -/
def o17x3419 : Panels.Entry := ⟨((-177,180,36),(-36,15,-252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 3420 in the three-prime certificates modulo 17. -/
def o17x3420 : Panels.Entry := ⟨((-177,-180,36),(180,-180,-15),(36,15,252)),0,3,14⟩
/-- Rotation entry 3421 in the three-prime certificates modulo 17. -/
def o17x3421 : Panels.Entry := ⟨((-135,-72,204),(120,-225,0),(-180,-96,-153)),0,5,1⟩
/-- Rotation entry 3422 in the three-prime certificates modulo 17. -/
def o17x3422 : Panels.Entry := ⟨((-187,134,110),(170,110,155),(-34,-187,170)),1,1,17⟩
/-- Rotation entry 3423 in the three-prime certificates modulo 17. -/
def o17x3423 : Panels.Entry := ⟨((-85,-70,230),(-34,245,62),(-238,-10,-91)),1,3,18⟩
/-- Rotation entry 3424 in the three-prime certificates modulo 17. -/
def o17x3424 : Panels.Entry := ⟨((-85,-82,-226),(170,149,-118),(170,-190,5)),1,5,18⟩
/-- Rotation entry 3425 in the three-prime certificates modulo 17. -/
def o17x3425 : Panels.Entry := ⟨((-155,58,-194),(110,-181,-142),(-170,-170,85)),1,6,7⟩
/-- Rotation entry 3426 in the three-prime certificates modulo 17. -/
def o17x3426 : Panels.Entry := ⟨((-139,-70,202),(-98,235,14),(-190,-70,-155)),2,3,5⟩
/-- Rotation entry 3427 in the three-prime certificates modulo 17. -/
def o17x3427 : Panels.Entry := ⟨((-197,-50,-154),(70,-245,-10),(146,50,-203)),2,3,7⟩
/-- Rotation entry 3428 in the three-prime certificates modulo 17. -/
def o17x3428 : Panels.Entry := ⟨((-197,70,146),(-50,-245,50),(-154,-10,-203)),2,3,10⟩
/-- Rotation entry 3429 in the three-prime certificates modulo 17. -/
def o17x3429 : Panels.Entry := ⟨((-155,-194,-58),(170,-85,-170),(110,-142,181)),2,6,5⟩
/-- Rotation entry 3430 in the three-prime certificates modulo 17. -/
def o17x3430 : Panels.Entry := ⟨((-155,190,-70),(190,106,-133),(-70,-133,-206)),2,6,15⟩
/-- Rotation entry 3431 in the three-prime certificates modulo 17. -/
def o17x3431 : Panels.Entry := ⟨((-149,-82,190),(-118,226,5),(-170,-85,-170)),3,1,8⟩
/-- Rotation entry 3432 in the three-prime certificates modulo 17. -/
def o17x3432 : Panels.Entry := ⟨((-245,-10,70),(34,-238,85),(62,91,230)),3,1,14⟩
/-- Rotation entry 3433 in the three-prime certificates modulo 17. -/
def o17x3433 : Panels.Entry := ⟨((-155,-58,194),(170,-170,85),(-110,-181,-142)),4,6,6⟩
/-- Rotation entry 3434 in the three-prime certificates modulo 17. -/
def o17x3434 : Panels.Entry := ⟨((-245,50,50),(10,203,-154),(70,146,197)),4,6,8⟩
/-- Rotation entry 3435 in the three-prime certificates modulo 17. -/
def o17x3435 : Panels.Entry := ⟨((-85,170,-170),(170,170,85),(-170,85,170)),2,0,0⟩
/-- Rotation entry 3436 in the three-prime certificates modulo 17. -/
def o17x3436 : Panels.Entry := ⟨((-85,170,170),(-34,-187,170),(-238,-34,-85)),1,1,0⟩
/-- Rotation entry 3437 in the three-prime certificates modulo 17. -/
def o17x3437 : Panels.Entry := ⟨((-135,180,-120),(120,180,135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 3438 in the three-prime certificates modulo 17. -/
def o17x3438 : Panels.Entry := ⟨((-135,-120,180),(-120,-135,-180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 3439 in the three-prime certificates modulo 17. -/
def o17x3439 : Panels.Entry := ⟨((-155,170,-110),(190,170,-5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 3440 in the three-prime certificates modulo 17. -/
def o17x3440 : Panels.Entry := ⟨((-235,70,-70),(-70,10,245),(70,245,10)),3,0,6⟩
/-- Rotation entry 3441 in the three-prime certificates modulo 17. -/
def o17x3441 : Panels.Entry := ⟨((-155,110,170),(190,5,170),(-70,-230,85)),4,0,1⟩
/-- Rotation entry 3442 in the three-prime certificates modulo 17. -/
def o17x3442 : Panels.Entry := ⟨((-231,-108,0),(0,0,-255),(108,-231,0)),0,1,4⟩
/-- Rotation entry 3443 in the three-prime certificates modulo 17. -/
def o17x3443 : Panels.Entry := ⟨((-135,12,216),(120,216,63),(-180,135,-120)),0,5,5⟩
/-- Rotation entry 3444 in the three-prime certificates modulo 17. -/
def o17x3444 : Panels.Entry := ⟨((-225,-96,72),(0,-153,-204),(120,-180,135)),0,5,16⟩
/-- Rotation entry 3445 in the three-prime certificates modulo 17. -/
def o17x3445 : Panels.Entry := ⟨((-187,170,-34),(134,110,-187),(110,155,170)),1,3,1⟩
/-- Rotation entry 3446 in the three-prime certificates modulo 17. -/
def o17x3446 : Panels.Entry := ⟨((-85,-142,194),(170,110,155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 3447 in the three-prime certificates modulo 17. -/
def o17x3447 : Panels.Entry := ⟨((-155,70,190),(190,133,106),(70,-206,133)),1,6,14⟩
/-- Rotation entry 3448 in the three-prime certificates modulo 17. -/
def o17x3448 : Panels.Entry := ⟨((-85,238,-34),(70,59,238),(-230,-70,85)),3,6,4⟩
/-- Rotation entry 3449 in the three-prime certificates modulo 17. -/
def o17x3449 : Panels.Entry := ⟨((-155,194,58),(-110,-142,181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 3450 in the three-prime certificates modulo 17. -/
def o17x3450 : Panels.Entry := ⟨((-85,34,238),(170,187,34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 3451 in the three-prime certificates modulo 17. -/
def o17x3451 : Panels.Entry := ⟨((-255,0,0),(0,225,-120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 3452 in the three-prime certificates modulo 17. -/
def o17x3452 : Panels.Entry := ⟨((-85,170,-170),(230,5,-110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 3453 in the three-prime certificates modulo 17. -/
def o17x3453 : Panels.Entry := ⟨((-5,-50,-250),(-50,-245,50),(-250,50,-5)),2,0,10⟩
/-- Rotation entry 3454 in the three-prime certificates modulo 17. -/
def o17x3454 : Panels.Entry := ⟨((-135,72,-204),(-180,96,153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 3455 in the three-prime certificates modulo 17. -/
def o17x3455 : Panels.Entry := ⟨((15,36,-252),(-180,180,15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 3456 in the three-prime certificates modulo 17. -/
def o17x3456 : Panels.Entry := ⟨((85,-170,-170),(142,181,-110),(-194,58,-155)),1,1,13⟩
/-- Rotation entry 3457 in the three-prime certificates modulo 17. -/
def o17x3457 : Panels.Entry := ⟨((-43,110,-226),(-26,-230,-107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 3458 in the three-prime certificates modulo 17. -/
def o17x3458 : Panels.Entry := ⟨((-43,-250,-26),(226,-50,107),(-110,-5,230)),2,3,15⟩
/-- Rotation entry 3459 in the three-prime certificates modulo 17. -/
def o17x3459 : Panels.Entry := ⟨((5,-250,-50),(-190,-37,166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 3460 in the three-prime certificates modulo 17. -/
def o17x3460 : Panels.Entry := ⟨((-5,-250,-50),(-110,-43,226),(-230,26,-107)),3,5,13⟩
/-- Rotation entry 3461 in the three-prime certificates modulo 17. -/
def o17x3461 : Panels.Entry := ⟨((-187,34,-170),(110,-170,-155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 3462 in the three-prime certificates modulo 17. -/
def o17x3462 : Panels.Entry := ⟨((-85,-230,70),(238,-91,-10),(34,62,245)),4,1,17⟩
/-- Rotation entry 3463 in the three-prime certificates modulo 17. -/
def o17x3463 : Panels.Entry := ⟨((-245,-70,-10),(-50,146,203),(-50,197,-154)),4,5,10⟩
/-- Rotation entry 3464 in the three-prime certificates modulo 17. -/
def o17x3464 : Panels.Entry := ⟨((-37,-250,-34),(190,-5,-170),(166,-50,187)),1,3,4⟩
/-- Rotation entry 3465 in the three-prime certificates modulo 17. -/
def o17x3465 : Panels.Entry := ⟨((-155,-58,-194),(-170,170,85),(-110,-181,142)),3,5,5⟩
/-- Rotation entry 3466 in the three-prime certificates modulo 17. -/
def o17x3466 : Panels.Entry := ⟨((-135,-216,12),(-180,120,135),(120,-63,216)),0,5,7⟩
/-- Rotation entry 3467 in the three-prime certificates modulo 17. -/
def o17x3467 : Panels.Entry := ⟨((-155,-170,-110),(-58,170,-181),(-194,85,142)),1,3,3⟩
/-- Rotation entry 3468 in the three-prime certificates modulo 17. -/
def o17x3468 : Panels.Entry := ⟨((-235,-98,-14),(-70,190,-155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 3469 in the three-prime certificates modulo 17. -/
def o17x3469 : Panels.Entry := ⟨((15,180,-180),(180,-135,-120),(-180,-120,-135)),0,0,6⟩
/-- Rotation entry 3470 in the three-prime certificates modulo 17. -/
def o17x3470 : Panels.Entry := ⟨((-245,-10,70),(-10,-245,-70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 3471 in the three-prime certificates modulo 17. -/
def o17x3471 : Panels.Entry := ⟨((-245,-10,-70),(-10,-245,70),(70,-70,-235)),4,0,13⟩
/-- Rotation entry 3472 in the three-prime certificates modulo 17. -/
def o17x3472 : Panels.Entry := ⟨((-85,70,230),(34,245,-62),(-238,10,-91)),3,3,17⟩
/-- Rotation entry 3473 in the three-prime certificates modulo 17. -/
def o17x3473 : Panels.Entry := ⟨((-155,190,70),(-110,-5,-230),(-170,-170,85)),1,0,16⟩
/-- Rotation entry 3474 in the three-prime certificates modulo 17. -/
def o17x3474 : Panels.Entry := ⟨((5,-230,110),(170,85,170),(-190,70,155)),3,0,8⟩
/-- Rotation entry 3475 in the three-prime certificates modulo 17. -/
def o17x3475 : Panels.Entry := ⟨((-225,72,96),(0,204,-153),(120,135,180)),0,5,13⟩
/-- Rotation entry 3476 in the three-prime certificates modulo 17. -/
def o17x3476 : Panels.Entry := ⟨((5,-190,170),(-50,166,187),(-250,-37,-34)),1,6,1⟩
/-- Rotation entry 3477 in the three-prime certificates modulo 17. -/
def o17x3477 : Panels.Entry := ⟨((-235,14,98),(-70,155,-190),(70,202,139)),1,6,13⟩
/-- Rotation entry 3478 in the three-prime certificates modulo 17. -/
def o17x3478 : Panels.Entry := ⟨((-139,-190,-98),(70,70,-235),(202,-155,14)),2,3,11⟩
/-- Rotation entry 3479 in the three-prime certificates modulo 17. -/
def o17x3479 : Panels.Entry := ⟨((-245,-34,-62),(-70,85,230),(-10,238,-91)),3,5,3⟩
/-- Rotation entry 3480 in the three-prime certificates modulo 17. -/
def o17x3480 : Panels.Entry := ⟨((-225,-120,0),(0,0,-255),(-120,225,0)),0,0,1⟩
/-- Rotation entry 3481 in the three-prime certificates modulo 17. -/
def o17x3481 : Panels.Entry := ⟨((-85,170,170),(70,190,-155),(-230,-5,-110)),1,0,10⟩
/-- Rotation entry 3482 in the three-prime certificates modulo 17. -/
def o17x3482 : Panels.Entry := ⟨((-135,216,-12),(180,120,135),(-120,-63,216)),0,5,6⟩
/-- Rotation entry 3483 in the three-prime certificates modulo 17. -/
def o17x3483 : Panels.Entry := ⟨((-155,-190,70),(-170,170,85),(110,-5,230)),3,0,10⟩
/-- Rotation entry 3484 in the three-prime certificates modulo 17. -/
def o17x3484 : Panels.Entry := ⟨((5,-230,-110),(-190,70,-155),(-170,-85,170)),4,0,7⟩
/-- Rotation entry 3485 in the three-prime certificates modulo 17. -/
def o17x3485 : Panels.Entry := ⟨((-225,-96,-72),(0,-153,204),(-120,180,135)),0,6,15⟩
/-- Rotation entry 3486 in the three-prime certificates modulo 17. -/
def o17x3486 : Panels.Entry := ⟨((-255,0,0),(0,-39,-252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 3487 in the three-prime certificates modulo 17. -/
def o17x3487 : Panels.Entry := ⟨((5,-170,190),(250,-34,-37),(-50,-187,-166)),4,5,3⟩
/-- Rotation entry 3488 in the three-prime certificates modulo 17. -/
def o17x3488 : Panels.Entry := ⟨((-153,-204,0),(-204,153,0),(0,0,-255)),0,1,0⟩
/-- Rotation entry 3489 in the three-prime certificates modulo 17. -/
def o17x3489 : Panels.Entry := ⟨((5,-110,-230),(190,155,-70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 3490 in the three-prime certificates modulo 17. -/
def o17x3490 : Panels.Entry := ⟨((39,0,-252),(252,0,39),(0,-255,0)),0,3,3⟩
/-- Rotation entry 3491 in the three-prime certificates modulo 17. -/
def o17x3491 : Panels.Entry := ⟨((-15,-180,-180),(252,-36,15),(-36,-177,180)),0,4,5⟩
/-- Rotation entry 3492 in the three-prime certificates modulo 17. -/
def o17x3492 : Panels.Entry := ⟨((-135,-120,-180),(-12,216,-135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 3493 in the three-prime certificates modulo 17. -/
def o17x3493 : Panels.Entry := ⟨((135,-72,-204),(180,-96,153),(-120,-225,0)),0,6,4⟩
/-- Rotation entry 3494 in the three-prime certificates modulo 17. -/
def o17x3494 : Panels.Entry := ⟨((-235,-70,-70),(-98,190,139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 3495 in the three-prime certificates modulo 17. -/
def o17x3495 : Panels.Entry := ⟨((-203,-50,-146),(-10,245,-70),(154,-50,-197)),1,3,12⟩
/-- Rotation entry 3496 in the three-prime certificates modulo 17. -/
def o17x3496 : Panels.Entry := ⟨((-133,-206,-70),(190,-70,-155),(106,-133,190)),3,4,8⟩
/-- Rotation entry 3497 in the three-prime certificates modulo 17. -/
def o17x3497 : Panels.Entry := ⟨((-85,-170,170),(226,-118,-5),(-82,-149,-190)),3,4,16⟩
/-- Rotation entry 3498 in the three-prime certificates modulo 17. -/
def o17x3498 : Panels.Entry := ⟨((-85,-238,34),(-70,59,238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 3499 in the three-prime certificates modulo 17. -/
def o17x3499 : Panels.Entry := ⟨((107,50,-226),(-26,250,43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 3500 in the three-prime certificates modulo 17. -/
def o17x3500 : Panels.Entry := ⟨((85,-70,-230),(170,190,5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 3501 in the three-prime certificates modulo 17. -/
def o17x3501 : Panels.Entry := ⟨((-225,0,-120),(-120,0,225),(0,-255,0)),0,0,2⟩
/-- Rotation entry 3502 in the three-prime certificates modulo 17. -/
def o17x3502 : Panels.Entry := ⟨((-5,-230,110),(190,70,155),(-170,85,170)),2,0,5⟩
/-- Rotation entry 3503 in the three-prime certificates modulo 17. -/
def o17x3503 : Panels.Entry := ⟨((-155,-202,14),(70,-70,-235),(190,-139,98)),4,5,13⟩
/-- Rotation entry 3504 in the three-prime certificates modulo 17. -/
def o17x3504 : Panels.Entry := ⟨((-155,-110,-170),(-170,187,34),(110,134,-187)),1,6,4⟩
/-- Rotation entry 3505 in the three-prime certificates modulo 17. -/
def o17x3505 : Panels.Entry := ⟨((-5,-190,170),(118,149,170),(-226,82,85)),4,1,4⟩
/-- Rotation entry 3506 in the three-prime certificates modulo 17. -/
def o17x3506 : Panels.Entry := ⟨((-15,-252,-36),(-180,36,-177),(-180,-15,180)),0,5,10⟩
/-- Rotation entry 3507 in the three-prime certificates modulo 17. -/
def o17x3507 : Panels.Entry := ⟨((85,-170,170),(194,-58,-155),(-142,-181,-110)),2,1,14⟩
/-- Rotation entry 3508 in the three-prime certificates modulo 17. -/
def o17x3508 : Panels.Entry := ⟨((-43,26,-250),(-226,107,50),(-110,-230,-5)),1,1,14⟩
/-- Rotation entry 3509 in the three-prime certificates modulo 17. -/
def o17x3509 : Panels.Entry := ⟨((-85,-170,-170),(-70,190,-155),(230,-5,-110)),4,0,15⟩
/-- Rotation entry 3510 in the three-prime certificates modulo 17. -/
def o17x3510 : Panels.Entry := ⟨((-5,-230,-110),(22,-110,229),(254,5,-22)),1,3,6⟩
/-- Rotation entry 3511 in the three-prime certificates modulo 17. -/
def o17x3511 : Panels.Entry := ⟨((-5,230,-110),(170,85,170),(-190,70,155)),3,0,8⟩
/-- Rotation entry 3512 in the three-prime certificates modulo 17. -/
def o17x3512 : Panels.Entry := ⟨((-15,180,-180),(36,180,177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 3513 in the three-prime certificates modulo 17. -/
def o17x3513 : Panels.Entry := ⟨((-135,180,-120),(216,120,-63),(-12,135,216)),0,3,10⟩
/-- Rotation entry 3514 in the three-prime certificates modulo 17. -/
def o17x3514 : Panels.Entry := ⟨((-135,180,120),(204,153,0),(-72,96,-225)),0,4,9⟩
/-- Rotation entry 3515 in the three-prime certificates modulo 17. -/
def o17x3515 : Panels.Entry := ⟨((-15,36,-252),(180,180,15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 3516 in the three-prime certificates modulo 17. -/
def o17x3516 : Panels.Entry := ⟨((-235,-70,-70),(98,-190,-139),(-14,-155,202)),1,3,8⟩
/-- Rotation entry 3517 in the three-prime certificates modulo 17. -/
def o17x3517 : Panels.Entry := ⟨((-203,10,154),(-50,-245,-50),(-146,70,-197)),1,3,9⟩
/-- Rotation entry 3518 in the three-prime certificates modulo 17. -/
def o17x3518 : Panels.Entry := ⟨((-203,-50,-146),(10,-245,70),(154,-50,-197)),1,3,12⟩
/-- Rotation entry 3519 in the three-prime certificates modulo 17. -/
def o17x3519 : Panels.Entry := ⟨((-245,-50,-50),(70,-197,-146),(-10,-154,203)),1,5,5⟩
/-- Rotation entry 3520 in the three-prime certificates modulo 17. -/
def o17x3520 : Panels.Entry := ⟨((-245,34,-62),(-10,-238,-91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 3521 in the three-prime certificates modulo 17. -/
def o17x3521 : Panels.Entry := ⟨((-107,26,-230),(226,-43,-110),(-50,-250,-5)),3,4,7⟩
/-- Rotation entry 3522 in the three-prime certificates modulo 17. -/
def o17x3522 : Panels.Entry := ⟨((-85,238,-34),(230,91,62),(70,-10,-245)),3,6,6⟩
/-- Rotation entry 3523 in the three-prime certificates modulo 17. -/
def o17x3523 : Panels.Entry := ⟨((-85,70,-230),(238,59,-70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 3524 in the three-prime certificates modulo 17. -/
def o17x3524 : Panels.Entry := ⟨((-245,-70,-10),(50,-146,-203),(-50,197,-154)),4,5,10⟩
/-- Rotation entry 3525 in the three-prime certificates modulo 17. -/
def o17x3525 : Panels.Entry := ⟨((-187,-34,170),(34,238,85),(170,-85,170)),1,4,0⟩
/-- Rotation entry 3526 in the three-prime certificates modulo 17. -/
def o17x3526 : Panels.Entry := ⟨((-231,108,0),(108,231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 3527 in the three-prime certificates modulo 17. -/
def o17x3527 : Panels.Entry := ⟨((-59,70,238),(-70,230,-85),(-238,-85,-34)),1,2,4⟩
/-- Rotation entry 3528 in the three-prime certificates modulo 17. -/
def o17x3528 : Panels.Entry := ⟨((-139,-70,-202),(98,-235,14),(-190,-70,155)),1,2,6⟩
/-- Rotation entry 3529 in the three-prime certificates modulo 17. -/
def o17x3529 : Panels.Entry := ⟨((-107,-50,226),(230,5,110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 3530 in the three-prime certificates modulo 17. -/
def o17x3530 : Panels.Entry := ⟨((5,-190,170),(50,-166,-187),(-250,-37,-34)),1,6,1⟩
/-- Rotation entry 3531 in the three-prime certificates modulo 17. -/
def o17x3531 : Panels.Entry := ⟨((-245,70,-10),(62,230,91),(-34,-85,238)),2,2,16⟩
/-- Rotation entry 3532 in the three-prime certificates modulo 17. -/
def o17x3532 : Panels.Entry := ⟨((-235,14,-98),(70,-155,-190),(-70,-202,139)),2,5,14⟩
/-- Rotation entry 3533 in the three-prime certificates modulo 17. -/
def o17x3533 : Panels.Entry := ⟨((-181,142,110),(170,85,170),(-58,-194,155)),3,1,12⟩
/-- Rotation entry 3534 in the three-prime certificates modulo 17. -/
def o17x3534 : Panels.Entry := ⟨((-133,70,206),(106,-190,133),(-190,-155,-70)),3,2,5⟩
/-- Rotation entry 3535 in the three-prime certificates modulo 17. -/
def o17x3535 : Panels.Entry := ⟨((-229,-110,-22),(22,5,-254),(-110,230,-5)),3,2,12⟩
/-- Rotation entry 3536 in the three-prime certificates modulo 17. -/
def o17x3536 : Panels.Entry := ⟨((-139,190,98),(70,-70,235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 3537 in the three-prime certificates modulo 17. -/
def o17x3537 : Panels.Entry := ⟨((-85,-170,170),(82,149,190),(-226,118,5)),3,4,16⟩
/-- Rotation entry 3538 in the three-prime certificates modulo 17. -/
def o17x3538 : Panels.Entry := ⟨((-197,146,-70),(50,-50,-245),(-154,-203,10)),4,4,14⟩
/-- Rotation entry 3539 in the three-prime certificates modulo 17. -/
def o17x3539 : Panels.Entry := ⟨((-255,0,0),(0,-204,-153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 3540 in the three-prime certificates modulo 17. -/
def o17x3540 : Panels.Entry := ⟨((5,110,230),(190,-155,70),(-170,-170,85)),1,0,7⟩
/-- Rotation entry 3541 in the three-prime certificates modulo 17. -/
def o17x3541 : Panels.Entry := ⟨((-85,170,170),(230,110,5),(70,-155,190)),1,0,13⟩
/-- Rotation entry 3542 in the three-prime certificates modulo 17. -/
def o17x3542 : Panels.Entry := ⟨((-135,120,180),(216,63,120),(12,216,-135)),0,1,11⟩
/-- Rotation entry 3543 in the three-prime certificates modulo 17. -/
def o17x3543 : Panels.Entry := ⟨((-15,-180,180),(252,-36,-15),(36,177,180)),0,4,6⟩
/-- Rotation entry 3544 in the three-prime certificates modulo 17. -/
def o17x3544 : Panels.Entry := ⟨((-135,-120,180),(12,-216,-135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 3545 in the three-prime certificates modulo 17. -/
def o17x3545 : Panels.Entry := ⟨((-245,-62,34),(-70,230,-85),(10,91,238)),1,5,4⟩
/-- Rotation entry 3546 in the three-prime certificates modulo 17. -/
def o17x3546 : Panels.Entry := ⟨((-5,-50,250),(230,107,26),(110,-226,-43)),1,5,9⟩
/-- Rotation entry 3547 in the three-prime certificates modulo 17. -/
def o17x3547 : Panels.Entry := ⟨((-229,110,22),(-22,5,-254),(110,230,-5)),2,3,13⟩
/-- Rotation entry 3548 in the three-prime certificates modulo 17. -/
def o17x3548 : Panels.Entry := ⟨((-155,-110,170),(58,181,170),(194,-142,85)),2,4,4⟩
/-- Rotation entry 3549 in the three-prime certificates modulo 17. -/
def o17x3549 : Panels.Entry := ⟨((-155,-110,170),(-110,-134,-187),(170,-187,34)),2,5,4⟩
/-- Rotation entry 3550 in the three-prime certificates modulo 17. -/
def o17x3550 : Panels.Entry := ⟨((-155,58,194),(-110,181,-142),(170,170,85)),2,5,8⟩
/-- Rotation entry 3551 in the three-prime certificates modulo 17. -/
def o17x3551 : Panels.Entry := ⟨((-133,190,106),(-206,-70,-133),(-70,-155,190)),4,2,12⟩
/-- Rotation entry 3552 in the three-prime certificates modulo 17. -/
def o17x3552 : Panels.Entry := ⟨((-43,-110,226),(250,5,50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 3553 in the three-prime certificates modulo 17. -/
def o17x3553 : Panels.Entry := ⟨((-85,-230,70),(238,-70,59),(34,-85,-238)),4,2,17⟩
/-- Rotation entry 3554 in the three-prime certificates modulo 17. -/
def o17x3554 : Panels.Entry := ⟨((-43,-26,250),(-110,230,5),(-226,-107,-50)),4,4,11⟩
/-- Rotation entry 3555 in the three-prime certificates modulo 17. -/
def o17x3555 : Panels.Entry := ⟨((-245,50,50),(-70,-197,-146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 3556 in the three-prime certificates modulo 17. -/
def o17x3556 : Panels.Entry := ⟨((-5,-22,254),(230,-110,-5),(110,229,22)),4,5,12⟩
/-- Rotation entry 3557 in the three-prime certificates modulo 17. -/
def o17x3557 : Panels.Entry := ⟨((-5,-110,230),(-170,-170,-85),(-190,155,70)),2,0,8⟩
/-- Rotation entry 3558 in the three-prime certificates modulo 17. -/
def o17x3558 : Panels.Entry := ⟨((-203,146,50),(-154,-197,-50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 3559 in the three-prime certificates modulo 17. -/
def o17x3559 : Panels.Entry := ⟨((107,-50,226),(230,-5,-110),(-26,-250,-43)),4,2,15⟩
/-- Rotation entry 3560 in the three-prime certificates modulo 17. -/
def o17x3560 : Panels.Entry := ⟨((-177,-36,180),(-180,-15,-180),(36,-252,-15)),0,1,9⟩
/-- Rotation entry 3561 in the three-prime certificates modulo 17. -/
def o17x3561 : Panels.Entry := ⟨((155,-190,70),(-14,-98,-235),(-202,-139,70)),2,4,15⟩
/-- Rotation entry 3562 in the three-prime certificates modulo 17. -/
def o17x3562 : Panels.Entry := ⟨((39,-252,0),(0,0,-255),(-252,-39,0)),0,4,4⟩
/-- Rotation entry 3563 in the three-prime certificates modulo 17. -/
def o17x3563 : Panels.Entry := ⟨((-63,-216,120),(-120,135,180),(-216,-12,-135)),0,4,12⟩
/-- Rotation entry 3564 in the three-prime certificates modulo 17. -/
def o17x3564 : Panels.Entry := ⟨((-133,-70,206),(-190,155,-70),(-106,-190,-133)),1,2,7⟩
/-- Rotation entry 3565 in the three-prime certificates modulo 17. -/
def o17x3565 : Panels.Entry := ⟨((-187,50,-166),(170,5,-190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 3566 in the three-prime certificates modulo 17. -/
def o17x3566 : Panels.Entry := ⟨((5,-250,50),(230,26,107),(-110,43,226)),1,6,11⟩
/-- Rotation entry 3567 in the three-prime certificates modulo 17. -/
def o17x3567 : Panels.Entry := ⟨((-43,-226,-110),(26,107,-230),(-250,50,-5)),2,4,10⟩
/-- Rotation entry 3568 in the three-prime certificates modulo 17. -/
def o17x3568 : Panels.Entry := ⟨((-85,-70,-230),(34,238,-85),(-238,59,70)),2,4,17⟩
/-- Rotation entry 3569 in the three-prime certificates modulo 17. -/
def o17x3569 : Panels.Entry := ⟨((-85,-34,238),(-230,85,-70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 3570 in the three-prime certificates modulo 17. -/
def o17x3570 : Panels.Entry := ⟨((-187,-170,34),(50,-5,250),(166,-190,-37)),4,2,8⟩
/-- Rotation entry 3571 in the three-prime certificates modulo 17. -/
def o17x3571 : Panels.Entry := ⟨((-203,-10,-154),(146,70,-197),(50,-245,-50)),4,2,16⟩
/-- Rotation entry 3572 in the three-prime certificates modulo 17. -/
def o17x3572 : Panels.Entry := ⟨((-5,-190,170),(-50,-166,-187),(-250,37,34)),4,6,4⟩
/-- Rotation entry 3573 in the three-prime certificates modulo 17. -/
def o17x3573 : Panels.Entry := ⟨((-155,-70,-190),(70,206,-133),(-190,133,106)),4,6,11⟩
/-- Rotation entry 3574 in the three-prime certificates modulo 17. -/
def o17x3574 : Panels.Entry := ⟨((-187,170,34),(-34,-85,238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 3575 in the three-prime certificates modulo 17. -/
def o17x3575 : Panels.Entry := ⟨((155,-202,14),(70,70,235),(-190,-139,98)),1,5,12⟩
/-- Rotation entry 3576 in the three-prime certificates modulo 17. -/
def o17x3576 : Panels.Entry := ⟨((91,-62,230),(-10,245,70),(-238,-34,85)),2,1,11⟩
/-- Rotation entry 3577 in the three-prime certificates modulo 17. -/
def o17x3577 : Panels.Entry := ⟨((-181,142,-110),(-58,-194,-155),(-170,-85,170)),4,1,11⟩
/-- Rotation entry 3578 in the three-prime certificates modulo 17. -/
def o17x3578 : Panels.Entry := ⟨((135,12,216),(120,-216,-63),(-180,-135,120)),0,5,8⟩
/-- Rotation entry 3579 in the three-prime certificates modulo 17. -/
def o17x3579 : Panels.Entry := ⟨((-5,-226,-118),(170,85,-170),(190,-82,149)),4,5,11⟩
/-- Rotation entry 3580 in the three-prime certificates modulo 17. -/
def o17x3580 : Panels.Entry := ⟨((-245,10,-70),(-50,154,197),(50,203,-146)),2,5,11⟩
/-- Rotation entry 3581 in the three-prime certificates modulo 17. -/
def o17x3581 : Panels.Entry := ⟨((5,-50,250),(110,226,43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 3582 in the three-prime certificates modulo 17. -/
def o17x3582 : Panels.Entry := ⟨((-135,72,204),(120,225,0),(180,-96,153)),0,6,4⟩
/-- Rotation entry 3583 in the three-prime certificates modulo 17. -/
def o17x3583 : Panels.Entry := ⟨((-85,-226,-82),(170,5,-190),(-170,118,-149)),1,6,17⟩
/-- Rotation entry 3584 in the three-prime certificates modulo 17. -/
def o17x3584 : Panels.Entry := ⟨((-91,-10,238),(230,-70,85),(62,245,34)),2,3,1⟩
/-- Rotation entry 3585 in the three-prime certificates modulo 17. -/
def o17x3585 : Panels.Entry := ⟨((-245,-50,50),(10,-203,-154),(-70,146,-197)),2,5,6⟩
/-- Rotation entry 3586 in the three-prime certificates modulo 17. -/
def o17x3586 : Panels.Entry := ⟨((-187,-170,34),(-166,190,37),(-50,5,-250)),4,2,8⟩
/-- Rotation entry 3587 in the three-prime certificates modulo 17. -/
def o17x3587 : Panels.Entry := ⟨((-135,-180,120),(-216,120,-63),(-12,-135,-216)),0,2,15⟩
/-- Rotation entry 3588 in the three-prime certificates modulo 17. -/
def o17x3588 : Panels.Entry := ⟨((-91,62,230),(-238,-34,-85),(10,-245,70)),1,1,12⟩
/-- Rotation entry 3589 in the three-prime certificates modulo 17. -/
def o17x3589 : Panels.Entry := ⟨((-155,190,-70),(110,5,-230),(170,170,85)),2,0,15⟩
/-- Rotation entry 3590 in the three-prime certificates modulo 17. -/
def o17x3590 : Panels.Entry := ⟨((85,230,-70),(170,-110,-155),(-170,5,-190)),4,0,17⟩
/-- Rotation entry 3591 in the three-prime certificates modulo 17. -/
def o17x3591 : Panels.Entry := ⟨((-135,204,72),(-180,-153,96),(120,0,225)),0,5,3⟩
/-- Rotation entry 3592 in the three-prime certificates modulo 17. -/
def o17x3592 : Panels.Entry := ⟨((-15,252,36),(-180,15,-180),(-180,-36,177)),0,5,15⟩
/-- Rotation entry 3593 in the three-prime certificates modulo 17. -/
def o17x3593 : Panels.Entry := ⟨((-85,230,-70),(34,-62,-245),(238,91,10)),1,4,17⟩
/-- Rotation entry 3594 in the three-prime certificates modulo 17. -/
def o17x3594 : Panels.Entry := ⟨((37,190,-166),(-250,5,-50),(-34,170,187)),2,3,12⟩
/-- Rotation entry 3595 in the three-prime certificates modulo 17. -/
def o17x3595 : Panels.Entry := ⟨((-5,250,50),(-190,-37,166),(-170,34,-187)),2,6,12⟩
/-- Rotation entry 3596 in the three-prime certificates modulo 17. -/
def o17x3596 : Panels.Entry := ⟨((187,134,-110),(170,-110,155),(-34,187,170)),3,4,18⟩
/-- Rotation entry 3597 in the three-prime certificates modulo 17. -/
def o17x3597 : Panels.Entry := ⟨((5,250,50),(-230,26,-107),(110,43,-226)),3,5,13⟩
/-- Rotation entry 3598 in the three-prime certificates modulo 17. -/
def o17x3598 : Panels.Entry := ⟨((-107,230,26),(-226,-110,43),(-50,5,-250)),4,3,8⟩
/-- Rotation entry 3599 in the three-prime certificates modulo 17. -/
def o17x3599 : Panels.Entry := ⟨((-85,238,34),(-230,-70,-85),(70,59,-238)),4,5,4⟩
/-- Rotation entry 3600 in the three-prime certificates modulo 17. -/
def o17x3600 : Panels.Entry := ⟨((5,250,-50),(-170,-34,-187),(190,-37,-166)),4,5,14⟩
/-- Rotation entry 3601 in the three-prime certificates modulo 17. -/
def o17x3601 : Panels.Entry := ⟨((-155,110,170),(110,-134,187),(170,187,34)),4,6,1⟩
/-- Rotation entry 3602 in the three-prime certificates modulo 17. -/
def o17x3602 : Panels.Entry := ⟨((-85,230,70),(-170,-5,-190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 3603 in the three-prime certificates modulo 17. -/
def o17x3603 : Panels.Entry := ⟨((-153,0,204),(-180,120,-135),(96,225,72)),0,3,8⟩
/-- Rotation entry 3604 in the three-prime certificates modulo 17. -/
def o17x3604 : Panels.Entry := ⟨((-135,180,120),(-204,-153,0),(-72,96,-225)),0,4,9⟩
/-- Rotation entry 3605 in the three-prime certificates modulo 17. -/
def o17x3605 : Panels.Entry := ⟨((15,36,252),(180,-180,15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 3606 in the three-prime certificates modulo 17. -/
def o17x3606 : Panels.Entry := ⟨((37,166,-190),(250,-50,5),(34,187,170)),2,1,10⟩
/-- Rotation entry 3607 in the three-prime certificates modulo 17. -/
def o17x3607 : Panels.Entry := ⟨((155,190,-70),(-202,139,-70),(14,-98,-235)),3,1,10⟩
/-- Rotation entry 3608 in the three-prime certificates modulo 17. -/
def o17x3608 : Panels.Entry := ⟨((-37,250,-34),(-190,-5,170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 3609 in the three-prime certificates modulo 17. -/
def o17x3609 : Panels.Entry := ⟨((-91,62,230),(-238,-34,-85),(-10,245,-70)),1,1,12⟩
/-- Rotation entry 3610 in the three-prime certificates modulo 17. -/
def o17x3610 : Panels.Entry := ⟨((229,110,-22),(22,5,254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 3611 in the three-prime certificates modulo 17. -/
def o17x3611 : Panels.Entry := ⟨((135,-120,180),(216,63,-120),(12,216,135)),0,1,12⟩
/-- Rotation entry 3612 in the three-prime certificates modulo 17. -/
def o17x3612 : Panels.Entry := ⟨((-155,170,-110),(-58,-170,-181),(194,85,-142)),3,3,3⟩
/-- Rotation entry 3613 in the three-prime certificates modulo 17. -/
def o17x3613 : Panels.Entry := ⟨((85,238,34),(170,-85,170),(170,-34,-187)),1,5,0⟩
/-- Rotation entry 3614 in the three-prime certificates modulo 17. -/
def o17x3614 : Panels.Entry := ⟨((-155,170,110),(-190,-170,-5),(-70,85,-230)),4,0,2⟩
/-- Rotation entry 3615 in the three-prime certificates modulo 17. -/
def o17x3615 : Panels.Entry := ⟨((135,180,-120),(204,-153,0),(-72,-96,-225)),0,1,15⟩
/-- Rotation entry 3616 in the three-prime certificates modulo 17. -/
def o17x3616 : Panels.Entry := ⟨((15,180,180),(-252,-15,36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 3617 in the three-prime certificates modulo 17. -/
def o17x3617 : Panels.Entry := ⟨((-85,70,230),(-238,-59,-70),(-34,238,-85)),3,1,17⟩
/-- Rotation entry 3618 in the three-prime certificates modulo 17. -/
def o17x3618 : Panels.Entry := ⟨((85,230,70),(238,-91,10),(34,62,-245)),3,1,18⟩
/-- Rotation entry 3619 in the three-prime certificates modulo 17. -/
def o17x3619 : Panels.Entry := ⟨((155,70,-190),(190,-133,106),(70,206,133)),3,5,12⟩
/-- Rotation entry 3620 in the three-prime certificates modulo 17. -/
def o17x3620 : Panels.Entry := ⟨((-85,226,-82),(-170,-118,-149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 3621 in the three-prime certificates modulo 17. -/
def o17x3621 : Panels.Entry := ⟨((245,70,-10),(50,-197,-154),(-50,146,-203)),3,6,9⟩
/-- Rotation entry 3622 in the three-prime certificates modulo 17. -/
def o17x3622 : Panels.Entry := ⟨((155,190,70),(70,-133,206),(-190,106,133)),4,5,9⟩
/-- Rotation entry 3623 in the three-prime certificates modulo 17. -/
def o17x3623 : Panels.Entry := ⟨((-203,146,-50),(-154,-197,50),(-10,70,245)),3,1,9⟩
/-- Rotation entry 3624 in the three-prime certificates modulo 17. -/
def o17x3624 : Panels.Entry := ⟨((-5,250,-50),(250,-5,-50),(-50,-50,-245)),1,0,11⟩
/-- Rotation entry 3625 in the three-prime certificates modulo 17. -/
def o17x3625 : Panels.Entry := ⟨((5,50,-250),(-250,50,5),(50,245,50)),1,0,9⟩
/-- Rotation entry 3626 in the three-prime certificates modulo 17. -/
def o17x3626 : Panels.Entry := ⟨((37,250,34),(166,-50,187),(-190,5,170)),1,3,4⟩
/-- Rotation entry 3627 in the three-prime certificates modulo 17. -/
def o17x3627 : Panels.Entry := ⟨((-225,120,0),(-72,-135,-204),(96,180,-153)),0,3,4⟩
/-- Rotation entry 3628 in the three-prime certificates modulo 17. -/
def o17x3628 : Panels.Entry := ⟨((-155,110,-170),(-170,-187,34),(-110,134,187)),3,5,1⟩
/-- Rotation entry 3629 in the three-prime certificates modulo 17. -/
def o17x3629 : Panels.Entry := ⟨((-5,230,-110),(250,26,43),(50,-107,-226)),3,5,8⟩
/-- Rotation entry 3630 in the three-prime certificates modulo 17. -/
def o17x3630 : Panels.Entry := ⟨((5,226,-118),(190,-82,-149),(-170,-85,-170)),3,6,12⟩
/-- Rotation entry 3631 in the three-prime certificates modulo 17. -/
def o17x3631 : Panels.Entry := ⟨((-5,170,190),(250,-34,37),(-50,-187,166)),3,6,2⟩
/-- Rotation entry 3632 in the three-prime certificates modulo 17. -/
def o17x3632 : Panels.Entry := ⟨((-63,216,120),(120,135,-180),(-216,12,-135)),0,1,14⟩
/-- Rotation entry 3633 in the three-prime certificates modulo 17. -/
def o17x3633 : Panels.Entry := ⟨((-187,34,-170),(-170,-85,170),(-34,238,85)),4,1,0⟩
/-- Rotation entry 3634 in the three-prime certificates modulo 17. -/
def o17x3634 : Panels.Entry := ⟨((153,96,180),(204,-72,-135),(0,-225,120)),0,4,18⟩
/-- Rotation entry 3635 in the three-prime certificates modulo 17. -/
def o17x3635 : Panels.Entry := ⟨((203,146,50),(10,70,-245),(-154,197,50)),1,4,15⟩
/-- Rotation entry 3636 in the three-prime certificates modulo 17. -/
def o17x3636 : Panels.Entry := ⟨((85,34,238),(230,62,-91),(-70,245,-10)),1,6,8⟩
/-- Rotation entry 3637 in the three-prime certificates modulo 17. -/
def o17x3637 : Panels.Entry := ⟨((5,-110,230),(-250,43,26),(50,226,107)),3,6,5⟩
/-- Rotation entry 3638 in the three-prime certificates modulo 17. -/
def o17x3638 : Panels.Entry := ⟨((-139,190,-98),(-202,-155,-14),(-70,70,235)),4,3,13⟩
/-- Rotation entry 3639 in the three-prime certificates modulo 17. -/
def o17x3639 : Panels.Entry := ⟨((85,170,170),(-194,155,-58),(-142,-110,181)),4,3,15⟩
/-- Rotation entry 3640 in the three-prime certificates modulo 17. -/
def o17x3640 : Panels.Entry := ⟨((-155,-14,202),(-70,-235,-70),(190,-98,139)),1,6,15⟩
/-- Rotation entry 3641 in the three-prime certificates modulo 17. -/
def o17x3641 : Panels.Entry := ⟨((-187,34,170),(-170,-85,-170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 3642 in the three-prime certificates modulo 17. -/
def o17x3642 : Panels.Entry := ⟨((135,216,-12),(120,-63,216),(180,-120,-135)),0,5,7⟩
/-- Rotation entry 3643 in the three-prime certificates modulo 17. -/
def o17x3643 : Panels.Entry := ⟨((-197,154,-50),(-70,-10,245),(146,203,50)),1,1,8⟩
/-- Rotation entry 3644 in the three-prime certificates modulo 17. -/
def o17x3644 : Panels.Entry := ⟨((-187,170,-34),(-50,-5,250),(166,190,37)),1,3,5⟩
/-- Rotation entry 3645 in the three-prime certificates modulo 17. -/
def o17x3645 : Panels.Entry := ⟨((133,190,-106),(70,-155,-190),(206,-70,133)),2,2,14⟩
/-- Rotation entry 3646 in the three-prime certificates modulo 17. -/
def o17x3646 : Panels.Entry := ⟨((5,190,170),(250,-37,34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 3647 in the three-prime certificates modulo 17. -/
def o17x3647 : Panels.Entry := ⟨((-5,254,22),(-110,-22,229),(-230,5,-110)),3,5,16⟩
/-- Rotation entry 3648 in the three-prime certificates modulo 17. -/
def o17x3648 : Panels.Entry := ⟨((-149,170,-118),(-82,85,226),(190,170,5)),4,3,2⟩
/-- Rotation entry 3649 in the three-prime certificates modulo 17. -/
def o17x3649 : Panels.Entry := ⟨((-85,238,34),(70,-10,245),(230,91,-62)),4,5,5⟩
/-- Rotation entry 3650 in the three-prime certificates modulo 17. -/
def o17x3650 : Panels.Entry := ⟨((-85,142,-194),(170,-110,-155),(170,181,58)),4,5,17⟩
/-- Rotation entry 3651 in the three-prime certificates modulo 17. -/
def o17x3651 : Panels.Entry := ⟨((-85,226,82),(170,-5,190),(170,118,-149)),4,6,17⟩
/-- Rotation entry 3652 in the three-prime certificates modulo 17. -/
def o17x3652 : Panels.Entry := ⟨((-85,230,-70),(34,85,238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 3653 in the three-prime certificates modulo 17. -/
def o17x3653 : Panels.Entry := ⟨((-155,110,-170),(-70,-230,-85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 3654 in the three-prime certificates modulo 17. -/
def o17x3654 : Panels.Entry := ⟨((-5,50,-250),(-170,-187,-34),(-190,166,37)),4,6,16⟩
/-- Rotation entry 3655 in the three-prime certificates modulo 17. -/
def o17x3655 : Panels.Entry := ⟨((155,-110,-170),(194,142,85),(-58,181,-170)),4,1,1⟩
/-- Rotation entry 3656 in the three-prime certificates modulo 17. -/
def o17x3656 : Panels.Entry := ⟨((63,120,-216),(216,-135,-12),(-120,-180,-135)),0,2,10⟩
/-- Rotation entry 3657 in the three-prime certificates modulo 17. -/
def o17x3657 : Panels.Entry := ⟨((15,36,-252),(-180,-177,-36),(-180,180,15)),0,5,14⟩
/-- Rotation entry 3658 in the three-prime certificates modulo 17. -/
def o17x3658 : Panels.Entry := ⟨((181,58,-170),(142,-194,85),(-110,-155,-170)),1,1,1⟩
/-- Rotation entry 3659 in the three-prime certificates modulo 17. -/
def o17x3659 : Panels.Entry := ⟨((37,166,-190),(250,-50,5),(-34,-187,-170)),2,1,10⟩
/-- Rotation entry 3660 in the three-prime certificates modulo 17. -/
def o17x3660 : Panels.Entry := ⟨((-85,-70,-230),(-238,-10,91),(-34,245,-62)),2,2,17⟩
/-- Rotation entry 3661 in the three-prime certificates modulo 17. -/
def o17x3661 : Panels.Entry := ⟨((-155,-70,-190),(-190,133,106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 3662 in the three-prime certificates modulo 17. -/
def o17x3662 : Panels.Entry := ⟨((-5,-170,-190),(-250,-34,37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 3663 in the three-prime certificates modulo 17. -/
def o17x3663 : Panels.Entry := ⟨((-153,180,-96),(-204,-135,72),(0,-120,-225)),0,3,18⟩
/-- Rotation entry 3664 in the three-prime certificates modulo 17. -/
def o17x3664 : Panels.Entry := ⟨((-155,202,14),(-190,-139,-98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 3665 in the three-prime certificates modulo 17. -/
def o17x3665 : Panels.Entry := ⟨((-177,-36,-180),(-180,-15,180),(-36,252,-15)),0,1,10⟩
/-- Rotation entry 3666 in the three-prime certificates modulo 17. -/
def o17x3666 : Panels.Entry := ⟨((-85,170,-170),(-226,5,118),(-82,-190,-149)),2,3,14⟩
/-- Rotation entry 3667 in the three-prime certificates modulo 17. -/
def o17x3667 : Panels.Entry := ⟨((-135,-12,-216),(-180,-135,120),(-120,216,63)),0,5,8⟩
/-- Rotation entry 3668 in the three-prime certificates modulo 17. -/
def o17x3668 : Panels.Entry := ⟨((-91,-10,-238),(-230,70,85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 3669 in the three-prime certificates modulo 17. -/
def o17x3669 : Panels.Entry := ⟨((85,230,-70),(170,-5,190),(-170,110,155)),4,0,17⟩
/-- Rotation entry 3670 in the three-prime certificates modulo 17. -/
def o17x3670 : Panels.Entry := ⟨((91,238,10),(230,-85,-70),(-62,34,-245)),1,1,2⟩
/-- Rotation entry 3671 in the three-prime certificates modulo 17. -/
def o17x3671 : Panels.Entry := ⟨((-149,118,-170),(-82,-226,-85),(-190,5,170)),1,1,4⟩
/-- Rotation entry 3672 in the three-prime certificates modulo 17. -/
def o17x3672 : Panels.Entry := ⟨((43,250,26),(226,-50,107),(-110,-5,230)),2,3,15⟩
/-- Rotation entry 3673 in the three-prime certificates modulo 17. -/
def o17x3673 : Panels.Entry := ⟨((85,238,-34),(70,10,245),(-230,91,62)),2,6,7⟩
/-- Rotation entry 3674 in the three-prime certificates modulo 17. -/
def o17x3674 : Panels.Entry := ⟨((-5,110,-230),(254,22,5),(-22,229,110)),3,1,5⟩
/-- Rotation entry 3675 in the three-prime certificates modulo 17. -/
def o17x3675 : Panels.Entry := ⟨((155,190,70),(190,-106,-133),(-70,133,-206)),4,5,9⟩
/-- Rotation entry 3676 in the three-prime certificates modulo 17. -/
def o17x3676 : Panels.Entry := ⟨((-5,254,-22),(110,22,229),(-230,5,110)),4,6,15⟩
/-- Rotation entry 3677 in the three-prime certificates modulo 17. -/
def o17x3677 : Panels.Entry := ⟨((139,70,-202),(190,70,155),(-98,235,14)),2,3,5⟩
/-- Rotation entry 3678 in the three-prime certificates modulo 17. -/
def o17x3678 : Panels.Entry := ⟨((-85,-34,-238),(-170,-170,85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 3679 in the three-prime certificates modulo 17. -/
def o17x3679 : Panels.Entry := ⟨((85,170,170),(70,155,-190),(-230,110,5)),4,0,12⟩
/-- Rotation entry 3680 in the three-prime certificates modulo 17. -/
def o17x3680 : Panels.Entry := ⟨((-5,50,250),(190,-166,37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 3681 in the three-prime certificates modulo 17. -/
def o17x3681 : Panels.Entry := ⟨((85,-82,-226),(-170,-190,5),(-170,149,-118)),4,5,18⟩
/-- Rotation entry 3682 in the three-prime certificates modulo 17. -/
def o17x3682 : Panels.Entry := ⟨((5,-50,-250),(50,-245,50),(-250,-50,5)),3,0,15⟩
/-- Rotation entry 3683 in the three-prime certificates modulo 17. -/
def o17x3683 : Panels.Entry := ⟨((-181,170,-58),(142,85,-194),(110,170,155)),1,2,2⟩
/-- Rotation entry 3684 in the three-prime certificates modulo 17. -/
def o17x3684 : Panels.Entry := ⟨((-85,170,170),(142,-110,181),(-194,-155,58)),1,2,10⟩
/-- Rotation entry 3685 in the three-prime certificates modulo 17. -/
def o17x3685 : Panels.Entry := ⟨((-245,10,70),(62,-91,230),(34,238,85)),1,4,12⟩
/-- Rotation entry 3686 in the three-prime certificates modulo 17. -/
def o17x3686 : Panels.Entry := ⟨((155,170,110),(170,-34,-187),(-110,187,-134)),1,5,3⟩
/-- Rotation entry 3687 in the three-prime certificates modulo 17. -/
def o17x3687 : Panels.Entry := ⟨((5,110,230),(250,43,-26),(-50,226,-107)),1,5,7⟩
/-- Rotation entry 3688 in the three-prime certificates modulo 17. -/
def o17x3688 : Panels.Entry := ⟨((-5,250,-50),(170,-34,-187),(190,37,166)),1,5,11⟩
/-- Rotation entry 3689 in the three-prime certificates modulo 17. -/
def o17x3689 : Panels.Entry := ⟨((-187,170,34),(-134,-110,-187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 3690 in the three-prime certificates modulo 17. -/
def o17x3690 : Panels.Entry := ⟨((-181,110,142),(-170,-170,-85),(58,-155,194)),2,2,15⟩
/-- Rotation entry 3691 in the three-prime certificates modulo 17. -/
def o17x3691 : Panels.Entry := ⟨((-187,50,166),(-170,-5,-190),(34,250,-37)),2,3,18⟩
/-- Rotation entry 3692 in the three-prime certificates modulo 17. -/
def o17x3692 : Panels.Entry := ⟨((-85,-34,238),(-230,-62,-91),(-70,245,10)),2,5,7⟩
/-- Rotation entry 3693 in the three-prime certificates modulo 17. -/
def o17x3693 : Panels.Entry := ⟨((85,142,194),(170,110,-155),(-170,181,-58)),2,6,18⟩
/-- Rotation entry 3694 in the three-prime certificates modulo 17. -/
def o17x3694 : Panels.Entry := ⟨((-37,166,190),(34,-187,170),(250,50,5)),4,4,16⟩
/-- Rotation entry 3695 in the three-prime certificates modulo 17. -/
def o17x3695 : Panels.Entry := ⟨((85,-34,238),(170,187,-34),(-170,170,85)),3,5,0⟩
/-- Rotation entry 3696 in the three-prime certificates modulo 17. -/
def o17x3696 : Panels.Entry := ⟨((-255,0,0),(0,108,-231),(0,231,108)),0,5,18⟩
/-- Rotation entry 3697 in the three-prime certificates modulo 17. -/
def o17x3697 : Panels.Entry := ⟨((5,230,110),(254,5,-22),(-22,110,-229)),1,3,6⟩
/-- Rotation entry 3698 in the three-prime certificates modulo 17. -/
def o17x3698 : Panels.Entry := ⟨((-235,98,14),(-70,-139,-202),(-70,-190,155)),1,5,10⟩
/-- Rotation entry 3699 in the three-prime certificates modulo 17. -/
def o17x3699 : Panels.Entry := ⟨((85,226,82),(-170,118,-149),(-170,-5,190)),1,6,17⟩
/-- Rotation entry 3700 in the three-prime certificates modulo 17. -/
def o17x3700 : Panels.Entry := ⟨((5,22,254),(-110,-229,22),(-230,110,-5)),3,6,11⟩
/-- Rotation entry 3701 in the three-prime certificates modulo 17. -/
def o17x3701 : Panels.Entry := ⟨((149,82,190),(170,85,-170),(-118,226,-5)),4,1,7⟩
/-- Rotation entry 3702 in the three-prime certificates modulo 17. -/
def o17x3702 : Panels.Entry := ⟨((-5,190,170),(110,155,-170),(-230,70,-85)),2,0,1⟩
/-- Rotation entry 3703 in the three-prime certificates modulo 17. -/
def o17x3703 : Panels.Entry := ⟨((107,230,-26),(-50,-5,-250),(226,-110,-43)),2,3,6⟩
/-- Rotation entry 3704 in the three-prime certificates modulo 17. -/
def o17x3704 : Panels.Entry := ⟨((187,34,170),(-166,-37,190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 3705 in the three-prime certificates modulo 17. -/
def o17x3705 : Panels.Entry := ⟨((-149,82,190),(-170,85,-170),(-118,-226,5)),1,4,6⟩
/-- Rotation entry 3706 in the three-prime certificates modulo 17. -/
def o17x3706 : Panels.Entry := ⟨((-85,34,238),(230,-62,91),(-70,-245,10)),4,6,5⟩
/-- Rotation entry 3707 in the three-prime certificates modulo 17. -/
def o17x3707 : Panels.Entry := ⟨((-135,120,-180),(-204,0,153),(72,225,96)),0,2,12⟩
/-- Rotation entry 3708 in the three-prime certificates modulo 17. -/
def o17x3708 : Panels.Entry := ⟨((177,180,36),(180,-180,15),(36,15,-252)),0,2,13⟩
/-- Rotation entry 3709 in the three-prime certificates modulo 17. -/
def o17x3709 : Panels.Entry := ⟨((155,110,170),(194,-142,-85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 3710 in the three-prime certificates modulo 17. -/
def o17x3710 : Panels.Entry := ⟨((155,70,190),(202,-70,-139),(14,235,-98)),4,2,11⟩
/-- Rotation entry 3711 in the three-prime certificates modulo 17. -/
def o17x3711 : Panels.Entry := ⟨((149,-190,-82),(170,170,-85),(118,-5,226)),1,3,7⟩
/-- Rotation entry 3712 in the three-prime certificates modulo 17. -/
def o17x3712 : Panels.Entry := ⟨((187,-170,-34),(110,155,-170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 3713 in the three-prime certificates modulo 17. -/
def o17x3713 : Panels.Entry := ⟨((5,-190,-170),(226,82,-85),(118,-149,170)),2,4,1⟩
/-- Rotation entry 3714 in the three-prime certificates modulo 17. -/
def o17x3714 : Panels.Entry := ⟨((-37,-34,250),(166,187,50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 3715 in the three-prime certificates modulo 17. -/
def o17x3715 : Panels.Entry := ⟨((-85,-170,170),(-226,-5,-118),(82,-190,-149)),3,2,11⟩
/-- Rotation entry 3716 in the three-prime certificates modulo 17. -/
def o17x3716 : Panels.Entry := ⟨((187,-34,170),(166,-37,-190),(-50,-250,5)),4,1,8⟩
/-- Rotation entry 3717 in the three-prime certificates modulo 17. -/
def o17x3717 : Panels.Entry := ⟨((-91,-230,-62),(-10,70,-245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 3718 in the three-prime certificates modulo 17. -/
def o17x3718 : Panels.Entry := ⟨((5,-254,22),(-230,5,110),(-110,-22,-229)),4,6,15⟩
/-- Rotation entry 3719 in the three-prime certificates modulo 17. -/
def o17x3719 : Panels.Entry := ⟨((59,-238,-70),(70,85,-230),(238,34,85)),1,1,3⟩
/-- Rotation entry 3720 in the three-prime certificates modulo 17. -/
def o17x3720 : Panels.Entry := ⟨((91,-238,10),(-230,-85,70),(-62,-34,-245)),3,4,2⟩
/-- Rotation entry 3721 in the three-prime certificates modulo 17. -/
def o17x3721 : Panels.Entry := ⟨((-85,-230,-70),(-34,-62,245),(238,-91,10)),3,1,18⟩
/-- Rotation entry 3722 in the three-prime certificates modulo 17. -/
def o17x3722 : Panels.Entry := ⟨((85,-230,70),(34,85,238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 3723 in the three-prime certificates modulo 17. -/
def o17x3723 : Panels.Entry := ⟨((85,-194,142),(170,155,110),(170,-58,-181)),1,6,18⟩
/-- Rotation entry 3724 in the three-prime certificates modulo 17. -/
def o17x3724 : Panels.Entry := ⟨((-153,-96,-180),(204,-72,-135),(0,-225,120)),0,4,18⟩
/-- Rotation entry 3725 in the three-prime certificates modulo 17. -/
def o17x3725 : Panels.Entry := ⟨((-225,-72,96),(-120,135,-180),(0,-204,-153)),0,6,11⟩
/-- Rotation entry 3726 in the three-prime certificates modulo 17. -/
def o17x3726 : Panels.Entry := ⟨((181,-110,142),(58,-155,-194),(-170,-170,85)),1,3,16⟩
/-- Rotation entry 3727 in the three-prime certificates modulo 17. -/
def o17x3727 : Panels.Entry := ⟨((-149,-190,-82),(-170,170,-85),(118,5,-226)),4,2,6⟩
/-- Rotation entry 3728 in the three-prime certificates modulo 17. -/
def o17x3728 : Panels.Entry := ⟨((5,118,226),(-170,170,-85),(-190,-149,82)),4,6,9⟩
/-- Rotation entry 3729 in the three-prime certificates modulo 17. -/
def o17x3729 : Panels.Entry := ⟨((39,0,-252),(-252,0,-39),(0,-255,0)),0,3,3⟩
/-- Rotation entry 3730 in the three-prime certificates modulo 17. -/
def o17x3730 : Panels.Entry := ⟨((155,-14,-202),(190,98,139),(70,-235,70)),3,5,9⟩
/-- Rotation entry 3731 in the three-prime certificates modulo 17. -/
def o17x3731 : Panels.Entry := ⟨((-85,-238,-34),(70,-59,238),(230,-70,-85)),1,5,1⟩
/-- Rotation entry 3732 in the three-prime certificates modulo 17. -/
def o17x3732 : Panels.Entry := ⟨((-85,-238,-34),(-230,91,-62),(70,10,-245)),1,5,8⟩
/-- Rotation entry 3733 in the three-prime certificates modulo 17. -/
def o17x3733 : Panels.Entry := ⟨((5,-254,-22),(-230,5,-110),(110,22,-229)),3,5,16⟩
/-- Rotation entry 3734 in the three-prime certificates modulo 17. -/
def o17x3734 : Panels.Entry := ⟨((-187,-170,-34),(-110,155,-170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 3735 in the three-prime certificates modulo 17. -/
def o17x3735 : Panels.Entry := ⟨((135,-204,-72),(120,0,225),(180,153,-96)),0,5,3⟩
/-- Rotation entry 3736 in the three-prime certificates modulo 17. -/
def o17x3736 : Panels.Entry := ⟨((155,-190,-70),(14,98,-235),(202,139,70)),1,4,16⟩
/-- Rotation entry 3737 in the three-prime certificates modulo 17. -/
def o17x3737 : Panels.Entry := ⟨((-5,-190,-170),(250,-37,34),(50,166,-187)),3,5,4⟩
/-- Rotation entry 3738 in the three-prime certificates modulo 17. -/
def o17x3738 : Panels.Entry := ⟨((85,-238,-34),(170,34,187),(170,85,-170)),4,5,0⟩
/-- Rotation entry 3739 in the three-prime certificates modulo 17. -/
def o17x3739 : Panels.Entry := ⟨((-225,-120,0),(-96,180,-153),(72,-135,-204)),0,2,1⟩
/-- Rotation entry 3740 in the three-prime certificates modulo 17. -/
def o17x3740 : Panels.Entry := ⟨((-155,-170,-110),(-194,85,142),(-58,170,-181)),1,3,3⟩
/-- Rotation entry 3741 in the three-prime certificates modulo 17. -/
def o17x3741 : Panels.Entry := ⟨((5,-226,-118),(170,-85,170),(190,82,-149)),1,5,14⟩
/-- Rotation entry 3742 in the three-prime certificates modulo 17. -/
def o17x3742 : Panels.Entry := ⟨((-229,-110,-22),(-110,230,-5),(22,5,-254)),3,2,12⟩
/-- Rotation entry 3743 in the three-prime certificates modulo 17. -/
def o17x3743 : Panels.Entry := ⟨((187,-166,-50),(34,-37,250),(-170,-190,-5)),3,4,17⟩
/-- Rotation entry 3744 in the three-prime certificates modulo 17. -/
def o17x3744 : Panels.Entry := ⟨((-85,-194,-142),(-170,155,-110),(170,58,-181)),3,5,17⟩
/-- Rotation entry 3745 in the three-prime certificates modulo 17. -/
def o17x3745 : Panels.Entry := ⟨((-155,-190,-70),(-202,139,70),(-14,98,-235)),4,1,9⟩
/-- Rotation entry 3746 in the three-prime certificates modulo 17. -/
def o17x3746 : Panels.Entry := ⟨((-85,-170,-170),(-82,190,-149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 3747 in the three-prime certificates modulo 17. -/
def o17x3747 : Panels.Entry := ⟨((-197,-154,50),(-146,203,50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 3748 in the three-prime certificates modulo 17. -/
def o17x3748 : Panels.Entry := ⟨((155,-202,14),(190,139,-98),(-70,-70,-235)),1,5,12⟩
/-- Rotation entry 3749 in the three-prime certificates modulo 17. -/
def o17x3749 : Panels.Entry := ⟨((-229,22,-110),(-110,5,230),(-22,-254,-5)),4,4,9⟩
/-- Rotation entry 3750 in the three-prime certificates modulo 17. -/
def o17x3750 : Panels.Entry := ⟨((-245,-70,10),(-62,230,91),(-34,85,-238)),3,3,9⟩
/-- Rotation entry 3751 in the three-prime certificates modulo 17. -/
def o17x3751 : Panels.Entry := ⟨((155,-170,110),(110,187,134),(-170,-34,187)),3,6,3⟩
/-- Rotation entry 3752 in the three-prime certificates modulo 17. -/
def o17x3752 : Panels.Entry := ⟨((155,-70,-190),(110,230,5),(-170,85,-170)),1,0,14⟩
/-- Rotation entry 3753 in the three-prime certificates modulo 17. -/
def o17x3753 : Panels.Entry := ⟨((-225,0,120),(72,204,135),(96,-153,180)),0,4,3⟩
/-- Rotation entry 3754 in the three-prime certificates modulo 17. -/
def o17x3754 : Panels.Entry := ⟨((-59,-238,70),(70,-85,-230),(-238,34,-85)),3,4,3⟩
/-- Rotation entry 3755 in the three-prime certificates modulo 17. -/
def o17x3755 : Panels.Entry := ⟨((-37,34,-250),(-166,187,50),(-190,-170,5)),3,1,3⟩
/-- Rotation entry 3756 in the three-prime certificates modulo 17. -/
def o17x3756 : Panels.Entry := ⟨((15,-180,-180),(252,-15,36),(-36,-180,177)),0,2,8⟩
/-- Rotation entry 3757 in the three-prime certificates modulo 17. -/
def o17x3757 : Panels.Entry := ⟨((-135,-180,120),(-216,120,-63),(12,135,216)),0,2,15⟩
/-- Rotation entry 3758 in the three-prime certificates modulo 17. -/
def o17x3758 : Panels.Entry := ⟨((-153,-180,96),(0,120,225),(-204,135,-72)),0,2,18⟩
/-- Rotation entry 3759 in the three-prime certificates modulo 17. -/
def o17x3759 : Panels.Entry := ⟨((-245,-70,10),(-62,230,91),(34,-85,238)),3,3,9⟩
/-- Rotation entry 3760 in the three-prime certificates modulo 17. -/
def o17x3760 : Panels.Entry := ⟨((-187,-134,110),(-34,187,170),(-170,110,-155)),3,4,18⟩
/-- Rotation entry 3761 in the three-prime certificates modulo 17. -/
def o17x3761 : Panels.Entry := ⟨((5,-230,110),(250,26,43),(50,-107,-226)),3,5,8⟩
/-- Rotation entry 3762 in the three-prime certificates modulo 17. -/
def o17x3762 : Panels.Entry := ⟨((-59,-238,-70),(238,-34,-85),(70,-85,230)),4,4,2⟩
/-- Rotation entry 3763 in the three-prime certificates modulo 17. -/
def o17x3763 : Panels.Entry := ⟨((-85,-170,-170),(194,58,-155),(142,-181,110)),4,4,12⟩
/-- Rotation entry 3764 in the three-prime certificates modulo 17. -/
def o17x3764 : Panels.Entry := ⟨((-107,-230,-26),(-226,110,-43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 3765 in the three-prime certificates modulo 17. -/
def o17x3765 : Panels.Entry := ⟨((-133,-106,190),(-206,133,-70),(70,190,155)),2,4,9⟩
/-- Rotation entry 3766 in the three-prime certificates modulo 17. -/
def o17x3766 : Panels.Entry := ⟨((-135,-204,-72),(180,-153,96),(-120,0,225)),0,5,2⟩
/-- Rotation entry 3767 in the three-prime certificates modulo 17. -/
def o17x3767 : Panels.Entry := ⟨((5,-226,-118),(-170,85,-170),(190,82,-149)),1,5,14⟩
/-- Rotation entry 3768 in the three-prime certificates modulo 17. -/
def o17x3768 : Panels.Entry := ⟨((85,-34,238),(170,-170,-85),(-170,-187,34)),3,5,0⟩
/-- Rotation entry 3769 in the three-prime certificates modulo 17. -/
def o17x3769 : Panels.Entry := ⟨((-91,-230,62),(10,-70,-245),(238,-85,34)),3,2,9⟩
/-- Rotation entry 3770 in the three-prime certificates modulo 17. -/
def o17x3770 : Panels.Entry := ⟨((5,-22,254),(110,-229,-22),(-230,-110,-5)),1,5,13⟩
/-- Rotation entry 3771 in the three-prime certificates modulo 17. -/
def o17x3771 : Panels.Entry := ⟨((225,-96,72),(120,180,-135),(0,153,204)),0,5,9⟩
/-- Rotation entry 3772 in the three-prime certificates modulo 17. -/
def o17x3772 : Panels.Entry := ⟨((-85,-70,230),(-238,59,-70),(34,238,85)),1,4,18⟩
/-- Rotation entry 3773 in the three-prime certificates modulo 17. -/
def o17x3773 : Panels.Entry := ⟨((187,166,50),(-170,190,5),(-34,-37,250)),2,1,17⟩
/-- Rotation entry 3774 in the three-prime certificates modulo 17. -/
def o17x3774 : Panels.Entry := ⟨((-85,-82,226),(-170,190,5),(170,149,118)),2,6,17⟩
/-- Rotation entry 3775 in the three-prime certificates modulo 17. -/
def o17x3775 : Panels.Entry := ⟨((85,-170,170),(226,118,5),(-82,149,190)),2,1,9⟩
/-- Rotation entry 3776 in the three-prime certificates modulo 17. -/
def o17x3776 : Panels.Entry := ⟨((245,-10,70),(62,-91,-230),(34,238,-85)),2,4,11⟩
/-- Rotation entry 3777 in the three-prime certificates modulo 17. -/
def o17x3777 : Panels.Entry := ⟨((-155,70,190),(-14,235,-98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 3778 in the three-prime certificates modulo 17. -/
def o17x3778 : Panels.Entry := ⟨((-155,-170,110),(-190,170,-5),(70,85,230)),2,0,2⟩
/-- Rotation entry 3779 in the three-prime certificates modulo 17. -/
def o17x3779 : Panels.Entry := ⟨((85,70,230),(170,155,-110),(170,-190,-5)),2,0,17⟩
/-- Rotation entry 3780 in the three-prime certificates modulo 17. -/
def o17x3780 : Panels.Entry := ⟨((-5,110,230),(50,226,-107),(-250,43,-26)),4,5,6⟩
/-- Rotation entry 3781 in the three-prime certificates modulo 17. -/
def o17x3781 : Panels.Entry := ⟨((225,72,96),(120,-135,-180),(0,-204,153)),0,5,12⟩
/-- Rotation entry 3782 in the three-prime certificates modulo 17. -/
def o17x3782 : Panels.Entry := ⟨((149,-118,170),(190,-5,-170),(-82,-226,-85)),1,1,4⟩
/-- Rotation entry 3783 in the three-prime certificates modulo 17. -/
def o17x3783 : Panels.Entry := ⟨((187,-110,134),(34,-170,-187),(170,155,-110)),2,3,17⟩
/-- Rotation entry 3784 in the three-prime certificates modulo 17. -/
def o17x3784 : Panels.Entry := ⟨((-5,-170,190),(50,-187,-166),(-250,-34,-37)),1,5,2⟩
/-- Rotation entry 3785 in the three-prime certificates modulo 17. -/
def o17x3785 : Panels.Entry := ⟨((107,26,230),(226,43,-110),(-50,250,-5)),1,1,5⟩
/-- Rotation entry 3786 in the three-prime certificates modulo 17. -/
def o17x3786 : Panels.Entry := ⟨((-133,-70,206),(-106,-190,-133),(-190,155,-70)),1,2,7⟩
/-- Rotation entry 3787 in the three-prime certificates modulo 17. -/
def o17x3787 : Panels.Entry := ⟨((-149,190,82),(170,170,-85),(118,-5,226)),1,3,7⟩
/-- Rotation entry 3788 in the three-prime certificates modulo 17. -/
def o17x3788 : Panels.Entry := ⟨((43,-110,226),(-26,-230,-107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 3789 in the three-prime certificates modulo 17. -/
def o17x3789 : Panels.Entry := ⟨((5,170,190),(226,85,-82),(-118,170,-149)),2,2,3⟩
/-- Rotation entry 3790 in the three-prime certificates modulo 17. -/
def o17x3790 : Panels.Entry := ⟨((107,50,226),(230,5,-110),(26,-250,43)),2,2,9⟩
/-- Rotation entry 3791 in the three-prime certificates modulo 17. -/
def o17x3791 : Panels.Entry := ⟨((5,50,250),(230,107,-26),(110,-226,43)),2,6,10⟩
/-- Rotation entry 3792 in the three-prime certificates modulo 17. -/
def o17x3792 : Panels.Entry := ⟨((-155,170,110),(58,170,-181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 3793 in the three-prime certificates modulo 17. -/
def o17x3793 : Panels.Entry := ⟨((-235,70,70),(-98,-190,-139),(14,-155,202)),4,2,5⟩
/-- Rotation entry 3794 in the three-prime certificates modulo 17. -/
def o17x3794 : Panels.Entry := ⟨((-5,22,254),(230,110,-5),(-110,229,-22)),2,6,14⟩
/-- Rotation entry 3795 in the three-prime certificates modulo 17. -/
def o17x3795 : Panels.Entry := ⟨((-5,-50,250),(-230,-107,-26),(110,-226,-43)),1,5,9⟩
/-- Rotation entry 3796 in the three-prime certificates modulo 17. -/
def o17x3796 : Panels.Entry := ⟨((-85,82,226),(170,-149,118),(-170,-190,5)),4,5,18⟩
/-- Rotation entry 3797 in the three-prime certificates modulo 17. -/
def o17x3797 : Panels.Entry := ⟨((-187,110,134),(34,-170,187),(-170,-155,-110)),1,2,18⟩
/-- Rotation entry 3798 in the three-prime certificates modulo 17. -/
def o17x3798 : Panels.Entry := ⟨((-197,-154,50),(-70,10,-245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 3799 in the three-prime certificates modulo 17. -/
def o17x3799 : Panels.Entry := ⟨((-43,-26,250),(-110,230,5),(226,107,50)),4,4,11⟩
/-- Rotation entry 3800 in the three-prime certificates modulo 17. -/
def o17x3800 : Panels.Entry := ⟨((59,-238,70),(-70,-85,-230),(-238,-34,85)),2,1,2⟩
/-- Rotation entry 3801 in the three-prime certificates modulo 17. -/
def o17x3801 : Panels.Entry := ⟨((-181,58,170),(-110,155,-170),(-142,-194,-85)),3,4,4⟩
/-- Rotation entry 3802 in the three-prime certificates modulo 17. -/
def o17x3802 : Panels.Entry := ⟨((-229,-22,110),(22,-254,-5),(110,5,230)),1,1,16⟩
/-- Rotation entry 3803 in the three-prime certificates modulo 17. -/
def o17x3803 : Panels.Entry := ⟨((5,170,-190),(-118,170,149),(-226,-85,-82)),1,3,2⟩
/-- Rotation entry 3804 in the three-prime certificates modulo 17. -/
def o17x3804 : Panels.Entry := ⟨((-5,190,-170),(-118,149,170),(-226,-82,-85)),1,4,1⟩
/-- Rotation entry 3805 in the three-prime certificates modulo 17. -/
def o17x3805 : Panels.Entry := ⟨((155,194,-58),(-110,142,181),(-170,85,-170)),1,5,6⟩
/-- Rotation entry 3806 in the three-prime certificates modulo 17. -/
def o17x3806 : Panels.Entry := ⟨((149,-118,-170),(190,-5,170),(82,226,-85)),2,1,4⟩
/-- Rotation entry 3807 in the three-prime certificates modulo 17. -/
def o17x3807 : Panels.Entry := ⟨((203,50,-146),(154,-50,197),(10,-245,-70)),2,2,11⟩
/-- Rotation entry 3808 in the three-prime certificates modulo 17. -/
def o17x3808 : Panels.Entry := ⟨((91,-10,-238),(62,-245,34),(-230,-70,-85)),4,3,4⟩
/-- Rotation entry 3809 in the three-prime certificates modulo 17. -/
def o17x3809 : Panels.Entry := ⟨((107,-26,-230),(-50,-250,5),(-226,43,-110)),4,4,8⟩
/-- Rotation entry 3810 in the three-prime certificates modulo 17. -/
def o17x3810 : Panels.Entry := ⟨((85,-34,-238),(-70,-245,10),(-230,62,-91)),4,6,5⟩
/-- Rotation entry 3811 in the three-prime certificates modulo 17. -/
def o17x3811 : Panels.Entry := ⟨((149,118,-170),(82,-226,-85),(-190,-5,-170)),4,4,1⟩
/-- Rotation entry 3812 in the three-prime certificates modulo 17. -/
def o17x3812 : Panels.Entry := ⟨((-181,58,-170),(-110,155,170),(142,194,-85)),4,4,4⟩
/-- Rotation entry 3813 in the three-prime certificates modulo 17. -/
def o17x3813 : Panels.Entry := ⟨((-5,-170,-190),(-110,-170,155),(230,-85,70)),2,0,3⟩
/-- Rotation entry 3814 in the three-prime certificates modulo 17. -/
def o17x3814 : Panels.Entry := ⟨((203,154,-10),(146,-197,-70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 3815 in the three-prime certificates modulo 17. -/
def o17x3815 : Panels.Entry := ⟨((245,-70,10),(70,235,-70),(-10,-70,-245)),2,0,16⟩
/-- Rotation entry 3816 in the three-prime certificates modulo 17. -/
def o17x3816 : Panels.Entry := ⟨((-225,120,0),(96,180,153),(72,135,-204)),0,2,4⟩
/-- Rotation entry 3817 in the three-prime certificates modulo 17. -/
def o17x3817 : Panels.Entry := ⟨((-135,216,-12),(180,120,135),(120,63,-216)),0,5,6⟩
/-- Rotation entry 3818 in the three-prime certificates modulo 17. -/
def o17x3818 : Panels.Entry := ⟨((-135,12,-216),(-120,-216,63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 3819 in the three-prime certificates modulo 17. -/
def o17x3819 : Panels.Entry := ⟨((197,50,-154),(70,-245,10),(-146,-50,-203)),1,2,8⟩
/-- Rotation entry 3820 in the three-prime certificates modulo 17. -/
def o17x3820 : Panels.Entry := ⟨((-5,190,-170),(110,155,170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 3821 in the three-prime certificates modulo 17. -/
def o17x3821 : Panels.Entry := ⟨((-153,0,-204),(-180,-120,135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 3822 in the three-prime certificates modulo 17. -/
def o17x3822 : Panels.Entry := ⟨((-37,-190,-166),(250,-5,-50),(-34,170,-187)),1,2,11⟩
/-- Rotation entry 3823 in the three-prime certificates modulo 17. -/
def o17x3823 : Panels.Entry := ⟨((-155,-110,-170),(194,-142,-85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 3824 in the three-prime certificates modulo 17. -/
def o17x3824 : Panels.Entry := ⟨((-5,118,-226),(-190,149,82),(170,170,85)),2,5,15⟩
/-- Rotation entry 3825 in the three-prime certificates modulo 17. -/
def o17x3825 : Panels.Entry := ⟨((-85,34,-238),(-70,238,59),(-230,-85,70)),3,5,2⟩
/-- Rotation entry 3826 in the three-prime certificates modulo 17. -/
def o17x3826 : Panels.Entry := ⟨((155,-170,-110),(-110,-187,134),(-170,-34,-187)),4,5,2⟩
/-- Rotation entry 3827 in the three-prime certificates modulo 17. -/
def o17x3827 : Panels.Entry := ⟨((5,-170,-190),(230,85,-70),(-110,170,-155)),3,0,2⟩
/-- Rotation entry 3828 in the three-prime certificates modulo 17. -/
def o17x3828 : Panels.Entry := ⟨((-155,-14,-202),(-70,-235,70),(-190,98,139)),2,5,16⟩
/-- Rotation entry 3829 in the three-prime certificates modulo 17. -/
def o17x3829 : Panels.Entry := ⟨((-155,70,-190),(-70,206,133),(-190,-133,106)),2,5,13⟩
/-- Rotation entry 3830 in the three-prime certificates modulo 17. -/
def o17x3830 : Panels.Entry := ⟨((-39,0,-252),(0,255,0),(-252,0,39)),0,2,2⟩
/-- Rotation entry 3831 in the three-prime certificates modulo 17. -/
def o17x3831 : Panels.Entry := ⟨((-85,-82,-226),(-170,190,-5),(-170,-149,118)),1,5,18⟩
/-- Rotation entry 3832 in the three-prime certificates modulo 17. -/
def o17x3832 : Panels.Entry := ⟨((245,-70,-10),(-62,-230,91),(-34,-85,-238)),1,3,15⟩
/-- Rotation entry 3833 in the three-prime certificates modulo 17. -/
def o17x3833 : Panels.Entry := ⟨((85,142,-194),(-170,181,58),(-170,-110,-155)),1,5,17⟩
/-- Rotation entry 3834 in the three-prime certificates modulo 17. -/
def o17x3834 : Panels.Entry := ⟨((197,-154,-50),(146,203,-50),(-70,-10,-245)),2,1,7⟩
/-- Rotation entry 3835 in the three-prime certificates modulo 17. -/
def o17x3835 : Panels.Entry := ⟨((-149,82,-190),(-118,-226,-5),(170,-85,-170)),2,4,5⟩
/-- Rotation entry 3836 in the three-prime certificates modulo 17. -/
def o17x3836 : Panels.Entry := ⟨((187,-34,-170),(134,187,110),(110,-170,155)),3,1,2⟩
/-- Rotation entry 3837 in the three-prime certificates modulo 17. -/
def o17x3837 : Panels.Entry := ⟨((85,70,-230),(238,10,91),(-34,245,62)),1,3,18⟩
/-- Rotation entry 3838 in the three-prime certificates modulo 17. -/
def o17x3838 : Panels.Entry := ⟨((-133,106,-190),(206,133,-70),(70,-190,-155)),3,1,16⟩
/-- Rotation entry 3839 in the three-prime certificates modulo 17. -/
def o17x3839 : Panels.Entry := ⟨((-85,34,-238),(-70,-245,-10),(-230,62,91)),3,5,6⟩
/-- Rotation entry 3840 in the three-prime certificates modulo 17. -/
def o17x3840 : Panels.Entry := ⟨((-5,-50,-250),(-190,-166,37),(170,-187,34)),2,5,10⟩
/-- Rotation entry 3841 in the three-prime certificates modulo 17. -/
def o17x3841 : Panels.Entry := ⟨((-5,-110,-230),(254,-22,5),(22,229,-110)),1,4,7⟩
/-- Rotation entry 3842 in the three-prime certificates modulo 17. -/
def o17x3842 : Panels.Entry := ⟨((-197,-70,-146),(-154,10,203),(-50,245,-50)),3,2,15⟩
/-- Rotation entry 3843 in the three-prime certificates modulo 17. -/
def o17x3843 : Panels.Entry := ⟨((-37,166,-190),(250,50,-5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 3844 in the three-prime certificates modulo 17. -/
def o17x3844 : Panels.Entry := ⟨((-245,70,10),(-50,-197,154),(-50,-146,-203)),1,5,15⟩
/-- Rotation entry 3845 in the three-prime certificates modulo 17. -/
def o17x3845 : Panels.Entry := ⟨((-181,-142,-110),(58,-194,155),(-170,85,170)),2,4,13⟩
/-- Rotation entry 3846 in the three-prime certificates modulo 17. -/
def o17x3846 : Panels.Entry := ⟨((59,70,-238),(238,-85,34),(70,230,85)),3,2,1⟩
/-- Rotation entry 3847 in the three-prime certificates modulo 17. -/
def o17x3847 : Panels.Entry := ⟨((-59,70,-238),(-238,-85,34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 3848 in the three-prime certificates modulo 17. -/
def o17x3848 : Panels.Entry := ⟨((-139,-70,-202),(190,70,-155),(-98,235,-14)),1,2,6⟩
/-- Rotation entry 3849 in the three-prime certificates modulo 17. -/
def o17x3849 : Panels.Entry := ⟨((255,0,0),(0,-255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 3850 in the three-prime certificates modulo 17. -/
def o17x3850 : Panels.Entry := ⟨((153,0,-204),(-204,0,-153),(0,255,0)),0,3,0⟩
/-- Rotation entry 3851 in the three-prime certificates modulo 17. -/
def o17x3851 : Panels.Entry := ⟨((187,-34,-170),(-170,-85,-170),(-34,238,-85)),3,1,0⟩
/-- Rotation entry 3852 in the three-prime certificates modulo 17. -/
def o17x3852 : Panels.Entry := ⟨((155,-190,-70),(-170,-170,85),(-110,-5,-230)),1,0,16⟩
/-- Rotation entry 3853 in the three-prime certificates modulo 17. -/
def o17x3853 : Panels.Entry := ⟨((155,-70,190),(-110,-230,5),(170,-85,-170)),2,0,13⟩
/-- Rotation entry 3854 in the three-prime certificates modulo 17. -/
def o17x3854 : Panels.Entry := ⟨((135,-204,-72),(-180,-153,96),(-120,0,-225)),0,5,3⟩
/-- Rotation entry 3855 in the three-prime certificates modulo 17. -/
def o17x3855 : Panels.Entry := ⟨((225,-72,96),(-120,-135,180),(0,-204,-153)),0,6,14⟩
/-- Rotation entry 3856 in the three-prime certificates modulo 17. -/
def o17x3856 : Panels.Entry := ⟨((255,0,0),(0,108,231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 3857 in the three-prime certificates modulo 17. -/
def o17x3857 : Panels.Entry := ⟨((149,-118,170),(-82,-226,-85),(190,-5,-170)),1,1,4⟩
/-- Rotation entry 3858 in the three-prime certificates modulo 17. -/
def o17x3858 : Panels.Entry := ⟨((85,-170,-170),(-226,-118,5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 3859 in the three-prime certificates modulo 17. -/
def o17x3859 : Panels.Entry := ⟨((91,-62,-230),(-238,-34,-85),(-10,245,-70)),1,1,12⟩
/-- Rotation entry 3860 in the three-prime certificates modulo 17. -/
def o17x3860 : Panels.Entry := ⟨((139,190,-98),(70,70,235),(202,-155,-14)),1,2,12⟩
/-- Rotation entry 3861 in the three-prime certificates modulo 17. -/
def o17x3861 : Panels.Entry := ⟨((245,62,-34),(-70,230,-85),(10,91,238)),1,5,4⟩
/-- Rotation entry 3862 in the three-prime certificates modulo 17. -/
def o17x3862 : Panels.Entry := ⟨((235,14,-98),(-70,202,-139),(70,155,190)),3,5,11⟩
/-- Rotation entry 3863 in the three-prime certificates modulo 17. -/
def o17x3863 : Panels.Entry := ⟨((155,70,-190),(70,206,133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 3864 in the three-prime certificates modulo 17. -/
def o17x3864 : Panels.Entry := ⟨((155,-110,-170),(-194,-142,-85),(-58,181,-170)),4,1,1⟩
/-- Rotation entry 3865 in the three-prime certificates modulo 17. -/
def o17x3865 : Panels.Entry := ⟨((203,154,10),(-50,50,245),(146,-197,70)),4,1,14⟩
/-- Rotation entry 3866 in the three-prime certificates modulo 17. -/
def o17x3866 : Panels.Entry := ⟨((-5,-226,-118),(-170,-85,170),(190,-82,149)),4,5,11⟩
/-- Rotation entry 3867 in the three-prime certificates modulo 17. -/
def o17x3867 : Panels.Entry := ⟨((-5,-118,-226),(-170,170,-85),(190,149,-82)),4,6,9⟩
/-- Rotation entry 3868 in the three-prime certificates modulo 17. -/
def o17x3868 : Panels.Entry := ⟨((245,10,70),(-50,203,146),(-50,-154,197)),4,6,13⟩
/-- Rotation entry 3869 in the three-prime certificates modulo 17. -/
def o17x3869 : Panels.Entry := ⟨((153,204,0),(0,0,255),(204,-153,0)),0,1,0⟩
/-- Rotation entry 3870 in the three-prime certificates modulo 17. -/
def o17x3870 : Panels.Entry := ⟨((235,70,70),(-70,245,-10),(-70,-10,245)),1,0,8⟩
/-- Rotation entry 3871 in the three-prime certificates modulo 17. -/
def o17x3871 : Panels.Entry := ⟨((-5,-50,-250),(50,245,-50),(250,-50,5)),2,0,10⟩
/-- Rotation entry 3872 in the three-prime certificates modulo 17. -/
def o17x3872 : Panels.Entry := ⟨((155,-58,194),(-170,-170,85),(110,-181,-142)),1,6,7⟩
/-- Rotation entry 3873 in the three-prime certificates modulo 17. -/
def o17x3873 : Panels.Entry := ⟨((85,170,-170),(-170,170,85),(170,85,170)),3,0,0⟩
/-- Rotation entry 3874 in the three-prime certificates modulo 17. -/
def o17x3874 : Panels.Entry := ⟨((135,-120,180),(120,-135,-180),(180,180,-15)),0,0,12⟩
/-- Rotation entry 3875 in the three-prime certificates modulo 17. -/
def o17x3875 : Panels.Entry := ⟨((135,72,-204),(180,96,153),(120,-225,0)),0,5,1⟩
/-- Rotation entry 3876 in the three-prime certificates modulo 17. -/
def o17x3876 : Panels.Entry := ⟨((-15,36,-252),(180,180,15),(180,-177,-36)),0,5,11⟩
/-- Rotation entry 3877 in the three-prime certificates modulo 17. -/
def o17x3877 : Panels.Entry := ⟨((245,50,-50),(70,-146,197),(10,-203,-154)),2,5,6⟩
/-- Rotation entry 3878 in the three-prime certificates modulo 17. -/
def o17x3878 : Panels.Entry := ⟨((155,194,58),(110,-142,181),(170,-85,-170)),2,6,5⟩
/-- Rotation entry 3879 in the three-prime certificates modulo 17. -/
def o17x3879 : Panels.Entry := ⟨((85,-34,-238),(-170,-187,-34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 3880 in the three-prime certificates modulo 17. -/
def o17x3880 : Panels.Entry := ⟨((245,-10,-70),(10,-245,70),(-70,-70,-235)),1,0,12⟩
/-- Rotation entry 3881 in the three-prime certificates modulo 17. -/
def o17x3881 : Panels.Entry := ⟨((245,-10,70),(10,-245,-70),(70,70,-235)),2,0,11⟩
/-- Rotation entry 3882 in the three-prime certificates modulo 17. -/
def o17x3882 : Panels.Entry := ⟨((-85,-34,-238),(170,170,-85),(170,-187,-34)),1,6,0⟩
/-- Rotation entry 3883 in the three-prime certificates modulo 17. -/
def o17x3883 : Panels.Entry := ⟨((225,0,-120),(120,0,225),(0,-255,0)),0,0,3⟩
/-- Rotation entry 3884 in the three-prime certificates modulo 17. -/
def o17x3884 : Panels.Entry := ⟨((15,36,-252),(-180,180,15),(180,177,36)),0,5,14⟩
/-- Rotation entry 3885 in the three-prime certificates modulo 17. -/
def o17x3885 : Panels.Entry := ⟨((-107,-26,-230),(-50,250,-5),(226,43,-110)),1,1,5⟩
/-- Rotation entry 3886 in the three-prime certificates modulo 17. -/
def o17x3886 : Panels.Entry := ⟨((133,70,-206),(-190,155,-70),(106,190,133)),1,2,7⟩
/-- Rotation entry 3887 in the three-prime certificates modulo 17. -/
def o17x3887 : Panels.Entry := ⟨((187,-110,-134),(170,155,110),(34,-170,187)),1,2,18⟩
/-- Rotation entry 3888 in the three-prime certificates modulo 17. -/
def o17x3888 : Panels.Entry := ⟨((59,-238,70),(-70,-85,-230),(238,34,-85)),2,1,2⟩
/-- Rotation entry 3889 in the three-prime certificates modulo 17. -/
def o17x3889 : Panels.Entry := ⟨((85,-170,170),(-226,-118,-5),(82,-149,-190)),2,1,9⟩
/-- Rotation entry 3890 in the three-prime certificates modulo 17. -/
def o17x3890 : Panels.Entry := ⟨((5,-110,-230),(-254,-22,5),(-22,229,-110)),4,1,6⟩
/-- Rotation entry 3891 in the three-prime certificates modulo 17. -/
def o17x3891 : Panels.Entry := ⟨((235,-70,-70),(98,190,139),(14,-155,202)),4,2,5⟩
/-- Rotation entry 3892 in the three-prime certificates modulo 17. -/
def o17x3892 : Panels.Entry := ⟨((155,-58,-194),(170,170,85),(110,-181,142)),2,5,8⟩
/-- Rotation entry 3893 in the three-prime certificates modulo 17. -/
def o17x3893 : Panels.Entry := ⟨((5,230,-110),(-170,85,170),(190,70,155)),2,0,5⟩
/-- Rotation entry 3894 in the three-prime certificates modulo 17. -/
def o17x3894 : Panels.Entry := ⟨((15,180,-180),(-36,180,177),(252,15,36)),0,2,6⟩
/-- Rotation entry 3895 in the three-prime certificates modulo 17. -/
def o17x3895 : Panels.Entry := ⟨((135,180,-120),(-216,120,-63),(12,135,216)),0,2,15⟩
/-- Rotation entry 3896 in the three-prime certificates modulo 17. -/
def o17x3896 : Panels.Entry := ⟨((135,-180,-120),(-72,96,-225),(204,153,0)),0,4,9⟩
/-- Rotation entry 3897 in the three-prime certificates modulo 17. -/
def o17x3897 : Panels.Entry := ⟨((135,216,-12),(-180,120,135),(120,-63,216)),0,5,7⟩
/-- Rotation entry 3898 in the three-prime certificates modulo 17. -/
def o17x3898 : Panels.Entry := ⟨((91,238,10),(62,-34,245),(230,-85,-70)),1,1,2⟩
/-- Rotation entry 3899 in the three-prime certificates modulo 17. -/
def o17x3899 : Panels.Entry := ⟨((187,34,-170),(-110,-170,-155),(-134,187,-110)),1,4,2⟩
/-- Rotation entry 3900 in the three-prime certificates modulo 17. -/
def o17x3900 : Panels.Entry := ⟨((85,70,-230),(-238,59,-70),(34,238,85)),1,4,18⟩
/-- Rotation entry 3901 in the three-prime certificates modulo 17. -/
def o17x3901 : Panels.Entry := ⟨((245,-70,-10),(-50,-146,-203),(50,197,-154)),1,5,15⟩
/-- Rotation entry 3902 in the three-prime certificates modulo 17. -/
def o17x3902 : Panels.Entry := ⟨((85,238,-34),(-70,59,238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 3903 in the three-prime certificates modulo 17. -/
def o17x3903 : Panels.Entry := ⟨((187,-34,170),(-34,238,85),(-170,-85,170)),4,1,0⟩
/-- Rotation entry 3904 in the three-prime certificates modulo 17. -/
def o17x3904 : Panels.Entry := ⟨((155,110,170),(-190,5,170),(70,-230,85)),1,0,4⟩
/-- Rotation entry 3905 in the three-prime certificates modulo 17. -/
def o17x3905 : Panels.Entry := ⟨((225,72,96),(0,204,-153),(-120,135,180)),0,5,12⟩
/-- Rotation entry 3906 in the three-prime certificates modulo 17. -/
def o17x3906 : Panels.Entry := ⟨((255,0,0),(0,108,-231),(0,231,108)),0,5,18⟩
/-- Rotation entry 3907 in the three-prime certificates modulo 17. -/
def o17x3907 : Panels.Entry := ⟨((245,50,50),(-10,203,-154),(-70,146,197)),1,6,5⟩
/-- Rotation entry 3908 in the three-prime certificates modulo 17. -/
def o17x3908 : Panels.Entry := ⟨((155,-170,-110),(58,170,-181),(194,85,142)),4,2,2⟩
/-- Rotation entry 3909 in the three-prime certificates modulo 17. -/
def o17x3909 : Panels.Entry := ⟨((5,-170,190),(-50,-187,-166),(250,-34,-37)),4,5,3⟩
/-- Rotation entry 3910 in the three-prime certificates modulo 17. -/
def o17x3910 : Panels.Entry := ⟨((-5,-190,170),(-50,-166,-187),(250,-37,-34)),4,6,4⟩
/-- Rotation entry 3911 in the three-prime certificates modulo 17. -/
def o17x3911 : Panels.Entry := ⟨((155,70,190),(-190,133,106),(-70,-206,133)),4,6,11⟩
/-- Rotation entry 3912 in the three-prime certificates modulo 17. -/
def o17x3912 : Panels.Entry := ⟨((235,14,98),(70,155,-190),(-70,202,139)),4,6,12⟩
/-- Rotation entry 3913 in the three-prime certificates modulo 17. -/
def o17x3913 : Panels.Entry := ⟨((-85,170,170),(238,34,85),(34,187,-170)),1,1,0⟩
/-- Rotation entry 3914 in the three-prime certificates modulo 17. -/
def o17x3914 : Panels.Entry := ⟨((-85,238,34),(170,85,-170),(-170,-34,-187)),4,5,0⟩
/-- Rotation entry 3915 in the three-prime certificates modulo 17. -/
def o17x3915 : Panels.Entry := ⟨((-15,180,180),(180,135,-120),(-180,120,-135)),0,0,8⟩
/-- Rotation entry 3916 in the three-prime certificates modulo 17. -/
def o17x3916 : Panels.Entry := ⟨((-135,120,-180),(-12,-216,-135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 3917 in the three-prime certificates modulo 17. -/
def o17x3917 : Panels.Entry := ⟨((-135,120,180),(204,0,153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 3918 in the three-prime certificates modulo 17. -/
def o17x3918 : Panels.Entry := ⟨((-85,-70,230),(238,10,91),(-34,245,62)),1,3,18⟩
/-- Rotation entry 3919 in the three-prime certificates modulo 17. -/
def o17x3919 : Panels.Entry := ⟨((-85,230,-70),(238,91,10),(-34,62,245)),1,4,17⟩
/-- Rotation entry 3920 in the three-prime certificates modulo 17. -/
def o17x3920 : Panels.Entry := ⟨((-245,-50,-50),(-10,-154,203),(-70,197,146)),1,5,5⟩
/-- Rotation entry 3921 in the three-prime certificates modulo 17. -/
def o17x3921 : Panels.Entry := ⟨((5,230,110),(50,107,-226),(-250,26,-43)),1,6,6⟩
/-- Rotation entry 3922 in the three-prime certificates modulo 17. -/
def o17x3922 : Panels.Entry := ⟨((-235,14,98),(-70,-202,-139),(70,-155,190)),1,6,13⟩
/-- Rotation entry 3923 in the three-prime certificates modulo 17. -/
def o17x3923 : Panels.Entry := ⟨((-155,-14,202),(190,-98,139),(70,235,70)),1,6,15⟩
/-- Rotation entry 3924 in the three-prime certificates modulo 17. -/
def o17x3924 : Panels.Entry := ⟨((-187,170,34),(166,190,-37),(-50,-5,-250)),2,2,6⟩
/-- Rotation entry 3925 in the three-prime certificates modulo 17. -/
def o17x3925 : Panels.Entry := ⟨((5,190,170),(118,149,-170),(-226,82,-85)),3,1,4⟩
/-- Rotation entry 3926 in the three-prime certificates modulo 17. -/
def o17x3926 : Panels.Entry := ⟨((-187,34,170),(166,-37,190),(50,250,5)),3,1,7⟩
/-- Rotation entry 3927 in the three-prime certificates modulo 17. -/
def o17x3927 : Panels.Entry := ⟨((-107,230,-26),(50,-5,-250),(-226,-110,-43)),3,2,7⟩
/-- Rotation entry 3928 in the three-prime certificates modulo 17. -/
def o17x3928 : Panels.Entry := ⟨((-139,190,98),(202,155,-14),(-70,70,-235)),3,2,14⟩
/-- Rotation entry 3929 in the three-prime certificates modulo 17. -/
def o17x3929 : Panels.Entry := ⟨((-203,50,-146),(-10,-245,-70),(-154,-50,197)),3,3,14⟩
/-- Rotation entry 3930 in the three-prime certificates modulo 17. -/
def o17x3930 : Panels.Entry := ⟨((-37,34,250),(190,170,5),(-166,187,-50)),4,1,2⟩
/-- Rotation entry 3931 in the three-prime certificates modulo 17. -/
def o17x3931 : Panels.Entry := ⟨((-203,146,50),(154,197,50),(-10,70,-245)),4,1,10⟩
/-- Rotation entry 3932 in the three-prime certificates modulo 17. -/
def o17x3932 : Panels.Entry := ⟨((-245,-10,-70),(34,-238,-85),(-62,-91,230)),4,1,13⟩
/-- Rotation entry 3933 in the three-prime certificates modulo 17. -/
def o17x3933 : Panels.Entry := ⟨((-203,50,146),(154,50,197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 3934 in the three-prime certificates modulo 17. -/
def o17x3934 : Panels.Entry := ⟨((-91,10,238),(230,70,85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 3935 in the three-prime certificates modulo 17. -/
def o17x3935 : Panels.Entry := ⟨((-187,-50,166),(34,-250,-37),(170,-5,190)),4,3,17⟩
/-- Rotation entry 3936 in the three-prime certificates modulo 17. -/
def o17x3936 : Panels.Entry := ⟨((-197,-154,50),(70,-10,245),(-146,203,50)),4,4,5⟩
/-- Rotation entry 3937 in the three-prime certificates modulo 17. -/
def o17x3937 : Panels.Entry := ⟨((-255,0,0),(0,-204,153),(0,153,204)),0,5,0⟩
/-- Rotation entry 3938 in the three-prime certificates modulo 17. -/
def o17x3938 : Panels.Entry := ⟨((-187,-170,34),(170,-170,85),(-34,85,238)),4,2,0⟩
/-- Rotation entry 3939 in the three-prime certificates modulo 17. -/
def o17x3939 : Panels.Entry := ⟨((-135,-120,180),(180,-180,15),(120,135,180)),0,0,13⟩
/-- Rotation entry 3940 in the three-prime certificates modulo 17. -/
def o17x3940 : Panels.Entry := ⟨((-245,70,10),(-70,-235,-70),(-10,-70,245)),1,0,15⟩
/-- Rotation entry 3941 in the three-prime certificates modulo 17. -/
def o17x3941 : Panels.Entry := ⟨((-85,230,70),(170,5,190),(170,110,-155)),2,0,18⟩
/-- Rotation entry 3942 in the three-prime certificates modulo 17. -/
def o17x3942 : Panels.Entry := ⟨((-245,50,-50),(-50,-250,-5),(-50,5,250)),3,0,7⟩
/-- Rotation entry 3943 in the three-prime certificates modulo 17. -/
def o17x3943 : Panels.Entry := ⟨((-245,-10,70),(70,-70,235),(10,245,70)),3,0,14⟩
/-- Rotation entry 3944 in the three-prime certificates modulo 17. -/
def o17x3944 : Panels.Entry := ⟨((-155,170,110),(-70,85,-230),(-190,-170,-5)),4,0,2⟩
/-- Rotation entry 3945 in the three-prime certificates modulo 17. -/
def o17x3945 : Panels.Entry := ⟨((-177,-36,180),(36,-252,-15),(180,15,180)),0,1,9⟩
/-- Rotation entry 3946 in the three-prime certificates modulo 17. -/
def o17x3946 : Panels.Entry := ⟨((-225,120,0),(-72,-135,-204),(-96,-180,153)),0,3,4⟩
/-- Rotation entry 3947 in the three-prime certificates modulo 17. -/
def o17x3947 : Panels.Entry := ⟨((63,120,216),(120,180,-135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 3948 in the three-prime certificates modulo 17. -/
def o17x3948 : Panels.Entry := ⟨((-231,108,0),(-108,-231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 3949 in the three-prime certificates modulo 17. -/
def o17x3949 : Panels.Entry := ⟨((-149,190,82),(118,-5,226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 3950 in the three-prime certificates modulo 17. -/
def o17x3950 : Panels.Entry := ⟨((-133,206,70),(-190,-70,-155),(106,133,-190)),2,1,5⟩
/-- Rotation entry 3951 in the three-prime certificates modulo 17. -/
def o17x3951 : Panels.Entry := ⟨((-155,-110,170),(194,-142,85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 3952 in the three-prime certificates modulo 17. -/
def o17x3952 : Panels.Entry := ⟨((-155,190,-70),(202,139,-70),(-14,-98,-235)),2,4,15⟩
/-- Rotation entry 3953 in the three-prime certificates modulo 17. -/
def o17x3953 : Panels.Entry := ⟨((-133,70,206),(-190,-155,-70),(106,-190,133)),3,2,5⟩
/-- Rotation entry 3954 in the three-prime certificates modulo 17. -/
def o17x3954 : Panels.Entry := ⟨((-155,170,-110),(194,85,-142),(-58,-170,-181)),3,3,3⟩
/-- Rotation entry 3955 in the three-prime certificates modulo 17. -/
def o17x3955 : Panels.Entry := ⟨((-155,-70,190),(-14,-235,-98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 3956 in the three-prime certificates modulo 17. -/
def o17x3956 : Panels.Entry := ⟨((-197,-70,146),(154,-10,203),(-50,245,50)),4,3,16⟩
/-- Rotation entry 3957 in the three-prime certificates modulo 17. -/
def o17x3957 : Panels.Entry := ⟨((-197,146,-70),(154,203,-10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 3958 in the three-prime certificates modulo 17. -/
def o17x3958 : Panels.Entry := ⟨((-85,170,-170),(34,-170,-187),(-238,-85,34)),2,3,0⟩
/-- Rotation entry 3959 in the three-prime certificates modulo 17. -/
def o17x3959 : Panels.Entry := ⟨((-203,154,-10),(146,197,70),(-50,-50,245)),2,4,12⟩
/-- Rotation entry 3960 in the three-prime certificates modulo 17. -/
def o17x3960 : Panels.Entry := ⟨((187,34,170),(34,238,-85),(-170,85,170)),2,4,0⟩
/-- Rotation entry 3961 in the three-prime certificates modulo 17. -/
def o17x3961 : Panels.Entry := ⟨((-203,-10,154),(146,70,197),(-50,245,-50)),3,3,15⟩
/-- Rotation entry 3962 in the three-prime certificates modulo 17. -/
def o17x3962 : Panels.Entry := ⟨((-135,180,-120),(180,15,-180),(-120,-180,-135)),0,0,10⟩
/-- Rotation entry 3963 in the three-prime certificates modulo 17. -/
def o17x3963 : Panels.Entry := ⟨((-135,-180,-120),(120,-180,135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 3964 in the three-prime certificates modulo 17. -/
def o17x3964 : Panels.Entry := ⟨((-153,-180,-96),(0,-120,225),(-204,135,72)),0,3,17⟩
/-- Rotation entry 3965 in the three-prime certificates modulo 17. -/
def o17x3965 : Panels.Entry := ⟨((-135,-12,216),(120,-216,63),(180,135,120)),0,6,7⟩
/-- Rotation entry 3966 in the three-prime certificates modulo 17. -/
def o17x3966 : Panels.Entry := ⟨((-203,10,154),(-50,-245,-50),(146,-70,197)),1,3,9⟩
/-- Rotation entry 3967 in the three-prime certificates modulo 17. -/
def o17x3967 : Panels.Entry := ⟨((-155,-170,-110),(110,-187,134),(-170,34,187)),1,5,3⟩
/-- Rotation entry 3968 in the three-prime certificates modulo 17. -/
def o17x3968 : Panels.Entry := ⟨((-155,-110,-170),(110,134,-187),(-170,187,34)),1,6,4⟩
/-- Rotation entry 3969 in the three-prime certificates modulo 17. -/
def o17x3969 : Panels.Entry := ⟨((-245,10,70),(50,-154,197),(50,203,146)),1,6,12⟩
/-- Rotation entry 3970 in the three-prime certificates modulo 17. -/
def o17x3970 : Panels.Entry := ⟨((-181,-58,-170),(142,-194,-85),(-110,-155,170)),2,1,1⟩
/-- Rotation entry 3971 in the three-prime certificates modulo 17. -/
def o17x3971 : Panels.Entry := ⟨((-187,-166,-50),(-34,-37,250),(-170,190,5)),2,1,17⟩
/-- Rotation entry 3972 in the three-prime certificates modulo 17. -/
def o17x3972 : Panels.Entry := ⟨((-155,-110,170),(170,-187,34),(110,134,187)),2,5,4⟩
/-- Rotation entry 3973 in the three-prime certificates modulo 17. -/
def o17x3973 : Panels.Entry := ⟨((-187,-50,-166),(-34,250,-37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 3974 in the three-prime certificates modulo 17. -/
def o17x3974 : Panels.Entry := ⟨((-155,170,-110),(170,34,-187),(110,187,134)),3,6,3⟩
/-- Rotation entry 3975 in the three-prime certificates modulo 17. -/
def o17x3975 : Panels.Entry := ⟨((-5,190,-170),(-110,-155,-170),(-230,70,85)),1,0,1⟩
/-- Rotation entry 3976 in the three-prime certificates modulo 17. -/
def o17x3976 : Panels.Entry := ⟨((-225,0,-120),(0,255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 3977 in the three-prime certificates modulo 17. -/
def o17x3977 : Panels.Entry := ⟨((-5,110,-230),(22,-229,-110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 3978 in the three-prime certificates modulo 17. -/
def o17x3978 : Panels.Entry := ⟨((-85,-70,-230),(170,-190,-5),(-170,-155,110)),2,0,17⟩
/-- Rotation entry 3979 in the three-prime certificates modulo 17. -/
def o17x3979 : Panels.Entry := ⟨((-225,0,120),(96,153,180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 3980 in the three-prime certificates modulo 17. -/
def o17x3980 : Panels.Entry := ⟨((-245,34,62),(-10,-238,91),(70,85,230)),2,5,2⟩
/-- Rotation entry 3981 in the three-prime certificates modulo 17. -/
def o17x3981 : Panels.Entry := ⟨((15,180,180),(-180,135,-120),(-180,-120,135)),0,0,5⟩
/-- Rotation entry 3982 in the three-prime certificates modulo 17. -/
def o17x3982 : Panels.Entry := ⟨((-153,96,-180),(204,72,-135),(0,-225,-120)),0,1,17⟩
/-- Rotation entry 3983 in the three-prime certificates modulo 17. -/
def o17x3983 : Panels.Entry := ⟨((-15,180,-180),(-36,-180,-177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 3984 in the three-prime certificates modulo 17. -/
def o17x3984 : Panels.Entry := ⟨((-181,58,-170),(110,-155,-170),(-142,-194,85)),4,4,4⟩
/-- Rotation entry 3985 in the three-prime certificates modulo 17. -/
def o17x3985 : Panels.Entry := ⟨((-197,146,-70),(154,203,-10),(50,-50,-245)),4,4,14⟩
/-- Rotation entry 3986 in the three-prime certificates modulo 17. -/
def o17x3986 : Panels.Entry := ⟨((85,230,-70),(238,-70,59),(-34,85,238)),4,2,17⟩
/-- Rotation entry 3987 in the three-prime certificates modulo 17. -/
def o17x3987 : Panels.Entry := ⟨((37,250,-34),(190,-5,170),(166,-50,-187)),2,2,4⟩
/-- Rotation entry 3988 in the three-prime certificates modulo 17. -/
def o17x3988 : Panels.Entry := ⟨((-85,170,170),(-70,155,-190),(-230,-110,-5)),1,0,13⟩
/-- Rotation entry 3989 in the three-prime certificates modulo 17. -/
def o17x3989 : Panels.Entry := ⟨((-177,36,-180),(180,-15,-180),(-36,-252,-15)),0,4,16⟩
/-- Rotation entry 3990 in the three-prime certificates modulo 17. -/
def o17x3990 : Panels.Entry := ⟨((-245,70,-10),(70,235,-70),(-10,-70,-245)),2,0,16⟩
/-- Rotation entry 3991 in the three-prime certificates modulo 17. -/
def o17x3991 : Panels.Entry := ⟨((-177,-36,-180),(36,-252,15),(-180,-15,180)),0,1,10⟩
/-- Rotation entry 3992 in the three-prime certificates modulo 17. -/
def o17x3992 : Panels.Entry := ⟨((-181,-142,110),(58,-194,-155),(170,-85,170)),1,4,14⟩
/-- Rotation entry 3993 in the three-prime certificates modulo 17. -/
def o17x3993 : Panels.Entry := ⟨((-235,70,-70),(-14,-202,-155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 3994 in the three-prime certificates modulo 17. -/
def o17x3994 : Panels.Entry := ⟨((85,230,70),(-170,110,-155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 3995 in the three-prime certificates modulo 17. -/
def o17x3995 : Panels.Entry := ⟨((-245,-70,-10),(10,-70,245),(-70,235,70)),4,0,10⟩
/-- Rotation entry 3996 in the three-prime certificates modulo 17. -/
def o17x3996 : Panels.Entry := ⟨((-63,216,120),(216,-12,135),(120,135,-180)),0,1,14⟩
/-- Rotation entry 3997 in the three-prime certificates modulo 17. -/
def o17x3997 : Panels.Entry := ⟨((85,-70,230),(238,59,-70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 3998 in the three-prime certificates modulo 17. -/
def o17x3998 : Panels.Entry := ⟨((-133,-206,70),(106,-133,-190),(190,-70,155)),4,4,7⟩
/-- Rotation entry 3999 in the three-prime certificates modulo 17. -/
def o17x3999 : Panels.Entry := ⟨((-177,-180,36),(-36,-15,-252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 4000 in the three-prime certificates modulo 17. -/
def o17x4000 : Panels.Entry := ⟨((-235,-70,70),(-70,245,10),(-70,-10,-245)),2,0,7⟩
/-- Rotation entry 4001 in the three-prime certificates modulo 17. -/
def o17x4001 : Panels.Entry := ⟨((-255,0,0),(0,225,120),(0,120,-225)),0,0,17⟩
/-- Rotation entry 4002 in the three-prime certificates modulo 17. -/
def o17x4002 : Panels.Entry := ⟨((-245,-50,50),(50,5,250),(-50,250,5)),2,0,6⟩
/-- Rotation entry 4003 in the three-prime certificates modulo 17. -/
def o17x4003 : Panels.Entry := ⟨((-5,-250,-50),(50,-50,245),(-250,-5,50)),3,0,13⟩
/-- Rotation entry 4004 in the three-prime certificates modulo 17. -/
def o17x4004 : Panels.Entry := ⟨((-235,70,70),(70,245,-10),(-70,10,-245)),4,0,5⟩
/-- Rotation entry 4005 in the three-prime certificates modulo 17. -/
def o17x4005 : Panels.Entry := ⟨((-153,0,-204),(96,225,-72),(180,-120,-135)),0,2,7⟩
/-- Rotation entry 4006 in the three-prime certificates modulo 17. -/
def o17x4006 : Panels.Entry := ⟨((-133,-106,-190),(206,-133,-70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 4007 in the three-prime certificates modulo 17. -/
def o17x4007 : Panels.Entry := ⟨((5,50,-250),(170,-187,-34),(-190,-166,-37)),1,6,9⟩
/-- Rotation entry 4008 in the three-prime certificates modulo 17. -/
def o17x4008 : Panels.Entry := ⟨((-149,190,-82),(118,-5,-226),(-170,-170,-85)),2,2,8⟩
/-- Rotation entry 4009 in the three-prime certificates modulo 17. -/
def o17x4009 : Panels.Entry := ⟨((-197,-50,-154),(146,50,-203),(70,-245,-10)),2,3,7⟩
/-- Rotation entry 4010 in the three-prime certificates modulo 17. -/
def o17x4010 : Panels.Entry := ⟨((-85,-238,34),(70,10,245),(-230,91,62)),2,6,7⟩
/-- Rotation entry 4011 in the three-prime certificates modulo 17. -/
def o17x4011 : Panels.Entry := ⟨((-107,-226,-50),(-26,-43,250),(-230,110,-5)),3,1,11⟩
/-- Rotation entry 4012 in the three-prime certificates modulo 17. -/
def o17x4012 : Panels.Entry := ⟨((-91,-230,62),(-10,70,245),(-238,85,-34)),3,2,9⟩
/-- Rotation entry 4013 in the three-prime certificates modulo 17. -/
def o17x4013 : Panels.Entry := ⟨((-139,-98,-190),(202,14,-155),(70,-235,70)),3,4,9⟩
/-- Rotation entry 4014 in the three-prime certificates modulo 17. -/
def o17x4014 : Panels.Entry := ⟨((-43,-26,-250),(110,-230,5),(-226,-107,50)),3,4,12⟩
/-- Rotation entry 4015 in the three-prime certificates modulo 17. -/
def o17x4015 : Panels.Entry := ⟨((-5,50,-250),(190,-166,-37),(-170,-187,-34)),4,6,16⟩
/-- Rotation entry 4016 in the three-prime certificates modulo 17. -/
def o17x4016 : Panels.Entry := ⟨((-5,-110,-230),(-22,-229,110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 4017 in the three-prime certificates modulo 17. -/
def o17x4017 : Panels.Entry := ⟨((-133,-106,190),(-70,-190,-155),(-206,133,-70)),2,4,9⟩
/-- Rotation entry 4018 in the three-prime certificates modulo 17. -/
def o17x4018 : Panels.Entry := ⟨((-133,190,-106),(-70,-155,-190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 4019 in the three-prime certificates modulo 17. -/
def o17x4019 : Panels.Entry := ⟨((85,-170,-170),(170,-85,170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 4020 in the three-prime certificates modulo 17. -/
def o17x4020 : Panels.Entry := ⟨((-63,-216,-120),(-216,-12,135),(-120,135,-180)),0,4,11⟩
/-- Rotation entry 4021 in the three-prime certificates modulo 17. -/
def o17x4021 : Panels.Entry := ⟨((-139,-202,70),(-190,155,70),(-98,-14,-235)),2,1,8⟩
/-- Rotation entry 4022 in the three-prime certificates modulo 17. -/
def o17x4022 : Panels.Entry := ⟨((-235,-70,-70),(-14,202,-155),(98,-139,-190)),1,4,8⟩
/-- Rotation entry 4023 in the three-prime certificates modulo 17. -/
def o17x4023 : Panels.Entry := ⟨((-155,-70,-190),(-110,230,5),(170,85,-170)),4,0,11⟩
/-- Rotation entry 4024 in the three-prime certificates modulo 17. -/
def o17x4024 : Panels.Entry := ⟨((-85,-170,-170),(34,170,-187),(238,-85,-34)),4,3,0⟩
/-- Rotation entry 4025 in the three-prime certificates modulo 17. -/
def o17x4025 : Panels.Entry := ⟨((135,-120,-180),(120,-135,180),(-180,-180,-15)),0,0,11⟩
/-- Rotation entry 4026 in the three-prime certificates modulo 17. -/
def o17x4026 : Panels.Entry := ⟨((5,-250,-50),(250,-5,50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 4027 in the three-prime certificates modulo 17. -/
def o17x4027 : Panels.Entry := ⟨((-5,-190,-170),(230,70,-85),(110,-155,170)),3,0,4⟩
/-- Rotation entry 4028 in the three-prime certificates modulo 17. -/
def o17x4028 : Panels.Entry := ⟨((-5,-226,118),(-190,82,149),(-170,-85,-170)),3,6,12⟩
/-- Rotation entry 4029 in the three-prime certificates modulo 17. -/
def o17x4029 : Panels.Entry := ⟨((85,-238,-34),(-70,-59,238),(-230,-70,-85)),4,5,4⟩
/-- Rotation entry 4030 in the three-prime certificates modulo 17. -/
def o17x4030 : Panels.Entry := ⟨((-15,-180,-180),(-36,180,-177),(252,15,-36)),0,3,5⟩
/-- Rotation entry 4031 in the three-prime certificates modulo 17. -/
def o17x4031 : Panels.Entry := ⟨((-5,-230,110),(-250,26,43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 4032 in the three-prime certificates modulo 17. -/
def o17x4032 : Panels.Entry := ⟨((-245,-70,10),(-70,235,-70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 4033 in the three-prime certificates modulo 17. -/
def o17x4033 : Panels.Entry := ⟨((5,-230,110),(22,110,229),(-254,5,22)),3,3,8⟩
/-- Rotation entry 4034 in the three-prime certificates modulo 17. -/
def o17x4034 : Panels.Entry := ⟨((5,-50,-250),(190,-166,37),(-170,-187,34)),3,5,15⟩
/-- Rotation entry 4035 in the three-prime certificates modulo 17. -/
def o17x4035 : Panels.Entry := ⟨((91,-238,-10),(-62,-34,245),(-230,-85,-70)),4,4,3⟩
/-- Rotation entry 4036 in the three-prime certificates modulo 17. -/
def o17x4036 : Panels.Entry := ⟨((15,-252,-36),(180,36,-177),(180,-15,180)),0,5,15⟩
/-- Rotation entry 4037 in the three-prime certificates modulo 17. -/
def o17x4037 : Panels.Entry := ⟨((-85,194,-142),(170,-58,-181),(-170,-155,-110)),1,6,18⟩
/-- Rotation entry 4038 in the three-prime certificates modulo 17. -/
def o17x4038 : Panels.Entry := ⟨((-181,142,110),(170,85,170),(58,194,-155)),3,1,12⟩
/-- Rotation entry 4039 in the three-prime certificates modulo 17. -/
def o17x4039 : Panels.Entry := ⟨((-155,-190,-70),(14,-98,235),(-202,139,70)),4,1,9⟩
/-- Rotation entry 4040 in the three-prime certificates modulo 17. -/
def o17x4040 : Panels.Entry := ⟨((-255,0,0),(0,-39,252),(0,252,39)),0,6,18⟩
/-- Rotation entry 4041 in the three-prime certificates modulo 17. -/
def o17x4041 : Panels.Entry := ⟨((5,250,50),(190,-37,166),(170,34,-187)),3,6,13⟩
/-- Rotation entry 4042 in the three-prime certificates modulo 17. -/
def o17x4042 : Panels.Entry := ⟨((-43,250,-26),(226,50,107),(110,-5,-230)),4,3,9⟩
/-- Rotation entry 4043 in the three-prime certificates modulo 17. -/
def o17x4043 : Panels.Entry := ⟨((-245,-34,62),(10,-238,-91),(70,-85,230)),4,6,2⟩
/-- Rotation entry 4044 in the three-prime certificates modulo 17. -/
def o17x4044 : Panels.Entry := ⟨((15,36,252),(180,177,-36),(-180,180,-15)),0,6,13⟩
/-- Rotation entry 4045 in the three-prime certificates modulo 17. -/
def o17x4045 : Panels.Entry := ⟨((-155,110,-170),(70,230,85),(190,5,-170)),3,0,1⟩
/-- Rotation entry 4046 in the three-prime certificates modulo 17. -/
def o17x4046 : Panels.Entry := ⟨((155,170,-110),(58,-170,-181),(-194,85,-142)),2,2,2⟩
/-- Rotation entry 4047 in the three-prime certificates modulo 17. -/
def o17x4047 : Panels.Entry := ⟨((-139,190,-98),(-70,70,235),(202,155,14)),4,3,13⟩
/-- Rotation entry 4048 in the three-prime certificates modulo 17. -/
def o17x4048 : Panels.Entry := ⟨((-5,230,110),(-50,107,-226),(-250,-26,43)),4,6,7⟩
/-- Rotation entry 4049 in the three-prime certificates modulo 17. -/
def o17x4049 : Panels.Entry := ⟨((135,120,-180),(72,-225,-96),(-204,0,-153)),0,3,13⟩
/-- Rotation entry 4050 in the three-prime certificates modulo 17. -/
def o17x4050 : Panels.Entry := ⟨((-155,58,-194),(-170,-170,85),(110,-181,-142)),1,6,7⟩
/-- Rotation entry 4051 in the three-prime certificates modulo 17. -/
def o17x4051 : Panels.Entry := ⟨((-85,34,238),(230,85,70),(-70,238,-59)),4,6,3⟩
/-- Rotation entry 4052 in the three-prime certificates modulo 17. -/
def o17x4052 : Panels.Entry := ⟨((155,110,-170),(70,-230,-85),(-190,5,-170)),2,0,4⟩
/-- Rotation entry 4053 in the three-prime certificates modulo 17. -/
def o17x4053 : Panels.Entry := ⟨((-85,-170,-170),(-230,5,110),(-70,190,-155)),4,0,15⟩
/-- Rotation entry 4054 in the three-prime certificates modulo 17. -/
def o17x4054 : Panels.Entry := ⟨((-39,0,-252),(252,0,-39),(0,-255,0)),0,2,2⟩
/-- Rotation entry 4055 in the three-prime certificates modulo 17. -/
def o17x4055 : Panels.Entry := ⟨((-203,-154,10),(-146,197,70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 4056 in the three-prime certificates modulo 17. -/
def o17x4056 : Panels.Entry := ⟨((-5,170,-190),(118,170,149),(226,-85,-82)),4,2,3⟩
/-- Rotation entry 4057 in the three-prime certificates modulo 17. -/
def o17x4057 : Panels.Entry := ⟨((-5,230,-110),(170,85,170),(190,-70,-155)),3,0,8⟩
/-- Rotation entry 4058 in the three-prime certificates modulo 17. -/
def o17x4058 : Panels.Entry := ⟨((-245,50,50),(-50,-250,5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 4059 in the three-prime certificates modulo 17. -/
def o17x4059 : Panels.Entry := ⟨((-155,-170,110),(-110,187,134),(-170,34,-187)),2,6,2⟩
/-- Rotation entry 4060 in the three-prime certificates modulo 17. -/
def o17x4060 : Panels.Entry := ⟨((5,-170,-190),(110,-170,155),(-230,-85,70)),3,0,2⟩
/-- Rotation entry 4061 in the three-prime certificates modulo 17. -/
def o17x4061 : Panels.Entry := ⟨((85,170,-170),(226,5,118),(82,-190,-149)),3,2,11⟩
/-- Rotation entry 4062 in the three-prime certificates modulo 17. -/
def o17x4062 : Panels.Entry := ⟨((-85,170,-170),(-230,-5,110),(70,190,155)),2,0,9⟩
/-- Rotation entry 4063 in the three-prime certificates modulo 17. -/
def o17x4063 : Panels.Entry := ⟨((133,106,-190),(-70,-190,-155),(-206,133,-70)),2,4,9⟩
/-- Rotation entry 4064 in the three-prime certificates modulo 17. -/
def o17x4064 : Panels.Entry := ⟨((5,190,-170),(118,149,170),(226,-82,-85)),4,1,4⟩
/-- Rotation entry 4065 in the three-prime certificates modulo 17. -/
def o17x4065 : Panels.Entry := ⟨((-155,-110,-170),(-194,142,85),(58,181,-170)),1,4,4⟩
/-- Rotation entry 4066 in the three-prime certificates modulo 17. -/
def o17x4066 : Panels.Entry := ⟨((5,226,-118),(-190,82,149),(-170,-85,-170)),3,6,12⟩
/-- Rotation entry 4067 in the three-prime certificates modulo 17. -/
def o17x4067 : Panels.Entry := ⟨((-197,-146,-70),(50,50,-245),(154,-203,-10)),2,1,12⟩
/-- Rotation entry 4068 in the three-prime certificates modulo 17. -/
def o17x4068 : Panels.Entry := ⟨((-37,-190,166),(-34,170,187),(-250,5,-50)),2,3,12⟩
/-- Rotation entry 4069 in the three-prime certificates modulo 17. -/
def o17x4069 : Panels.Entry := ⟨((-135,180,120),(-180,-15,-180),(-120,-180,135)),0,0,9⟩
/-- Rotation entry 4070 in the three-prime certificates modulo 17. -/
def o17x4070 : Panels.Entry := ⟨((-155,70,190),(-170,85,-170),(-110,-230,-5)),1,0,14⟩
/-- Rotation entry 4071 in the three-prime certificates modulo 17. -/
def o17x4071 : Panels.Entry := ⟨((-85,70,230),(-170,155,-110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 4072 in the three-prime certificates modulo 17. -/
def o17x4072 : Panels.Entry := ⟨((15,-180,180),(-36,177,180),(-252,-36,-15)),0,1,7⟩
/-- Rotation entry 4073 in the three-prime certificates modulo 17. -/
def o17x4073 : Panels.Entry := ⟨((-197,-146,70),(-50,-50,-245),(154,-203,10)),1,1,11⟩
/-- Rotation entry 4074 in the three-prime certificates modulo 17. -/
def o17x4074 : Panels.Entry := ⟨((5,110,230),(-50,226,-107),(-250,-43,26)),1,5,7⟩
/-- Rotation entry 4075 in the three-prime certificates modulo 17. -/
def o17x4075 : Panels.Entry := ⟨((-235,14,-98),(70,202,-139),(70,-155,-190)),2,5,14⟩
/-- Rotation entry 4076 in the three-prime certificates modulo 17. -/
def o17x4076 : Panels.Entry := ⟨((-135,-180,120),(-180,15,-180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 4077 in the three-prime certificates modulo 17. -/
def o17x4077 : Panels.Entry := ⟨((85,-34,238),(230,-62,-91),(70,245,10)),3,5,6⟩
/-- Rotation entry 4078 in the three-prime certificates modulo 17. -/
def o17x4078 : Panels.Entry := ⟨((-153,96,180),(-204,-72,-135),(0,-225,120)),0,1,18⟩
/-- Rotation entry 4079 in the three-prime certificates modulo 17. -/
def o17x4079 : Panels.Entry := ⟨((5,-250,50),(250,-5,-50),(50,50,245)),1,0,11⟩
/-- Rotation entry 4080 in the three-prime certificates modulo 17. -/
def o17x4080 : Panels.Entry := ⟨((-153,-204,0),(-96,72,-225),(180,-135,-120)),0,1,6⟩
/-- Rotation entry 4081 in the three-prime certificates modulo 17. -/
def o17x4081 : Panels.Entry := ⟨((-155,-194,58),(-170,85,-170),(110,-142,-181)),1,5,6⟩
/-- Rotation entry 4082 in the three-prime certificates modulo 17. -/
def o17x4082 : Panels.Entry := ⟨((85,-170,170),(170,-85,-170),(170,170,85)),2,0,0⟩
/-- Rotation entry 4083 in the three-prime certificates modulo 17. -/
def o17x4083 : Panels.Entry := ⟨((-15,-180,180),(-180,135,120),(-180,-120,-135)),0,0,6⟩
/-- Rotation entry 4084 in the three-prime certificates modulo 17. -/
def o17x4084 : Panels.Entry := ⟨((-225,-120,0),(-96,180,153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 4085 in the three-prime certificates modulo 17. -/
def o17x4085 : Panels.Entry := ⟨((63,-120,216),(-120,180,135),(-216,-135,-12)),0,3,15⟩
/-- Rotation entry 4086 in the three-prime certificates modulo 17. -/
def o17x4086 : Panels.Entry := ⟨((15,-180,-180),(252,36,-15),(36,-177,180)),0,1,8⟩
/-- Rotation entry 4087 in the three-prime certificates modulo 17. -/
def o17x4087 : Panels.Entry := ⟨((85,-170,170),(226,118,5),(82,-149,-190)),2,1,9⟩
/-- Rotation entry 4088 in the three-prime certificates modulo 17. -/
def o17x4088 : Panels.Entry := ⟨((-153,0,204),(180,-120,135),(96,225,72)),0,3,8⟩
/-- Rotation entry 4089 in the three-prime certificates modulo 17. -/
def o17x4089 : Panels.Entry := ⟨((-153,204,0),(-96,-72,-225),(-180,-135,120)),0,4,8⟩
/-- Rotation entry 4090 in the three-prime certificates modulo 17. -/
def o17x4090 : Panels.Entry := ⟨((43,-110,226),(26,230,107),(-250,5,50)),1,3,11⟩
/-- Rotation entry 4091 in the three-prime certificates modulo 17. -/
def o17x4091 : Panels.Entry := ⟨((5,-118,226),(-190,149,82),(-170,-170,-85)),2,5,15⟩
/-- Rotation entry 4092 in the three-prime certificates modulo 17. -/
def o17x4092 : Panels.Entry := ⟨((135,-216,12),(180,120,135),(-120,-63,216)),0,5,6⟩
/-- Rotation entry 4093 in the three-prime certificates modulo 17. -/
def o17x4093 : Panels.Entry := ⟨((-91,-10,238),(-230,70,-85),(-62,-245,-34)),2,3,1⟩
/-- Rotation entry 4094 in the three-prime certificates modulo 17. -/
def o17x4094 : Panels.Entry := ⟨((-155,-190,70),(14,-98,-235),(202,-139,70)),3,1,10⟩
/-- Rotation entry 4095 in the three-prime certificates modulo 17. -/
def o17x4095 : Panels.Entry := ⟨((133,-190,106),(-70,-155,-190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 4096 in the three-prime certificates modulo 17. -/
def o17x4096 : Panels.Entry := ⟨((-155,-170,-110),(-194,85,142),(58,-170,181)),1,3,3⟩
/-- Rotation entry 4097 in the three-prime certificates modulo 17. -/
def o17x4097 : Panels.Entry := ⟨((-187,-34,170),(-166,-37,-190),(50,-250,5)),1,4,5⟩
/-- Rotation entry 4098 in the three-prime certificates modulo 17. -/
def o17x4098 : Panels.Entry := ⟨((85,170,170),(34,-187,170),(238,-34,-85)),4,4,0⟩
/-- Rotation entry 4099 in the three-prime certificates modulo 17. -/
def o17x4099 : Panels.Entry := ⟨((-85,230,-70),(-170,-5,190),(170,110,155)),1,0,17⟩
/-- Rotation entry 4100 in the three-prime certificates modulo 17. -/
def o17x4100 : Panels.Entry := ⟨((225,120,0),(72,-135,-204),(-96,180,-153)),0,2,1⟩
/-- Rotation entry 4101 in the three-prime certificates modulo 17. -/
def o17x4101 : Panels.Entry := ⟨((-155,190,70),(-70,-133,206),(190,106,133)),1,5,16⟩
/-- Rotation entry 4102 in the three-prime certificates modulo 17. -/
def o17x4102 : Panels.Entry := ⟨((181,170,-58),(-142,85,-194),(-110,170,155)),4,3,3⟩
/-- Rotation entry 4103 in the three-prime certificates modulo 17. -/
def o17x4103 : Panels.Entry := ⟨((5,250,-50),(-170,-34,-187),(-190,37,166)),4,5,14⟩
/-- Rotation entry 4104 in the three-prime certificates modulo 17. -/
def o17x4104 : Panels.Entry := ⟨((155,70,190),(-70,-206,133),(-190,133,106)),4,6,11⟩
/-- Rotation entry 4105 in the three-prime certificates modulo 17. -/
def o17x4105 : Panels.Entry := ⟨((5,170,-190),(-230,85,70),(110,170,155)),1,0,2⟩
/-- Rotation entry 4106 in the three-prime certificates modulo 17. -/
def o17x4106 : Panels.Entry := ⟨((155,170,110),(190,-170,-5),(70,85,-230)),1,0,3⟩
/-- Rotation entry 4107 in the three-prime certificates modulo 17. -/
def o17x4107 : Panels.Entry := ⟨((-5,110,230),(-190,-155,70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 4108 in the three-prime certificates modulo 17. -/
def o17x4108 : Panels.Entry := ⟨((187,170,-34),(-134,110,-187),(-110,155,170)),4,2,4⟩
/-- Rotation entry 4109 in the three-prime certificates modulo 17. -/
def o17x4109 : Panels.Entry := ⟨((187,110,134),(-34,-170,187),(170,-155,-110)),4,3,18⟩
/-- Rotation entry 4110 in the three-prime certificates modulo 17. -/
def o17x4110 : Panels.Entry := ⟨((85,170,170),(-230,110,5),(-70,-155,190)),4,0,12⟩
/-- Rotation entry 4111 in the three-prime certificates modulo 17. -/
def o17x4111 : Panels.Entry := ⟨((-15,36,252),(-180,-180,15),(180,-177,36)),0,6,12⟩
/-- Rotation entry 4112 in the three-prime certificates modulo 17. -/
def o17x4112 : Panels.Entry := ⟨((203,10,154),(50,-245,-50),(146,70,-197)),4,2,16⟩
/-- Rotation entry 4113 in the three-prime certificates modulo 17. -/
def o17x4113 : Panels.Entry := ⟨((153,180,-96),(204,-135,72),(0,-120,-225)),0,2,18⟩
/-- Rotation entry 4114 in the three-prime certificates modulo 17. -/
def o17x4114 : Panels.Entry := ⟨((-155,70,-190),(-190,-133,106),(-70,206,133)),2,5,13⟩
/-- Rotation entry 4115 in the three-prime certificates modulo 17. -/
def o17x4115 : Panels.Entry := ⟨((-187,170,-34),(-134,-110,187),(110,155,170)),1,3,1⟩
/-- Rotation entry 4116 in the three-prime certificates modulo 17. -/
def o17x4116 : Panels.Entry := ⟨((85,238,34),(230,-70,-85),(-70,59,-238)),1,5,1⟩
/-- Rotation entry 4117 in the three-prime certificates modulo 17. -/
def o17x4117 : Panels.Entry := ⟨((-5,22,254),(110,-229,22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 4118 in the three-prime certificates modulo 17. -/
def o17x4118 : Panels.Entry := ⟨((5,254,-22),(-110,22,229),(230,5,110)),1,6,10⟩
/-- Rotation entry 4119 in the three-prime certificates modulo 17. -/
def o17x4119 : Panels.Entry := ⟨((203,50,-146),(-154,50,-197),(-10,245,70)),2,2,11⟩
/-- Rotation entry 4120 in the three-prime certificates modulo 17. -/
def o17x4120 : Panels.Entry := ⟨((5,110,-230),(-254,22,5),(22,229,110)),2,4,8⟩
/-- Rotation entry 4121 in the three-prime certificates modulo 17. -/
def o17x4121 : Panels.Entry := ⟨((-43,250,26),(-226,-50,107),(110,-5,230)),3,2,10⟩
/-- Rotation entry 4122 in the three-prime certificates modulo 17. -/
def o17x4122 : Panels.Entry := ⟨((-5,190,170),(226,82,-85),(-118,149,-170)),2,4,1⟩
/-- Rotation entry 4123 in the three-prime certificates modulo 17. -/
def o17x4123 : Panels.Entry := ⟨((-85,194,142),(-170,58,-181),(170,155,-110)),2,5,17⟩
/-- Rotation entry 4124 in the three-prime certificates modulo 17. -/
def o17x4124 : Panels.Entry := ⟨((149,170,-118),(-82,-85,-226),(-190,170,5)),1,2,3⟩
/-- Rotation entry 4125 in the three-prime certificates modulo 17. -/
def o17x4125 : Panels.Entry := ⟨((85,142,-194),(-170,-110,-155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 4126 in the three-prime certificates modulo 17. -/
def o17x4126 : Panels.Entry := ⟨((5,254,22),(110,-22,229),(230,5,-110)),2,5,9⟩
/-- Rotation entry 4127 in the three-prime certificates modulo 17. -/
def o17x4127 : Panels.Entry := ⟨((-85,238,-34),(-70,10,245),(230,91,62)),3,6,6⟩
/-- Rotation entry 4128 in the three-prime certificates modulo 17. -/
def o17x4128 : Panels.Entry := ⟨((85,226,82),(170,-118,149),(170,5,-190)),1,6,17⟩
/-- Rotation entry 4129 in the three-prime certificates modulo 17. -/
def o17x4129 : Panels.Entry := ⟨((133,70,-206),(106,190,133),(-190,155,-70)),1,2,7⟩
/-- Rotation entry 4130 in the three-prime certificates modulo 17. -/
def o17x4130 : Panels.Entry := ⟨((235,70,-70),(-14,202,155),(-98,139,-190)),2,4,7⟩
/-- Rotation entry 4131 in the three-prime certificates modulo 17. -/
def o17x4131 : Panels.Entry := ⟨((-155,194,-58),(110,142,181),(170,85,-170)),4,5,7⟩
/-- Rotation entry 4132 in the three-prime certificates modulo 17. -/
def o17x4132 : Panels.Entry := ⟨((-187,-34,-170),(50,-250,-5),(-166,-37,190)),2,4,6⟩
/-- Rotation entry 4133 in the three-prime certificates modulo 17. -/
def o17x4133 : Panels.Entry := ⟨((-5,-110,-230),(190,-155,70),(170,170,-85)),1,0,7⟩
/-- Rotation entry 4134 in the three-prime certificates modulo 17. -/
def o17x4134 : Panels.Entry := ⟨((-85,170,170),(194,155,-58),(-142,110,-181)),1,2,10⟩
/-- Rotation entry 4135 in the three-prime certificates modulo 17. -/
def o17x4135 : Panels.Entry := ⟨((-155,190,-70),(-14,-98,-235),(202,139,-70)),2,4,15⟩
/-- Rotation entry 4136 in the three-prime certificates modulo 17. -/
def o17x4136 : Panels.Entry := ⟨((-85,70,-230),(-238,10,91),(34,245,62)),4,2,18⟩
/-- Rotation entry 4137 in the three-prime certificates modulo 17. -/
def o17x4137 : Panels.Entry := ⟨((-187,166,-50),(34,-37,-250),(-170,-190,5)),4,4,18⟩
/-- Rotation entry 4138 in the three-prime certificates modulo 17. -/
def o17x4138 : Panels.Entry := ⟨((107,230,26),(226,-110,43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 4139 in the three-prime certificates modulo 17. -/
def o17x4139 : Panels.Entry := ⟨((-5,250,-50),(170,-34,-187),(-190,-37,-166)),1,5,11⟩
/-- Rotation entry 4140 in the three-prime certificates modulo 17. -/
def o17x4140 : Panels.Entry := ⟨((-187,134,-110),(-170,-110,155),(34,187,170)),2,1,18⟩
/-- Rotation entry 4141 in the three-prime certificates modulo 17. -/
def o17x4141 : Panels.Entry := ⟨((-5,250,50),(230,26,-107),(-110,43,-226)),2,5,12⟩
/-- Rotation entry 4142 in the three-prime certificates modulo 17. -/
def o17x4142 : Panels.Entry := ⟨((85,230,-70),(-34,-62,-245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 4143 in the three-prime certificates modulo 17. -/
def o17x4143 : Panels.Entry := ⟨((181,142,110),(170,-85,-170),(58,-194,155)),2,4,13⟩
/-- Rotation entry 4144 in the three-prime certificates modulo 17. -/
def o17x4144 : Panels.Entry := ⟨((229,110,22),(22,5,-254),(-110,230,-5)),3,2,12⟩
/-- Rotation entry 4145 in the three-prime certificates modulo 17. -/
def o17x4145 : Panels.Entry := ⟨((-85,170,-170),(-142,-181,-110),(-194,58,155)),2,1,14⟩
/-- Rotation entry 4146 in the three-prime certificates modulo 17. -/
def o17x4146 : Panels.Entry := ⟨((85,170,170),(-230,5,110),(-70,190,-155)),4,0,15⟩
/-- Rotation entry 4147 in the three-prime certificates modulo 17. -/
def o17x4147 : Panels.Entry := ⟨((187,50,166),(170,-5,-190),(-34,250,-37)),3,2,18⟩
/-- Rotation entry 4148 in the three-prime certificates modulo 17. -/
def o17x4148 : Panels.Entry := ⟨((-37,166,-190),(-250,-50,5),(-34,187,170)),3,4,15⟩
/-- Rotation entry 4149 in the three-prime certificates modulo 17. -/
def o17x4149 : Panels.Entry := ⟨((85,170,-170),(-82,-149,-190),(-226,118,5)),3,4,16⟩
/-- Rotation entry 4150 in the three-prime certificates modulo 17. -/
def o17x4150 : Panels.Entry := ⟨((153,0,204),(180,120,-135),(-96,225,72)),0,2,5⟩
/-- Rotation entry 4151 in the three-prime certificates modulo 17. -/
def o17x4151 : Panels.Entry := ⟨((153,-180,96),(0,120,225),(-204,-135,72)),0,3,18⟩
/-- Rotation entry 4152 in the three-prime certificates modulo 17. -/
def o17x4152 : Panels.Entry := ⟨((197,-146,-70),(154,203,10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 4153 in the three-prime certificates modulo 17. -/
def o17x4153 : Panels.Entry := ⟨((37,-166,-190),(-34,187,-170),(250,50,5)),4,4,16⟩
/-- Rotation entry 4154 in the three-prime certificates modulo 17. -/
def o17x4154 : Panels.Entry := ⟨((-5,-226,-118),(-170,-85,170),(-190,82,-149)),4,5,11⟩
/-- Rotation entry 4155 in the three-prime certificates modulo 17. -/
def o17x4155 : Panels.Entry := ⟨((85,-82,-226),(170,190,-5),(170,-149,118)),4,5,18⟩
/-- Rotation entry 4156 in the three-prime certificates modulo 17. -/
def o17x4156 : Panels.Entry := ⟨((-85,-170,170),(-238,85,-34),(-34,-170,-187)),3,2,0⟩
/-- Rotation entry 4157 in the three-prime certificates modulo 17. -/
def o17x4157 : Panels.Entry := ⟨((-153,-96,-180),(0,225,-120),(204,-72,-135)),0,4,18⟩
/-- Rotation entry 4158 in the three-prime certificates modulo 17. -/
def o17x4158 : Panels.Entry := ⟨((-135,-204,-72),(-120,0,225),(-180,153,-96)),0,5,2⟩
/-- Rotation entry 4159 in the three-prime certificates modulo 17. -/
def o17x4159 : Panels.Entry := ⟨((85,-70,-230),(-34,238,-85),(238,59,70)),3,1,17⟩
/-- Rotation entry 4160 in the three-prime certificates modulo 17. -/
def o17x4160 : Panels.Entry := ⟨((-197,-154,-50),(-146,203,-50),(70,-10,-245)),3,4,6⟩
/-- Rotation entry 4161 in the three-prime certificates modulo 17. -/
def o17x4161 : Panels.Entry := ⟨((-85,-230,70),(-34,85,238),(-238,70,-59)),4,2,17⟩
/-- Rotation entry 4162 in the three-prime certificates modulo 17. -/
def o17x4162 : Panels.Entry := ⟨((-155,-202,14),(-190,139,-98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 4163 in the three-prime certificates modulo 17. -/
def o17x4163 : Panels.Entry := ⟨((-155,14,-202),(-190,-98,139),(70,-235,-70)),4,6,10⟩
/-- Rotation entry 4164 in the three-prime certificates modulo 17. -/
def o17x4164 : Panels.Entry := ⟨((245,-70,10),(62,230,91),(-34,-85,238)),2,2,16⟩
/-- Rotation entry 4165 in the three-prime certificates modulo 17. -/
def o17x4165 : Panels.Entry := ⟨((107,-226,-50),(-230,-110,5),(-26,43,-250)),2,4,14⟩
/-- Rotation entry 4166 in the three-prime certificates modulo 17. -/
def o17x4166 : Panels.Entry := ⟨((-85,142,-194),(170,181,58),(170,-110,-155)),4,5,17⟩
/-- Rotation entry 4167 in the three-prime certificates modulo 17. -/
def o17x4167 : Panels.Entry := ⟨((203,-50,-146),(-10,-245,70),(-154,-50,-197)),4,2,13⟩
/-- Rotation entry 4168 in the three-prime certificates modulo 17. -/
def o17x4168 : Panels.Entry := ⟨((139,-202,-70),(-190,-155,70),(98,-14,235)),4,4,6⟩
/-- Rotation entry 4169 in the three-prime certificates modulo 17. -/
def o17x4169 : Panels.Entry := ⟨((245,10,-70),(50,-203,146),(-50,-154,-197)),3,5,14⟩
/-- Rotation entry 4170 in the three-prime certificates modulo 17. -/
def o17x4170 : Panels.Entry := ⟨((-155,-14,-202),(190,-98,-139),(-70,-235,70)),2,5,16⟩
/-- Rotation entry 4171 in the three-prime certificates modulo 17. -/
def o17x4171 : Panels.Entry := ⟨((149,-190,82),(118,-5,-226),(-170,-170,-85)),2,2,8⟩
/-- Rotation entry 4172 in the three-prime certificates modulo 17. -/
def o17x4172 : Panels.Entry := ⟨((-85,34,-238),(230,85,-70),(70,-238,-59)),3,5,2⟩
/-- Rotation entry 4173 in the three-prime certificates modulo 17. -/
def o17x4173 : Panels.Entry := ⟨((-85,-170,-170),(-142,181,-110),(194,58,-155)),4,4,12⟩
/-- Rotation entry 4174 in the three-prime certificates modulo 17. -/
def o17x4174 : Panels.Entry := ⟨((-5,-250,50),(110,43,226),(-230,26,107)),4,6,14⟩
/-- Rotation entry 4175 in the three-prime certificates modulo 17. -/
def o17x4175 : Panels.Entry := ⟨((-85,-194,142),(-170,155,110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 4176 in the three-prime certificates modulo 17. -/
def o17x4176 : Panels.Entry := ⟨((197,-70,-146),(154,10,203),(-50,-245,50)),2,3,10⟩
/-- Rotation entry 4177 in the three-prime certificates modulo 17. -/
def o17x4177 : Panels.Entry := ⟨((5,-50,250),(-230,107,26),(-110,-226,-43)),4,5,16⟩
/-- Rotation entry 4178 in the three-prime certificates modulo 17. -/
def o17x4178 : Panels.Entry := ⟨((-225,-96,72),(0,153,204),(-120,180,-135)),0,5,16⟩
/-- Rotation entry 4179 in the three-prime certificates modulo 17. -/
def o17x4179 : Panels.Entry := ⟨((133,-106,-190),(70,-190,155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 4180 in the three-prime certificates modulo 17. -/
def o17x4180 : Panels.Entry := ⟨((-107,50,-226),(26,250,43),(230,-5,-110)),4,2,15⟩
/-- Rotation entry 4181 in the three-prime certificates modulo 17. -/
def o17x4181 : Panels.Entry := ⟨((-187,34,-170),(110,-170,-155),(-134,-187,110)),4,1,3⟩
/-- Rotation entry 4182 in the three-prime certificates modulo 17. -/
def o17x4182 : Panels.Entry := ⟨((43,-226,-110),(-26,107,-230),(250,50,-5)),3,1,15⟩
/-- Rotation entry 4183 in the three-prime certificates modulo 17. -/
def o17x4183 : Panels.Entry := ⟨((155,-190,70),(170,170,85),(-110,-5,230)),2,0,15⟩
/-- Rotation entry 4184 in the three-prime certificates modulo 17. -/
def o17x4184 : Panels.Entry := ⟨((-5,-230,-110),(190,70,-155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 4185 in the three-prime certificates modulo 17. -/
def o17x4185 : Panels.Entry := ⟨((-39,-252,0),(0,0,-255),(252,-39,0)),0,1,1⟩
/-- Rotation entry 4186 in the three-prime certificates modulo 17. -/
def o17x4186 : Panels.Entry := ⟨((-107,-50,226),(-230,-5,-110),(26,-250,-43)),1,3,10⟩
/-- Rotation entry 4187 in the three-prime certificates modulo 17. -/
def o17x4187 : Panels.Entry := ⟨((85,-170,170),(82,190,149),(-226,5,118)),2,3,14⟩
/-- Rotation entry 4188 in the three-prime certificates modulo 17. -/
def o17x4188 : Panels.Entry := ⟨((-187,-170,-34),(-110,155,-170),(134,-110,-187)),3,3,4⟩
/-- Rotation entry 4189 in the three-prime certificates modulo 17. -/
def o17x4189 : Panels.Entry := ⟨((43,-250,26),(226,50,107),(110,-5,-230)),4,3,9⟩
/-- Rotation entry 4190 in the three-prime certificates modulo 17. -/
def o17x4190 : Panels.Entry := ⟨((5,-190,170),(50,-166,-187),(250,37,34)),1,6,1⟩
/-- Rotation entry 4191 in the three-prime certificates modulo 17. -/
def o17x4191 : Panels.Entry := ⟨((133,-106,190),(206,133,-70),(-70,190,155)),3,1,16⟩
/-- Rotation entry 4192 in the three-prime certificates modulo 17. -/
def o17x4192 : Panels.Entry := ⟨((235,-70,70),(-14,155,202),(-98,-190,139)),3,3,6⟩
/-- Rotation entry 4193 in the three-prime certificates modulo 17. -/
def o17x4193 : Panels.Entry := ⟨((-187,-170,-34),(50,-5,-250),(-166,190,-37)),3,3,7⟩
/-- Rotation entry 4194 in the three-prime certificates modulo 17. -/
def o17x4194 : Panels.Entry := ⟨((-107,50,226),(-230,5,-110),(-26,-250,43)),3,3,16⟩
/-- Rotation entry 4195 in the three-prime certificates modulo 17. -/
def o17x4195 : Panels.Entry := ⟨((-181,-110,142),(-58,-155,-194),(170,-170,85)),4,2,9⟩
/-- Rotation entry 4196 in the three-prime certificates modulo 17. -/
def o17x4196 : Panels.Entry := ⟨((-149,-118,170),(-190,-5,-170),(82,-226,-85)),4,4,1⟩
/-- Rotation entry 4197 in the three-prime certificates modulo 17. -/
def o17x4197 : Panels.Entry := ⟨((-5,-50,250),(250,-50,-5),(50,245,50)),1,0,9⟩
/-- Rotation entry 4198 in the three-prime certificates modulo 17. -/
def o17x4198 : Panels.Entry := ⟨((85,34,238),(-230,-62,91),(70,-245,10)),1,6,8⟩
/-- Rotation entry 4199 in the three-prime certificates modulo 17. -/
def o17x4199 : Panels.Entry := ⟨((225,0,120),(-72,204,135),(-96,-153,180)),0,1,2⟩
/-- Rotation entry 4200 in the three-prime certificates modulo 17. -/
def o17x4200 : Panels.Entry := ⟨((187,-170,34),(-50,-5,250),(-166,-190,-37)),1,3,5⟩
/-- Rotation entry 4201 in the three-prime certificates modulo 17. -/
def o17x4201 : Panels.Entry := ⟨((-43,-110,-226),(250,5,-50),(26,-230,107)),3,3,13⟩
/-- Rotation entry 4202 in the three-prime certificates modulo 17. -/
def o17x4202 : Panels.Entry := ⟨((-187,-170,34),(110,-155,-170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 4203 in the three-prime certificates modulo 17. -/
def o17x4203 : Panels.Entry := ⟨((-85,-170,170),(70,-190,-155),(230,-5,110)),3,0,16⟩
/-- Rotation entry 4204 in the three-prime certificates modulo 17. -/
def o17x4204 : Panels.Entry := ⟨((135,-180,120),(216,120,-63),(-12,135,216)),0,3,10⟩
/-- Rotation entry 4205 in the three-prime certificates modulo 17. -/
def o17x4205 : Panels.Entry := ⟨((-203,-146,50),(10,70,245),(-154,197,-50)),2,4,16⟩
/-- Rotation entry 4206 in the three-prime certificates modulo 17. -/
def o17x4206 : Panels.Entry := ⟨((5,-110,230),(170,-170,-85),(190,155,70)),3,0,5⟩
/-- Rotation entry 4207 in the three-prime certificates modulo 17. -/
def o17x4207 : Panels.Entry := ⟨((231,108,0),(-108,231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 4208 in the three-prime certificates modulo 17. -/
def o17x4208 : Panels.Entry := ⟨((135,-72,204),(-120,-225,0),(180,-96,-153)),0,5,4⟩
/-- Rotation entry 4209 in the three-prime certificates modulo 17. -/
def o17x4209 : Panels.Entry := ⟨((-5,50,250),(-230,107,-26),(-110,-226,43)),3,6,15⟩
/-- Rotation entry 4210 in the three-prime certificates modulo 17. -/
def o17x4210 : Panels.Entry := ⟨((149,190,82),(-170,170,-85),(-118,-5,226)),4,2,6⟩
/-- Rotation entry 4211 in the three-prime certificates modulo 17. -/
def o17x4211 : Panels.Entry := ⟨((155,190,70),(-70,133,-206),(-190,106,133)),4,5,9⟩
/-- Rotation entry 4212 in the three-prime certificates modulo 17. -/
def o17x4212 : Panels.Entry := ⟨((155,190,-70),(-110,5,-230),(-170,170,85)),3,0,10⟩
/-- Rotation entry 4213 in the three-prime certificates modulo 17. -/
def o17x4213 : Panels.Entry := ⟨((135,180,120),(204,-153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 4214 in the three-prime certificates modulo 17. -/
def o17x4214 : Panels.Entry := ⟨((-37,250,34),(-166,-50,187),(190,5,170)),4,2,1⟩
/-- Rotation entry 4215 in the three-prime certificates modulo 17. -/
def o17x4215 : Panels.Entry := ⟨((245,-62,34),(70,230,-85),(-10,91,238)),4,5,1⟩
/-- Rotation entry 4216 in the three-prime certificates modulo 17. -/
def o17x4216 : Panels.Entry := ⟨((155,-170,110),(190,170,-5),(-70,85,230)),3,0,3⟩
/-- Rotation entry 4217 in the three-prime certificates modulo 17. -/
def o17x4217 : Panels.Entry := ⟨((235,-98,-14),(70,190,-155),(70,139,202)),1,5,10⟩
/-- Rotation entry 4218 in the three-prime certificates modulo 17. -/
def o17x4218 : Panels.Entry := ⟨((-91,230,62),(10,70,-245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 4219 in the three-prime certificates modulo 17. -/
def o17x4219 : Panels.Entry := ⟨((-85,-34,238),(-170,-170,-85),(170,-187,34)),2,5,0⟩
/-- Rotation entry 4220 in the three-prime certificates modulo 17. -/
def o17x4220 : Panels.Entry := ⟨((-135,12,216),(-120,-216,-63),(180,-135,120)),0,5,5⟩
/-- Rotation entry 4221 in the three-prime certificates modulo 17. -/
def o17x4221 : Panels.Entry := ⟨((43,-26,250),(110,230,5),(-226,107,50)),1,1,14⟩
/-- Rotation entry 4222 in the three-prime certificates modulo 17. -/
def o17x4222 : Panels.Entry := ⟨((5,170,190),(-250,-34,37),(50,-187,166)),2,6,3⟩
/-- Rotation entry 4223 in the three-prime certificates modulo 17. -/
def o17x4223 : Panels.Entry := ⟨((5,50,250),(-110,226,-43),(-230,-107,26)),2,6,10⟩
/-- Rotation entry 4224 in the three-prime certificates modulo 17. -/
def o17x4224 : Panels.Entry := ⟨((135,72,204),(-120,225,0),(-180,-96,153)),0,6,1⟩
/-- Rotation entry 4225 in the three-prime certificates modulo 17. -/
def o17x4225 : Panels.Entry := ⟨((-85,142,194),(-170,-181,58),(170,-110,155)),3,6,18⟩
/-- Rotation entry 4226 in the three-prime certificates modulo 17. -/
def o17x4226 : Panels.Entry := ⟨((-5,170,190),(226,-85,82),(-118,-170,149)),3,3,2⟩
/-- Rotation entry 4227 in the three-prime certificates modulo 17. -/
def o17x4227 : Panels.Entry := ⟨((135,120,180),(-72,225,-96),(-204,0,153)),0,2,14⟩
/-- Rotation entry 4228 in the three-prime certificates modulo 17. -/
def o17x4228 : Panels.Entry := ⟨((5,22,254),(230,-110,5),(110,229,-22)),3,6,11⟩
/-- Rotation entry 4229 in the three-prime certificates modulo 17. -/
def o17x4229 : Panels.Entry := ⟨((-5,50,250),(230,-107,26),(-110,-226,43)),3,6,15⟩
/-- Rotation entry 4230 in the three-prime certificates modulo 17. -/
def o17x4230 : Panels.Entry := ⟨((85,-82,226),(170,190,5),(-170,149,118)),3,6,17⟩
/-- Rotation entry 4231 in the three-prime certificates modulo 17. -/
def o17x4231 : Panels.Entry := ⟨((85,-70,230),(-34,-245,-62),(-238,10,91)),4,2,18⟩
/-- Rotation entry 4232 in the three-prime certificates modulo 17. -/
def o17x4232 : Panels.Entry := ⟨((181,110,142),(170,-170,-85),(58,155,-194)),3,3,10⟩
/-- Rotation entry 4233 in the three-prime certificates modulo 17. -/
def o17x4233 : Panels.Entry := ⟨((-225,72,96),(-120,-135,-180),(0,-204,153)),0,5,13⟩
/-- Rotation entry 4234 in the three-prime certificates modulo 17. -/
def o17x4234 : Panels.Entry := ⟨((5,22,254),(110,229,-22),(230,-110,5)),3,6,11⟩
/-- Rotation entry 4235 in the three-prime certificates modulo 17. -/
def o17x4235 : Panels.Entry := ⟨((133,-70,206),(106,-190,-133),(190,155,-70)),4,3,6⟩
/-- Rotation entry 4236 in the three-prime certificates modulo 17. -/
def o17x4236 : Panels.Entry := ⟨((133,-206,70),(106,133,190),(-190,-70,155)),1,1,6⟩
/-- Rotation entry 4237 in the three-prime certificates modulo 17. -/
def o17x4237 : Panels.Entry := ⟨((-139,-202,-70),(98,14,-235),(190,-155,70)),1,1,7⟩
/-- Rotation entry 4238 in the three-prime certificates modulo 17. -/
def o17x4238 : Panels.Entry := ⟨((85,-238,34),(70,59,238),(-230,-70,85)),3,6,4⟩
/-- Rotation entry 4239 in the three-prime certificates modulo 17. -/
def o17x4239 : Panels.Entry := ⟨((-43,-226,-110),(-250,50,-5),(26,107,-230)),2,4,10⟩
/-- Rotation entry 4240 in the three-prime certificates modulo 17. -/
def o17x4240 : Panels.Entry := ⟨((-5,-118,-226),(-170,170,-85),(-190,-149,82)),4,6,9⟩
/-- Rotation entry 4241 in the three-prime certificates modulo 17. -/
def o17x4241 : Panels.Entry := ⟨((-139,70,-202),(-190,70,155),(98,235,14)),3,2,8⟩
/-- Rotation entry 4242 in the three-prime certificates modulo 17. -/
def o17x4242 : Panels.Entry := ⟨((-85,70,-230),(-34,238,85),(-238,-59,70)),4,1,18⟩
/-- Rotation entry 4243 in the three-prime certificates modulo 17. -/
def o17x4243 : Panels.Entry := ⟨((245,70,10),(50,-197,154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 4244 in the three-prime certificates modulo 17. -/
def o17x4244 : Panels.Entry := ⟨((-155,-202,-14),(190,-139,-98),(-70,70,-235)),3,6,14⟩
/-- Rotation entry 4245 in the three-prime certificates modulo 17. -/
def o17x4245 : Panels.Entry := ⟨((59,70,-238),(238,-85,34),(-70,-230,-85)),3,2,1⟩
/-- Rotation entry 4246 in the three-prime certificates modulo 17. -/
def o17x4246 : Panels.Entry := ⟨((153,-204,0),(-180,-135,-120),(96,72,-225)),0,4,7⟩
/-- Rotation entry 4247 in the three-prime certificates modulo 17. -/
def o17x4247 : Panels.Entry := ⟨((-85,-230,-70),(-34,85,-238),(238,-70,-59)),3,3,18⟩
/-- Rotation entry 4248 in the three-prime certificates modulo 17. -/
def o17x4248 : Panels.Entry := ⟨((197,-50,-154),(-70,-245,-10),(-146,50,-203)),3,2,6⟩
/-- Rotation entry 4249 in the three-prime certificates modulo 17. -/
def o17x4249 : Panels.Entry := ⟨((139,-70,-202),(-190,70,-155),(98,235,-14)),4,3,7⟩
/-- Rotation entry 4250 in the three-prime certificates modulo 17. -/
def o17x4250 : Panels.Entry := ⟨((-149,-118,-170),(-190,-5,170),(-82,226,-85)),3,4,1⟩
/-- Rotation entry 4251 in the three-prime certificates modulo 17. -/
def o17x4251 : Panels.Entry := ⟨((43,26,-250),(226,107,50),(110,-230,-5)),4,4,11⟩
/-- Rotation entry 4252 in the three-prime certificates modulo 17. -/
def o17x4252 : Panels.Entry := ⟨((-225,96,72),(120,180,135),(0,153,-204)),0,6,10⟩
/-- Rotation entry 4253 in the three-prime certificates modulo 17. -/
def o17x4253 : Panels.Entry := ⟨((37,34,-250),(166,187,50),(190,-170,5)),2,4,2⟩
/-- Rotation entry 4254 in the three-prime certificates modulo 17. -/
def o17x4254 : Panels.Entry := ⟨((187,34,-170),(-50,250,-5),(-166,-37,-190)),1,4,5⟩
/-- Rotation entry 4255 in the three-prime certificates modulo 17. -/
def o17x4255 : Panels.Entry := ⟨((37,-190,-166),(-250,-5,-50),(34,170,-187)),4,3,14⟩
/-- Rotation entry 4256 in the three-prime certificates modulo 17. -/
def o17x4256 : Panels.Entry := ⟨((245,-50,-50),(-70,-197,-146),(-10,154,-203)),4,5,8⟩
/-- Rotation entry 4257 in the three-prime certificates modulo 17. -/
def o17x4257 : Panels.Entry := ⟨((-135,-120,-180),(12,-216,135),(-216,63,120)),0,4,14⟩
/-- Rotation entry 4258 in the three-prime certificates modulo 17. -/
def o17x4258 : Panels.Entry := ⟨((43,-110,-226),(-26,-230,107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 4259 in the three-prime certificates modulo 17. -/
def o17x4259 : Panels.Entry := ⟨((85,226,-82),(170,-118,-149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 4260 in the three-prime certificates modulo 17. -/
def o17x4260 : Panels.Entry := ⟨((-59,-70,-238),(238,-85,-34),(-70,-230,85)),4,3,1⟩
/-- Rotation entry 4261 in the three-prime certificates modulo 17. -/
def o17x4261 : Panels.Entry := ⟨((39,0,-252),(0,255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 4262 in the three-prime certificates modulo 17. -/
def o17x4262 : Panels.Entry := ⟨((-225,72,-96),(0,204,153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 4263 in the three-prime certificates modulo 17. -/
def o17x4263 : Panels.Entry := ⟨((-203,50,-146),(10,245,70),(-154,-50,197)),3,3,14⟩
/-- Rotation entry 4264 in the three-prime certificates modulo 17. -/
def o17x4264 : Panels.Entry := ⟨((149,82,-190),(118,-226,-5),(-170,-85,-170)),3,1,8⟩
/-- Rotation entry 4265 in the three-prime certificates modulo 17. -/
def o17x4265 : Panels.Entry := ⟨((-43,-26,-250),(110,-230,5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 4266 in the three-prime certificates modulo 17. -/
def o17x4266 : Panels.Entry := ⟨((135,120,180),(-180,180,15),(-120,-135,180)),0,0,14⟩
/-- Rotation entry 4267 in the three-prime certificates modulo 17. -/
def o17x4267 : Panels.Entry := ⟨((135,180,-120),(-120,180,135),(180,-15,180)),0,0,15⟩
/-- Rotation entry 4268 in the three-prime certificates modulo 17. -/
def o17x4268 : Panels.Entry := ⟨((155,-170,110),(70,-85,-230),(190,170,-5)),3,0,3⟩
/-- Rotation entry 4269 in the three-prime certificates modulo 17. -/
def o17x4269 : Panels.Entry := ⟨((235,-70,70),(-70,-245,-10),(70,-10,-245)),3,0,6⟩
/-- Rotation entry 4270 in the three-prime certificates modulo 17. -/
def o17x4270 : Panels.Entry := ⟨((225,0,120),(-96,-153,180),(72,-204,-135)),0,1,2⟩
/-- Rotation entry 4271 in the three-prime certificates modulo 17. -/
def o17x4271 : Panels.Entry := ⟨((225,-120,0),(72,135,-204),(96,180,153)),0,2,4⟩
/-- Rotation entry 4272 in the three-prime certificates modulo 17. -/
def o17x4272 : Panels.Entry := ⟨((181,58,-170),(-142,194,-85),(110,155,170)),1,1,1⟩
/-- Rotation entry 4273 in the three-prime certificates modulo 17. -/
def o17x4273 : Panels.Entry := ⟨((197,146,-70),(-50,-50,-245),(-154,203,-10)),1,1,11⟩
/-- Rotation entry 4274 in the three-prime certificates modulo 17. -/
def o17x4274 : Panels.Entry := ⟨((37,190,166),(34,-170,187),(250,-5,-50)),1,2,11⟩
/-- Rotation entry 4275 in the three-prime certificates modulo 17. -/
def o17x4275 : Panels.Entry := ⟨((155,110,170),(-170,187,34),(-110,-134,187)),1,6,4⟩
/-- Rotation entry 4276 in the three-prime certificates modulo 17. -/
def o17x4276 : Panels.Entry := ⟨((85,70,230),(-238,-10,91),(34,-245,62)),2,2,17⟩
/-- Rotation entry 4277 in the three-prime certificates modulo 17. -/
def o17x4277 : Panels.Entry := ⟨((-5,190,170),(-118,149,-170),(226,82,-85)),2,4,1⟩
/-- Rotation entry 4278 in the three-prime certificates modulo 17. -/
def o17x4278 : Panels.Entry := ⟨((155,170,-110),(-110,187,134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 4279 in the three-prime certificates modulo 17. -/
def o17x4279 : Panels.Entry := ⟨((187,-166,-50),(-34,37,-250),(170,190,5)),3,4,17⟩
/-- Rotation entry 4280 in the three-prime certificates modulo 17. -/
def o17x4280 : Panels.Entry := ⟨((5,250,50),(-110,-43,226),(230,-26,107)),3,5,13⟩
/-- Rotation entry 4281 in the three-prime certificates modulo 17. -/
def o17x4281 : Panels.Entry := ⟨((-5,230,110),(-22,-110,229),(254,-5,22)),4,2,7⟩
/-- Rotation entry 4282 in the three-prime certificates modulo 17. -/
def o17x4282 : Panels.Entry := ⟨((203,-50,-146),(10,245,-70),(154,50,197)),4,2,13⟩
/-- Rotation entry 4283 in the three-prime certificates modulo 17. -/
def o17x4283 : Panels.Entry := ⟨((203,10,154),(-146,-70,197),(50,-245,-50)),4,2,16⟩
/-- Rotation entry 4284 in the three-prime certificates modulo 17. -/
def o17x4284 : Panels.Entry := ⟨((135,-180,120),(180,15,-180),(120,180,135)),0,0,10⟩
/-- Rotation entry 4285 in the three-prime certificates modulo 17. -/
def o17x4285 : Panels.Entry := ⟨((135,180,120),(180,-15,-180),(-120,180,-135)),0,0,16⟩
/-- Rotation entry 4286 in the three-prime certificates modulo 17. -/
def o17x4286 : Panels.Entry := ⟨((235,70,70),(70,-245,10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 4287 in the three-prime certificates modulo 17. -/
def o17x4287 : Panels.Entry := ⟨((-5,250,-50),(-250,5,50),(50,50,245)),1,0,11⟩
/-- Rotation entry 4288 in the three-prime certificates modulo 17. -/
def o17x4288 : Panels.Entry := ⟨((155,-70,190),(170,-85,-170),(110,230,-5)),2,0,13⟩
/-- Rotation entry 4289 in the three-prime certificates modulo 17. -/
def o17x4289 : Panels.Entry := ⟨((85,-70,230),(170,-155,-110),(170,190,-5)),4,0,18⟩
/-- Rotation entry 4290 in the three-prime certificates modulo 17. -/
def o17x4290 : Panels.Entry := ⟨((39,252,0),(0,0,-255),(-252,39,0)),0,1,1⟩
/-- Rotation entry 4291 in the three-prime certificates modulo 17. -/
def o17x4291 : Panels.Entry := ⟨((-15,180,180),(36,-177,180),(252,36,-15)),0,1,8⟩
/-- Rotation entry 4292 in the three-prime certificates modulo 17. -/
def o17x4292 : Panels.Entry := ⟨((153,-96,180),(204,72,-135),(0,225,120)),0,1,17⟩
/-- Rotation entry 4293 in the three-prime certificates modulo 17. -/
def o17x4293 : Panels.Entry := ⟨((177,180,36),(36,15,-252),(-180,180,-15)),0,2,13⟩
/-- Rotation entry 4294 in the three-prime certificates modulo 17. -/
def o17x4294 : Panels.Entry := ⟨((-153,180,96),(0,-120,225),(204,135,72)),0,2,17⟩
/-- Rotation entry 4295 in the three-prime certificates modulo 17. -/
def o17x4295 : Panels.Entry := ⟨((187,-110,134),(34,-170,-187),(-170,-155,110)),2,3,17⟩
/-- Rotation entry 4296 in the three-prime certificates modulo 17. -/
def o17x4296 : Panels.Entry := ⟨((235,70,-70),(14,-202,-155),(-98,139,-190)),2,4,7⟩
/-- Rotation entry 4297 in the three-prime certificates modulo 17. -/
def o17x4297 : Panels.Entry := ⟨((133,106,-190),(-206,133,-70),(70,190,155)),2,4,9⟩
/-- Rotation entry 4298 in the three-prime certificates modulo 17. -/
def o17x4298 : Panels.Entry := ⟨((-5,-110,230),(50,-226,-107),(250,43,26)),2,6,8⟩
/-- Rotation entry 4299 in the three-prime certificates modulo 17. -/
def o17x4299 : Panels.Entry := ⟨((181,-58,-170),(-110,155,-170),(142,194,85)),3,4,4⟩
/-- Rotation entry 4300 in the three-prime certificates modulo 17. -/
def o17x4300 : Panels.Entry := ⟨((155,190,70),(-14,98,-235),(-202,139,70)),4,1,9⟩
/-- Rotation entry 4301 in the three-prime certificates modulo 17. -/
def o17x4301 : Panels.Entry := ⟨((-85,170,170),(-170,85,-170),(-170,-170,85)),1,0,0⟩
/-- Rotation entry 4302 in the three-prime certificates modulo 17. -/
def o17x4302 : Panels.Entry := ⟨((-187,34,170),(34,-238,85),(170,85,170)),3,1,0⟩
/-- Rotation entry 4303 in the three-prime certificates modulo 17. -/
def o17x4303 : Panels.Entry := ⟨((187,170,34),(-170,170,85),(34,-85,238)),3,3,0⟩
/-- Rotation entry 4304 in the three-prime certificates modulo 17. -/
def o17x4304 : Panels.Entry := ⟨((177,36,-180),(-36,252,15),(180,15,180)),0,1,9⟩
/-- Rotation entry 4305 in the three-prime certificates modulo 17. -/
def o17x4305 : Panels.Entry := ⟨((225,0,-120),(0,-255,0),(-120,0,-225)),0,0,3⟩
/-- Rotation entry 4306 in the three-prime certificates modulo 17. -/
def o17x4306 : Panels.Entry := ⟨((-85,170,-170),(-170,85,170),(170,170,85)),2,0,0⟩
/-- Rotation entry 4307 in the three-prime certificates modulo 17. -/
def o17x4307 : Panels.Entry := ⟨((-155,170,110),(-190,-170,-5),(70,-85,230)),4,0,2⟩
/-- Rotation entry 4308 in the three-prime certificates modulo 17. -/
def o17x4308 : Panels.Entry := ⟨((245,-50,-50),(50,250,-5),(50,-5,250)),4,0,8⟩
/-- Rotation entry 4309 in the three-prime certificates modulo 17. -/
def o17x4309 : Panels.Entry := ⟨((245,10,70),(-70,70,235),(-10,-245,70)),4,0,13⟩
/-- Rotation entry 4310 in the three-prime certificates modulo 17. -/
def o17x4310 : Panels.Entry := ⟨((-5,230,-110),(22,110,229),(254,-5,-22)),3,3,8⟩
/-- Rotation entry 4311 in the three-prime certificates modulo 17. -/
def o17x4311 : Panels.Entry := ⟨((-85,226,82),(-170,-118,149),(-170,5,-190)),4,6,17⟩
/-- Rotation entry 4312 in the three-prime certificates modulo 17. -/
def o17x4312 : Panels.Entry := ⟨((85,-170,170),(-194,-155,-58),(142,-110,-181)),2,3,9⟩
/-- Rotation entry 4313 in the three-prime certificates modulo 17. -/
def o17x4313 : Panels.Entry := ⟨((255,0,0),(0,-225,120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 4314 in the three-prime certificates modulo 17. -/
def o17x4314 : Panels.Entry := ⟨((135,-120,-180),(12,216,-135),(216,63,120)),0,1,11⟩
/-- Rotation entry 4315 in the three-prime certificates modulo 17. -/
def o17x4315 : Panels.Entry := ⟨((153,0,204),(-180,120,135),(-96,-225,72)),0,2,7⟩
/-- Rotation entry 4316 in the three-prime certificates modulo 17. -/
def o17x4316 : Panels.Entry := ⟨((153,-204,0),(96,72,-225),(180,135,120)),0,4,7⟩
/-- Rotation entry 4317 in the three-prime certificates modulo 17. -/
def o17x4317 : Panels.Entry := ⟨((235,-14,-98),(-70,-202,-139),(-70,155,-190)),1,6,13⟩
/-- Rotation entry 4318 in the three-prime certificates modulo 17. -/
def o17x4318 : Panels.Entry := ⟨((197,146,70),(50,50,-245),(-154,203,10)),2,1,12⟩
/-- Rotation entry 4319 in the three-prime certificates modulo 17. -/
def o17x4319 : Panels.Entry := ⟨((-43,110,226),(-26,-230,107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 4320 in the three-prime certificates modulo 17. -/
def o17x4320 : Panels.Entry := ⟨((91,-230,62),(-10,-70,-245),(238,85,-34)),2,3,16⟩
/-- Rotation entry 4321 in the three-prime certificates modulo 17. -/
def o17x4321 : Panels.Entry := ⟨((155,14,202),(-190,98,139),(-70,-235,70)),2,5,16⟩
/-- Rotation entry 4322 in the three-prime certificates modulo 17. -/
def o17x4322 : Panels.Entry := ⟨((133,206,70),(-106,133,-190),(-190,70,155)),3,4,8⟩
/-- Rotation entry 4323 in the three-prime certificates modulo 17. -/
def o17x4323 : Panels.Entry := ⟨((85,170,-170),(142,-181,-110),(194,58,155)),3,4,11⟩
/-- Rotation entry 4324 in the three-prime certificates modulo 17. -/
def o17x4324 : Panels.Entry := ⟨((155,-110,170),(-170,-187,34),(-110,134,187)),3,5,1⟩
/-- Rotation entry 4325 in the three-prime certificates modulo 17. -/
def o17x4325 : Panels.Entry := ⟨((107,-230,-26),(-50,5,-250),(226,110,-43)),4,3,8⟩
/-- Rotation entry 4326 in the three-prime certificates modulo 17. -/
def o17x4326 : Panels.Entry := ⟨((-5,118,226),(190,-149,82),(170,170,-85)),1,6,16⟩
/-- Rotation entry 4327 in the three-prime certificates modulo 17. -/
def o17x4327 : Panels.Entry := ⟨((85,-170,-170),(-34,170,-187),(238,85,34)),1,2,0⟩
/-- Rotation entry 4328 in the three-prime certificates modulo 17. -/
def o17x4328 : Panels.Entry := ⟨((85,-238,34),(-170,-85,-170),(170,34,-187)),3,6,0⟩
/-- Rotation entry 4329 in the three-prime certificates modulo 17. -/
def o17x4329 : Panels.Entry := ⟨((177,36,180),(-36,252,-15),(-180,-15,180)),0,1,10⟩
/-- Rotation entry 4330 in the three-prime certificates modulo 17. -/
def o17x4330 : Panels.Entry := ⟨((255,0,0),(0,204,153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 4331 in the three-prime certificates modulo 17. -/
def o17x4331 : Panels.Entry := ⟨((85,-170,170),(-238,-34,85),(-34,-187,-170)),2,1,0⟩
/-- Rotation entry 4332 in the three-prime certificates modulo 17. -/
def o17x4332 : Panels.Entry := ⟨((85,-70,-230),(-170,-190,-5),(170,-155,110)),3,0,17⟩
/-- Rotation entry 4333 in the three-prime certificates modulo 17. -/
def o17x4333 : Panels.Entry := ⟨((-5,50,-250),(-190,166,37),(170,187,34)),4,6,16⟩
/-- Rotation entry 4334 in the three-prime certificates modulo 17. -/
def o17x4334 : Panels.Entry := ⟨((63,216,120),(-216,-12,135),(-120,135,-180)),0,4,11⟩
/-- Rotation entry 4335 in the three-prime certificates modulo 17. -/
def o17x4335 : Panels.Entry := ⟨((135,12,216),(-120,216,63),(-180,-135,120)),0,5,8⟩
/-- Rotation entry 4336 in the three-prime certificates modulo 17. -/
def o17x4336 : Panels.Entry := ⟨((-43,26,250),(-110,-230,5),(226,-107,50)),2,1,13⟩
/-- Rotation entry 4337 in the three-prime certificates modulo 17. -/
def o17x4337 : Panels.Entry := ⟨((15,-180,180),(-180,-135,-120),(180,-120,-135)),0,0,7⟩
/-- Rotation entry 4338 in the three-prime certificates modulo 17. -/
def o17x4338 : Panels.Entry := ⟨((-5,250,50),(-250,5,-50),(-50,-50,245)),2,0,12⟩
/-- Rotation entry 4339 in the three-prime certificates modulo 17. -/
def o17x4339 : Panels.Entry := ⟨((245,70,10),(70,-235,-70),(-10,70,-245)),4,0,10⟩
/-- Rotation entry 4340 in the three-prime certificates modulo 17. -/
def o17x4340 : Panels.Entry := ⟨((-15,252,-36),(-180,-36,-177),(-180,15,180)),0,6,16⟩
/-- Rotation entry 4341 in the three-prime certificates modulo 17. -/
def o17x4341 : Panels.Entry := ⟨((-15,180,-180),(-252,-36,-15),(-36,177,180)),0,1,7⟩
/-- Rotation entry 4342 in the three-prime certificates modulo 17. -/
def o17x4342 : Panels.Entry := ⟨((135,-180,-120),(-180,-15,-180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 4343 in the three-prime certificates modulo 17. -/
def o17x4343 : Panels.Entry := ⟨((245,70,-10),(-10,70,245),(70,-235,70)),3,0,9⟩
/-- Rotation entry 4344 in the three-prime certificates modulo 17. -/
def o17x4344 : Panels.Entry := ⟨((-135,120,-180),(-120,135,180),(180,180,-15)),0,0,12⟩
/-- Rotation entry 4345 in the three-prime certificates modulo 17. -/
def o17x4345 : Panels.Entry := ⟨((85,170,170),(238,-85,-34),(34,170,-187)),4,3,0⟩
/-- Rotation entry 4346 in the three-prime certificates modulo 17. -/
def o17x4346 : Panels.Entry := ⟨((-15,-180,180),(180,-135,-120),(180,120,135)),0,0,6⟩
/-- Rotation entry 4347 in the three-prime certificates modulo 17. -/
def o17x4347 : Panels.Entry := ⟨((245,-70,10),(70,235,-70),(10,70,245)),2,0,16⟩
/-- Rotation entry 4348 in the three-prime certificates modulo 17. -/
def o17x4348 : Panels.Entry := ⟨((187,50,166),(-34,250,-37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 4349 in the three-prime certificates modulo 17. -/
def o17x4349 : Panels.Entry := ⟨((155,70,190),(14,235,-98),(-202,70,139)),4,2,11⟩
/-- Rotation entry 4350 in the three-prime certificates modulo 17. -/
def o17x4350 : Panels.Entry := ⟨((-85,70,230),(-238,-59,-70),(34,-238,85)),3,1,17⟩
/-- Rotation entry 4351 in the three-prime certificates modulo 17. -/
def o17x4351 : Panels.Entry := ⟨((245,50,50),(-50,-5,250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 4352 in the three-prime certificates modulo 17. -/
def o17x4352 : Panels.Entry := ⟨((153,-96,-180),(-204,-72,-135),(0,225,-120)),0,1,18⟩
/-- Rotation entry 4353 in the three-prime certificates modulo 17. -/
def o17x4353 : Panels.Entry := ⟨((15,-180,-180),(36,180,-177),(252,-15,36)),0,2,8⟩
/-- Rotation entry 4354 in the three-prime certificates modulo 17. -/
def o17x4354 : Panels.Entry := ⟨((153,180,-96),(0,120,225),(204,-135,72)),0,2,18⟩
/-- Rotation entry 4355 in the three-prime certificates modulo 17. -/
def o17x4355 : Panels.Entry := ⟨((135,120,-180),(-12,216,135),(216,-63,120)),0,4,13⟩
/-- Rotation entry 4356 in the three-prime certificates modulo 17. -/
def o17x4356 : Panels.Entry := ⟨((177,-36,-180),(-180,15,-180),(36,252,-15)),0,4,15⟩
/-- Rotation entry 4357 in the three-prime certificates modulo 17. -/
def o17x4357 : Panels.Entry := ⟨((225,-96,72),(-120,-180,135),(0,-153,-204)),0,5,9⟩
/-- Rotation entry 4358 in the three-prime certificates modulo 17. -/
def o17x4358 : Panels.Entry := ⟨((155,-190,-70),(-202,-139,-70),(14,98,-235)),1,4,16⟩
/-- Rotation entry 4359 in the three-prime certificates modulo 17. -/
def o17x4359 : Panels.Entry := ⟨((155,190,-70),(-14,98,235),(202,-139,70)),3,1,10⟩
/-- Rotation entry 4360 in the three-prime certificates modulo 17. -/
def o17x4360 : Panels.Entry := ⟨((245,10,-70),(-34,238,-85),(62,91,230)),3,1,14⟩
/-- Rotation entry 4361 in the three-prime certificates modulo 17. -/
def o17x4361 : Panels.Entry := ⟨((155,-110,170),(-170,-187,34),(110,-134,-187)),3,5,1⟩
/-- Rotation entry 4362 in the three-prime certificates modulo 17. -/
def o17x4362 : Panels.Entry := ⟨((5,-110,-230),(-22,229,-110),(254,22,-5)),4,1,6⟩
/-- Rotation entry 4363 in the three-prime certificates modulo 17. -/
def o17x4363 : Panels.Entry := ⟨((181,-142,110),(-170,-85,170),(-58,-194,-155)),4,1,11⟩
/-- Rotation entry 4364 in the three-prime certificates modulo 17. -/
def o17x4364 : Panels.Entry := ⟨((155,-110,-170),(-70,-230,85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 4365 in the three-prime certificates modulo 17. -/
def o17x4365 : Panels.Entry := ⟨((197,154,50),(-70,10,245),(146,-203,50)),3,4,6⟩
/-- Rotation entry 4366 in the three-prime certificates modulo 17. -/
def o17x4366 : Panels.Entry := ⟨((187,-34,170),(-166,37,190),(-50,-250,5)),4,1,8⟩
/-- Rotation entry 4367 in the three-prime certificates modulo 17. -/
def o17x4367 : Panels.Entry := ⟨((107,226,-50),(26,43,250),(230,-110,-5)),4,1,12⟩
/-- Rotation entry 4368 in the three-prime certificates modulo 17. -/
def o17x4368 : Panels.Entry := ⟨((91,230,62),(10,-70,245),(238,-85,-34)),4,3,10⟩
/-- Rotation entry 4369 in the three-prime certificates modulo 17. -/
def o17x4369 : Panels.Entry := ⟨((85,-170,170),(70,-155,-190),(230,110,-5)),2,0,14⟩
/-- Rotation entry 4370 in the three-prime certificates modulo 17. -/
def o17x4370 : Panels.Entry := ⟨((5,110,-230),(22,229,110),(254,-22,-5)),2,4,8⟩
/-- Rotation entry 4371 in the three-prime certificates modulo 17. -/
def o17x4371 : Panels.Entry := ⟨((139,98,-190),(-202,-14,-155),(-70,235,70)),4,4,10⟩
/-- Rotation entry 4372 in the three-prime certificates modulo 17. -/
def o17x4372 : Panels.Entry := ⟨((-5,-190,170),(-118,-149,-170),(226,-82,-85)),4,1,4⟩
/-- Rotation entry 4373 in the three-prime certificates modulo 17. -/
def o17x4373 : Panels.Entry := ⟨((5,250,-50),(-50,50,245),(250,5,50)),4,0,14⟩
/-- Rotation entry 4374 in the three-prime certificates modulo 17. -/
def o17x4374 : Panels.Entry := ⟨((5,-190,-170),(110,155,-170),(230,-70,85)),2,0,1⟩
/-- Rotation entry 4375 in the three-prime certificates modulo 17. -/
def o17x4375 : Panels.Entry := ⟨((139,202,70),(190,-155,70),(98,14,-235)),1,1,7⟩
/-- Rotation entry 4376 in the three-prime certificates modulo 17. -/
def o17x4376 : Panels.Entry := ⟨((235,-70,-70),(14,202,-155),(98,139,190)),4,1,5⟩
/-- Rotation entry 4377 in the three-prime certificates modulo 17. -/
def o17x4377 : Panels.Entry := ⟨((-85,34,-238),(170,187,-34),(170,-170,-85)),3,5,0⟩
/-- Rotation entry 4378 in the three-prime certificates modulo 17. -/
def o17x4378 : Panels.Entry := ⟨((-155,-110,-170),(-70,230,-85),(190,-5,-170)),1,0,4⟩
/-- Rotation entry 4379 in the three-prime certificates modulo 17. -/
def o17x4379 : Panels.Entry := ⟨((-5,-50,-250),(-170,187,-34),(190,166,-37)),2,5,10⟩
/-- Rotation entry 4380 in the three-prime certificates modulo 17. -/
def o17x4380 : Panels.Entry := ⟨((5,-170,-190),(-118,-170,149),(-226,85,-82)),3,3,2⟩
/-- Rotation entry 4381 in the three-prime certificates modulo 17. -/
def o17x4381 : Panels.Entry := ⟨((-5,-230,-110),(170,-85,170),(-190,-70,155)),1,0,6⟩
/-- Rotation entry 4382 in the three-prime certificates modulo 17. -/
def o17x4382 : Panels.Entry := ⟨((85,170,-170),(230,-5,110),(70,-190,-155)),3,0,16⟩
/-- Rotation entry 4383 in the three-prime certificates modulo 17. -/
def o17x4383 : Panels.Entry := ⟨((-135,-120,-180),(-72,225,-96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 4384 in the three-prime certificates modulo 17. -/
def o17x4384 : Panels.Entry := ⟨((153,0,-204),(-96,-225,-72),(-180,120,-135)),0,3,8⟩
/-- Rotation entry 4385 in the three-prime certificates modulo 17. -/
def o17x4385 : Panels.Entry := ⟨((245,-10,-70),(34,238,85),(62,-91,230)),1,4,12⟩
/-- Rotation entry 4386 in the three-prime certificates modulo 17. -/
def o17x4386 : Panels.Entry := ⟨((43,26,-250),(-110,230,5),(226,107,50)),4,4,11⟩
/-- Rotation entry 4387 in the three-prime certificates modulo 17. -/
def o17x4387 : Panels.Entry := ⟨((-149,-82,-190),(-118,226,-5),(170,85,-170)),4,1,7⟩
/-- Rotation entry 4388 in the three-prime certificates modulo 17. -/
def o17x4388 : Panels.Entry := ⟨((107,26,-230),(50,-250,-5),(-226,-43,-110)),2,1,6⟩
/-- Rotation entry 4389 in the three-prime certificates modulo 17. -/
def o17x4389 : Panels.Entry := ⟨((63,216,-120),(216,12,135),(120,-135,-180)),0,4,12⟩
/-- Rotation entry 4390 in the three-prime certificates modulo 17. -/
def o17x4390 : Panels.Entry := ⟨((197,70,146),(-154,10,203),(50,-245,50)),3,2,15⟩
/-- Rotation entry 4391 in the three-prime certificates modulo 17. -/
def o17x4391 : Panels.Entry := ⟨((235,-14,98),(70,202,-139),(-70,155,190)),2,5,14⟩
/-- Rotation entry 4392 in the three-prime certificates modulo 17. -/
def o17x4392 : Panels.Entry := ⟨((85,-34,238),(-230,-85,70),(70,-238,-59)),3,5,2⟩
/-- Rotation entry 4393 in the three-prime certificates modulo 17. -/
def o17x4393 : Panels.Entry := ⟨((5,-230,110),(50,-107,-226),(250,26,43)),3,5,8⟩
/-- Rotation entry 4394 in the three-prime certificates modulo 17. -/
def o17x4394 : Panels.Entry := ⟨((149,-190,-82),(-118,5,-226),(170,170,-85)),1,3,7⟩
/-- Rotation entry 4395 in the three-prime certificates modulo 17. -/
def o17x4395 : Panels.Entry := ⟨((155,70,-190),(110,-230,5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 4396 in the three-prime certificates modulo 17. -/
def o17x4396 : Panels.Entry := ⟨((155,-170,-110),(-194,-85,-142),(58,170,-181)),4,2,2⟩
/-- Rotation entry 4397 in the three-prime certificates modulo 17. -/
def o17x4397 : Panels.Entry := ⟨((-133,106,-190),(-70,190,155),(206,133,-70)),3,1,16⟩
/-- Rotation entry 4398 in the three-prime certificates modulo 17. -/
def o17x4398 : Panels.Entry := ⟨((5,190,-170),(-230,-70,-85),(-110,155,170)),4,0,4⟩
/-- Rotation entry 4399 in the three-prime certificates modulo 17. -/
def o17x4399 : Panels.Entry := ⟨((197,154,-50),(146,-203,-50),(-70,10,-245)),4,4,5⟩
/-- Rotation entry 4400 in the three-prime certificates modulo 17. -/
def o17x4400 : Panels.Entry := ⟨((139,-70,-202),(190,-70,155),(-98,-235,14)),4,3,7⟩
/-- Rotation entry 4401 in the three-prime certificates modulo 17. -/
def o17x4401 : Panels.Entry := ⟨((107,-26,-230),(50,250,-5),(-226,43,-110)),4,4,8⟩
/-- Rotation entry 4402 in the three-prime certificates modulo 17. -/
def o17x4402 : Panels.Entry := ⟨((15,180,180),(180,-135,120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 4403 in the three-prime certificates modulo 17. -/
def o17x4403 : Panels.Entry := ⟨((133,-190,-106),(70,155,-190),(206,70,133)),4,2,12⟩
/-- Rotation entry 4404 in the three-prime certificates modulo 17. -/
def o17x4404 : Panels.Entry := ⟨((187,-170,34),(-166,-190,-37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 4405 in the three-prime certificates modulo 17. -/
def o17x4405 : Panels.Entry := ⟨((-5,-230,110),(-50,-107,-226),(250,-26,-43)),2,5,5⟩
/-- Rotation entry 4406 in the three-prime certificates modulo 17. -/
def o17x4406 : Panels.Entry := ⟨((245,50,-50),(10,154,203),(70,-197,146)),2,6,6⟩
/-- Rotation entry 4407 in the three-prime certificates modulo 17. -/
def o17x4407 : Panels.Entry := ⟨((37,-34,250),(-190,-170,5),(166,-187,-50)),3,1,3⟩
/-- Rotation entry 4408 in the three-prime certificates modulo 17. -/
def o17x4408 : Panels.Entry := ⟨((91,-10,238),(-230,-70,85),(62,-245,-34)),3,2,4⟩
/-- Rotation entry 4409 in the three-prime certificates modulo 17. -/
def o17x4409 : Panels.Entry := ⟨((245,34,62),(-10,238,-91),(-70,85,230)),3,5,3⟩
/-- Rotation entry 4410 in the three-prime certificates modulo 17. -/
def o17x4410 : Panels.Entry := ⟨((139,-190,98),(-202,-155,-14),(70,-70,-235)),4,3,13⟩
/-- Rotation entry 4411 in the three-prime certificates modulo 17. -/
def o17x4411 : Panels.Entry := ⟨((245,-70,-10),(-70,-235,-70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 4412 in the three-prime certificates modulo 17. -/
def o17x4412 : Panels.Entry := ⟨((5,50,250),(-250,50,-5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 4413 in the three-prime certificates modulo 17. -/
def o17x4413 : Panels.Entry := ⟨((-63,-120,216),(-120,-180,-135),(216,-135,-12)),0,2,10⟩
/-- Rotation entry 4414 in the three-prime certificates modulo 17. -/
def o17x4414 : Panels.Entry := ⟨((231,-108,0),(108,231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 4415 in the three-prime certificates modulo 17. -/
def o17x4415 : Panels.Entry := ⟨((187,34,-170),(-50,250,-5),(166,37,190)),1,4,5⟩
/-- Rotation entry 4416 in the three-prime certificates modulo 17. -/
def o17x4416 : Panels.Entry := ⟨((181,142,110),(-58,194,-155),(-170,85,170)),2,4,13⟩
/-- Rotation entry 4417 in the three-prime certificates modulo 17. -/
def o17x4417 : Panels.Entry := ⟨((5,-170,190),(-226,85,82),(-118,-170,-149)),4,2,3⟩
/-- Rotation entry 4418 in the three-prime certificates modulo 17. -/
def o17x4418 : Panels.Entry := ⟨((85,170,170),(-194,155,-58),(142,110,-181)),4,3,15⟩
/-- Rotation entry 4419 in the three-prime certificates modulo 17. -/
def o17x4419 : Panels.Entry := ⟨((187,110,134),(34,170,-187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 4420 in the three-prime certificates modulo 17. -/
def o17x4420 : Panels.Entry := ⟨((-85,82,226),(-170,-190,5),(170,-149,118)),4,5,18⟩
/-- Rotation entry 4421 in the three-prime certificates modulo 17. -/
def o17x4421 : Panels.Entry := ⟨((-85,-230,70),(170,-110,-155),(170,-5,190)),4,0,17⟩
/-- Rotation entry 4422 in the three-prime certificates modulo 17. -/
def o17x4422 : Panels.Entry := ⟨((5,-22,254),(-110,229,22),(-230,-110,-5)),1,5,13⟩
/-- Rotation entry 4423 in the three-prime certificates modulo 17. -/
def o17x4423 : Panels.Entry := ⟨((-187,-34,170),(-34,-238,-85),(170,-85,170)),1,4,0⟩
/-- Rotation entry 4424 in the three-prime certificates modulo 17. -/
def o17x4424 : Panels.Entry := ⟨((-135,-72,204),(120,-225,0),(180,96,153)),0,5,1⟩
/-- Rotation entry 4425 in the three-prime certificates modulo 17. -/
def o17x4425 : Panels.Entry := ⟨((63,-216,120),(-216,12,135),(-120,-135,-180)),0,1,13⟩
/-- Rotation entry 4426 in the three-prime certificates modulo 17. -/
def o17x4426 : Panels.Entry := ⟨((245,-10,70),(-50,154,197),(-50,-203,146)),2,5,11⟩
/-- Rotation entry 4427 in the three-prime certificates modulo 17. -/
def o17x4427 : Panels.Entry := ⟨((85,170,170),(-70,190,-155),(-230,5,110)),4,0,15⟩
/-- Rotation entry 4428 in the three-prime certificates modulo 17. -/
def o17x4428 : Panels.Entry := ⟨((-15,-36,252),(-180,-177,-36),(180,-180,-15)),0,5,14⟩
/-- Rotation entry 4429 in the three-prime certificates modulo 17. -/
def o17x4429 : Panels.Entry := ⟨((133,-70,206),(190,155,-70),(-106,190,133)),4,3,6⟩
/-- Rotation entry 4430 in the three-prime certificates modulo 17. -/
def o17x4430 : Panels.Entry := ⟨((-149,-170,-118),(82,85,-226),(190,-170,5)),2,3,2⟩
/-- Rotation entry 4431 in the three-prime certificates modulo 17. -/
def o17x4431 : Panels.Entry := ⟨((-85,-226,82),(-170,118,149),(-170,-5,-190)),2,5,18⟩
/-- Rotation entry 4432 in the three-prime certificates modulo 17. -/
def o17x4432 : Panels.Entry := ⟨((43,-226,-110),(250,50,-5),(26,-107,230)),3,1,15⟩
/-- Rotation entry 4433 in the three-prime certificates modulo 17. -/
def o17x4433 : Panels.Entry := ⟨((85,-170,-170),(142,181,-110),(194,-58,155)),1,1,13⟩
/-- Rotation entry 4434 in the three-prime certificates modulo 17. -/
def o17x4434 : Panels.Entry := ⟨((149,-190,82),(-118,5,226),(-170,-170,-85)),2,2,8⟩
/-- Rotation entry 4435 in the three-prime certificates modulo 17. -/
def o17x4435 : Panels.Entry := ⟨((187,-34,-170),(-110,170,-155),(134,187,110)),3,1,2⟩
/-- Rotation entry 4436 in the three-prime certificates modulo 17. -/
def o17x4436 : Panels.Entry := ⟨((5,-190,170),(-226,-82,-85),(118,-149,-170)),1,4,1⟩
/-- Rotation entry 4437 in the three-prime certificates modulo 17. -/
def o17x4437 : Panels.Entry := ⟨((-5,-118,226),(190,149,82),(170,-170,-85)),3,5,10⟩
/-- Rotation entry 4438 in the three-prime certificates modulo 17. -/
def o17x4438 : Panels.Entry := ⟨((85,70,-230),(-170,190,-5),(170,155,110)),1,0,18⟩
/-- Rotation entry 4439 in the three-prime certificates modulo 17. -/
def o17x4439 : Panels.Entry := ⟨((85,-230,70),(-170,-5,190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 4440 in the three-prime certificates modulo 17. -/
def o17x4440 : Panels.Entry := ⟨((-85,-170,-170),(170,-170,85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 4441 in the three-prime certificates modulo 17. -/
def o17x4441 : Panels.Entry := ⟨((-245,10,70),(-10,245,-70),(-70,-70,-235)),1,0,12⟩
/-- Rotation entry 4442 in the three-prime certificates modulo 17. -/
def o17x4442 : Panels.Entry := ⟨((-245,10,-70),(-10,245,70),(70,70,-235)),2,0,11⟩
/-- Rotation entry 4443 in the three-prime certificates modulo 17. -/
def o17x4443 : Panels.Entry := ⟨((-15,-180,-180),(36,-180,177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 4444 in the three-prime certificates modulo 17. -/
def o17x4444 : Panels.Entry := ⟨((-135,-180,-120),(216,-120,-63),(-12,-135,216)),0,3,16⟩
/-- Rotation entry 4445 in the three-prime certificates modulo 17. -/
def o17x4445 : Panels.Entry := ⟨((-135,180,-120),(72,-96,-225),(-204,-153,0)),0,4,10⟩
/-- Rotation entry 4446 in the three-prime certificates modulo 17. -/
def o17x4446 : Panels.Entry := ⟨((-135,-216,-12),(180,-120,135),(-120,63,216)),0,6,8⟩
/-- Rotation entry 4447 in the three-prime certificates modulo 17. -/
def o17x4447 : Panels.Entry := ⟨((-15,-36,-252),(180,-180,15),(-180,-177,36)),0,6,13⟩
/-- Rotation entry 4448 in the three-prime certificates modulo 17. -/
def o17x4448 : Panels.Entry := ⟨((-203,154,10),(50,50,245),(-146,-197,70)),1,4,11⟩
/-- Rotation entry 4449 in the three-prime certificates modulo 17. -/
def o17x4449 : Panels.Entry := ⟨((-85,-238,-34),(70,-59,238),(-230,70,85)),1,5,1⟩
/-- Rotation entry 4450 in the three-prime certificates modulo 17. -/
def o17x4450 : Panels.Entry := ⟨((-91,-238,10),(-62,34,245),(-230,85,-70)),2,1,3⟩
/-- Rotation entry 4451 in the three-prime certificates modulo 17. -/
def o17x4451 : Panels.Entry := ⟨((-245,70,-10),(50,146,-203),(-50,-197,-154)),2,6,16⟩
/-- Rotation entry 4452 in the three-prime certificates modulo 17. -/
def o17x4452 : Panels.Entry := ⟨((-203,-154,10),(50,-50,245),(-146,197,70)),3,1,13⟩
/-- Rotation entry 4453 in the three-prime certificates modulo 17. -/
def o17x4453 : Panels.Entry := ⟨((-203,50,-146),(10,245,70),(154,50,-197)),3,3,14⟩
/-- Rotation entry 4454 in the three-prime certificates modulo 17. -/
def o17x4454 : Panels.Entry := ⟨((-203,-10,154),(-50,245,-50),(-146,-70,-197)),3,3,15⟩
/-- Rotation entry 4455 in the three-prime certificates modulo 17. -/
def o17x4455 : Panels.Entry := ⟨((-255,0,0),(0,255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 4456 in the three-prime certificates modulo 17. -/
def o17x4456 : Panels.Entry := ⟨((-187,34,-170),(170,85,-170),(34,-238,-85)),4,1,0⟩
/-- Rotation entry 4457 in the three-prime certificates modulo 17. -/
def o17x4457 : Panels.Entry := ⟨((-155,70,190),(110,230,5),(-170,85,-170)),1,0,14⟩
/-- Rotation entry 4458 in the three-prime certificates modulo 17. -/
def o17x4458 : Panels.Entry := ⟨((-225,72,96),(120,135,180),(0,204,-153)),0,5,13⟩
/-- Rotation entry 4459 in the three-prime certificates modulo 17. -/
def o17x4459 : Panels.Entry := ⟨((-255,0,0),(0,-108,231),(0,231,108)),0,5,18⟩
/-- Rotation entry 4460 in the three-prime certificates modulo 17. -/
def o17x4460 : Panels.Entry := ⟨((-135,204,-72),(180,153,96),(120,0,-225)),0,6,2⟩
/-- Rotation entry 4461 in the three-prime certificates modulo 17. -/
def o17x4461 : Panels.Entry := ⟨((-245,70,10),(-62,-230,91),(34,85,238)),1,3,15⟩
/-- Rotation entry 4462 in the three-prime certificates modulo 17. -/
def o17x4462 : Panels.Entry := ⟨((-235,-70,-70),(14,-202,155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 4463 in the three-prime certificates modulo 17. -/
def o17x4463 : Panels.Entry := ⟨((-107,226,-50),(230,110,5),(26,-43,-250)),1,4,13⟩
/-- Rotation entry 4464 in the three-prime certificates modulo 17. -/
def o17x4464 : Panels.Entry := ⟨((-155,110,-170),(194,142,-85),(58,-181,-170)),3,1,1⟩
/-- Rotation entry 4465 in the three-prime certificates modulo 17. -/
def o17x4465 : Panels.Entry := ⟨((-229,22,110),(110,-5,230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 4466 in the three-prime certificates modulo 17. -/
def o17x4466 : Panels.Entry := ⟨((-37,166,-190),(34,-187,-170),(-250,-50,5)),3,4,15⟩
/-- Rotation entry 4467 in the three-prime certificates modulo 17. -/
def o17x4467 : Panels.Entry := ⟨((5,118,-226),(170,-170,-85),(-190,-149,-82)),3,5,10⟩
/-- Rotation entry 4468 in the three-prime certificates modulo 17. -/
def o17x4468 : Panels.Entry := ⟨((-91,238,10),(-62,-34,245),(-230,-85,-70)),4,4,3⟩
/-- Rotation entry 4469 in the three-prime certificates modulo 17. -/
def o17x4469 : Panels.Entry := ⟨((-155,-70,-190),(-70,-206,133),(-190,133,106)),4,6,11⟩
/-- Rotation entry 4470 in the three-prime certificates modulo 17. -/
def o17x4470 : Panels.Entry := ⟨((-235,-14,-98),(70,-202,-139),(-70,-155,190)),4,6,12⟩
/-- Rotation entry 4471 in the three-prime certificates modulo 17. -/
def o17x4471 : Panels.Entry := ⟨((5,230,-110),(-190,-70,-155),(-170,85,170)),2,0,5⟩
/-- Rotation entry 4472 in the three-prime certificates modulo 17. -/
def o17x4472 : Panels.Entry := ⟨((153,204,0),(96,-72,-225),(-180,135,-120)),0,1,5⟩
/-- Rotation entry 4473 in the three-prime certificates modulo 17. -/
def o17x4473 : Panels.Entry := ⟨((-63,120,216),(120,-180,135),(216,135,-12)),0,2,16⟩
/-- Rotation entry 4474 in the three-prime certificates modulo 17. -/
def o17x4474 : Panels.Entry := ⟨((-135,216,12),(-180,-120,135),(120,63,216)),0,6,5⟩
/-- Rotation entry 4475 in the three-prime certificates modulo 17. -/
def o17x4475 : Panels.Entry := ⟨((91,10,238),(230,-70,-85),(62,245,-34)),1,2,1⟩
/-- Rotation entry 4476 in the three-prime certificates modulo 17. -/
def o17x4476 : Panels.Entry := ⟨((-85,170,170),(-82,-190,149),(226,-5,118)),1,2,13⟩
/-- Rotation entry 4477 in the three-prime certificates modulo 17. -/
def o17x4477 : Panels.Entry := ⟨((155,170,110),(110,-187,134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 4478 in the three-prime certificates modulo 17. -/
def o17x4478 : Panels.Entry := ⟨((187,166,50),(170,-190,-5),(34,37,-250)),2,1,17⟩
/-- Rotation entry 4479 in the three-prime certificates modulo 17. -/
def o17x4479 : Panels.Entry := ⟨((107,50,226),(230,5,-110),(-26,250,-43)),2,2,9⟩
/-- Rotation entry 4480 in the three-prime certificates modulo 17. -/
def o17x4480 : Panels.Entry := ⟨((187,34,170),(166,37,-190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 4481 in the three-prime certificates modulo 17. -/
def o17x4481 : Panels.Entry := ⟨((155,202,14),(190,-139,-98),(-70,70,-235)),3,6,14⟩
/-- Rotation entry 4482 in the three-prime certificates modulo 17. -/
def o17x4482 : Panels.Entry := ⟨((-5,50,250),(230,-107,26),(110,226,-43)),3,6,15⟩
/-- Rotation entry 4483 in the three-prime certificates modulo 17. -/
def o17x4483 : Panels.Entry := ⟨((-37,34,250),(166,-187,50),(190,170,5)),4,1,2⟩
/-- Rotation entry 4484 in the three-prime certificates modulo 17. -/
def o17x4484 : Panels.Entry := ⟨((187,170,-34),(110,-155,-170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 4485 in the three-prime certificates modulo 17. -/
def o17x4485 : Panels.Entry := ⟨((-135,180,120),(-216,-120,-63),(12,-135,216)),0,2,9⟩
/-- Rotation entry 4486 in the three-prime certificates modulo 17. -/
def o17x4486 : Panels.Entry := ⟨((225,-72,96),(120,135,-180),(0,204,153)),0,6,14⟩
/-- Rotation entry 4487 in the three-prime certificates modulo 17. -/
def o17x4487 : Panels.Entry := ⟨((203,154,10),(146,-197,70),(50,-50,-245)),4,1,14⟩
/-- Rotation entry 4488 in the three-prime certificates modulo 17. -/
def o17x4488 : Panels.Entry := ⟨((-91,238,-10),(62,34,245),(230,85,-70)),3,4,2⟩
/-- Rotation entry 4489 in the three-prime certificates modulo 17. -/
def o17x4489 : Panels.Entry := ⟨((-225,0,120),(72,-204,135),(96,153,180)),0,1,3⟩
/-- Rotation entry 4490 in the three-prime certificates modulo 17. -/
def o17x4490 : Panels.Entry := ⟨((-5,110,230),(-170,170,-85),(-190,-155,70)),4,0,6⟩
/-- Rotation entry 4491 in the three-prime certificates modulo 17. -/
def o17x4491 : Panels.Entry := ⟨((-155,190,70),(-170,-170,85),(110,5,230)),1,0,16⟩
/-- Rotation entry 4492 in the three-prime certificates modulo 17. -/
def o17x4492 : Panels.Entry := ⟨((-5,170,-190),(-110,170,155),(230,85,70)),4,0,3⟩
/-- Rotation entry 4493 in the three-prime certificates modulo 17. -/
def o17x4493 : Panels.Entry := ⟨((149,118,170),(190,5,-170),(-82,226,-85)),3,4,1⟩
/-- Rotation entry 4494 in the three-prime certificates modulo 17. -/
def o17x4494 : Panels.Entry := ⟨((85,230,70),(34,-85,238),(238,-70,-59)),3,3,18⟩
/-- Rotation entry 4495 in the three-prime certificates modulo 17. -/
def o17x4495 : Panels.Entry := ⟨((85,194,142),(170,-155,110),(170,58,-181)),3,5,17⟩
/-- Rotation entry 4496 in the three-prime certificates modulo 17. -/
def o17x4496 : Panels.Entry := ⟨((-5,170,-190),(230,85,70),(-110,170,155)),4,0,3⟩
/-- Rotation entry 4497 in the three-prime certificates modulo 17. -/
def o17x4497 : Panels.Entry := ⟨((135,204,-72),(120,0,225),(180,-153,-96)),0,6,3⟩
/-- Rotation entry 4498 in the three-prime certificates modulo 17. -/
def o17x4498 : Panels.Entry := ⟨((-155,170,-110),(-58,-170,-181),(-194,-85,142)),3,3,3⟩
/-- Rotation entry 4499 in the three-prime certificates modulo 17. -/
def o17x4499 : Panels.Entry := ⟨((107,-50,226),(230,-5,-110),(26,250,43)),4,2,15⟩
/-- Rotation entry 4500 in the three-prime certificates modulo 17. -/
def o17x4500 : Panels.Entry := ⟨((5,226,118),(190,-82,149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 4501 in the three-prime certificates modulo 17. -/
def o17x4501 : Panels.Entry := ⟨((5,230,110),(250,-26,43),(50,107,-226)),1,6,6⟩
/-- Rotation entry 4502 in the three-prime certificates modulo 17. -/
def o17x4502 : Panels.Entry := ⟨((-85,82,-226),(-170,-190,-5),(-170,149,118)),3,6,17⟩
/-- Rotation entry 4503 in the three-prime certificates modulo 17. -/
def o17x4503 : Panels.Entry := ⟨((-225,0,-120),(-120,0,225),(0,255,0)),0,0,2⟩
/-- Rotation entry 4504 in the three-prime certificates modulo 17. -/
def o17x4504 : Panels.Entry := ⟨((-235,70,-70),(-98,-190,139),(-14,155,202)),3,3,6⟩
/-- Rotation entry 4505 in the three-prime certificates modulo 17. -/
def o17x4505 : Panels.Entry := ⟨((139,202,-70),(-98,-14,-235),(-190,155,70)),2,1,8⟩
/-- Rotation entry 4506 in the three-prime certificates modulo 17. -/
def o17x4506 : Panels.Entry := ⟨((181,110,142),(58,155,-194),(-170,170,85)),3,3,10⟩
/-- Rotation entry 4507 in the three-prime certificates modulo 17. -/
def o17x4507 : Panels.Entry := ⟨((-5,170,190),(50,187,-166),(-250,34,-37)),3,6,2⟩
/-- Rotation entry 4508 in the three-prime certificates modulo 17. -/
def o17x4508 : Panels.Entry := ⟨((-187,110,-134),(-170,-155,110),(-34,170,187)),2,3,17⟩
/-- Rotation entry 4509 in the three-prime certificates modulo 17. -/
def o17x4509 : Panels.Entry := ⟨((85,170,-170),(-34,-170,-187),(-238,85,-34)),3,2,0⟩
/-- Rotation entry 4510 in the three-prime certificates modulo 17. -/
def o17x4510 : Panels.Entry := ⟨((-135,120,180),(-120,135,-180),(-180,-180,-15)),0,0,11⟩
/-- Rotation entry 4511 in the three-prime certificates modulo 17. -/
def o17x4511 : Panels.Entry := ⟨((5,170,190),(250,34,-37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 4512 in the three-prime certificates modulo 17. -/
def o17x4512 : Panels.Entry := ⟨((-245,62,34),(-70,-230,-85),(10,-91,238)),3,6,1⟩
/-- Rotation entry 4513 in the three-prime certificates modulo 17. -/
def o17x4513 : Panels.Entry := ⟨((225,120,0),(96,-180,153),(72,-135,-204)),0,2,1⟩
/-- Rotation entry 4514 in the three-prime certificates modulo 17. -/
def o17x4514 : Panels.Entry := ⟨((15,180,-180),(36,-180,-177),(-252,-15,-36)),0,2,6⟩
/-- Rotation entry 4515 in the three-prime certificates modulo 17. -/
def o17x4515 : Panels.Entry := ⟨((39,0,-252),(-252,0,-39),(0,255,0)),0,3,3⟩
/-- Rotation entry 4516 in the three-prime certificates modulo 17. -/
def o17x4516 : Panels.Entry := ⟨((153,96,-180),(0,-225,-120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 4517 in the three-prime certificates modulo 17. -/
def o17x4517 : Panels.Entry := ⟨((43,110,-226),(-250,-5,-50),(-26,230,107)),4,2,14⟩
/-- Rotation entry 4518 in the three-prime certificates modulo 17. -/
def o17x4518 : Panels.Entry := ⟨((85,-34,-238),(-230,-85,-70),(-70,238,-59)),4,6,3⟩
/-- Rotation entry 4519 in the three-prime certificates modulo 17. -/
def o17x4519 : Panels.Entry := ⟨((85,230,-70),(34,-85,-238),(-238,70,-59)),4,2,17⟩
/-- Rotation entry 4520 in the three-prime certificates modulo 17. -/
def o17x4520 : Panels.Entry := ⟨((5,50,-250),(-50,-245,-50),(-250,50,5)),1,0,9⟩
/-- Rotation entry 4521 in the three-prime certificates modulo 17. -/
def o17x4521 : Panels.Entry := ⟨((5,170,-190),(230,-85,-70),(-110,-170,-155)),1,0,2⟩
/-- Rotation entry 4522 in the three-prime certificates modulo 17. -/
def o17x4522 : Panels.Entry := ⟨((107,-50,-226),(-26,-250,43),(-230,5,-110)),3,3,16⟩
/-- Rotation entry 4523 in the three-prime certificates modulo 17. -/
def o17x4523 : Panels.Entry := ⟨((-197,70,-146),(-154,-10,203),(50,245,50)),1,2,9⟩
/-- Rotation entry 4524 in the three-prime certificates modulo 17. -/
def o17x4524 : Panels.Entry := ⟨((-85,170,170),(226,118,-5),(-82,149,-190)),1,1,10⟩
/-- Rotation entry 4525 in the three-prime certificates modulo 17. -/
def o17x4525 : Panels.Entry := ⟨((-155,58,-194),(-170,-170,85),(-110,181,142)),1,6,7⟩
/-- Rotation entry 4526 in the three-prime certificates modulo 17. -/
def o17x4526 : Panels.Entry := ⟨((85,34,-238),(-170,-170,-85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 4527 in the three-prime certificates modulo 17. -/
def o17x4527 : Panels.Entry := ⟨((85,238,-34),(170,-34,187),(170,-85,-170)),2,6,0⟩
/-- Rotation entry 4528 in the three-prime certificates modulo 17. -/
def o17x4528 : Panels.Entry := ⟨((-85,170,-170),(-82,-190,-149),(-226,5,118)),2,3,14⟩
/-- Rotation entry 4529 in the three-prime certificates modulo 17. -/
def o17x4529 : Panels.Entry := ⟨((5,226,-118),(170,85,170),(190,-82,-149)),3,6,12⟩
/-- Rotation entry 4530 in the three-prime certificates modulo 17. -/
def o17x4530 : Panels.Entry := ⟨((85,238,34),(-70,-10,245),(230,-91,62)),1,5,8⟩
/-- Rotation entry 4531 in the three-prime certificates modulo 17. -/
def o17x4531 : Panels.Entry := ⟨((-5,190,-170),(250,37,34),(50,-166,-187)),1,6,1⟩
/-- Rotation entry 4532 in the three-prime certificates modulo 17. -/
def o17x4532 : Panels.Entry := ⟨((-245,-10,-70),(-50,203,146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 4533 in the three-prime certificates modulo 17. -/
def o17x4533 : Panels.Entry := ⟨((-245,-50,-50),(70,-197,-146),(10,154,-203)),1,5,5⟩
/-- Rotation entry 4534 in the three-prime certificates modulo 17. -/
def o17x4534 : Panels.Entry := ⟨((-133,190,-106),(70,155,190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 4535 in the three-prime certificates modulo 17. -/
def o17x4535 : Panels.Entry := ⟨((-187,170,-34),(-110,-155,-170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 4536 in the three-prime certificates modulo 17. -/
def o17x4536 : Panels.Entry := ⟨((5,-50,-250),(-190,166,-37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 4537 in the three-prime certificates modulo 17. -/
def o17x4537 : Panels.Entry := ⟨((-235,98,-14),(-70,-190,-155),(-70,-139,202)),2,6,9⟩
/-- Rotation entry 4538 in the three-prime certificates modulo 17. -/
def o17x4538 : Panels.Entry := ⟨((85,170,170),(194,58,-155),(-142,181,-110)),4,4,12⟩
/-- Rotation entry 4539 in the three-prime certificates modulo 17. -/
def o17x4539 : Panels.Entry := ⟨((85,142,194),(170,-181,58),(-170,-110,155)),2,6,18⟩
/-- Rotation entry 4540 in the three-prime certificates modulo 17. -/
def o17x4540 : Panels.Entry := ⟨((-155,-70,190),(190,-133,106),(70,206,133)),3,5,12⟩
/-- Rotation entry 4541 in the three-prime certificates modulo 17. -/
def o17x4541 : Panels.Entry := ⟨((-245,-10,70),(50,-203,146),(50,154,197)),3,5,14⟩
/-- Rotation entry 4542 in the three-prime certificates modulo 17. -/
def o17x4542 : Panels.Entry := ⟨((-225,120,0),(0,0,-255),(-120,-225,0)),0,0,4⟩
/-- Rotation entry 4543 in the three-prime certificates modulo 17. -/
def o17x4543 : Panels.Entry := ⟨((-235,-70,70),(70,-245,-10),(70,10,245)),2,0,7⟩
/-- Rotation entry 4544 in the three-prime certificates modulo 17. -/
def o17x4544 : Panels.Entry := ⟨((-245,-70,-10),(62,-230,91),(-34,85,238)),4,2,10⟩
/-- Rotation entry 4545 in the three-prime certificates modulo 17. -/
def o17x4545 : Panels.Entry := ⟨((-155,110,170),(58,-181,170),(194,142,85)),4,1,1⟩
/-- Rotation entry 4546 in the three-prime certificates modulo 17. -/
def o17x4546 : Panels.Entry := ⟨((-153,204,0),(180,135,-120),(-96,-72,-225)),0,4,8⟩
/-- Rotation entry 4547 in the three-prime certificates modulo 17. -/
def o17x4547 : Panels.Entry := ⟨((-133,106,190),(-206,-133,-70),(70,-190,155)),4,1,15⟩
/-- Rotation entry 4548 in the three-prime certificates modulo 17. -/
def o17x4548 : Panels.Entry := ⟨((85,34,238),(170,170,-85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 4549 in the three-prime certificates modulo 17. -/
def o17x4549 : Panels.Entry := ⟨((-149,82,190),(170,-85,170),(-118,-226,5)),1,4,6⟩
/-- Rotation entry 4550 in the three-prime certificates modulo 17. -/
def o17x4550 : Panels.Entry := ⟨((-155,-190,-70),(110,-5,-230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 4551 in the three-prime certificates modulo 17. -/
def o17x4551 : Panels.Entry := ⟨((187,-134,-110),(170,110,155),(-34,-187,170)),1,1,17⟩
/-- Rotation entry 4552 in the three-prime certificates modulo 17. -/
def o17x4552 : Panels.Entry := ⟨((5,-250,50),(-230,-26,-107),(110,-43,-226)),1,6,11⟩
/-- Rotation entry 4553 in the three-prime certificates modulo 17. -/
def o17x4553 : Panels.Entry := ⟨((-107,-230,26),(-226,110,43),(-50,-5,-250)),2,3,6⟩
/-- Rotation entry 4554 in the three-prime certificates modulo 17. -/
def o17x4554 : Panels.Entry := ⟨((-85,-238,34),(-230,70,-85),(70,-59,-238)),2,6,1⟩
/-- Rotation entry 4555 in the three-prime certificates modulo 17. -/
def o17x4555 : Panels.Entry := ⟨((5,-250,-50),(-170,34,-187),(190,37,-166)),2,6,12⟩
/-- Rotation entry 4556 in the three-prime certificates modulo 17. -/
def o17x4556 : Panels.Entry := ⟨((-85,-230,-70),(34,62,-245),(238,-91,10)),3,1,18⟩
/-- Rotation entry 4557 in the three-prime certificates modulo 17. -/
def o17x4557 : Panels.Entry := ⟨((-85,-170,170),(-82,190,149),(226,5,118)),3,2,11⟩
/-- Rotation entry 4558 in the three-prime certificates modulo 17. -/
def o17x4558 : Panels.Entry := ⟨((155,-170,110),(110,187,134),(170,34,-187)),3,6,3⟩
/-- Rotation entry 4559 in the three-prime certificates modulo 17. -/
def o17x4559 : Panels.Entry := ⟨((-153,0,204),(-180,-120,-135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 4560 in the three-prime certificates modulo 17. -/
def o17x4560 : Panels.Entry := ⟨((-135,-120,180),(72,-225,-96),(204,0,153)),0,3,13⟩
/-- Rotation entry 4561 in the three-prime certificates modulo 17. -/
def o17x4561 : Panels.Entry := ⟨((-37,-250,-34),(-190,5,170),(-166,50,-187)),1,3,4⟩
/-- Rotation entry 4562 in the three-prime certificates modulo 17. -/
def o17x4562 : Panels.Entry := ⟨((-91,-62,230),(-238,34,-85),(-10,-245,-70)),3,4,14⟩
/-- Rotation entry 4563 in the three-prime certificates modulo 17. -/
def o17x4563 : Panels.Entry := ⟨((-85,-170,170),(-34,187,170),(-238,34,-85)),3,4,0⟩
/-- Rotation entry 4564 in the three-prime certificates modulo 17. -/
def o17x4564 : Panels.Entry := ⟨((-135,-180,120),(-204,153,0),(-72,-96,-225)),0,1,15⟩
/-- Rotation entry 4565 in the three-prime certificates modulo 17. -/
def o17x4565 : Panels.Entry := ⟨((-155,-170,-110),(-58,170,-181),(194,-85,-142)),1,3,3⟩
/-- Rotation entry 4566 in the three-prime certificates modulo 17. -/
def o17x4566 : Panels.Entry := ⟨((-85,-70,230),(-238,59,-70),(-34,-238,-85)),1,4,18⟩
/-- Rotation entry 4567 in the three-prime certificates modulo 17. -/
def o17x4567 : Panels.Entry := ⟨((-155,-170,110),(-190,170,-5),(-70,-85,-230)),2,0,2⟩
/-- Rotation entry 4568 in the three-prime certificates modulo 17. -/
def o17x4568 : Panels.Entry := ⟨((135,-120,180),(-204,0,153),(-72,-225,-96)),0,2,12⟩
/-- Rotation entry 4569 in the three-prime certificates modulo 17. -/
def o17x4569 : Panels.Entry := ⟨((255,0,0),(0,39,252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 4570 in the three-prime certificates modulo 17. -/
def o17x4570 : Panels.Entry := ⟨((155,-70,-190),(190,133,106),(70,-206,133)),1,6,14⟩
/-- Rotation entry 4571 in the three-prime certificates modulo 17. -/
def o17x4571 : Panels.Entry := ⟨((-85,-226,-82),(-170,118,-149),(170,5,-190)),1,6,17⟩
/-- Rotation entry 4572 in the three-prime certificates modulo 17. -/
def o17x4572 : Panels.Entry := ⟨((155,-190,70),(70,133,206),(-190,-106,133)),2,6,15⟩
/-- Rotation entry 4573 in the three-prime certificates modulo 17. -/
def o17x4573 : Panels.Entry := ⟨((37,-250,34),(166,50,187),(-190,-5,170)),3,3,1⟩
/-- Rotation entry 4574 in the three-prime certificates modulo 17. -/
def o17x4574 : Panels.Entry := ⟨((-5,-170,-190),(230,-85,70),(-110,-170,155)),2,0,3⟩
/-- Rotation entry 4575 in the three-prime certificates modulo 17. -/
def o17x4575 : Panels.Entry := ⟨((-225,-120,0),(-72,135,-204),(96,-180,-153)),0,3,1⟩
/-- Rotation entry 4576 in the three-prime certificates modulo 17. -/
def o17x4576 : Panels.Entry := ⟨((-203,-50,-146),(154,-50,-197),(10,-245,70)),1,3,12⟩
/-- Rotation entry 4577 in the three-prime certificates modulo 17. -/
def o17x4577 : Panels.Entry := ⟨((-155,-194,58),(-110,142,181),(-170,85,-170)),1,5,6⟩
/-- Rotation entry 4578 in the three-prime certificates modulo 17. -/
def o17x4578 : Panels.Entry := ⟨((-5,-250,-50),(170,34,-187),(190,-37,166)),3,6,13⟩
/-- Rotation entry 4579 in the three-prime certificates modulo 17. -/
def o17x4579 : Panels.Entry := ⟨((-153,-204,0),(0,0,255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 4580 in the three-prime certificates modulo 17. -/
def o17x4580 : Panels.Entry := ⟨((5,-110,230),(190,155,70),(-170,170,85)),3,0,5⟩
/-- Rotation entry 4581 in the three-prime certificates modulo 17. -/
def o17x4581 : Panels.Entry := ⟨((139,-202,-70),(-98,14,-235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 4582 in the three-prime certificates modulo 17. -/
def o17x4582 : Panels.Entry := ⟨((-5,-22,254),(-230,110,5),(-110,-229,-22)),4,5,12⟩
/-- Rotation entry 4583 in the three-prime certificates modulo 17. -/
def o17x4583 : Panels.Entry := ⟨((-245,-50,50),(10,-203,-154),(70,-146,197)),2,5,6⟩
/-- Rotation entry 4584 in the three-prime certificates modulo 17. -/
def o17x4584 : Panels.Entry := ⟨((-5,-170,190),(250,34,37),(-50,187,166)),1,5,2⟩
/-- Rotation entry 4585 in the three-prime certificates modulo 17. -/
def o17x4585 : Panels.Entry := ⟨((-187,-110,-134),(-170,155,110),(-34,-170,187)),4,3,18⟩
/-- Rotation entry 4586 in the three-prime certificates modulo 17. -/
def o17x4586 : Panels.Entry := ⟨((15,-180,-180),(36,180,-177),(-252,15,-36)),0,2,8⟩
/-- Rotation entry 4587 in the three-prime certificates modulo 17. -/
def o17x4587 : Panels.Entry := ⟨((-133,-106,-190),(70,190,-155),(206,-133,-70)),1,4,10⟩
/-- Rotation entry 4588 in the three-prime certificates modulo 17. -/
def o17x4588 : Panels.Entry := ⟨((-5,-254,22),(-110,22,229),(-230,-5,-110)),1,6,10⟩
/-- Rotation entry 4589 in the three-prime certificates modulo 17. -/
def o17x4589 : Panels.Entry := ⟨((43,-110,-226),(-250,5,-50),(-26,-230,107)),2,2,12⟩
/-- Rotation entry 4590 in the three-prime certificates modulo 17. -/
def o17x4590 : Panels.Entry := ⟨((85,34,-238),(-230,85,-70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 4591 in the three-prime certificates modulo 17. -/
def o17x4591 : Panels.Entry := ⟨((-85,-142,-194),(170,110,-155),(170,-181,58)),2,6,18⟩
/-- Rotation entry 4592 in the three-prime certificates modulo 17. -/
def o17x4592 : Panels.Entry := ⟨((43,-250,-26),(-226,-50,107),(-110,5,-230)),3,2,10⟩
/-- Rotation entry 4593 in the three-prime certificates modulo 17. -/
def o17x4593 : Panels.Entry := ⟨((85,-230,-70),(34,85,-238),(-238,-70,-59)),2,2,18⟩
/-- Rotation entry 4594 in the three-prime certificates modulo 17. -/
def o17x4594 : Panels.Entry := ⟨((85,-230,-70),(170,5,190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 4595 in the three-prime certificates modulo 17. -/
def o17x4595 : Panels.Entry := ⟨((-5,110,-230),(254,22,5),(22,-229,-110)),3,1,5⟩
/-- Rotation entry 4596 in the three-prime certificates modulo 17. -/
def o17x4596 : Panels.Entry := ⟨((155,-194,-58),(-110,-142,181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 4597 in the three-prime certificates modulo 17. -/
def o17x4597 : Panels.Entry := ⟨((155,110,-170),(194,-142,85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 4598 in the three-prime certificates modulo 17. -/
def o17x4598 : Panels.Entry := ⟨((-197,-70,-146),(-154,10,203),(50,-245,50)),3,2,15⟩
/-- Rotation entry 4599 in the three-prime certificates modulo 17. -/
def o17x4599 : Panels.Entry := ⟨((-153,0,-204),(204,0,-153),(0,-255,0)),0,2,0⟩
/-- Rotation entry 4600 in the three-prime certificates modulo 17. -/
def o17x4600 : Panels.Entry := ⟨((-187,-34,-170),(110,170,-155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 4601 in the three-prime certificates modulo 17. -/
def o17x4601 : Panels.Entry := ⟨((-153,-180,-96),(-204,135,72),(0,120,-225)),0,3,17⟩
/-- Rotation entry 4602 in the three-prime certificates modulo 17. -/
def o17x4602 : Panels.Entry := ⟨((-85,-70,-230),(238,-59,-70),(-34,-238,85)),2,4,17⟩
/-- Rotation entry 4603 in the three-prime certificates modulo 17. -/
def o17x4603 : Panels.Entry := ⟨((-5,-254,-22),(110,-22,229),(-230,-5,110)),2,5,9⟩
/-- Rotation entry 4604 in the three-prime certificates modulo 17. -/
def o17x4604 : Panels.Entry := ⟨((43,-250,26),(226,50,107),(-110,5,230)),4,3,9⟩
/-- Rotation entry 4605 in the three-prime certificates modulo 17. -/
def o17x4605 : Panels.Entry := ⟨((-229,-110,22),(-22,-5,-254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 4606 in the three-prime certificates modulo 17. -/
def o17x4606 : Panels.Entry := ⟨((-85,-170,-170),(82,149,-190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 4607 in the three-prime certificates modulo 17. -/
def o17x4607 : Panels.Entry := ⟨((37,-166,-190),(250,50,5),(34,-187,170)),4,4,16⟩
/-- Rotation entry 4608 in the three-prime certificates modulo 17. -/
def o17x4608 : Panels.Entry := ⟨((-245,-50,-50),(-70,146,197),(-10,203,-154)),1,6,5⟩
/-- Rotation entry 4609 in the three-prime certificates modulo 17. -/
def o17x4609 : Panels.Entry := ⟨((-245,10,-70),(-50,-203,146),(50,-154,-197)),2,5,11⟩
/-- Rotation entry 4610 in the three-prime certificates modulo 17. -/
def o17x4610 : Panels.Entry := ⟨((-133,-190,-106),(70,-155,190),(-206,70,133)),1,3,13⟩
/-- Rotation entry 4611 in the three-prime certificates modulo 17. -/
def o17x4611 : Panels.Entry := ⟨((-245,50,-50),(70,197,-146),(10,-154,-203)),3,6,7⟩
/-- Rotation entry 4612 in the three-prime certificates modulo 17. -/
def o17x4612 : Panels.Entry := ⟨((-197,50,-154),(70,245,-10),(146,-50,-203)),4,3,5⟩
/-- Rotation entry 4613 in the three-prime certificates modulo 17. -/
def o17x4613 : Panels.Entry := ⟨((-135,-72,-204),(-180,-96,153),(-120,225,0)),0,6,1⟩
/-- Rotation entry 4614 in the three-prime certificates modulo 17. -/
def o17x4614 : Panels.Entry := ⟨((-5,118,-226),(190,-149,-82),(-170,-170,-85)),2,5,15⟩
/-- Rotation entry 4615 in the three-prime certificates modulo 17. -/
def o17x4615 : Panels.Entry := ⟨((-181,-170,-58),(142,-85,-194),(110,-170,155)),3,2,2⟩
/-- Rotation entry 4616 in the three-prime certificates modulo 17. -/
def o17x4616 : Panels.Entry := ⟨((-85,-170,170),(142,110,181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 4617 in the three-prime certificates modulo 17. -/
def o17x4617 : Panels.Entry := ⟨((-187,-50,166),(-170,5,-190),(34,-250,-37)),4,3,17⟩
/-- Rotation entry 4618 in the three-prime certificates modulo 17. -/
def o17x4618 : Panels.Entry := ⟨((-85,34,238),(-230,62,-91),(-70,-245,10)),4,6,5⟩
/-- Rotation entry 4619 in the three-prime certificates modulo 17. -/
def o17x4619 : Panels.Entry := ⟨((15,-36,252),(180,180,15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 4620 in the three-prime certificates modulo 17. -/
def o17x4620 : Panels.Entry := ⟨((-225,-72,96),(0,-204,-153),(120,-135,180)),0,6,11⟩
/-- Rotation entry 4621 in the three-prime certificates modulo 17. -/
def o17x4621 : Panels.Entry := ⟨((-255,0,0),(0,-108,-231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 4622 in the three-prime certificates modulo 17. -/
def o17x4622 : Panels.Entry := ⟨((85,-142,194),(170,181,58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 4623 in the three-prime certificates modulo 17. -/
def o17x4623 : Panels.Entry := ⟨((5,-50,250),(230,-107,-26),(110,226,43)),4,5,16⟩
/-- Rotation entry 4624 in the three-prime certificates modulo 17. -/
def o17x4624 : Panels.Entry := ⟨((245,-34,62),(10,238,91),(-70,-85,230)),1,6,3⟩
/-- Rotation entry 4625 in the three-prime certificates modulo 17. -/
def o17x4625 : Panels.Entry := ⟨((-155,-110,170),(190,-5,170),(-70,230,85)),2,0,4⟩
/-- Rotation entry 4626 in the three-prime certificates modulo 17. -/
def o17x4626 : Panels.Entry := ⟨((85,-238,-34),(70,-10,245),(-230,-91,62)),4,5,5⟩
/-- Rotation entry 4627 in the three-prime certificates modulo 17. -/
def o17x4627 : Panels.Entry := ⟨((139,-190,-98),(70,-70,235),(-202,-155,14)),3,2,14⟩
/-- Rotation entry 4628 in the three-prime certificates modulo 17. -/
def o17x4628 : Panels.Entry := ⟨((-187,-110,134),(34,170,187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 4629 in the three-prime certificates modulo 17. -/
def o17x4629 : Panels.Entry := ⟨((-85,-170,170),(230,-110,5),(70,155,190)),3,0,11⟩
/-- Rotation entry 4630 in the three-prime certificates modulo 17. -/
def o17x4630 : Panels.Entry := ⟨((-149,-82,190),(170,85,170),(-118,226,5)),3,1,8⟩
/-- Rotation entry 4631 in the three-prime certificates modulo 17. -/
def o17x4631 : Panels.Entry := ⟨((59,238,70),(-70,85,-230),(-238,34,85)),4,4,2⟩
/-- Rotation entry 4632 in the three-prime certificates modulo 17. -/
def o17x4632 : Panels.Entry := ⟨((-181,110,142),(-170,-170,-85),(-58,155,-194)),2,2,15⟩
/-- Rotation entry 4633 in the three-prime certificates modulo 17. -/
def o17x4633 : Panels.Entry := ⟨((187,170,-34),(134,-110,187),(-110,155,170)),4,2,4⟩
/-- Rotation entry 4634 in the three-prime certificates modulo 17. -/
def o17x4634 : Panels.Entry := ⟨((245,-50,50),(50,250,5),(-50,5,250)),3,0,7⟩
/-- Rotation entry 4635 in the three-prime certificates modulo 17. -/
def o17x4635 : Panels.Entry := ⟨((-149,170,118),(190,170,-5),(82,-85,226)),3,2,3⟩
/-- Rotation entry 4636 in the three-prime certificates modulo 17. -/
def o17x4636 : Panels.Entry := ⟨((135,-12,216),(120,216,-63),(-180,135,120)),0,6,6⟩
/-- Rotation entry 4637 in the three-prime certificates modulo 17. -/
def o17x4637 : Panels.Entry := ⟨((-149,-170,118),(190,-170,-5),(82,85,226)),1,2,3⟩
/-- Rotation entry 4638 in the three-prime certificates modulo 17. -/
def o17x4638 : Panels.Entry := ⟨((-5,190,170),(-50,166,-187),(-250,-37,34)),2,5,1⟩
/-- Rotation entry 4639 in the three-prime certificates modulo 17. -/
def o17x4639 : Panels.Entry := ⟨((187,-170,-34),(134,110,187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 4640 in the three-prime certificates modulo 17. -/
def o17x4640 : Panels.Entry := ⟨((-181,-110,142),(-170,170,-85),(-58,-155,-194)),4,2,9⟩
/-- Rotation entry 4641 in the three-prime certificates modulo 17. -/
def o17x4641 : Panels.Entry := ⟨((-5,-50,250),(110,-226,-43),(230,107,26)),1,5,9⟩
/-- Rotation entry 4642 in the three-prime certificates modulo 17. -/
def o17x4642 : Panels.Entry := ⟨((-155,190,70),(70,133,-206),(190,106,133)),1,5,16⟩
/-- Rotation entry 4643 in the three-prime certificates modulo 17. -/
def o17x4643 : Panels.Entry := ⟨((-149,118,170),(82,226,-85),(-190,5,-170)),2,1,4⟩
/-- Rotation entry 4644 in the three-prime certificates modulo 17. -/
def o17x4644 : Panels.Entry := ⟨((203,-10,154),(50,245,-50),(-146,70,197)),2,2,10⟩
/-- Rotation entry 4645 in the three-prime certificates modulo 17. -/
def o17x4645 : Panels.Entry := ⟨((-135,72,204),(120,225,0),(-180,96,-153)),0,6,4⟩
/-- Rotation entry 4646 in the three-prime certificates modulo 17. -/
def o17x4646 : Panels.Entry := ⟨((-229,110,-22),(22,-5,-254),(-110,-230,-5)),1,2,14⟩
/-- Rotation entry 4647 in the three-prime certificates modulo 17. -/
def o17x4647 : Panels.Entry := ⟨((-231,-108,0),(108,-231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 4648 in the three-prime certificates modulo 17. -/
def o17x4648 : Panels.Entry := ⟨((-133,70,206),(-106,190,-133),(-190,-155,-70)),3,2,5⟩
/-- Rotation entry 4649 in the three-prime certificates modulo 17. -/
def o17x4649 : Panels.Entry := ⟨((-149,-190,82),(170,-170,-85),(118,5,226)),3,3,5⟩
/-- Rotation entry 4650 in the three-prime certificates modulo 17. -/
def o17x4650 : Panels.Entry := ⟨((-155,-190,70),(70,-133,-206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 4651 in the three-prime certificates modulo 17. -/
def o17x4651 : Panels.Entry := ⟨((-5,-22,254),(-230,110,5),(110,229,22)),4,5,12⟩
/-- Rotation entry 4652 in the three-prime certificates modulo 17. -/
def o17x4652 : Panels.Entry := ⟨((-197,-70,146),(-50,245,50),(-154,10,-203)),4,3,16⟩
/-- Rotation entry 4653 in the three-prime certificates modulo 17. -/
def o17x4653 : Panels.Entry := ⟨((85,-142,-194),(-170,-181,58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 4654 in the three-prime certificates modulo 17. -/
def o17x4654 : Panels.Entry := ⟨((-39,0,-252),(0,-255,0),(-252,0,39)),0,2,2⟩
/-- Rotation entry 4655 in the three-prime certificates modulo 17. -/
def o17x4655 : Panels.Entry := ⟨((-139,190,-98),(-70,70,235),(-202,-155,-14)),4,3,13⟩
/-- Rotation entry 4656 in the three-prime certificates modulo 17. -/
def o17x4656 : Panels.Entry := ⟨((-5,-190,-170),(-118,-149,170),(-226,82,-85)),3,1,4⟩
/-- Rotation entry 4657 in the three-prime certificates modulo 17. -/
def o17x4657 : Panels.Entry := ⟨((-5,-118,-226),(190,149,-82),(-170,170,-85)),4,6,9⟩
/-- Rotation entry 4658 in the three-prime certificates modulo 17. -/
def o17x4658 : Panels.Entry := ⟨((-37,190,-166),(250,5,-50),(-34,-170,-187)),3,2,13⟩
/-- Rotation entry 4659 in the three-prime certificates modulo 17. -/
def o17x4659 : Panels.Entry := ⟨((-43,-26,-250),(-226,-107,50),(-110,230,-5)),3,4,12⟩
/-- Rotation entry 4660 in the three-prime certificates modulo 17. -/
def o17x4660 : Panels.Entry := ⟨((197,-146,-70),(-154,-203,-10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 4661 in the three-prime certificates modulo 17. -/
def o17x4661 : Panels.Entry := ⟨((-139,-190,-98),(-70,-70,235),(-202,155,-14)),2,3,11⟩
/-- Rotation entry 4662 in the three-prime certificates modulo 17. -/
def o17x4662 : Panels.Entry := ⟨((15,-36,-252),(-180,-180,15),(-180,177,-36)),0,6,12⟩
/-- Rotation entry 4663 in the three-prime certificates modulo 17. -/
def o17x4663 : Panels.Entry := ⟨((-85,-34,-238),(-70,-238,59),(-230,85,70)),1,6,2⟩
/-- Rotation entry 4664 in the three-prime certificates modulo 17. -/
def o17x4664 : Panels.Entry := ⟨((-5,-110,-230),(254,-22,5),(-22,-229,110)),1,4,7⟩
/-- Rotation entry 4665 in the three-prime certificates modulo 17. -/
def o17x4665 : Panels.Entry := ⟨((153,204,0),(-204,153,0),(0,0,-255)),0,1,0⟩
/-- Rotation entry 4666 in the three-prime certificates modulo 17. -/
def o17x4666 : Panels.Entry := ⟨((187,170,34),(-170,170,85),(-34,85,-238)),3,3,0⟩
/-- Rotation entry 4667 in the three-prime certificates modulo 17. -/
def o17x4667 : Panels.Entry := ⟨((155,-190,70),(-110,-5,230),(170,170,85)),2,0,15⟩
/-- Rotation entry 4668 in the three-prime certificates modulo 17. -/
def o17x4668 : Panels.Entry := ⟨((155,70,190),(-170,-85,170),(-110,230,5)),4,0,11⟩
/-- Rotation entry 4669 in the three-prime certificates modulo 17. -/
def o17x4669 : Panels.Entry := ⟨((255,0,0),(0,-231,-108),(0,-108,231)),0,5,18⟩
/-- Rotation entry 4670 in the three-prime certificates modulo 17. -/
def o17x4670 : Panels.Entry := ⟨((135,72,204),(-180,-96,153),(-120,225,0)),0,6,1⟩
/-- Rotation entry 4671 in the three-prime certificates modulo 17. -/
def o17x4671 : Panels.Entry := ⟨((37,190,166),(-34,170,-187),(250,-5,-50)),1,2,11⟩
/-- Rotation entry 4672 in the three-prime certificates modulo 17. -/
def o17x4672 : Panels.Entry := ⟨((229,-110,22),(-110,-230,-5),(-22,5,254)),1,2,14⟩
/-- Rotation entry 4673 in the three-prime certificates modulo 17. -/
def o17x4673 : Panels.Entry := ⟨((203,-10,-154),(-50,-245,-50),(146,-70,197)),1,3,9⟩
/-- Rotation entry 4674 in the three-prime certificates modulo 17. -/
def o17x4674 : Panels.Entry := ⟨((85,238,34),(-230,91,-62),(-70,-10,245)),1,5,8⟩
/-- Rotation entry 4675 in the three-prime certificates modulo 17. -/
def o17x4675 : Panels.Entry := ⟨((-5,226,118),(-170,85,-170),(190,82,-149)),1,5,14⟩
/-- Rotation entry 4676 in the three-prime certificates modulo 17. -/
def o17x4676 : Panels.Entry := ⟨((245,-70,-10),(-50,-146,-203),(-50,-197,154)),1,5,15⟩
/-- Rotation entry 4677 in the three-prime certificates modulo 17. -/
def o17x4677 : Panels.Entry := ⟨((235,70,-70),(-14,-155,-202),(98,-190,139)),2,2,7⟩
/-- Rotation entry 4678 in the three-prime certificates modulo 17. -/
def o17x4678 : Panels.Entry := ⟨((107,50,226),(-230,-5,110),(-26,250,-43)),2,2,9⟩
/-- Rotation entry 4679 in the three-prime certificates modulo 17. -/
def o17x4679 : Panels.Entry := ⟨((245,-10,70),(62,-91,-230),(-34,-238,85)),2,4,11⟩
/-- Rotation entry 4680 in the three-prime certificates modulo 17. -/
def o17x4680 : Panels.Entry := ⟨((203,146,-50),(-154,197,-50),(-10,-70,-245)),2,4,16⟩
/-- Rotation entry 4681 in the three-prime certificates modulo 17. -/
def o17x4681 : Panels.Entry := ⟨((155,190,-70),(70,-133,-206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 4682 in the three-prime certificates modulo 17. -/
def o17x4682 : Panels.Entry := ⟨((235,98,-14),(-70,139,-202),(70,-190,-155)),3,6,16⟩
/-- Rotation entry 4683 in the three-prime certificates modulo 17. -/
def o17x4683 : Panels.Entry := ⟨((149,-170,118),(-82,85,226),(190,170,5)),4,3,2⟩
/-- Rotation entry 4684 in the three-prime certificates modulo 17. -/
def o17x4684 : Panels.Entry := ⟨((85,170,170),(-226,-5,118),(-82,190,-149)),4,3,12⟩
/-- Rotation entry 4685 in the three-prime certificates modulo 17. -/
def o17x4685 : Panels.Entry := ⟨((245,34,-62),(-70,85,-230),(10,-238,-91)),4,6,2⟩
/-- Rotation entry 4686 in the three-prime certificates modulo 17. -/
def o17x4686 : Panels.Entry := ⟨((-85,238,34),(170,85,-170),(170,34,187)),4,5,0⟩
/-- Rotation entry 4687 in the three-prime certificates modulo 17. -/
def o17x4687 : Panels.Entry := ⟨((225,120,0),(120,-225,0),(0,0,255)),0,0,1⟩
/-- Rotation entry 4688 in the three-prime certificates modulo 17. -/
def o17x4688 : Panels.Entry := ⟨((-5,250,50),(50,50,-245),(250,-5,50)),2,0,12⟩
/-- Rotation entry 4689 in the three-prime certificates modulo 17. -/
def o17x4689 : Panels.Entry := ⟨((-153,180,96),(0,120,-225),(204,135,72)),0,2,17⟩
/-- Rotation entry 4690 in the three-prime certificates modulo 17. -/
def o17x4690 : Panels.Entry := ⟨((135,204,-72),(180,-153,-96),(120,0,225)),0,6,3⟩
/-- Rotation entry 4691 in the three-prime certificates modulo 17. -/
def o17x4691 : Panels.Entry := ⟨((15,252,-36),(-180,-15,-180),(180,-36,-177)),0,6,9⟩
/-- Rotation entry 4692 in the three-prime certificates modulo 17. -/
def o17x4692 : Panels.Entry := ⟨((37,250,-34),(166,-50,-187),(190,-5,170)),2,2,4⟩
/-- Rotation entry 4693 in the three-prime certificates modulo 17. -/
def o17x4693 : Panels.Entry := ⟨((59,-70,238),(-70,230,85),(238,85,-34)),2,3,4⟩
/-- Rotation entry 4694 in the three-prime certificates modulo 17. -/
def o17x4694 : Panels.Entry := ⟨((85,-170,170),(-226,5,118),(82,190,149)),2,3,14⟩
/-- Rotation entry 4695 in the three-prime certificates modulo 17. -/
def o17x4695 : Panels.Entry := ⟨((133,206,-70),(-190,70,-155),(106,-133,-190)),4,4,7⟩
/-- Rotation entry 4696 in the three-prime certificates modulo 17. -/
def o17x4696 : Panels.Entry := ⟨((187,134,110),(170,-110,-155),(34,-187,170)),4,4,17⟩
/-- Rotation entry 4697 in the three-prime certificates modulo 17. -/
def o17x4697 : Panels.Entry := ⟨((255,0,0),(0,0,255),(0,255,0)),0,0,0⟩
/-- Rotation entry 4698 in the three-prime certificates modulo 17. -/
def o17x4698 : Panels.Entry := ⟨((153,0,-204),(0,-255,0),(204,0,153)),0,3,0⟩
/-- Rotation entry 4699 in the three-prime certificates modulo 17. -/
def o17x4699 : Panels.Entry := ⟨((235,-70,-70),(-70,10,-245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 4700 in the three-prime certificates modulo 17. -/
def o17x4700 : Panels.Entry := ⟨((85,226,82),(170,5,-190),(170,-118,149)),1,6,17⟩
/-- Rotation entry 4701 in the three-prime certificates modulo 17. -/
def o17x4701 : Panels.Entry := ⟨((155,194,58),(170,-85,-170),(110,-142,181)),2,6,5⟩
/-- Rotation entry 4702 in the three-prime certificates modulo 17. -/
def o17x4702 : Panels.Entry := ⟨((135,120,180),(-72,225,-96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 4703 in the three-prime certificates modulo 17. -/
def o17x4703 : Panels.Entry := ⟨((203,-154,-10),(50,50,245),(146,197,-70)),1,4,11⟩
/-- Rotation entry 4704 in the three-prime certificates modulo 17. -/
def o17x4704 : Panels.Entry := ⟨((-85,34,238),(-170,-187,-34),(-170,170,-85)),4,6,0⟩
/-- Rotation entry 4705 in the three-prime certificates modulo 17. -/
def o17x4705 : Panels.Entry := ⟨((-85,170,170),(-230,-110,-5),(-70,155,-190)),1,0,13⟩
/-- Rotation entry 4706 in the three-prime certificates modulo 17. -/
def o17x4706 : Panels.Entry := ⟨((155,110,170),(58,181,-170),(194,-142,-85)),1,4,4⟩
/-- Rotation entry 4707 in the three-prime certificates modulo 17. -/
def o17x4707 : Panels.Entry := ⟨((-5,50,250),(50,-245,50),(-250,-50,5)),3,0,15⟩
/-- Rotation entry 4708 in the three-prime certificates modulo 17. -/
def o17x4708 : Panels.Entry := ⟨((153,0,204),(-180,120,135),(96,225,-72)),0,2,7⟩
/-- Rotation entry 4709 in the three-prime certificates modulo 17. -/
def o17x4709 : Panels.Entry := ⟨((187,-110,-134),(-170,-155,-110),(34,-170,187)),1,2,18⟩
/-- Rotation entry 4710 in the three-prime certificates modulo 17. -/
def o17x4710 : Panels.Entry := ⟨((203,146,50),(-10,-70,245),(-154,197,50)),1,4,15⟩
/-- Rotation entry 4711 in the three-prime certificates modulo 17. -/
def o17x4711 : Panels.Entry := ⟨((133,106,-190),(-70,-190,-155),(206,-133,70)),2,4,9⟩
/-- Rotation entry 4712 in the three-prime certificates modulo 17. -/
def o17x4712 : Panels.Entry := ⟨((197,154,50),(-70,10,245),(-146,203,-50)),3,4,6⟩
/-- Rotation entry 4713 in the three-prime certificates modulo 17. -/
def o17x4713 : Panels.Entry := ⟨((197,-146,-70),(50,-50,245),(154,203,10)),3,4,13⟩
/-- Rotation entry 4714 in the three-prime certificates modulo 17. -/
def o17x4714 : Panels.Entry := ⟨((255,0,0),(0,231,-108),(0,-108,-231)),0,6,17⟩
/-- Rotation entry 4715 in the three-prime certificates modulo 17. -/
def o17x4715 : Panels.Entry := ⟨((85,170,-170),(-170,-85,-170),(170,-170,-85)),3,0,0⟩
/-- Rotation entry 4716 in the three-prime certificates modulo 17. -/
def o17x4716 : Panels.Entry := ⟨((15,180,-180),(-36,-177,-180),(252,-36,-15)),0,4,6⟩
/-- Rotation entry 4717 in the three-prime certificates modulo 17. -/
def o17x4717 : Panels.Entry := ⟨((85,-170,-170),(34,-170,187),(238,85,34)),1,2,0⟩
/-- Rotation entry 4718 in the three-prime certificates modulo 17. -/
def o17x4718 : Panels.Entry := ⟨((135,120,-180),(-216,63,-120),(12,-216,-135)),0,4,13⟩
/-- Rotation entry 4719 in the three-prime certificates modulo 17. -/
def o17x4719 : Panels.Entry := ⟨((155,-70,190),(170,-85,-170),(-110,-230,5)),2,0,13⟩
/-- Rotation entry 4720 in the three-prime certificates modulo 17. -/
def o17x4720 : Panels.Entry := ⟨((-5,110,230),(190,155,-70),(170,-170,85)),4,0,6⟩
/-- Rotation entry 4721 in the three-prime certificates modulo 17. -/
def o17x4721 : Panels.Entry := ⟨((187,170,-34),(-110,155,170),(-134,110,-187)),4,2,4⟩
/-- Rotation entry 4722 in the three-prime certificates modulo 17. -/
def o17x4722 : Panels.Entry := ⟨((-5,-190,170),(-250,37,34),(50,166,187)),4,6,4⟩
/-- Rotation entry 4723 in the three-prime certificates modulo 17. -/
def o17x4723 : Panels.Entry := ⟨((135,-204,72),(-120,0,225),(180,153,96)),0,6,2⟩
/-- Rotation entry 4724 in the three-prime certificates modulo 17. -/
def o17x4724 : Panels.Entry := ⟨((155,-194,58),(-170,-85,170),(110,142,181)),4,5,7⟩
/-- Rotation entry 4725 in the three-prime certificates modulo 17. -/
def o17x4725 : Panels.Entry := ⟨((235,14,98),(70,155,-190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 4726 in the three-prime certificates modulo 17. -/
def o17x4726 : Panels.Entry := ⟨((135,-12,216),(180,-135,-120),(-120,-216,63)),0,6,6⟩
/-- Rotation entry 4727 in the three-prime certificates modulo 17. -/
def o17x4727 : Panels.Entry := ⟨((-135,-120,180),(-180,180,-15),(120,135,180)),0,0,13⟩
/-- Rotation entry 4728 in the three-prime certificates modulo 17. -/
def o17x4728 : Panels.Entry := ⟨((139,98,190),(202,14,-155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 4729 in the three-prime certificates modulo 17. -/
def o17x4729 : Panels.Entry := ⟨((225,0,120),(0,255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 4730 in the three-prime certificates modulo 17. -/
def o17x4730 : Panels.Entry := ⟨((245,-10,-70),(50,-154,197),(50,203,146)),1,6,12⟩
/-- Rotation entry 4731 in the three-prime certificates modulo 17. -/
def o17x4731 : Panels.Entry := ⟨((5,110,-230),(-170,-170,-85),(190,-155,-70)),2,0,8⟩
/-- Rotation entry 4732 in the three-prime certificates modulo 17. -/
def o17x4732 : Panels.Entry := ⟨((245,-70,10),(10,70,245),(70,235,-70)),2,0,16⟩
/-- Rotation entry 4733 in the three-prime certificates modulo 17. -/
def o17x4733 : Panels.Entry := ⟨((245,70,10),(10,-70,245),(-70,235,70)),4,0,10⟩
/-- Rotation entry 4734 in the three-prime certificates modulo 17. -/
def o17x4734 : Panels.Entry := ⟨((135,12,-216),(-180,-135,-120),(120,-216,63)),0,6,7⟩
/-- Rotation entry 4735 in the three-prime certificates modulo 17. -/
def o17x4735 : Panels.Entry := ⟨((85,230,-70),(-238,70,-59),(34,-85,-238)),4,2,17⟩
/-- Rotation entry 4736 in the three-prime certificates modulo 17. -/
def o17x4736 : Panels.Entry := ⟨((245,10,70),(-50,203,146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 4737 in the three-prime certificates modulo 17. -/
def o17x4737 : Panels.Entry := ⟨((187,-170,34),(-34,-85,-238),(-170,-170,85)),1,3,0⟩
/-- Rotation entry 4738 in the three-prime certificates modulo 17. -/
def o17x4738 : Panels.Entry := ⟨((225,-96,-72),(0,153,-204),(-120,-180,-135)),0,6,10⟩
/-- Rotation entry 4739 in the three-prime certificates modulo 17. -/
def o17x4739 : Panels.Entry := ⟨((-5,-170,190),(-50,187,166),(250,34,37)),1,5,2⟩
/-- Rotation entry 4740 in the three-prime certificates modulo 17. -/
def o17x4740 : Panels.Entry := ⟨((235,-98,-14),(70,190,-155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 4741 in the three-prime certificates modulo 17. -/
def o17x4741 : Panels.Entry := ⟨((155,-190,-70),(-190,-106,-133),(-70,-133,206)),1,5,16⟩
/-- Rotation entry 4742 in the three-prime certificates modulo 17. -/
def o17x4742 : Panels.Entry := ⟨((5,-190,170),(-50,166,187),(250,37,34)),1,6,1⟩
/-- Rotation entry 4743 in the three-prime certificates modulo 17. -/
def o17x4743 : Panels.Entry := ⟨((229,22,110),(-22,254,-5),(110,5,-230)),2,1,15⟩
/-- Rotation entry 4744 in the three-prime certificates modulo 17. -/
def o17x4744 : Panels.Entry := ⟨((139,-98,-190),(-70,-235,70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 4745 in the three-prime certificates modulo 17. -/
def o17x4745 : Panels.Entry := ⟨((181,-110,-142),(-170,-170,-85),(58,-155,194)),2,2,15⟩
/-- Rotation entry 4746 in the three-prime certificates modulo 17. -/
def o17x4746 : Panels.Entry := ⟨((245,-50,-50),(-10,154,-203),(-70,-197,-146)),4,5,8⟩
/-- Rotation entry 4747 in the three-prime certificates modulo 17. -/
def o17x4747 : Panels.Entry := ⟨((235,98,14),(-70,190,-155),(-70,139,202)),4,5,15⟩
/-- Rotation entry 4748 in the three-prime certificates modulo 17. -/
def o17x4748 : Panels.Entry := ⟨((187,-170,-34),(34,85,-238),(-170,-170,-85)),2,2,0⟩
/-- Rotation entry 4749 in the three-prime certificates modulo 17. -/
def o17x4749 : Panels.Entry := ⟨((63,-216,120),(-120,-135,-180),(-216,12,135)),0,1,13⟩
/-- Rotation entry 4750 in the three-prime certificates modulo 17. -/
def o17x4750 : Panels.Entry := ⟨((-39,0,252),(0,255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 4751 in the three-prime certificates modulo 17. -/
def o17x4751 : Panels.Entry := ⟨((225,-120,0),(-72,-135,-204),(-96,-180,153)),0,3,4⟩
/-- Rotation entry 4752 in the three-prime certificates modulo 17. -/
def o17x4752 : Panels.Entry := ⟨((43,110,226),(-26,230,-107),(250,5,-50)),3,3,13⟩
/-- Rotation entry 4753 in the three-prime certificates modulo 17. -/
def o17x4753 : Panels.Entry := ⟨((85,230,70),(-34,85,-238),(238,-70,-59)),3,3,18⟩
/-- Rotation entry 4754 in the three-prime certificates modulo 17. -/
def o17x4754 : Panels.Entry := ⟨((85,-70,230),(-238,-59,70),(-34,238,85)),4,1,18⟩
/-- Rotation entry 4755 in the three-prime certificates modulo 17. -/
def o17x4755 : Panels.Entry := ⟨((5,-170,190),(50,187,166),(250,-34,-37)),4,5,3⟩
/-- Rotation entry 4756 in the three-prime certificates modulo 17. -/
def o17x4756 : Panels.Entry := ⟨((-85,170,170),(34,187,-170),(238,34,85)),1,1,0⟩
/-- Rotation entry 4757 in the three-prime certificates modulo 17. -/
def o17x4757 : Panels.Entry := ⟨((-85,-238,34),(-170,85,170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 4758 in the three-prime certificates modulo 17. -/
def o17x4758 : Panels.Entry := ⟨((-15,-180,180),(-180,-120,-135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 4759 in the three-prime certificates modulo 17. -/
def o17x4759 : Panels.Entry := ⟨((-85,-170,170),(70,155,190),(230,-110,5)),3,0,11⟩
/-- Rotation entry 4760 in the three-prime certificates modulo 17. -/
def o17x4760 : Panels.Entry := ⟨((135,-204,-72),(-120,0,-225),(-180,-153,96)),0,5,3⟩
/-- Rotation entry 4761 in the three-prime certificates modulo 17. -/
def o17x4761 : Panels.Entry := ⟨((85,-170,170),(82,-149,-190),(-226,-118,-5)),2,1,9⟩
/-- Rotation entry 4762 in the three-prime certificates modulo 17. -/
def o17x4762 : Panels.Entry := ⟨((245,-50,50),(-10,154,203),(70,197,-146)),3,6,7⟩
/-- Rotation entry 4763 in the three-prime certificates modulo 17. -/
def o17x4763 : Panels.Entry := ⟨((149,-118,-170),(-190,5,-170),(-82,-226,85)),2,1,4⟩
/-- Rotation entry 4764 in the three-prime certificates modulo 17. -/
def o17x4764 : Panels.Entry := ⟨((85,-170,170),(170,170,85),(170,-85,-170)),2,0,0⟩
/-- Rotation entry 4765 in the three-prime certificates modulo 17. -/
def o17x4765 : Panels.Entry := ⟨((85,-170,-170),(-230,-5,-110),(-70,-190,155)),1,0,10⟩
/-- Rotation entry 4766 in the three-prime certificates modulo 17. -/
def o17x4766 : Panels.Entry := ⟨((135,-180,-120),(-72,96,-225),(-204,-153,0)),0,4,9⟩
/-- Rotation entry 4767 in the three-prime certificates modulo 17. -/
def o17x4767 : Panels.Entry := ⟨((-15,-252,-36),(-180,-15,180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 4768 in the three-prime certificates modulo 17. -/
def o17x4768 : Panels.Entry := ⟨((85,-170,-170),(-142,-181,110),(194,-58,155)),1,1,13⟩
/-- Rotation entry 4769 in the three-prime certificates modulo 17. -/
def o17x4769 : Panels.Entry := ⟨((245,-34,62),(70,85,-230),(-10,-238,-91)),1,6,3⟩
/-- Rotation entry 4770 in the three-prime certificates modulo 17. -/
def o17x4770 : Panels.Entry := ⟨((-59,-70,238),(70,230,85),(238,-85,34)),3,2,1⟩
/-- Rotation entry 4771 in the three-prime certificates modulo 17. -/
def o17x4771 : Panels.Entry := ⟨((155,-170,110),(-58,-170,-181),(-194,-85,142)),3,3,3⟩
/-- Rotation entry 4772 in the three-prime certificates modulo 17. -/
def o17x4772 : Panels.Entry := ⟨((229,-22,-110),(22,254,-5),(-110,5,-230)),3,4,10⟩
/-- Rotation entry 4773 in the three-prime certificates modulo 17. -/
def o17x4773 : Panels.Entry := ⟨((155,-194,-58),(110,142,-181),(-170,-85,-170)),3,6,8⟩
/-- Rotation entry 4774 in the three-prime certificates modulo 17. -/
def o17x4774 : Panels.Entry := ⟨((155,-70,-190),(-70,206,-133),(-190,-133,-106)),1,6,14⟩
/-- Rotation entry 4775 in the three-prime certificates modulo 17. -/
def o17x4775 : Panels.Entry := ⟨((225,-96,72),(-120,-180,135),(0,153,204)),0,5,9⟩
/-- Rotation entry 4776 in the three-prime certificates modulo 17. -/
def o17x4776 : Panels.Entry := ⟨((85,82,226),(-170,190,-5),(170,149,-118)),1,5,18⟩
/-- Rotation entry 4777 in the three-prime certificates modulo 17. -/
def o17x4777 : Panels.Entry := ⟨((85,170,170),(82,149,-190),(226,-118,5)),4,4,15⟩
/-- Rotation entry 4778 in the three-prime certificates modulo 17. -/
def o17x4778 : Panels.Entry := ⟨((-5,-230,-110),(-190,-70,155),(170,-85,170)),1,0,6⟩
/-- Rotation entry 4779 in the three-prime certificates modulo 17. -/
def o17x4779 : Panels.Entry := ⟨((187,34,170),(110,170,-155),(134,-187,-110)),2,4,3⟩
/-- Rotation entry 4780 in the three-prime certificates modulo 17. -/
def o17x4780 : Panels.Entry := ⟨((85,-142,-194),(-170,110,-155),(170,181,-58)),3,6,18⟩
/-- Rotation entry 4781 in the three-prime certificates modulo 17. -/
def o17x4781 : Panels.Entry := ⟨((-5,226,118),(-190,-82,149),(170,-85,170)),1,5,14⟩
/-- Rotation entry 4782 in the three-prime certificates modulo 17. -/
def o17x4782 : Panels.Entry := ⟨((187,-34,170),(-50,-250,5),(-166,37,190)),4,1,8⟩
/-- Rotation entry 4783 in the three-prime certificates modulo 17. -/
def o17x4783 : Panels.Entry := ⟨((-135,-216,-12),(-120,63,216),(180,-120,135)),0,6,8⟩
/-- Rotation entry 4784 in the three-prime certificates modulo 17. -/
def o17x4784 : Panels.Entry := ⟨((37,-250,34),(-166,-50,-187),(-190,-5,170)),3,3,1⟩
/-- Rotation entry 4785 in the three-prime certificates modulo 17. -/
def o17x4785 : Panels.Entry := ⟨((-187,-34,170),(170,-85,170),(-34,-238,-85)),1,4,0⟩
/-- Rotation entry 4786 in the three-prime certificates modulo 17. -/
def o17x4786 : Panels.Entry := ⟨((-225,120,0),(0,0,-255),(120,225,0)),0,0,4⟩
/-- Rotation entry 4787 in the three-prime certificates modulo 17. -/
def o17x4787 : Panels.Entry := ⟨((-255,0,0),(0,-120,-225),(0,225,-120)),0,0,18⟩
/-- Rotation entry 4788 in the three-prime certificates modulo 17. -/
def o17x4788 : Panels.Entry := ⟨((-235,-70,-70),(70,10,-245),(-70,245,-10)),1,0,8⟩
/-- Rotation entry 4789 in the three-prime certificates modulo 17. -/
def o17x4789 : Panels.Entry := ⟨((-245,10,70),(10,-245,70),(-70,-70,-235)),1,0,12⟩
/-- Rotation entry 4790 in the three-prime certificates modulo 17. -/
def o17x4790 : Panels.Entry := ⟨((-245,-50,50),(50,-250,-5),(-50,-5,-250)),2,0,6⟩
/-- Rotation entry 4791 in the three-prime certificates modulo 17. -/
def o17x4791 : Panels.Entry := ⟨((-245,-70,10),(70,-235,70),(10,-70,-245)),3,0,9⟩
/-- Rotation entry 4792 in the three-prime certificates modulo 17. -/
def o17x4792 : Panels.Entry := ⟨((-153,204,0),(96,72,-225),(180,135,120)),0,4,7⟩
/-- Rotation entry 4793 in the three-prime certificates modulo 17. -/
def o17x4793 : Panels.Entry := ⟨((-59,238,70),(238,34,85),(-70,-85,230)),1,1,3⟩
/-- Rotation entry 4794 in the three-prime certificates modulo 17. -/
def o17x4794 : Panels.Entry := ⟨((-5,250,-50),(190,37,166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 4795 in the three-prime certificates modulo 17. -/
def o17x4795 : Panels.Entry := ⟨((-197,154,50),(146,203,-50),(70,10,245)),2,1,7⟩
/-- Rotation entry 4796 in the three-prime certificates modulo 17. -/
def o17x4796 : Panels.Entry := ⟨((-149,82,-190),(118,226,5),(-170,85,170)),2,4,5⟩
/-- Rotation entry 4797 in the three-prime certificates modulo 17. -/
def o17x4797 : Panels.Entry := ⟨((-85,-34,238),(70,-245,-10),(-230,-62,-91)),2,5,7⟩
/-- Rotation entry 4798 in the three-prime certificates modulo 17. -/
def o17x4798 : Panels.Entry := ⟨((-43,250,26),(110,-5,230),(-226,-50,107)),3,2,10⟩
/-- Rotation entry 4799 in the three-prime certificates modulo 17. -/
def o17x4799 : Panels.Entry := ⟨((-139,190,98),(202,155,-14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 4800 in the three-prime certificates modulo 17. -/
def o17x4800 : Panels.Entry := ⟨((-91,-62,230),(-10,-245,-70),(-238,34,-85)),3,4,14⟩
/-- Rotation entry 4801 in the three-prime certificates modulo 17. -/
def o17x4801 : Panels.Entry := ⟨((5,250,-50),(170,34,187),(-190,37,166)),4,5,14⟩
/-- Rotation entry 4802 in the three-prime certificates modulo 17. -/
def o17x4802 : Panels.Entry := ⟨((-85,34,238),(230,-62,91),(70,245,-10)),4,6,5⟩
/-- Rotation entry 4803 in the three-prime certificates modulo 17. -/
def o17x4803 : Panels.Entry := ⟨((85,170,170),(170,-170,85),(-170,-85,170)),4,0,0⟩
/-- Rotation entry 4804 in the three-prime certificates modulo 17. -/
def o17x4804 : Panels.Entry := ⟨((-135,120,180),(120,-135,180),(-180,-180,-15)),0,0,11⟩
/-- Rotation entry 4805 in the three-prime certificates modulo 17. -/
def o17x4805 : Panels.Entry := ⟨((-135,120,-180),(180,180,-15),(-120,135,180)),0,0,12⟩
/-- Rotation entry 4806 in the three-prime certificates modulo 17. -/
def o17x4806 : Panels.Entry := ⟨((135,180,120),(120,-180,135),(-180,15,180)),0,0,16⟩
/-- Rotation entry 4807 in the three-prime certificates modulo 17. -/
def o17x4807 : Panels.Entry := ⟨((-235,-70,70),(-70,-10,-245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 4808 in the three-prime certificates modulo 17. -/
def o17x4808 : Panels.Entry := ⟨((5,50,250),(250,-50,5),(-50,-245,50)),2,0,10⟩
/-- Rotation entry 4809 in the three-prime certificates modulo 17. -/
def o17x4809 : Panels.Entry := ⟨((-5,170,190),(230,85,-70),(110,-170,155)),3,0,2⟩
/-- Rotation entry 4810 in the three-prime certificates modulo 17. -/
def o17x4810 : Panels.Entry := ⟨((-155,170,-110),(70,-85,-230),(190,170,-5)),3,0,3⟩
/-- Rotation entry 4811 in the three-prime certificates modulo 17. -/
def o17x4811 : Panels.Entry := ⟨((-245,-10,70),(-70,70,-235),(10,245,70)),3,0,14⟩
/-- Rotation entry 4812 in the three-prime certificates modulo 17. -/
def o17x4812 : Panels.Entry := ⟨((91,10,238),(-62,-245,34),(-230,70,85)),1,2,1⟩
/-- Rotation entry 4813 in the three-prime certificates modulo 17. -/
def o17x4813 : Panels.Entry := ⟨((-181,170,-58),(110,170,155),(-142,-85,194)),1,2,2⟩
/-- Rotation entry 4814 in the three-prime certificates modulo 17. -/
def o17x4814 : Panels.Entry := ⟨((-197,70,-146),(154,10,-203),(50,245,50)),1,2,9⟩
/-- Rotation entry 4815 in the three-prime certificates modulo 17. -/
def o17x4815 : Panels.Entry := ⟨((-5,-50,250),(110,-226,-43),(-230,-107,-26)),1,5,9⟩
/-- Rotation entry 4816 in the three-prime certificates modulo 17. -/
def o17x4816 : Panels.Entry := ⟨((85,34,238),(-70,-238,59),(-230,85,70)),1,6,2⟩
/-- Rotation entry 4817 in the three-prime certificates modulo 17. -/
def o17x4817 : Panels.Entry := ⟨((-155,110,-170),(194,142,-85),(-58,181,170)),3,1,1⟩
/-- Rotation entry 4818 in the three-prime certificates modulo 17. -/
def o17x4818 : Panels.Entry := ⟨((-85,-170,170),(-238,34,-85),(-34,187,170)),3,4,0⟩
/-- Rotation entry 4819 in the three-prime certificates modulo 17. -/
def o17x4819 : Panels.Entry := ⟨((-85,170,-170),(34,187,170),(-238,-34,85)),2,1,0⟩
/-- Rotation entry 4820 in the three-prime certificates modulo 17. -/
def o17x4820 : Panels.Entry := ⟨((-15,180,180),(-36,177,-180),(252,36,-15)),0,1,8⟩
/-- Rotation entry 4821 in the three-prime certificates modulo 17. -/
def o17x4821 : Panels.Entry := ⟨((-255,0,0),(0,-153,204),(0,-204,-153)),0,6,0⟩
/-- Rotation entry 4822 in the three-prime certificates modulo 17. -/
def o17x4822 : Panels.Entry := ⟨((-135,180,120),(12,-135,216),(-216,-120,-63)),0,2,9⟩
/-- Rotation entry 4823 in the three-prime certificates modulo 17. -/
def o17x4823 : Panels.Entry := ⟨((-135,180,-120),(-12,135,216),(-216,-120,63)),0,3,10⟩
/-- Rotation entry 4824 in the three-prime certificates modulo 17. -/
def o17x4824 : Panels.Entry := ⟨((-255,0,0),(0,-252,39),(0,-39,-252)),0,5,17⟩
/-- Rotation entry 4825 in the three-prime certificates modulo 17. -/
def o17x4825 : Panels.Entry := ⟨((-187,50,-166),(34,250,37),(-170,-5,190)),1,2,17⟩
/-- Rotation entry 4826 in the three-prime certificates modulo 17. -/
def o17x4826 : Panels.Entry := ⟨((-155,70,190),(14,-235,98),(-202,-70,-139)),1,3,14⟩
/-- Rotation entry 4827 in the three-prime certificates modulo 17. -/
def o17x4827 : Panels.Entry := ⟨((-155,70,-190),(202,70,-139),(-14,235,98)),2,2,13⟩
/-- Rotation entry 4828 in the three-prime certificates modulo 17. -/
def o17x4828 : Panels.Entry := ⟨((-181,170,58),(142,85,194),(-110,-170,155)),2,3,3⟩
/-- Rotation entry 4829 in the three-prime certificates modulo 17. -/
def o17x4829 : Panels.Entry := ⟨((-203,-154,10),(146,-197,-70),(-50,50,-245)),3,1,13⟩
/-- Rotation entry 4830 in the three-prime certificates modulo 17. -/
def o17x4830 : Panels.Entry := ⟨((-5,230,110),(-22,-110,229),(-254,5,-22)),4,2,7⟩
/-- Rotation entry 4831 in the three-prime certificates modulo 17. -/
def o17x4831 : Panels.Entry := ⟨((-63,120,216),(-216,-135,12),(-120,180,-135)),0,2,16⟩
/-- Rotation entry 4832 in the three-prime certificates modulo 17. -/
def o17x4832 : Panels.Entry := ⟨((-135,-180,120),(180,-15,180),(120,-180,-135)),0,0,15⟩
/-- Rotation entry 4833 in the three-prime certificates modulo 17. -/
def o17x4833 : Panels.Entry := ⟨((-153,-204,0),(180,-135,120),(96,-72,-225)),0,1,5⟩
/-- Rotation entry 4834 in the three-prime certificates modulo 17. -/
def o17x4834 : Panels.Entry := ⟨((-231,0,-108),(0,255,0),(108,0,-231)),0,2,3⟩
/-- Rotation entry 4835 in the three-prime certificates modulo 17. -/
def o17x4835 : Panels.Entry := ⟨((-153,0,-204),(-96,225,72),(-180,-120,135)),0,2,5⟩
/-- Rotation entry 4836 in the three-prime certificates modulo 17. -/
def o17x4836 : Panels.Entry := ⟨((-133,106,-190),(-70,190,155),(-206,-133,70)),3,1,16⟩
/-- Rotation entry 4837 in the three-prime certificates modulo 17. -/
def o17x4837 : Panels.Entry := ⟨((-91,-62,-230),(10,245,-70),(-238,34,85)),4,4,13⟩
/-- Rotation entry 4838 in the three-prime certificates modulo 17. -/
def o17x4838 : Panels.Entry := ⟨((-85,-238,-34),(230,-70,-85),(-70,59,-238)),1,5,1⟩
/-- Rotation entry 4839 in the three-prime certificates modulo 17. -/
def o17x4839 : Panels.Entry := ⟨((-197,-70,146),(-50,245,50),(154,-10,203)),4,3,16⟩
/-- Rotation entry 4840 in the three-prime certificates modulo 17. -/
def o17x4840 : Panels.Entry := ⟨((-155,-170,-110),(170,-34,-187),(-110,187,-134)),1,5,3⟩
/-- Rotation entry 4841 in the three-prime certificates modulo 17. -/
def o17x4841 : Panels.Entry := ⟨((-225,0,-120),(-72,204,135),(-96,-153,180)),0,1,2⟩
/-- Rotation entry 4842 in the three-prime certificates modulo 17. -/
def o17x4842 : Panels.Entry := ⟨((-63,216,-120),(216,-12,-135),(-120,-135,-180)),0,1,13⟩
/-- Rotation entry 4843 in the three-prime certificates modulo 17. -/
def o17x4843 : Panels.Entry := ⟨((-225,0,120),(-96,-153,-180),(-72,204,-135)),0,1,3⟩
/-- Rotation entry 4844 in the three-prime certificates modulo 17. -/
def o17x4844 : Panels.Entry := ⟨((-225,-72,-96),(120,-135,-180),(0,204,-153)),0,5,12⟩
/-- Rotation entry 4845 in the three-prime certificates modulo 17. -/
def o17x4845 : Panels.Entry := ⟨((-85,-34,-238),(170,170,-85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 4846 in the three-prime certificates modulo 17. -/
def o17x4846 : Panels.Entry := ⟨((-85,-170,-170),(238,-85,-34),(34,170,-187)),4,3,0⟩
/-- Rotation entry 4847 in the three-prime certificates modulo 17. -/
def o17x4847 : Panels.Entry := ⟨((-15,-180,-180),(180,120,-135),(-180,135,-120)),0,0,5⟩
/-- Rotation entry 4848 in the three-prime certificates modulo 17. -/
def o17x4848 : Panels.Entry := ⟨((-135,-180,-120),(204,-153,0),(72,96,-225)),0,1,16⟩
/-- Rotation entry 4849 in the three-prime certificates modulo 17. -/
def o17x4849 : Panels.Entry := ⟨((-91,-238,-10),(230,-85,-70),(-62,34,-245)),1,1,2⟩
/-- Rotation entry 4850 in the three-prime certificates modulo 17. -/
def o17x4850 : Panels.Entry := ⟨((-197,-50,154),(70,-245,10),(-146,-50,-203)),1,2,8⟩
/-- Rotation entry 4851 in the three-prime certificates modulo 17. -/
def o17x4851 : Panels.Entry := ⟨((-203,-50,-146),(154,-50,-197),(-10,245,-70)),1,3,12⟩
/-- Rotation entry 4852 in the three-prime certificates modulo 17. -/
def o17x4852 : Panels.Entry := ⟨((-245,70,10),(34,85,238),(-62,-230,91)),1,3,15⟩
/-- Rotation entry 4853 in the three-prime certificates modulo 17. -/
def o17x4853 : Panels.Entry := ⟨((-187,-34,-170),(166,37,-190),(-50,250,5)),2,4,6⟩
/-- Rotation entry 4854 in the three-prime certificates modulo 17. -/
def o17x4854 : Panels.Entry := ⟨((5,-170,-190),(118,170,-149),(-226,85,-82)),3,3,2⟩
/-- Rotation entry 4855 in the three-prime certificates modulo 17. -/
def o17x4855 : Panels.Entry := ⟨((-187,-170,-34),(166,-190,37),(50,-5,-250)),3,3,7⟩
/-- Rotation entry 4856 in the three-prime certificates modulo 17. -/
def o17x4856 : Panels.Entry := ⟨((-59,-238,70),(-70,85,230),(-238,34,-85)),3,4,3⟩
/-- Rotation entry 4857 in the three-prime certificates modulo 17. -/
def o17x4857 : Panels.Entry := ⟨((-107,26,-230),(50,250,5),(-226,43,110)),3,4,7⟩
/-- Rotation entry 4858 in the three-prime certificates modulo 17. -/
def o17x4858 : Panels.Entry := ⟨((-139,-98,-190),(202,14,-155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 4859 in the three-prime certificates modulo 17. -/
def o17x4859 : Panels.Entry := ⟨((-85,-194,-142),(170,-155,110),(-170,-58,181)),3,5,17⟩
/-- Rotation entry 4860 in the three-prime certificates modulo 17. -/
def o17x4860 : Panels.Entry := ⟨((-85,-230,70),(238,-91,-10),(-34,-62,-245)),4,1,17⟩
/-- Rotation entry 4861 in the three-prime certificates modulo 17. -/
def o17x4861 : Panels.Entry := ⟨((-85,-170,-170),(194,58,-155),(-142,181,-110)),4,4,12⟩
/-- Rotation entry 4862 in the three-prime certificates modulo 17. -/
def o17x4862 : Panels.Entry := ⟨((-155,-202,14),(190,-139,98),(70,-70,-235)),4,5,13⟩
/-- Rotation entry 4863 in the three-prime certificates modulo 17. -/
def o17x4863 : Panels.Entry := ⟨((-235,-98,-14),(-70,139,202),(70,-190,155)),4,5,15⟩
/-- Rotation entry 4864 in the three-prime certificates modulo 17. -/
def o17x4864 : Panels.Entry := ⟨((-245,50,50),(-10,-203,154),(-70,-146,-197)),4,6,8⟩
/-- Rotation entry 4865 in the three-prime certificates modulo 17. -/
def o17x4865 : Panels.Entry := ⟨((-177,-180,36),(36,15,252),(180,-180,-15)),0,3,14⟩
/-- Rotation entry 4866 in the three-prime certificates modulo 17. -/
def o17x4866 : Panels.Entry := ⟨((-197,154,-50),(146,203,50),(-70,-10,245)),1,1,8⟩
/-- Rotation entry 4867 in the three-prime certificates modulo 17. -/
def o17x4867 : Panels.Entry := ⟨((-187,170,34),(50,5,250),(-166,-190,37)),2,2,6⟩
/-- Rotation entry 4868 in the three-prime certificates modulo 17. -/
def o17x4868 : Panels.Entry := ⟨((-85,-70,-230),(170,-190,-5),(170,155,-110)),2,0,17⟩
/-- Rotation entry 4869 in the three-prime certificates modulo 17. -/
def o17x4869 : Panels.Entry := ⟨((15,-180,-180),(-180,120,-135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 4870 in the three-prime certificates modulo 17. -/
def o17x4870 : Panels.Entry := ⟨((15,-252,-36),(180,36,-177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 4871 in the three-prime certificates modulo 17. -/
def o17x4871 : Panels.Entry := ⟨((85,-70,-230),(-170,155,-110),(-170,-190,-5)),3,0,17⟩
/-- Rotation entry 4872 in the three-prime certificates modulo 17. -/
def o17x4872 : Panels.Entry := ⟨((-63,-120,-216),(216,-135,12),(120,180,-135)),0,3,9⟩
/-- Rotation entry 4873 in the three-prime certificates modulo 17. -/
def o17x4873 : Panels.Entry := ⟨((-245,70,-10),(-34,-85,238),(-62,-230,-91)),2,2,16⟩
/-- Rotation entry 4874 in the three-prime certificates modulo 17. -/
def o17x4874 : Panels.Entry := ⟨((-5,-254,-22),(110,-22,229),(230,5,-110)),2,5,9⟩
/-- Rotation entry 4875 in the three-prime certificates modulo 17. -/
def o17x4875 : Panels.Entry := ⟨((-85,-170,170),(-194,155,58),(-142,-110,-181)),3,2,16⟩
/-- Rotation entry 4876 in the three-prime certificates modulo 17. -/
def o17x4876 : Panels.Entry := ⟨((-133,-206,-70),(-190,70,155),(106,-133,190)),3,4,8⟩
/-- Rotation entry 4877 in the three-prime certificates modulo 17. -/
def o17x4877 : Panels.Entry := ⟨((-235,-14,98),(-70,202,-139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 4878 in the three-prime certificates modulo 17. -/
def o17x4878 : Panels.Entry := ⟨((-245,10,-70),(70,70,-235),(-10,245,70)),2,0,11⟩
/-- Rotation entry 4879 in the three-prime certificates modulo 17. -/
def o17x4879 : Panels.Entry := ⟨((5,-190,-170),(-118,149,-170),(226,82,-85)),2,4,1⟩
/-- Rotation entry 4880 in the three-prime certificates modulo 17. -/
def o17x4880 : Panels.Entry := ⟨((-203,-50,146),(10,-245,-70),(-154,50,-197)),2,2,11⟩
/-- Rotation entry 4881 in the three-prime certificates modulo 17. -/
def o17x4881 : Panels.Entry := ⟨((-245,50,-50),(-50,5,250),(-50,-250,-5)),3,0,7⟩
/-- Rotation entry 4882 in the three-prime certificates modulo 17. -/
def o17x4882 : Panels.Entry := ⟨((63,-216,-120),(120,135,-180),(-216,12,-135)),0,1,14⟩
/-- Rotation entry 4883 in the three-prime certificates modulo 17. -/
def o17x4883 : Panels.Entry := ⟨((-155,-170,-110),(-110,187,-134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 4884 in the three-prime certificates modulo 17. -/
def o17x4884 : Panels.Entry := ⟨((-135,-120,-180),(-180,180,15),(-120,-135,180)),0,0,14⟩
/-- Rotation entry 4885 in the three-prime certificates modulo 17. -/
def o17x4885 : Panels.Entry := ⟨((85,-230,70),(238,70,-59),(-34,-85,-238)),1,3,17⟩
/-- Rotation entry 4886 in the three-prime certificates modulo 17. -/
def o17x4886 : Panels.Entry := ⟨((-15,180,-180),(-36,177,180),(-252,-36,-15)),0,1,7⟩
/-- Rotation entry 4887 in the three-prime certificates modulo 17. -/
def o17x4887 : Panels.Entry := ⟨((-153,96,180),(0,-225,120),(-204,-72,-135)),0,1,18⟩
/-- Rotation entry 4888 in the three-prime certificates modulo 17. -/
def o17x4888 : Panels.Entry := ⟨((-177,180,-36),(180,180,15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 4889 in the three-prime certificates modulo 17. -/
def o17x4889 : Panels.Entry := ⟨((-245,-70,-10),(50,-197,154),(50,-146,-203)),4,5,10⟩
/-- Rotation entry 4890 in the three-prime certificates modulo 17. -/
def o17x4890 : Panels.Entry := ⟨((-85,142,-194),(170,181,58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 4891 in the three-prime certificates modulo 17. -/
def o17x4891 : Panels.Entry := ⟨((135,180,-120),(72,96,225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 4892 in the three-prime certificates modulo 17. -/
def o17x4892 : Panels.Entry := ⟨((-39,252,0),(252,39,0),(0,0,255)),0,4,4⟩
/-- Rotation entry 4893 in the three-prime certificates modulo 17. -/
def o17x4893 : Panels.Entry := ⟨((-5,190,-170),(118,-149,-170),(226,82,85)),1,4,1⟩
/-- Rotation entry 4894 in the three-prime certificates modulo 17. -/
def o17x4894 : Panels.Entry := ⟨((-187,110,-134),(-170,-155,110),(34,-170,-187)),2,3,17⟩
/-- Rotation entry 4895 in the three-prime certificates modulo 17. -/
def o17x4895 : Panels.Entry := ⟨((85,238,34),(-170,34,187),(-170,85,-170)),1,5,0⟩
/-- Rotation entry 4896 in the three-prime certificates modulo 17. -/
def o17x4896 : Panels.Entry := ⟨((155,170,-110),(70,85,230),(-190,170,-5)),2,0,2⟩
/-- Rotation entry 4897 in the three-prime certificates modulo 17. -/
def o17x4897 : Panels.Entry := ⟨((5,170,-190),(118,-170,-149),(226,85,82)),1,3,2⟩
/-- Rotation entry 4898 in the three-prime certificates modulo 17. -/
def o17x4898 : Panels.Entry := ⟨((-187,-50,166),(-170,5,-190),(-34,250,37)),4,3,17⟩
/-- Rotation entry 4899 in the three-prime certificates modulo 17. -/
def o17x4899 : Panels.Entry := ⟨((85,170,-170),(226,-118,-5),(82,149,190)),3,4,16⟩
/-- Rotation entry 4900 in the three-prime certificates modulo 17. -/
def o17x4900 : Panels.Entry := ⟨((-5,170,-190),(-110,170,155),(-230,-85,-70)),4,0,3⟩
/-- Rotation entry 4901 in the three-prime certificates modulo 17. -/
def o17x4901 : Panels.Entry := ⟨((-245,-10,-70),(-70,70,235),(-10,-245,70)),4,0,13⟩
/-- Rotation entry 4902 in the three-prime certificates modulo 17. -/
def o17x4902 : Panels.Entry := ⟨((-231,0,-108),(-108,0,231),(0,-255,0)),0,2,3⟩
/-- Rotation entry 4903 in the three-prime certificates modulo 17. -/
def o17x4903 : Panels.Entry := ⟨((-197,-146,70),(154,-203,10),(-50,-50,-245)),1,1,11⟩
/-- Rotation entry 4904 in the three-prime certificates modulo 17. -/
def o17x4904 : Panels.Entry := ⟨((-85,34,-238),(-70,-245,-10),(230,-62,-91)),3,5,6⟩
/-- Rotation entry 4905 in the three-prime certificates modulo 17. -/
def o17x4905 : Panels.Entry := ⟨((-85,-170,-170),(-70,190,-155),(-230,5,110)),4,0,15⟩
/-- Rotation entry 4906 in the three-prime certificates modulo 17. -/
def o17x4906 : Panels.Entry := ⟨((-5,110,-230),(170,-170,-85),(190,155,70)),3,0,5⟩
/-- Rotation entry 4907 in the three-prime certificates modulo 17. -/
def o17x4907 : Panels.Entry := ⟨((-177,180,36),(36,-15,252),(-180,-180,15)),0,3,12⟩
/-- Rotation entry 4908 in the three-prime certificates modulo 17. -/
def o17x4908 : Panels.Entry := ⟨((-245,-50,-50),(-50,-5,250),(50,-250,5)),1,0,5⟩
/-- Rotation entry 4909 in the three-prime certificates modulo 17. -/
def o17x4909 : Panels.Entry := ⟨((-85,230,70),(170,5,190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 4910 in the three-prime certificates modulo 17. -/
def o17x4910 : Panels.Entry := ⟨((-85,226,-82),(170,118,149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 4911 in the three-prime certificates modulo 17. -/
def o17x4911 : Panels.Entry := ⟨((-139,98,-190),(-70,-235,-70),(202,-14,-155)),1,1,15⟩
/-- Rotation entry 4912 in the three-prime certificates modulo 17. -/
def o17x4912 : Panels.Entry := ⟨((5,-110,-230),(50,226,-107),(-250,43,-26)),4,5,6⟩
/-- Rotation entry 4913 in the three-prime certificates modulo 17. -/
def o17x4913 : Panels.Entry := ⟨((-155,-110,-170),(-70,230,-85),(-190,5,170)),1,0,4⟩
/-- Rotation entry 4914 in the three-prime certificates modulo 17. -/
def o17x4914 : Panels.Entry := ⟨((-225,-120,0),(96,-180,-153),(-72,135,-204)),0,3,1⟩
/-- Rotation entry 4915 in the three-prime certificates modulo 17. -/
def o17x4915 : Panels.Entry := ⟨((-37,-166,190),(-34,-187,-170),(-250,50,-5)),2,1,10⟩
/-- Rotation entry 4916 in the three-prime certificates modulo 17. -/
def o17x4916 : Panels.Entry := ⟨((-197,70,146),(50,245,-50),(154,10,203)),2,3,10⟩
/-- Rotation entry 4917 in the three-prime certificates modulo 17. -/
def o17x4917 : Panels.Entry := ⟨((5,-110,230),(22,-229,-110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 4918 in the three-prime certificates modulo 17. -/
def o17x4918 : Panels.Entry := ⟨((-203,146,-50),(-10,70,245),(-154,-197,50)),3,1,9⟩
/-- Rotation entry 4919 in the three-prime certificates modulo 17. -/
def o17x4919 : Panels.Entry := ⟨((-235,70,-70),(-14,155,202),(-98,-190,139)),3,3,6⟩
/-- Rotation entry 4920 in the three-prime certificates modulo 17. -/
def o17x4920 : Panels.Entry := ⟨((-155,-190,-70),(-170,170,-85),(-110,5,230)),4,0,9⟩
/-- Rotation entry 4921 in the three-prime certificates modulo 17. -/
def o17x4921 : Panels.Entry := ⟨((5,-50,250),(250,50,5),(50,-245,-50)),4,0,16⟩
/-- Rotation entry 4922 in the three-prime certificates modulo 17. -/
def o17x4922 : Panels.Entry := ⟨((15,-180,180),(-36,-180,-177),(-252,15,36)),0,3,7⟩
/-- Rotation entry 4923 in the three-prime certificates modulo 17. -/
def o17x4923 : Panels.Entry := ⟨((-133,-70,206),(106,190,133),(190,-155,70)),1,2,7⟩
/-- Rotation entry 4924 in the three-prime certificates modulo 17. -/
def o17x4924 : Panels.Entry := ⟨((-85,70,230),(-34,238,-85),(238,59,70)),3,1,17⟩
/-- Rotation entry 4925 in the three-prime certificates modulo 17. -/
def o17x4925 : Panels.Entry := ⟨((85,-34,238),(70,-238,-59),(-230,-85,70)),3,5,2⟩
/-- Rotation entry 4926 in the three-prime certificates modulo 17. -/
def o17x4926 : Panels.Entry := ⟨((-235,70,70),(-14,155,-202),(98,190,139)),4,2,5⟩
/-- Rotation entry 4927 in the three-prime certificates modulo 17. -/
def o17x4927 : Panels.Entry := ⟨((-153,-180,-96),(-204,135,72),(0,-120,225)),0,3,17⟩
/-- Rotation entry 4928 in the three-prime certificates modulo 17. -/
def o17x4928 : Panels.Entry := ⟨((-5,-250,-50),(-230,26,-107),(-110,-43,226)),3,5,13⟩
/-- Rotation entry 4929 in the three-prime certificates modulo 17. -/
def o17x4929 : Panels.Entry := ⟨((15,180,180),(252,15,-36),(36,-180,177)),0,3,5⟩
/-- Rotation entry 4930 in the three-prime certificates modulo 17. -/
def o17x4930 : Panels.Entry := ⟨((91,-230,62),(10,70,245),(-238,-85,34)),2,3,16⟩
/-- Rotation entry 4931 in the three-prime certificates modulo 17. -/
def o17x4931 : Panels.Entry := ⟨((-197,50,154),(-146,50,-203),(70,245,10)),3,2,6⟩
/-- Rotation entry 4932 in the three-prime certificates modulo 17. -/
def o17x4932 : Panels.Entry := ⟨((-85,-170,170),(-194,155,58),(142,110,181)),3,2,16⟩
/-- Rotation entry 4933 in the three-prime certificates modulo 17. -/
def o17x4933 : Panels.Entry := ⟨((5,-254,-22),(230,-5,110),(110,22,-229)),3,5,16⟩
/-- Rotation entry 4934 in the three-prime certificates modulo 17. -/
def o17x4934 : Panels.Entry := ⟨((43,-226,110),(26,-107,-230),(-250,-50,-5)),4,1,16⟩
/-- Rotation entry 4935 in the three-prime certificates modulo 17. -/
def o17x4935 : Panels.Entry := ⟨((-133,190,106),(206,70,133),(-70,-155,190)),4,2,12⟩
/-- Rotation entry 4936 in the three-prime certificates modulo 17. -/
def o17x4936 : Panels.Entry := ⟨((-203,-154,-10),(-50,50,245),(146,-197,70)),4,1,14⟩
/-- Rotation entry 4937 in the three-prime certificates modulo 17. -/
def o17x4937 : Panels.Entry := ⟨((-85,-230,-70),(-170,110,-155),(-170,5,190)),3,0,18⟩
/-- Rotation entry 4938 in the three-prime certificates modulo 17. -/
def o17x4938 : Panels.Entry := ⟨((153,-96,180),(0,-225,-120),(-204,-72,135)),0,1,17⟩
/-- Rotation entry 4939 in the three-prime certificates modulo 17. -/
def o17x4939 : Panels.Entry := ⟨((-153,0,204),(-96,225,-72),(180,120,135)),0,3,6⟩
/-- Rotation entry 4940 in the three-prime certificates modulo 17. -/
def o17x4940 : Panels.Entry := ⟨((-91,-238,10),(-230,85,-70),(-62,34,245)),2,1,3⟩
/-- Rotation entry 4941 in the three-prime certificates modulo 17. -/
def o17x4941 : Panels.Entry := ⟨((-43,-226,110),(26,107,230),(250,-50,-5)),1,4,9⟩
/-- Rotation entry 4942 in the three-prime certificates modulo 17. -/
def o17x4942 : Panels.Entry := ⟨((155,-110,170),(190,5,-170),(-70,-230,-85)),3,0,1⟩
/-- Rotation entry 4943 in the three-prime certificates modulo 17. -/
def o17x4943 : Panels.Entry := ⟨((-85,170,170),(-142,110,-181),(194,155,-58)),1,2,10⟩
/-- Rotation entry 4944 in the three-prime certificates modulo 17. -/
def o17x4944 : Panels.Entry := ⟨((5,230,110),(-254,-5,22),(-22,110,-229)),1,3,6⟩
/-- Rotation entry 4945 in the three-prime certificates modulo 17. -/
def o17x4945 : Panels.Entry := ⟨((91,238,-10),(62,-34,-245),(-230,85,-70)),2,1,3⟩
/-- Rotation entry 4946 in the three-prime certificates modulo 17. -/
def o17x4946 : Panels.Entry := ⟨((197,146,70),(154,-203,-10),(-50,-50,245)),2,1,12⟩
/-- Rotation entry 4947 in the three-prime certificates modulo 17. -/
def o17x4947 : Panels.Entry := ⟨((-43,110,226),(-250,5,-50),(26,230,-107)),2,2,12⟩
/-- Rotation entry 4948 in the three-prime certificates modulo 17. -/
def o17x4948 : Panels.Entry := ⟨((181,170,58),(142,-85,-194),(-110,170,-155)),3,2,2⟩
/-- Rotation entry 4949 in the three-prime certificates modulo 17. -/
def o17x4949 : Panels.Entry := ⟨((-139,202,-70),(-190,-155,-70),(98,-14,-235)),3,4,5⟩
/-- Rotation entry 4950 in the three-prime certificates modulo 17. -/
def o17x4950 : Panels.Entry := ⟨((-153,180,-96),(204,135,-72),(0,120,225)),0,3,18⟩
/-- Rotation entry 4951 in the three-prime certificates modulo 17. -/
def o17x4951 : Panels.Entry := ⟨((-43,26,-250),(226,-107,-50),(110,230,5)),1,1,14⟩
/-- Rotation entry 4952 in the three-prime certificates modulo 17. -/
def o17x4952 : Panels.Entry := ⟨((-155,58,-194),(110,-181,-142),(170,170,-85)),1,6,7⟩
/-- Rotation entry 4953 in the three-prime certificates modulo 17. -/
def o17x4953 : Panels.Entry := ⟨((-155,190,-70),(-190,-106,133),(-70,-133,-206)),2,6,15⟩
/-- Rotation entry 4954 in the three-prime certificates modulo 17. -/
def o17x4954 : Panels.Entry := ⟨((59,238,-70),(238,-34,85),(-70,85,230)),3,4,3⟩
/-- Rotation entry 4955 in the three-prime certificates modulo 17. -/
def o17x4955 : Panels.Entry := ⟨((5,250,50),(190,-37,166),(-170,-34,187)),3,6,13⟩
/-- Rotation entry 4956 in the three-prime certificates modulo 17. -/
def o17x4956 : Panels.Entry := ⟨((-85,170,-170),(-230,-110,5),(70,-155,-190)),2,0,14⟩
/-- Rotation entry 4957 in the three-prime certificates modulo 17. -/
def o17x4957 : Panels.Entry := ⟨((153,96,-180),(204,-72,135),(0,225,120)),0,4,17⟩
/-- Rotation entry 4958 in the three-prime certificates modulo 17. -/
def o17x4958 : Panels.Entry := ⟨((-15,252,-36),(180,-15,-180),(180,36,177)),0,6,16⟩
/-- Rotation entry 4959 in the three-prime certificates modulo 17. -/
def o17x4959 : Panels.Entry := ⟨((155,170,110),(-194,85,142),(-58,170,-181)),1,3,3⟩
/-- Rotation entry 4960 in the three-prime certificates modulo 17. -/
def o17x4960 : Panels.Entry := ⟨((85,238,-34),(70,-59,-238),(230,-70,85)),2,6,1⟩
/-- Rotation entry 4961 in the three-prime certificates modulo 17. -/
def o17x4961 : Panels.Entry := ⟨((-5,190,170),(-230,70,-85),(110,155,-170)),2,0,1⟩
/-- Rotation entry 4962 in the three-prime certificates modulo 17. -/
def o17x4962 : Panels.Entry := ⟨((-85,170,-170),(-142,110,181),(-194,-155,-58)),2,3,9⟩
/-- Rotation entry 4963 in the three-prime certificates modulo 17. -/
def o17x4963 : Panels.Entry := ⟨((-5,-50,-250),(230,107,-26),(-110,226,-43)),2,6,10⟩
/-- Rotation entry 4964 in the three-prime certificates modulo 17. -/
def o17x4964 : Panels.Entry := ⟨((5,22,-254),(-230,110,5),(110,229,22)),4,5,12⟩
/-- Rotation entry 4965 in the three-prime certificates modulo 17. -/
def o17x4965 : Panels.Entry := ⟨((107,50,-226),(26,-250,-43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 4966 in the three-prime certificates modulo 17. -/
def o17x4966 : Panels.Entry := ⟨((-43,110,-226),(-250,5,50),(-26,-230,-107)),1,3,11⟩
/-- Rotation entry 4967 in the three-prime certificates modulo 17. -/
def o17x4967 : Panels.Entry := ⟨((-5,230,-110),(22,110,229),(-254,5,22)),3,3,8⟩
/-- Rotation entry 4968 in the three-prime certificates modulo 17. -/
def o17x4968 : Panels.Entry := ⟨((5,-50,-250),(190,-166,37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 4969 in the three-prime certificates modulo 17. -/
def o17x4969 : Panels.Entry := ⟨((-187,34,-170),(-134,-187,110),(110,-170,-155)),4,1,3⟩
/-- Rotation entry 4970 in the three-prime certificates modulo 17. -/
def o17x4970 : Panels.Entry := ⟨((139,98,-190),(70,-235,-70),(202,14,155)),4,4,10⟩
/-- Rotation entry 4971 in the three-prime certificates modulo 17. -/
def o17x4971 : Panels.Entry := ⟨((5,226,118),(-190,82,-149),(170,85,-170)),4,5,11⟩
/-- Rotation entry 4972 in the three-prime certificates modulo 17. -/
def o17x4972 : Panels.Entry := ⟨((155,-110,-170),(190,5,170),(70,230,-85)),4,0,1⟩
/-- Rotation entry 4973 in the three-prime certificates modulo 17. -/
def o17x4973 : Panels.Entry := ⟨((225,0,-120),(72,204,135),(-96,153,-180)),0,4,3⟩
/-- Rotation entry 4974 in the three-prime certificates modulo 17. -/
def o17x4974 : Panels.Entry := ⟨((-155,-70,-190),(-70,-206,133),(190,-133,-106)),4,6,11⟩
/-- Rotation entry 4975 in the three-prime certificates modulo 17. -/
def o17x4975 : Panels.Entry := ⟨((-203,-10,154),(-146,-70,-197),(-50,245,-50)),3,3,15⟩
/-- Rotation entry 4976 in the three-prime certificates modulo 17. -/
def o17x4976 : Panels.Entry := ⟨((5,190,170),(110,-155,170),(-230,-70,85)),3,0,4⟩
/-- Rotation entry 4977 in the three-prime certificates modulo 17. -/
def o17x4977 : Panels.Entry := ⟨((-85,230,-70),(-238,-91,-10),(34,-62,-245)),1,4,17⟩
/-- Rotation entry 4978 in the three-prime certificates modulo 17. -/
def o17x4978 : Panels.Entry := ⟨((-107,50,226),(-26,-250,43),(-230,5,-110)),3,3,16⟩
/-- Rotation entry 4979 in the three-prime certificates modulo 17. -/
def o17x4979 : Panels.Entry := ⟨((-181,-110,-142),(170,-170,-85),(58,155,-194)),3,3,10⟩
/-- Rotation entry 4980 in the three-prime certificates modulo 17. -/
def o17x4980 : Panels.Entry := ⟨((-135,216,12),(-120,-63,-216),(-180,-120,135)),0,6,5⟩
/-- Rotation entry 4981 in the three-prime certificates modulo 17. -/
def o17x4981 : Panels.Entry := ⟨((133,190,106),(70,-155,190),(-206,70,133)),1,3,13⟩
/-- Rotation entry 4982 in the three-prime certificates modulo 17. -/
def o17x4982 : Panels.Entry := ⟨((-235,14,98),(70,-155,190),(70,202,139)),1,6,13⟩
/-- Rotation entry 4983 in the three-prime certificates modulo 17. -/
def o17x4983 : Panels.Entry := ⟨((-85,194,-142),(170,-58,-181),(170,155,110)),1,6,18⟩
/-- Rotation entry 4984 in the three-prime certificates modulo 17. -/
def o17x4984 : Panels.Entry := ⟨((-235,98,-14),(70,139,-202),(70,190,155)),2,6,9⟩
/-- Rotation entry 4985 in the three-prime certificates modulo 17. -/
def o17x4985 : Panels.Entry := ⟨((149,190,-82),(118,5,226),(-170,170,85)),3,3,5⟩
/-- Rotation entry 4986 in the three-prime certificates modulo 17. -/
def o17x4986 : Panels.Entry := ⟨((-85,-142,194),(-170,-110,-155),(-170,181,58)),1,5,17⟩
/-- Rotation entry 4987 in the three-prime certificates modulo 17. -/
def o17x4987 : Panels.Entry := ⟨((5,50,250),(170,-187,34),(190,166,-37)),2,5,10⟩
/-- Rotation entry 4988 in the three-prime certificates modulo 17. -/
def o17x4988 : Panels.Entry := ⟨((-155,-14,202),(-190,98,-139),(70,235,70)),1,6,15⟩
/-- Rotation entry 4989 in the three-prime certificates modulo 17. -/
def o17x4989 : Panels.Entry := ⟨((135,-180,120),(120,180,135),(180,15,-180)),0,0,10⟩
/-- Rotation entry 4990 in the three-prime certificates modulo 17. -/
def o17x4990 : Panels.Entry := ⟨((153,-204,0),(180,135,-120),(-96,-72,-225)),0,4,8⟩
/-- Rotation entry 4991 in the three-prime certificates modulo 17. -/
def o17x4991 : Panels.Entry := ⟨((187,-50,166),(-170,-5,190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 4992 in the three-prime certificates modulo 17. -/
def o17x4992 : Panels.Entry := ⟨((5,-250,-50),(-110,43,-226),(-230,-26,107)),2,5,12⟩
/-- Rotation entry 4993 in the three-prime certificates modulo 17. -/
def o17x4993 : Panels.Entry := ⟨((85,-82,226),(-170,149,118),(-170,-190,-5)),3,6,17⟩
/-- Rotation entry 4994 in the three-prime certificates modulo 17. -/
def o17x4994 : Panels.Entry := ⟨((-149,-170,118),(-190,170,5),(82,85,226)),1,2,3⟩
/-- Rotation entry 4995 in the three-prime certificates modulo 17. -/
def o17x4995 : Panels.Entry := ⟨((133,-206,-70),(-106,-133,190),(190,70,155)),2,1,5⟩
/-- Rotation entry 4996 in the three-prime certificates modulo 17. -/
def o17x4996 : Panels.Entry := ⟨((15,36,252),(180,177,-36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 4997 in the three-prime certificates modulo 17. -/
def o17x4997 : Panels.Entry := ⟨((-135,-216,12),(120,-63,216),(180,-120,-135)),0,5,7⟩
/-- Rotation entry 4998 in the three-prime certificates modulo 17. -/
def o17x4998 : Panels.Entry := ⟨((-5,-226,118),(170,85,170),(-190,82,149)),3,6,12⟩
/-- Rotation entry 4999 in the three-prime certificates modulo 17. -/
def o17x4999 : Panels.Entry := ⟨((-177,-36,180),(-36,252,15),(180,15,180)),0,1,9⟩
/-- Rotation entry 5000 in the three-prime certificates modulo 17. -/
def o17x5000 : Panels.Entry := ⟨((-245,-62,34),(10,91,238),(70,-230,85)),1,5,4⟩
/-- Rotation entry 5001 in the three-prime certificates modulo 17. -/
def o17x5001 : Panels.Entry := ⟨((5,-230,110),(170,85,170),(190,-70,-155)),3,0,8⟩
/-- Rotation entry 5002 in the three-prime certificates modulo 17. -/
def o17x5002 : Panels.Entry := ⟨((231,0,-108),(-108,0,-231),(0,-255,0)),0,3,2⟩
/-- Rotation entry 5003 in the three-prime certificates modulo 17. -/
def o17x5003 : Panels.Entry := ⟨((133,-206,70),(106,133,190),(190,70,-155)),1,1,6⟩
/-- Rotation entry 5004 in the three-prime certificates modulo 17. -/
def o17x5004 : Panels.Entry := ⟨((-85,-238,-34),(-230,70,85),(-70,59,-238)),1,5,1⟩
/-- Rotation entry 5005 in the three-prime certificates modulo 17. -/
def o17x5005 : Panels.Entry := ⟨((-107,-226,-50),(-230,110,-5),(-26,-43,250)),3,1,11⟩
/-- Rotation entry 5006 in the three-prime certificates modulo 17. -/
def o17x5006 : Panels.Entry := ⟨((85,-34,-238),(230,85,70),(70,-238,59)),4,6,3⟩
/-- Rotation entry 5007 in the three-prime certificates modulo 17. -/
def o17x5007 : Panels.Entry := ⟨((155,70,-190),(-110,230,-5),(-170,-85,-170)),3,0,12⟩
/-- Rotation entry 5008 in the three-prime certificates modulo 17. -/
def o17x5008 : Panels.Entry := ⟨((135,-120,-180),(204,0,153),(72,225,-96)),0,3,11⟩
/-- Rotation entry 5009 in the three-prime certificates modulo 17. -/
def o17x5009 : Panels.Entry := ⟨((-187,-166,50),(34,37,250),(170,-190,5)),1,1,18⟩
/-- Rotation entry 5010 in the three-prime certificates modulo 17. -/
def o17x5010 : Panels.Entry := ⟨((135,-120,180),(216,63,-120),(-12,-216,-135)),0,1,12⟩
/-- Rotation entry 5011 in the three-prime certificates modulo 17. -/
def o17x5011 : Panels.Entry := ⟨((133,-190,106),(206,70,-133),(-70,-155,-190)),3,3,11⟩
/-- Rotation entry 5012 in the three-prime certificates modulo 17. -/
def o17x5012 : Panels.Entry := ⟨((85,-226,82),(170,-5,-190),(-170,-118,-149)),3,5,18⟩
/-- Rotation entry 5013 in the three-prime certificates modulo 17. -/
def o17x5013 : Panels.Entry := ⟨((-187,-170,34),(-166,190,37),(50,-5,250)),4,2,8⟩
/-- Rotation entry 5014 in the three-prime certificates modulo 17. -/
def o17x5014 : Panels.Entry := ⟨((181,-142,-110),(170,85,170),(58,194,-155)),3,1,12⟩
/-- Rotation entry 5015 in the three-prime certificates modulo 17. -/
def o17x5015 : Panels.Entry := ⟨((85,70,-230),(-34,245,62),(-238,-10,-91)),1,3,18⟩
/-- Rotation entry 5016 in the three-prime certificates modulo 17. -/
def o17x5016 : Panels.Entry := ⟨((-187,-134,110),(-34,187,170),(170,-110,155)),3,4,18⟩
/-- Rotation entry 5017 in the three-prime certificates modulo 17. -/
def o17x5017 : Panels.Entry := ⟨((-225,-96,-72),(-120,180,135),(0,-153,204)),0,6,15⟩
/-- Rotation entry 5018 in the three-prime certificates modulo 17. -/
def o17x5018 : Panels.Entry := ⟨((-37,-250,-34),(190,-5,-170),(-166,50,-187)),1,3,4⟩
/-- Rotation entry 5019 in the three-prime certificates modulo 17. -/
def o17x5019 : Panels.Entry := ⟨((85,-238,34),(230,91,62),(70,-10,-245)),3,6,6⟩
/-- Rotation entry 5020 in the three-prime certificates modulo 17. -/
def o17x5020 : Panels.Entry := ⟨((5,-110,230),(254,22,5),(-22,229,110)),3,1,5⟩
/-- Rotation entry 5021 in the three-prime certificates modulo 17. -/
def o17x5021 : Panels.Entry := ⟨((91,-230,-62),(238,85,34),(10,70,-245)),1,2,15⟩
/-- Rotation entry 5022 in the three-prime certificates modulo 17. -/
def o17x5022 : Panels.Entry := ⟨((235,-70,70),(-14,-202,-155),(-98,-139,190)),3,1,6⟩
/-- Rotation entry 5023 in the three-prime certificates modulo 17. -/
def o17x5023 : Panels.Entry := ⟨((-5,-110,-230),(-50,226,-107),(-250,-43,26)),1,5,7⟩
/-- Rotation entry 5024 in the three-prime certificates modulo 17. -/
def o17x5024 : Panels.Entry := ⟨((-107,-230,-26),(226,-110,43),(50,5,-250)),1,2,5⟩
/-- Rotation entry 5025 in the three-prime certificates modulo 17. -/
def o17x5025 : Panels.Entry := ⟨((135,12,216),(120,-216,-63),(180,135,-120)),0,5,8⟩
/-- Rotation entry 5026 in the three-prime certificates modulo 17. -/
def o17x5026 : Panels.Entry := ⟨((-5,118,226),(-170,-170,85),(-190,149,-82)),1,6,16⟩
/-- Rotation entry 5027 in the three-prime certificates modulo 17. -/
def o17x5027 : Panels.Entry := ⟨((-5,-118,226),(-190,-149,-82),(-170,170,85)),3,5,10⟩
/-- Rotation entry 5028 in the three-prime certificates modulo 17. -/
def o17x5028 : Panels.Entry := ⟨((-155,170,110),(-194,-85,-142),(58,170,-181)),4,2,2⟩
/-- Rotation entry 5029 in the three-prime certificates modulo 17. -/
def o17x5029 : Panels.Entry := ⟨((85,70,230),(34,-245,62),(-238,-10,91)),2,2,17⟩
/-- Rotation entry 5030 in the three-prime certificates modulo 17. -/
def o17x5030 : Panels.Entry := ⟨((5,110,230),(-22,-229,110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 5031 in the three-prime certificates modulo 17. -/
def o17x5031 : Panels.Entry := ⟨((245,10,-70),(-62,-91,-230),(34,-238,85)),3,1,14⟩
/-- Rotation entry 5032 in the three-prime certificates modulo 17. -/
def o17x5032 : Panels.Entry := ⟨((-135,72,204),(-120,-225,0),(-180,96,-153)),0,6,4⟩
/-- Rotation entry 5033 in the three-prime certificates modulo 17. -/
def o17x5033 : Panels.Entry := ⟨((-85,-70,230),(-34,-238,-85),(-238,59,-70)),1,4,18⟩
/-- Rotation entry 5034 in the three-prime certificates modulo 17. -/
def o17x5034 : Panels.Entry := ⟨((5,170,190),(-250,-34,37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 5035 in the three-prime certificates modulo 17. -/
def o17x5035 : Panels.Entry := ⟨((-155,-110,170),(-110,-134,-187),(-170,187,-34)),2,5,4⟩
/-- Rotation entry 5036 in the three-prime certificates modulo 17. -/
def o17x5036 : Panels.Entry := ⟨((-155,-70,190),(14,235,98),(202,-70,139)),3,3,12⟩
/-- Rotation entry 5037 in the three-prime certificates modulo 17. -/
def o17x5037 : Panels.Entry := ⟨((85,-238,-34),(-230,-91,62),(70,-10,245)),4,5,5⟩
/-- Rotation entry 5038 in the three-prime certificates modulo 17. -/
def o17x5038 : Panels.Entry := ⟨((-5,-254,22),(-110,22,229),(230,5,110)),1,6,10⟩
/-- Rotation entry 5039 in the three-prime certificates modulo 17. -/
def o17x5039 : Panels.Entry := ⟨((-155,-190,70),(-14,98,235),(202,-139,70)),3,1,10⟩
/-- Rotation entry 5040 in the three-prime certificates modulo 17. -/
def o17x5040 : Panels.Entry := ⟨((-43,226,110),(250,50,-5),(26,-107,230)),3,1,15⟩
/-- Rotation entry 5041 in the three-prime certificates modulo 17. -/
def o17x5041 : Panels.Entry := ⟨((43,-250,26),(110,-5,-230),(-226,-50,-107)),4,3,9⟩
/-- Rotation entry 5042 in the three-prime certificates modulo 17. -/
def o17x5042 : Panels.Entry := ⟨((-91,-10,238),(-62,-245,-34),(230,-70,85)),2,3,1⟩
/-- Rotation entry 5043 in the three-prime certificates modulo 17. -/
def o17x5043 : Panels.Entry := ⟨((-85,238,-34),(230,70,-85),(70,59,238)),3,6,4⟩
/-- Rotation entry 5044 in the three-prime certificates modulo 17. -/
def o17x5044 : Panels.Entry := ⟨((-155,202,14),(190,139,98),(-70,-70,235)),2,6,11⟩
/-- Rotation entry 5045 in the three-prime certificates modulo 17. -/
def o17x5045 : Panels.Entry := ⟨((5,-250,50),(-230,-26,-107),(-110,43,226)),1,6,11⟩
/-- Rotation entry 5046 in the three-prime certificates modulo 17. -/
def o17x5046 : Panels.Entry := ⟨((-187,34,170),(-110,170,-155),(134,187,110)),3,1,2⟩
/-- Rotation entry 5047 in the three-prime certificates modulo 17. -/
def o17x5047 : Panels.Entry := ⟨((-5,-254,22),(230,5,110),(-110,22,229)),1,6,10⟩
/-- Rotation entry 5048 in the three-prime certificates modulo 17. -/
def o17x5048 : Panels.Entry := ⟨((-139,190,98),(-202,-155,14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 5049 in the three-prime certificates modulo 17. -/
def o17x5049 : Panels.Entry := ⟨((85,34,238),(70,-245,10),(230,62,-91)),1,6,8⟩
/-- Rotation entry 5050 in the three-prime certificates modulo 17. -/
def o17x5050 : Panels.Entry := ⟨((-139,70,202),(98,235,-14),(190,-70,155)),4,3,7⟩
/-- Rotation entry 5051 in the three-prime certificates modulo 17. -/
def o17x5051 : Panels.Entry := ⟨((-5,-250,50),(250,5,50),(50,-50,-245)),4,0,14⟩
/-- Rotation entry 5052 in the three-prime certificates modulo 17. -/
def o17x5052 : Panels.Entry := ⟨((5,-230,-110),(-50,107,-226),(-250,-26,43)),4,6,7⟩
/-- Rotation entry 5053 in the three-prime certificates modulo 17. -/
def o17x5053 : Panels.Entry := ⟨((-139,-70,202),(-190,-70,-155),(-98,235,14)),2,3,5⟩
/-- Rotation entry 5054 in the three-prime certificates modulo 17. -/
def o17x5054 : Panels.Entry := ⟨((-85,70,-230),(-170,-190,5),(170,-155,-110)),4,0,18⟩
/-- Rotation entry 5055 in the three-prime certificates modulo 17. -/
def o17x5055 : Panels.Entry := ⟨((85,34,-238),(-70,-238,-59),(230,-85,70)),2,5,3⟩
/-- Rotation entry 5056 in the three-prime certificates modulo 17. -/
def o17x5056 : Panels.Entry := ⟨((155,-58,-194),(110,-181,142),(170,170,85)),2,5,8⟩
/-- Rotation entry 5057 in the three-prime certificates modulo 17. -/
def o17x5057 : Panels.Entry := ⟨((5,22,-254),(-110,-229,-22),(230,-110,-5)),4,5,12⟩
/-- Rotation entry 5058 in the three-prime certificates modulo 17. -/
def o17x5058 : Panels.Entry := ⟨((155,110,-170),(58,181,170),(-194,142,-85)),2,4,4⟩
/-- Rotation entry 5059 in the three-prime certificates modulo 17. -/
def o17x5059 : Panels.Entry := ⟨((85,170,-170),(194,58,155),(142,-181,-110)),3,4,11⟩
/-- Rotation entry 5060 in the three-prime certificates modulo 17. -/
def o17x5060 : Panels.Entry := ⟨((107,-26,-230),(226,-43,110),(50,250,-5)),4,4,8⟩
/-- Rotation entry 5061 in the three-prime certificates modulo 17. -/
def o17x5061 : Panels.Entry := ⟨((5,-50,-250),(230,-107,26),(-110,-226,43)),3,6,15⟩
/-- Rotation entry 5062 in the three-prime certificates modulo 17. -/
def o17x5062 : Panels.Entry := ⟨((245,-50,-50),(10,-154,203),(-70,-197,-146)),4,5,8⟩
/-- Rotation entry 5063 in the three-prime certificates modulo 17. -/
def o17x5063 : Panels.Entry := ⟨((85,-230,-70),(238,70,59),(34,85,-238)),2,2,18⟩
/-- Rotation entry 5064 in the three-prime certificates modulo 17. -/
def o17x5064 : Panels.Entry := ⟨((187,-166,-50),(170,190,5),(-34,37,-250)),3,4,17⟩
/-- Rotation entry 5065 in the three-prime certificates modulo 17. -/
def o17x5065 : Panels.Entry := ⟨((149,118,-170),(-82,226,85),(-190,-5,-170)),4,4,1⟩
/-- Rotation entry 5066 in the three-prime certificates modulo 17. -/
def o17x5066 : Panels.Entry := ⟨((5,190,-170),(-230,-70,-85),(110,-155,-170)),4,0,4⟩
/-- Rotation entry 5067 in the three-prime certificates modulo 17. -/
def o17x5067 : Panels.Entry := ⟨((85,82,-226),(170,149,118),(-170,190,5)),2,6,17⟩
/-- Rotation entry 5068 in the three-prime certificates modulo 17. -/
def o17x5068 : Panels.Entry := ⟨((-5,-190,-170),(226,-82,85),(118,149,-170)),3,1,4⟩
/-- Rotation entry 5069 in the three-prime certificates modulo 17. -/
def o17x5069 : Panels.Entry := ⟨((-5,50,-250),(170,187,34),(-190,166,37)),4,6,16⟩
/-- Rotation entry 5070 in the three-prime certificates modulo 17. -/
def o17x5070 : Panels.Entry := ⟨((155,-170,-110),(-190,-170,-5),(70,-85,230)),4,0,2⟩
/-- Rotation entry 5071 in the three-prime certificates modulo 17. -/
def o17x5071 : Panels.Entry := ⟨((231,-108,0),(0,0,255),(-108,-231,0)),0,4,1⟩
/-- Rotation entry 5072 in the three-prime certificates modulo 17. -/
def o17x5072 : Panels.Entry := ⟨((-5,118,-226),(170,170,85),(190,-149,-82)),2,5,15⟩
/-- Rotation entry 5073 in the three-prime certificates modulo 17. -/
def o17x5073 : Panels.Entry := ⟨((85,170,-170),(-82,190,149),(-226,-5,-118)),3,2,11⟩
/-- Rotation entry 5074 in the three-prime certificates modulo 17. -/
def o17x5074 : Panels.Entry := ⟨((-187,166,-50),(170,190,-5),(34,-37,-250)),4,4,18⟩
/-- Rotation entry 5075 in the three-prime certificates modulo 17. -/
def o17x5075 : Panels.Entry := ⟨((85,194,-142),(-170,155,110),(-170,-58,-181)),4,6,18⟩
/-- Rotation entry 5076 in the three-prime certificates modulo 17. -/
def o17x5076 : Panels.Entry := ⟨((5,118,-226),(-170,170,85),(190,149,82)),3,5,10⟩
/-- Rotation entry 5077 in the three-prime certificates modulo 17. -/
def o17x5077 : Panels.Entry := ⟨((91,62,-230),(238,-34,85),(-10,-245,-70)),3,4,14⟩
/-- Rotation entry 5078 in the three-prime certificates modulo 17. -/
def o17x5078 : Panels.Entry := ⟨((85,-82,-226),(170,-149,118),(170,190,-5)),4,5,18⟩
/-- Rotation entry 5079 in the three-prime certificates modulo 17. -/
def o17x5079 : Panels.Entry := ⟨((5,-190,-170),(-250,-37,34),(50,-166,187)),2,5,1⟩
/-- Rotation entry 5080 in the three-prime certificates modulo 17. -/
def o17x5080 : Panels.Entry := ⟨((-5,-250,-50),(-230,26,-107),(110,43,-226)),3,5,13⟩
/-- Rotation entry 5081 in the three-prime certificates modulo 17. -/
def o17x5081 : Panels.Entry := ⟨((-5,-230,110),(250,-26,-43),(-50,-107,-226)),2,5,5⟩
/-- Rotation entry 5082 in the three-prime certificates modulo 17. -/
def o17x5082 : Panels.Entry := ⟨((187,170,34),(-34,85,-238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 5083 in the three-prime certificates modulo 17. -/
def o17x5083 : Panels.Entry := ⟨((155,170,-110),(-190,170,-5),(70,85,230)),2,0,2⟩
/-- Rotation entry 5084 in the three-prime certificates modulo 17. -/
def o17x5084 : Panels.Entry := ⟨((235,70,-70),(-70,-10,-245),(-70,245,10)),2,0,7⟩
/-- Rotation entry 5085 in the three-prime certificates modulo 17. -/
def o17x5085 : Panels.Entry := ⟨((153,0,204),(-180,-120,135),(96,-225,-72)),0,2,5⟩
/-- Rotation entry 5086 in the three-prime certificates modulo 17. -/
def o17x5086 : Panels.Entry := ⟨((231,0,-108),(-108,0,-231),(0,255,0)),0,3,2⟩
/-- Rotation entry 5087 in the three-prime certificates modulo 17. -/
def o17x5087 : Panels.Entry := ⟨((225,96,-72),(0,-153,-204),(-120,180,-135)),0,5,16⟩
/-- Rotation entry 5088 in the three-prime certificates modulo 17. -/
def o17x5088 : Panels.Entry := ⟨((255,0,0),(0,-231,-108),(0,108,-231)),0,5,18⟩
/-- Rotation entry 5089 in the three-prime certificates modulo 17. -/
def o17x5089 : Panels.Entry := ⟨((245,-10,-70),(-62,91,-230),(34,238,85)),1,4,12⟩
/-- Rotation entry 5090 in the three-prime certificates modulo 17. -/
def o17x5090 : Panels.Entry := ⟨((235,-98,-14),(-70,-139,-202),(70,190,-155)),1,5,10⟩
/-- Rotation entry 5091 in the three-prime certificates modulo 17. -/
def o17x5091 : Panels.Entry := ⟨((245,-10,70),(-50,-203,146),(50,-154,-197)),2,5,11⟩
/-- Rotation entry 5092 in the three-prime certificates modulo 17. -/
def o17x5092 : Panels.Entry := ⟨((245,50,-50),(-10,-154,-203),(-70,197,-146)),2,6,6⟩
/-- Rotation entry 5093 in the three-prime certificates modulo 17. -/
def o17x5093 : Panels.Entry := ⟨((187,110,-134),(-170,155,-110),(34,170,187)),3,2,17⟩
/-- Rotation entry 5094 in the three-prime certificates modulo 17. -/
def o17x5094 : Panels.Entry := ⟨((5,190,170),(-50,-166,187),(250,-37,34)),3,5,4⟩
/-- Rotation entry 5095 in the three-prime certificates modulo 17. -/
def o17x5095 : Panels.Entry := ⟨((-5,170,190),(-50,-187,166),(250,-34,37)),3,6,2⟩
/-- Rotation entry 5096 in the three-prime certificates modulo 17. -/
def o17x5096 : Panels.Entry := ⟨((181,110,-142),(-170,170,-85),(58,155,194)),4,2,9⟩
/-- Rotation entry 5097 in the three-prime certificates modulo 17. -/
def o17x5097 : Panels.Entry := ⟨((59,70,238),(-70,-230,85),(238,-85,-34)),4,3,1⟩
/-- Rotation entry 5098 in the three-prime certificates modulo 17. -/
def o17x5098 : Panels.Entry := ⟨((91,230,62),(-238,85,34),(-10,70,-245)),4,3,10⟩
/-- Rotation entry 5099 in the three-prime certificates modulo 17. -/
def o17x5099 : Panels.Entry := ⟨((85,170,170),(-226,-5,118),(82,-190,149)),4,3,12⟩
/-- Rotation entry 5100 in the three-prime certificates modulo 17. -/
def o17x5100 : Panels.Entry := ⟨((133,206,-70),(-106,133,190),(190,-70,155)),4,4,7⟩
/-- Rotation entry 5101 in the three-prime certificates modulo 17. -/
def o17x5101 : Panels.Entry := ⟨((229,-22,110),(-22,-254,-5),(110,-5,-230)),4,4,9⟩
/-- Rotation entry 5102 in the three-prime certificates modulo 17. -/
def o17x5102 : Panels.Entry := ⟨((187,170,-34),(34,-85,-238),(-170,170,-85)),4,2,0⟩
/-- Rotation entry 5103 in the three-prime certificates modulo 17. -/
def o17x5103 : Panels.Entry := ⟨((-85,238,34),(-170,-85,170),(170,34,187)),4,5,0⟩
/-- Rotation entry 5104 in the three-prime certificates modulo 17. -/
def o17x5104 : Panels.Entry := ⟨((225,0,120),(0,-255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 5105 in the three-prime certificates modulo 17. -/
def o17x5105 : Panels.Entry := ⟨((-15,180,180),(-180,120,-135),(-180,-135,120)),0,0,8⟩
/-- Rotation entry 5106 in the three-prime certificates modulo 17. -/
def o17x5106 : Panels.Entry := ⟨((-85,170,170),(70,-155,190),(230,110,5)),1,0,13⟩
/-- Rotation entry 5107 in the three-prime certificates modulo 17. -/
def o17x5107 : Panels.Entry := ⟨((135,-120,180),(-72,-225,-96),(204,0,-153)),0,2,12⟩
/-- Rotation entry 5108 in the three-prime certificates modulo 17. -/
def o17x5108 : Panels.Entry := ⟨((-39,0,252),(0,-255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 5109 in the three-prime certificates modulo 17. -/
def o17x5109 : Panels.Entry := ⟨((63,216,120),(-120,135,-180),(-216,-12,135)),0,4,11⟩
/-- Rotation entry 5110 in the three-prime certificates modulo 17. -/
def o17x5110 : Panels.Entry := ⟨((-135,216,-12),(-120,-63,216),(180,120,135)),0,5,6⟩
/-- Rotation entry 5111 in the three-prime certificates modulo 17. -/
def o17x5111 : Panels.Entry := ⟨((15,-36,252),(180,-177,-36),(180,180,15)),0,5,11⟩
/-- Rotation entry 5112 in the three-prime certificates modulo 17. -/
def o17x5112 : Panels.Entry := ⟨((255,0,0),(0,231,-108),(0,108,231)),0,6,17⟩
/-- Rotation entry 5113 in the three-prime certificates modulo 17. -/
def o17x5113 : Panels.Entry := ⟨((-59,70,238),(70,-230,85),(238,85,34)),1,2,4⟩
/-- Rotation entry 5114 in the three-prime certificates modulo 17. -/
def o17x5114 : Panels.Entry := ⟨((-85,170,170),(-194,-155,58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 5115 in the three-prime certificates modulo 17. -/
def o17x5115 : Panels.Entry := ⟨((37,250,34),(-166,50,-187),(-190,5,170)),1,3,4⟩
/-- Rotation entry 5116 in the three-prime certificates modulo 17. -/
def o17x5116 : Panels.Entry := ⟨((43,-110,226),(-26,-230,-107),(250,-5,-50)),1,3,11⟩
/-- Rotation entry 5117 in the three-prime certificates modulo 17. -/
def o17x5117 : Panels.Entry := ⟨((-155,70,190),(14,-235,98),(202,70,139)),1,3,14⟩
/-- Rotation entry 5118 in the three-prime certificates modulo 17. -/
def o17x5118 : Panels.Entry := ⟨((245,50,50),(-10,-154,203),(70,-197,-146)),1,5,5⟩
/-- Rotation entry 5119 in the three-prime certificates modulo 17. -/
def o17x5119 : Panels.Entry := ⟨((43,226,110),(26,107,-230),(-250,50,-5)),2,4,10⟩
/-- Rotation entry 5120 in the three-prime certificates modulo 17. -/
def o17x5120 : Panels.Entry := ⟨((85,70,230),(-238,59,70),(-34,-238,85)),2,4,17⟩
/-- Rotation entry 5121 in the three-prime certificates modulo 17. -/
def o17x5121 : Panels.Entry := ⟨((235,-14,98),(70,-155,-190),(70,202,-139)),2,5,14⟩
/-- Rotation entry 5122 in the three-prime certificates modulo 17. -/
def o17x5122 : Panels.Entry := ⟨((245,34,62),(70,-85,-230),(-10,238,-91)),3,5,3⟩
/-- Rotation entry 5123 in the three-prime certificates modulo 17. -/
def o17x5123 : Panels.Entry := ⟨((5,250,50),(-230,26,-107),(-110,-43,226)),3,5,13⟩
/-- Rotation entry 5124 in the three-prime certificates modulo 17. -/
def o17x5124 : Panels.Entry := ⟨((85,170,170),(82,149,-190),(-226,118,-5)),4,4,15⟩
/-- Rotation entry 5125 in the three-prime certificates modulo 17. -/
def o17x5125 : Panels.Entry := ⟨((153,96,180),(0,225,-120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 5126 in the three-prime certificates modulo 17. -/
def o17x5126 : Panels.Entry := ⟨((155,194,58),(-170,85,170),(110,-142,181)),2,6,5⟩
/-- Rotation entry 5127 in the three-prime certificates modulo 17. -/
def o17x5127 : Panels.Entry := ⟨((187,34,-170),(34,238,85),(170,-85,170)),1,4,0⟩
/-- Rotation entry 5128 in the three-prime certificates modulo 17. -/
def o17x5128 : Panels.Entry := ⟨((155,-70,190),(-170,85,170),(-110,-230,5)),2,0,13⟩
/-- Rotation entry 5129 in the three-prime certificates modulo 17. -/
def o17x5129 : Panels.Entry := ⟨((187,34,170),(-50,250,5),(-166,-37,190)),2,4,6⟩
/-- Rotation entry 5130 in the three-prime certificates modulo 17. -/
def o17x5130 : Panels.Entry := ⟨((5,190,-170),(-250,37,34),(50,166,187)),4,6,4⟩
/-- Rotation entry 5131 in the three-prime certificates modulo 17. -/
def o17x5131 : Panels.Entry := ⟨((-135,120,180),(-180,-180,-15),(120,-135,180)),0,0,11⟩
/-- Rotation entry 5132 in the three-prime certificates modulo 17. -/
def o17x5132 : Panels.Entry := ⟨((-107,226,50),(-230,-110,5),(26,-43,250)),2,4,14⟩
/-- Rotation entry 5133 in the three-prime certificates modulo 17. -/
def o17x5133 : Panels.Entry := ⟨((181,-58,170),(-110,155,170),(-142,-194,85)),4,4,4⟩
/-- Rotation entry 5134 in the three-prime certificates modulo 17. -/
def o17x5134 : Panels.Entry := ⟨((155,110,170),(190,-5,-170),(-70,230,-85)),1,0,4⟩
/-- Rotation entry 5135 in the three-prime certificates modulo 17. -/
def o17x5135 : Panels.Entry := ⟨((15,180,180),(-36,180,-177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 5136 in the three-prime certificates modulo 17. -/
def o17x5136 : Panels.Entry := ⟨((-177,36,180),(-36,-252,15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 5137 in the three-prime certificates modulo 17. -/
def o17x5137 : Panels.Entry := ⟨((-149,170,118),(-190,-170,5),(82,-85,226)),3,2,3⟩
/-- Rotation entry 5138 in the three-prime certificates modulo 17. -/
def o17x5138 : Panels.Entry := ⟨((-85,142,194),(-170,110,-155),(-170,-181,58)),3,6,18⟩
/-- Rotation entry 5139 in the three-prime certificates modulo 17. -/
def o17x5139 : Panels.Entry := ⟨((135,120,180),(216,-63,-120),(-12,216,-135)),0,4,14⟩
/-- Rotation entry 5140 in the three-prime certificates modulo 17. -/
def o17x5140 : Panels.Entry := ⟨((-197,70,146),(-50,-245,50),(154,10,203)),2,3,10⟩
/-- Rotation entry 5141 in the three-prime certificates modulo 17. -/
def o17x5141 : Panels.Entry := ⟨((-15,-180,180),(-36,-177,-180),(252,-36,-15)),0,4,6⟩
/-- Rotation entry 5142 in the three-prime certificates modulo 17. -/
def o17x5142 : Panels.Entry := ⟨((153,0,-204),(0,255,0),(204,0,153)),0,3,0⟩
/-- Rotation entry 5143 in the three-prime certificates modulo 17. -/
def o17x5143 : Panels.Entry := ⟨((135,204,72),(-120,0,225),(180,-153,96)),0,5,2⟩
/-- Rotation entry 5144 in the three-prime certificates modulo 17. -/
def o17x5144 : Panels.Entry := ⟨((135,-12,-216),(-180,135,-120),(120,216,63)),0,5,5⟩
/-- Rotation entry 5145 in the three-prime certificates modulo 17. -/
def o17x5145 : Panels.Entry := ⟨((135,204,-72),(-120,0,-225),(-180,153,96)),0,6,3⟩
/-- Rotation entry 5146 in the three-prime certificates modulo 17. -/
def o17x5146 : Panels.Entry := ⟨((225,96,72),(-120,180,135),(0,-153,204)),0,6,15⟩
/-- Rotation entry 5147 in the three-prime certificates modulo 17. -/
def o17x5147 : Panels.Entry := ⟨((187,134,-110),(-34,187,170),(170,-110,155)),3,4,18⟩
/-- Rotation entry 5148 in the three-prime certificates modulo 17. -/
def o17x5148 : Panels.Entry := ⟨((245,-50,50),(-70,-146,197),(-10,-203,-154)),3,5,7⟩
/-- Rotation entry 5149 in the three-prime certificates modulo 17. -/
def o17x5149 : Panels.Entry := ⟨((245,70,-10),(-50,146,-203),(-50,197,154)),3,6,9⟩
/-- Rotation entry 5150 in the three-prime certificates modulo 17. -/
def o17x5150 : Panels.Entry := ⟨((85,-82,226),(-170,-190,-5),(170,-149,-118)),3,6,17⟩
/-- Rotation entry 5151 in the three-prime certificates modulo 17. -/
def o17x5151 : Panels.Entry := ⟨((-5,230,-110),(-190,70,155),(170,85,170)),3,0,8⟩
/-- Rotation entry 5152 in the three-prime certificates modulo 17. -/
def o17x5152 : Panels.Entry := ⟨((255,0,0),(0,0,255),(0,-255,0)),0,0,0⟩
/-- Rotation entry 5153 in the three-prime certificates modulo 17. -/
def o17x5153 : Panels.Entry := ⟨((153,-204,0),(-204,-153,0),(0,0,-255)),0,4,0⟩
/-- Rotation entry 5154 in the three-prime certificates modulo 17. -/
def o17x5154 : Panels.Entry := ⟨((-5,-250,50),(50,-50,-245),(250,5,50)),4,0,14⟩
/-- Rotation entry 5155 in the three-prime certificates modulo 17. -/
def o17x5155 : Panels.Entry := ⟨((135,-72,204),(-180,96,153),(-120,-225,0)),0,5,4⟩
/-- Rotation entry 5156 in the three-prime certificates modulo 17. -/
def o17x5156 : Panels.Entry := ⟨((-5,190,170),(-250,-37,34),(50,-166,187)),2,5,1⟩
/-- Rotation entry 5157 in the three-prime certificates modulo 17. -/
def o17x5157 : Panels.Entry := ⟨((37,-190,166),(-34,-170,-187),(250,5,-50)),3,2,13⟩
/-- Rotation entry 5158 in the three-prime certificates modulo 17. -/
def o17x5158 : Panels.Entry := ⟨((-5,-110,230),(190,-155,-70),(170,170,85)),2,0,8⟩
/-- Rotation entry 5159 in the three-prime certificates modulo 17. -/
def o17x5159 : Panels.Entry := ⟨((85,170,-170),(34,170,187),(238,-85,34)),3,2,0⟩
/-- Rotation entry 5160 in the three-prime certificates modulo 17. -/
def o17x5160 : Panels.Entry := ⟨((135,-204,-72),(180,153,-96),(120,0,225)),0,5,3⟩
/-- Rotation entry 5161 in the three-prime certificates modulo 17. -/
def o17x5161 : Panels.Entry := ⟨((-15,252,-36),(-180,15,180),(180,36,177)),0,6,16⟩
/-- Rotation entry 5162 in the three-prime certificates modulo 17. -/
def o17x5162 : Panels.Entry := ⟨((235,70,70),(98,-139,-190),(14,-202,155)),1,4,8⟩
/-- Rotation entry 5163 in the three-prime certificates modulo 17. -/
def o17x5163 : Panels.Entry := ⟨((-5,110,230),(-250,43,-26),(-50,-226,107)),4,5,6⟩
/-- Rotation entry 5164 in the three-prime certificates modulo 17. -/
def o17x5164 : Panels.Entry := ⟨((155,-194,58),(170,85,-170),(110,142,181)),4,5,7⟩
/-- Rotation entry 5165 in the three-prime certificates modulo 17. -/
def o17x5165 : Panels.Entry := ⟨((225,-120,0),(120,225,0),(0,0,255)),0,0,4⟩
/-- Rotation entry 5166 in the three-prime certificates modulo 17. -/
def o17x5166 : Panels.Entry := ⟨((-85,-170,170),(34,-187,-170),(238,-34,85)),3,4,0⟩
/-- Rotation entry 5167 in the three-prime certificates modulo 17. -/
def o17x5167 : Panels.Entry := ⟨((245,50,50),(-70,146,197),(-10,203,-154)),1,6,5⟩
/-- Rotation entry 5168 in the three-prime certificates modulo 17. -/
def o17x5168 : Panels.Entry := ⟨((139,-202,70),(-190,-155,-70),(98,-14,-235)),3,4,5⟩
/-- Rotation entry 5169 in the three-prime certificates modulo 17. -/
def o17x5169 : Panels.Entry := ⟨((155,190,70),(-110,5,230),(170,-170,85)),4,0,9⟩
/-- Rotation entry 5170 in the three-prime certificates modulo 17. -/
def o17x5170 : Panels.Entry := ⟨((155,-190,-70),(70,133,-206),(190,106,133)),1,5,16⟩
/-- Rotation entry 5171 in the three-prime certificates modulo 17. -/
def o17x5171 : Panels.Entry := ⟨((91,-230,62),(-238,-85,34),(-10,-70,-245)),2,3,16⟩
/-- Rotation entry 5172 in the three-prime certificates modulo 17. -/
def o17x5172 : Panels.Entry := ⟨((245,-34,-62),(-70,-85,-230),(10,238,-91)),2,5,2⟩
/-- Rotation entry 5173 in the three-prime certificates modulo 17. -/
def o17x5173 : Panels.Entry := ⟨((229,110,22),(-110,230,-5),(-22,-5,254)),3,2,12⟩
/-- Rotation entry 5174 in the three-prime certificates modulo 17. -/
def o17x5174 : Panels.Entry := ⟨((155,-170,110),(-194,-85,142),(-58,-170,-181)),3,3,3⟩
/-- Rotation entry 5175 in the three-prime certificates modulo 17. -/
def o17x5175 : Panels.Entry := ⟨((203,10,-154),(-50,245,-50),(146,70,197)),3,3,15⟩
/-- Rotation entry 5176 in the three-prime certificates modulo 17. -/
def o17x5176 : Panels.Entry := ⟨((-5,-226,118),(-170,-85,-170),(190,-82,-149)),3,6,12⟩
/-- Rotation entry 5177 in the three-prime certificates modulo 17. -/
def o17x5177 : Panels.Entry := ⟨((203,-146,-50),(-154,-197,-50),(-10,70,-245)),4,1,10⟩
/-- Rotation entry 5178 in the three-prime certificates modulo 17. -/
def o17x5178 : Panels.Entry := ⟨((245,10,70),(62,91,-230),(-34,238,85)),4,1,13⟩
/-- Rotation entry 5179 in the three-prime certificates modulo 17. -/
def o17x5179 : Panels.Entry := ⟨((107,-50,226),(-230,5,110),(-26,-250,-43)),4,2,15⟩
/-- Rotation entry 5180 in the three-prime certificates modulo 17. -/
def o17x5180 : Panels.Entry := ⟨((181,58,170),(-110,-155,170),(-142,194,85)),2,1,1⟩
/-- Rotation entry 5181 in the three-prime certificates modulo 17. -/
def o17x5181 : Panels.Entry := ⟨((85,-170,170),(82,-149,-190),(226,118,5)),2,1,9⟩
/-- Rotation entry 5182 in the three-prime certificates modulo 17. -/
def o17x5182 : Panels.Entry := ⟨((-5,-110,230),(-250,-43,-26),(-50,226,107)),2,6,8⟩
/-- Rotation entry 5183 in the three-prime certificates modulo 17. -/
def o17x5183 : Panels.Entry := ⟨((235,-70,70),(98,139,-190),(14,202,155)),3,1,6⟩
/-- Rotation entry 5184 in the three-prime certificates modulo 17. -/
def o17x5184 : Panels.Entry := ⟨((37,-250,-34),(166,50,-187),(190,5,170)),4,2,1⟩
/-- Rotation entry 5185 in the three-prime certificates modulo 17. -/
def o17x5185 : Panels.Entry := ⟨((187,-34,-170),(34,-238,85),(170,85,170)),3,1,0⟩
/-- Rotation entry 5186 in the three-prime certificates modulo 17. -/
def o17x5186 : Panels.Entry := ⟨((135,12,216),(180,135,-120),(-120,216,63)),0,5,8⟩
/-- Rotation entry 5187 in the three-prime certificates modulo 17. -/
def o17x5187 : Panels.Entry := ⟨((-5,118,226),(-190,149,-82),(-170,-170,85)),1,6,16⟩
/-- Rotation entry 5188 in the three-prime certificates modulo 17. -/
def o17x5188 : Panels.Entry := ⟨((245,10,-70),(50,154,197),(50,-203,146)),3,5,14⟩
/-- Rotation entry 5189 in the three-prime certificates modulo 17. -/
def o17x5189 : Panels.Entry := ⟨((85,-70,230),(34,245,62),(-238,10,91)),4,2,18⟩
/-- Rotation entry 5190 in the three-prime certificates modulo 17. -/
def o17x5190 : Panels.Entry := ⟨((197,146,-70),(50,50,245),(154,-203,10)),1,1,11⟩
/-- Rotation entry 5191 in the three-prime certificates modulo 17. -/
def o17x5191 : Panels.Entry := ⟨((187,-34,170),(110,-170,-155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 5192 in the three-prime certificates modulo 17. -/
def o17x5192 : Panels.Entry := ⟨((139,202,70),(-190,155,-70),(98,14,-235)),1,1,7⟩
/-- Rotation entry 5193 in the three-prime certificates modulo 17. -/
def o17x5193 : Panels.Entry := ⟨((-85,-238,34),(170,-85,-170),(170,-34,187)),2,6,0⟩
/-- Rotation entry 5194 in the three-prime certificates modulo 17. -/
def o17x5194 : Panels.Entry := ⟨((-63,-120,216),(-216,135,12),(-120,-180,-135)),0,2,10⟩
/-- Rotation entry 5195 in the three-prime certificates modulo 17. -/
def o17x5195 : Panels.Entry := ⟨((-153,-180,96),(0,-120,-225),(204,-135,72)),0,2,18⟩
/-- Rotation entry 5196 in the three-prime certificates modulo 17. -/
def o17x5196 : Panels.Entry := ⟨((5,-110,230),(-22,229,110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 5197 in the three-prime certificates modulo 17. -/
def o17x5197 : Panels.Entry := ⟨((-5,-50,250),(50,245,50),(-250,50,5)),1,0,9⟩
/-- Rotation entry 5198 in the three-prime certificates modulo 17. -/
def o17x5198 : Panels.Entry := ⟨((197,-154,50),(-70,-10,245),(-146,-203,-50)),1,1,8⟩
/-- Rotation entry 5199 in the three-prime certificates modulo 17. -/
def o17x5199 : Panels.Entry := ⟨((187,-134,-110),(-34,-187,170),(170,110,155)),1,1,17⟩
/-- Rotation entry 5200 in the three-prime certificates modulo 17. -/
def o17x5200 : Panels.Entry := ⟨((155,58,-194),(110,181,142),(170,-170,85)),4,6,6⟩
/-- Rotation entry 5201 in the three-prime certificates modulo 17. -/
def o17x5201 : Panels.Entry := ⟨((85,-170,-170),(-170,85,-170),(170,170,-85)),1,0,0⟩
/-- Rotation entry 5202 in the three-prime certificates modulo 17. -/
def o17x5202 : Panels.Entry := ⟨((91,-10,238),(-62,245,34),(-230,-70,85)),3,2,4⟩
/-- Rotation entry 5203 in the three-prime certificates modulo 17. -/
def o17x5203 : Panels.Entry := ⟨((85,-238,34),(-170,-34,187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 5204 in the three-prime certificates modulo 17. -/
def o17x5204 : Panels.Entry := ⟨((-5,-190,170),(-230,-70,-85),(110,-155,-170)),4,0,4⟩
/-- Rotation entry 5205 in the three-prime certificates modulo 17. -/
def o17x5205 : Panels.Entry := ⟨((-85,-170,170),(-142,-110,-181),(194,-155,-58)),3,2,16⟩
/-- Rotation entry 5206 in the three-prime certificates modulo 17. -/
def o17x5206 : Panels.Entry := ⟨((15,-252,-36),(-180,15,-180),(180,36,-177)),0,5,15⟩
/-- Rotation entry 5207 in the three-prime certificates modulo 17. -/
def o17x5207 : Panels.Entry := ⟨((187,-134,110),(170,110,-155),(34,187,170)),2,1,18⟩
/-- Rotation entry 5208 in the three-prime certificates modulo 17. -/
def o17x5208 : Panels.Entry := ⟨((5,-230,110),(-254,5,22),(-22,-110,-229)),3,3,8⟩
/-- Rotation entry 5209 in the three-prime certificates modulo 17. -/
def o17x5209 : Panels.Entry := ⟨((-85,-34,238),(-170,187,-34),(-170,-170,-85)),2,5,0⟩
/-- Rotation entry 5210 in the three-prime certificates modulo 17. -/
def o17x5210 : Panels.Entry := ⟨((155,70,190),(170,85,-170),(-110,230,5)),4,0,11⟩
/-- Rotation entry 5211 in the three-prime certificates modulo 17. -/
def o17x5211 : Panels.Entry := ⟨((-153,-204,0),(96,-72,-225),(180,-135,120)),0,1,5⟩
/-- Rotation entry 5212 in the three-prime certificates modulo 17. -/
def o17x5212 : Panels.Entry := ⟨((-107,-226,50),(-230,110,5),(26,43,250)),4,1,12⟩
/-- Rotation entry 5213 in the three-prime certificates modulo 17. -/
def o17x5213 : Panels.Entry := ⟨((-135,180,120),(180,15,180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 5214 in the three-prime certificates modulo 17. -/
def o17x5214 : Panels.Entry := ⟨((-135,-120,180),(120,135,180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 5215 in the three-prime certificates modulo 17. -/
def o17x5215 : Panels.Entry := ⟨((-155,110,-170),(-70,-230,-85),(-190,-5,170)),3,0,1⟩
/-- Rotation entry 5216 in the three-prime certificates modulo 17. -/
def o17x5216 : Panels.Entry := ⟨((-235,70,-70),(70,-10,-245),(-70,-245,-10)),3,0,6⟩
/-- Rotation entry 5217 in the three-prime certificates modulo 17. -/
def o17x5217 : Panels.Entry := ⟨((-225,0,-120),(-72,-204,135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 5218 in the three-prime certificates modulo 17. -/
def o17x5218 : Panels.Entry := ⟨((-187,-170,34),(50,-5,250),(-166,190,37)),4,2,8⟩
/-- Rotation entry 5219 in the three-prime certificates modulo 17. -/
def o17x5219 : Panels.Entry := ⟨((-181,-170,58),(142,-85,194),(-110,170,155)),4,3,3⟩
/-- Rotation entry 5220 in the three-prime certificates modulo 17. -/
def o17x5220 : Panels.Entry := ⟨((-197,-70,146),(50,-245,-50),(154,-10,203)),4,3,16⟩
/-- Rotation entry 5221 in the three-prime certificates modulo 17. -/
def o17x5221 : Panels.Entry := ⟨((-37,166,190),(-34,187,-170),(-250,-50,-5)),4,4,16⟩
/-- Rotation entry 5222 in the three-prime certificates modulo 17. -/
def o17x5222 : Panels.Entry := ⟨((-155,170,110),(170,34,187),(110,187,-134)),4,5,2⟩
/-- Rotation entry 5223 in the three-prime certificates modulo 17. -/
def o17x5223 : Panels.Entry := ⟨((-85,34,238),(70,245,-10),(-230,62,-91)),4,6,5⟩
/-- Rotation entry 5224 in the three-prime certificates modulo 17. -/
def o17x5224 : Panels.Entry := ⟨((-85,230,-70),(-170,-110,-155),(-170,-5,190)),1,0,17⟩
/-- Rotation entry 5225 in the three-prime certificates modulo 17. -/
def o17x5225 : Panels.Entry := ⟨((5,50,250),(250,-50,5),(50,245,-50)),2,0,10⟩
/-- Rotation entry 5226 in the three-prime certificates modulo 17. -/
def o17x5226 : Panels.Entry := ⟨((-155,190,-70),(-170,-170,-85),(-110,-5,230)),2,0,15⟩
/-- Rotation entry 5227 in the three-prime certificates modulo 17. -/
def o17x5227 : Panels.Entry := ⟨((-153,0,204),(-96,-225,-72),(180,-120,135)),0,3,8⟩
/-- Rotation entry 5228 in the three-prime certificates modulo 17. -/
def o17x5228 : Panels.Entry := ⟨((-133,-190,106),(206,-70,133),(-70,155,190)),2,2,14⟩
/-- Rotation entry 5229 in the three-prime certificates modulo 17. -/
def o17x5229 : Panels.Entry := ⟨((5,230,-110),(-50,-107,-226),(-250,26,43)),2,5,5⟩
/-- Rotation entry 5230 in the three-prime certificates modulo 17. -/
def o17x5230 : Panels.Entry := ⟨((-133,70,206),(106,-190,133),(190,155,70)),3,2,5⟩
/-- Rotation entry 5231 in the three-prime certificates modulo 17. -/
def o17x5231 : Panels.Entry := ⟨((-187,34,170),(170,85,170),(-34,238,-85)),3,1,0⟩
/-- Rotation entry 5232 in the three-prime certificates modulo 17. -/
def o17x5232 : Panels.Entry := ⟨((-245,-50,-50),(-50,-5,250),(-50,250,-5)),1,0,5⟩
/-- Rotation entry 5233 in the three-prime certificates modulo 17. -/
def o17x5233 : Panels.Entry := ⟨((-187,170,-34),(110,155,170),(-134,-110,187)),1,3,1⟩
/-- Rotation entry 5234 in the three-prime certificates modulo 17. -/
def o17x5234 : Panels.Entry := ⟨((-255,0,0),(0,120,-225),(0,-225,-120)),0,0,17⟩
/-- Rotation entry 5235 in the three-prime certificates modulo 17. -/
def o17x5235 : Panels.Entry := ⟨((-225,72,-96),(120,135,-180),(0,-204,-153)),0,6,14⟩
/-- Rotation entry 5236 in the three-prime certificates modulo 17. -/
def o17x5236 : Panels.Entry := ⟨((85,-170,170),(170,170,85),(-170,85,170)),2,0,0⟩
/-- Rotation entry 5237 in the three-prime certificates modulo 17. -/
def o17x5237 : Panels.Entry := ⟨((15,-180,180),(252,-15,-36),(36,180,177)),0,3,7⟩
/-- Rotation entry 5238 in the three-prime certificates modulo 17. -/
def o17x5238 : Panels.Entry := ⟨((-245,70,10),(70,235,70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 5239 in the three-prime certificates modulo 17. -/
def o17x5239 : Panels.Entry := ⟨((-153,0,-204),(-96,-225,72),(-180,120,135)),0,2,7⟩
/-- Rotation entry 5240 in the three-prime certificates modulo 17. -/
def o17x5240 : Panels.Entry := ⟨((-135,-180,120),(12,135,216),(-216,120,-63)),0,2,15⟩
/-- Rotation entry 5241 in the three-prime certificates modulo 17. -/
def o17x5241 : Panels.Entry := ⟨((-177,-180,36),(36,15,252),(-180,180,15)),0,3,14⟩
/-- Rotation entry 5242 in the three-prime certificates modulo 17. -/
def o17x5242 : Panels.Entry := ⟨((-135,-180,-120),(-12,-135,216),(-216,120,63)),0,3,16⟩
/-- Rotation entry 5243 in the three-prime certificates modulo 17. -/
def o17x5243 : Panels.Entry := ⟨((-107,-26,-230),(50,-250,5),(-226,-43,110)),1,1,5⟩
/-- Rotation entry 5244 in the three-prime certificates modulo 17. -/
def o17x5244 : Panels.Entry := ⟨((-181,-170,-58),(110,-170,155),(-142,85,194)),3,2,2⟩
/-- Rotation entry 5245 in the three-prime certificates modulo 17. -/
def o17x5245 : Panels.Entry := ⟨((-149,-82,-190),(118,-226,5),(-170,-85,170)),4,1,7⟩
/-- Rotation entry 5246 in the three-prime certificates modulo 17. -/
def o17x5246 : Panels.Entry := ⟨((-225,-120,0),(0,0,-255),(120,-225,0)),0,0,1⟩
/-- Rotation entry 5247 in the three-prime certificates modulo 17. -/
def o17x5247 : Panels.Entry := ⟨((-155,190,70),(-110,-5,-230),(170,170,-85)),1,0,16⟩
/-- Rotation entry 5248 in the three-prime certificates modulo 17. -/
def o17x5248 : Panels.Entry := ⟨((-85,34,-238),(170,-170,-85),(-170,-187,34)),3,5,0⟩
/-- Rotation entry 5249 in the three-prime certificates modulo 17. -/
def o17x5249 : Panels.Entry := ⟨((-85,-170,-170),(34,-187,170),(-238,34,85)),4,4,0⟩
/-- Rotation entry 5250 in the three-prime certificates modulo 17. -/
def o17x5250 : Panels.Entry := ⟨((-135,-120,-180),(180,-180,-15),(-120,-135,180)),0,0,14⟩
/-- Rotation entry 5251 in the three-prime certificates modulo 17. -/
def o17x5251 : Panels.Entry := ⟨((-43,-250,26),(110,5,230),(-226,50,107)),1,2,16⟩
/-- Rotation entry 5252 in the three-prime certificates modulo 17. -/
def o17x5252 : Panels.Entry := ⟨((5,170,-190),(118,-170,-149),(-226,-85,-82)),1,3,2⟩
/-- Rotation entry 5253 in the three-prime certificates modulo 17. -/
def o17x5253 : Panels.Entry := ⟨((-5,-230,-110),(22,-110,229),(-254,-5,22)),1,3,6⟩
/-- Rotation entry 5254 in the three-prime certificates modulo 17. -/
def o17x5254 : Panels.Entry := ⟨((15,180,-180),(-180,-120,-135),(-180,135,120)),0,0,6⟩
/-- Rotation entry 5255 in the three-prime certificates modulo 17. -/
def o17x5255 : Panels.Entry := ⟨((-155,58,194),(-170,-170,-85),(110,-181,142)),2,5,8⟩
/-- Rotation entry 5256 in the three-prime certificates modulo 17. -/
def o17x5256 : Panels.Entry := ⟨((-245,-70,-10),(-34,85,238),(-62,230,-91)),4,2,10⟩
/-- Rotation entry 5257 in the three-prime certificates modulo 17. -/
def o17x5257 : Panels.Entry := ⟨((-235,70,70),(-70,10,-245),(-70,-245,10)),4,0,5⟩
/-- Rotation entry 5258 in the three-prime certificates modulo 17. -/
def o17x5258 : Panels.Entry := ⟨((-135,180,-120),(204,153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 5259 in the three-prime certificates modulo 17. -/
def o17x5259 : Panels.Entry := ⟨((-139,98,-190),(202,-14,-155),(-70,-235,-70)),1,1,15⟩
/-- Rotation entry 5260 in the three-prime certificates modulo 17. -/
def o17x5260 : Panels.Entry := ⟨((-187,166,50),(34,-37,250),(170,190,5)),3,4,17⟩
/-- Rotation entry 5261 in the three-prime certificates modulo 17. -/
def o17x5261 : Panels.Entry := ⟨((-107,230,26),(-50,5,-250),(226,110,-43)),4,3,8⟩
/-- Rotation entry 5262 in the three-prime certificates modulo 17. -/
def o17x5262 : Panels.Entry := ⟨((-231,0,-108),(-108,0,231),(0,255,0)),0,2,3⟩
/-- Rotation entry 5263 in the three-prime certificates modulo 17. -/
def o17x5263 : Panels.Entry := ⟨((-15,180,-180),(180,-120,-135),(-180,-135,-120)),0,0,7⟩
/-- Rotation entry 5264 in the three-prime certificates modulo 17. -/
def o17x5264 : Panels.Entry := ⟨((-255,0,0),(0,153,204),(0,204,-153)),0,5,0⟩
/-- Rotation entry 5265 in the three-prime certificates modulo 17. -/
def o17x5265 : Panels.Entry := ⟨((-107,-50,226),(-26,250,43),(-230,-5,-110)),1,3,10⟩
/-- Rotation entry 5266 in the three-prime certificates modulo 17. -/
def o17x5266 : Panels.Entry := ⟨((-225,0,120),(-96,153,-180),(-72,-204,-135)),0,4,3⟩
/-- Rotation entry 5267 in the three-prime certificates modulo 17. -/
def o17x5267 : Panels.Entry := ⟨((-225,-72,96),(0,-204,-153),(-120,135,-180)),0,6,11⟩
/-- Rotation entry 5268 in the three-prime certificates modulo 17. -/
def o17x5268 : Panels.Entry := ⟨((-245,-10,70),(10,245,70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 5269 in the three-prime certificates modulo 17. -/
def o17x5269 : Panels.Entry := ⟨((-245,50,50),(50,250,-5),(-50,5,-250)),4,0,8⟩
/-- Rotation entry 5270 in the three-prime certificates modulo 17. -/
def o17x5270 : Panels.Entry := ⟨((-177,-180,-36),(180,-180,15),(-36,-15,252)),0,2,13⟩
/-- Rotation entry 5271 in the three-prime certificates modulo 17. -/
def o17x5271 : Panels.Entry := ⟨((-225,120,0),(96,180,-153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 5272 in the three-prime certificates modulo 17. -/
def o17x5272 : Panels.Entry := ⟨((-153,-180,-96),(204,-135,-72),(0,-120,225)),0,3,17⟩
/-- Rotation entry 5273 in the three-prime certificates modulo 17. -/
def o17x5273 : Panels.Entry := ⟨((-153,-96,180),(0,225,120),(-204,72,-135)),0,4,17⟩
/-- Rotation entry 5274 in the three-prime certificates modulo 17. -/
def o17x5274 : Panels.Entry := ⟨((-181,110,-142),(170,170,-85),(58,-155,-194)),1,3,16⟩
/-- Rotation entry 5275 in the three-prime certificates modulo 17. -/
def o17x5275 : Panels.Entry := ⟨((-245,70,-10),(50,197,154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 5276 in the three-prime certificates modulo 17. -/
def o17x5276 : Panels.Entry := ⟨((-85,-142,-194),(170,-181,58),(-170,-110,155)),2,6,18⟩
/-- Rotation entry 5277 in the three-prime certificates modulo 17. -/
def o17x5277 : Panels.Entry := ⟨((-245,-70,10),(34,-85,238),(-62,230,91)),3,3,9⟩
/-- Rotation entry 5278 in the three-prime certificates modulo 17. -/
def o17x5278 : Panels.Entry := ⟨((-155,-70,190),(14,235,98),(-202,70,-139)),3,3,12⟩
/-- Rotation entry 5279 in the three-prime certificates modulo 17. -/
def o17x5279 : Panels.Entry := ⟨((-197,-154,-50),(146,-203,50),(-70,10,245)),3,4,6⟩
/-- Rotation entry 5280 in the three-prime certificates modulo 17. -/
def o17x5280 : Panels.Entry := ⟨((-155,170,-110),(170,34,-187),(-110,-187,-134)),3,6,3⟩
/-- Rotation entry 5281 in the three-prime certificates modulo 17. -/
def o17x5281 : Panels.Entry := ⟨((-155,-70,-190),(202,-70,-139),(-14,-235,98)),4,2,11⟩
/-- Rotation entry 5282 in the three-prime certificates modulo 17. -/
def o17x5282 : Panels.Entry := ⟨((-155,-170,-110),(70,85,-230),(190,-170,-5)),1,0,3⟩
/-- Rotation entry 5283 in the three-prime certificates modulo 17. -/
def o17x5283 : Panels.Entry := ⟨((-245,50,-50),(-50,5,250),(50,250,5)),3,0,7⟩
/-- Rotation entry 5284 in the three-prime certificates modulo 17. -/
def o17x5284 : Panels.Entry := ⟨((-85,-230,70),(170,-5,190),(-170,110,155)),4,0,17⟩
/-- Rotation entry 5285 in the three-prime certificates modulo 17. -/
def o17x5285 : Panels.Entry := ⟨((-255,0,0),(0,252,39),(0,39,-252)),0,6,18⟩
/-- Rotation entry 5286 in the three-prime certificates modulo 17. -/
def o17x5286 : Panels.Entry := ⟨((-187,50,166),(-34,-250,37),(-170,-5,-190)),2,3,18⟩
/-- Rotation entry 5287 in the three-prime certificates modulo 17. -/
def o17x5287 : Panels.Entry := ⟨((-155,-170,110),(170,-34,187),(110,-187,-134)),2,6,2⟩
/-- Rotation entry 5288 in the three-prime certificates modulo 17. -/
def o17x5288 : Panels.Entry := ⟨((-197,50,154),(70,245,10),(-146,50,-203)),3,2,6⟩
/-- Rotation entry 5289 in the three-prime certificates modulo 17. -/
def o17x5289 : Panels.Entry := ⟨((-245,62,34),(10,-91,238),(70,230,85)),3,6,1⟩
/-- Rotation entry 5290 in the three-prime certificates modulo 17. -/
def o17x5290 : Panels.Entry := ⟨((-149,-82,-190),(118,-226,5),(170,85,-170)),4,1,7⟩
/-- Rotation entry 5291 in the three-prime certificates modulo 17. -/
def o17x5291 : Panels.Entry := ⟨((-155,110,170),(110,-134,187),(-170,-187,-34)),4,6,1⟩
/-- Rotation entry 5292 in the three-prime certificates modulo 17. -/
def o17x5292 : Panels.Entry := ⟨((-187,-50,-166),(34,-250,37),(-170,5,190)),3,2,18⟩
/-- Rotation entry 5293 in the three-prime certificates modulo 17. -/
def o17x5293 : Panels.Entry := ⟨((-5,-170,-190),(-110,-170,155),(-230,85,-70)),2,0,3⟩
/-- Rotation entry 5294 in the three-prime certificates modulo 17. -/
def o17x5294 : Panels.Entry := ⟨((-39,-252,0),(252,-39,0),(0,0,255)),0,1,1⟩
/-- Rotation entry 5295 in the three-prime certificates modulo 17. -/
def o17x5295 : Panels.Entry := ⟨((-85,170,-170),(238,85,-34),(34,-170,-187)),2,3,0⟩
/-- Rotation entry 5296 in the three-prime certificates modulo 17. -/
def o17x5296 : Panels.Entry := ⟨((-181,-58,170),(-142,194,-85),(-110,-155,-170)),1,1,1⟩
/-- Rotation entry 5297 in the three-prime certificates modulo 17. -/
def o17x5297 : Panels.Entry := ⟨((-181,58,170),(-142,-194,-85),(-110,155,-170)),3,4,4⟩
/-- Rotation entry 5298 in the three-prime certificates modulo 17. -/
def o17x5298 : Panels.Entry := ⟨((-5,-110,-230),(170,170,-85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 5299 in the three-prime certificates modulo 17. -/
def o17x5299 : Panels.Entry := ⟨((-245,10,-70),(-70,-70,235),(-10,245,70)),2,0,11⟩
/-- Rotation entry 5300 in the three-prime certificates modulo 17. -/
def o17x5300 : Panels.Entry := ⟨((155,-170,-110),(70,-85,230),(-190,-170,-5)),4,0,2⟩
/-- Rotation entry 5301 in the three-prime certificates modulo 17. -/
def o17x5301 : Panels.Entry := ⟨((-85,70,-230),(170,190,-5),(170,-155,-110)),4,0,18⟩
/-- Rotation entry 5302 in the three-prime certificates modulo 17. -/
def o17x5302 : Panels.Entry := ⟨((-235,-70,-70),(-14,-155,202),(-98,190,139)),1,3,8⟩
/-- Rotation entry 5303 in the three-prime certificates modulo 17. -/
def o17x5303 : Panels.Entry := ⟨((-5,-190,-170),(118,149,-170),(226,-82,85)),3,1,4⟩
/-- Rotation entry 5304 in the three-prime certificates modulo 17. -/
def o17x5304 : Panels.Entry := ⟨((-43,-26,-250),(226,107,-50),(110,-230,5)),3,4,12⟩
/-- Rotation entry 5305 in the three-prime certificates modulo 17. -/
def o17x5305 : Panels.Entry := ⟨((133,-190,-106),(-70,-155,190),(-206,-70,-133)),4,2,12⟩
/-- Rotation entry 5306 in the three-prime certificates modulo 17. -/
def o17x5306 : Panels.Entry := ⟨((-85,-170,170),(-230,110,-5),(-70,-155,-190)),3,0,11⟩
/-- Rotation entry 5307 in the three-prime certificates modulo 17. -/
def o17x5307 : Panels.Entry := ⟨((187,-170,-34),(-110,-155,170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 5308 in the three-prime certificates modulo 17. -/
def o17x5308 : Panels.Entry := ⟨((-155,-110,-170),(194,-142,-85),(-58,-181,170)),1,4,4⟩
/-- Rotation entry 5309 in the three-prime certificates modulo 17. -/
def o17x5309 : Panels.Entry := ⟨((-203,154,10),(146,197,-70),(-50,-50,-245)),1,4,11⟩
/-- Rotation entry 5310 in the three-prime certificates modulo 17. -/
def o17x5310 : Panels.Entry := ⟨((-197,146,70),(154,203,10),(-50,50,-245)),3,4,13⟩
/-- Rotation entry 5311 in the three-prime certificates modulo 17. -/
def o17x5311 : Panels.Entry := ⟨((-5,190,-170),(226,82,85),(118,-149,-170)),1,4,1⟩
/-- Rotation entry 5312 in the three-prime certificates modulo 17. -/
def o17x5312 : Panels.Entry := ⟨((155,-110,-170),(58,-181,170),(-194,-142,-85)),4,1,1⟩
/-- Rotation entry 5313 in the three-prime certificates modulo 17. -/
def o17x5313 : Panels.Entry := ⟨((-139,-190,98),(202,-155,-14),(70,70,235)),1,2,12⟩
/-- Rotation entry 5314 in the three-prime certificates modulo 17. -/
def o17x5314 : Panels.Entry := ⟨((-203,10,154),(-146,70,-197),(-50,-245,-50)),1,3,9⟩
/-- Rotation entry 5315 in the three-prime certificates modulo 17. -/
def o17x5315 : Panels.Entry := ⟨((-181,-110,142),(58,155,194),(170,-170,85)),4,2,9⟩
/-- Rotation entry 5316 in the three-prime certificates modulo 17. -/
def o17x5316 : Panels.Entry := ⟨((5,-190,170),(110,155,170),(-230,70,85)),1,0,1⟩
/-- Rotation entry 5317 in the three-prime certificates modulo 17. -/
def o17x5317 : Panels.Entry := ⟨((-187,50,166),(-170,-5,-190),(-34,-250,37)),2,3,18⟩
/-- Rotation entry 5318 in the three-prime certificates modulo 17. -/
def o17x5318 : Panels.Entry := ⟨((-85,-170,-170),(-230,110,5),(70,155,-190)),4,0,12⟩
/-- Rotation entry 5319 in the three-prime certificates modulo 17. -/
def o17x5319 : Panels.Entry := ⟨((-187,170,-34),(166,190,37),(50,5,-250)),1,3,5⟩
/-- Rotation entry 5320 in the three-prime certificates modulo 17. -/
def o17x5320 : Panels.Entry := ⟨((-203,-146,-50),(-10,-70,245),(-154,197,50)),1,4,15⟩
/-- Rotation entry 5321 in the three-prime certificates modulo 17. -/
def o17x5321 : Panels.Entry := ⟨((-85,230,70),(238,91,-10),(-34,62,-245)),2,4,18⟩
/-- Rotation entry 5322 in the three-prime certificates modulo 17. -/
def o17x5322 : Panels.Entry := ⟨((-203,50,-146),(154,50,-197),(-10,-245,-70)),3,3,14⟩
/-- Rotation entry 5323 in the three-prime certificates modulo 17. -/
def o17x5323 : Panels.Entry := ⟨((-91,238,-10),(230,85,-70),(-62,-34,-245)),3,4,2⟩
/-- Rotation entry 5324 in the three-prime certificates modulo 17. -/
def o17x5324 : Panels.Entry := ⟨((-187,34,-170),(166,-37,-190),(-50,-250,5)),4,1,8⟩
/-- Rotation entry 5325 in the three-prime certificates modulo 17. -/
def o17x5325 : Panels.Entry := ⟨((-245,-10,-70),(70,-70,-235),(-10,-245,70)),4,0,13⟩
/-- Rotation entry 5326 in the three-prime certificates modulo 17. -/
def o17x5326 : Panels.Entry := ⟨((-187,134,110),(-34,-187,170),(170,110,155)),1,1,17⟩
/-- Rotation entry 5327 in the three-prime certificates modulo 17. -/
def o17x5327 : Panels.Entry := ⟨((-155,190,70),(-14,-98,235),(202,139,70)),1,4,16⟩
/-- Rotation entry 5328 in the three-prime certificates modulo 17. -/
def o17x5328 : Panels.Entry := ⟨((-181,110,142),(58,-155,194),(170,170,85)),2,2,15⟩
/-- Rotation entry 5329 in the three-prime certificates modulo 17. -/
def o17x5329 : Panels.Entry := ⟨((-187,-170,-34),(110,-155,170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 5330 in the three-prime certificates modulo 17. -/
def o17x5330 : Panels.Entry := ⟨((-187,-50,166),(-34,250,37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 5331 in the three-prime certificates modulo 17. -/
def o17x5331 : Panels.Entry := ⟨((133,190,-106),(-70,155,190),(-206,70,-133)),2,2,14⟩
/-- Rotation entry 5332 in the three-prime certificates modulo 17. -/
def o17x5332 : Panels.Entry := ⟨((-197,-70,-146),(154,-10,-203),(50,-245,50)),3,2,15⟩
/-- Rotation entry 5333 in the three-prime certificates modulo 17. -/
def o17x5333 : Panels.Entry := ⟨((-133,206,-70),(-190,-70,155),(106,133,190)),1,1,6⟩
/-- Rotation entry 5334 in the three-prime certificates modulo 17. -/
def o17x5334 : Panels.Entry := ⟨((-63,120,-216),(216,135,12),(120,-180,-135)),0,3,15⟩
/-- Rotation entry 5335 in the three-prime certificates modulo 17. -/
def o17x5335 : Panels.Entry := ⟨((63,216,-120),(120,-135,-180),(-216,-12,-135)),0,4,12⟩
/-- Rotation entry 5336 in the three-prime certificates modulo 17. -/
def o17x5336 : Panels.Entry := ⟨((-149,82,-190),(118,226,5),(170,-85,-170)),2,4,5⟩
/-- Rotation entry 5337 in the three-prime certificates modulo 17. -/
def o17x5337 : Panels.Entry := ⟨((85,230,-70),(238,-70,59),(34,-85,-238)),4,2,17⟩
/-- Rotation entry 5338 in the three-prime certificates modulo 17. -/
def o17x5338 : Panels.Entry := ⟨((85,-70,-230),(-34,-245,62),(-238,10,-91)),3,3,17⟩
/-- Rotation entry 5339 in the three-prime certificates modulo 17. -/
def o17x5339 : Panels.Entry := ⟨((-43,-110,-226),(-250,-5,50),(-26,230,-107)),3,3,13⟩
/-- Rotation entry 5340 in the three-prime certificates modulo 17. -/
def o17x5340 : Panels.Entry := ⟨((-155,-110,170),(110,134,187),(-170,187,-34)),2,5,4⟩
/-- Rotation entry 5341 in the three-prime certificates modulo 17. -/
def o17x5341 : Panels.Entry := ⟨((-91,62,230),(-10,245,-70),(-238,-34,-85)),1,1,12⟩
/-- Rotation entry 5342 in the three-prime certificates modulo 17. -/
def o17x5342 : Panels.Entry := ⟨((5,-250,-50),(170,-34,187),(-190,-37,166)),2,6,12⟩
/-- Rotation entry 5343 in the three-prime certificates modulo 17. -/
def o17x5343 : Panels.Entry := ⟨((-59,-238,70),(238,-34,85),(-70,85,230)),3,4,3⟩
/-- Rotation entry 5344 in the three-prime certificates modulo 17. -/
def o17x5344 : Panels.Entry := ⟨((-5,-250,-50),(190,-37,166),(-170,-34,187)),3,6,13⟩
/-- Rotation entry 5345 in the three-prime certificates modulo 17. -/
def o17x5345 : Panels.Entry := ⟨((-197,-154,50),(146,-203,-50),(70,-10,245)),4,4,5⟩
/-- Rotation entry 5346 in the three-prime certificates modulo 17. -/
def o17x5346 : Panels.Entry := ⟨((-5,-170,190),(230,-85,-70),(110,170,155)),1,0,2⟩
/-- Rotation entry 5347 in the three-prime certificates modulo 17. -/
def o17x5347 : Panels.Entry := ⟨((-245,10,70),(-70,-70,-235),(10,-245,70)),1,0,12⟩
/-- Rotation entry 5348 in the three-prime certificates modulo 17. -/
def o17x5348 : Panels.Entry := ⟨((5,-50,250),(250,50,5),(-50,245,50)),4,0,16⟩
/-- Rotation entry 5349 in the three-prime certificates modulo 17. -/
def o17x5349 : Panels.Entry := ⟨((-225,72,96),(0,204,-153),(-120,-135,-180)),0,5,13⟩
/-- Rotation entry 5350 in the three-prime certificates modulo 17. -/
def o17x5350 : Panels.Entry := ⟨((85,-34,238),(-70,238,59),(-230,-85,70)),3,5,2⟩
/-- Rotation entry 5351 in the three-prime certificates modulo 17. -/
def o17x5351 : Panels.Entry := ⟨((135,-180,120),(120,180,135),(-180,-15,180)),0,0,10⟩
/-- Rotation entry 5352 in the three-prime certificates modulo 17. -/
def o17x5352 : Panels.Entry := ⟨((-155,-190,70),(-110,5,-230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 5353 in the three-prime certificates modulo 17. -/
def o17x5353 : Panels.Entry := ⟨((-107,-230,26),(-50,-5,-250),(226,-110,-43)),2,3,6⟩
/-- Rotation entry 5354 in the three-prime certificates modulo 17. -/
def o17x5354 : Panels.Entry := ⟨((-155,-58,194),(-170,170,-85),(110,181,142)),4,6,6⟩
/-- Rotation entry 5355 in the three-prime certificates modulo 17. -/
def o17x5355 : Panels.Entry := ⟨((-85,170,170),(-238,-34,-85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 5356 in the three-prime certificates modulo 17. -/
def o17x5356 : Panels.Entry := ⟨((135,180,120),(120,-180,135),(180,-15,-180)),0,0,16⟩
/-- Rotation entry 5357 in the three-prime certificates modulo 17. -/
def o17x5357 : Panels.Entry := ⟨((153,204,0),(180,-135,-120),(-96,72,-225)),0,1,6⟩
/-- Rotation entry 5358 in the three-prime certificates modulo 17. -/
def o17x5358 : Panels.Entry := ⟨((135,180,-120),(-72,-96,-225),(-204,153,0)),0,1,15⟩
/-- Rotation entry 5359 in the three-prime certificates modulo 17. -/
def o17x5359 : Panels.Entry := ⟨((-5,250,-50),(-230,-26,-107),(-110,43,226)),1,6,11⟩
/-- Rotation entry 5360 in the three-prime certificates modulo 17. -/
def o17x5360 : Panels.Entry := ⟨((149,170,118),(-82,-85,226),(190,-170,5)),2,3,2⟩
/-- Rotation entry 5361 in the three-prime certificates modulo 17. -/
def o17x5361 : Panels.Entry := ⟨((43,250,26),(110,5,-230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 5362 in the three-prime certificates modulo 17. -/
def o17x5362 : Panels.Entry := ⟨((245,50,-50),(70,-197,146),(10,154,203)),2,6,6⟩
/-- Rotation entry 5363 in the three-prime certificates modulo 17. -/
def o17x5363 : Panels.Entry := ⟨((-177,180,36),(36,-15,252),(180,180,-15)),0,3,12⟩
/-- Rotation entry 5364 in the three-prime certificates modulo 17. -/
def o17x5364 : Panels.Entry := ⟨((-153,180,-96),(-204,-135,72),(0,120,225)),0,3,18⟩
/-- Rotation entry 5365 in the three-prime certificates modulo 17. -/
def o17x5365 : Panels.Entry := ⟨((85,238,34),(230,-91,62),(70,10,-245)),1,5,8⟩
/-- Rotation entry 5366 in the three-prime certificates modulo 17. -/
def o17x5366 : Panels.Entry := ⟨((-59,238,-70),(-238,-34,85),(-70,-85,-230)),2,1,2⟩
/-- Rotation entry 5367 in the three-prime certificates modulo 17. -/
def o17x5367 : Panels.Entry := ⟨((149,82,-190),(-170,-85,-170),(-118,226,5)),3,1,8⟩
/-- Rotation entry 5368 in the three-prime certificates modulo 17. -/
def o17x5368 : Panels.Entry := ⟨((133,206,70),(106,-133,190),(190,-70,-155)),3,4,8⟩
/-- Rotation entry 5369 in the three-prime certificates modulo 17. -/
def o17x5369 : Panels.Entry := ⟨((-135,120,-180),(-180,-180,15),(-120,135,180)),0,0,12⟩
/-- Rotation entry 5370 in the three-prime certificates modulo 17. -/
def o17x5370 : Panels.Entry := ⟨((-187,170,34),(-166,-190,37),(50,5,250)),2,2,6⟩
/-- Rotation entry 5371 in the three-prime certificates modulo 17. -/
def o17x5371 : Panels.Entry := ⟨((5,254,22),(230,5,-110),(-110,22,-229)),2,5,9⟩
/-- Rotation entry 5372 in the three-prime certificates modulo 17. -/
def o17x5372 : Panels.Entry := ⟨((-149,170,118),(-190,-170,5),(-82,85,-226)),3,2,3⟩
/-- Rotation entry 5373 in the three-prime certificates modulo 17. -/
def o17x5373 : Panels.Entry := ⟨((-85,-70,230),(-34,-238,-85),(238,-59,70)),1,4,18⟩
/-- Rotation entry 5374 in the three-prime certificates modulo 17. -/
def o17x5374 : Panels.Entry := ⟨((-225,96,-72),(-120,-180,135),(0,153,204)),0,5,9⟩
/-- Rotation entry 5375 in the three-prime certificates modulo 17. -/
def o17x5375 : Panels.Entry := ⟨((85,226,-82),(-170,118,149),(170,5,190)),2,5,18⟩
/-- Rotation entry 5376 in the three-prime certificates modulo 17. -/
def o17x5376 : Panels.Entry := ⟨((5,230,110),(170,-85,170),(190,70,-155)),1,0,6⟩
/-- Rotation entry 5377 in the three-prime certificates modulo 17. -/
def o17x5377 : Panels.Entry := ⟨((43,250,-26),(226,-50,-107),(110,5,230)),1,2,16⟩
/-- Rotation entry 5378 in the three-prime certificates modulo 17. -/
def o17x5378 : Panels.Entry := ⟨((5,254,-22),(230,5,110),(110,-22,-229)),1,6,10⟩
/-- Rotation entry 5379 in the three-prime certificates modulo 17. -/
def o17x5379 : Panels.Entry := ⟨((85,226,82),(170,5,-190),(-170,118,-149)),1,6,17⟩
/-- Rotation entry 5380 in the three-prime certificates modulo 17. -/
def o17x5380 : Panels.Entry := ⟨((5,110,-230),(50,-226,-107),(-250,-43,-26)),2,6,8⟩
/-- Rotation entry 5381 in the three-prime certificates modulo 17. -/
def o17x5381 : Panels.Entry := ⟨((-5,254,-22),(110,22,229),(230,-5,-110)),4,6,15⟩
/-- Rotation entry 5382 in the three-prime certificates modulo 17. -/
def o17x5382 : Panels.Entry := ⟨((85,170,-170),(-230,5,-110),(-70,190,155)),3,0,16⟩
/-- Rotation entry 5383 in the three-prime certificates modulo 17. -/
def o17x5383 : Panels.Entry := ⟨((149,118,-170),(-190,-5,-170),(-82,226,85)),4,4,1⟩
/-- Rotation entry 5384 in the three-prime certificates modulo 17. -/
def o17x5384 : Panels.Entry := ⟨((-91,238,10),(-230,-85,-70),(-62,-34,245)),4,4,3⟩
/-- Rotation entry 5385 in the three-prime certificates modulo 17. -/
def o17x5385 : Panels.Entry := ⟨((85,170,170),(170,-170,85),(170,85,-170)),4,0,0⟩
/-- Rotation entry 5386 in the three-prime certificates modulo 17. -/
def o17x5386 : Panels.Entry := ⟨((-135,216,12),(120,63,216),(180,120,-135)),0,6,5⟩
/-- Rotation entry 5387 in the three-prime certificates modulo 17. -/
def o17x5387 : Panels.Entry := ⟨((135,120,-180),(204,0,153),(72,-225,-96)),0,3,13⟩
/-- Rotation entry 5388 in the three-prime certificates modulo 17. -/
def o17x5388 : Panels.Entry := ⟨((39,252,0),(0,0,-255),(252,-39,0)),0,1,1⟩
/-- Rotation entry 5389 in the three-prime certificates modulo 17. -/
def o17x5389 : Panels.Entry := ⟨((155,110,-170),(190,-5,170),(70,-230,-85)),2,0,4⟩
/-- Rotation entry 5390 in the three-prime certificates modulo 17. -/
def o17x5390 : Panels.Entry := ⟨((181,142,-110),(170,-85,170),(58,-194,-155)),1,4,14⟩
/-- Rotation entry 5391 in the three-prime certificates modulo 17. -/
def o17x5391 : Panels.Entry := ⟨((-187,-34,-170),(-134,187,110),(110,170,-155)),2,4,3⟩
/-- Rotation entry 5392 in the three-prime certificates modulo 17. -/
def o17x5392 : Panels.Entry := ⟨((187,-34,-170),(-134,-187,-110),(-110,170,-155)),3,1,2⟩
/-- Rotation entry 5393 in the three-prime certificates modulo 17. -/
def o17x5393 : Panels.Entry := ⟨((-37,190,-166),(-250,-5,50),(-34,-170,-187)),3,2,13⟩
/-- Rotation entry 5394 in the three-prime certificates modulo 17. -/
def o17x5394 : Panels.Entry := ⟨((-133,-106,-190),(-70,-190,155),(-206,133,70)),1,4,10⟩
/-- Rotation entry 5395 in the three-prime certificates modulo 17. -/
def o17x5395 : Panels.Entry := ⟨((155,-70,-190),(-110,-230,-5),(-170,85,-170)),1,0,14⟩
/-- Rotation entry 5396 in the three-prime certificates modulo 17. -/
def o17x5396 : Panels.Entry := ⟨((-85,170,-170),(194,-58,-155),(-142,-181,-110)),2,1,14⟩
/-- Rotation entry 5397 in the three-prime certificates modulo 17. -/
def o17x5397 : Panels.Entry := ⟨((-5,250,50),(250,-5,50),(50,50,-245)),2,0,12⟩
/-- Rotation entry 5398 in the three-prime certificates modulo 17. -/
def o17x5398 : Panels.Entry := ⟨((15,252,-36),(180,-36,-177),(-180,-15,-180)),0,6,9⟩
/-- Rotation entry 5399 in the three-prime certificates modulo 17. -/
def o17x5399 : Panels.Entry := ⟨((-107,226,-50),(26,-43,-250),(230,110,5)),1,4,13⟩
/-- Rotation entry 5400 in the three-prime certificates modulo 17. -/
def o17x5400 : Panels.Entry := ⟨((-37,250,-34),(190,5,-170),(-166,-50,-187)),3,3,1⟩
/-- Rotation entry 5401 in the three-prime certificates modulo 17. -/
def o17x5401 : Panels.Entry := ⟨((225,120,0),(-72,135,-204),(-96,180,153)),0,3,1⟩
/-- Rotation entry 5402 in the three-prime certificates modulo 17. -/
def o17x5402 : Panels.Entry := ⟨((155,190,-70),(-190,106,-133),(-70,133,206)),3,6,10⟩
/-- Rotation entry 5403 in the three-prime certificates modulo 17. -/
def o17x5403 : Panels.Entry := ⟨((85,238,-34),(-230,91,62),(70,10,245)),2,6,7⟩
/-- Rotation entry 5404 in the three-prime certificates modulo 17. -/
def o17x5404 : Panels.Entry := ⟨((-187,-34,170),(-110,-170,-155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 5405 in the three-prime certificates modulo 17. -/
def o17x5405 : Panels.Entry := ⟨((235,70,70),(-14,202,-155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 5406 in the three-prime certificates modulo 17. -/
def o17x5406 : Panels.Entry := ⟨((-85,170,-170),(-70,-190,-155),(-230,-5,110)),2,0,9⟩
/-- Rotation entry 5407 in the three-prime certificates modulo 17. -/
def o17x5407 : Panels.Entry := ⟨((155,170,110),(-58,170,-181),(-194,85,142)),1,3,3⟩
/-- Rotation entry 5408 in the three-prime certificates modulo 17. -/
def o17x5408 : Panels.Entry := ⟨((5,230,-110),(-254,-5,-22),(22,-110,-229)),2,2,5⟩
/-- Rotation entry 5409 in the three-prime certificates modulo 17. -/
def o17x5409 : Panels.Entry := ⟨((-85,-194,-142),(170,58,-181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 5410 in the three-prime certificates modulo 17. -/
def o17x5410 : Panels.Entry := ⟨((-43,-110,226),(-250,-5,-50),(26,-230,-107)),4,2,14⟩
/-- Rotation entry 5411 in the three-prime certificates modulo 17. -/
def o17x5411 : Panels.Entry := ⟨((197,-146,70),(154,203,-10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 5412 in the three-prime certificates modulo 17. -/
def o17x5412 : Panels.Entry := ⟨((245,-50,-50),(70,197,146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 5413 in the three-prime certificates modulo 17. -/
def o17x5413 : Panels.Entry := ⟨((153,-96,-180),(204,72,135),(0,-225,120)),0,1,18⟩
/-- Rotation entry 5414 in the three-prime certificates modulo 17. -/
def o17x5414 : Panels.Entry := ⟨((-139,-202,-70),(-190,155,-70),(98,14,-235)),1,1,7⟩
/-- Rotation entry 5415 in the three-prime certificates modulo 17. -/
def o17x5415 : Panels.Entry := ⟨((149,-82,-190),(-170,85,-170),(-118,-226,5)),1,4,6⟩
/-- Rotation entry 5416 in the three-prime certificates modulo 17. -/
def o17x5416 : Panels.Entry := ⟨((203,-146,50),(-10,70,245),(-154,-197,50)),3,1,9⟩
/-- Rotation entry 5417 in the three-prime certificates modulo 17. -/
def o17x5417 : Panels.Entry := ⟨((5,-170,-190),(118,170,-149),(226,-85,82)),3,3,2⟩
/-- Rotation entry 5418 in the three-prime certificates modulo 17. -/
def o17x5418 : Panels.Entry := ⟨((-59,-238,-70),(-238,34,85),(-70,85,-230)),4,4,2⟩
/-- Rotation entry 5419 in the three-prime certificates modulo 17. -/
def o17x5419 : Panels.Entry := ⟨((59,-238,-70),(238,34,85),(-70,-85,230)),1,1,3⟩
/-- Rotation entry 5420 in the three-prime certificates modulo 17. -/
def o17x5420 : Panels.Entry := ⟨((-197,-50,154),(-146,-50,-203),(70,-245,10)),1,2,8⟩
/-- Rotation entry 5421 in the three-prime certificates modulo 17. -/
def o17x5421 : Panels.Entry := ⟨((85,34,238),(70,238,-59),(-230,85,70)),1,6,2⟩
/-- Rotation entry 5422 in the three-prime certificates modulo 17. -/
def o17x5422 : Panels.Entry := ⟨((5,-254,22),(230,-5,-110),(-110,-22,-229)),4,6,15⟩
/-- Rotation entry 5423 in the three-prime certificates modulo 17. -/
def o17x5423 : Panels.Entry := ⟨((85,-226,-82),(-170,-118,149),(170,-5,190)),4,6,17⟩
/-- Rotation entry 5424 in the three-prime certificates modulo 17. -/
def o17x5424 : Panels.Entry := ⟨((85,-170,-170),(226,118,-5),(82,-149,190)),1,1,10⟩
/-- Rotation entry 5425 in the three-prime certificates modulo 17. -/
def o17x5425 : Panels.Entry := ⟨((5,-250,50),(190,37,166),(-170,34,187)),1,5,11⟩
/-- Rotation entry 5426 in the three-prime certificates modulo 17. -/
def o17x5426 : Panels.Entry := ⟨((43,-250,-26),(226,50,-107),(110,-5,230)),3,2,10⟩
/-- Rotation entry 5427 in the three-prime certificates modulo 17. -/
def o17x5427 : Panels.Entry := ⟨((-15,-252,-36),(180,15,-180),(180,-36,177)),0,5,10⟩
/-- Rotation entry 5428 in the three-prime certificates modulo 17. -/
def o17x5428 : Panels.Entry := ⟨((-187,-110,-134),(-170,155,110),(34,170,-187)),4,3,18⟩
/-- Rotation entry 5429 in the three-prime certificates modulo 17. -/
def o17x5429 : Panels.Entry := ⟨((85,-238,-34),(70,59,-238),(230,70,85)),4,5,4⟩
/-- Rotation entry 5430 in the three-prime certificates modulo 17. -/
def o17x5430 : Panels.Entry := ⟨((85,-82,-226),(170,-149,118),(-170,-190,5)),4,5,18⟩
/-- Rotation entry 5431 in the three-prime certificates modulo 17. -/
def o17x5431 : Panels.Entry := ⟨((5,-110,-230),(-170,170,-85),(190,155,-70)),4,0,6⟩
/-- Rotation entry 5432 in the three-prime certificates modulo 17. -/
def o17x5432 : Panels.Entry := ⟨((-245,-50,50),(-10,203,154),(-70,146,-197)),2,5,6⟩
/-- Rotation entry 5433 in the three-prime certificates modulo 17. -/
def o17x5433 : Panels.Entry := ⟨((-5,50,-250),(230,-107,-26),(-110,-226,-43)),4,5,16⟩
/-- Rotation entry 5434 in the three-prime certificates modulo 17. -/
def o17x5434 : Panels.Entry := ⟨((39,-252,0),(0,0,-255),(252,39,0)),0,4,4⟩
/-- Rotation entry 5435 in the three-prime certificates modulo 17. -/
def o17x5435 : Panels.Entry := ⟨((15,-180,-180),(-36,177,-180),(252,36,-15)),0,1,8⟩
/-- Rotation entry 5436 in the three-prime certificates modulo 17. -/
def o17x5436 : Panels.Entry := ⟨((-37,-190,-166),(-250,5,50),(-34,170,-187)),1,2,11⟩
/-- Rotation entry 5437 in the three-prime certificates modulo 17. -/
def o17x5437 : Panels.Entry := ⟨((187,34,-170),(-134,187,-110),(-110,-170,-155)),1,4,2⟩
/-- Rotation entry 5438 in the three-prime certificates modulo 17. -/
def o17x5438 : Panels.Entry := ⟨((107,26,-230),(226,43,110),(50,-250,-5)),2,1,6⟩
/-- Rotation entry 5439 in the three-prime certificates modulo 17. -/
def o17x5439 : Panels.Entry := ⟨((139,-98,-190),(70,235,-70),(202,-14,155)),2,1,16⟩
/-- Rotation entry 5440 in the three-prime certificates modulo 17. -/
def o17x5440 : Panels.Entry := ⟨((187,-170,34),(-170,-170,85),(-34,-85,-238)),1,3,0⟩
/-- Rotation entry 5441 in the three-prime certificates modulo 17. -/
def o17x5441 : Panels.Entry := ⟨((149,-118,-170),(-82,-226,85),(-190,5,-170)),2,1,4⟩
/-- Rotation entry 5442 in the three-prime certificates modulo 17. -/
def o17x5442 : Panels.Entry := ⟨((-155,70,-190),(-70,206,133),(190,133,-106)),2,5,13⟩
/-- Rotation entry 5443 in the three-prime certificates modulo 17. -/
def o17x5443 : Panels.Entry := ⟨((-85,-230,-70),(-238,91,-10),(34,62,-245)),3,1,18⟩
/-- Rotation entry 5444 in the three-prime certificates modulo 17. -/
def o17x5444 : Panels.Entry := ⟨((149,-190,-82),(118,-5,226),(-170,-170,85)),1,3,7⟩
/-- Rotation entry 5445 in the three-prime certificates modulo 17. -/
def o17x5445 : Panels.Entry := ⟨((-107,-226,-50),(26,43,-250),(230,-110,5)),3,1,11⟩
/-- Rotation entry 5446 in the three-prime certificates modulo 17. -/
def o17x5446 : Panels.Entry := ⟨((133,-190,106),(70,155,190),(-206,-70,133)),3,3,11⟩
/-- Rotation entry 5447 in the three-prime certificates modulo 17. -/
def o17x5447 : Panels.Entry := ⟨((5,-230,-110),(-254,5,-22),(22,110,-229)),4,2,7⟩
/-- Rotation entry 5448 in the three-prime certificates modulo 17. -/
def o17x5448 : Panels.Entry := ⟨((-181,142,110),(-58,-194,155),(170,85,170)),3,1,12⟩
/-- Rotation entry 5449 in the three-prime certificates modulo 17. -/
def o17x5449 : Panels.Entry := ⟨((-5,254,22),(-110,-22,229),(230,-5,110)),3,5,16⟩
/-- Rotation entry 5450 in the three-prime certificates modulo 17. -/
def o17x5450 : Panels.Entry := ⟨((5,110,230),(22,229,-110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 5451 in the three-prime certificates modulo 17. -/
def o17x5451 : Panels.Entry := ⟨((-43,-226,110),(250,-50,-5),(26,107,230)),1,4,9⟩
/-- Rotation entry 5452 in the three-prime certificates modulo 17. -/
def o17x5452 : Panels.Entry := ⟨((85,-226,82),(170,-5,-190),(170,118,149)),3,5,18⟩
/-- Rotation entry 5453 in the three-prime certificates modulo 17. -/
def o17x5453 : Panels.Entry := ⟨((235,-70,-70),(-14,155,-202),(98,190,139)),4,2,5⟩
/-- Rotation entry 5454 in the three-prime certificates modulo 17. -/
def o17x5454 : Panels.Entry := ⟨((-181,-142,110),(-58,194,155),(170,-85,170)),1,4,14⟩
/-- Rotation entry 5455 in the three-prime certificates modulo 17. -/
def o17x5455 : Panels.Entry := ⟨((-155,14,202),(-190,-98,-139),(70,-235,70)),3,5,9⟩
/-- Rotation entry 5456 in the three-prime certificates modulo 17. -/
def o17x5456 : Panels.Entry := ⟨((-135,-72,204),(-120,225,0),(-180,-96,-153)),0,5,1⟩
/-- Rotation entry 5457 in the three-prime certificates modulo 17. -/
def o17x5457 : Panels.Entry := ⟨((5,-170,190),(-250,34,37),(-50,-187,-166)),4,5,3⟩
/-- Rotation entry 5458 in the three-prime certificates modulo 17. -/
def o17x5458 : Panels.Entry := ⟨((85,-170,170),(-226,5,118),(-82,-190,-149)),2,3,14⟩
/-- Rotation entry 5459 in the three-prime certificates modulo 17. -/
def o17x5459 : Panels.Entry := ⟨((-235,-98,-14),(70,-139,-202),(70,-190,155)),4,5,15⟩
/-- Rotation entry 5460 in the three-prime certificates modulo 17. -/
def o17x5460 : Panels.Entry := ⟨((5,170,190),(50,-187,166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 5461 in the three-prime certificates modulo 17. -/
def o17x5461 : Panels.Entry := ⟨((-235,98,-14),(-70,-139,202),(70,190,155)),2,6,9⟩
/-- Rotation entry 5462 in the three-prime certificates modulo 17. -/
def o17x5462 : Panels.Entry := ⟨((-85,-238,-34),(230,-70,-85),(70,-59,238)),1,5,1⟩
/-- Rotation entry 5463 in the three-prime certificates modulo 17. -/
def o17x5463 : Panels.Entry := ⟨((-5,50,250),(110,226,-43),(-230,107,-26)),3,6,15⟩
/-- Rotation entry 5464 in the three-prime certificates modulo 17. -/
def o17x5464 : Panels.Entry := ⟨((-139,70,202),(-190,70,-155),(-98,-235,14)),4,3,7⟩
/-- Rotation entry 5465 in the three-prime certificates modulo 17. -/
def o17x5465 : Panels.Entry := ⟨((-155,110,170),(-110,134,-187),(-170,-187,-34)),4,6,1⟩
/-- Rotation entry 5466 in the three-prime certificates modulo 17. -/
def o17x5466 : Panels.Entry := ⟨((-149,-170,118),(-190,170,5),(-82,-85,-226)),1,2,3⟩
/-- Rotation entry 5467 in the three-prime certificates modulo 17. -/
def o17x5467 : Panels.Entry := ⟨((-85,-70,-230),(-170,190,5),(170,155,-110)),2,0,17⟩
/-- Rotation entry 5468 in the three-prime certificates modulo 17. -/
def o17x5468 : Panels.Entry := ⟨((181,-58,-170),(-142,-194,-85),(-110,155,-170)),3,4,4⟩
/-- Rotation entry 5469 in the three-prime certificates modulo 17. -/
def o17x5469 : Panels.Entry := ⟨((85,170,-170),(-142,181,110),(194,58,155)),3,4,11⟩
/-- Rotation entry 5470 in the three-prime certificates modulo 17. -/
def o17x5470 : Panels.Entry := ⟨((-43,-26,-250),(-226,-107,50),(110,-230,5)),3,4,12⟩
/-- Rotation entry 5471 in the three-prime certificates modulo 17. -/
def o17x5471 : Panels.Entry := ⟨((5,-50,-250),(-170,-187,34),(-190,166,-37)),3,5,15⟩
/-- Rotation entry 5472 in the three-prime certificates modulo 17. -/
def o17x5472 : Panels.Entry := ⟨((-153,204,0),(180,135,120),(96,72,-225)),0,4,7⟩
/-- Rotation entry 5473 in the three-prime certificates modulo 17. -/
def o17x5473 : Panels.Entry := ⟨((-85,194,-142),(-170,58,181),(170,155,110)),1,6,18⟩
/-- Rotation entry 5474 in the three-prime certificates modulo 17. -/
def o17x5474 : Panels.Entry := ⟨((-5,-50,-250),(170,-187,34),(-190,-166,37)),2,5,10⟩
/-- Rotation entry 5475 in the three-prime certificates modulo 17. -/
def o17x5475 : Panels.Entry := ⟨((-155,202,14),(190,139,98),(70,70,-235)),2,6,11⟩
/-- Rotation entry 5476 in the three-prime certificates modulo 17. -/
def o17x5476 : Panels.Entry := ⟨((85,70,-230),(-170,-155,-110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 5477 in the three-prime certificates modulo 17. -/
def o17x5477 : Panels.Entry := ⟨((-107,226,-50),(-230,-110,-5),(-26,43,250)),1,4,13⟩
/-- Rotation entry 5478 in the three-prime certificates modulo 17. -/
def o17x5478 : Panels.Entry := ⟨((5,-190,-170),(-230,70,-85),(110,155,-170)),2,0,1⟩
/-- Rotation entry 5479 in the three-prime certificates modulo 17. -/
def o17x5479 : Panels.Entry := ⟨((85,-170,-170),(-82,-190,149),(-226,5,-118)),1,2,13⟩
/-- Rotation entry 5480 in the three-prime certificates modulo 17. -/
def o17x5480 : Panels.Entry := ⟨((-85,-34,-238),(-70,245,-10),(230,62,-91)),1,6,8⟩
/-- Rotation entry 5481 in the three-prime certificates modulo 17. -/
def o17x5481 : Panels.Entry := ⟨((5,50,-250),(-170,187,34),(-190,-166,-37)),1,6,9⟩
/-- Rotation entry 5482 in the three-prime certificates modulo 17. -/
def o17x5482 : Panels.Entry := ⟨((-139,-98,-190),(-70,235,-70),(202,14,-155)),3,4,9⟩
/-- Rotation entry 5483 in the three-prime certificates modulo 17. -/
def o17x5483 : Panels.Entry := ⟨((-15,-180,-180),(-36,-177,180),(-252,36,-15)),0,4,5⟩
/-- Rotation entry 5484 in the three-prime certificates modulo 17. -/
def o17x5484 : Panels.Entry := ⟨((-155,-190,-70),(-190,106,133),(-70,133,-206)),4,5,9⟩
/-- Rotation entry 5485 in the three-prime certificates modulo 17. -/
def o17x5485 : Panels.Entry := ⟨((-5,110,-230),(-50,-226,-107),(-250,43,26)),3,6,5⟩
/-- Rotation entry 5486 in the three-prime certificates modulo 17. -/
def o17x5486 : Panels.Entry := ⟨((155,194,-58),(110,-142,-181),(-170,85,-170)),1,5,6⟩
/-- Rotation entry 5487 in the three-prime certificates modulo 17. -/
def o17x5487 : Panels.Entry := ⟨((-85,238,-34),(230,70,-85),(-70,-59,-238)),3,6,4⟩
/-- Rotation entry 5488 in the three-prime certificates modulo 17. -/
def o17x5488 : Panels.Entry := ⟨((225,0,-120),(72,-204,135),(-96,-153,-180)),0,1,3⟩
/-- Rotation entry 5489 in the three-prime certificates modulo 17. -/
def o17x5489 : Panels.Entry := ⟨((181,58,-170),(-142,194,-85),(-110,-155,-170)),1,1,1⟩
/-- Rotation entry 5490 in the three-prime certificates modulo 17. -/
def o17x5490 : Panels.Entry := ⟨((-43,26,-250),(-226,107,50),(110,230,5)),1,1,14⟩
/-- Rotation entry 5491 in the three-prime certificates modulo 17. -/
def o17x5491 : Panels.Entry := ⟨((5,-22,-254),(-110,229,-22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 5492 in the three-prime certificates modulo 17. -/
def o17x5492 : Panels.Entry := ⟨((85,-34,-238),(-70,238,-59),(230,85,70)),4,6,3⟩
/-- Rotation entry 5493 in the three-prime certificates modulo 17. -/
def o17x5493 : Panels.Entry := ⟨((-85,-194,-142),(-170,-58,181),(170,-155,110)),3,5,17⟩
/-- Rotation entry 5494 in the three-prime certificates modulo 17. -/
def o17x5494 : Panels.Entry := ⟨((133,-106,-190),(-70,190,-155),(206,133,70)),4,1,15⟩
/-- Rotation entry 5495 in the three-prime certificates modulo 17. -/
def o17x5495 : Panels.Entry := ⟨((-37,-34,-250),(-166,-187,50),(190,-170,-5)),1,4,3⟩
/-- Rotation entry 5496 in the three-prime certificates modulo 17. -/
def o17x5496 : Panels.Entry := ⟨((5,50,-250),(190,166,37),(170,-187,-34)),1,6,9⟩
/-- Rotation entry 5497 in the three-prime certificates modulo 17. -/
def o17x5497 : Panels.Entry := ⟨((37,34,-250),(190,-170,5),(166,187,50)),2,4,2⟩
/-- Rotation entry 5498 in the three-prime certificates modulo 17. -/
def o17x5498 : Panels.Entry := ⟨((85,34,-238),(230,-85,70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 5499 in the three-prime certificates modulo 17. -/
def o17x5499 : Panels.Entry := ⟨((5,-22,-254),(110,-229,22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 5500 in the three-prime certificates modulo 17. -/
def o17x5500 : Panels.Entry := ⟨((85,82,-226),(170,149,118),(170,-190,-5)),2,6,17⟩
/-- Rotation entry 5501 in the three-prime certificates modulo 17. -/
def o17x5501 : Panels.Entry := ⟨((85,-34,-238),(230,85,70),(-70,238,-59)),4,6,3⟩
/-- Rotation entry 5502 in the three-prime certificates modulo 17. -/
def o17x5502 : Panels.Entry := ⟨((229,22,-110),(22,-254,-5),(-110,-5,-230)),1,1,16⟩
/-- Rotation entry 5503 in the three-prime certificates modulo 17. -/
def o17x5503 : Panels.Entry := ⟨((187,166,-50),(170,-190,5),(-34,-37,-250)),1,1,18⟩
/-- Rotation entry 5504 in the three-prime certificates modulo 17. -/
def o17x5504 : Panels.Entry := ⟨((37,-34,-250),(190,170,5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 5505 in the three-prime certificates modulo 17. -/
def o17x5505 : Panels.Entry := ⟨((135,-120,-180),(-216,-63,-120),(12,216,-135)),0,1,11⟩
/-- Rotation entry 5506 in the three-prime certificates modulo 17. -/
def o17x5506 : Panels.Entry := ⟨((-37,34,-250),(-166,187,50),(190,170,-5)),3,1,3⟩
/-- Rotation entry 5507 in the three-prime certificates modulo 17. -/
def o17x5507 : Panels.Entry := ⟨((85,-194,-142),(-170,-155,110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 5508 in the three-prime certificates modulo 17. -/
def o17x5508 : Panels.Entry := ⟨((5,22,-254),(110,229,22),(230,-110,-5)),4,5,12⟩
/-- Rotation entry 5509 in the three-prime certificates modulo 17. -/
def o17x5509 : Panels.Entry := ⟨((135,-180,-120),(72,-96,225),(-204,-153,0)),0,4,9⟩
/-- Rotation entry 5510 in the three-prime certificates modulo 17. -/
def o17x5510 : Panels.Entry := ⟨((-155,-58,-194),(110,181,-142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 5511 in the three-prime certificates modulo 17. -/
def o17x5511 : Panels.Entry := ⟨((187,170,-34),(-170,170,-85),(34,-85,-238)),4,2,0⟩
/-- Rotation entry 5512 in the three-prime certificates modulo 17. -/
def o17x5512 : Panels.Entry := ⟨((225,0,120),(0,-255,0),(-120,0,225)),0,0,2⟩
/-- Rotation entry 5513 in the three-prime certificates modulo 17. -/
def o17x5513 : Panels.Entry := ⟨((255,0,0),(0,-225,-120),(0,-120,225)),0,0,17⟩
/-- Rotation entry 5514 in the three-prime certificates modulo 17. -/
def o17x5514 : Panels.Entry := ⟨((245,50,-50),(-50,-5,-250),(50,-250,-5)),2,0,6⟩
/-- Rotation entry 5515 in the three-prime certificates modulo 17. -/
def o17x5515 : Panels.Entry := ⟨((5,250,50),(-50,50,-245),(250,5,-50)),3,0,13⟩
/-- Rotation entry 5516 in the three-prime certificates modulo 17. -/
def o17x5516 : Panels.Entry := ⟨((245,10,-70),(-70,70,-235),(-10,-245,-70)),3,0,14⟩
/-- Rotation entry 5517 in the three-prime certificates modulo 17. -/
def o17x5517 : Panels.Entry := ⟨((235,-70,-70),(-70,-245,10),(70,-10,245)),4,0,5⟩
/-- Rotation entry 5518 in the three-prime certificates modulo 17. -/
def o17x5518 : Panels.Entry := ⟨((245,70,10),(-10,70,-245),(70,-235,-70)),4,0,10⟩
/-- Rotation entry 5519 in the three-prime certificates modulo 17. -/
def o17x5519 : Panels.Entry := ⟨((133,106,190),(-206,133,70),(70,190,-155)),1,4,10⟩
/-- Rotation entry 5520 in the three-prime certificates modulo 17. -/
def o17x5520 : Panels.Entry := ⟨((-5,-50,250),(-170,187,34),(190,166,37)),1,6,9⟩
/-- Rotation entry 5521 in the three-prime certificates modulo 17. -/
def o17x5521 : Panels.Entry := ⟨((149,-190,82),(-118,5,226),(170,170,85)),2,2,8⟩
/-- Rotation entry 5522 in the three-prime certificates modulo 17. -/
def o17x5522 : Panels.Entry := ⟨((197,50,154),(-146,-50,203),(-70,245,10)),2,3,7⟩
/-- Rotation entry 5523 in the three-prime certificates modulo 17. -/
def o17x5523 : Panels.Entry := ⟨((85,238,-34),(-70,-10,-245),(230,-91,-62)),2,6,7⟩
/-- Rotation entry 5524 in the three-prime certificates modulo 17. -/
def o17x5524 : Panels.Entry := ⟨((85,142,194),(-170,-110,155),(170,-181,58)),2,6,18⟩
/-- Rotation entry 5525 in the three-prime certificates modulo 17. -/
def o17x5525 : Panels.Entry := ⟨((107,226,50),(26,43,-250),(230,-110,5)),3,1,11⟩
/-- Rotation entry 5526 in the three-prime certificates modulo 17. -/
def o17x5526 : Panels.Entry := ⟨((91,230,-62),(10,-70,-245),(238,-85,34)),3,2,9⟩
/-- Rotation entry 5527 in the three-prime certificates modulo 17. -/
def o17x5527 : Panels.Entry := ⟨((139,98,190),(-202,-14,155),(-70,235,-70)),3,4,9⟩
/-- Rotation entry 5528 in the three-prime certificates modulo 17. -/
def o17x5528 : Panels.Entry := ⟨((43,26,250),(-110,230,-5),(226,107,-50)),3,4,12⟩
/-- Rotation entry 5529 in the three-prime certificates modulo 17. -/
def o17x5529 : Panels.Entry := ⟨((59,70,238),(-238,85,34),(70,230,-85)),4,3,1⟩
/-- Rotation entry 5530 in the three-prime certificates modulo 17. -/
def o17x5530 : Panels.Entry := ⟨((5,-50,250),(-190,166,37),(170,187,34)),4,6,16⟩
/-- Rotation entry 5531 in the three-prime certificates modulo 17. -/
def o17x5531 : Panels.Entry := ⟨((-85,170,170),(-170,85,-170),(170,170,-85)),1,0,0⟩
/-- Rotation entry 5532 in the three-prime certificates modulo 17. -/
def o17x5532 : Panels.Entry := ⟨((135,-180,120),(-180,-15,180),(120,180,135)),0,0,10⟩
/-- Rotation entry 5533 in the three-prime certificates modulo 17. -/
def o17x5533 : Panels.Entry := ⟨((-135,120,180),(-120,135,-180),(180,180,15)),0,0,11⟩
/-- Rotation entry 5534 in the three-prime certificates modulo 17. -/
def o17x5534 : Panels.Entry := ⟨((135,180,120),(-120,180,-135),(180,-15,-180)),0,0,16⟩
/-- Rotation entry 5535 in the three-prime certificates modulo 17. -/
def o17x5535 : Panels.Entry := ⟨((-5,250,50),(-250,5,-50),(50,50,-245)),2,0,12⟩
/-- Rotation entry 5536 in the three-prime certificates modulo 17. -/
def o17x5536 : Panels.Entry := ⟨((155,-110,170),(-70,-230,-85),(-190,-5,170)),3,0,1⟩
/-- Rotation entry 5537 in the three-prime certificates modulo 17. -/
def o17x5537 : Panels.Entry := ⟨((245,70,-10),(70,-235,70),(-10,70,245)),3,0,9⟩
/-- Rotation entry 5538 in the three-prime certificates modulo 17. -/
def o17x5538 : Panels.Entry := ⟨((-15,180,180),(-252,-36,15),(-36,177,-180)),0,1,8⟩
/-- Rotation entry 5539 in the three-prime certificates modulo 17. -/
def o17x5539 : Panels.Entry := ⟨((255,0,0),(0,204,-153),(0,-153,-204)),0,5,0⟩
/-- Rotation entry 5540 in the three-prime certificates modulo 17. -/
def o17x5540 : Panels.Entry := ⟨((85,34,238),(-170,-170,85),(-170,187,34)),1,6,0⟩
/-- Rotation entry 5541 in the three-prime certificates modulo 17. -/
def o17x5541 : Panels.Entry := ⟨((85,-170,170),(-34,170,187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 5542 in the three-prime certificates modulo 17. -/
def o17x5542 : Panels.Entry := ⟨((135,-120,180),(12,216,135),(216,63,-120)),0,1,12⟩
/-- Rotation entry 5543 in the three-prime certificates modulo 17. -/
def o17x5543 : Panels.Entry := ⟨((5,110,230),(22,229,-110),(254,-22,5)),1,4,7⟩
/-- Rotation entry 5544 in the three-prime certificates modulo 17. -/
def o17x5544 : Panels.Entry := ⟨((203,10,-154),(-146,-70,-197),(50,-245,50)),3,3,15⟩
/-- Rotation entry 5545 in the three-prime certificates modulo 17. -/
def o17x5545 : Panels.Entry := ⟨((-15,180,-180),(36,-177,-180),(252,36,15)),0,1,7⟩
/-- Rotation entry 5546 in the three-prime certificates modulo 17. -/
def o17x5546 : Panels.Entry := ⟨((153,-204,0),(96,72,225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 5547 in the three-prime certificates modulo 17. -/
def o17x5547 : Panels.Entry := ⟨((5,-110,230),(-22,229,110),(254,22,5)),3,1,5⟩
/-- Rotation entry 5548 in the three-prime certificates modulo 17. -/
def o17x5548 : Panels.Entry := ⟨((153,96,180),(0,-225,120),(-204,72,135)),0,4,18⟩
/-- Rotation entry 5549 in the three-prime certificates modulo 17. -/
def o17x5549 : Panels.Entry := ⟨((85,70,-230),(-238,-10,-91),(34,-245,-62)),1,3,18⟩
/-- Rotation entry 5550 in the three-prime certificates modulo 17. -/
def o17x5550 : Panels.Entry := ⟨((235,70,70),(14,-202,155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 5551 in the three-prime certificates modulo 17. -/
def o17x5551 : Panels.Entry := ⟨((139,202,-70),(190,-155,-70),(98,14,235)),2,1,8⟩
/-- Rotation entry 5552 in the three-prime certificates modulo 17. -/
def o17x5552 : Panels.Entry := ⟨((187,-34,-170),(-166,37,-190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 5553 in the three-prime certificates modulo 17. -/
def o17x5553 : Panels.Entry := ⟨((5,190,170),(-230,-70,85),(-110,155,-170)),3,0,4⟩
/-- Rotation entry 5554 in the three-prime certificates modulo 17. -/
def o17x5554 : Panels.Entry := ⟨((107,26,230),(50,-250,5),(-226,-43,110)),1,1,5⟩
/-- Rotation entry 5555 in the three-prime certificates modulo 17. -/
def o17x5555 : Panels.Entry := ⟨((235,70,-70),(70,-245,-10),(70,10,245)),2,0,7⟩
/-- Rotation entry 5556 in the three-prime certificates modulo 17. -/
def o17x5556 : Panels.Entry := ⟨((245,-70,10),(-70,-235,70),(10,70,245)),2,0,16⟩
/-- Rotation entry 5557 in the three-prime certificates modulo 17. -/
def o17x5557 : Panels.Entry := ⟨((225,120,0),(96,-180,-153),(72,-135,204)),0,3,1⟩
/-- Rotation entry 5558 in the three-prime certificates modulo 17. -/
def o17x5558 : Panels.Entry := ⟨((181,58,170),(-142,194,85),(110,155,-170)),2,1,1⟩
/-- Rotation entry 5559 in the three-prime certificates modulo 17. -/
def o17x5559 : Panels.Entry := ⟨((-5,50,250),(-190,166,-37),(170,187,-34)),3,5,15⟩
/-- Rotation entry 5560 in the three-prime certificates modulo 17. -/
def o17x5560 : Panels.Entry := ⟨((225,-96,-72),(-120,-180,-135),(0,-153,204)),0,6,10⟩
/-- Rotation entry 5561 in the three-prime certificates modulo 17. -/
def o17x5561 : Panels.Entry := ⟨((63,216,120),(216,12,-135),(120,-135,180)),0,4,11⟩
/-- Rotation entry 5562 in the three-prime certificates modulo 17. -/
def o17x5562 : Panels.Entry := ⟨((187,166,-50),(170,-190,5),(34,37,250)),1,1,18⟩
/-- Rotation entry 5563 in the three-prime certificates modulo 17. -/
def o17x5563 : Panels.Entry := ⟨((15,-180,180),(36,180,177),(252,-15,-36)),0,3,7⟩
/-- Rotation entry 5564 in the three-prime certificates modulo 17. -/
def o17x5564 : Panels.Entry := ⟨((91,-230,-62),(-10,-70,245),(238,85,34)),1,2,15⟩
/-- Rotation entry 5565 in the three-prime certificates modulo 17. -/
def o17x5565 : Panels.Entry := ⟨((245,-50,50),(50,250,5),(50,-5,-250)),3,0,7⟩
/-- Rotation entry 5566 in the three-prime certificates modulo 17. -/
def o17x5566 : Panels.Entry := ⟨((85,-170,-170),(-238,-34,-85),(-34,-187,170)),1,1,0⟩
/-- Rotation entry 5567 in the three-prime certificates modulo 17. -/
def o17x5567 : Panels.Entry := ⟨((85,-238,-34),(-170,-85,170),(170,34,187)),4,5,0⟩
/-- Rotation entry 5568 in the three-prime certificates modulo 17. -/
def o17x5568 : Panels.Entry := ⟨((15,-180,-180),(-180,-135,120),(180,-120,135)),0,0,8⟩
/-- Rotation entry 5569 in the three-prime certificates modulo 17. -/
def o17x5569 : Panels.Entry := ⟨((135,-120,-180),(-204,0,-153),(-72,-225,96)),0,3,11⟩
/-- Rotation entry 5570 in the three-prime certificates modulo 17. -/
def o17x5570 : Panels.Entry := ⟨((91,-230,-62),(-238,-85,-34),(10,70,-245)),1,2,15⟩
/-- Rotation entry 5571 in the three-prime certificates modulo 17. -/
def o17x5571 : Panels.Entry := ⟨((245,50,50),(10,154,-203),(70,-197,-146)),1,5,5⟩
/-- Rotation entry 5572 in the three-prime certificates modulo 17. -/
def o17x5572 : Panels.Entry := ⟨((-5,-230,-110),(-50,-107,226),(250,-26,43)),1,6,6⟩
/-- Rotation entry 5573 in the three-prime certificates modulo 17. -/
def o17x5573 : Panels.Entry := ⟨((235,-14,-98),(70,202,139),(-70,155,-190)),1,6,13⟩
/-- Rotation entry 5574 in the three-prime certificates modulo 17. -/
def o17x5574 : Panels.Entry := ⟨((155,14,-202),(-190,98,-139),(-70,-235,-70)),1,6,15⟩
/-- Rotation entry 5575 in the three-prime certificates modulo 17. -/
def o17x5575 : Panels.Entry := ⟨((187,-170,-34),(-166,-190,37),(50,5,250)),2,2,6⟩
/-- Rotation entry 5576 in the three-prime certificates modulo 17. -/
def o17x5576 : Panels.Entry := ⟨((-5,-190,-170),(-118,-149,170),(226,-82,85)),3,1,4⟩
/-- Rotation entry 5577 in the three-prime certificates modulo 17. -/
def o17x5577 : Panels.Entry := ⟨((107,-230,26),(-50,5,250),(226,110,43)),3,2,7⟩
/-- Rotation entry 5578 in the three-prime certificates modulo 17. -/
def o17x5578 : Panels.Entry := ⟨((139,-190,-98),(-202,-155,14),(70,-70,235)),3,2,14⟩
/-- Rotation entry 5579 in the three-prime certificates modulo 17. -/
def o17x5579 : Panels.Entry := ⟨((203,-50,146),(10,245,70),(154,50,-197)),3,3,14⟩
/-- Rotation entry 5580 in the three-prime certificates modulo 17. -/
def o17x5580 : Panels.Entry := ⟨((203,-146,-50),(-154,-197,-50),(10,-70,245)),4,1,10⟩
/-- Rotation entry 5581 in the three-prime certificates modulo 17. -/
def o17x5581 : Panels.Entry := ⟨((245,10,70),(-34,238,85),(62,91,-230)),4,1,13⟩
/-- Rotation entry 5582 in the three-prime certificates modulo 17. -/
def o17x5582 : Panels.Entry := ⟨((187,50,-166),(-34,250,37),(-170,5,-190)),4,3,17⟩
/-- Rotation entry 5583 in the three-prime certificates modulo 17. -/
def o17x5583 : Panels.Entry := ⟨((197,154,-50),(-70,10,-245),(146,-203,-50)),4,4,5⟩
/-- Rotation entry 5584 in the three-prime certificates modulo 17. -/
def o17x5584 : Panels.Entry := ⟨((85,-34,-238),(-230,-85,-70),(70,-238,59)),4,6,3⟩
/-- Rotation entry 5585 in the three-prime certificates modulo 17. -/
def o17x5585 : Panels.Entry := ⟨((85,-170,-170),(70,-155,190),(230,110,5)),1,0,13⟩
/-- Rotation entry 5586 in the three-prime certificates modulo 17. -/
def o17x5586 : Panels.Entry := ⟨((153,180,96),(0,120,-225),(204,-135,-72)),0,3,17⟩
/-- Rotation entry 5587 in the three-prime certificates modulo 17. -/
def o17x5587 : Panels.Entry := ⟨((135,120,180),(-12,216,-135),(216,-63,-120)),0,4,14⟩
/-- Rotation entry 5588 in the three-prime certificates modulo 17. -/
def o17x5588 : Panels.Entry := ⟨((135,12,-216),(-120,216,-63),(-180,-135,-120)),0,6,7⟩
/-- Rotation entry 5589 in the three-prime certificates modulo 17. -/
def o17x5589 : Panels.Entry := ⟨((149,-190,-82),(-118,5,-226),(-170,-170,85)),1,3,7⟩
/-- Rotation entry 5590 in the three-prime certificates modulo 17. -/
def o17x5590 : Panels.Entry := ⟨((245,-10,-70),(-50,154,-197),(-50,-203,-146)),1,6,12⟩
/-- Rotation entry 5591 in the three-prime certificates modulo 17. -/
def o17x5591 : Panels.Entry := ⟨((85,-170,170),(142,181,110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 5592 in the three-prime certificates modulo 17. -/
def o17x5592 : Panels.Entry := ⟨((187,166,50),(34,37,-250),(170,-190,-5)),2,1,17⟩
/-- Rotation entry 5593 in the three-prime certificates modulo 17. -/
def o17x5593 : Panels.Entry := ⟨((155,-70,190),(14,-235,-98),(202,70,-139)),2,2,13⟩
/-- Rotation entry 5594 in the three-prime certificates modulo 17. -/
def o17x5594 : Panels.Entry := ⟨((235,-70,70),(14,202,155),(98,139,-190)),3,1,6⟩
/-- Rotation entry 5595 in the three-prime certificates modulo 17. -/
def o17x5595 : Panels.Entry := ⟨((197,-50,154),(-146,50,203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 5596 in the three-prime certificates modulo 17. -/
def o17x5596 : Panels.Entry := ⟨((181,-58,170),(-110,155,170),(142,194,-85)),4,4,4⟩
/-- Rotation entry 5597 in the three-prime certificates modulo 17. -/
def o17x5597 : Panels.Entry := ⟨((187,-166,50),(-34,37,250),(170,190,-5)),4,4,18⟩
/-- Rotation entry 5598 in the three-prime certificates modulo 17. -/
def o17x5598 : Panels.Entry := ⟨((155,-110,-170),(-170,-187,-34),(110,-134,187)),4,6,1⟩
/-- Rotation entry 5599 in the three-prime certificates modulo 17. -/
def o17x5599 : Panels.Entry := ⟨((135,120,-180),(-180,180,-15),(-120,-135,-180)),0,0,13⟩
/-- Rotation entry 5600 in the three-prime certificates modulo 17. -/
def o17x5600 : Panels.Entry := ⟨((187,110,-134),(34,170,187),(-170,155,-110)),3,2,17⟩
/-- Rotation entry 5601 in the three-prime certificates modulo 17. -/
def o17x5601 : Panels.Entry := ⟨((85,-230,-70),(-170,-5,-190),(-170,-110,155)),2,0,18⟩
/-- Rotation entry 5602 in the three-prime certificates modulo 17. -/
def o17x5602 : Panels.Entry := ⟨((5,-190,170),(110,155,170),(230,-70,-85)),1,0,1⟩
/-- Rotation entry 5603 in the three-prime certificates modulo 17. -/
def o17x5603 : Panels.Entry := ⟨((5,-170,-190),(-226,85,-82),(-118,-170,149)),3,3,2⟩
/-- Rotation entry 5604 in the three-prime certificates modulo 17. -/
def o17x5604 : Panels.Entry := ⟨((-5,-22,-254),(-230,110,-5),(-110,-229,22)),3,6,11⟩
/-- Rotation entry 5605 in the three-prime certificates modulo 17. -/
def o17x5605 : Panels.Entry := ⟨((153,-96,180),(-204,-72,135),(0,225,120)),0,1,17⟩
/-- Rotation entry 5606 in the three-prime certificates modulo 17. -/
def o17x5606 : Panels.Entry := ⟨((63,-216,-120),(-216,12,-135),(-120,-135,180)),0,1,14⟩
/-- Rotation entry 5607 in the three-prime certificates modulo 17. -/
def o17x5607 : Panels.Entry := ⟨((85,-194,142),(-170,58,181),(170,155,110)),1,6,18⟩
/-- Rotation entry 5608 in the three-prime certificates modulo 17. -/
def o17x5608 : Panels.Entry := ⟨((-15,-36,-252),(-180,-177,36),(180,-180,15)),0,6,13⟩
/-- Rotation entry 5609 in the three-prime certificates modulo 17. -/
def o17x5609 : Panels.Entry := ⟨((85,70,230),(-170,190,5),(170,155,-110)),2,0,17⟩
/-- Rotation entry 5610 in the three-prime certificates modulo 17. -/
def o17x5610 : Panels.Entry := ⟨((155,70,-190),(14,235,98),(-202,70,-139)),3,3,12⟩
/-- Rotation entry 5611 in the three-prime certificates modulo 17. -/
def o17x5611 : Panels.Entry := ⟨((181,170,58),(142,-85,-194),(110,-170,155)),3,2,2⟩
/-- Rotation entry 5612 in the three-prime certificates modulo 17. -/
def o17x5612 : Panels.Entry := ⟨((-85,-230,-70),(170,-110,155),(170,-5,-190)),3,0,18⟩
/-- Rotation entry 5613 in the three-prime certificates modulo 17. -/
def o17x5613 : Panels.Entry := ⟨((225,-120,0),(72,135,204),(96,180,-153)),0,3,4⟩
/-- Rotation entry 5614 in the three-prime certificates modulo 17. -/
def o17x5614 : Panels.Entry := ⟨((5,-22,-254),(-110,229,-22),(-230,-110,5)),2,6,14⟩
/-- Rotation entry 5615 in the three-prime certificates modulo 17. -/
def o17x5615 : Panels.Entry := ⟨((-85,82,-226),(-170,-190,-5),(170,-149,-118)),3,6,17⟩
/-- Rotation entry 5616 in the three-prime certificates modulo 17. -/
def o17x5616 : Panels.Entry := ⟨((-85,-230,70),(34,62,245),(238,-91,-10)),4,1,17⟩
/-- Rotation entry 5617 in the three-prime certificates modulo 17. -/
def o17x5617 : Panels.Entry := ⟨((85,170,-170),(-70,190,155),(-230,5,-110)),3,0,16⟩
/-- Rotation entry 5618 in the three-prime certificates modulo 17. -/
def o17x5618 : Panels.Entry := ⟨((-181,-170,-58),(-110,170,-155),(142,-85,-194)),3,2,2⟩
/-- Rotation entry 5619 in the three-prime certificates modulo 17. -/
def o17x5619 : Panels.Entry := ⟨((177,36,180),(-36,252,-15),(180,15,-180)),0,1,10⟩
/-- Rotation entry 5620 in the three-prime certificates modulo 17. -/
def o17x5620 : Panels.Entry := ⟨((-85,70,-230),(-238,-59,70),(34,-238,-85)),4,1,18⟩
/-- Rotation entry 5621 in the three-prime certificates modulo 17. -/
def o17x5621 : Panels.Entry := ⟨((177,180,-36),(36,15,252),(-180,180,15)),0,3,14⟩
/-- Rotation entry 5622 in the three-prime certificates modulo 17. -/
def o17x5622 : Panels.Entry := ⟨((255,0,0),(0,39,-252),(0,-252,-39)),0,6,18⟩
/-- Rotation entry 5623 in the three-prime certificates modulo 17. -/
def o17x5623 : Panels.Entry := ⟨((-37,-250,34),(-190,5,-170),(-166,50,187)),2,2,4⟩
/-- Rotation entry 5624 in the three-prime certificates modulo 17. -/
def o17x5624 : Panels.Entry := ⟨((43,-226,110),(250,50,5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 5625 in the three-prime certificates modulo 17. -/
def o17x5625 : Panels.Entry := ⟨((155,70,190),(-202,70,139),(-14,-235,98)),4,2,11⟩
/-- Rotation entry 5626 in the three-prime certificates modulo 17. -/
def o17x5626 : Panels.Entry := ⟨((37,-250,-34),(166,50,-187),(-190,-5,-170)),4,2,1⟩
/-- Rotation entry 5627 in the three-prime certificates modulo 17. -/
def o17x5627 : Panels.Entry := ⟨((155,-170,-110),(70,-85,230),(190,170,5)),4,0,2⟩
/-- Rotation entry 5628 in the three-prime certificates modulo 17. -/
def o17x5628 : Panels.Entry := ⟨((225,0,-120),(-96,-153,-180),(72,-204,135)),0,1,3⟩
/-- Rotation entry 5629 in the three-prime certificates modulo 17. -/
def o17x5629 : Panels.Entry := ⟨((197,146,70),(-50,-50,245),(-154,203,10)),2,1,12⟩
/-- Rotation entry 5630 in the three-prime certificates modulo 17. -/
def o17x5630 : Panels.Entry := ⟨((37,190,-166),(34,-170,-187),(250,-5,50)),2,3,12⟩
/-- Rotation entry 5631 in the three-prime certificates modulo 17. -/
def o17x5631 : Panels.Entry := ⟨((155,110,-170),(-170,187,-34),(-110,-134,-187)),2,5,4⟩
/-- Rotation entry 5632 in the three-prime certificates modulo 17. -/
def o17x5632 : Panels.Entry := ⟨((-5,230,-110),(-22,-110,-229),(254,-5,-22)),3,3,8⟩
/-- Rotation entry 5633 in the three-prime certificates modulo 17. -/
def o17x5633 : Panels.Entry := ⟨((5,250,-50),(-110,-43,-226),(230,-26,-107)),4,6,14⟩
/-- Rotation entry 5634 in the three-prime certificates modulo 17. -/
def o17x5634 : Panels.Entry := ⟨((15,180,-180),(180,-135,-120),(180,120,135)),0,0,6⟩
/-- Rotation entry 5635 in the three-prime certificates modulo 17. -/
def o17x5635 : Panels.Entry := ⟨((-5,250,-50),(-250,5,50),(-50,-50,-245)),1,0,11⟩
/-- Rotation entry 5636 in the three-prime certificates modulo 17. -/
def o17x5636 : Panels.Entry := ⟨((-63,120,-216),(120,-180,-135),(216,135,12)),0,3,15⟩
/-- Rotation entry 5637 in the three-prime certificates modulo 17. -/
def o17x5637 : Panels.Entry := ⟨((-15,252,36),(-180,-36,177),(-180,15,-180)),0,5,15⟩
/-- Rotation entry 5638 in the three-prime certificates modulo 17. -/
def o17x5638 : Panels.Entry := ⟨((235,-14,98),(-70,-202,139),(-70,155,190)),2,5,14⟩
/-- Rotation entry 5639 in the three-prime certificates modulo 17. -/
def o17x5639 : Panels.Entry := ⟨((85,230,70),(34,-85,238),(-238,70,59)),3,3,18⟩
/-- Rotation entry 5640 in the three-prime certificates modulo 17. -/
def o17x5640 : Panels.Entry := ⟨((-85,238,-34),(-70,-59,-238),(230,70,-85)),3,6,4⟩
/-- Rotation entry 5641 in the three-prime certificates modulo 17. -/
def o17x5641 : Panels.Entry := ⟨((85,170,170),(-34,-170,187),(-238,85,34)),4,3,0⟩
/-- Rotation entry 5642 in the three-prime certificates modulo 17. -/
def o17x5642 : Panels.Entry := ⟨((39,252,0),(0,0,255),(-252,39,0)),0,1,1⟩
/-- Rotation entry 5643 in the three-prime certificates modulo 17. -/
def o17x5643 : Panels.Entry := ⟨((235,-98,14),(70,139,-202),(70,190,155)),2,6,9⟩
/-- Rotation entry 5644 in the three-prime certificates modulo 17. -/
def o17x5644 : Panels.Entry := ⟨((133,-106,-190),(-206,-133,-70),(-70,190,-155)),4,1,15⟩
/-- Rotation entry 5645 in the three-prime certificates modulo 17. -/
def o17x5645 : Panels.Entry := ⟨((135,-180,-120),(180,15,180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 5646 in the three-prime certificates modulo 17. -/
def o17x5646 : Panels.Entry := ⟨((153,-96,-180),(204,72,135),(0,225,-120)),0,1,18⟩
/-- Rotation entry 5647 in the three-prime certificates modulo 17. -/
def o17x5647 : Panels.Entry := ⟨((-5,-110,-230),(50,-226,107),(250,43,-26)),1,5,7⟩
/-- Rotation entry 5648 in the three-prime certificates modulo 17. -/
def o17x5648 : Panels.Entry := ⟨((5,110,-230),(-250,-43,-26),(50,-226,-107)),2,6,8⟩
/-- Rotation entry 5649 in the three-prime certificates modulo 17. -/
def o17x5649 : Panels.Entry := ⟨((5,190,170),(-118,-149,170),(226,-82,85)),3,1,4⟩
/-- Rotation entry 5650 in the three-prime certificates modulo 17. -/
def o17x5650 : Panels.Entry := ⟨((5,-50,-250),(230,-107,26),(110,226,-43)),3,6,15⟩
/-- Rotation entry 5651 in the three-prime certificates modulo 17. -/
def o17x5651 : Panels.Entry := ⟨((155,190,70),(-14,98,-235),(202,-139,-70)),4,1,9⟩
/-- Rotation entry 5652 in the three-prime certificates modulo 17. -/
def o17x5652 : Panels.Entry := ⟨((245,-70,-10),(70,235,70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 5653 in the three-prime certificates modulo 17. -/
def o17x5653 : Panels.Entry := ⟨((153,0,-204),(-180,120,-135),(-96,-225,-72)),0,3,8⟩
/-- Rotation entry 5654 in the three-prime certificates modulo 17. -/
def o17x5654 : Panels.Entry := ⟨((197,146,-70),(50,50,245),(-154,203,-10)),1,1,11⟩
/-- Rotation entry 5655 in the three-prime certificates modulo 17. -/
def o17x5655 : Panels.Entry := ⟨((133,206,-70),(-106,133,190),(-190,70,-155)),4,4,7⟩
/-- Rotation entry 5656 in the three-prime certificates modulo 17. -/
def o17x5656 : Panels.Entry := ⟨((135,180,-120),(180,-15,180),(-120,180,135)),0,0,15⟩
/-- Rotation entry 5657 in the three-prime certificates modulo 17. -/
def o17x5657 : Panels.Entry := ⟨((153,204,0),(96,-72,225),(-180,135,120)),0,1,6⟩
/-- Rotation entry 5658 in the three-prime certificates modulo 17. -/
def o17x5658 : Panels.Entry := ⟨((59,238,-70),(-70,85,230),(-238,34,-85)),3,4,3⟩
/-- Rotation entry 5659 in the three-prime certificates modulo 17. -/
def o17x5659 : Panels.Entry := ⟨((231,-108,0),(108,231,0),(0,0,-255)),0,4,1⟩
/-- Rotation entry 5660 in the three-prime certificates modulo 17. -/
def o17x5660 : Panels.Entry := ⟨((-135,-72,-204),(120,-225,0),(180,96,-153)),0,6,1⟩
/-- Rotation entry 5661 in the three-prime certificates modulo 17. -/
def o17x5661 : Panels.Entry := ⟨((-135,216,-12),(-180,-120,-135),(120,63,-216)),0,5,6⟩
/-- Rotation entry 5662 in the three-prime certificates modulo 17. -/
def o17x5662 : Panels.Entry := ⟨((-85,170,-170),(-170,85,170),(-170,-170,-85)),2,0,0⟩
/-- Rotation entry 5663 in the three-prime certificates modulo 17. -/
def o17x5663 : Panels.Entry := ⟨((5,-50,-250),(170,187,-34),(190,-166,37)),3,5,15⟩
/-- Rotation entry 5664 in the three-prime certificates modulo 17. -/
def o17x5664 : Panels.Entry := ⟨((-153,180,-96),(0,-120,-225),(204,135,-72)),0,3,18⟩
/-- Rotation entry 5665 in the three-prime certificates modulo 17. -/
def o17x5665 : Panels.Entry := ⟨((91,10,-238),(230,-70,85),(62,245,34)),2,3,1⟩
/-- Rotation entry 5666 in the three-prime certificates modulo 17. -/
def o17x5666 : Panels.Entry := ⟨((-5,-50,-250),(110,-226,43),(230,107,-26)),2,6,10⟩
/-- Rotation entry 5667 in the three-prime certificates modulo 17. -/
def o17x5667 : Panels.Entry := ⟨((155,170,-110),(110,-187,-134),(170,-34,187)),2,6,2⟩
/-- Rotation entry 5668 in the three-prime certificates modulo 17. -/
def o17x5668 : Panels.Entry := ⟨((-135,180,-120),(-216,-120,63),(12,-135,-216)),0,3,10⟩
/-- Rotation entry 5669 in the three-prime certificates modulo 17. -/
def o17x5669 : Panels.Entry := ⟨((149,118,-170),(190,5,170),(-82,226,85)),4,4,1⟩
/-- Rotation entry 5670 in the three-prime certificates modulo 17. -/
def o17x5670 : Panels.Entry := ⟨((5,230,110),(-190,-70,155),(-170,85,-170)),1,0,6⟩
/-- Rotation entry 5671 in the three-prime certificates modulo 17. -/
def o17x5671 : Panels.Entry := ⟨((-5,190,-170),(-50,166,187),(-250,-37,-34)),1,6,1⟩
/-- Rotation entry 5672 in the three-prime certificates modulo 17. -/
def o17x5672 : Panels.Entry := ⟨((-43,110,-226),(-26,-230,-107),(250,-5,-50)),1,3,11⟩
/-- Rotation entry 5673 in the three-prime certificates modulo 17. -/
def o17x5673 : Panels.Entry := ⟨((133,-190,106),(70,155,190),(206,70,-133)),3,3,11⟩
/-- Rotation entry 5674 in the three-prime certificates modulo 17. -/
def o17x5674 : Panels.Entry := ⟨((-5,250,-50),(190,37,166),(170,-34,-187)),1,5,11⟩
/-- Rotation entry 5675 in the three-prime certificates modulo 17. -/
def o17x5675 : Panels.Entry := ⟨((-5,118,-226),(190,-149,-82),(170,170,85)),2,5,15⟩
/-- Rotation entry 5676 in the three-prime certificates modulo 17. -/
def o17x5676 : Panels.Entry := ⟨((177,-36,180),(-180,15,180),(36,252,15)),0,4,16⟩
/-- Rotation entry 5677 in the three-prime certificates modulo 17. -/
def o17x5677 : Panels.Entry := ⟨((155,-190,70),(-202,-139,70),(14,98,235)),2,4,15⟩
/-- Rotation entry 5678 in the three-prime certificates modulo 17. -/
def o17x5678 : Panels.Entry := ⟨((39,0,252),(-252,0,39),(0,255,0)),0,2,2⟩
/-- Rotation entry 5679 in the three-prime certificates modulo 17. -/
def o17x5679 : Panels.Entry := ⟨((187,-134,110),(170,110,-155),(-34,-187,-170)),2,1,18⟩
/-- Rotation entry 5680 in the three-prime certificates modulo 17. -/
def o17x5680 : Panels.Entry := ⟨((245,-10,70),(34,238,-85),(62,-91,-230)),2,4,11⟩
/-- Rotation entry 5681 in the three-prime certificates modulo 17. -/
def o17x5681 : Panels.Entry := ⟨((-155,-110,170),(-70,230,85),(190,-5,170)),2,0,4⟩
/-- Rotation entry 5682 in the three-prime certificates modulo 17. -/
def o17x5682 : Panels.Entry := ⟨((-5,170,190),(-110,170,-155),(230,85,-70)),3,0,2⟩
/-- Rotation entry 5683 in the three-prime certificates modulo 17. -/
def o17x5683 : Panels.Entry := ⟨((-37,-34,250),(-166,-187,-50),(-190,170,-5)),2,4,2⟩
/-- Rotation entry 5684 in the three-prime certificates modulo 17. -/
def o17x5684 : Panels.Entry := ⟨((-5,-230,110),(-254,-5,-22),(22,-110,-229)),2,2,5⟩
/-- Rotation entry 5685 in the three-prime certificates modulo 17. -/
def o17x5685 : Panels.Entry := ⟨((203,-154,10),(-50,-50,245),(-146,-197,-70)),2,4,12⟩
/-- Rotation entry 5686 in the three-prime certificates modulo 17. -/
def o17x5686 : Panels.Entry := ⟨((245,-10,70),(-62,91,230),(-34,-238,85)),2,4,11⟩
/-- Rotation entry 5687 in the three-prime certificates modulo 17. -/
def o17x5687 : Panels.Entry := ⟨((-5,-250,-50),(-190,37,-166),(-170,-34,187)),3,6,13⟩
/-- Rotation entry 5688 in the three-prime certificates modulo 17. -/
def o17x5688 : Panels.Entry := ⟨((43,-250,26),(-226,-50,-107),(-110,5,230)),4,3,9⟩
/-- Rotation entry 5689 in the three-prime certificates modulo 17. -/
def o17x5689 : Panels.Entry := ⟨((197,70,-146),(-154,10,-203),(50,-245,-50)),4,3,16⟩
/-- Rotation entry 5690 in the three-prime certificates modulo 17. -/
def o17x5690 : Panels.Entry := ⟨((-155,-170,110),(-58,170,181),(194,-85,142)),2,2,2⟩
/-- Rotation entry 5691 in the three-prime certificates modulo 17. -/
def o17x5691 : Panels.Entry := ⟨((139,-190,98),(70,-70,-235),(-202,-155,-14)),4,3,13⟩
/-- Rotation entry 5692 in the three-prime certificates modulo 17. -/
def o17x5692 : Panels.Entry := ⟨((-135,-120,180),(-72,225,96),(204,0,153)),0,3,13⟩
/-- Rotation entry 5693 in the three-prime certificates modulo 17. -/
def o17x5693 : Panels.Entry := ⟨((-107,-230,-26),(-226,110,-43),(-50,-5,250)),1,2,5⟩
/-- Rotation entry 5694 in the three-prime certificates modulo 17. -/
def o17x5694 : Panels.Entry := ⟨((245,-50,-50),(50,250,-5),(-50,5,-250)),4,0,8⟩
/-- Rotation entry 5695 in the three-prime certificates modulo 17. -/
def o17x5695 : Panels.Entry := ⟨((5,-230,110),(-170,-85,-170),(-190,70,155)),3,0,8⟩
/-- Rotation entry 5696 in the three-prime certificates modulo 17. -/
def o17x5696 : Panels.Entry := ⟨((85,-170,-170),(-194,-155,58),(142,-110,181)),1,2,10⟩
/-- Rotation entry 5697 in the three-prime certificates modulo 17. -/
def o17x5697 : Panels.Entry := ⟨((155,-170,110),(-194,-85,142),(58,170,181)),3,3,3⟩
/-- Rotation entry 5698 in the three-prime certificates modulo 17. -/
def o17x5698 : Panels.Entry := ⟨((5,-170,190),(-118,-170,-149),(-226,85,82)),4,2,3⟩
/-- Rotation entry 5699 in the three-prime certificates modulo 17. -/
def o17x5699 : Panels.Entry := ⟨((155,110,170),(194,-142,-85),(-58,-181,170)),1,4,4⟩
/-- Rotation entry 5700 in the three-prime certificates modulo 17. -/
def o17x5700 : Panels.Entry := ⟨((-15,-180,180),(36,-180,-177),(-252,-15,-36)),0,2,6⟩
/-- Rotation entry 5701 in the three-prime certificates modulo 17. -/
def o17x5701 : Panels.Entry := ⟨((-153,-180,96),(-204,135,-72),(0,120,225)),0,2,18⟩
/-- Rotation entry 5702 in the three-prime certificates modulo 17. -/
def o17x5702 : Panels.Entry := ⟨((-155,-70,190),(-202,70,-139),(-14,-235,-98)),3,3,12⟩
/-- Rotation entry 5703 in the three-prime certificates modulo 17. -/
def o17x5703 : Panels.Entry := ⟨((-153,0,204),(204,0,153),(0,-255,0)),0,3,0⟩
/-- Rotation entry 5704 in the three-prime certificates modulo 17. -/
def o17x5704 : Panels.Entry := ⟨((-187,34,170),(170,85,170),(34,-238,85)),3,1,0⟩
/-- Rotation entry 5705 in the three-prime certificates modulo 17. -/
def o17x5705 : Panels.Entry := ⟨((-155,190,70),(170,170,-85),(110,5,230)),1,0,16⟩
/-- Rotation entry 5706 in the three-prime certificates modulo 17. -/
def o17x5706 : Panels.Entry := ⟨((-155,70,-190),(110,230,-5),(-170,85,170)),2,0,13⟩
/-- Rotation entry 5707 in the three-prime certificates modulo 17. -/
def o17x5707 : Panels.Entry := ⟨((-135,204,72),(180,153,-96),(120,0,225)),0,5,3⟩
/-- Rotation entry 5708 in the three-prime certificates modulo 17. -/
def o17x5708 : Panels.Entry := ⟨((-225,72,-96),(120,135,-180),(0,204,153)),0,6,14⟩
/-- Rotation entry 5709 in the three-prime certificates modulo 17. -/
def o17x5709 : Panels.Entry := ⟨((-255,0,0),(0,-108,-231),(0,231,-108)),0,6,17⟩
/-- Rotation entry 5710 in the three-prime certificates modulo 17. -/
def o17x5710 : Panels.Entry := ⟨((-149,118,-170),(82,226,85),(-190,5,170)),1,1,4⟩
/-- Rotation entry 5711 in the three-prime certificates modulo 17. -/
def o17x5711 : Panels.Entry := ⟨((-85,170,170),(226,118,-5),(82,-149,190)),1,1,10⟩
/-- Rotation entry 5712 in the three-prime certificates modulo 17. -/
def o17x5712 : Panels.Entry := ⟨((-91,62,230),(238,34,85),(10,-245,70)),1,1,12⟩
/-- Rotation entry 5713 in the three-prime certificates modulo 17. -/
def o17x5713 : Panels.Entry := ⟨((-139,-190,98),(-70,-70,-235),(-202,155,14)),1,2,12⟩
/-- Rotation entry 5714 in the three-prime certificates modulo 17. -/
def o17x5714 : Panels.Entry := ⟨((-245,-62,34),(70,-230,85),(-10,-91,-238)),1,5,4⟩
/-- Rotation entry 5715 in the three-prime certificates modulo 17. -/
def o17x5715 : Panels.Entry := ⟨((-203,-50,146),(154,-50,197),(10,-245,-70)),2,2,11⟩
/-- Rotation entry 5716 in the three-prime certificates modulo 17. -/
def o17x5716 : Panels.Entry := ⟨((-245,70,-10),(-62,-230,-91),(34,85,-238)),2,2,16⟩
/-- Rotation entry 5717 in the three-prime certificates modulo 17. -/
def o17x5717 : Panels.Entry := ⟨((-107,226,50),(230,110,-5),(26,-43,250)),2,4,14⟩
/-- Rotation entry 5718 in the three-prime certificates modulo 17. -/
def o17x5718 : Panels.Entry := ⟨((-235,-14,98),(70,-202,139),(-70,-155,-190)),3,5,11⟩
/-- Rotation entry 5719 in the three-prime certificates modulo 17. -/
def o17x5719 : Panels.Entry := ⟨((-155,-70,190),(-70,-206,-133),(-190,133,-106)),3,5,12⟩
/-- Rotation entry 5720 in the three-prime certificates modulo 17. -/
def o17x5720 : Panels.Entry := ⟨((-203,-154,-10),(50,-50,-245),(-146,197,-70)),4,1,14⟩
/-- Rotation entry 5721 in the three-prime certificates modulo 17. -/
def o17x5721 : Panels.Entry := ⟨((-229,22,-110),(110,-5,-230),(22,254,5)),4,4,9⟩
/-- Rotation entry 5722 in the three-prime certificates modulo 17. -/
def o17x5722 : Panels.Entry := ⟨((5,118,226),(170,-170,85),(-190,-149,82)),4,6,9⟩
/-- Rotation entry 5723 in the three-prime certificates modulo 17. -/
def o17x5723 : Panels.Entry := ⟨((-245,-10,-70),(50,-203,-146),(50,154,-197)),4,6,13⟩
/-- Rotation entry 5724 in the three-prime certificates modulo 17. -/
def o17x5724 : Panels.Entry := ⟨((-225,0,120),(-120,0,-225),(0,255,0)),0,0,3⟩
/-- Rotation entry 5725 in the three-prime certificates modulo 17. -/
def o17x5725 : Panels.Entry := ⟨((5,50,250),(-50,-245,50),(-250,50,-5)),2,0,10⟩
/-- Rotation entry 5726 in the three-prime certificates modulo 17. -/
def o17x5726 : Panels.Entry := ⟨((-135,72,-204),(120,225,0),(-180,96,153)),0,5,4⟩
/-- Rotation entry 5727 in the three-prime certificates modulo 17. -/
def o17x5727 : Panels.Entry := ⟨((-15,-36,252),(180,-180,-15),(-180,-177,-36)),0,5,14⟩
/-- Rotation entry 5728 in the three-prime certificates modulo 17. -/
def o17x5728 : Panels.Entry := ⟨((-85,170,-170),(226,118,5),(-82,149,190)),2,1,9⟩
/-- Rotation entry 5729 in the three-prime certificates modulo 17. -/
def o17x5729 : Panels.Entry := ⟨((-235,70,70),(-98,-190,-139),(-14,155,-202)),4,2,5⟩
/-- Rotation entry 5730 in the three-prime certificates modulo 17. -/
def o17x5730 : Panels.Entry := ⟨((85,170,170),(142,-181,110),(-194,-58,155)),4,4,12⟩
/-- Rotation entry 5731 in the three-prime certificates modulo 17. -/
def o17x5731 : Panels.Entry := ⟨((-255,0,0),(0,255,0),(0,0,255)),0,0,0⟩
/-- Rotation entry 5732 in the three-prime certificates modulo 17. -/
def o17x5732 : Panels.Entry := ⟨((-153,-204,0),(0,0,-255),(-204,153,0)),0,1,0⟩
/-- Rotation entry 5733 in the three-prime certificates modulo 17. -/
def o17x5733 : Panels.Entry := ⟨((-155,58,194),(-170,-170,-85),(-110,181,-142)),2,5,8⟩
/-- Rotation entry 5734 in the three-prime certificates modulo 17. -/
def o17x5734 : Panels.Entry := ⟨((5,230,-110),(250,-26,-43),(50,107,226)),2,5,5⟩
/-- Rotation entry 5735 in the three-prime certificates modulo 17. -/
def o17x5735 : Panels.Entry := ⟨((-135,180,120),(72,-96,225),(-204,-153,0)),0,4,9⟩
/-- Rotation entry 5736 in the three-prime certificates modulo 17. -/
def o17x5736 : Panels.Entry := ⟨((-203,50,146),(10,245,-70),(154,50,197)),4,2,13⟩
/-- Rotation entry 5737 in the three-prime certificates modulo 17. -/
def o17x5737 : Panels.Entry := ⟨((-187,-134,-110),(170,-110,-155),(-34,187,-170)),4,4,17⟩
/-- Rotation entry 5738 in the three-prime certificates modulo 17. -/
def o17x5738 : Panels.Entry := ⟨((-85,-170,170),(170,-170,-85),(-170,-85,-170)),3,0,0⟩
/-- Rotation entry 5739 in the three-prime certificates modulo 17. -/
def o17x5739 : Panels.Entry := ⟨((-85,-170,-170),(-34,187,-170),(-238,34,85)),4,4,0⟩
/-- Rotation entry 5740 in the three-prime certificates modulo 17. -/
def o17x5740 : Panels.Entry := ⟨((-135,-216,12),(180,-120,-135),(-120,63,-216)),0,5,7⟩
/-- Rotation entry 5741 in the three-prime certificates modulo 17. -/
def o17x5741 : Panels.Entry := ⟨((-225,-72,-96),(0,-204,153),(120,-135,-180)),0,5,12⟩
/-- Rotation entry 5742 in the three-prime certificates modulo 17. -/
def o17x5742 : Panels.Entry := ⟨((-155,170,110),(-58,-170,181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 5743 in the three-prime certificates modulo 17. -/
def o17x5743 : Panels.Entry := ⟨((-85,34,238),(170,187,34),(170,-170,85)),4,6,0⟩
/-- Rotation entry 5744 in the three-prime certificates modulo 17. -/
def o17x5744 : Panels.Entry := ⟨((-245,-70,-10),(-50,197,-154),(-50,146,203)),4,5,10⟩
/-- Rotation entry 5745 in the three-prime certificates modulo 17. -/
def o17x5745 : Panels.Entry := ⟨((85,170,-170),(238,-85,34),(34,170,187)),3,2,0⟩
/-- Rotation entry 5746 in the three-prime certificates modulo 17. -/
def o17x5746 : Panels.Entry := ⟨((-187,34,-170),(34,-238,-85),(170,85,-170)),4,1,0⟩
/-- Rotation entry 5747 in the three-prime certificates modulo 17. -/
def o17x5747 : Panels.Entry := ⟨((-155,-110,-170),(190,-5,-170),(-70,230,-85)),1,0,4⟩
/-- Rotation entry 5748 in the three-prime certificates modulo 17. -/
def o17x5748 : Panels.Entry := ⟨((-235,-70,-70),(70,-245,10),(70,10,-245)),1,0,8⟩
/-- Rotation entry 5749 in the three-prime certificates modulo 17. -/
def o17x5749 : Panels.Entry := ⟨((-231,-108,0),(108,-231,0),(0,0,-255)),0,1,4⟩
/-- Rotation entry 5750 in the three-prime certificates modulo 17. -/
def o17x5750 : Panels.Entry := ⟨((-153,204,0),(180,135,120),(-96,-72,225)),0,4,7⟩
/-- Rotation entry 5751 in the three-prime certificates modulo 17. -/
def o17x5751 : Panels.Entry := ⟨((-255,0,0),(0,-108,231),(0,-231,-108)),0,5,18⟩
/-- Rotation entry 5752 in the three-prime certificates modulo 17. -/
def o17x5752 : Panels.Entry := ⟨((-245,70,10),(50,146,203),(-50,-197,154)),1,5,15⟩
/-- Rotation entry 5753 in the three-prime certificates modulo 17. -/
def o17x5753 : Panels.Entry := ⟨((-59,238,-70),(70,85,230),(-238,-34,85)),2,1,2⟩
/-- Rotation entry 5754 in the three-prime certificates modulo 17. -/
def o17x5754 : Panels.Entry := ⟨((-133,-70,-206),(106,190,-133),(-190,155,70)),2,3,8⟩
/-- Rotation entry 5755 in the three-prime certificates modulo 17. -/
def o17x5755 : Panels.Entry := ⟨((-139,-190,-98),(70,70,-235),(-202,155,-14)),2,3,11⟩
/-- Rotation entry 5756 in the three-prime certificates modulo 17. -/
def o17x5756 : Panels.Entry := ⟨((-181,-142,-110),(170,-85,-170),(-58,194,-155)),2,4,13⟩
/-- Rotation entry 5757 in the three-prime certificates modulo 17. -/
def o17x5757 : Panels.Entry := ⟨((-245,-70,10),(62,-230,-91),(-34,85,-238)),3,3,9⟩
/-- Rotation entry 5758 in the three-prime certificates modulo 17. -/
def o17x5758 : Panels.Entry := ⟨((-187,-34,-170),(-34,-238,85),(170,-85,-170)),2,4,0⟩
/-- Rotation entry 5759 in the three-prime certificates modulo 17. -/
def o17x5759 : Panels.Entry := ⟨((-225,120,0),(0,0,255),(-120,-225,0)),0,0,4⟩
/-- Rotation entry 5760 in the three-prime certificates modulo 17. -/
def o17x5760 : Panels.Entry := ⟨((-181,170,58),(110,170,-155),(142,85,194)),2,3,3⟩
/-- Rotation entry 5761 in the three-prime certificates modulo 17. -/
def o17x5761 : Panels.Entry := ⟨((-85,70,230),(34,-238,85),(-238,-59,-70)),3,1,17⟩
/-- Rotation entry 5762 in the three-prime certificates modulo 17. -/
def o17x5762 : Panels.Entry := ⟨((-235,70,-70),(14,-155,-202),(98,190,-139)),3,3,6⟩
/-- Rotation entry 5763 in the three-prime certificates modulo 17. -/
def o17x5763 : Panels.Entry := ⟨((85,170,-170),(194,58,155),(-142,181,110)),3,4,11⟩
/-- Rotation entry 5764 in the three-prime certificates modulo 17. -/
def o17x5764 : Panels.Entry := ⟨((85,34,-238),(170,170,85),(-170,187,-34)),2,5,0⟩
/-- Rotation entry 5765 in the three-prime certificates modulo 17. -/
def o17x5765 : Panels.Entry := ⟨((-187,-170,-34),(-34,85,-238),(-170,170,85)),3,3,0⟩
/-- Rotation entry 5766 in the three-prime certificates modulo 17. -/
def o17x5766 : Panels.Entry := ⟨((43,110,-226),(-26,230,107),(-250,-5,-50)),4,2,14⟩
/-- Rotation entry 5767 in the three-prime certificates modulo 17. -/
def o17x5767 : Panels.Entry := ⟨((-139,70,202),(190,-70,155),(-98,-235,14)),4,3,7⟩
/-- Rotation entry 5768 in the three-prime certificates modulo 17. -/
def o17x5768 : Panels.Entry := ⟨((-177,180,36),(-180,-180,15),(36,-15,252)),0,3,12⟩
/-- Rotation entry 5769 in the three-prime certificates modulo 17. -/
def o17x5769 : Panels.Entry := ⟨((5,-110,-230),(190,155,-70),(-170,170,-85)),4,0,6⟩
/-- Rotation entry 5770 in the three-prime certificates modulo 17. -/
def o17x5770 : Panels.Entry := ⟨((-85,-170,-170),(230,-110,-5),(70,155,-190)),4,0,12⟩
/-- Rotation entry 5771 in the three-prime certificates modulo 17. -/
def o17x5771 : Panels.Entry := ⟨((-135,-120,-180),(72,-225,96),(204,0,-153)),0,2,14⟩
/-- Rotation entry 5772 in the three-prime certificates modulo 17. -/
def o17x5772 : Panels.Entry := ⟨((-85,230,-70),(238,70,-59),(34,85,238)),1,3,17⟩
/-- Rotation entry 5773 in the three-prime certificates modulo 17. -/
def o17x5773 : Panels.Entry := ⟨((5,170,-190),(250,34,37),(-50,187,166)),1,5,2⟩
/-- Rotation entry 5774 in the three-prime certificates modulo 17. -/
def o17x5774 : Panels.Entry := ⟨((-235,98,14),(-70,-190,155),(-70,-139,-202)),1,5,10⟩
/-- Rotation entry 5775 in the three-prime certificates modulo 17. -/
def o17x5775 : Panels.Entry := ⟨((-37,34,-250),(166,-187,-50),(190,170,-5)),3,1,3⟩
/-- Rotation entry 5776 in the three-prime certificates modulo 17. -/
def o17x5776 : Panels.Entry := ⟨((-187,-50,-166),(-170,5,190),(34,-250,37)),3,2,18⟩
/-- Rotation entry 5777 in the three-prime certificates modulo 17. -/
def o17x5777 : Panels.Entry := ⟨((-155,-58,-194),(-110,-181,142),(170,-170,-85)),3,5,5⟩
/-- Rotation entry 5778 in the three-prime certificates modulo 17. -/
def o17x5778 : Panels.Entry := ⟨((-5,50,-250),(230,-107,-26),(110,226,43)),4,5,16⟩
/-- Rotation entry 5779 in the three-prime certificates modulo 17. -/
def o17x5779 : Panels.Entry := ⟨((-5,110,-230),(-170,170,85),(-190,-155,-70)),3,0,5⟩
/-- Rotation entry 5780 in the three-prime certificates modulo 17. -/
def o17x5780 : Panels.Entry := ⟨((-225,0,-120),(72,-204,-135),(96,153,-180)),0,1,2⟩
/-- Rotation entry 5781 in the three-prime certificates modulo 17. -/
def o17x5781 : Panels.Entry := ⟨((-153,0,-204),(-180,-120,135),(96,-225,-72)),0,2,5⟩
/-- Rotation entry 5782 in the three-prime certificates modulo 17. -/
def o17x5782 : Panels.Entry := ⟨((-43,26,-250),(-110,-230,-5),(226,-107,-50)),1,1,14⟩
/-- Rotation entry 5783 in the three-prime certificates modulo 17. -/
def o17x5783 : Panels.Entry := ⟨((155,190,-70),(-14,98,235),(-202,139,-70)),3,1,10⟩
/-- Rotation entry 5784 in the three-prime certificates modulo 17. -/
def o17x5784 : Panels.Entry := ⟨((-135,120,-180),(-120,135,180),(-180,-180,15)),0,0,12⟩
/-- Rotation entry 5785 in the three-prime certificates modulo 17. -/
def o17x5785 : Panels.Entry := ⟨((-187,110,134),(-170,-155,-110),(-34,170,-187)),1,2,18⟩
/-- Rotation entry 5786 in the three-prime certificates modulo 17. -/
def o17x5786 : Panels.Entry := ⟨((-43,226,110),(26,-107,230),(-250,-50,5)),3,1,15⟩
/-- Rotation entry 5787 in the three-prime certificates modulo 17. -/
def o17x5787 : Panels.Entry := ⟨((-245,50,-50),(10,203,154),(-70,-146,197)),3,5,7⟩
/-- Rotation entry 5788 in the three-prime certificates modulo 17. -/
def o17x5788 : Panels.Entry := ⟨((-85,170,170),(-82,-190,149),(-226,5,-118)),1,2,13⟩
/-- Rotation entry 5789 in the three-prime certificates modulo 17. -/
def o17x5789 : Panels.Entry := ⟨((-187,-170,34),(134,-110,187),(-110,155,170)),4,2,4⟩
/-- Rotation entry 5790 in the three-prime certificates modulo 17. -/
def o17x5790 : Panels.Entry := ⟨((-187,-110,-134),(34,170,-187),(-170,155,110)),4,3,18⟩
/-- Rotation entry 5791 in the three-prime certificates modulo 17. -/
def o17x5791 : Panels.Entry := ⟨((-245,10,70),(-10,245,-70),(70,70,235)),1,0,12⟩
/-- Rotation entry 5792 in the three-prime certificates modulo 17. -/
def o17x5792 : Panels.Entry := ⟨((-5,-230,110),(170,-85,-170),(-190,-70,-155)),2,0,5⟩
/-- Rotation entry 5793 in the three-prime certificates modulo 17. -/
def o17x5793 : Panels.Entry := ⟨((-245,10,-70),(-10,245,70),(-70,-70,235)),2,0,11⟩
/-- Rotation entry 5794 in the three-prime certificates modulo 17. -/
def o17x5794 : Panels.Entry := ⟨((-135,-180,120),(216,-120,63),(-12,-135,-216)),0,2,15⟩
/-- Rotation entry 5795 in the three-prime certificates modulo 17. -/
def o17x5795 : Panels.Entry := ⟨((-91,-238,-10),(-62,34,-245),(-230,85,70)),1,1,2⟩
/-- Rotation entry 5796 in the three-prime certificates modulo 17. -/
def o17x5796 : Panels.Entry := ⟨((-187,-34,170),(110,170,155),(134,-187,110)),1,4,2⟩
/-- Rotation entry 5797 in the three-prime certificates modulo 17. -/
def o17x5797 : Panels.Entry := ⟨((-85,-238,34),(70,-59,-238),(-230,70,-85)),2,6,1⟩
/-- Rotation entry 5798 in the three-prime certificates modulo 17. -/
def o17x5798 : Panels.Entry := ⟨((15,180,180),(36,-180,177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 5799 in the three-prime certificates modulo 17. -/
def o17x5799 : Panels.Entry := ⟨((43,110,226),(-250,-5,50),(-26,230,-107)),3,3,13⟩
/-- Rotation entry 5800 in the three-prime certificates modulo 17. -/
def o17x5800 : Panels.Entry := ⟨((85,-34,238),(-230,-85,70),(-70,238,59)),3,5,2⟩
/-- Rotation entry 5801 in the three-prime certificates modulo 17. -/
def o17x5801 : Panels.Entry := ⟨((-91,238,10),(62,34,-245),(230,85,70)),4,4,3⟩
/-- Rotation entry 5802 in the three-prime certificates modulo 17. -/
def o17x5802 : Panels.Entry := ⟨((85,194,-142),(170,-155,-110),(170,58,181)),4,6,18⟩
/-- Rotation entry 5803 in the three-prime certificates modulo 17. -/
def o17x5803 : Panels.Entry := ⟨((43,250,26),(-110,-5,230),(-226,50,-107)),2,3,15⟩
/-- Rotation entry 5804 in the three-prime certificates modulo 17. -/
def o17x5804 : Panels.Entry := ⟨((155,202,14),(-70,70,-235),(-190,139,98)),3,6,14⟩
/-- Rotation entry 5805 in the three-prime certificates modulo 17. -/
def o17x5805 : Panels.Entry := ⟨((135,204,72),(120,0,-225),(180,-153,96)),0,5,2⟩
/-- Rotation entry 5806 in the three-prime certificates modulo 17. -/
def o17x5806 : Panels.Entry := ⟨((-197,70,146),(-154,-10,-203),(50,245,-50)),2,3,10⟩
/-- Rotation entry 5807 in the three-prime certificates modulo 17. -/
def o17x5807 : Panels.Entry := ⟨((43,226,110),(250,-50,5),(-26,-107,230)),2,4,10⟩
/-- Rotation entry 5808 in the three-prime certificates modulo 17. -/
def o17x5808 : Panels.Entry := ⟨((155,14,202),(-190,98,139),(70,235,-70)),2,5,16⟩
/-- Rotation entry 5809 in the three-prime certificates modulo 17. -/
def o17x5809 : Panels.Entry := ⟨((155,202,-14),(190,-139,98),(-70,70,235)),4,5,13⟩
/-- Rotation entry 5810 in the three-prime certificates modulo 17. -/
def o17x5810 : Panels.Entry := ⟨((-187,170,34),(-110,-155,170),(-134,-110,-187)),2,2,1⟩
/-- Rotation entry 5811 in the three-prime certificates modulo 17. -/
def o17x5811 : Panels.Entry := ⟨((5,170,190),(230,-85,70),(-110,-170,155)),2,0,3⟩
/-- Rotation entry 5812 in the three-prime certificates modulo 17. -/
def o17x5812 : Panels.Entry := ⟨((149,118,170),(190,5,-170),(82,-226,85)),3,4,1⟩
/-- Rotation entry 5813 in the three-prime certificates modulo 17. -/
def o17x5813 : Panels.Entry := ⟨((-85,82,226),(-170,-190,5),(-170,149,-118)),4,5,18⟩
/-- Rotation entry 5814 in the three-prime certificates modulo 17. -/
def o17x5814 : Panels.Entry := ⟨((-85,170,-170),(-82,-190,-149),(226,-5,-118)),2,3,14⟩
/-- Rotation entry 5815 in the three-prime certificates modulo 17. -/
def o17x5815 : Panels.Entry := ⟨((187,170,34),(110,-155,170),(-134,110,187)),3,3,4⟩
/-- Rotation entry 5816 in the three-prime certificates modulo 17. -/
def o17x5816 : Panels.Entry := ⟨((203,146,-50),(-10,-70,-245),(154,-197,50)),2,4,16⟩
/-- Rotation entry 5817 in the three-prime certificates modulo 17. -/
def o17x5817 : Panels.Entry := ⟨((-85,230,70),(-34,62,-245),(238,91,-10)),2,4,18⟩
/-- Rotation entry 5818 in the three-prime certificates modulo 17. -/
def o17x5818 : Panels.Entry := ⟨((-155,190,-70),(-170,-170,-85),(110,5,-230)),2,0,15⟩
/-- Rotation entry 5819 in the three-prime certificates modulo 17. -/
def o17x5819 : Panels.Entry := ⟨((225,-72,-96),(120,135,180),(0,204,-153)),0,5,13⟩
/-- Rotation entry 5820 in the three-prime certificates modulo 17. -/
def o17x5820 : Panels.Entry := ⟨((85,170,170),(226,5,-118),(-82,190,-149)),4,3,12⟩
/-- Rotation entry 5821 in the three-prime certificates modulo 17. -/
def o17x5821 : Panels.Entry := ⟨((245,34,-62),(-10,238,91),(-70,85,-230)),4,6,2⟩
/-- Rotation entry 5822 in the three-prime certificates modulo 17. -/
def o17x5822 : Panels.Entry := ⟨((85,230,-70),(34,-85,-238),(238,-70,59)),4,2,17⟩
/-- Rotation entry 5823 in the three-prime certificates modulo 17. -/
def o17x5823 : Panels.Entry := ⟨((-37,166,190),(34,-187,170),(-250,-50,-5)),4,4,16⟩
/-- Rotation entry 5824 in the three-prime certificates modulo 17. -/
def o17x5824 : Panels.Entry := ⟨((-85,226,82),(170,-5,190),(-170,-118,149)),4,6,17⟩
/-- Rotation entry 5825 in the three-prime certificates modulo 17. -/
def o17x5825 : Panels.Entry := ⟨((-155,170,-110),(-190,-170,5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 5826 in the three-prime certificates modulo 17. -/
def o17x5826 : Panels.Entry := ⟨((5,226,-118),(190,-82,-149),(170,85,170)),3,6,12⟩
/-- Rotation entry 5827 in the three-prime certificates modulo 17. -/
def o17x5827 : Panels.Entry := ⟨((85,238,-34),(230,-91,-62),(-70,-10,-245)),2,6,7⟩
/-- Rotation entry 5828 in the three-prime certificates modulo 17. -/
def o17x5828 : Panels.Entry := ⟨((-245,62,-34),(-70,-230,85),(10,-91,-238)),4,5,1⟩
/-- Rotation entry 5829 in the three-prime certificates modulo 17. -/
def o17x5829 : Panels.Entry := ⟨((5,22,-254),(110,229,22),(-230,110,5)),4,5,12⟩
/-- Rotation entry 5830 in the three-prime certificates modulo 17. -/
def o17x5830 : Panels.Entry := ⟨((-5,170,190),(118,170,-149),(-226,85,-82)),3,3,2⟩
/-- Rotation entry 5831 in the three-prime certificates modulo 17. -/
def o17x5831 : Panels.Entry := ⟨((-155,-70,-190),(190,-133,-106),(70,206,-133)),4,6,11⟩
/-- Rotation entry 5832 in the three-prime certificates modulo 17. -/
def o17x5832 : Panels.Entry := ⟨((85,-70,-230),(170,-155,110),(170,190,5)),3,0,17⟩
/-- Rotation entry 5833 in the three-prime certificates modulo 17. -/
def o17x5833 : Panels.Entry := ⟨((85,238,34),(170,-34,-187),(170,-85,170)),1,5,0⟩
/-- Rotation entry 5834 in the three-prime certificates modulo 17. -/
def o17x5834 : Panels.Entry := ⟨((5,226,118),(170,85,-170),(190,-82,149)),4,5,11⟩
/-- Rotation entry 5835 in the three-prime certificates modulo 17. -/
def o17x5835 : Panels.Entry := ⟨((153,0,204),(-96,-225,72),(-180,120,135)),0,2,7⟩
/-- Rotation entry 5836 in the three-prime certificates modulo 17. -/
def o17x5836 : Panels.Entry := ⟨((-135,-72,204),(-180,-96,-153),(-120,225,0)),0,5,1⟩
/-- Rotation entry 5837 in the three-prime certificates modulo 17. -/
def o17x5837 : Panels.Entry := ⟨((15,-36,252),(-180,-180,-15),(-180,177,36)),0,5,11⟩
/-- Rotation entry 5838 in the three-prime certificates modulo 17. -/
def o17x5838 : Panels.Entry := ⟨((-85,238,34),(70,59,-238),(230,70,85)),4,5,4⟩
/-- Rotation entry 5839 in the three-prime certificates modulo 17. -/
def o17x5839 : Panels.Entry := ⟨((-245,-10,70),(-50,203,-146),(50,154,197)),3,5,14⟩
/-- Rotation entry 5840 in the three-prime certificates modulo 17. -/
def o17x5840 : Panels.Entry := ⟨((-149,-170,118),(82,85,226),(190,-170,-5)),1,2,3⟩
/-- Rotation entry 5841 in the three-prime certificates modulo 17. -/
def o17x5841 : Panels.Entry := ⟨((-85,-238,-34),(-230,70,85),(70,-59,238)),1,5,1⟩
/-- Rotation entry 5842 in the three-prime certificates modulo 17. -/
def o17x5842 : Panels.Entry := ⟨((155,-190,-70),(70,133,-206),(-190,-106,-133)),1,5,16⟩
/-- Rotation entry 5843 in the three-prime certificates modulo 17. -/
def o17x5843 : Panels.Entry := ⟨((-133,-106,190),(70,190,155),(206,-133,70)),2,4,9⟩
/-- Rotation entry 5844 in the three-prime certificates modulo 17. -/
def o17x5844 : Panels.Entry := ⟨((-5,-254,-22),(-110,22,-229),(-230,-5,110)),2,5,9⟩
/-- Rotation entry 5845 in the three-prime certificates modulo 17. -/
def o17x5845 : Panels.Entry := ⟨((155,-70,190),(190,133,-106),(70,-206,-133)),2,5,13⟩
/-- Rotation entry 5846 in the three-prime certificates modulo 17. -/
def o17x5846 : Panels.Entry := ⟨((-85,-170,170),(82,149,190),(226,-118,-5)),3,4,16⟩
/-- Rotation entry 5847 in the three-prime certificates modulo 17. -/
def o17x5847 : Panels.Entry := ⟨((85,-238,34),(70,-10,-245),(-230,-91,-62)),3,6,6⟩
/-- Rotation entry 5848 in the three-prime certificates modulo 17. -/
def o17x5848 : Panels.Entry := ⟨((-59,-70,238),(-238,85,-34),(70,230,85)),3,2,1⟩
/-- Rotation entry 5849 in the three-prime certificates modulo 17. -/
def o17x5849 : Panels.Entry := ⟨((85,-70,230),(238,-10,-91),(-34,-245,-62)),4,2,18⟩
/-- Rotation entry 5850 in the three-prime certificates modulo 17. -/
def o17x5850 : Panels.Entry := ⟨((-85,-226,-82),(-170,118,-149),(-170,-5,190)),1,6,17⟩
/-- Rotation entry 5851 in the three-prime certificates modulo 17. -/
def o17x5851 : Panels.Entry := ⟨((-63,-120,-216),(-120,-180,135),(216,-135,12)),0,3,9⟩
/-- Rotation entry 5852 in the three-prime certificates modulo 17. -/
def o17x5852 : Panels.Entry := ⟨((-229,-110,-22),(-22,-5,254),(110,-230,5)),3,2,12⟩
/-- Rotation entry 5853 in the three-prime certificates modulo 17. -/
def o17x5853 : Panels.Entry := ⟨((-155,-170,-110),(-190,170,5),(-70,-85,230)),1,0,3⟩
/-- Rotation entry 5854 in the three-prime certificates modulo 17. -/
def o17x5854 : Panels.Entry := ⟨((-135,-180,-120),(-204,153,0),(-72,-96,225)),0,1,16⟩
/-- Rotation entry 5855 in the three-prime certificates modulo 17. -/
def o17x5855 : Panels.Entry := ⟨((-225,-120,0),(-72,135,204),(96,-180,153)),0,2,1⟩
/-- Rotation entry 5856 in the three-prime certificates modulo 17. -/
def o17x5856 : Panels.Entry := ⟨((5,-22,254),(-230,-110,-5),(110,-229,-22)),1,5,13⟩
/-- Rotation entry 5857 in the three-prime certificates modulo 17. -/
def o17x5857 : Panels.Entry := ⟨((-155,-110,170),(-194,142,-85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 5858 in the three-prime certificates modulo 17. -/
def o17x5858 : Panels.Entry := ⟨((-85,-226,82),(-170,118,149),(170,5,190)),2,5,18⟩
/-- Rotation entry 5859 in the three-prime certificates modulo 17. -/
def o17x5859 : Panels.Entry := ⟨((155,-110,170),(-110,134,187),(-170,-187,34)),3,5,1⟩
/-- Rotation entry 5860 in the three-prime certificates modulo 17. -/
def o17x5860 : Panels.Entry := ⟨((245,10,70),(-34,238,85),(-62,-91,230)),4,1,13⟩
/-- Rotation entry 5861 in the three-prime certificates modulo 17. -/
def o17x5861 : Panels.Entry := ⟨((85,-170,170),(230,5,-110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 5862 in the three-prime certificates modulo 17. -/
def o17x5862 : Panels.Entry := ⟨((187,-170,-34),(50,5,250),(-166,-190,37)),2,2,6⟩
/-- Rotation entry 5863 in the three-prime certificates modulo 17. -/
def o17x5863 : Panels.Entry := ⟨((149,-170,-118),(82,-85,226),(-190,-170,5)),3,2,3⟩
/-- Rotation entry 5864 in the three-prime certificates modulo 17. -/
def o17x5864 : Panels.Entry := ⟨((-187,-170,34),(134,-110,187),(110,-155,-170)),4,2,4⟩
/-- Rotation entry 5865 in the three-prime certificates modulo 17. -/
def o17x5865 : Panels.Entry := ⟨((155,14,202),(70,235,-70),(-190,98,139)),2,5,16⟩
/-- Rotation entry 5866 in the three-prime certificates modulo 17. -/
def o17x5866 : Panels.Entry := ⟨((5,-190,-170),(-226,-82,85),(118,-149,170)),2,4,1⟩
/-- Rotation entry 5867 in the three-prime certificates modulo 17. -/
def o17x5867 : Panels.Entry := ⟨((-85,-34,238),(-230,-62,-91),(70,-245,-10)),2,5,7⟩
/-- Rotation entry 5868 in the three-prime certificates modulo 17. -/
def o17x5868 : Panels.Entry := ⟨((5,-250,-50),(-230,-26,107),(110,-43,226)),2,5,12⟩
/-- Rotation entry 5869 in the three-prime certificates modulo 17. -/
def o17x5869 : Panels.Entry := ⟨((43,-250,-26),(226,50,-107),(-110,5,-230)),3,2,10⟩
/-- Rotation entry 5870 in the three-prime certificates modulo 17. -/
def o17x5870 : Panels.Entry := ⟨((155,-194,58),(-110,-142,-181),(-170,-85,170)),4,5,7⟩
/-- Rotation entry 5871 in the three-prime certificates modulo 17. -/
def o17x5871 : Panels.Entry := ⟨((5,-250,50),(-170,34,187),(190,37,166)),1,5,11⟩
/-- Rotation entry 5872 in the three-prime certificates modulo 17. -/
def o17x5872 : Panels.Entry := ⟨((187,34,170),(-50,250,5),(166,37,-190)),2,4,6⟩
/-- Rotation entry 5873 in the three-prime certificates modulo 17. -/
def o17x5873 : Panels.Entry := ⟨((-133,-190,106),(70,-155,-190),(-206,70,-133)),2,2,14⟩
/-- Rotation entry 5874 in the three-prime certificates modulo 17. -/
def o17x5874 : Panels.Entry := ⟨((-85,-70,230),(238,-59,70),(-34,-238,-85)),1,4,18⟩
/-- Rotation entry 5875 in the three-prime certificates modulo 17. -/
def o17x5875 : Panels.Entry := ⟨((85,170,170),(230,-5,-110),(70,-190,155)),4,0,15⟩
/-- Rotation entry 5876 in the three-prime certificates modulo 17. -/
def o17x5876 : Panels.Entry := ⟨((-5,-110,230),(254,-22,-5),(-22,-229,-110)),2,4,8⟩
/-- Rotation entry 5877 in the three-prime certificates modulo 17. -/
def o17x5877 : Panels.Entry := ⟨((155,70,190),(110,-230,-5),(-170,-85,170)),4,0,11⟩
/-- Rotation entry 5878 in the three-prime certificates modulo 17. -/
def o17x5878 : Panels.Entry := ⟨((197,-146,70),(-154,-203,10),(-50,50,245)),4,4,14⟩
/-- Rotation entry 5879 in the three-prime certificates modulo 17. -/
def o17x5879 : Panels.Entry := ⟨((-245,50,50),(70,197,146),(10,-154,203)),4,5,8⟩
/-- Rotation entry 5880 in the three-prime certificates modulo 17. -/
def o17x5880 : Panels.Entry := ⟨((-5,-170,190),(230,-85,-70),(-110,-170,-155)),1,0,2⟩
/-- Rotation entry 5881 in the three-prime certificates modulo 17. -/
def o17x5881 : Panels.Entry := ⟨((-155,-190,70),(110,-5,230),(170,-170,-85)),3,0,10⟩
/-- Rotation entry 5882 in the three-prime certificates modulo 17. -/
def o17x5882 : Panels.Entry := ⟨((91,-238,10),(62,34,245),(-230,-85,70)),3,4,2⟩
/-- Rotation entry 5883 in the three-prime certificates modulo 17. -/
def o17x5883 : Panels.Entry := ⟨((187,-170,34),(134,110,-187),(-110,-155,-170)),1,3,1⟩
/-- Rotation entry 5884 in the three-prime certificates modulo 17. -/
def o17x5884 : Panels.Entry := ⟨((-85,-142,194),(170,110,155),(170,-181,-58)),1,5,17⟩
/-- Rotation entry 5885 in the three-prime certificates modulo 17. -/
def o17x5885 : Panels.Entry := ⟨((37,-166,190),(250,50,-5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 5886 in the three-prime certificates modulo 17. -/
def o17x5886 : Panels.Entry := ⟨((-181,-170,58),(142,-85,194),(110,-170,-155)),4,3,3⟩
/-- Rotation entry 5887 in the three-prime certificates modulo 17. -/
def o17x5887 : Panels.Entry := ⟨((85,-230,70),(170,5,-190),(-170,-110,-155)),1,0,17⟩
/-- Rotation entry 5888 in the three-prime certificates modulo 17. -/
def o17x5888 : Panels.Entry := ⟨((-5,22,-254),(-230,-110,-5),(110,-229,-22)),1,5,13⟩
/-- Rotation entry 5889 in the three-prime certificates modulo 17. -/
def o17x5889 : Panels.Entry := ⟨((-5,-110,-230),(250,43,-26),(50,-226,107)),1,5,7⟩
/-- Rotation entry 5890 in the three-prime certificates modulo 17. -/
def o17x5890 : Panels.Entry := ⟨((107,-230,26),(-50,5,250),(-226,-110,-43)),3,2,7⟩
/-- Rotation entry 5891 in the three-prime certificates modulo 17. -/
def o17x5891 : Panels.Entry := ⟨((-85,34,-238),(-230,62,91),(-70,-245,-10)),3,5,6⟩
/-- Rotation entry 5892 in the three-prime certificates modulo 17. -/
def o17x5892 : Panels.Entry := ⟨((85,-226,82),(-170,5,190),(-170,-118,-149)),3,5,18⟩
/-- Rotation entry 5893 in the three-prime certificates modulo 17. -/
def o17x5893 : Panels.Entry := ⟨((-85,-170,-170),(142,110,-181),(-194,155,-58)),4,3,15⟩
/-- Rotation entry 5894 in the three-prime certificates modulo 17. -/
def o17x5894 : Panels.Entry := ⟨((-5,-250,50),(170,34,187),(190,-37,-166)),4,5,14⟩
/-- Rotation entry 5895 in the three-prime certificates modulo 17. -/
def o17x5895 : Panels.Entry := ⟨((-203,-10,-154),(-50,245,50),(-146,-70,197)),4,2,16⟩
/-- Rotation entry 5896 in the three-prime certificates modulo 17. -/
def o17x5896 : Panels.Entry := ⟨((-5,-254,22),(110,-22,-229),(-230,-5,-110)),1,6,10⟩
/-- Rotation entry 5897 in the three-prime certificates modulo 17. -/
def o17x5897 : Panels.Entry := ⟨((-149,-82,-190),(170,85,-170),(-118,226,-5)),4,1,7⟩
/-- Rotation entry 5898 in the three-prime certificates modulo 17. -/
def o17x5898 : Panels.Entry := ⟨((-155,-194,-58),(-110,142,-181),(-170,85,170)),2,6,5⟩
/-- Rotation entry 5899 in the three-prime certificates modulo 17. -/
def o17x5899 : Panels.Entry := ⟨((-85,-170,170),(-226,-5,-118),(-82,190,149)),3,2,11⟩
/-- Rotation entry 5900 in the three-prime certificates modulo 17. -/
def o17x5900 : Panels.Entry := ⟨((107,-50,226),(26,250,43),(-230,5,110)),4,2,15⟩
/-- Rotation entry 5901 in the three-prime certificates modulo 17. -/
def o17x5901 : Panels.Entry := ⟨((-133,-70,206),(190,-155,70),(-106,-190,-133)),1,2,7⟩
/-- Rotation entry 5902 in the three-prime certificates modulo 17. -/
def o17x5902 : Panels.Entry := ⟨((-197,-70,-146),(-50,245,-50),(-154,10,203)),3,2,15⟩
/-- Rotation entry 5903 in the three-prime certificates modulo 17. -/
def o17x5903 : Panels.Entry := ⟨((149,-82,190),(170,-85,-170),(118,226,5)),2,4,5⟩
/-- Rotation entry 5904 in the three-prime certificates modulo 17. -/
def o17x5904 : Panels.Entry := ⟨((-149,-82,190),(-118,226,5),(170,85,170)),3,1,8⟩
/-- Rotation entry 5905 in the three-prime certificates modulo 17. -/
def o17x5905 : Panels.Entry := ⟨((203,154,-10),(146,-197,-70),(50,-50,245)),3,1,13⟩
/-- Rotation entry 5906 in the three-prime certificates modulo 17. -/
def o17x5906 : Panels.Entry := ⟨((139,-70,202),(190,-70,-155),(-98,-235,-14)),3,2,8⟩
/-- Rotation entry 5907 in the three-prime certificates modulo 17. -/
def o17x5907 : Panels.Entry := ⟨((197,154,50),(146,-203,50),(-70,10,245)),3,4,6⟩
/-- Rotation entry 5908 in the three-prime certificates modulo 17. -/
def o17x5908 : Panels.Entry := ⟨((-133,106,190),(-70,190,-155),(206,133,70)),4,1,15⟩
/-- Rotation entry 5909 in the three-prime certificates modulo 17. -/
def o17x5909 : Panels.Entry := ⟨((-5,230,110),(22,110,-229),(254,-5,22)),4,2,7⟩
/-- Rotation entry 5910 in the three-prime certificates modulo 17. -/
def o17x5910 : Panels.Entry := ⟨((107,-50,226),(-26,-250,-43),(-230,5,110)),4,2,15⟩
/-- Rotation entry 5911 in the three-prime certificates modulo 17. -/
def o17x5911 : Panels.Entry := ⟨((-39,0,252),(0,-255,0),(-252,0,-39)),0,3,3⟩
/-- Rotation entry 5912 in the three-prime certificates modulo 17. -/
def o17x5912 : Panels.Entry := ⟨((-85,-34,238),(-70,-238,-59),(-230,85,-70)),2,5,3⟩
/-- Rotation entry 5913 in the three-prime certificates modulo 17. -/
def o17x5913 : Panels.Entry := ⟨((-187,34,170),(-166,37,-190),(-50,-250,-5)),3,1,7⟩
/-- Rotation entry 5914 in the three-prime certificates modulo 17. -/
def o17x5914 : Panels.Entry := ⟨((-245,-50,50),(-70,146,-197),(-10,203,154)),2,5,6⟩
/-- Rotation entry 5915 in the three-prime certificates modulo 17. -/
def o17x5915 : Panels.Entry := ⟨((-5,110,230),(254,22,-5),(22,-229,110)),4,1,6⟩
/-- Rotation entry 5916 in the three-prime certificates modulo 17. -/
def o17x5916 : Panels.Entry := ⟨((85,-142,194),(-170,-181,-58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 5917 in the three-prime certificates modulo 17. -/
def o17x5917 : Panels.Entry := ⟨((5,-118,226),(-170,-170,-85),(190,-149,-82)),2,5,15⟩
/-- Rotation entry 5918 in the three-prime certificates modulo 17. -/
def o17x5918 : Panels.Entry := ⟨((-15,-180,-180),(180,-135,120),(180,120,-135)),0,0,5⟩
/-- Rotation entry 5919 in the three-prime certificates modulo 17. -/
def o17x5919 : Panels.Entry := ⟨((5,50,-250),(-250,50,5),(-50,-245,-50)),1,0,9⟩
/-- Rotation entry 5920 in the three-prime certificates modulo 17. -/
def o17x5920 : Panels.Entry := ⟨((155,-70,-190),(170,-85,170),(110,230,5)),1,0,14⟩
/-- Rotation entry 5921 in the three-prime certificates modulo 17. -/
def o17x5921 : Panels.Entry := ⟨((245,70,10),(62,-230,91),(34,-85,-238)),4,2,10⟩
/-- Rotation entry 5922 in the three-prime certificates modulo 17. -/
def o17x5922 : Panels.Entry := ⟨((-5,170,-190),(50,187,166),(-250,34,37)),4,5,3⟩
/-- Rotation entry 5923 in the three-prime certificates modulo 17. -/
def o17x5923 : Panels.Entry := ⟨((5,190,-170),(50,166,187),(-250,37,34)),4,6,4⟩
/-- Rotation entry 5924 in the three-prime certificates modulo 17. -/
def o17x5924 : Panels.Entry := ⟨((-85,-34,-238),(230,62,-91),(-70,245,-10)),1,6,8⟩
/-- Rotation entry 5925 in the three-prime certificates modulo 17. -/
def o17x5925 : Panels.Entry := ⟨((85,-142,-194),(170,181,-58),(-170,110,-155)),3,6,18⟩
/-- Rotation entry 5926 in the three-prime certificates modulo 17. -/
def o17x5926 : Panels.Entry := ⟨((-91,-62,-230),(-238,34,85),(-10,-245,70)),4,4,13⟩
/-- Rotation entry 5927 in the three-prime certificates modulo 17. -/
def o17x5927 : Panels.Entry := ⟨((91,-10,-238),(-230,-70,-85),(62,-245,34)),4,3,4⟩
/-- Rotation entry 5928 in the three-prime certificates modulo 17. -/
def o17x5928 : Panels.Entry := ⟨((5,-230,-110),(50,-107,226),(250,26,-43)),4,6,7⟩
/-- Rotation entry 5929 in the three-prime certificates modulo 17. -/
def o17x5929 : Panels.Entry := ⟨((107,-50,-226),(230,-5,110),(26,250,-43)),3,3,16⟩
/-- Rotation entry 5930 in the three-prime certificates modulo 17. -/
def o17x5930 : Panels.Entry := ⟨((-149,-170,-118),(190,-170,5),(82,85,-226)),2,3,2⟩
/-- Rotation entry 5931 in the three-prime certificates modulo 17. -/
def o17x5931 : Panels.Entry := ⟨((135,-12,-216),(120,216,63),(-180,135,-120)),0,5,5⟩
/-- Rotation entry 5932 in the three-prime certificates modulo 17. -/
def o17x5932 : Panels.Entry := ⟨((107,50,-226),(230,5,110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 5933 in the three-prime certificates modulo 17. -/
def o17x5933 : Panels.Entry := ⟨((-5,-170,-190),(250,34,-37),(-50,187,-166)),2,6,3⟩
/-- Rotation entry 5934 in the three-prime certificates modulo 17. -/
def o17x5934 : Panels.Entry := ⟨((-37,190,-166),(34,170,187),(250,5,-50)),3,2,13⟩
/-- Rotation entry 5935 in the three-prime certificates modulo 17. -/
def o17x5935 : Panels.Entry := ⟨((187,34,-170),(166,37,190),(-50,250,-5)),1,4,5⟩
/-- Rotation entry 5936 in the three-prime certificates modulo 17. -/
def o17x5936 : Panels.Entry := ⟨((181,110,-142),(58,155,194),(-170,170,-85)),4,2,9⟩
/-- Rotation entry 5937 in the three-prime certificates modulo 17. -/
def o17x5937 : Panels.Entry := ⟨((-149,-190,-82),(170,-170,85),(118,5,-226)),4,2,6⟩
/-- Rotation entry 5938 in the three-prime certificates modulo 17. -/
def o17x5938 : Panels.Entry := ⟨((177,36,-180),(-36,252,15),(-180,-15,-180)),0,1,9⟩
/-- Rotation entry 5939 in the three-prime certificates modulo 17. -/
def o17x5939 : Panels.Entry := ⟨((181,142,-110),(-58,194,155),(-170,85,-170)),1,4,14⟩
/-- Rotation entry 5940 in the three-prime certificates modulo 17. -/
def o17x5940 : Panels.Entry := ⟨((-133,70,-206),(-106,190,133),(-190,-155,70)),4,3,6⟩
/-- Rotation entry 5941 in the three-prime certificates modulo 17. -/
def o17x5941 : Panels.Entry := ⟨((-155,-70,-190),(190,-133,-106),(-70,-206,133)),4,6,11⟩
/-- Rotation entry 5942 in the three-prime certificates modulo 17. -/
def o17x5942 : Panels.Entry := ⟨((-85,-82,-226),(170,149,-118),(-170,190,-5)),1,5,18⟩
/-- Rotation entry 5943 in the three-prime certificates modulo 17. -/
def o17x5943 : Panels.Entry := ⟨((-245,70,10),(34,85,238),(62,230,-91)),1,3,15⟩
/-- Rotation entry 5944 in the three-prime certificates modulo 17. -/
def o17x5944 : Panels.Entry := ⟨((155,58,194),(-170,170,85),(-110,-181,142)),3,5,5⟩
/-- Rotation entry 5945 in the three-prime certificates modulo 17. -/
def o17x5945 : Panels.Entry := ⟨((225,72,96),(0,-204,153),(120,-135,-180)),0,5,12⟩
/-- Rotation entry 5946 in the three-prime certificates modulo 17. -/
def o17x5946 : Panels.Entry := ⟨((225,96,-72),(0,-153,-204),(120,-180,135)),0,5,16⟩
/-- Rotation entry 5947 in the three-prime certificates modulo 17. -/
def o17x5947 : Panels.Entry := ⟨((-5,110,-230),(-254,-22,-5),(-22,229,110)),3,1,5⟩
/-- Rotation entry 5948 in the three-prime certificates modulo 17. -/
def o17x5948 : Panels.Entry := ⟨((37,34,250),(-190,170,5),(-166,-187,50)),1,4,3⟩
/-- Rotation entry 5949 in the three-prime certificates modulo 17. -/
def o17x5949 : Panels.Entry := ⟨((133,190,-106),(-206,70,-133),(-70,155,190)),2,2,14⟩
/-- Rotation entry 5950 in the three-prime certificates modulo 17. -/
def o17x5950 : Panels.Entry := ⟨((37,-34,-250),(-190,-170,-5),(166,-187,50)),4,1,2⟩
/-- Rotation entry 5951 in the three-prime certificates modulo 17. -/
def o17x5951 : Panels.Entry := ⟨((43,-250,26),(110,-5,-230),(226,50,107)),4,3,9⟩
/-- Rotation entry 5952 in the three-prime certificates modulo 17. -/
def o17x5952 : Panels.Entry := ⟨((177,-180,36),(180,180,15),(-36,15,252)),0,2,11⟩
/-- Rotation entry 5953 in the three-prime certificates modulo 17. -/
def o17x5953 : Panels.Entry := ⟨((43,26,250),(-226,-107,50),(110,-230,5)),3,4,12⟩
/-- Rotation entry 5954 in the three-prime certificates modulo 17. -/
def o17x5954 : Panels.Entry := ⟨((-85,-70,-230),(-238,59,70),(-34,-238,85)),2,4,17⟩
/-- Rotation entry 5955 in the three-prime certificates modulo 17. -/
def o17x5955 : Panels.Entry := ⟨((133,-70,-206),(190,155,70),(-106,190,-133)),3,2,5⟩
/-- Rotation entry 5956 in the three-prime certificates modulo 17. -/
def o17x5956 : Panels.Entry := ⟨((187,-34,170),(-110,170,155),(134,187,-110)),4,1,3⟩
/-- Rotation entry 5957 in the three-prime certificates modulo 17. -/
def o17x5957 : Panels.Entry := ⟨((139,-202,-70),(98,-14,235),(-190,-155,70)),4,4,6⟩
/-- Rotation entry 5958 in the three-prime certificates modulo 17. -/
def o17x5958 : Panels.Entry := ⟨((203,-50,-146),(154,50,197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 5959 in the three-prime certificates modulo 17. -/
def o17x5959 : Panels.Entry := ⟨((155,170,110),(-110,187,-134),(170,-34,-187)),1,5,3⟩
/-- Rotation entry 5960 in the three-prime certificates modulo 17. -/
def o17x5960 : Panels.Entry := ⟨((245,62,-34),(10,91,238),(70,-230,85)),1,5,4⟩
/-- Rotation entry 5961 in the three-prime certificates modulo 17. -/
def o17x5961 : Panels.Entry := ⟨((85,34,-238),(-230,-62,-91),(-70,245,10)),2,5,7⟩
/-- Rotation entry 5962 in the three-prime certificates modulo 17. -/
def o17x5962 : Panels.Entry := ⟨((187,-134,-110),(-34,-187,170),(-170,-110,-155)),1,1,17⟩
/-- Rotation entry 5963 in the three-prime certificates modulo 17. -/
def o17x5963 : Panels.Entry := ⟨((181,-142,-110),(-170,-85,-170),(-58,-194,155)),3,1,12⟩
/-- Rotation entry 5964 in the three-prime certificates modulo 17. -/
def o17x5964 : Panels.Entry := ⟨((-5,-190,170),(-118,-149,-170),(-226,82,85)),4,1,4⟩
/-- Rotation entry 5965 in the three-prime certificates modulo 17. -/
def o17x5965 : Panels.Entry := ⟨((-235,-70,70),(14,-202,-155),(-98,139,-190)),2,4,7⟩
/-- Rotation entry 5966 in the three-prime certificates modulo 17. -/
def o17x5966 : Panels.Entry := ⟨((-155,110,170),(194,142,85),(58,-181,170)),4,1,1⟩
/-- Rotation entry 5967 in the three-prime certificates modulo 17. -/
def o17x5967 : Panels.Entry := ⟨((91,62,230),(10,245,-70),(-238,34,85)),4,4,13⟩
/-- Rotation entry 5968 in the three-prime certificates modulo 17. -/
def o17x5968 : Panels.Entry := ⟨((-197,50,154),(70,245,10),(146,-50,203)),3,2,6⟩
/-- Rotation entry 5969 in the three-prime certificates modulo 17. -/
def o17x5969 : Panels.Entry := ⟨((-235,-70,70),(98,-190,139),(14,155,202)),2,2,7⟩
/-- Rotation entry 5970 in the three-prime certificates modulo 17. -/
def o17x5970 : Panels.Entry := ⟨((-107,-50,-226),(26,-250,43),(-230,-5,110)),2,2,9⟩
/-- Rotation entry 5971 in the three-prime certificates modulo 17. -/
def o17x5971 : Panels.Entry := ⟨((-187,-34,-170),(134,-187,-110),(-110,-170,155)),2,4,3⟩
/-- Rotation entry 5972 in the three-prime certificates modulo 17. -/
def o17x5972 : Panels.Entry := ⟨((-245,62,-34),(70,230,-85),(10,-91,-238)),4,5,1⟩
/-- Rotation entry 5973 in the three-prime certificates modulo 17. -/
def o17x5973 : Panels.Entry := ⟨((-43,-26,250),(-226,-107,-50),(-110,230,5)),4,4,11⟩
/-- Rotation entry 5974 in the three-prime certificates modulo 17. -/
def o17x5974 : Panels.Entry := ⟨((-187,110,134),(34,-170,187),(170,155,110)),1,2,18⟩
/-- Rotation entry 5975 in the three-prime certificates modulo 17. -/
def o17x5975 : Panels.Entry := ⟨((85,170,-170),(-142,-110,-181),(-194,155,58)),3,2,16⟩
/-- Rotation entry 5976 in the three-prime certificates modulo 17. -/
def o17x5976 : Panels.Entry := ⟨((-135,-180,-120),(-72,-96,225),(-204,153,0)),0,1,16⟩
/-- Rotation entry 5977 in the three-prime certificates modulo 17. -/
def o17x5977 : Panels.Entry := ⟨((-245,-50,-50),(10,-203,154),(70,-146,-197)),1,6,5⟩
/-- Rotation entry 5978 in the three-prime certificates modulo 17. -/
def o17x5978 : Panels.Entry := ⟨((-91,230,-62),(238,85,-34),(-10,-70,-245)),2,3,16⟩
/-- Rotation entry 5979 in the three-prime certificates modulo 17. -/
def o17x5979 : Panels.Entry := ⟨((-91,10,-238),(62,-245,-34),(-230,-70,85)),3,2,4⟩
/-- Rotation entry 5980 in the three-prime certificates modulo 17. -/
def o17x5980 : Panels.Entry := ⟨((-187,-170,-34),(-50,5,250),(-166,190,-37)),3,3,7⟩
/-- Rotation entry 5981 in the three-prime certificates modulo 17. -/
def o17x5981 : Panels.Entry := ⟨((-235,-14,-98),(-70,-155,190),(70,-202,-139)),4,6,12⟩
/-- Rotation entry 5982 in the three-prime certificates modulo 17. -/
def o17x5982 : Panels.Entry := ⟨((-155,110,-170),(58,-181,-170),(194,142,-85)),3,1,1⟩
/-- Rotation entry 5983 in the three-prime certificates modulo 17. -/
def o17x5983 : Panels.Entry := ⟨((-155,-190,-70),(70,-133,206),(190,-106,-133)),4,5,9⟩
/-- Rotation entry 5984 in the three-prime certificates modulo 17. -/
def o17x5984 : Panels.Entry := ⟨((15,-36,-252),(180,180,-15),(-180,177,-36)),0,6,12⟩
/-- Rotation entry 5985 in the three-prime certificates modulo 17. -/
def o17x5985 : Panels.Entry := ⟨((139,190,-98),(202,-155,-14),(-70,-70,-235)),1,2,12⟩
/-- Rotation entry 5986 in the three-prime certificates modulo 17. -/
def o17x5986 : Panels.Entry := ⟨((85,194,-142),(170,58,181),(170,-155,-110)),4,6,18⟩
/-- Rotation entry 5987 in the three-prime certificates modulo 17. -/
def o17x5987 : Panels.Entry := ⟨((-107,50,226),(-26,-250,43),(230,-5,110)),3,3,16⟩
/-- Rotation entry 5988 in the three-prime certificates modulo 17. -/
def o17x5988 : Panels.Entry := ⟨((-5,190,170),(250,37,-34),(50,-166,187)),2,5,1⟩
/-- Rotation entry 5989 in the three-prime certificates modulo 17. -/
def o17x5989 : Panels.Entry := ⟨((-85,142,-194),(-170,-181,-58),(-170,110,155)),4,5,17⟩
/-- Rotation entry 5990 in the three-prime certificates modulo 17. -/
def o17x5990 : Panels.Entry := ⟨((155,70,-190),(-190,133,-106),(70,206,133)),3,5,12⟩
/-- Rotation entry 5991 in the three-prime certificates modulo 17. -/
def o17x5991 : Panels.Entry := ⟨((-181,170,-58),(-142,-85,194),(110,170,155)),1,2,2⟩
/-- Rotation entry 5992 in the three-prime certificates modulo 17. -/
def o17x5992 : Panels.Entry := ⟨((-91,238,10),(-62,-34,245),(230,85,70)),4,4,3⟩
/-- Rotation entry 5993 in the three-prime certificates modulo 17. -/
def o17x5993 : Panels.Entry := ⟨((-203,10,-154),(-146,70,197),(50,245,-50)),2,2,10⟩
/-- Rotation entry 5994 in the three-prime certificates modulo 17. -/
def o17x5994 : Panels.Entry := ⟨((-133,106,-190),(-206,-133,70),(70,-190,-155)),3,1,16⟩
/-- Rotation entry 5995 in the three-prime certificates modulo 17. -/
def o17x5995 : Panels.Entry := ⟨((139,202,70),(-98,-14,235),(-190,155,-70)),1,1,7⟩
/-- Rotation entry 5996 in the three-prime certificates modulo 17. -/
def o17x5996 : Panels.Entry := ⟨((37,-250,-34),(190,5,170),(-166,-50,187)),4,2,1⟩
/-- Rotation entry 5997 in the three-prime certificates modulo 17. -/
def o17x5997 : Panels.Entry := ⟨((245,-50,50),(10,203,154),(-70,-146,197)),3,5,7⟩
/-- Rotation entry 5998 in the three-prime certificates modulo 17. -/
def o17x5998 : Panels.Entry := ⟨((37,-190,-166),(-34,-170,187),(-250,-5,-50)),4,3,14⟩
/-- Rotation entry 5999 in the three-prime certificates modulo 17. -/
def o17x5999 : Panels.Entry := ⟨((91,-230,-62),(238,85,34),(-10,-70,245)),1,2,15⟩
/-- Rotation entry 6000 in the three-prime certificates modulo 17. -/
def o17x6000 : Panels.Entry := ⟨((-187,50,166),(-34,-250,37),(170,5,190)),2,3,18⟩
/-- Rotation entry 6001 in the three-prime certificates modulo 17. -/
def o17x6001 : Panels.Entry := ⟨((197,-50,154),(146,-50,-203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 6002 in the three-prime certificates modulo 17. -/
def o17x6002 : Panels.Entry := ⟨((-5,118,226),(170,170,-85),(-190,149,-82)),1,6,16⟩
/-- Rotation entry 6003 in the three-prime certificates modulo 17. -/
def o17x6003 : Panels.Entry := ⟨((-37,190,166),(250,5,50),(-34,-170,187)),4,3,14⟩
/-- Rotation entry 6004 in the three-prime certificates modulo 17. -/
def o17x6004 : Panels.Entry := ⟨((-245,-50,50),(-10,-154,-203),(70,-197,146)),2,6,6⟩
/-- Rotation entry 6005 in the three-prime certificates modulo 17. -/
def o17x6005 : Panels.Entry := ⟨((59,-70,238),(238,85,-34),(70,-230,-85)),2,3,4⟩
/-- Rotation entry 6006 in the three-prime certificates modulo 17. -/
def o17x6006 : Panels.Entry := ⟨((-181,-110,-142),(-170,170,85),(-58,-155,194)),3,3,10⟩
/-- Rotation entry 6007 in the three-prime certificates modulo 17. -/
def o17x6007 : Panels.Entry := ⟨((-229,22,-110),(-22,-254,-5),(-110,5,230)),4,4,9⟩
/-- Rotation entry 6008 in the three-prime certificates modulo 17. -/
def o17x6008 : Panels.Entry := ⟨((187,34,170),(-34,-238,85),(-170,85,170)),2,4,0⟩
/-- Rotation entry 6009 in the three-prime certificates modulo 17. -/
def o17x6009 : Panels.Entry := ⟨((155,-110,170),(-190,-5,170),(70,230,85)),3,0,1⟩
/-- Rotation entry 6010 in the three-prime certificates modulo 17. -/
def o17x6010 : Panels.Entry := ⟨((235,-70,70),(-70,-245,-10),(-70,10,245)),3,0,6⟩
/-- Rotation entry 6011 in the three-prime certificates modulo 17. -/
def o17x6011 : Panels.Entry := ⟨((153,204,0),(-180,135,-120),(96,-72,-225)),0,1,5⟩
/-- Rotation entry 6012 in the three-prime certificates modulo 17. -/
def o17x6012 : Panels.Entry := ⟨((231,-108,0),(-108,-231,0),(0,0,255)),0,4,1⟩
/-- Rotation entry 6013 in the three-prime certificates modulo 17. -/
def o17x6013 : Panels.Entry := ⟨((225,-72,96),(0,-204,-153),(-120,-135,180)),0,6,14⟩
/-- Rotation entry 6014 in the three-prime certificates modulo 17. -/
def o17x6014 : Panels.Entry := ⟨((255,0,0),(0,-108,-231),(0,-231,108)),0,6,17⟩
/-- Rotation entry 6015 in the three-prime certificates modulo 17. -/
def o17x6015 : Panels.Entry := ⟨((245,-70,-10),(-62,-230,91),(34,85,238)),1,3,15⟩
/-- Rotation entry 6016 in the three-prime certificates modulo 17. -/
def o17x6016 : Panels.Entry := ⟨((235,-14,-98),(-70,-202,-139),(70,-155,190)),1,6,13⟩
/-- Rotation entry 6017 in the three-prime certificates modulo 17. -/
def o17x6017 : Panels.Entry := ⟨((187,-134,110),(-170,-110,155),(34,187,170)),2,1,18⟩
/-- Rotation entry 6018 in the three-prime certificates modulo 17. -/
def o17x6018 : Panels.Entry := ⟨((-5,190,170),(-50,166,-187),(250,37,-34)),2,5,1⟩
/-- Rotation entry 6019 in the three-prime certificates modulo 17. -/
def o17x6019 : Panels.Entry := ⟨((155,-70,190),(-190,-133,106),(-70,206,133)),2,5,13⟩
/-- Rotation entry 6020 in the three-prime certificates modulo 17. -/
def o17x6020 : Panels.Entry := ⟨((235,-14,98),(70,-155,-190),(-70,-202,139)),2,5,14⟩
/-- Rotation entry 6021 in the three-prime certificates modulo 17. -/
def o17x6021 : Panels.Entry := ⟨((5,170,190),(-50,187,-166),(250,34,-37)),2,6,3⟩
/-- Rotation entry 6022 in the three-prime certificates modulo 17. -/
def o17x6022 : Panels.Entry := ⟨((245,-50,50),(-10,-203,-154),(-70,-146,197)),3,5,7⟩
/-- Rotation entry 6023 in the three-prime certificates modulo 17. -/
def o17x6023 : Panels.Entry := ⟨((245,70,-10),(-50,146,-203),(50,-197,-154)),3,6,9⟩
/-- Rotation entry 6024 in the three-prime certificates modulo 17. -/
def o17x6024 : Panels.Entry := ⟨((235,98,-14),(70,-190,-155),(-70,139,-202)),3,6,16⟩
/-- Rotation entry 6025 in the three-prime certificates modulo 17. -/
def o17x6025 : Panels.Entry := ⟨((181,-142,110),(-170,-85,170),(58,194,155)),4,1,11⟩
/-- Rotation entry 6026 in the three-prime certificates modulo 17. -/
def o17x6026 : Panels.Entry := ⟨((133,-70,206),(-106,190,133),(190,155,-70)),4,3,6⟩
/-- Rotation entry 6027 in the three-prime certificates modulo 17. -/
def o17x6027 : Panels.Entry := ⟨((229,110,-22),(-22,-5,-254),(110,-230,-5)),4,3,11⟩
/-- Rotation entry 6028 in the three-prime certificates modulo 17. -/
def o17x6028 : Panels.Entry := ⟨((139,-190,98),(-70,70,235),(202,155,14)),4,3,13⟩
/-- Rotation entry 6029 in the three-prime certificates modulo 17. -/
def o17x6029 : Panels.Entry := ⟨((59,238,70),(-70,85,-230),(238,-34,-85)),4,4,2⟩
/-- Rotation entry 6030 in the three-prime certificates modulo 17. -/
def o17x6030 : Panels.Entry := ⟨((139,98,-190),(-70,235,70),(202,14,155)),4,4,10⟩
/-- Rotation entry 6031 in the three-prime certificates modulo 17. -/
def o17x6031 : Panels.Entry := ⟨((85,170,170),(-226,118,-5),(82,149,-190)),4,4,15⟩
/-- Rotation entry 6032 in the three-prime certificates modulo 17. -/
def o17x6032 : Panels.Entry := ⟨((-85,170,170),(-238,-85,-34),(-34,170,-187)),1,2,0⟩
/-- Rotation entry 6033 in the three-prime certificates modulo 17. -/
def o17x6033 : Panels.Entry := ⟨((187,-34,170),(34,-238,-85),(-170,-85,170)),4,1,0⟩
/-- Rotation entry 6034 in the three-prime certificates modulo 17. -/
def o17x6034 : Panels.Entry := ⟨((-85,34,238),(-170,170,-85),(170,187,34)),4,6,0⟩
/-- Rotation entry 6035 in the three-prime certificates modulo 17. -/
def o17x6035 : Panels.Entry := ⟨((225,120,0),(0,0,-255),(120,-225,0)),0,0,1⟩
/-- Rotation entry 6036 in the three-prime certificates modulo 17. -/
def o17x6036 : Panels.Entry := ⟨((-15,180,180),(-180,-135,120),(-180,120,-135)),0,0,8⟩
/-- Rotation entry 6037 in the three-prime certificates modulo 17. -/
def o17x6037 : Panels.Entry := ⟨((-85,170,170),(70,190,-155),(230,5,110)),1,0,10⟩
/-- Rotation entry 6038 in the three-prime certificates modulo 17. -/
def o17x6038 : Panels.Entry := ⟨((135,180,-120),(-72,-96,-225),(204,-153,0)),0,1,15⟩
/-- Rotation entry 6039 in the three-prime certificates modulo 17. -/
def o17x6039 : Panels.Entry := ⟨((63,120,216),(-120,-180,135),(-216,135,-12)),0,3,9⟩
/-- Rotation entry 6040 in the three-prime certificates modulo 17. -/
def o17x6040 : Panels.Entry := ⟨((-39,252,0),(0,0,-255),(252,39,0)),0,4,4⟩
/-- Rotation entry 6041 in the three-prime certificates modulo 17. -/
def o17x6041 : Panels.Entry := ⟨((135,-72,204),(-120,-225,0),(-180,96,153)),0,5,4⟩
/-- Rotation entry 6042 in the three-prime certificates modulo 17. -/
def o17x6042 : Panels.Entry := ⟨((-15,-36,252),(-180,180,15),(180,177,36)),0,5,14⟩
/-- Rotation entry 6043 in the three-prime certificates modulo 17. -/
def o17x6043 : Panels.Entry := ⟨((-135,-12,216),(-120,216,-63),(180,135,120)),0,6,7⟩
/-- Rotation entry 6044 in the three-prime certificates modulo 17. -/
def o17x6044 : Panels.Entry := ⟨((15,252,-36),(180,-36,-177),(180,15,180)),0,6,9⟩
/-- Rotation entry 6045 in the three-prime certificates modulo 17. -/
def o17x6045 : Panels.Entry := ⟨((37,34,250),(-166,-187,50),(-190,170,5)),1,4,3⟩
/-- Rotation entry 6046 in the three-prime certificates modulo 17. -/
def o17x6046 : Panels.Entry := ⟨((43,226,-110),(-26,-107,-230),(250,-50,-5)),1,4,9⟩
/-- Rotation entry 6047 in the three-prime certificates modulo 17. -/
def o17x6047 : Panels.Entry := ⟨((-155,190,70),(14,98,-235),(202,139,70)),1,4,16⟩
/-- Rotation entry 6048 in the three-prime certificates modulo 17. -/
def o17x6048 : Panels.Entry := ⟨((245,50,50),(-10,203,-154),(70,-146,-197)),1,6,5⟩
/-- Rotation entry 6049 in the three-prime certificates modulo 17. -/
def o17x6049 : Panels.Entry := ⟨((-181,110,142),(-58,155,-194),(170,170,85)),2,2,15⟩
/-- Rotation entry 6050 in the three-prime certificates modulo 17. -/
def o17x6050 : Panels.Entry := ⟨((245,62,34),(70,-230,-85),(-10,-91,238)),2,6,4⟩
/-- Rotation entry 6051 in the three-prime certificates modulo 17. -/
def o17x6051 : Panels.Entry := ⟨((85,170,-170),(82,-190,-149),(226,5,118)),3,2,11⟩
/-- Rotation entry 6052 in the three-prime certificates modulo 17. -/
def o17x6052 : Panels.Entry := ⟨((85,-170,170),(-230,-110,5),(-70,155,190)),2,0,14⟩
/-- Rotation entry 6053 in the three-prime certificates modulo 17. -/
def o17x6053 : Panels.Entry := ⟨((5,250,50),(250,5,-50),(50,-50,245)),3,0,13⟩
/-- Rotation entry 6054 in the three-prime certificates modulo 17. -/
def o17x6054 : Panels.Entry := ⟨((-149,118,170),(-190,5,-170),(82,226,-85)),2,1,4⟩
/-- Rotation entry 6055 in the three-prime certificates modulo 17. -/
def o17x6055 : Panels.Entry := ⟨((-85,194,142),(-170,-155,110),(-170,58,-181)),2,5,17⟩
/-- Rotation entry 6056 in the three-prime certificates modulo 17. -/
def o17x6056 : Panels.Entry := ⟨((-177,180,36),(-36,15,-252),(180,180,-15)),0,3,12⟩
/-- Rotation entry 6057 in the three-prime certificates modulo 17. -/
def o17x6057 : Panels.Entry := ⟨((-85,230,-70),(-34,-85,-238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 6058 in the three-prime certificates modulo 17. -/
def o17x6058 : Panels.Entry := ⟨((153,180,96),(0,-120,225),(-204,135,72)),0,3,17⟩
/-- Rotation entry 6059 in the three-prime certificates modulo 17. -/
def o17x6059 : Panels.Entry := ⟨((155,58,194),(-170,170,85),(110,181,-142)),3,5,5⟩
/-- Rotation entry 6060 in the three-prime certificates modulo 17. -/
def o17x6060 : Panels.Entry := ⟨((155,-190,70),(-70,-133,-206),(190,106,-133)),2,6,15⟩
/-- Rotation entry 6061 in the three-prime certificates modulo 17. -/
def o17x6061 : Panels.Entry := ⟨((155,70,-190),(-70,-206,-133),(190,-133,106)),3,5,12⟩
/-- Rotation entry 6062 in the three-prime certificates modulo 17. -/
def o17x6062 : Panels.Entry := ⟨((-135,180,120),(-180,-15,-180),(120,180,-135)),0,0,9⟩
/-- Rotation entry 6063 in the three-prime certificates modulo 17. -/
def o17x6063 : Panels.Entry := ⟨((-85,-142,194),(-170,181,58),(170,110,155)),1,5,17⟩
/-- Rotation entry 6064 in the three-prime certificates modulo 17. -/
def o17x6064 : Panels.Entry := ⟨((153,-204,0),(0,0,255),(204,153,0)),0,4,0⟩
/-- Rotation entry 6065 in the three-prime certificates modulo 17. -/
def o17x6065 : Panels.Entry := ⟨((155,190,-70),(-170,170,85),(-110,5,-230)),3,0,10⟩
/-- Rotation entry 6066 in the three-prime certificates modulo 17. -/
def o17x6066 : Panels.Entry := ⟨((225,0,-120),(120,0,225),(0,255,0)),0,0,3⟩
/-- Rotation entry 6067 in the three-prime certificates modulo 17. -/
def o17x6067 : Panels.Entry := ⟨((135,-216,-12),(-180,-120,135),(120,63,216)),0,6,5⟩
/-- Rotation entry 6068 in the three-prime certificates modulo 17. -/
def o17x6068 : Panels.Entry := ⟨((155,70,190),(-110,230,5),(170,85,-170)),4,0,11⟩
/-- Rotation entry 6069 in the three-prime certificates modulo 17. -/
def o17x6069 : Panels.Entry := ⟨((225,72,96),(-120,135,180),(0,204,-153)),0,5,12⟩
/-- Rotation entry 6070 in the three-prime certificates modulo 17. -/
def o17x6070 : Panels.Entry := ⟨((135,72,204),(-120,225,0),(180,96,-153)),0,6,1⟩
/-- Rotation entry 6071 in the three-prime certificates modulo 17. -/
def o17x6071 : Panels.Entry := ⟨((-5,-110,230),(-190,155,70),(170,170,85)),2,0,8⟩
/-- Rotation entry 6072 in the three-prime certificates modulo 17. -/
def o17x6072 : Panels.Entry := ⟨((-59,238,70),(70,85,-230),(238,34,85)),1,1,3⟩
/-- Rotation entry 6073 in the three-prime certificates modulo 17. -/
def o17x6073 : Panels.Entry := ⟨((229,-110,22),(22,-5,-254),(-110,-230,-5)),1,2,14⟩
/-- Rotation entry 6074 in the three-prime certificates modulo 17. -/
def o17x6074 : Panels.Entry := ⟨((85,-170,170),(34,187,170),(238,34,-85)),2,1,0⟩
/-- Rotation entry 6075 in the three-prime certificates modulo 17. -/
def o17x6075 : Panels.Entry := ⟨((187,-50,166),(170,5,-190),(-34,-250,-37)),1,2,17⟩
/-- Rotation entry 6076 in the three-prime certificates modulo 17. -/
def o17x6076 : Panels.Entry := ⟨((155,-58,194),(110,-181,-142),(-170,-170,85)),1,6,7⟩
/-- Rotation entry 6077 in the three-prime certificates modulo 17. -/
def o17x6077 : Panels.Entry := ⟨((255,0,0),(0,255,0),(0,0,-255)),0,0,0⟩
/-- Rotation entry 6078 in the three-prime certificates modulo 17. -/
def o17x6078 : Panels.Entry := ⟨((-5,230,-110),(190,-70,-155),(170,85,170)),3,0,8⟩
/-- Rotation entry 6079 in the three-prime certificates modulo 17. -/
def o17x6079 : Panels.Entry := ⟨((135,204,-72),(-180,153,96),(-120,0,-225)),0,6,3⟩
/-- Rotation entry 6080 in the three-prime certificates modulo 17. -/
def o17x6080 : Panels.Entry := ⟨((235,70,70),(-14,-155,202),(-98,190,139)),1,3,8⟩
/-- Rotation entry 6081 in the three-prime certificates modulo 17. -/
def o17x6081 : Panels.Entry := ⟨((85,70,-230),(-34,-238,-85),(238,-59,70)),1,4,18⟩
/-- Rotation entry 6082 in the three-prime certificates modulo 17. -/
def o17x6082 : Panels.Entry := ⟨((37,166,-190),(-34,-187,-170),(250,-50,5)),2,1,10⟩
/-- Rotation entry 6083 in the three-prime certificates modulo 17. -/
def o17x6083 : Panels.Entry := ⟨((15,180,180),(-36,-177,180),(-252,36,-15)),0,4,5⟩
/-- Rotation entry 6084 in the three-prime certificates modulo 17. -/
def o17x6084 : Panels.Entry := ⟨((-85,170,-170),(34,-170,-187),(238,85,-34)),2,3,0⟩
/-- Rotation entry 6085 in the three-prime certificates modulo 17. -/
def o17x6085 : Panels.Entry := ⟨((203,154,-10),(50,-50,245),(146,-197,-70)),3,1,13⟩
/-- Rotation entry 6086 in the three-prime certificates modulo 17. -/
def o17x6086 : Panels.Entry := ⟨((85,170,170),(170,85,-170),(170,-170,85)),4,0,0⟩
/-- Rotation entry 6087 in the three-prime certificates modulo 17. -/
def o17x6087 : Panels.Entry := ⟨((85,-230,70),(-34,-85,-238),(238,70,-59)),1,3,17⟩
/-- Rotation entry 6088 in the three-prime certificates modulo 17. -/
def o17x6088 : Panels.Entry := ⟨((155,110,170),(-58,-181,170),(-194,142,85)),1,4,4⟩
/-- Rotation entry 6089 in the three-prime certificates modulo 17. -/
def o17x6089 : Panels.Entry := ⟨((-5,-50,250),(-230,-107,-26),(-110,226,43)),1,5,9⟩
/-- Rotation entry 6090 in the three-prime certificates modulo 17. -/
def o17x6090 : Panels.Entry := ⟨((85,-170,170),(-142,110,181),(194,155,58)),2,3,9⟩
/-- Rotation entry 6091 in the three-prime certificates modulo 17. -/
def o17x6091 : Panels.Entry := ⟨((5,110,230),(170,170,-85),(190,-155,70)),1,0,7⟩
/-- Rotation entry 6092 in the three-prime certificates modulo 17. -/
def o17x6092 : Panels.Entry := ⟨((-181,142,110),(58,194,-155),(170,85,170)),3,1,12⟩
/-- Rotation entry 6093 in the three-prime certificates modulo 17. -/
def o17x6093 : Panels.Entry := ⟨((203,-10,154),(50,245,-50),(146,-70,-197)),2,2,10⟩
/-- Rotation entry 6094 in the three-prime certificates modulo 17. -/
def o17x6094 : Panels.Entry := ⟨((-187,50,166),(34,250,-37),(170,5,190)),2,3,18⟩
/-- Rotation entry 6095 in the three-prime certificates modulo 17. -/
def o17x6095 : Panels.Entry := ⟨((153,0,-204),(-204,0,-153),(0,-255,0)),0,3,0⟩
/-- Rotation entry 6096 in the three-prime certificates modulo 17. -/
def o17x6096 : Panels.Entry := ⟨((245,-70,10),(10,70,245),(-70,-235,70)),2,0,16⟩
/-- Rotation entry 6097 in the three-prime certificates modulo 17. -/
def o17x6097 : Panels.Entry := ⟨((245,10,-70),(10,245,70),(-70,70,-235)),3,0,14⟩
/-- Rotation entry 6098 in the three-prime certificates modulo 17. -/
def o17x6098 : Panels.Entry := ⟨((5,-230,-110),(-170,-85,170),(190,-70,155)),4,0,7⟩
/-- Rotation entry 6099 in the three-prime certificates modulo 17. -/
def o17x6099 : Panels.Entry := ⟨((245,70,10),(10,-70,245),(70,-235,-70)),4,0,10⟩
/-- Rotation entry 6100 in the three-prime certificates modulo 17. -/
def o17x6100 : Panels.Entry := ⟨((245,10,70),(10,245,-70),(70,-70,-235)),4,0,13⟩
/-- Rotation entry 6101 in the three-prime certificates modulo 17. -/
def o17x6101 : Panels.Entry := ⟨((15,-180,-180),(-36,-180,177),(252,-15,36)),0,2,8⟩
/-- Rotation entry 6102 in the three-prime certificates modulo 17. -/
def o17x6102 : Panels.Entry := ⟨((135,-180,-120),(-216,-120,-63),(12,-135,216)),0,2,9⟩
/-- Rotation entry 6103 in the three-prime certificates modulo 17. -/
def o17x6103 : Panels.Entry := ⟨((15,-36,-252),(-180,-180,15),(180,-177,36)),0,6,12⟩
/-- Rotation entry 6104 in the three-prime certificates modulo 17. -/
def o17x6104 : Panels.Entry := ⟨((203,50,-146),(-10,245,70),(-154,50,-197)),2,2,11⟩
/-- Rotation entry 6105 in the three-prime certificates modulo 17. -/
def o17x6105 : Panels.Entry := ⟨((85,-230,-70),(-238,-70,-59),(34,85,-238)),2,2,18⟩
/-- Rotation entry 6106 in the three-prime certificates modulo 17. -/
def o17x6106 : Panels.Entry := ⟨((187,-34,-170),(-110,170,-155),(-134,-187,-110)),3,1,2⟩
/-- Rotation entry 6107 in the three-prime certificates modulo 17. -/
def o17x6107 : Panels.Entry := ⟨((85,-70,-230),(-238,-59,-70),(34,-238,85)),3,1,17⟩
/-- Rotation entry 6108 in the three-prime certificates modulo 17. -/
def o17x6108 : Panels.Entry := ⟨((85,-238,-34),(-70,-59,238),(230,70,85)),4,5,4⟩
/-- Rotation entry 6109 in the three-prime certificates modulo 17. -/
def o17x6109 : Panels.Entry := ⟨((-135,180,-120),(120,180,135),(-180,-15,180)),0,0,10⟩
/-- Rotation entry 6110 in the three-prime certificates modulo 17. -/
def o17x6110 : Panels.Entry := ⟨((-135,120,180),(180,180,15),(120,-135,180)),0,0,11⟩
/-- Rotation entry 6111 in the three-prime certificates modulo 17. -/
def o17x6111 : Panels.Entry := ⟨((-155,-170,110),(-70,-85,-230),(-190,170,-5)),2,0,2⟩
/-- Rotation entry 6112 in the three-prime certificates modulo 17. -/
def o17x6112 : Panels.Entry := ⟨((-235,-70,70),(70,-245,-10),(-70,-10,-245)),2,0,7⟩
/-- Rotation entry 6113 in the three-prime certificates modulo 17. -/
def o17x6113 : Panels.Entry := ⟨((-225,-120,0),(-72,135,-204),(-96,180,153)),0,3,1⟩
/-- Rotation entry 6114 in the three-prime certificates modulo 17. -/
def o17x6114 : Panels.Entry := ⟨((-225,0,120),(96,-153,180),(-72,-204,-135)),0,4,3⟩
/-- Rotation entry 6115 in the three-prime certificates modulo 17. -/
def o17x6115 : Panels.Entry := ⟨((5,230,110),(22,-110,229),(-254,-5,22)),1,3,6⟩
/-- Rotation entry 6116 in the three-prime certificates modulo 17. -/
def o17x6116 : Panels.Entry := ⟨((-203,-50,-146),(-10,245,-70),(-154,50,197)),1,3,12⟩
/-- Rotation entry 6117 in the three-prime certificates modulo 17. -/
def o17x6117 : Panels.Entry := ⟨((-235,-70,-70),(-14,202,-155),(-98,139,190)),1,4,8⟩
/-- Rotation entry 6118 in the three-prime certificates modulo 17. -/
def o17x6118 : Panels.Entry := ⟨((-187,-166,-50),(34,37,-250),(-170,190,5)),2,1,17⟩
/-- Rotation entry 6119 in the three-prime certificates modulo 17. -/
def o17x6119 : Panels.Entry := ⟨((-5,250,50),(110,-43,226),(-230,-26,107)),2,5,12⟩
/-- Rotation entry 6120 in the three-prime certificates modulo 17. -/
def o17x6120 : Panels.Entry := ⟨((-85,70,230),(238,-10,91),(-34,-245,62)),3,3,17⟩
/-- Rotation entry 6121 in the three-prime certificates modulo 17. -/
def o17x6121 : Panels.Entry := ⟨((-155,170,-110),(110,187,134),(-170,-34,187)),3,6,3⟩
/-- Rotation entry 6122 in the three-prime certificates modulo 17. -/
def o17x6122 : Panels.Entry := ⟨((-187,34,-170),(50,250,-5),(-166,37,190)),4,1,8⟩
/-- Rotation entry 6123 in the three-prime certificates modulo 17. -/
def o17x6123 : Panels.Entry := ⟨((-37,190,166),(-34,-170,187),(-250,-5,-50)),4,3,14⟩
/-- Rotation entry 6124 in the three-prime certificates modulo 17. -/
def o17x6124 : Panels.Entry := ⟨((-181,58,-170),(142,194,-85),(-110,155,170)),4,4,4⟩
/-- Rotation entry 6125 in the three-prime certificates modulo 17. -/
def o17x6125 : Panels.Entry := ⟨((-197,146,-70),(50,-50,-245),(154,203,-10)),4,4,14⟩
/-- Rotation entry 6126 in the three-prime certificates modulo 17. -/
def o17x6126 : Panels.Entry := ⟨((-85,238,34),(70,-10,245),(-230,-91,62)),4,5,5⟩
/-- Rotation entry 6127 in the three-prime certificates modulo 17. -/
def o17x6127 : Panels.Entry := ⟨((-155,110,170),(170,187,34),(110,-134,187)),4,6,1⟩
/-- Rotation entry 6128 in the three-prime certificates modulo 17. -/
def o17x6128 : Panels.Entry := ⟨((-135,-180,120),(-180,15,-180),(-120,180,135)),0,0,15⟩
/-- Rotation entry 6129 in the three-prime certificates modulo 17. -/
def o17x6129 : Panels.Entry := ⟨((-85,-70,230),(-170,-155,-110),(-170,190,-5)),1,0,18⟩
/-- Rotation entry 6130 in the three-prime certificates modulo 17. -/
def o17x6130 : Panels.Entry := ⟨((-235,70,70),(-70,-245,10),(-70,10,-245)),4,0,5⟩
/-- Rotation entry 6131 in the three-prime certificates modulo 17. -/
def o17x6131 : Panels.Entry := ⟨((5,250,-50),(250,5,50),(-50,50,245)),4,0,14⟩
/-- Rotation entry 6132 in the three-prime certificates modulo 17. -/
def o17x6132 : Panels.Entry := ⟨((-153,204,0),(-96,-72,-225),(180,135,-120)),0,4,8⟩
/-- Rotation entry 6133 in the three-prime certificates modulo 17. -/
def o17x6133 : Panels.Entry := ⟨((-153,-96,180),(-204,72,-135),(0,225,120)),0,4,17⟩
/-- Rotation entry 6134 in the three-prime certificates modulo 17. -/
def o17x6134 : Panels.Entry := ⟨((135,216,12),(180,-120,135),(-120,63,216)),0,6,8⟩
/-- Rotation entry 6135 in the three-prime certificates modulo 17. -/
def o17x6135 : Panels.Entry := ⟨((85,238,34),(70,-59,238),(-230,70,85)),1,5,1⟩
/-- Rotation entry 6136 in the three-prime certificates modulo 17. -/
def o17x6136 : Panels.Entry := ⟨((-181,-58,-170),(110,155,-170),(-142,194,85)),2,1,1⟩
/-- Rotation entry 6137 in the three-prime certificates modulo 17. -/
def o17x6137 : Panels.Entry := ⟨((-133,206,70),(106,133,-190),(190,70,155)),2,1,5⟩
/-- Rotation entry 6138 in the three-prime certificates modulo 17. -/
def o17x6138 : Panels.Entry := ⟨((-85,-34,238),(230,-85,70),(-70,-238,-59)),2,5,3⟩
/-- Rotation entry 6139 in the three-prime certificates modulo 17. -/
def o17x6139 : Panels.Entry := ⟨((-133,106,-190),(206,133,-70),(-70,190,155)),3,1,16⟩
/-- Rotation entry 6140 in the three-prime certificates modulo 17. -/
def o17x6140 : Panels.Entry := ⟨((5,-110,230),(-50,-226,-107),(-250,43,26)),3,6,5⟩
/-- Rotation entry 6141 in the three-prime certificates modulo 17. -/
def o17x6141 : Panels.Entry := ⟨((-5,110,230),(250,-43,26),(-50,-226,107)),4,5,6⟩
/-- Rotation entry 6142 in the three-prime certificates modulo 17. -/
def o17x6142 : Panels.Entry := ⟨((-5,230,110),(250,26,-43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 6143 in the three-prime certificates modulo 17. -/
def o17x6143 : Panels.Entry := ⟨((-187,170,34),(170,170,85),(-34,-85,238)),2,2,0⟩
/-- Rotation entry 6144 in the three-prime certificates modulo 17. -/
def o17x6144 : Panels.Entry := ⟨((15,-180,180),(-180,-135,-120),(-180,120,135)),0,0,7⟩
/-- Rotation entry 6145 in the three-prime certificates modulo 17. -/
def o17x6145 : Panels.Entry := ⟨((-255,0,0),(0,-225,120),(0,-120,-225)),0,0,18⟩
/-- Rotation entry 6146 in the three-prime certificates modulo 17. -/
def o17x6146 : Panels.Entry := ⟨((155,170,110),(190,-170,-5),(-70,-85,230)),1,0,3⟩
/-- Rotation entry 6147 in the three-prime certificates modulo 17. -/
def o17x6147 : Panels.Entry := ⟨((-225,-96,72),(120,-180,135),(0,-153,-204)),0,5,16⟩
/-- Rotation entry 6148 in the three-prime certificates modulo 17. -/
def o17x6148 : Panels.Entry := ⟨((-177,36,-180),(36,252,15),(-180,15,180)),0,4,16⟩
/-- Rotation entry 6149 in the three-prime certificates modulo 17. -/
def o17x6149 : Panels.Entry := ⟨((-225,0,-120),(0,-255,0),(120,0,-225)),0,0,2⟩
/-- Rotation entry 6150 in the three-prime certificates modulo 17. -/
def o17x6150 : Panels.Entry := ⟨((5,190,170),(50,166,-187),(250,-37,34)),3,5,4⟩
/-- Rotation entry 6151 in the three-prime certificates modulo 17. -/
def o17x6151 : Panels.Entry := ⟨((-5,190,-170),(230,-70,-85),(110,155,170)),1,0,1⟩
/-- Rotation entry 6152 in the three-prime certificates modulo 17. -/
def o17x6152 : Panels.Entry := ⟨((-245,-50,-50),(-50,250,-5),(-50,-5,250)),1,0,5⟩
/-- Rotation entry 6153 in the three-prime certificates modulo 17. -/
def o17x6153 : Panels.Entry := ⟨((-231,-108,0),(-108,231,0),(0,0,255)),0,1,4⟩
/-- Rotation entry 6154 in the three-prime certificates modulo 17. -/
def o17x6154 : Panels.Entry := ⟨((-153,-204,0),(-96,72,-225),(-180,135,120)),0,1,6⟩
/-- Rotation entry 6155 in the three-prime certificates modulo 17. -/
def o17x6155 : Panels.Entry := ⟨((-245,10,70),(70,70,235),(10,-245,70)),1,0,12⟩
/-- Rotation entry 6156 in the three-prime certificates modulo 17. -/
def o17x6156 : Panels.Entry := ⟨((-135,120,-180),(12,216,135),(-216,-63,120)),0,1,12⟩
/-- Rotation entry 6157 in the three-prime certificates modulo 17. -/
def o17x6157 : Panels.Entry := ⟨((-153,0,204),(180,120,135),(96,-225,72)),0,3,6⟩
/-- Rotation entry 6158 in the three-prime certificates modulo 17. -/
def o17x6158 : Panels.Entry := ⟨((-135,-120,-180),(-12,216,-135),(-216,63,120)),0,4,14⟩
/-- Rotation entry 6159 in the three-prime certificates modulo 17. -/
def o17x6159 : Panels.Entry := ⟨((-107,-230,-26),(50,5,-250),(-226,110,-43)),1,2,5⟩
/-- Rotation entry 6160 in the three-prime certificates modulo 17. -/
def o17x6160 : Panels.Entry := ⟨((-155,190,-70),(14,98,235),(-202,-139,70)),2,4,15⟩
/-- Rotation entry 6161 in the three-prime certificates modulo 17. -/
def o17x6161 : Panels.Entry := ⟨((-149,-190,-82),(118,5,-226),(-170,170,-85)),4,2,6⟩
/-- Rotation entry 6162 in the three-prime certificates modulo 17. -/
def o17x6162 : Panels.Entry := ⟨((-235,-14,-98),(70,-202,-139),(70,155,-190)),4,6,12⟩
/-- Rotation entry 6163 in the three-prime certificates modulo 17. -/
def o17x6163 : Panels.Entry := ⟨((-135,12,216),(120,216,63),(180,-135,120)),0,5,5⟩
/-- Rotation entry 6164 in the three-prime certificates modulo 17. -/
def o17x6164 : Panels.Entry := ⟨((-245,-10,70),(50,154,197),(50,-203,146)),3,5,14⟩
/-- Rotation entry 6165 in the three-prime certificates modulo 17. -/
def o17x6165 : Panels.Entry := ⟨((-85,-238,34),(170,-85,-170),(-170,34,-187)),2,6,0⟩
/-- Rotation entry 6166 in the three-prime certificates modulo 17. -/
def o17x6166 : Panels.Entry := ⟨((-135,-180,-120),(180,-15,-180),(-120,180,-135)),0,0,16⟩
/-- Rotation entry 6167 in the three-prime certificates modulo 17. -/
def o17x6167 : Panels.Entry := ⟨((-245,50,50),(50,-5,250),(-50,-250,5)),4,0,8⟩
/-- Rotation entry 6168 in the three-prime certificates modulo 17. -/
def o17x6168 : Panels.Entry := ⟨((-255,0,0),(0,204,153),(0,-153,204)),0,6,0⟩
/-- Rotation entry 6169 in the three-prime certificates modulo 17. -/
def o17x6169 : Panels.Entry := ⟨((-43,26,-250),(110,230,5),(-226,107,50)),1,1,14⟩
/-- Rotation entry 6170 in the three-prime certificates modulo 17. -/
def o17x6170 : Panels.Entry := ⟨((-85,-170,-170),(34,170,-187),(-238,85,34)),4,3,0⟩
/-- Rotation entry 6171 in the three-prime certificates modulo 17. -/
def o17x6171 : Panels.Entry := ⟨((43,26,250),(110,-230,5),(-226,-107,50)),3,4,12⟩
/-- Rotation entry 6172 in the three-prime certificates modulo 17. -/
def o17x6172 : Panels.Entry := ⟨((-155,-170,-110),(194,-85,-142),(-58,170,-181)),1,3,3⟩
/-- Rotation entry 6173 in the three-prime certificates modulo 17. -/
def o17x6173 : Panels.Entry := ⟨((-245,70,10),(-70,-235,-70),(10,70,-245)),1,0,15⟩
/-- Rotation entry 6174 in the three-prime certificates modulo 17. -/
def o17x6174 : Panels.Entry := ⟨((85,170,-170),(170,85,170),(-170,170,85)),3,0,0⟩
/-- Rotation entry 6175 in the three-prime certificates modulo 17. -/
def o17x6175 : Panels.Entry := ⟨((91,238,-10),(-62,34,245),(-230,85,-70)),2,1,3⟩
/-- Rotation entry 6176 in the three-prime certificates modulo 17. -/
def o17x6176 : Panels.Entry := ⟨((-245,70,-10),(10,70,245),(-70,-235,70)),2,0,16⟩
/-- Rotation entry 6177 in the three-prime certificates modulo 17. -/
def o17x6177 : Panels.Entry := ⟨((-5,226,118),(-190,-82,149),(-170,85,-170)),1,5,14⟩
/-- Rotation entry 6178 in the three-prime certificates modulo 17. -/
def o17x6178 : Panels.Entry := ⟨((-155,-70,190),(-170,-85,-170),(-110,230,-5)),3,0,12⟩
/-- Rotation entry 6179 in the three-prime certificates modulo 17. -/
def o17x6179 : Panels.Entry := ⟨((-85,-170,170),(194,-155,-58),(-142,-110,-181)),3,2,16⟩
/-- Rotation entry 6180 in the three-prime certificates modulo 17. -/
def o17x6180 : Panels.Entry := ⟨((-15,-180,180),(180,-135,-120),(-180,-120,-135)),0,0,6⟩
/-- Rotation entry 6181 in the three-prime certificates modulo 17. -/
def o17x6181 : Panels.Entry := ⟨((-177,-36,-180),(180,15,-180),(-36,252,-15)),0,1,10⟩
/-- Rotation entry 6182 in the three-prime certificates modulo 17. -/
def o17x6182 : Panels.Entry := ⟨((-15,-180,-180),(-36,180,-177),(-252,-15,36)),0,3,5⟩
/-- Rotation entry 6183 in the three-prime certificates modulo 17. -/
def o17x6183 : Panels.Entry := ⟨((-153,180,-96),(0,120,225),(-204,-135,72)),0,3,18⟩
/-- Rotation entry 6184 in the three-prime certificates modulo 17. -/
def o17x6184 : Panels.Entry := ⟨((-153,-96,-180),(204,-72,-135),(0,225,-120)),0,4,18⟩
/-- Rotation entry 6185 in the three-prime certificates modulo 17. -/
def o17x6185 : Panels.Entry := ⟨((-5,-110,-230),(22,229,-110),(-254,22,-5)),1,4,7⟩
/-- Rotation entry 6186 in the three-prime certificates modulo 17. -/
def o17x6186 : Panels.Entry := ⟨((-181,-142,110),(170,-85,170),(58,-194,-155)),1,4,14⟩
/-- Rotation entry 6187 in the three-prime certificates modulo 17. -/
def o17x6187 : Panels.Entry := ⟨((-197,-50,-154),(146,50,-203),(-70,245,10)),2,3,7⟩
/-- Rotation entry 6188 in the three-prime certificates modulo 17. -/
def o17x6188 : Panels.Entry := ⟨((-245,10,-70),(34,238,-85),(-62,91,230)),2,4,11⟩
/-- Rotation entry 6189 in the three-prime certificates modulo 17. -/
def o17x6189 : Panels.Entry := ⟨((-155,-190,-70),(202,-139,-70),(-14,98,-235)),4,1,9⟩
/-- Rotation entry 6190 in the three-prime certificates modulo 17. -/
def o17x6190 : Panels.Entry := ⟨((-155,-110,-170),(70,-230,85),(190,-5,-170)),1,0,4⟩
/-- Rotation entry 6191 in the three-prime certificates modulo 17. -/
def o17x6191 : Panels.Entry := ⟨((-245,-50,50),(-50,250,5),(50,5,250)),2,0,6⟩
/-- Rotation entry 6192 in the three-prime certificates modulo 17. -/
def o17x6192 : Panels.Entry := ⟨((-85,70,-230),(170,190,-5),(-170,155,110)),4,0,18⟩
/-- Rotation entry 6193 in the three-prime certificates modulo 17. -/
def o17x6193 : Panels.Entry := ⟨((-203,10,154),(146,-70,197),(-50,-245,-50)),1,3,9⟩
/-- Rotation entry 6194 in the three-prime certificates modulo 17. -/
def o17x6194 : Panels.Entry := ⟨((-91,62,-230),(10,-245,-70),(-238,-34,85)),2,1,11⟩
/-- Rotation entry 6195 in the three-prime certificates modulo 17. -/
def o17x6195 : Panels.Entry := ⟨((-91,-230,62),(10,-70,-245),(-238,85,-34)),3,2,9⟩
/-- Rotation entry 6196 in the three-prime certificates modulo 17. -/
def o17x6196 : Panels.Entry := ⟨((-85,-170,170),(-70,-155,-190),(-230,110,-5)),3,0,11⟩
/-- Rotation entry 6197 in the three-prime certificates modulo 17. -/
def o17x6197 : Panels.Entry := ⟨((5,-190,170),(118,-149,-170),(-226,-82,-85)),1,4,1⟩
/-- Rotation entry 6198 in the three-prime certificates modulo 17. -/
def o17x6198 : Panels.Entry := ⟨((-85,170,-170),(-230,-5,110),(-70,-190,-155)),2,0,9⟩
/-- Rotation entry 6199 in the three-prime certificates modulo 17. -/
def o17x6199 : Panels.Entry := ⟨((135,-120,-180),(72,225,-96),(-204,0,-153)),0,3,11⟩
/-- Rotation entry 6200 in the three-prime certificates modulo 17. -/
def o17x6200 : Panels.Entry := ⟨((-85,-170,170),(238,-34,85),(34,-187,-170)),3,4,0⟩
/-- Rotation entry 6201 in the three-prime certificates modulo 17. -/
def o17x6201 : Panels.Entry := ⟨((-37,-34,250),(190,-170,5),(-166,-187,-50)),2,4,2⟩
/-- Rotation entry 6202 in the three-prime certificates modulo 17. -/
def o17x6202 : Panels.Entry := ⟨((-5,-230,-110),(170,-85,170),(190,70,-155)),1,0,6⟩
/-- Rotation entry 6203 in the three-prime certificates modulo 17. -/
def o17x6203 : Panels.Entry := ⟨((-5,-190,-170),(-110,155,-170),(-230,-70,85)),3,0,4⟩
/-- Rotation entry 6204 in the three-prime certificates modulo 17. -/
def o17x6204 : Panels.Entry := ⟨((-245,-70,10),(-70,235,-70),(-10,70,245)),3,0,9⟩
/-- Rotation entry 6205 in the three-prime certificates modulo 17. -/
def o17x6205 : Panels.Entry := ⟨((-39,0,-252),(252,0,-39),(0,255,0)),0,2,2⟩
/-- Rotation entry 6206 in the three-prime certificates modulo 17. -/
def o17x6206 : Panels.Entry := ⟨((-5,-230,110),(-22,110,229),(-254,-5,-22)),2,2,5⟩
/-- Rotation entry 6207 in the three-prime certificates modulo 17. -/
def o17x6207 : Panels.Entry := ⟨((-43,-250,-26),(226,-50,107),(110,5,-230)),2,3,15⟩
/-- Rotation entry 6208 in the three-prime certificates modulo 17. -/
def o17x6208 : Panels.Entry := ⟨((5,-190,-170),(118,-149,170),(226,82,-85)),2,4,1⟩
/-- Rotation entry 6209 in the three-prime certificates modulo 17. -/
def o17x6209 : Panels.Entry := ⟨((-5,110,-230),(-22,229,110),(-254,-22,-5)),3,1,5⟩
/-- Rotation entry 6210 in the three-prime certificates modulo 17. -/
def o17x6210 : Panels.Entry := ⟨((-63,216,-120),(-216,12,135),(-120,-135,-180)),0,1,13⟩
/-- Rotation entry 6211 in the three-prime certificates modulo 17. -/
def o17x6211 : Panels.Entry := ⟨((-107,226,-50),(-26,43,250),(-230,-110,-5)),1,4,13⟩
/-- Rotation entry 6212 in the three-prime certificates modulo 17. -/
def o17x6212 : Panels.Entry := ⟨((-153,0,-204),(96,-225,-72),(180,120,-135)),0,2,5⟩
/-- Rotation entry 6213 in the three-prime certificates modulo 17. -/
def o17x6213 : Panels.Entry := ⟨((-203,154,10),(-146,-197,70),(-50,-50,-245)),1,4,11⟩
/-- Rotation entry 6214 in the three-prime certificates modulo 17. -/
def o17x6214 : Panels.Entry := ⟨((-153,96,-180),(0,-225,-120),(204,72,-135)),0,1,17⟩
/-- Rotation entry 6215 in the three-prime certificates modulo 17. -/
def o17x6215 : Panels.Entry := ⟨((155,-110,-170),(70,230,-85),(-190,-5,-170)),4,0,1⟩
/-- Rotation entry 6216 in the three-prime certificates modulo 17. -/
def o17x6216 : Panels.Entry := ⟨((-5,250,-50),(50,50,245),(-250,5,50)),1,0,11⟩
/-- Rotation entry 6217 in the three-prime certificates modulo 17. -/
def o17x6217 : Panels.Entry := ⟨((149,-82,-190),(118,226,-5),(-170,85,-170)),1,4,6⟩
/-- Rotation entry 6218 in the three-prime certificates modulo 17. -/
def o17x6218 : Panels.Entry := ⟨((5,110,-230),(-254,22,5),(-22,-229,-110)),2,4,8⟩
/-- Rotation entry 6219 in the three-prime certificates modulo 17. -/
def o17x6219 : Panels.Entry := ⟨((-139,-70,-202),(-190,-70,155),(98,-235,14)),1,2,6⟩
/-- Rotation entry 6220 in the three-prime certificates modulo 17. -/
def o17x6220 : Panels.Entry := ⟨((-197,154,50),(70,10,245),(-146,-203,50)),2,1,7⟩
/-- Rotation entry 6221 in the three-prime certificates modulo 17. -/
def o17x6221 : Panels.Entry := ⟨((-197,70,146),(154,10,203),(-50,-245,50)),2,3,10⟩
/-- Rotation entry 6222 in the three-prime certificates modulo 17. -/
def o17x6222 : Panels.Entry := ⟨((-181,170,-58),(-142,-85,194),(-110,-170,-155)),1,2,2⟩
/-- Rotation entry 6223 in the three-prime certificates modulo 17. -/
def o17x6223 : Panels.Entry := ⟨((-5,-170,190),(226,85,82),(118,-170,-149)),1,3,2⟩
/-- Rotation entry 6224 in the three-prime certificates modulo 17. -/
def o17x6224 : Panels.Entry := ⟨((149,-170,-118),(-82,85,-226),(-190,-170,5)),3,2,3⟩
/-- Rotation entry 6225 in the three-prime certificates modulo 17. -/
def o17x6225 : Panels.Entry := ⟨((-37,-166,-190),(-250,50,5),(-34,-187,170)),1,1,9⟩
/-- Rotation entry 6226 in the three-prime certificates modulo 17. -/
def o17x6226 : Panels.Entry := ⟨((-91,230,62),(-10,-70,245),(-238,-85,-34)),1,2,15⟩
/-- Rotation entry 6227 in the three-prime certificates modulo 17. -/
def o17x6227 : Panels.Entry := ⟨((-5,-50,-250),(190,166,-37),(-170,187,-34)),2,5,10⟩
/-- Rotation entry 6228 in the three-prime certificates modulo 17. -/
def o17x6228 : Panels.Entry := ⟨((-197,50,-154),(146,-50,-203),(70,245,-10)),4,3,5⟩
/-- Rotation entry 6229 in the three-prime certificates modulo 17. -/
def o17x6229 : Panels.Entry := ⟨((-245,-70,-10),(70,-235,-70),(-10,70,-245)),4,0,10⟩
/-- Rotation entry 6230 in the three-prime certificates modulo 17. -/
def o17x6230 : Panels.Entry := ⟨((-225,120,0),(-96,-180,153),(-72,-135,-204)),0,3,4⟩
/-- Rotation entry 6231 in the three-prime certificates modulo 17. -/
def o17x6231 : Panels.Entry := ⟨((85,238,-34),(-70,59,238),(-230,70,-85)),2,6,1⟩
/-- Rotation entry 6232 in the three-prime certificates modulo 17. -/
def o17x6232 : Panels.Entry := ⟨((135,120,-180),(120,135,180),(-180,180,-15)),0,0,13⟩
/-- Rotation entry 6233 in the three-prime certificates modulo 17. -/
def o17x6233 : Panels.Entry := ⟨((15,180,-180),(252,-36,-15),(36,177,180)),0,4,6⟩
/-- Rotation entry 6234 in the three-prime certificates modulo 17. -/
def o17x6234 : Panels.Entry := ⟨((133,106,-190),(70,190,155),(-206,133,-70)),2,4,9⟩
/-- Rotation entry 6235 in the three-prime certificates modulo 17. -/
def o17x6235 : Panels.Entry := ⟨((85,82,-226),(170,-190,-5),(170,149,118)),2,6,17⟩
/-- Rotation entry 6236 in the three-prime certificates modulo 17. -/
def o17x6236 : Panels.Entry := ⟨((-255,0,0),(0,39,252),(0,-252,39)),0,5,17⟩
/-- Rotation entry 6237 in the three-prime certificates modulo 17. -/
def o17x6237 : Panels.Entry := ⟨((-5,170,-190),(226,-85,-82),(-118,-170,-149)),4,2,3⟩
/-- Rotation entry 6238 in the three-prime certificates modulo 17. -/
def o17x6238 : Panels.Entry := ⟨((-135,-120,180),(204,0,153),(72,-225,-96)),0,3,13⟩
/-- Rotation entry 6239 in the three-prime certificates modulo 17. -/
def o17x6239 : Panels.Entry := ⟨((-187,-34,170),(166,37,190),(50,-250,5)),1,4,5⟩
/-- Rotation entry 6240 in the three-prime certificates modulo 17. -/
def o17x6240 : Panels.Entry := ⟨((-203,-146,50),(154,-197,50),(-10,-70,-245)),2,4,16⟩
/-- Rotation entry 6241 in the three-prime certificates modulo 17. -/
def o17x6241 : Panels.Entry := ⟨((-245,34,62),(10,238,-91),(70,85,230)),2,5,2⟩
/-- Rotation entry 6242 in the three-prime certificates modulo 17. -/
def o17x6242 : Panels.Entry := ⟨((5,-230,110),(50,-107,-226),(-250,-26,-43)),3,5,8⟩
/-- Rotation entry 6243 in the three-prime certificates modulo 17. -/
def o17x6243 : Panels.Entry := ⟨((-155,14,202),(190,98,139),(70,-235,70)),3,5,9⟩
/-- Rotation entry 6244 in the three-prime certificates modulo 17. -/
def o17x6244 : Panels.Entry := ⟨((-235,-14,98),(-70,202,-139),(70,155,190)),3,5,11⟩
/-- Rotation entry 6245 in the three-prime certificates modulo 17. -/
def o17x6245 : Panels.Entry := ⟨((-245,50,-50),(-10,154,203),(-70,-197,146)),3,6,7⟩
/-- Rotation entry 6246 in the three-prime certificates modulo 17. -/
def o17x6246 : Panels.Entry := ⟨((-5,50,250),(250,50,-5),(50,-245,50)),3,0,15⟩
/-- Rotation entry 6247 in the three-prime certificates modulo 17. -/
def o17x6247 : Panels.Entry := ⟨((-155,70,190),(-14,235,-98),(202,70,139)),1,3,14⟩
/-- Rotation entry 6248 in the three-prime certificates modulo 17. -/
def o17x6248 : Panels.Entry := ⟨((85,82,226),(170,-190,5),(-170,-149,118)),1,5,18⟩
/-- Rotation entry 6249 in the three-prime certificates modulo 17. -/
def o17x6249 : Panels.Entry := ⟨((135,-120,180),(-72,-225,-96),(-204,0,153)),0,2,12⟩
/-- Rotation entry 6250 in the three-prime certificates modulo 17. -/
def o17x6250 : Panels.Entry := ⟨((63,-120,216),(120,-180,-135),(-216,-135,-12)),0,3,15⟩
/-- Rotation entry 6251 in the three-prime certificates modulo 17. -/
def o17x6251 : Panels.Entry := ⟨((-197,-146,-70),(154,-203,-10),(50,50,-245)),2,1,12⟩
/-- Rotation entry 6252 in the three-prime certificates modulo 17. -/
def o17x6252 : Panels.Entry := ⟨((-149,-190,82),(118,5,226),(170,-170,-85)),3,3,5⟩
/-- Rotation entry 6253 in the three-prime certificates modulo 17. -/
def o17x6253 : Panels.Entry := ⟨((-5,-190,170),(226,-82,-85),(-118,-149,-170)),4,1,4⟩
/-- Rotation entry 6254 in the three-prime certificates modulo 17. -/
def o17x6254 : Panels.Entry := ⟨((-133,-70,206),(-190,155,-70),(106,190,133)),1,2,7⟩
/-- Rotation entry 6255 in the three-prime certificates modulo 17. -/
def o17x6255 : Panels.Entry := ⟨((-5,-22,254),(110,229,22),(230,-110,-5)),4,5,12⟩
/-- Rotation entry 6256 in the three-prime certificates modulo 17. -/
def o17x6256 : Panels.Entry := ⟨((153,0,204),(180,-120,-135),(-96,-225,72)),0,2,7⟩
/-- Rotation entry 6257 in the three-prime certificates modulo 17. -/
def o17x6257 : Panels.Entry := ⟨((43,110,226),(26,-230,107),(-250,-5,50)),3,3,13⟩
/-- Rotation entry 6258 in the three-prime certificates modulo 17. -/
def o17x6258 : Panels.Entry := ⟨((-197,146,70),(-50,50,-245),(154,203,10)),3,4,13⟩
/-- Rotation entry 6259 in the three-prime certificates modulo 17. -/
def o17x6259 : Panels.Entry := ⟨((-5,230,110),(-250,-26,43),(-50,107,-226)),4,6,7⟩
/-- Rotation entry 6260 in the three-prime certificates modulo 17. -/
def o17x6260 : Panels.Entry := ⟨((5,250,-50),(-110,-43,-226),(-230,26,107)),4,6,14⟩
/-- Rotation entry 6261 in the three-prime certificates modulo 17. -/
def o17x6261 : Panels.Entry := ⟨((-5,22,254),(-110,229,-22),(230,110,-5)),2,6,14⟩
/-- Rotation entry 6262 in the three-prime certificates modulo 17. -/
def o17x6262 : Panels.Entry := ⟨((-43,110,226),(26,230,-107),(250,-5,50)),2,2,12⟩
/-- Rotation entry 6263 in the three-prime certificates modulo 17. -/
def o17x6263 : Panels.Entry := ⟨((135,120,180),(120,135,-180),(180,-180,-15)),0,0,14⟩
/-- Rotation entry 6264 in the three-prime certificates modulo 17. -/
def o17x6264 : Panels.Entry := ⟨((-15,180,-180),(-36,-180,-177),(252,-15,-36)),0,3,7⟩
/-- Rotation entry 6265 in the three-prime certificates modulo 17. -/
def o17x6265 : Panels.Entry := ⟨((85,230,70),(-238,70,59),(-34,85,-238)),3,3,18⟩
/-- Rotation entry 6266 in the three-prime certificates modulo 17. -/
def o17x6266 : Panels.Entry := ⟨((135,-72,-204),(180,-96,153),(120,225,0)),0,6,4⟩
/-- Rotation entry 6267 in the three-prime certificates modulo 17. -/
def o17x6267 : Panels.Entry := ⟨((155,-70,-190),(70,-206,133),(190,133,106)),1,6,14⟩
/-- Rotation entry 6268 in the three-prime certificates modulo 17. -/
def o17x6268 : Panels.Entry := ⟨((-85,238,-34),(-170,-34,187),(-170,-85,-170)),3,6,0⟩
/-- Rotation entry 6269 in the three-prime certificates modulo 17. -/
def o17x6269 : Panels.Entry := ⟨((-85,170,-170),(-142,-181,-110),(194,-58,-155)),2,1,14⟩
/-- Rotation entry 6270 in the three-prime certificates modulo 17. -/
def o17x6270 : Panels.Entry := ⟨((-155,202,14),(-190,-139,-98),(70,70,-235)),2,6,11⟩
/-- Rotation entry 6271 in the three-prime certificates modulo 17. -/
def o17x6271 : Panels.Entry := ⟨((-85,34,-238),(170,-170,-85),(170,187,-34)),3,5,0⟩
/-- Rotation entry 6272 in the three-prime certificates modulo 17. -/
def o17x6272 : Panels.Entry := ⟨((255,0,0),(0,-108,231),(0,231,108)),0,5,18⟩
/-- Rotation entry 6273 in the three-prime certificates modulo 17. -/
def o17x6273 : Panels.Entry := ⟨((155,170,-110),(58,-170,-181),(194,-85,142)),2,2,2⟩
/-- Rotation entry 6274 in the three-prime certificates modulo 17. -/
def o17x6274 : Panels.Entry := ⟨((-85,230,70),(-34,-85,238),(-238,-70,-59)),2,2,18⟩
/-- Rotation entry 6275 in the three-prime certificates modulo 17. -/
def o17x6275 : Panels.Entry := ⟨((133,106,190),(206,-133,-70),(-70,-190,155)),1,4,10⟩
/-- Rotation entry 6276 in the three-prime certificates modulo 17. -/
def o17x6276 : Panels.Entry := ⟨((-43,110,-226),(250,-5,-50),(26,230,107)),1,3,11⟩
/-- Rotation entry 6277 in the three-prime certificates modulo 17. -/
def o17x6277 : Panels.Entry := ⟨((225,0,120),(-72,-204,135),(-96,153,180)),0,4,2⟩
/-- Rotation entry 6278 in the three-prime certificates modulo 17. -/
def o17x6278 : Panels.Entry := ⟨((235,70,-70),(98,-190,139),(14,155,202)),2,2,7⟩
/-- Rotation entry 6279 in the three-prime certificates modulo 17. -/
def o17x6279 : Panels.Entry := ⟨((-5,118,-226),(-170,-170,-85),(190,-149,-82)),2,5,15⟩
/-- Rotation entry 6280 in the three-prime certificates modulo 17. -/
def o17x6280 : Panels.Entry := ⟨((-5,226,-118),(-170,85,170),(-190,-82,-149)),2,6,13⟩
/-- Rotation entry 6281 in the three-prime certificates modulo 17. -/
def o17x6281 : Panels.Entry := ⟨((245,-10,70),(-50,-203,146),(-50,154,197)),2,5,11⟩
/-- Rotation entry 6282 in the three-prime certificates modulo 17. -/
def o17x6282 : Panels.Entry := ⟨((187,110,-134),(170,-155,110),(34,170,187)),3,2,17⟩
/-- Rotation entry 6283 in the three-prime certificates modulo 17. -/
def o17x6283 : Panels.Entry := ⟨((-139,202,-70),(98,-14,-235),(190,155,70)),3,4,5⟩
/-- Rotation entry 6284 in the three-prime certificates modulo 17. -/
def o17x6284 : Panels.Entry := ⟨((5,230,-110),(-22,110,229),(-254,-5,-22)),2,2,5⟩
/-- Rotation entry 6285 in the three-prime certificates modulo 17. -/
def o17x6285 : Panels.Entry := ⟨((-187,170,-34),(-110,-155,-170),(134,110,-187)),1,3,1⟩
/-- Rotation entry 6286 in the three-prime certificates modulo 17. -/
def o17x6286 : Panels.Entry := ⟨((149,190,-82),(-170,170,85),(118,5,226)),3,3,5⟩
/-- Rotation entry 6287 in the three-prime certificates modulo 17. -/
def o17x6287 : Panels.Entry := ⟨((-107,26,-230),(-50,-250,-5),(226,-43,-110)),3,4,7⟩
/-- Rotation entry 6288 in the three-prime certificates modulo 17. -/
def o17x6288 : Panels.Entry := ⟨((229,-22,-110),(110,-5,230),(22,254,-5)),3,4,10⟩
/-- Rotation entry 6289 in the three-prime certificates modulo 17. -/
def o17x6289 : Panels.Entry := ⟨((91,62,-230),(-238,34,-85),(-10,-245,-70)),3,4,14⟩
/-- Rotation entry 6290 in the three-prime certificates modulo 17. -/
def o17x6290 : Panels.Entry := ⟨((-197,154,-50),(-146,-203,-50),(70,10,-245)),1,1,8⟩
/-- Rotation entry 6291 in the three-prime certificates modulo 17. -/
def o17x6291 : Panels.Entry := ⟨((-155,70,-190),(-110,-230,5),(170,-85,-170)),2,0,13⟩
/-- Rotation entry 6292 in the three-prime certificates modulo 17. -/
def o17x6292 : Panels.Entry := ⟨((-149,118,-170),(-190,5,170),(-82,-226,-85)),1,1,4⟩
/-- Rotation entry 6293 in the three-prime certificates modulo 17. -/
def o17x6293 : Panels.Entry := ⟨((-135,204,-72),(-120,0,225),(-180,-153,-96)),0,6,2⟩
/-- Rotation entry 6294 in the three-prime certificates modulo 17. -/
def o17x6294 : Panels.Entry := ⟨((5,170,-190),(110,170,155),(-230,85,70)),1,0,2⟩
/-- Rotation entry 6295 in the three-prime certificates modulo 17. -/
def o17x6295 : Panels.Entry := ⟨((-155,110,-170),(-194,-142,85),(58,-181,-170)),3,1,1⟩
/-- Rotation entry 6296 in the three-prime certificates modulo 17. -/
def o17x6296 : Panels.Entry := ⟨((-85,-34,-238),(230,-85,-70),(70,238,-59)),1,6,2⟩
/-- Rotation entry 6297 in the three-prime certificates modulo 17. -/
def o17x6297 : Panels.Entry := ⟨((-139,202,70),(-190,-155,70),(-98,14,-235)),4,4,6⟩
/-- Rotation entry 6298 in the three-prime certificates modulo 17. -/
def o17x6298 : Panels.Entry := ⟨((-43,226,-110),(-250,-50,-5),(26,-107,-230)),4,1,16⟩
/-- Rotation entry 6299 in the three-prime certificates modulo 17. -/
def o17x6299 : Panels.Entry := ⟨((197,70,-146),(154,-10,203),(-50,245,50)),4,3,16⟩
/-- Rotation entry 6300 in the three-prime certificates modulo 17. -/
def o17x6300 : Panels.Entry := ⟨((-155,14,-202),(190,98,-139),(-70,235,70)),4,6,10⟩
/-- Rotation entry 6301 in the three-prime certificates modulo 17. -/
def o17x6301 : Panels.Entry := ⟨((-5,50,-250),(50,-245,-50),(250,50,5)),4,0,16⟩
/-- Rotation entry 6302 in the three-prime certificates modulo 17. -/
def o17x6302 : Panels.Entry := ⟨((-5,170,-190),(-230,-85,-70),(110,-170,-155)),4,0,3⟩
/-- Rotation entry 6303 in the three-prime certificates modulo 17. -/
def o17x6303 : Panels.Entry := ⟨((133,190,106),(206,-70,-133),(-70,155,-190)),1,3,13⟩
/-- Rotation entry 6304 in the three-prime certificates modulo 17. -/
def o17x6304 : Panels.Entry := ⟨((-187,34,170),(-166,37,-190),(50,250,5)),3,1,7⟩
/-- Rotation entry 6305 in the three-prime certificates modulo 17. -/
def o17x6305 : Panels.Entry := ⟨((-107,50,226),(-230,5,-110),(26,250,-43)),3,3,16⟩
/-- Rotation entry 6306 in the three-prime certificates modulo 17. -/
def o17x6306 : Panels.Entry := ⟨((-187,166,50),(-170,-190,-5),(-34,37,-250)),3,4,17⟩
/-- Rotation entry 6307 in the three-prime certificates modulo 17. -/
def o17x6307 : Panels.Entry := ⟨((-91,10,238),(-230,-70,-85),(-62,245,-34)),4,3,4⟩
/-- Rotation entry 6308 in the three-prime certificates modulo 17. -/
def o17x6308 : Panels.Entry := ⟨((85,170,170),(82,-190,149),(-226,-5,118)),4,3,12⟩
/-- Rotation entry 6309 in the three-prime certificates modulo 17. -/
def o17x6309 : Panels.Entry := ⟨((-155,170,110),(-110,-187,134),(-170,-34,-187)),4,5,2⟩
/-- Rotation entry 6310 in the three-prime certificates modulo 17. -/
def o17x6310 : Panels.Entry := ⟨((-139,-70,202),(98,-235,-14),(190,70,155)),2,3,5⟩
/-- Rotation entry 6311 in the three-prime certificates modulo 17. -/
def o17x6311 : Panels.Entry := ⟨((-225,96,72),(0,-153,204),(-120,-180,-135)),0,6,10⟩
/-- Rotation entry 6312 in the three-prime certificates modulo 17. -/
def o17x6312 : Panels.Entry := ⟨((-203,146,50),(10,-70,245),(-154,-197,-50)),4,1,10⟩
/-- Rotation entry 6313 in the three-prime certificates modulo 17. -/
def o17x6313 : Panels.Entry := ⟨((85,230,-70),(34,62,245),(-238,91,10)),4,1,17⟩
/-- Rotation entry 6314 in the three-prime certificates modulo 17. -/
def o17x6314 : Panels.Entry := ⟨((135,180,120),(216,-120,-63),(-12,-135,216)),0,3,16⟩
/-- Rotation entry 6315 in the three-prime certificates modulo 17. -/
def o17x6315 : Panels.Entry := ⟨((-85,-230,-70),(-170,5,190),(170,-110,155)),3,0,18⟩
/-- Rotation entry 6316 in the three-prime certificates modulo 17. -/
def o17x6316 : Panels.Entry := ⟨((5,-22,254),(230,110,5),(110,-229,-22)),1,5,13⟩
/-- Rotation entry 6317 in the three-prime certificates modulo 17. -/
def o17x6317 : Panels.Entry := ⟨((85,34,238),(230,62,-91),(70,-245,10)),1,6,8⟩
/-- Rotation entry 6318 in the three-prime certificates modulo 17. -/
def o17x6318 : Panels.Entry := ⟨((85,-70,230),(238,59,-70),(34,-238,-85)),4,1,18⟩
/-- Rotation entry 6319 in the three-prime certificates modulo 17. -/
def o17x6319 : Panels.Entry := ⟨((155,-190,-70),(-110,-5,-230),(-170,-170,85)),1,0,16⟩
/-- Rotation entry 6320 in the three-prime certificates modulo 17. -/
def o17x6320 : Panels.Entry := ⟨((5,-170,-190),(-230,-85,70),(110,-170,155)),3,0,2⟩
/-- Rotation entry 6321 in the three-prime certificates modulo 17. -/
def o17x6321 : Panels.Entry := ⟨((155,-170,110),(190,170,-5),(70,-85,-230)),3,0,3⟩
/-- Rotation entry 6322 in the three-prime certificates modulo 17. -/
def o17x6322 : Panels.Entry := ⟨((-85,-170,-170),(-230,5,110),(70,-190,155)),4,0,15⟩
/-- Rotation entry 6323 in the three-prime certificates modulo 17. -/
def o17x6323 : Panels.Entry := ⟨((-85,-238,-34),(-70,-10,245),(230,-91,62)),1,5,8⟩
/-- Rotation entry 6324 in the three-prime certificates modulo 17. -/
def o17x6324 : Panels.Entry := ⟨((107,-230,26),(226,110,43),(50,-5,-250)),3,2,7⟩
/-- Rotation entry 6325 in the three-prime certificates modulo 17. -/
def o17x6325 : Panels.Entry := ⟨((37,-166,190),(-250,-50,5),(34,-187,-170)),3,4,15⟩
/-- Rotation entry 6326 in the three-prime certificates modulo 17. -/
def o17x6326 : Panels.Entry := ⟨((-5,-250,-50),(170,34,-187),(-190,37,-166)),3,6,13⟩
/-- Rotation entry 6327 in the three-prime certificates modulo 17. -/
def o17x6327 : Panels.Entry := ⟨((5,-110,-230),(-254,-22,5),(22,-229,110)),4,1,6⟩
/-- Rotation entry 6328 in the three-prime certificates modulo 17. -/
def o17x6328 : Panels.Entry := ⟨((155,-170,-110),(58,170,-181),(-194,-85,-142)),4,2,2⟩
/-- Rotation entry 6329 in the three-prime certificates modulo 17. -/
def o17x6329 : Panels.Entry := ⟨((203,-50,-146),(-154,-50,-197),(-10,-245,70)),4,2,13⟩
/-- Rotation entry 6330 in the three-prime certificates modulo 17. -/
def o17x6330 : Panels.Entry := ⟨((-187,-134,-110),(-170,110,155),(34,-187,170)),4,4,17⟩
/-- Rotation entry 6331 in the three-prime certificates modulo 17. -/
def o17x6331 : Panels.Entry := ⟨((85,-226,-82),(170,118,-149),(-170,5,-190)),4,6,17⟩
/-- Rotation entry 6332 in the three-prime certificates modulo 17. -/
def o17x6332 : Panels.Entry := ⟨((-85,-170,-170),(-142,181,-110),(-194,-58,155)),4,4,12⟩
/-- Rotation entry 6333 in the three-prime certificates modulo 17. -/
def o17x6333 : Panels.Entry := ⟨((15,-36,252),(180,-177,-36),(-180,-180,-15)),0,5,11⟩
/-- Rotation entry 6334 in the three-prime certificates modulo 17. -/
def o17x6334 : Panels.Entry := ⟨((85,-34,238),(-230,62,91),(70,245,10)),3,5,6⟩
/-- Rotation entry 6335 in the three-prime certificates modulo 17. -/
def o17x6335 : Panels.Entry := ⟨((-63,-216,120),(216,12,135),(120,-135,-180)),0,4,12⟩
/-- Rotation entry 6336 in the three-prime certificates modulo 17. -/
def o17x6336 : Panels.Entry := ⟨((85,-170,-170),(-82,149,-190),(-226,-118,5)),1,1,10⟩
/-- Rotation entry 6337 in the three-prime certificates modulo 17. -/
def o17x6337 : Panels.Entry := ⟨((-133,-190,-106),(-70,155,-190),(-206,70,133)),1,3,13⟩
/-- Rotation entry 6338 in the three-prime certificates modulo 17. -/
def o17x6338 : Panels.Entry := ⟨((-37,-250,34),(-166,50,187),(190,-5,170)),2,2,4⟩
/-- Rotation entry 6339 in the three-prime certificates modulo 17. -/
def o17x6339 : Panels.Entry := ⟨((-187,-170,-34),(-134,110,187),(110,-155,170)),3,3,4⟩
/-- Rotation entry 6340 in the three-prime certificates modulo 17. -/
def o17x6340 : Panels.Entry := ⟨((133,-106,-190),(-70,190,-155),(-206,-133,-70)),4,1,15⟩
/-- Rotation entry 6341 in the three-prime certificates modulo 17. -/
def o17x6341 : Panels.Entry := ⟨((37,-250,-34),(190,5,170),(166,50,-187)),4,2,1⟩
/-- Rotation entry 6342 in the three-prime certificates modulo 17. -/
def o17x6342 : Panels.Entry := ⟨((-155,-70,-190),(-190,133,106),(-70,-206,133)),4,6,11⟩
/-- Rotation entry 6343 in the three-prime certificates modulo 17. -/
def o17x6343 : Panels.Entry := ⟨((5,-254,22),(110,22,229),(230,-5,-110)),4,6,15⟩
/-- Rotation entry 6344 in the three-prime certificates modulo 17. -/
def o17x6344 : Panels.Entry := ⟨((225,-120,0),(72,135,-204),(-96,-180,-153)),0,2,4⟩
/-- Rotation entry 6345 in the three-prime certificates modulo 17. -/
def o17x6345 : Panels.Entry := ⟨((135,-180,120),(204,153,0),(72,-96,-225)),0,4,10⟩
/-- Rotation entry 6346 in the three-prime certificates modulo 17. -/
def o17x6346 : Panels.Entry := ⟨((-155,-170,110),(-194,85,-142),(58,-170,-181)),2,2,2⟩
/-- Rotation entry 6347 in the three-prime certificates modulo 17. -/
def o17x6347 : Panels.Entry := ⟨((85,-226,82),(170,118,149),(170,-5,-190)),3,5,18⟩
/-- Rotation entry 6348 in the three-prime certificates modulo 17. -/
def o17x6348 : Panels.Entry := ⟨((85,-170,-170),(226,-5,118),(82,190,-149)),1,2,13⟩
/-- Rotation entry 6349 in the three-prime certificates modulo 17. -/
def o17x6349 : Panels.Entry := ⟨((85,34,-238),(-170,187,-34),(-170,-170,-85)),2,5,0⟩
/-- Rotation entry 6350 in the three-prime certificates modulo 17. -/
def o17x6350 : Panels.Entry := ⟨((139,-190,-98),(70,-70,235),(202,155,-14)),3,2,14⟩
/-- Rotation entry 6351 in the three-prime certificates modulo 17. -/
def o17x6351 : Panels.Entry := ⟨((155,-194,58),(110,142,181),(170,85,-170)),4,5,7⟩
/-- Rotation entry 6352 in the three-prime certificates modulo 17. -/
def o17x6352 : Panels.Entry := ⟨((-5,-250,50),(230,-26,-107),(-110,-43,-226)),4,6,14⟩
/-- Rotation entry 6353 in the three-prime certificates modulo 17. -/
def o17x6353 : Panels.Entry := ⟨((-5,-170,-190),(118,-170,149),(226,85,-82)),2,2,3⟩
/-- Rotation entry 6354 in the three-prime certificates modulo 17. -/
def o17x6354 : Panels.Entry := ⟨((-155,-194,-58),(110,-142,181),(170,-85,-170)),2,6,5⟩
/-- Rotation entry 6355 in the three-prime certificates modulo 17. -/
def o17x6355 : Panels.Entry := ⟨((85,-230,-70),(-34,62,-245),(-238,-91,10)),2,4,18⟩
/-- Rotation entry 6356 in the three-prime certificates modulo 17. -/
def o17x6356 : Panels.Entry := ⟨((-139,-190,98),(202,-155,-14),(-70,-70,-235)),1,2,12⟩
/-- Rotation entry 6357 in the three-prime certificates modulo 17. -/
def o17x6357 : Panels.Entry := ⟨((5,-50,-250),(170,187,-34),(-190,166,-37)),3,5,15⟩
/-- Rotation entry 6358 in the three-prime certificates modulo 17. -/
def o17x6358 : Panels.Entry := ⟨((5,-226,118),(-190,-82,-149),(170,-85,-170)),2,6,13⟩
/-- Rotation entry 6359 in the three-prime certificates modulo 17. -/
def o17x6359 : Panels.Entry := ⟨((-245,-10,-70),(-34,238,85),(-62,-91,230)),4,1,13⟩
/-- Rotation entry 6360 in the three-prime certificates modulo 17. -/
def o17x6360 : Panels.Entry := ⟨((43,-26,-250),(226,-107,50),(110,230,-5)),2,1,13⟩
/-- Rotation entry 6361 in the three-prime certificates modulo 17. -/
def o17x6361 : Panels.Entry := ⟨((59,-70,-238),(238,85,34),(-70,230,-85)),1,2,4⟩
/-- Rotation entry 6362 in the three-prime certificates modulo 17. -/
def o17x6362 : Panels.Entry := ⟨((5,-250,50),(190,37,166),(170,-34,-187)),1,5,11⟩
/-- Rotation entry 6363 in the three-prime certificates modulo 17. -/
def o17x6363 : Panels.Entry := ⟨((85,-238,34),(230,70,-85),(-70,-59,-238)),3,6,4⟩
/-- Rotation entry 6364 in the three-prime certificates modulo 17. -/
def o17x6364 : Panels.Entry := ⟨((85,-230,70),(-170,-110,-155),(-170,-5,190)),1,0,17⟩
/-- Rotation entry 6365 in the three-prime certificates modulo 17. -/
def o17x6365 : Panels.Entry := ⟨((85,-142,-194),(-170,110,-155),(-170,-181,58)),3,6,18⟩
/-- Rotation entry 6366 in the three-prime certificates modulo 17. -/
def o17x6366 : Panels.Entry := ⟨((5,50,250),(-230,-107,26),(-110,226,-43)),2,6,10⟩
/-- Rotation entry 6367 in the three-prime certificates modulo 17. -/
def o17x6367 : Panels.Entry := ⟨((149,118,170),(-82,226,-85),(190,5,-170)),3,4,1⟩
/-- Rotation entry 6368 in the three-prime certificates modulo 17. -/
def o17x6368 : Panels.Entry := ⟨((-5,170,190),(-250,34,-37),(50,187,-166)),3,6,2⟩
/-- Rotation entry 6369 in the three-prime certificates modulo 17. -/
def o17x6369 : Panels.Entry := ⟨((5,-170,190),(-250,34,37),(50,187,166)),4,5,3⟩
/-- Rotation entry 6370 in the three-prime certificates modulo 17. -/
def o17x6370 : Panels.Entry := ⟨((5,-50,250),(-110,-226,-43),(-230,107,26)),4,5,16⟩
/-- Rotation entry 6371 in the three-prime certificates modulo 17. -/
def o17x6371 : Panels.Entry := ⟨((-43,226,110),(26,-107,230),(250,50,-5)),3,1,15⟩
/-- Rotation entry 6372 in the three-prime certificates modulo 17. -/
def o17x6372 : Panels.Entry := ⟨((235,98,-14),(70,-190,-155),(70,-139,202)),3,6,16⟩
/-- Rotation entry 6373 in the three-prime certificates modulo 17. -/
def o17x6373 : Panels.Entry := ⟨((245,50,-50),(-70,197,-146),(-10,-154,-203)),2,6,6⟩
/-- Rotation entry 6374 in the three-prime certificates modulo 17. -/
def o17x6374 : Panels.Entry := ⟨((-43,-250,26),(-226,50,107),(110,5,230)),1,2,16⟩
/-- Rotation entry 6375 in the three-prime certificates modulo 17. -/
def o17x6375 : Panels.Entry := ⟨((-85,70,230),(-34,238,-85),(-238,-59,-70)),3,1,17⟩
/-- Rotation entry 6376 in the three-prime certificates modulo 17. -/
def o17x6376 : Panels.Entry := ⟨((155,-110,170),(58,-181,-170),(194,142,-85)),3,1,1⟩
/-- Rotation entry 6377 in the three-prime certificates modulo 17. -/
def o17x6377 : Panels.Entry := ⟨((-177,36,180),(36,252,-15),(180,-15,180)),0,4,15⟩
/-- Rotation entry 6378 in the three-prime certificates modulo 17. -/
def o17x6378 : Panels.Entry := ⟨((-107,-50,226),(-230,-5,-110),(-26,250,43)),1,3,10⟩
/-- Rotation entry 6379 in the three-prime certificates modulo 17. -/
def o17x6379 : Panels.Entry := ⟨((149,-190,82),(-170,-170,-85),(-118,5,226)),2,2,8⟩
/-- Rotation entry 6380 in the three-prime certificates modulo 17. -/
def o17x6380 : Panels.Entry := ⟨((-5,-118,226),(-170,170,85),(-190,-149,-82)),3,5,10⟩
/-- Rotation entry 6381 in the three-prime certificates modulo 17. -/
def o17x6381 : Panels.Entry := ⟨((197,-70,146),(50,245,50),(154,10,-203)),1,2,9⟩
/-- Rotation entry 6382 in the three-prime certificates modulo 17. -/
def o17x6382 : Panels.Entry := ⟨((181,-170,-58),(-142,-85,-194),(-110,-170,155)),2,3,3⟩
/-- Rotation entry 6383 in the three-prime certificates modulo 17. -/
def o17x6383 : Panels.Entry := ⟨((229,-110,-22),(110,230,-5),(22,-5,254)),2,3,13⟩
/-- Rotation entry 6384 in the three-prime certificates modulo 17. -/
def o17x6384 : Panels.Entry := ⟨((187,-110,134),(-34,170,187),(170,155,-110)),2,3,17⟩
/-- Rotation entry 6385 in the three-prime certificates modulo 17. -/
def o17x6385 : Panels.Entry := ⟨((149,-82,190),(-170,85,170),(118,226,5)),2,4,5⟩
/-- Rotation entry 6386 in the three-prime certificates modulo 17. -/
def o17x6386 : Panels.Entry := ⟨((-155,-190,70),(-70,133,206),(190,-106,133)),3,6,10⟩
/-- Rotation entry 6387 in the three-prime certificates modulo 17. -/
def o17x6387 : Panels.Entry := ⟨((187,-170,-34),(-134,-110,-187),(-110,-155,170)),2,2,1⟩
/-- Rotation entry 6388 in the three-prime certificates modulo 17. -/
def o17x6388 : Panels.Entry := ⟨((-225,-72,96),(-120,135,-180),(0,204,153)),0,6,11⟩
/-- Rotation entry 6389 in the three-prime certificates modulo 17. -/
def o17x6389 : Panels.Entry := ⟨((-85,170,170),(-194,58,-155),(142,181,-110)),1,1,13⟩
/-- Rotation entry 6390 in the three-prime certificates modulo 17. -/
def o17x6390 : Panels.Entry := ⟨((-203,50,146),(10,245,-70),(-154,-50,-197)),4,2,13⟩
/-- Rotation entry 6391 in the three-prime certificates modulo 17. -/
def o17x6391 : Panels.Entry := ⟨((149,-170,118),(-190,-170,-5),(-82,85,226)),4,3,2⟩
/-- Rotation entry 6392 in the three-prime certificates modulo 17. -/
def o17x6392 : Panels.Entry := ⟨((-155,-202,14),(190,-139,98),(-70,70,235)),4,5,13⟩
/-- Rotation entry 6393 in the three-prime certificates modulo 17. -/
def o17x6393 : Panels.Entry := ⟨((-85,-142,-194),(170,-181,58),(170,110,-155)),2,6,18⟩
/-- Rotation entry 6394 in the three-prime certificates modulo 17. -/
def o17x6394 : Panels.Entry := ⟨((107,226,-50),(-230,110,5),(-26,-43,-250)),4,1,12⟩
/-- Rotation entry 6395 in the three-prime certificates modulo 17. -/
def o17x6395 : Panels.Entry := ⟨((155,58,-194),(170,-170,85),(110,181,142)),4,6,6⟩
/-- Rotation entry 6396 in the three-prime certificates modulo 17. -/
def o17x6396 : Panels.Entry := ⟨((245,-50,-50),(70,146,197),(10,203,-154)),4,6,8⟩
/-- Rotation entry 6397 in the three-prime certificates modulo 17. -/
def o17x6397 : Panels.Entry := ⟨((139,70,-202),(-190,-70,-155),(98,-235,-14)),2,3,5⟩
/-- Rotation entry 6398 in the three-prime certificates modulo 17. -/
def o17x6398 : Panels.Entry := ⟨((197,50,-154),(-70,245,-10),(-146,-50,-203)),1,2,8⟩
/-- Rotation entry 6399 in the three-prime certificates modulo 17. -/
def o17x6399 : Panels.Entry := ⟨((-85,-170,-170),(-142,-110,181),(-194,155,-58)),4,3,15⟩
/-- Rotation entry 6400 in the three-prime certificates modulo 17. -/
def o17x6400 : Panels.Entry := ⟨((37,190,-166),(-250,5,-50),(34,-170,-187)),2,3,12⟩
/-- Rotation entry 6401 in the three-prime certificates modulo 17. -/
def o17x6401 : Panels.Entry := ⟨((245,-70,10),(50,197,154),(50,146,-203)),2,6,16⟩
/-- Rotation entry 6402 in the three-prime certificates modulo 17. -/
def o17x6402 : Panels.Entry := ⟨((-59,-70,-238),(-238,85,34),(-70,-230,85)),4,3,1⟩
/-- Rotation entry 6403 in the three-prime certificates modulo 17. -/
def o17x6403 : Panels.Entry := ⟨((-107,-50,-226),(26,-250,43),(230,5,-110)),2,2,9⟩
/-- Rotation entry 6404 in the three-prime certificates modulo 17. -/
def o17x6404 : Panels.Entry := ⟨((39,0,-252),(0,-255,0),(252,0,39)),0,3,3⟩
/-- Rotation entry 6405 in the three-prime certificates modulo 17. -/
def o17x6405 : Panels.Entry := ⟨((-85,-70,-230),(-238,-10,91),(34,-245,62)),2,2,17⟩
/-- Rotation entry 6406 in the three-prime certificates modulo 17. -/
def o17x6406 : Panels.Entry := ⟨((5,190,-170),(-250,37,34),(-50,-166,-187)),4,6,4⟩
/-- Rotation entry 6407 in the three-prime certificates modulo 17. -/
def o17x6407 : Panels.Entry := ⟨((5,50,-250),(190,166,37),(-170,187,34)),1,6,9⟩
/-- Rotation entry 6408 in the three-prime certificates modulo 17. -/
def o17x6408 : Panels.Entry := ⟨((153,-180,-96),(204,135,72),(0,120,-225)),0,2,17⟩
/-- Rotation entry 6409 in the three-prime certificates modulo 17. -/
def o17x6409 : Panels.Entry := ⟨((-15,-36,-252),(180,-180,15),(180,177,-36)),0,6,13⟩
/-- Rotation entry 6410 in the three-prime certificates modulo 17. -/
def o17x6410 : Panels.Entry := ⟨((85,-34,-238),(70,-238,59),(230,85,70)),4,6,3⟩
/-- Rotation entry 6411 in the three-prime certificates modulo 17. -/
def o17x6411 : Panels.Entry := ⟨((85,-170,-170),(-170,-170,85),(170,-85,170)),1,0,0⟩
/-- Rotation entry 6412 in the three-prime certificates modulo 17. -/
def o17x6412 : Panels.Entry := ⟨((-85,-230,70),(170,-5,190),(170,-110,-155)),4,0,17⟩
/-- Rotation entry 6413 in the three-prime certificates modulo 17. -/
def o17x6413 : Panels.Entry := ⟨((155,110,-170),(-194,142,-85),(-58,-181,-170)),2,4,4⟩
/-- Rotation entry 6414 in the three-prime certificates modulo 17. -/
def o17x6414 : Panels.Entry := ⟨((-43,-226,-110),(-250,50,-5),(-26,-107,230)),2,4,10⟩
/-- Rotation entry 6415 in the three-prime certificates modulo 17. -/
def o17x6415 : Panels.Entry := ⟨((5,118,-226),(-190,-149,-82),(170,-170,-85)),3,5,10⟩
end Sun273568.Triples
