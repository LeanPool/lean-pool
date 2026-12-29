/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves149 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds149 data for the panel moves149 construction. -/
def ds149 : List Vec :=
  [(1, 25, 87), (1, 25, 62), (1, 87, 25), (1, 87, 124), (1, 62, 25), (1, 62, 124), (1, 124, 87),
    (1, 124, 62), (1, 105, 0), (1, 0, 105), (1, 0, 44), (1, 44, 0), (1, 34, 83), (1, 34, 66), (1,
    83, 34), (1, 83, 115), (1, 66, 34), (1, 66, 115), (1, 115, 83), (1, 115, 66), (1, 57, 112),
    (1, 57, 37), (1, 94, 38), (1, 94, 111), (1, 38, 94), (1, 38, 55), (1, 112, 57), (1, 112, 92),
    (1, 37, 57), (1, 37, 92), (1, 111, 94), (1, 111, 55), (1, 55, 38), (1, 55, 111), (1, 92,
    112), (1, 92, 37), (1, 65, 86), (1, 65, 63), (1, 86, 65), (1, 86, 84), (1, 63, 65), (1, 63,
    84), (1, 84, 86), (1, 84, 63), (1, 51, 26), (1, 51, 123), (1, 26, 51), (1, 26, 98), (1, 123,
    51), (1, 123, 98), (1, 98, 26), (1, 98, 123), (1, 6, 75), (1, 6, 74), (1, 79, 4), (1, 79,
    145), (1, 4, 79), (1, 4, 70), (1, 75, 6), (1, 75, 143), (1, 74, 6), (1, 74, 143), (1, 145,
    79), (1, 145, 70), (1, 70, 4), (1, 70, 145), (1, 143, 75), (1, 143, 74), (1, 12, 2), (1, 12,
    147), (1, 2, 12), (1, 2, 137), (1, 147, 12), (1, 147, 137), (1, 137, 2), (1, 137, 147), (0,
    1, 105), (0, 1, 44), (1, 78, 89), (1, 118, 140), (1, 9, 118), (1, 89, 71), (1, 60, 78), (1,
    140, 31), (1, 31, 9), (1, 71, 60), (1, 24, 67), (1, 128, 81), (1, 68, 128), (1, 67, 125), (1,
    82, 24), (1, 81, 21), (1, 21, 68), (1, 125, 82), (1, 72, 103), (1, 116, 20), (1, 129, 116),
    (1, 103, 77), (1, 46, 72), (1, 20, 33), (1, 33, 129), (1, 77, 46), (1, 33, 20), (1, 77, 103),
    (1, 46, 77), (1, 20, 116), (1, 129, 33), (1, 103, 72), (1, 72, 46), (1, 116, 129), (1, 21,
    81), (1, 125, 67), (1, 82, 125), (1, 81, 128), (1, 68, 21), (1, 67, 24), (1, 24, 82), (1,
    128, 68), (1, 31, 140), (1, 71, 89), (1, 60, 71), (1, 140, 118), (1, 9, 31), (1, 89, 78), (1,
    78, 60), (1, 118, 9), (1, 119, 80), (1, 5, 47), (1, 102, 5), (1, 80, 30), (1, 69, 119), (1,
    47, 144), (1, 144, 102), (1, 30, 69), (1, 30, 80), (1, 80, 119), (1, 69, 30), (1, 119, 69),
    (1, 95, 130), (1, 19, 54), (1, 95, 19), (1, 130, 54), (1, 19, 95), (1, 54, 130), (1, 130,
    95), (1, 54, 19), (1, 5, 102), (1, 102, 144), (1, 47, 5), (1, 144, 47)]

/-- Rotation entry 0 in the panel certificates modulo 149. -/
noncomputable def e149x0 : Entry := ⟨((2235,0,0),(0,0,-2235),(0,2235,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 149. -/
noncomputable def e149x1 : Entry := ⟨((0,0,-2235),(-2235,0,0),(0,-2235,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 149. -/
noncomputable def e149x2 : Entry := ⟨((1490,-745,1490),(-745,1490,1490),(1490,1490,-745)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 149. -/
noncomputable def e149x3 : Entry := ⟨((1490,-1490,-745),(745,1490,-1490),(1490,745,1490)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 149. -/
noncomputable def e149x4 : Entry := ⟨((745,1490,1490),(-1490,-745,1490),(1490,-1490,745)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 149. -/
noncomputable def e149x5 : Entry := ⟨((1341,1788,0),(-1788,1341,0),(0,0,2235)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 149. -/
noncomputable def e149x6 : Entry := ⟨((1341,0,1788),(0,-2235,0),(1788,0,-1341)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 149. -/
noncomputable def e149x7 : Entry := ⟨((1788,1341,0),(-1341,1788,0),(0,0,-2235)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 149. -/
noncomputable def e149x8 : Entry := ⟨((2235,0,0),(0,-1341,-1788),(0,-1788,1341)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 149. -/
noncomputable def e149x9 : Entry := ⟨((745,-1490,1490),(298,-1490,-1639),(2086,745,-298)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 149. -/
noncomputable def e149x10 : Entry := ⟨((745,2086,-298),(-1490,745,1490),(-1490,298,-1639)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 149. -/
noncomputable def e149x11 : Entry := ⟨((1490,-1490,-745),(1490,745,1490),(745,1490,-1490)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 149. -/
noncomputable def e149x12 : Entry := ⟨((0,-1788,-1341),(0,-1341,1788),(2235,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 149. -/
noncomputable def e149x13 : Entry := ⟨((298,1490,-1639),(-2086,745,298),(745,1490,1490)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 149. -/
noncomputable def e149x14 : Entry :=
  ⟨((-745,1490,-1490),(-1490,-1490,-745),(1490,-745,-1490)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 149. -/
noncomputable def e149x15 : Entry := ⟨((1490,-1490,745),(-1490,-1639,-298),(745,-298,-2086)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 149. -/
noncomputable def e149x16 : Entry := ⟨((-2235,0,0),(0,0,-2235),(0,2235,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 149. -/
noncomputable def e149x17 : Entry := ⟨((0,0,-2235),(2235,0,0),(0,-2235,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 149. -/
noncomputable def e149x18 : Entry := ⟨((-745,1490,1490),(1490,-745,1490),(-1490,-1490,745)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 149. -/
noncomputable def e149x19 : Entry := ⟨((-1490,-1490,-745),(-745,1490,-1490),(-1490,745,1490)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 149. -/
noncomputable def e149x20 : Entry := ⟨((-1490,-745,1490),(745,1490,1490),(-1490,1490,-745)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 149. -/
noncomputable def e149x21 : Entry := ⟨((-1788,1341,0),(1341,1788,0),(0,0,-2235)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 149. -/
noncomputable def e149x22 : Entry := ⟨((-1341,0,1788),(0,-2235,0),(-1788,0,-1341)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 149. -/
noncomputable def e149x23 : Entry := ⟨((-1341,1788,0),(1788,1341,0),(0,0,2235)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 149. -/
noncomputable def e149x24 : Entry := ⟨((-2235,0,0),(0,-1341,-1788),(0,-1788,1341)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 149. -/
noncomputable def e149x25 : Entry := ⟨((-745,-1490,1490),(-298,-1490,-1639),(-2086,745,-298)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 149. -/
noncomputable def e149x26 : Entry := ⟨((-745,2086,-298),(1490,745,1490),(1490,298,-1639)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 149. -/
noncomputable def e149x27 : Entry := ⟨((-1490,-1490,-745),(-1490,745,1490),(-745,1490,-1490)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 149. -/
noncomputable def e149x28 : Entry := ⟨((0,-1788,-1341),(0,-1341,1788),(-2235,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 149. -/
noncomputable def e149x29 : Entry := ⟨((-298,1490,-1639),(2086,745,298),(-745,1490,1490)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 149. -/
noncomputable def e149x30 : Entry := ⟨((745,1490,-1490),(1490,-1490,-745),(-1490,-745,-1490)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 149. -/
noncomputable def e149x31 : Entry := ⟨((-1490,-1490,745),(1490,-1639,-298),(-745,-298,-2086)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 149. -/
noncomputable def e149x32 : Entry := ⟨((1490,1490,-745),(745,-1490,-1490),(-1490,745,-1490)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 149. -/
noncomputable def e149x33 : Entry := ⟨((-1490,1490,-745),(-745,-1490,-1490),(1490,745,-1490)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 149. -/
noncomputable def e149x34 : Entry := ⟨((745,-1490,-1490),(1490,1490,-745),(1490,-745,1490)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 149. -/
noncomputable def e149x35 : Entry :=
  ⟨((-745,-1490,-1490),(-1490,1490,-745),(-1490,-745,1490)),4,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 149. -/
noncomputable def e149x36 : Entry := ⟨((0,-2235,0),(-1341,0,1788),(1788,0,1341)),0,3,0⟩
/-- Rotation entry 37 in the panel certificates modulo 149. -/
noncomputable def e149x37 : Entry := ⟨((1788,1341,0),(0,0,2235),(1341,-1788,0)),0,4,0⟩
/-- Rotation entry 38 in the panel certificates modulo 149. -/
noncomputable def e149x38 : Entry := ⟨((720,-2115,60),(-2085,-720,-360),(-360,-60,2205)),0,0,1⟩
/-- Rotation entry 39 in the panel certificates modulo 149. -/
noncomputable def e149x39 : Entry := ⟨((2085,720,-360),(-360,-60,-2205),(720,-2115,-60)),0,0,2⟩
/-- Rotation entry 40 in the panel certificates modulo 149. -/
noncomputable def e149x40 : Entry := ⟨((2085,360,720),(-720,-60,2115),(360,-2205,60)),0,0,3⟩
/-- Rotation entry 41 in the panel certificates modulo 149. -/
noncomputable def e149x41 : Entry := ⟨((360,-2205,-60),(720,60,2115),(-2085,-360,720)),0,0,4⟩
/-- Rotation entry 42 in the panel certificates modulo 149. -/
noncomputable def e149x42 : Entry := ⟨((2085,-360,720),(360,2205,60),(-720,60,2115)),0,0,5⟩
/-- Rotation entry 43 in the panel certificates modulo 149. -/
noncomputable def e149x43 : Entry := ⟨((2085,-720,-360),(-360,60,-2205),(-720,-2115,60)),0,0,8⟩
/-- Rotation entry 44 in the panel certificates modulo 149. -/
noncomputable def e149x44 : Entry := ⟨((0,-2235,0),(-2100,0,765),(765,0,2100)),0,0,10⟩
/-- Rotation entry 45 in the panel certificates modulo 149. -/
noncomputable def e149x45 : Entry := ⟨((2160,-315,480),(-540,-480,2115),(-195,-2160,-540)),0,0,13⟩
/-- Rotation entry 46 in the panel certificates modulo 149. -/
noncomputable def e149x46 : Entry := ⟨((-195,-2160,540),(-2160,315,480),(540,480,2115)),0,0,14⟩
/-- Rotation entry 47 in the panel certificates modulo 149. -/
noncomputable def e149x47 : Entry := ⟨((540,-2115,480),(-195,-540,-2160),(-2160,-480,315)),0,0,15⟩
/-- Rotation entry 48 in the panel certificates modulo 149. -/
noncomputable def e149x48 : Entry := ⟨((2160,-480,-315),(-195,540,-2160),(-540,-2115,-480)),0,0,17⟩
/-- Rotation entry 49 in the panel certificates modulo 149. -/
noncomputable def e149x49 : Entry := ⟨((-540,-2115,480),(195,-540,-2160),(2160,-480,315)),0,0,18⟩
/-- Rotation entry 50 in the panel certificates modulo 149. -/
noncomputable def e149x50 : Entry := ⟨((195,-2160,540),(540,-480,-2115),(-2160,-315,-480)),0,0,19⟩
/-- Rotation entry 51 in the panel certificates modulo 149. -/
noncomputable def e149x51 : Entry := ⟨((315,-2160,-480),(-480,-540,2115),(-2160,-195,-540)),0,0,21⟩
/-- Rotation entry 52 in the panel certificates modulo 149. -/
noncomputable def e149x52 : Entry := ⟨((315,-2160,480),(480,540,2115),(-2160,-195,540)),0,0,22⟩
/-- Rotation entry 53 in the panel certificates modulo 149. -/
noncomputable def e149x53 : Entry :=
  ⟨((315,-1680,-1440),(-1680,765,-1260),(1440,1260,-1155)),0,0,23⟩
/-- Rotation entry 54 in the panel certificates modulo 149. -/
noncomputable def e149x54 : Entry :=
  ⟨((315,-1680,1440),(-1440,-1260,-1155),(-1680,765,1260)),0,0,24⟩
/-- Rotation entry 55 in the panel certificates modulo 149. -/
noncomputable def e149x55 : Entry :=
  ⟨((-1680,-1260,765),(-1440,1155,-1260),(315,-1440,-1680)),0,0,25⟩
/-- Rotation entry 56 in the panel certificates modulo 149. -/
noncomputable def e149x56 : Entry := ⟨((315,-1440,1680),(1680,1260,765),(1440,-1155,-1260)),0,0,26⟩
/-- Rotation entry 57 in the panel certificates modulo 149. -/
noncomputable def e149x57 : Entry := ⟨((2160,540,-195),(-315,480,-2160),(480,-2115,-540)),0,0,28⟩
/-- Rotation entry 58 in the panel certificates modulo 149. -/
noncomputable def e149x58 : Entry := ⟨((2160,-540,-195),(315,480,2160),(480,2115,-540)),0,0,30⟩
/-- Rotation entry 59 in the panel certificates modulo 149. -/
noncomputable def e149x59 : Entry :=
  ⟨((-315,-1440,1680),(-1680,1260,765),(-1440,-1155,-1260)),0,0,31⟩
/-- Rotation entry 60 in the panel certificates modulo 149. -/
noncomputable def e149x60 : Entry :=
  ⟨((1680,-1260,765),(1440,1155,-1260),(-315,-1440,-1680)),0,0,32⟩
/-- Rotation entry 61 in the panel certificates modulo 149. -/
noncomputable def e149x61 : Entry :=
  ⟨((1440,-1260,-1155),(315,1680,-1440),(-1680,-765,-1260)),0,0,33⟩
/-- Rotation entry 62 in the panel certificates modulo 149. -/
noncomputable def e149x62 : Entry :=
  ⟨((1680,765,-1260),(-315,-1680,-1440),(1440,-1260,1155)),0,0,34⟩
/-- Rotation entry 63 in the panel certificates modulo 149. -/
noncomputable def e149x63 : Entry := ⟨((-315,-2160,480),(-480,540,2115),(2160,-195,540)),0,0,35⟩
/-- Rotation entry 64 in the panel certificates modulo 149. -/
noncomputable def e149x64 : Entry := ⟨((-315,-2160,-480),(480,-540,2115),(2160,-195,-540)),0,0,36⟩
/-- Rotation entry 65 in the panel certificates modulo 149. -/
noncomputable def e149x65 : Entry := ⟨((1680,-315,1440),(-765,1680,1260),(1260,1440,-1155)),0,0,37⟩
/-- Rotation entry 66 in the panel certificates modulo 149. -/
noncomputable def e149x66 : Entry :=
  ⟨((-1260,-1440,-1155),(-1680,315,1440),(765,-1680,1260)),0,0,38⟩
/-- Rotation entry 67 in the panel certificates modulo 149. -/
noncomputable def e149x67 : Entry := ⟨((1260,-1155,1440),(-765,1260,1680),(-1680,-1440,315)),0,0,39⟩
/-- Rotation entry 68 in the panel certificates modulo 149. -/
noncomputable def e149x68 : Entry := ⟨((765,-1260,1680),(1680,1440,315),(1260,-1155,-1440)),0,0,40⟩
/-- Rotation entry 69 in the panel certificates modulo 149. -/
noncomputable def e149x69 : Entry :=
  ⟨((-765,-1260,1680),(-1680,1440,315),(-1260,-1155,-1440)),0,0,41⟩
/-- Rotation entry 70 in the panel certificates modulo 149. -/
noncomputable def e149x70 : Entry := ⟨((-1260,-1155,1440),(765,1260,1680),(1680,-1440,315)),0,0,42⟩
/-- Rotation entry 71 in the panel certificates modulo 149. -/
noncomputable def e149x71 : Entry := ⟨((1680,315,1440),(765,1680,-1260),(1260,-1440,-1155)),0,0,43⟩
/-- Rotation entry 72 in the panel certificates modulo 149. -/
noncomputable def e149x72 : Entry := ⟨((1260,-1440,1155),(765,1680,1260),(1680,315,-1440)),0,0,44⟩
/-- Rotation entry 73 in the panel certificates modulo 149. -/
noncomputable def e149x73 : Entry :=
  ⟨((-1260,-1680,765),(-1155,1440,1260),(-1440,315,-1680)),0,0,45⟩
/-- Rotation entry 74 in the panel certificates modulo 149. -/
noncomputable def e149x74 : Entry :=
  ⟨((1440,-315,-1680),(-1155,1440,-1260),(-1260,-1680,-765)),0,0,46⟩
/-- Rotation entry 75 in the panel certificates modulo 149. -/
noncomputable def e149x75 : Entry := ⟨((1260,-765,1680),(1440,1680,-315),(-1155,1260,1440)),0,0,47⟩
/-- Rotation entry 76 in the panel certificates modulo 149. -/
noncomputable def e149x76 : Entry :=
  ⟨((-1260,-765,-1680),(-1155,-1260,1440),(1440,-1680,-315)),0,0,49⟩
/-- Rotation entry 77 in the panel certificates modulo 149. -/
noncomputable def e149x77 : Entry := ⟨((1440,-1680,315),(1155,1260,1440),(-1260,-765,1680)),0,0,50⟩
/-- Rotation entry 78 in the panel certificates modulo 149. -/
noncomputable def e149x78 : Entry := ⟨((1260,-1680,-765),(1440,315,1680),(1155,1440,-1260)),0,0,51⟩
/-- Rotation entry 79 in the panel certificates modulo 149. -/
noncomputable def e149x79 : Entry := ⟨((1260,-1680,765),(1155,1440,1260),(1440,315,-1680)),0,0,52⟩
/-- Rotation entry 80 in the panel certificates modulo 149. -/
noncomputable def e149x80 : Entry := ⟨((-60,-360,2205),(-2115,720,60),(-720,-2085,-360)),0,0,53⟩
/-- Rotation entry 81 in the panel certificates modulo 149. -/
noncomputable def e149x81 : Entry := ⟨((2115,-540,-480),(480,2160,-315),(-540,-195,-2160)),0,0,55⟩
/-- Rotation entry 82 in the panel certificates modulo 149. -/
noncomputable def e149x82 : Entry := ⟨((2115,-540,480),(540,195,-2160),(-480,-2160,-315)),0,0,56⟩
/-- Rotation entry 83 in the panel certificates modulo 149. -/
noncomputable def e149x83 : Entry := ⟨((2115,-60,-720),(-60,2205,-360),(-720,-360,-2085)),0,0,59⟩
/-- Rotation entry 84 in the panel certificates modulo 149. -/
noncomputable def e149x84 : Entry := ⟨((60,-2205,-360),(-2115,60,-720),(720,360,-2085)),0,0,60⟩
/-- Rotation entry 85 in the panel certificates modulo 149. -/
noncomputable def e149x85 : Entry := ⟨((-60,-2205,-360),(-720,360,-2085),(2115,60,-720)),0,0,61⟩
/-- Rotation entry 86 in the panel certificates modulo 149. -/
noncomputable def e149x86 : Entry := ⟨((2115,60,720),(720,-360,-2085),(-60,-2205,360)),0,0,62⟩
/-- Rotation entry 87 in the panel certificates modulo 149. -/
noncomputable def e149x87 : Entry := ⟨((540,-2160,195),(-2115,-480,540),(480,315,2160)),0,0,63⟩
/-- Rotation entry 88 in the panel certificates modulo 149. -/
noncomputable def e149x88 : Entry := ⟨((2115,480,540),(480,315,-2160),(540,-2160,-195)),0,0,64⟩
/-- Rotation entry 89 in the panel certificates modulo 149. -/
noncomputable def e149x89 : Entry := ⟨((2115,540,480),(-480,2160,-315),(540,-195,-2160)),0,0,66⟩
/-- Rotation entry 90 in the panel certificates modulo 149. -/
noncomputable def e149x90 : Entry := ⟨((720,-2085,-360),(-2115,-720,-60),(-60,360,-2205)),0,0,68⟩
/-- Rotation entry 91 in the panel certificates modulo 149. -/
noncomputable def e149x91 : Entry := ⟨((-360,-2085,-720),(-60,-720,2115),(2205,-360,-60)),0,0,69⟩
/-- Rotation entry 92 in the panel certificates modulo 149. -/
noncomputable def e149x92 : Entry := ⟨((2205,-60,-360),(360,720,2085),(60,-2115,720)),0,0,71⟩
/-- Rotation entry 93 in the panel certificates modulo 149. -/
noncomputable def e149x93 : Entry := ⟨((2205,60,-360),(360,-720,2085),(-60,-2115,-720)),0,0,73⟩
/-- Rotation entry 94 in the panel certificates modulo 149. -/
noncomputable def e149x94 : Entry := ⟨((-60,-2115,720),(-2205,-60,-360),(360,-720,-2085)),0,0,74⟩
/-- Rotation entry 95 in the panel certificates modulo 149. -/
noncomputable def e149x95 : Entry := ⟨((360,-2085,720),(-2205,-360,60),(60,-720,-2115)),0,0,75⟩
/-- Rotation entry 96 in the panel certificates modulo 149. -/
noncomputable def e149x96 : Entry := ⟨((60,-720,2115),(2205,360,60),(360,-2085,-720)),0,0,76⟩
/-- Rotation entry 97 in the panel certificates modulo 149. -/
noncomputable def e149x97 : Entry := ⟨((0,-2100,765),(0,-765,-2100),(2235,0,0)),0,0,77⟩
/-- Rotation entry 98 in the panel certificates modulo 149. -/
noncomputable def e149x98 : Entry := ⟨((0,-2100,-765),(-2235,0,0),(0,765,-2100)),0,0,78⟩
/-- Rotation entry 99 in the panel certificates modulo 149. -/
noncomputable def e149x99 : Entry := ⟨((1620,-1035,1140),(-1260,60,1845),(-885,-1980,-540)),0,0,79⟩
/-- Rotation entry 100 in the panel certificates modulo 149. -/
noncomputable def e149x100 : Entry :=
  ⟨((1980,-1035,60),(-540,-1140,-1845),(-885,-1620,1260)),0,0,80⟩
/-- Rotation entry 101 in the panel certificates modulo 149. -/
noncomputable def e149x101 : Entry :=
  ⟨((-885,-1260,-1620),(-540,1845,-1140),(1980,-60,-1035)),0,0,81⟩
/-- Rotation entry 102 in the panel certificates modulo 149. -/
noncomputable def e149x102 : Entry := ⟨((1620,-1140,-1035),(1260,1845,-60),(885,-540,1980)),0,0,83⟩
/-- Rotation entry 103 in the panel certificates modulo 149. -/
noncomputable def e149x103 : Entry :=
  ⟨((885,-1260,-1620),(540,1845,-1140),(-1980,-60,-1035)),0,0,84⟩
/-- Rotation entry 104 in the panel certificates modulo 149. -/
noncomputable def e149x104 : Entry := ⟨((-1620,-1035,1140),(1260,60,1845),(885,-1980,-540)),0,0,86⟩
/-- Rotation entry 105 in the panel certificates modulo 149. -/
noncomputable def e149x105 : Entry := ⟨((1035,-1980,60),(1620,885,1260),(-1140,-540,1845)),0,0,87⟩
/-- Rotation entry 106 in the panel certificates modulo 149. -/
noncomputable def e149x106 : Entry := ⟨((1035,-1620,1140),(-1980,-885,540),(60,-1260,-1845)),0,0,88⟩
/-- Rotation entry 107 in the panel certificates modulo 149. -/
noncomputable def e149x107 : Entry :=
  ⟨((-60,-1845,1260),(-1980,-540,-885),(-1035,1140,1620)),0,0,89⟩
/-- Rotation entry 108 in the panel certificates modulo 149. -/
noncomputable def e149x108 : Entry := ⟨((60,-1845,1260),(-1035,-1140,-1620),(-1980,540,885)),0,0,92⟩
/-- Rotation entry 109 in the panel certificates modulo 149. -/
noncomputable def e149x109 : Entry :=
  ⟨((-60,-1260,-1845),(-1980,885,-540),(1035,1620,-1140)),0,0,93⟩
/-- Rotation entry 110 in the panel certificates modulo 149. -/
noncomputable def e149x110 : Entry := ⟨((-1035,-1980,60),(-1620,885,1260),(1140,-540,1845)),0,0,94⟩
/-- Rotation entry 111 in the panel certificates modulo 149. -/
noncomputable def e149x111 : Entry := ⟨((1845,-540,1140),(1260,885,-1620),(60,-1980,-1035)),0,0,96⟩
/-- Rotation entry 112 in the panel certificates modulo 149. -/
noncomputable def e149x112 : Entry :=
  ⟨((-1260,-1620,-885),(60,1035,-1980),(1845,-1140,-540)),0,0,97⟩
/-- Rotation entry 113 in the panel certificates modulo 149. -/
noncomputable def e149x113 : Entry := ⟨((-540,-1980,885),(1845,60,1260),(1140,-1035,-1620)),0,0,98⟩
/-- Rotation entry 114 in the panel certificates modulo 149. -/
noncomputable def e149x114 : Entry := ⟨((540,-1980,885),(-1845,60,1260),(-1140,-1035,-1620)),0,0,99⟩
/-- Rotation entry 115 in the panel certificates modulo 149. -/
noncomputable def e149x115 : Entry :=
  ⟨((1260,-1620,-885),(-1845,-1140,-540),(-60,1035,-1980)),0,0,100⟩
/-- Rotation entry 116 in the panel certificates modulo 149. -/
noncomputable def e149x116 : Entry := ⟨((1140,-1620,1035),(-540,885,1980),(1845,1260,-60)),0,0,102⟩
/-- Rotation entry 117 in the panel certificates modulo 149. -/
noncomputable def e149x117 : Entry := ⟨((1260,-885,-1620),(60,1980,-1035),(1845,540,1140)),0,0,103⟩
/-- Rotation entry 118 in the panel certificates modulo 149. -/
noncomputable def e149x118 : Entry := ⟨((1845,-60,1260),(1140,1035,-1620),(540,-1980,-885)),0,0,105⟩
/-- Rotation entry 119 in the panel certificates modulo 149. -/
noncomputable def e149x119 : Entry := ⟨((1845,1140,-540),(-60,1035,1980),(1260,-1620,885)),0,0,106⟩
/-- Rotation entry 120 in the panel certificates modulo 149. -/
noncomputable def e149x120 : Entry :=
  ⟨((-1260,-1620,885),(-1845,1140,-540),(-60,-1035,-1980)),0,0,107⟩
/-- Rotation entry 121 in the panel certificates modulo 149. -/
noncomputable def e149x121 : Entry :=
  ⟨((1845,60,-1260),(-540,-1980,-885),(1140,-1035,1620)),0,0,108⟩
/-- Rotation entry 122 in the panel certificates modulo 149. -/
noncomputable def e149x122 : Entry := ⟨((1980,-885,-540),(1035,1620,1140),(60,1260,-1845)),0,0,111⟩
/-- Rotation entry 123 in the panel certificates modulo 149. -/
noncomputable def e149x123 : Entry :=
  ⟨((-1035,-1980,-60),(-1620,885,-1260),(-1140,540,1845)),0,0,112⟩
/-- Rotation entry 124 in the panel certificates modulo 149. -/
noncomputable def e149x124 : Entry := ⟨((1035,-60,1980),(-1620,1260,885),(-1140,-1845,540)),0,0,113⟩
/-- Rotation entry 125 in the panel certificates modulo 149. -/
noncomputable def e149x125 : Entry :=
  ⟨((-1035,-1140,1620),(1980,-540,885),(60,-1845,-1260)),0,0,114⟩
/-- Rotation entry 126 in the panel certificates modulo 149. -/
noncomputable def e149x126 : Entry :=
  ⟨((1035,-1140,1620),(-1980,-540,885),(-60,-1845,-1260)),0,0,115⟩
/-- Rotation entry 127 in the panel certificates modulo 149. -/
noncomputable def e149x127 : Entry := ⟨((1140,-1845,540),(1620,1260,885),(-1035,-60,1980)),0,0,116⟩
/-- Rotation entry 128 in the panel certificates modulo 149. -/
noncomputable def e149x128 : Entry := ⟨((1035,-1980,-60),(1620,885,-1260),(1140,540,1845)),0,0,117⟩
/-- Rotation entry 129 in the panel certificates modulo 149. -/
noncomputable def e149x129 : Entry :=
  ⟨((540,-1140,1845),(-885,1620,1260),(-1980,-1035,-60)),0,0,119⟩
/-- Rotation entry 130 in the panel certificates modulo 149. -/
noncomputable def e149x130 : Entry :=
  ⟨((885,-1260,1620),(1980,60,-1035),(-540,-1845,-1140)),0,0,122⟩
/-- Rotation entry 131 in the panel certificates modulo 149. -/
noncomputable def e149x131 : Entry :=
  ⟨((-885,-1260,1620),(-1980,60,-1035),(540,-1845,-1140)),0,0,123⟩
/-- Rotation entry 132 in the panel certificates modulo 149. -/
noncomputable def e149x132 : Entry := ⟨((885,540,1980),(1620,1140,-1035),(1260,-1845,-60)),0,0,124⟩
/-- Rotation entry 133 in the panel certificates modulo 149. -/
noncomputable def e149x133 : Entry := ⟨((1260,-60,1845),(885,1980,-540),(1620,-1035,-1140)),0,0,125⟩
/-- Rotation entry 134 in the panel certificates modulo 149. -/
noncomputable def e149x134 : Entry := ⟨((1980,-1035,-60),(885,1620,1260),(-540,-1140,1845)),0,0,126⟩
/-- Rotation entry 135 in the panel certificates modulo 149. -/
noncomputable def e149x135 : Entry :=
  ⟨((1800,-360,-1275),(-675,-2100,-360),(1140,-675,1800)),0,0,127⟩
/-- Rotation entry 136 in the panel certificates modulo 149. -/
noncomputable def e149x136 : Entry :=
  ⟨((-675,-1800,-1140),(-360,1275,-1800),(-2100,360,675)),0,0,129⟩
/-- Rotation entry 137 in the panel certificates modulo 149. -/
noncomputable def e149x137 : Entry := ⟨((675,-1800,-1140),(360,1275,-1800),(2100,360,675)),0,0,132⟩
/-- Rotation entry 138 in the panel certificates modulo 149. -/
noncomputable def e149x138 : Entry := ⟨((675,-1140,1800),(2100,675,-360),(-360,1800,1275)),0,0,133⟩
/-- Rotation entry 139 in the panel certificates modulo 149. -/
noncomputable def e149x139 : Entry :=
  ⟨((675,-2100,-360),(-1800,-360,-1275),(1140,675,-1800)),0,0,134⟩
/-- Rotation entry 140 in the panel certificates modulo 149. -/
noncomputable def e149x140 : Entry :=
  ⟨((1800,-1275,-360),(-675,-360,-2100),(-1140,-1800,675)),0,0,136⟩
/-- Rotation entry 141 in the panel certificates modulo 149. -/
noncomputable def e149x141 : Entry :=
  ⟨((-1800,-1275,-360),(675,-360,-2100),(1140,-1800,675)),0,0,137⟩
/-- Rotation entry 142 in the panel certificates modulo 149. -/
noncomputable def e149x142 : Entry := ⟨((1140,-675,-1800),(675,2100,-360),(1800,-360,1275)),0,0,138⟩
/-- Rotation entry 143 in the panel certificates modulo 149. -/
noncomputable def e149x143 : Entry :=
  ⟨((1275,-1800,360),(-360,-675,-2100),(1800,1140,-675)),0,0,139⟩
/-- Rotation entry 144 in the panel certificates modulo 149. -/
noncomputable def e149x144 : Entry := ⟨((360,-2100,-675),(1800,675,-1140),(1275,-360,1800)),0,0,140⟩
/-- Rotation entry 145 in the panel certificates modulo 149. -/
noncomputable def e149x145 : Entry :=
  ⟨((1275,-1800,-360),(-1800,-1140,-675),(360,675,-2100)),0,0,141⟩
/-- Rotation entry 146 in the panel certificates modulo 149. -/
noncomputable def e149x146 : Entry := ⟨((-360,-2100,675),(-1800,675,1140),(1275,360,1800)),0,0,142⟩
/-- Rotation entry 147 in the panel certificates modulo 149. -/
noncomputable def e149x147 : Entry := ⟨((360,-2100,675),(1800,675,1140),(-1275,360,1800)),0,0,143⟩
/-- Rotation entry 148 in the panel certificates modulo 149. -/
noncomputable def e149x148 : Entry :=
  ⟨((-360,-2100,-675),(-1800,675,-1140),(-1275,-360,1800)),0,0,145⟩
/-- Rotation entry 149 in the panel certificates modulo 149. -/
noncomputable def e149x149 : Entry :=
  ⟨((360,-675,-2100),(-1275,-1800,360),(1800,-1140,675)),0,0,146⟩
/-- Rotation entry 150 in the panel certificates modulo 149. -/
noncomputable def e149x150 : Entry :=
  ⟨((-675,-1800,1140),(360,-1275,-1800),(2100,-360,675)),0,0,148⟩
/-- Rotation entry 151 in the panel certificates modulo 149. -/
noncomputable def e149x151 : Entry := ⟨((2100,360,-675),(360,1275,1800),(675,-1800,1140)),0,0,149⟩
/-- Rotation entry 152 in the panel certificates modulo 149. -/
noncomputable def e149x152 : Entry := ⟨((1390,265,1730),(-1415,-1130,1310),(1030,-1910,-535)),2,0,7⟩
/-- Rotation entry 153 in the panel certificates modulo 149. -/
noncomputable def e149x153 : Entry := ⟨((1910,890,745),(-1145,1210,1490),(190,-1655,1490)),2,0,9⟩
/-- Rotation entry 154 in the panel certificates modulo 149. -/
noncomputable def e149x154 : Entry :=
  ⟨((-1145,-1490,-1210),(190,-1490,1655),(1910,-745,-890)),2,0,11⟩
/-- Rotation entry 155 in the panel certificates modulo 149. -/
noncomputable def e149x155 : Entry := ⟨((-490,-1930,1015),(-1865,910,830),(1130,665,1810)),2,0,16⟩
/-- Rotation entry 156 in the panel certificates modulo 149. -/
noncomputable def e149x156 : Entry :=
  ⟨((1210,-1655,890),(-1145,190,1910),(-1490,-1490,-745)),2,0,20⟩
/-- Rotation entry 157 in the panel certificates modulo 149. -/
noncomputable def e149x157 : Entry := ⟨((-610,-1270,1735),(-1865,1210,230),(1070,1385,1390)),2,0,27⟩
/-- Rotation entry 158 in the panel certificates modulo 149. -/
noncomputable def e149x158 : Entry := ⟨((230,-2215,190),(-2185,-190,430),(410,230,2185)),2,0,48⟩
/-- Rotation entry 159 in the panel certificates modulo 149. -/
noncomputable def e149x159 : Entry :=
  ⟨((950,-1750,1015),(-1225,-1390,-1250),(-1610,25,1550)),2,0,54⟩
/-- Rotation entry 160 in the panel certificates modulo 149. -/
noncomputable def e149x160 : Entry :=
  ⟨((1210,-1865,230),(1270,610,-1735),(-1385,-1070,-1390)),2,0,57⟩
/-- Rotation entry 161 in the panel certificates modulo 149. -/
noncomputable def e149x161 : Entry := ⟨((1930,1015,-490),(-910,830,-1865),(665,-1810,-1130)),2,0,58⟩
/-- Rotation entry 162 in the panel certificates modulo 149. -/
noncomputable def e149x162 : Entry := ⟨((-25,-1750,1390),(1610,950,1225),(-1550,1015,1250)),2,0,65⟩
/-- Rotation entry 163 in the panel certificates modulo 149. -/
noncomputable def e149x163 : Entry := ⟨((-910,-1990,-455),(-1690,455,1390),(1145,-910,1690)),2,0,67⟩
/-- Rotation entry 164 in the panel certificates modulo 149. -/
noncomputable def e149x164 : Entry :=
  ⟨((-1015,-1750,-950),(1550,-25,-1610),(1250,-1390,1225)),2,0,70⟩
/-- Rotation entry 165 in the panel certificates modulo 149. -/
noncomputable def e149x165 : Entry :=
  ⟨((-1550,-1610,-25),(-1015,950,1750),(1250,-1225,1390)),2,0,72⟩
/-- Rotation entry 166 in the panel certificates modulo 149. -/
noncomputable def e149x166 : Entry :=
  ⟨((1610,-1495,-410),(-1255,-910,-1610),(-910,-1390,1495)),2,0,85⟩
/-- Rotation entry 167 in the panel certificates modulo 149. -/
noncomputable def e149x167 : Entry := ⟨((10,-1415,1730),(-2185,-370,-290),(470,-1690,-1385)),2,0,91⟩
/-- Rotation entry 168 in the panel certificates modulo 149. -/
noncomputable def e149x168 : Entry := ⟨((1970,290,1015),(-290,2215,-70),(1015,70,-1990)),2,0,95⟩
/-- Rotation entry 169 in the panel certificates modulo 149. -/
noncomputable def e149x169 : Entry := ⟨((-265,-550,-2150),(-850,-1975,610),(2050,-890,-25)),2,0,101⟩
/-- Rotation entry 170 in the panel certificates modulo 149. -/
noncomputable def e149x170 : Entry := ⟨((1735,-1250,650),(650,1625,1390),(-1250,-890,1625)),2,0,104⟩
/-- Rotation entry 171 in the panel certificates modulo 149. -/
noncomputable def e149x171 : Entry := ⟨((1250,-1735,-650),(890,1250,-1625),(1625,650,1390)),2,0,121⟩
/-- Rotation entry 172 in the panel certificates modulo 149. -/
noncomputable def e149x172 : Entry :=
  ⟨((-1865,-1130,-490),(-910,665,1930),(830,-1810,1015)),2,0,128⟩
/-- Rotation entry 173 in the panel certificates modulo 149. -/
noncomputable def e149x173 : Entry := ⟨((215,-2170,490),(-910,-535,-1970),(2030,-10,-935)),2,0,130⟩
/-- Rotation entry 174 in the panel certificates modulo 149. -/
noncomputable def e149x174 : Entry :=
  ⟨((610,-1070,1865),(1735,1390,230),(1270,-1385,-1210)),2,0,135⟩
/-- Rotation entry 175 in the panel certificates modulo 149. -/
noncomputable def e149x175 : Entry :=
  ⟨((-1390,-1735,-230),(1070,-610,-1865),(1385,-1270,1210)),2,0,147⟩
/-- Rotation entry 176 in the panel certificates modulo 149. -/
noncomputable def e149x176 : Entry := ⟨((1730,290,-1385),(10,2185,470),(1415,-370,1690)),2,0,150⟩
/-- Rotation entry 177 in the panel certificates modulo 149. -/
noncomputable def e149x177 : Entry := ⟨((-648,-2139,0),(-2139,648,0),(0,0,2235)),0,1,12⟩
/-- Rotation entry 178 in the panel certificates modulo 149. -/
noncomputable def e149x178 : Entry :=
  ⟨((-480,-2115,-540),(1917,-144,-1140),(1044,-708,1845)),0,1,29⟩
/-- Rotation entry 179 in the panel certificates modulo 149. -/
noncomputable def e149x179 : Entry := ⟨((1827,1236,-360),(264,252,2205),(1260,-1845,60)),0,1,82⟩
/-- Rotation entry 180 in the panel certificates modulo 149. -/
noncomputable def e149x180 : Entry :=
  ⟨((-1620,-1260,885),(-1512,1059,-1260),(291,-1512,-1620)),0,1,90⟩
/-- Rotation entry 181 in the panel certificates modulo 149. -/
noncomputable def e149x181 : Entry :=
  ⟨((-1140,-1620,-1035),(-1152,1539,-1140),(1539,-48,-1620)),0,1,109⟩
/-- Rotation entry 182 in the panel certificates modulo 149. -/
noncomputable def e149x182 : Entry := ⟨((1845,-540,-1140),(972,1896,675),(804,-1053,1800)),0,1,110⟩
/-- Rotation entry 183 in the panel certificates modulo 149. -/
noncomputable def e149x183 : Entry :=
  ⟨((-1620,-1035,-1140),(477,1236,-1800),(1464,-1548,-675)),0,1,120⟩
/-- Rotation entry 184 in the panel certificates modulo 149. -/
noncomputable def e149x184 : Entry :=
  ⟨((507,-1224,-1800),(-1224,1368,-1275),(1800,1275,-360)),0,1,131⟩
/-- Rotation entry 185 in the panel certificates modulo 149. -/
noncomputable def e149x185 : Entry :=
  ⟨((-1275,-1800,-360),(792,-144,-2085),(1656,-1317,720)),0,1,144⟩
/-- Rotation entry 186 in the panel certificates modulo 149. -/
noncomputable def e149x186 : Entry := ⟨((2085,-360,-720),(792,1275,1656),(-144,1800,-1317)),0,2,6⟩
/-- Rotation entry 187 in the panel certificates modulo 149. -/
noncomputable def e149x187 : Entry := ⟨((612,-1680,1341),(-2100,-765,0),(-459,1260,1788)),0,2,12⟩
/-- Rotation entry 188 in the panel certificates modulo 149. -/
noncomputable def e149x188 : Entry := ⟨((1539,-720,1452),(-1548,-60,1611),(480,2115,540)),0,2,29⟩
/-- Rotation entry 189 in the panel certificates modulo 149. -/
noncomputable def e149x189 : Entry := ⟨((1884,-720,-963),(-1035,-60,-1980),(-612,-2115,384)),0,2,90⟩
/-- Rotation entry 190 in the panel certificates modulo 149. -/
noncomputable def e149x190 : Entry :=
  ⟨((-540,-885,1980),(-2019,-540,-792),(792,-1980,-669)),0,2,109⟩
/-- Rotation entry 191 in the panel certificates modulo 149. -/
noncomputable def e149x191 : Entry :=
  ⟨((-708,-2115,-144),(-1845,540,1140),(-1044,480,-1917)),0,2,110⟩
/-- Rotation entry 192 in the panel certificates modulo 149. -/
noncomputable def e149x192 : Entry := ⟨((1980,885,540),(-792,540,2019),(669,-1980,792)),0,2,118⟩
/-- Rotation entry 193 in the panel certificates modulo 149. -/
noncomputable def e149x193 : Entry :=
  ⟨((-264,-2205,-252),(-1827,360,-1236),(-1260,-60,1845)),0,2,120⟩
/-- Rotation entry 194 in the panel certificates modulo 149. -/
noncomputable def e149x194 : Entry := ⟨((675,-360,2100),(-2124,60,693),(-168,-2205,-324)),0,2,131⟩
/-- Rotation entry 195 in the panel certificates modulo 149. -/
noncomputable def e149x195 : Entry := ⟨((1260,459,1788),(-1680,-612,1341),(765,-2100,0)),0,6,12⟩
/-- Rotation entry 196 in the panel certificates modulo 149. -/
noncomputable def e149x196 : Entry :=
  ⟨((-195,-1404,-1728),(540,1653,-1404),(-2160,540,-195)),0,6,29⟩
/-- Rotation entry 197 in the panel certificates modulo 149. -/
noncomputable def e149x197 : Entry := ⟨((1260,-1845,60),(1680,1116,-963),(765,588,2016)),0,6,82⟩
/-- Rotation entry 198 in the panel certificates modulo 149. -/
noncomputable def e149x198 : Entry :=
  ⟨((-675,-972,1896),(-1800,-804,-1053),(1140,-1845,-540)),0,6,90⟩
/-- Rotation entry 199 in the panel certificates modulo 149. -/
noncomputable def e149x199 : Entry := ⟨((2160,-36,573),(540,885,-1980),(-195,2052,864)),0,6,109⟩
/-- Rotation entry 200 in the panel certificates modulo 149. -/
noncomputable def e149x200 : Entry :=
  ⟨((1155,-1908,144),(1440,756,-1533),(-1260,-885,-1620)),0,6,110⟩
/-- Rotation entry 201 in the panel certificates modulo 149. -/
noncomputable def e149x201 : Entry :=
  ⟨((1035,-1620,-1140),(-1620,48,-1539),(1140,1539,-1152)),0,6,118⟩
/-- Rotation entry 202 in the panel certificates modulo 149. -/
noncomputable def e149x202 : Entry := ⟨((885,-1980,540),(-1980,-669,792),(-540,-792,-2019)),0,6,120⟩
/-- Rotation entry 203 in the panel certificates modulo 149. -/
noncomputable def e149x203 : Entry :=
  ⟨((1620,477,1464),(-1035,-1236,1548),(1140,-1800,-675)),0,6,131⟩
/-- Rotation entry 204 in the panel certificates modulo 149. -/
noncomputable def e149x204 : Entry := ⟨((360,-675,2100),(-2205,-168,324),(-60,2124,693)),0,6,144⟩
/-- Rotation entry 205 in the panel certificates modulo 149. -/
noncomputable def e149x205 : Entry := ⟨((137,-1834,1270),(650,1250,1735),(-2134,263,610)),2,1,118⟩
/-- Rotation entry 206 in the panel certificates modulo 149. -/
noncomputable def e149x206 : Entry := ⟨((910,-215,2030),(-754,2030,553),(-1897,-910,754)),2,2,82⟩
/-- Rotation entry 207 in the panel certificates modulo 149. -/
noncomputable def e149x207 : Entry := ⟨((-360,60,2205),(720,2115,60),(2085,-720,360)),0,0,7⟩
/-- Rotation entry 208 in the panel certificates modulo 149. -/
noncomputable def e149x208 : Entry := ⟨((195,540,2160),(-2160,-480,315),(540,-2115,480)),0,0,15⟩
/-- Rotation entry 209 in the panel certificates modulo 149. -/
noncomputable def e149x209 : Entry := ⟨((540,-480,2115),(-2160,-315,480),(-195,2160,540)),0,0,20⟩
/-- Rotation entry 210 in the panel certificates modulo 149. -/
noncomputable def e149x210 : Entry := ⟨((-315,480,2160),(-2160,-540,-195),(480,-2115,540)),0,0,27⟩
/-- Rotation entry 211 in the panel certificates modulo 149. -/
noncomputable def e149x211 : Entry := ⟨((-1980,-1035,60),(540,-1140,-1845),(885,-1620,1260)),0,0,85⟩
/-- Rotation entry 212 in the panel certificates modulo 149. -/
noncomputable def e149x212 : Entry := ⟨((1035,60,1980),(-1140,1845,540),(-1620,-1260,885)),0,0,90⟩
/-- Rotation entry 213 in the panel certificates modulo 149. -/
noncomputable def e149x213 : Entry :=
  ⟨((1845,-1140,-540),(-1260,-1620,-885),(-60,-1035,1980)),0,0,97⟩
/-- Rotation entry 214 in the panel certificates modulo 149. -/
noncomputable def e149x214 : Entry := ⟨((540,-885,1980),(1845,1260,60),(-1140,1620,1035)),0,0,104⟩
/-- Rotation entry 215 in the panel certificates modulo 149. -/
noncomputable def e149x215 : Entry := ⟨((-1035,-60,1980),(1620,1260,885),(1140,-1845,540)),0,0,116⟩
/-- Rotation entry 216 in the panel certificates modulo 149. -/
noncomputable def e149x216 : Entry := ⟨((1260,-60,1845),(885,1980,-540),(-1620,1035,1140)),0,0,125⟩
/-- Rotation entry 217 in the panel certificates modulo 149. -/
noncomputable def e149x217 : Entry := ⟨((-675,-1140,1800),(-2100,675,-360),(360,1800,1275)),0,0,128⟩
/-- Rotation entry 218 in the panel certificates modulo 149. -/
noncomputable def e149x218 : Entry :=
  ⟨((1800,-1140,-675),(-1275,-1800,-360),(360,-675,2100)),0,0,144⟩
/-- Rotation entry 219 in the panel certificates modulo 149. -/
noncomputable def e149x219 : Entry :=
  ⟨((675,-1800,1140),(-360,-1275,-1800),(-2100,-360,675)),0,0,149⟩
/-- Rotation entry 220 in the panel certificates modulo 149. -/
noncomputable def e149x220 : Entry := ⟨((1870,1210,185),(-790,935,1870),(935,-1630,1210)),2,0,6⟩
/-- Rotation entry 221 in the panel certificates modulo 149. -/
noncomputable def e149x221 : Entry := ⟨((1990,70,-1015),(1015,-290,1970),(-70,-2215,-290)),2,0,93⟩
/-- Rotation entry 222 in the panel certificates modulo 149. -/
noncomputable def e149x222 : Entry := ⟨((-850,-1975,610),(-265,-550,-2150),(-2050,890,25)),2,0,101⟩
/-- Rotation entry 223 in the panel certificates modulo 149. -/
noncomputable def e149x223 : Entry := ⟨((1701,168,-1440),(-1368,-549,-1680),(480,-2160,315)),0,1,66⟩
/-- Rotation entry 224 in the panel certificates modulo 149. -/
noncomputable def e149x224 : Entry := ⟨((-99,-2232,-60),(-1980,60,1035),(-1032,99,-1980)),0,1,81⟩
/-- Rotation entry 225 in the panel certificates modulo 149. -/
noncomputable def e149x225 : Entry :=
  ⟨((1620,1035,1140),(477,1236,-1800),(1464,-1548,-675)),0,1,120⟩
/-- Rotation entry 226 in the panel certificates modulo 149. -/
noncomputable def e149x226 : Entry := ⟨((-480,315,2160),(1701,1440,168),(1368,-1680,549)),0,2,58⟩
/-- Rotation entry 227 in the panel certificates modulo 149. -/
noncomputable def e149x227 : Entry := ⟨((-837,-480,-2016),(2016,315,-912),(480,-2160,315)),0,2,66⟩
/-- Rotation entry 228 in the panel certificates modulo 149. -/
noncomputable def e149x228 : Entry := ⟨((-384,-2115,-612),(-963,720,-1884),(-1980,60,1035)),0,2,81⟩
/-- Rotation entry 229 in the panel certificates modulo 149. -/
noncomputable def e149x229 : Entry := ⟨((1620,1140,1035),(-1464,675,1548),(477,-1800,1236)),0,2,82⟩
/-- Rotation entry 230 in the panel certificates modulo 149. -/
noncomputable def e149x230 : Entry :=
  ⟨((1845,-540,-1140),(-708,-2115,-144),(1044,-480,1917)),0,2,110⟩
/-- Rotation entry 231 in the panel certificates modulo 149. -/
noncomputable def e149x231 : Entry := ⟨((2160,-540,195),(540,1653,-1404),(195,1404,1728)),0,6,29⟩
/-- Rotation entry 232 in the panel certificates modulo 149. -/
noncomputable def e149x232 : Entry := ⟨((-720,-1539,1452),(-2115,480,-540),(60,-1548,-1611)),0,6,58⟩
/-- Rotation entry 233 in the panel certificates modulo 149. -/
noncomputable def e149x233 : Entry := ⟨((60,-1611,1548),(-720,1452,1539),(-2115,-540,-480)),0,6,66⟩
/-- Rotation entry 234 in the panel certificates modulo 149. -/
noncomputable def e149x234 : Entry := ⟨((-1260,-1059,1512),(885,1260,1620),(1620,-1512,291)),0,6,81⟩
/-- Rotation entry 235 in the panel certificates modulo 149. -/
noncomputable def e149x235 : Entry := ⟨((-329,-422,-2170),(1930,1015,-490),(1078,-1946,215)),2,1,58⟩
/-- Rotation entry 236 in the panel certificates modulo 149. -/
noncomputable def e149x236 : Entry := ⟨((1490,745,1490),(1490,-1490,-745),(-745,-1490,1490)),3,0,0⟩
/-- Rotation entry 237 in the panel certificates modulo 149. -/
noncomputable def e149x237 : Entry := ⟨((0,0,2235),(-1788,1341,0),(1341,1788,0)),0,1,0⟩
/-- Rotation entry 238 in the panel certificates modulo 149. -/
noncomputable def e149x238 : Entry :=
  ⟨((-298,-2086,745),(1490,-745,-1490),(-1639,-298,-1490)),2,4,0⟩
/-- Rotation entry 239 in the panel certificates modulo 149. -/
noncomputable def e149x239 : Entry := ⟨((-2085,-720,-360),(360,60,-2205),(720,-2115,60)),0,0,1⟩
/-- Rotation entry 240 in the panel certificates modulo 149. -/
noncomputable def e149x240 : Entry := ⟨((720,-60,2115),(-2085,360,720),(360,2205,-60)),0,0,6⟩
/-- Rotation entry 241 in the panel certificates modulo 149. -/
noncomputable def e149x241 : Entry := ⟨((0,0,2235),(-765,2100,0),(2100,765,0)),0,0,12⟩
/-- Rotation entry 242 in the panel certificates modulo 149. -/
noncomputable def e149x242 : Entry := ⟨((-195,-540,2160),(-2160,-480,-315),(-540,2115,480)),0,0,16⟩
/-- Rotation entry 243 in the panel certificates modulo 149. -/
noncomputable def e149x243 : Entry := ⟨((-195,540,2160),(2160,-480,315),(-540,-2115,480)),0,0,18⟩
/-- Rotation entry 244 in the panel certificates modulo 149. -/
noncomputable def e149x244 : Entry := ⟨((315,480,2160),(2160,-540,-195),(-480,-2115,540)),0,0,30⟩
/-- Rotation entry 245 in the panel certificates modulo 149. -/
noncomputable def e149x245 : Entry :=
  ⟨((-1440,315,1680),(-1260,-1680,-765),(1155,-1440,1260)),0,0,46⟩
/-- Rotation entry 246 in the panel certificates modulo 149. -/
noncomputable def e149x246 : Entry := ⟨((1155,-1260,1440),(1260,-765,-1680),(1440,1680,315)),0,0,48⟩
/-- Rotation entry 247 in the panel certificates modulo 149. -/
noncomputable def e149x247 : Entry :=
  ⟨((-1155,-1260,1440),(-1260,-765,-1680),(-1440,1680,315)),0,0,49⟩
/-- Rotation entry 248 in the panel certificates modulo 149. -/
noncomputable def e149x248 : Entry :=
  ⟨((-1260,-765,1680),(-1440,1680,-315),(1155,1260,1440)),0,0,50⟩
/-- Rotation entry 249 in the panel certificates modulo 149. -/
noncomputable def e149x249 : Entry :=
  ⟨((1440,315,1680),(1260,-1680,-765),(-1155,-1440,1260)),0,0,51⟩
/-- Rotation entry 250 in the panel certificates modulo 149. -/
noncomputable def e149x250 : Entry := ⟨((60,360,2205),(720,2085,-360),(2115,-720,60)),0,0,54⟩
/-- Rotation entry 251 in the panel certificates modulo 149. -/
noncomputable def e149x251 : Entry := ⟨((-60,-2205,-360),(2115,60,-720),(-720,360,-2085)),0,0,61⟩
/-- Rotation entry 252 in the panel certificates modulo 149. -/
noncomputable def e149x252 : Entry := ⟨((-2115,-540,480),(-540,195,-2160),(480,-2160,-315)),0,0,65⟩
/-- Rotation entry 253 in the panel certificates modulo 149. -/
noncomputable def e149x253 : Entry := ⟨((-60,-720,2115),(-2205,360,60),(-360,-2085,-720)),0,0,69⟩
/-- Rotation entry 254 in the panel certificates modulo 149. -/
noncomputable def e149x254 : Entry := ⟨((-360,-720,2085),(-2205,60,-360),(-60,2115,720)),0,0,72⟩
/-- Rotation entry 255 in the panel certificates modulo 149. -/
noncomputable def e149x255 : Entry := ⟨((2235,0,0),(0,-2100,-765),(0,-765,2100)),0,0,78⟩
/-- Rotation entry 256 in the panel certificates modulo 149. -/
noncomputable def e149x256 : Entry := ⟨((1980,885,-540),(60,-1260,-1845),(1035,-1620,1140)),0,0,88⟩
/-- Rotation entry 257 in the panel certificates modulo 149. -/
noncomputable def e149x257 : Entry := ⟨((-1035,60,1980),(1140,1845,540),(1620,-1260,885)),0,0,91⟩
/-- Rotation entry 258 in the panel certificates modulo 149. -/
noncomputable def e149x258 : Entry := ⟨((540,885,1980),(-1140,-1620,1035),(1845,-1260,60)),0,0,95⟩
/-- Rotation entry 259 in the panel certificates modulo 149. -/
noncomputable def e149x259 : Entry := ⟨((-540,-1980,885),(1140,-1035,-1620),(1845,60,1260)),0,0,98⟩
/-- Rotation entry 260 in the panel certificates modulo 149. -/
noncomputable def e149x260 : Entry :=
  ⟨((-1845,-540,1140),(-1260,885,-1620),(-60,-1980,-1035)),0,0,101⟩
/-- Rotation entry 261 in the panel certificates modulo 149. -/
noncomputable def e149x261 : Entry := ⟨((1260,-1620,885),(1845,1140,-540),(60,-1035,-1980)),0,0,106⟩
/-- Rotation entry 262 in the panel certificates modulo 149. -/
noncomputable def e149x262 : Entry := ⟨((-540,-885,1980),(-1845,1260,60),(1140,1620,1035)),0,0,109⟩
/-- Rotation entry 263 in the panel certificates modulo 149. -/
noncomputable def e149x263 : Entry :=
  ⟨((-1980,-1035,-60),(-885,1620,1260),(540,-1140,1845)),0,0,119⟩
/-- Rotation entry 264 in the panel certificates modulo 149. -/
noncomputable def e149x264 : Entry :=
  ⟨((-675,-2100,-360),(1800,-360,-1275),(-1140,675,-1800)),0,0,127⟩
/-- Rotation entry 265 in the panel certificates modulo 149. -/
noncomputable def e149x265 : Entry := ⟨((1275,360,1800),(360,2100,-675),(-1800,675,1140)),0,0,142⟩
/-- Rotation entry 266 in the panel certificates modulo 149. -/
noncomputable def e149x266 : Entry :=
  ⟨((-1275,-1800,360),(360,-675,-2100),(-1800,1140,-675)),0,0,146⟩
/-- Rotation entry 267 in the panel certificates modulo 149. -/
noncomputable def e149x267 : Entry :=
  ⟨((190,-1490,1655),(-1145,-1490,-1210),(-1910,745,890)),2,0,11⟩
/-- Rotation entry 268 in the panel certificates modulo 149. -/
noncomputable def e149x268 : Entry := ⟨((1975,-890,-550),(-610,-25,-2150),(-850,-2050,265)),2,0,34⟩
/-- Rotation entry 269 in the panel certificates modulo 149. -/
noncomputable def e149x269 : Entry :=
  ⟨((265,-1730,-1390),(-1130,-1310,1415),(1910,-535,1030)),2,0,59⟩
/-- Rotation entry 270 in the panel certificates modulo 149. -/
noncomputable def e149x270 : Entry :=
  ⟨((1385,-1390,-1070),(-1270,-1735,610),(1210,-230,1865)),2,0,66⟩
/-- Rotation entry 271 in the panel certificates modulo 149. -/
noncomputable def e149x271 : Entry := ⟨((-1730,-1415,-10),(-1385,1690,470),(290,-370,2185)),2,0,81⟩
/-- Rotation entry 272 in the panel certificates modulo 149. -/
noncomputable def e149x272 : Entry := ⟨((1015,-290,1970),(1990,70,-1015),(70,2215,290)),2,0,93⟩
/-- Rotation entry 273 in the panel certificates modulo 149. -/
noncomputable def e149x273 : Entry :=
  ⟨((-1625,-890,1250),(-1390,1625,-650),(-650,-1250,-1735)),2,0,118⟩
/-- Rotation entry 274 in the panel certificates modulo 149. -/
noncomputable def e149x274 : Entry :=
  ⟨((1385,-1270,1210),(1070,-610,-1865),(-1390,-1735,-230)),2,0,147⟩
/-- Rotation entry 275 in the panel certificates modulo 149. -/
noncomputable def e149x275 : Entry :=
  ⟨((-144,-1800,-1317),(-792,1275,-1656),(-2085,-360,720)),0,2,4⟩
/-- Rotation entry 276 in the panel certificates modulo 149. -/
noncomputable def e149x276 : Entry := ⟨((912,-315,2016),(-315,2160,480),(-2016,-480,837)),0,2,21⟩
/-- Rotation entry 277 in the panel certificates modulo 149. -/
noncomputable def e149x277 : Entry :=
  ⟨((1044,-1845,-708),(-480,540,-2115),(-1917,-1140,144)),0,2,36⟩
/-- Rotation entry 278 in the panel certificates modulo 149. -/
noncomputable def e149x278 : Entry :=
  ⟨((-291,-1620,1512),(-1512,1260,1059),(-1620,-885,-1260)),0,2,87⟩
/-- Rotation entry 279 in the panel certificates modulo 149. -/
noncomputable def e149x279 : Entry := ⟨((-675,-168,2124),(2100,324,693),(360,-2205,-60)),0,6,4⟩
/-- Rotation entry 280 in the panel certificates modulo 149. -/
noncomputable def e149x280 : Entry := ⟨((-675,-1896,-972),(1140,540,-1845),(1800,-1053,804)),0,6,87⟩
/-- Rotation entry 281 in the panel certificates modulo 149. -/
noncomputable def e149x281 : Entry :=
  ⟨((1275,1224,1368),(1800,-507,-1224),(360,-1800,1275)),0,6,150⟩
/-- Rotation entry 282 in the panel certificates modulo 149. -/
noncomputable def e149x282 : Entry := ⟨((1735,-1382,-274),(-230,151,-2218),(1390,1750,-25)),2,6,21⟩
/-- Rotation entry 283 in the panel certificates modulo 149. -/
noncomputable def e149x283 : Entry := ⟨((-1490,745,1490),(-1490,-1490,-745),(745,-1490,1490)),2,0,0⟩
/-- Rotation entry 284 in the panel certificates modulo 149. -/
noncomputable def e149x284 : Entry := ⟨((2115,60,-720),(-60,-2205,-360),(720,-360,2085)),0,0,61⟩
/-- Rotation entry 285 in the panel certificates modulo 149. -/
noncomputable def e149x285 : Entry := ⟨((-1452,-1611,540),(-1539,1548,480),(-720,-60,-2115)),0,1,4⟩
/-- Rotation entry 286 in the panel certificates modulo 149. -/
noncomputable def e149x286 : Entry := ⟨((1548,-1611,-60),(480,540,-2115),(-1539,-1452,-720)),0,1,21⟩
/-- Rotation entry 287 in the panel certificates modulo 149. -/
noncomputable def e149x287 : Entry := ⟨((-573,-864,-1980),(2160,-195,-540),(36,-2052,885)),0,1,36⟩
/-- Rotation entry 288 in the panel certificates modulo 149. -/
noncomputable def e149x288 : Entry :=
  ⟨((2115,-480,540),(-144,-1917,-1140),(-708,-1044,1845)),0,1,58⟩
/-- Rotation entry 289 in the panel certificates modulo 149. -/
noncomputable def e149x289 : Entry :=
  ⟨((1533,-756,-1440),(-1620,-885,-1260),(144,-1908,1155)),0,1,87⟩
/-- Rotation entry 290 in the panel certificates modulo 149. -/
noncomputable def e149x290 : Entry :=
  ⟨((-1548,-1464,675),(-1236,477,-1800),(-1035,1620,1140)),0,1,118⟩
/-- Rotation entry 291 in the panel certificates modulo 149. -/
noncomputable def e149x291 : Entry := ⟨((1701,1440,168),(-480,315,2160),(1368,-1680,549)),0,2,58⟩
/-- Rotation entry 292 in the panel certificates modulo 149. -/
noncomputable def e149x292 : Entry := ⟨((2160,195,540),(-540,1404,1653),(195,1728,-1404)),0,6,21⟩
/-- Rotation entry 293 in the panel certificates modulo 149. -/
noncomputable def e149x293 : Entry := ⟨((-708,-1044,1845),(144,1917,1140),(-2115,480,-540)),0,1,58⟩
/-- Rotation entry 294 in the panel certificates modulo 149. -/
noncomputable def e149x294 : Entry := ⟨((675,168,-2124),(2100,324,693),(360,-2205,-60)),0,6,4⟩
/-- Rotation entry 295 in the panel certificates modulo 149. -/
noncomputable def e149x295 : Entry := ⟨((765,-2100,0),(1260,459,1788),(1680,612,-1341)),0,6,12⟩
/-- Rotation entry 296 in the panel certificates modulo 149. -/
noncomputable def e149x296 : Entry := ⟨((2160,-195,-540),(540,1404,1653),(-195,1728,-1404)),0,6,36⟩
/-- Rotation entry 297 in the panel certificates modulo 149. -/
noncomputable def e149x297 : Entry := ⟨((540,885,1980),(1140,1620,-1035),(1845,-1260,60)),0,0,95⟩
/-- Rotation entry 298 in the panel certificates modulo 149. -/
noncomputable def e149x298 : Entry := ⟨((-117,-756,2100),(-2100,-675,-360),(-756,1992,675)),0,1,150⟩
/-- Rotation entry 299 in the panel certificates modulo 149. -/
noncomputable def e149x299 : Entry := ⟨((1260,765,1680),(-1788,0,1341),(459,-2100,612)),0,2,49⟩
/-- Rotation entry 300 in the panel certificates modulo 149. -/
noncomputable def e149x300 : Entry :=
  ⟨((-1260,-765,-1680),(1845,-588,-1116),(-60,-2016,963)),0,6,49⟩
/-- Rotation entry 301 in the panel certificates modulo 149. -/
noncomputable def e149x301 : Entry := ⟨((-1140,-1620,1035),(540,885,1980),(-1845,1260,-60)),0,0,95⟩
/-- Rotation entry 302 in the panel certificates modulo 149. -/
noncomputable def e149x302 : Entry := ⟨((1845,60,1260),(1116,963,-1680),(-588,2016,765)),0,1,98⟩
/-- Rotation entry 303 in the panel certificates modulo 149. -/
noncomputable def e149x303 : Entry :=
  ⟨((252,-2205,-264),(-1845,-60,-1260),(-1236,-360,1827)),0,2,98⟩
/-- Rotation entry 304 in the panel certificates modulo 149. -/
noncomputable def e149x304 : Entry := ⟨((1827,264,1260),(-360,2205,60),(-1236,-252,1845)),0,4,4⟩
/-- Rotation entry 305 in the panel certificates modulo 149. -/
noncomputable def e149x305 : Entry := ⟨((1872,-1221,0),(0,0,-2235),(1221,1872,0)),0,4,12⟩
/-- Rotation entry 306 in the panel certificates modulo 149. -/
noncomputable def e149x306 : Entry := ⟨((573,-864,-1980),(-2160,-195,-540),(-36,-2052,885)),0,4,21⟩
/-- Rotation entry 307 in the panel certificates modulo 149. -/
noncomputable def e149x307 : Entry := ⟨((-315,-480,2160),(-2016,-837,-480),(912,-2016,-315)),0,4,29⟩
/-- Rotation entry 308 in the panel certificates modulo 149. -/
noncomputable def e149x308 : Entry := ⟨((1539,-1452,-720),(1548,1611,60),(-480,540,-2115)),0,4,36⟩
/-- Rotation entry 309 in the panel certificates modulo 149. -/
noncomputable def e149x309 : Entry :=
  ⟨((396,-1803,-1260),(-1872,396,-1155),(1155,1260,-1440)),0,4,49⟩
/-- Rotation entry 310 in the panel certificates modulo 149. -/
noncomputable def e149x310 : Entry := ⟨((837,-2016,480),(2016,912,315),(480,-315,-2160)),0,4,58⟩
/-- Rotation entry 311 in the panel certificates modulo 149. -/
noncomputable def e149x311 : Entry :=
  ⟨((1539,-1152,-1140),(-48,1539,-1620),(-1620,-1140,-1035)),0,4,82⟩
/-- Rotation entry 312 in the panel certificates modulo 149. -/
noncomputable def e149x312 : Entry := ⟨((885,-1980,540),(-36,573,2160),(2052,864,-195)),0,4,120⟩
/-- Rotation entry 313 in the panel certificates modulo 149. -/
noncomputable def e149x313 : Entry := ⟨((1317,-1656,720),(-144,792,2085),(1800,1275,-360)),0,4,131⟩
/-- Rotation entry 314 in the panel certificates modulo 149. -/
noncomputable def e149x314 : Entry := ⟨((693,-2124,-60),(324,168,-2205),(2100,675,360)),0,4,150⟩
/-- Rotation entry 315 in the panel certificates modulo 149. -/
noncomputable def e149x315 : Entry :=
  ⟨((675,-1548,1464),(-1140,1035,1620),(-1800,-1236,-477)),0,6,98⟩
/-- Rotation entry 316 in the panel certificates modulo 149. -/
noncomputable def e149x316 : Entry :=
  ⟨((-215,-2030,-910),(-1694,742,-1255),(-1442,-569,1610)),2,4,98⟩
/-- Rotation entry 317 in the panel certificates modulo 149. -/
noncomputable def e149x317 : Entry :=
  ⟨((-1800,-1275,360),(-507,1224,1800),(1224,-1368,1275)),0,1,131⟩
/-- Rotation entry 318 in the panel certificates modulo 149. -/
noncomputable def e149x318 : Entry := ⟨((407,-1474,1630),(-974,-1607,-1210),(-1970,490,935)),2,1,82⟩
/-- Rotation entry 319 in the panel certificates modulo 149. -/
noncomputable def e149x319 : Entry := ⟨((720,-60,2115),(360,2205,-60),(-2085,360,720)),0,0,6⟩
/-- Rotation entry 320 in the panel certificates modulo 149. -/
noncomputable def e149x320 : Entry := ⟨((0,-2100,765),(0,-765,-2100),(-2235,0,0)),0,0,77⟩
/-- Rotation entry 321 in the panel certificates modulo 149. -/
noncomputable def e149x321 : Entry :=
  ⟨((-540,-1980,-885),(1845,60,-1260),(-1140,1035,-1620)),0,0,108⟩
/-- Rotation entry 322 in the panel certificates modulo 149. -/
noncomputable def e149x322 : Entry := ⟨((-10,-535,2170),(-935,-1970,-490),(2030,-910,-215)),2,0,88⟩
/-- Rotation entry 323 in the panel certificates modulo 149. -/
noncomputable def e149x323 : Entry := ⟨((-1611,-1548,60),(-540,480,-2115),(-1452,1539,720)),0,1,20⟩
/-- Rotation entry 324 in the panel certificates modulo 149. -/
noncomputable def e149x324 : Entry := ⟨((-459,-612,2100),(1260,1680,765),(-1788,1341,0)),0,1,46⟩
/-- Rotation entry 325 in the panel certificates modulo 149. -/
noncomputable def e149x325 : Entry := ⟨((-168,-549,2160),(1701,1368,480),(-1440,1680,315)),0,1,49⟩
/-- Rotation entry 326 in the panel certificates modulo 149. -/
noncomputable def e149x326 : Entry := ⟨((588,-2016,-765),(1116,963,-1680),(-1845,-60,-1260)),0,1,98⟩
/-- Rotation entry 327 in the panel certificates modulo 149. -/
noncomputable def e149x327 : Entry := ⟨((1728,-195,1404),(1404,540,-1653),(-195,2160,540)),0,2,20⟩
/-- Rotation entry 328 in the panel certificates modulo 149. -/
noncomputable def e149x328 : Entry :=
  ⟨((-972,-1845,804),(-1896,540,-1053),(-675,1140,1800)),0,2,150⟩
/-- Rotation entry 329 in the panel certificates modulo 149. -/
noncomputable def e149x329 : Entry := ⟨((195,-2160,-540),(864,573,-1980),(2052,-36,885)),0,4,20⟩
/-- Rotation entry 330 in the panel certificates modulo 149. -/
noncomputable def e149x330 : Entry :=
  ⟨((-144,-1533,-1620),(-1908,-756,885),(1155,-1440,1260)),0,4,46⟩
/-- Rotation entry 331 in the panel certificates modulo 149. -/
noncomputable def e149x331 : Entry := ⟨((1653,-1404,540),(-540,195,2160),(1404,1728,195)),0,4,66⟩
/-- Rotation entry 332 in the panel certificates modulo 149. -/
noncomputable def e149x332 : Entry :=
  ⟨((1845,-1044,-708),(-1140,-1917,-144),(540,-480,2115)),0,6,20⟩
/-- Rotation entry 333 in the panel certificates modulo 149. -/
noncomputable def e149x333 : Entry := ⟨((1680,-144,1467),(315,2208,-144),(1440,-315,-1680)),0,6,46⟩
/-- Rotation entry 334 in the panel certificates modulo 149. -/
noncomputable def e149x334 : Entry := ⟨((1639,-1490,-298),(-230,190,-2215),(-1502,-1655,14)),2,2,46⟩
/-- Rotation entry 335 in the panel certificates modulo 149. -/
noncomputable def e149x335 : Entry := ⟨((360,60,2205),(-720,2115,60),(-2085,-720,360)),0,0,2⟩
/-- Rotation entry 336 in the panel certificates modulo 149. -/
noncomputable def e149x336 : Entry :=
  ⟨((540,-1845,1140),(1980,-60,-1035),(-885,-1260,-1620)),0,0,81⟩
/-- Rotation entry 337 in the panel certificates modulo 149. -/
noncomputable def e149x337 : Entry :=
  ⟨((-540,-1845,1140),(-1980,-60,-1035),(885,-1260,-1620)),0,0,84⟩
/-- Rotation entry 338 in the panel certificates modulo 149. -/
noncomputable def e149x338 : Entry :=
  ⟨((-1845,-1140,-540),(1260,-1620,-885),(60,-1035,1980)),0,0,100⟩
/-- Rotation entry 339 in the panel certificates modulo 149. -/
noncomputable def e149x339 : Entry := ⟨((60,-1845,-1260),(1035,1140,-1620),(1980,-540,885)),0,0,114⟩
/-- Rotation entry 340 in the panel certificates modulo 149. -/
noncomputable def e149x340 : Entry :=
  ⟨((-1015,-1930,490),(-1810,665,-1130),(830,-910,-1865)),2,0,28⟩
/-- Rotation entry 341 in the panel certificates modulo 149. -/
noncomputable def e149x341 : Entry :=
  ⟨((-25,-1390,1750),(-1550,-1250,-1015),(-1610,1225,950)),2,0,63⟩
/-- Rotation entry 342 in the panel certificates modulo 149. -/
noncomputable def e149x342 : Entry := ⟨((-1495,-910,1390),(410,1610,1495),(1610,-1255,910)),2,0,103⟩
/-- Rotation entry 343 in the panel certificates modulo 149. -/
noncomputable def e149x343 : Entry :=
  ⟨((1810,-1310,-55),(-505,-610,-2090),(-1210,-1705,790)),2,0,108⟩
/-- Rotation entry 344 in the panel certificates modulo 149. -/
noncomputable def e149x344 : Entry := ⟨((-669,-1980,-792),(792,540,-2019),(-1980,885,-540)),0,2,93⟩
/-- Rotation entry 345 in the panel certificates modulo 149. -/
noncomputable def e149x345 : Entry :=
  ⟨((1800,-360,1275),(-507,1800,1224),(-1224,-1275,1368)),0,2,138⟩
/-- Rotation entry 346 in the panel certificates modulo 149. -/
noncomputable def e149x346 : Entry := ⟨((-2205,-264,252),(60,1260,1845),(360,-1827,1236)),0,6,93⟩
/-- Rotation entry 347 in the panel certificates modulo 149. -/
noncomputable def e149x347 : Entry := ⟨((540,-1896,1053),(1845,972,804),(1140,-675,-1800)),0,6,138⟩
/-- Rotation entry 348 in the panel certificates modulo 149. -/
noncomputable def e149x348 : Entry := ⟨((1870,1210,185),(790,-935,-1870),(935,-1630,1210)),2,0,6⟩
/-- Rotation entry 349 in the panel certificates modulo 149. -/
noncomputable def e149x349 : Entry :=
  ⟨((-315,-1680,-1440),(1680,765,-1260),(-1440,1260,-1155)),0,0,34⟩
/-- Rotation entry 350 in the panel certificates modulo 149. -/
noncomputable def e149x350 : Entry := ⟨((0,-2100,-765),(2235,0,0),(0,765,-2100)),0,0,78⟩
/-- Rotation entry 351 in the panel certificates modulo 149. -/
noncomputable def e149x351 : Entry := ⟨((195,-2160,540),(2160,315,480),(-540,480,2115)),0,0,19⟩
/-- Rotation entry 352 in the panel certificates modulo 149. -/
noncomputable def e149x352 : Entry :=
  ⟨((-2100,-675,-360),(-117,-756,2100),(756,-1992,-675)),0,1,150⟩
/-- Rotation entry 353 in the panel certificates modulo 149. -/
noncomputable def e149x353 : Entry := ⟨((360,-1800,1275),(1275,1224,1368),(-1800,507,1224)),0,6,150⟩
/-- Rotation entry 354 in the panel certificates modulo 149. -/
noncomputable def e149x354 : Entry := ⟨((0,0,2235),(1788,1341,0),(-1341,1788,0)),0,4,0⟩
/-- Rotation entry 355 in the panel certificates modulo 149. -/
noncomputable def e149x355 : Entry := ⟨((-1639,-1490,298),(-298,745,2086),(1490,-1490,745)),4,2,0⟩
/-- Rotation entry 356 in the panel certificates modulo 149. -/
noncomputable def e149x356 : Entry := ⟨((0,0,2235),(765,2100,0),(-2100,765,0)),0,0,9⟩
/-- Rotation entry 357 in the panel certificates modulo 149. -/
noncomputable def e149x357 : Entry := ⟨((195,-540,2160),(2160,-480,-315),(540,2115,480)),0,0,17⟩
/-- Rotation entry 358 in the panel certificates modulo 149. -/
noncomputable def e149x358 : Entry := ⟨((-2160,-195,540),(480,540,2115),(315,-2160,480)),0,0,22⟩
/-- Rotation entry 359 in the panel certificates modulo 149. -/
noncomputable def e149x359 : Entry := ⟨((2115,-720,-60),(-720,-2085,-360),(-60,-360,2205)),0,0,53⟩
/-- Rotation entry 360 in the panel certificates modulo 149. -/
noncomputable def e149x360 : Entry := ⟨((-60,360,2205),(-720,2085,-360),(-2115,-720,60)),0,0,67⟩
/-- Rotation entry 361 in the panel certificates modulo 149. -/
noncomputable def e149x361 : Entry := ⟨((360,-720,2085),(2205,60,-360),(60,2115,720)),0,0,73⟩
/-- Rotation entry 362 in the panel certificates modulo 149. -/
noncomputable def e149x362 : Entry :=
  ⟨((-60,-1260,1845),(-1035,-1620,-1140),(1980,-885,-540)),0,0,111⟩
/-- Rotation entry 363 in the panel certificates modulo 149. -/
noncomputable def e149x363 : Entry := ⟨((1870,-1210,185),(790,935,-1870),(-935,-1630,-1210)),4,0,4⟩
/-- Rotation entry 364 in the panel certificates modulo 149. -/
noncomputable def e149x364 : Entry :=
  ⟨((-1310,-1705,-610),(-55,790,-2090),(1810,-1210,-505)),4,0,23⟩
/-- Rotation entry 365 in the panel certificates modulo 149. -/
noncomputable def e149x365 : Entry :=
  ⟨((1250,-1550,1015),(-1225,-1610,-950),(1390,-25,-1750)),4,0,28⟩
/-- Rotation entry 366 in the panel certificates modulo 149. -/
noncomputable def e149x366 : Entry := ⟨((1070,-1385,1390),(1865,1210,-230),(-610,1270,1735)),4,0,29⟩
/-- Rotation entry 367 in the panel certificates modulo 149. -/
noncomputable def e149x367 : Entry :=
  ⟨((25,-1750,-1390),(-1550,-1015,1250),(1610,-950,1225)),4,0,55⟩
/-- Rotation entry 368 in the panel certificates modulo 149. -/
noncomputable def e149x368 : Entry := ⟨((1550,-1250,1015),(1610,1225,-950),(-25,1390,1750)),4,0,57⟩
/-- Rotation entry 369 in the panel certificates modulo 149. -/
noncomputable def e149x369 : Entry := ⟨((-910,-1865,-830),(-1930,490,1015),(665,-1130,1810)),4,0,66⟩
/-- Rotation entry 370 in the panel certificates modulo 149. -/
noncomputable def e149x370 : Entry := ⟨((1625,-650,1390),(1250,1735,-650),(890,-1250,-1625)),4,0,82⟩
/-- Rotation entry 371 in the panel certificates modulo 149. -/
noncomputable def e149x371 : Entry := ⟨((1705,-790,-1210),(610,2090,-505),(1310,55,1810)),4,0,88⟩
/-- Rotation entry 372 in the panel certificates modulo 149. -/
noncomputable def e149x372 : Entry :=
  ⟨((-1390,-1625,-650),(-650,1250,-1735),(1625,-890,-1250)),4,0,93⟩
/-- Rotation entry 373 in the panel certificates modulo 149. -/
noncomputable def e149x373 : Entry := ⟨((265,-550,2150),(2050,890,-25),(850,-1975,-610)),4,0,110⟩
/-- Rotation entry 374 in the panel certificates modulo 149. -/
noncomputable def e149x374 : Entry := ⟨((1990,-70,-1015),(1015,290,1970),(70,-2215,290)),4,0,118⟩
/-- Rotation entry 375 in the panel certificates modulo 149. -/
noncomputable def e149x375 : Entry :=
  ⟨((890,-1625,-1250),(1625,1390,-650),(1250,-650,1735)),4,0,120⟩
/-- Rotation entry 376 in the panel certificates modulo 149. -/
noncomputable def e149x376 : Entry := ⟨((535,-2170,-10),(-1970,-490,935),(910,215,2030)),4,0,121⟩
/-- Rotation entry 377 in the panel certificates modulo 149. -/
noncomputable def e149x377 : Entry :=
  ⟨((-665,-1930,-910),(-1130,-490,1865),(1810,-1015,830)),4,0,131⟩
/-- Rotation entry 378 in the panel certificates modulo 149. -/
noncomputable def e149x378 : Entry := ⟨((-1810,-830,1015),(665,910,1930),(1130,-1865,490)),4,0,138⟩
/-- Rotation entry 379 in the panel certificates modulo 149. -/
noncomputable def e149x379 : Entry := ⟨((-1680,-1341,-612),(765,0,-2100),(1260,-1788,459)),0,6,11⟩
/-- Rotation entry 380 in the panel certificates modulo 149. -/
noncomputable def e149x380 : Entry := ⟨((540,1404,1653),(2160,-195,-540),(195,-1728,1404)),0,6,36⟩
/-- Rotation entry 381 in the panel certificates modulo 149. -/
noncomputable def e149x381 : Entry := ⟨((480,-1548,1539),(540,1611,1452),(2115,-60,-720)),0,6,59⟩
/-- Rotation entry 382 in the panel certificates modulo 149. -/
noncomputable def e149x382 : Entry := ⟨((1035,-1884,612),(1980,963,-384),(60,720,2115)),0,6,70⟩
/-- Rotation entry 383 in the panel certificates modulo 149. -/
noncomputable def e149x383 : Entry :=
  ⟨((-1155,-1908,144),(-1440,756,-1533),(1260,-885,-1620)),0,6,103⟩
/-- Rotation entry 384 in the panel certificates modulo 149. -/
noncomputable def e149x384 : Entry := ⟨((-195,-864,2052),(540,1980,885),(-2160,573,36)),0,6,108⟩
/-- Rotation entry 385 in the panel certificates modulo 149. -/
noncomputable def e149x385 : Entry := ⟨((1035,-1236,1548),(-1620,477,1464),(1140,1800,675)),0,6,130⟩
/-- Rotation entry 386 in the panel certificates modulo 149. -/
noncomputable def e149x386 : Entry := ⟨((1140,675,1800),(540,1896,-1053),(1845,-972,-804)),0,6,135⟩
/-- Rotation entry 387 in the panel certificates modulo 149. -/
noncomputable def e149x387 : Entry := ⟨((675,756,1992),(2100,117,-756),(360,-2100,675)),0,6,143⟩
/-- Rotation entry 388 in the panel certificates modulo 149. -/
noncomputable def e149x388 : Entry :=
  ⟨((-360,-1800,1275),(-1275,1224,1368),(1800,507,1224)),0,6,147⟩
/-- Rotation entry 389 in the panel certificates modulo 149. -/
noncomputable def e149x389 : Entry :=
  ⟨((-1210,-281,1858),(-1490,1490,-745),(-1145,-1642,-994)),4,6,21⟩
/-- Rotation entry 390 in the panel certificates modulo 149. -/
noncomputable def e149x390 : Entry :=
  ⟨((-60,-1845,-1260),(-1035,1140,-1620),(-1980,-540,885)),0,0,115⟩
/-- Rotation entry 391 in the panel certificates modulo 149. -/
noncomputable def e149x391 : Entry := ⟨((-1260,-60,1845),(-885,1980,-540),(1620,1035,1140)),0,0,120⟩
/-- Rotation entry 392 in the panel certificates modulo 149. -/
noncomputable def e149x392 : Entry :=
  ⟨((-885,540,1980),(-1620,1140,-1035),(-1260,-1845,-60)),0,0,121⟩
/-- Rotation entry 393 in the panel certificates modulo 149. -/
noncomputable def e149x393 : Entry :=
  ⟨((-1910,-745,890),(-1145,1490,-1210),(-190,-1490,-1655)),4,0,11⟩
/-- Rotation entry 394 in the panel certificates modulo 149. -/
noncomputable def e149x394 : Entry := ⟨((-1730,-535,1310),(265,1910,1130),(1390,-1030,1415)),4,0,33⟩
/-- Rotation entry 395 in the panel certificates modulo 149. -/
noncomputable def e149x395 : Entry := ⟨((1970,535,910),(-490,2170,-215),(-935,-10,2030)),4,0,129⟩
/-- Rotation entry 396 in the panel certificates modulo 149. -/
noncomputable def e149x396 : Entry := ⟨((0,-2235,0),(1341,0,1788),(-1788,0,1341)),0,2,0⟩
/-- Rotation entry 397 in the panel certificates modulo 149. -/
noncomputable def e149x397 : Entry := ⟨((1639,-1490,298),(298,745,2086),(-1490,-1490,745)),1,3,0⟩
/-- Rotation entry 398 in the panel certificates modulo 149. -/
noncomputable def e149x398 : Entry := ⟨((-720,-60,2115),(2085,360,720),(-360,2205,-60)),0,0,3⟩
/-- Rotation entry 399 in the panel certificates modulo 149. -/
noncomputable def e149x399 : Entry := ⟨((-2085,-360,720),(-360,2205,60),(720,60,2115)),0,0,4⟩
/-- Rotation entry 400 in the panel certificates modulo 149. -/
noncomputable def e149x400 : Entry := ⟨((-2085,360,720),(720,-60,2115),(-360,-2205,60)),0,0,6⟩
/-- Rotation entry 401 in the panel certificates modulo 149. -/
noncomputable def e149x401 : Entry := ⟨((-720,-2115,60),(2085,-720,-360),(360,-60,2205)),0,0,8⟩
/-- Rotation entry 402 in the panel certificates modulo 149. -/
noncomputable def e149x402 : Entry := ⟨((0,-2235,0),(2100,0,765),(-765,0,2100)),0,0,11⟩
/-- Rotation entry 403 in the panel certificates modulo 149. -/
noncomputable def e149x403 : Entry := ⟨((-540,-480,2115),(2160,-315,480),(195,2160,540)),0,0,13⟩
/-- Rotation entry 404 in the panel certificates modulo 149. -/
noncomputable def e149x404 : Entry := ⟨((-195,-2160,540),(-540,-480,-2115),(2160,-315,-480)),0,0,14⟩
/-- Rotation entry 405 in the panel certificates modulo 149. -/
noncomputable def e149x405 : Entry := ⟨((-2160,-315,480),(540,-480,2115),(195,-2160,-540)),0,0,20⟩
/-- Rotation entry 406 in the panel certificates modulo 149. -/
noncomputable def e149x406 : Entry :=
  ⟨((-315,-1680,1440),(1440,-1260,-1155),(1680,765,1260)),0,0,33⟩
/-- Rotation entry 407 in the panel certificates modulo 149. -/
noncomputable def e149x407 : Entry := ⟨((2160,-195,540),(-480,540,2115),(-315,-2160,480)),0,0,35⟩
/-- Rotation entry 408 in the panel certificates modulo 149. -/
noncomputable def e149x408 : Entry :=
  ⟨((-1260,-1440,1155),(-765,1680,1260),(-1680,315,-1440)),0,0,37⟩
/-- Rotation entry 409 in the panel certificates modulo 149. -/
noncomputable def e149x409 : Entry :=
  ⟨((-1680,315,1440),(-765,1680,-1260),(-1260,-1440,-1155)),0,0,38⟩
/-- Rotation entry 410 in the panel certificates modulo 149. -/
noncomputable def e149x410 : Entry :=
  ⟨((1260,-1440,-1155),(1680,315,1440),(-765,-1680,1260)),0,0,43⟩
/-- Rotation entry 411 in the panel certificates modulo 149. -/
noncomputable def e149x411 : Entry :=
  ⟨((-1680,-315,1440),(765,1680,1260),(-1260,1440,-1155)),0,0,44⟩
/-- Rotation entry 412 in the panel certificates modulo 149. -/
noncomputable def e149x412 : Entry := ⟨((-720,-2085,-360),(2115,-720,-60),(60,360,-2205)),0,0,53⟩
/-- Rotation entry 413 in the panel certificates modulo 149. -/
noncomputable def e149x413 : Entry := ⟨((-2115,480,540),(-480,315,-2160),(-540,-2160,-195)),0,0,57⟩
/-- Rotation entry 414 in the panel certificates modulo 149. -/
noncomputable def e149x414 : Entry := ⟨((-540,-2160,195),(2115,-480,540),(-480,315,2160)),0,0,58⟩
/-- Rotation entry 415 in the panel certificates modulo 149. -/
noncomputable def e149x415 : Entry := ⟨((-2115,60,720),(-720,-360,-2085),(60,-2205,360)),0,0,59⟩
/-- Rotation entry 416 in the panel certificates modulo 149. -/
noncomputable def e149x416 : Entry := ⟨((-2115,-720,-60),(720,-2085,-360),(60,-360,2205)),0,0,68⟩
/-- Rotation entry 417 in the panel certificates modulo 149. -/
noncomputable def e149x417 : Entry := ⟨((-360,-2085,720),(2205,-360,60),(-60,-720,-2115)),0,0,70⟩
/-- Rotation entry 418 in the panel certificates modulo 149. -/
noncomputable def e149x418 : Entry := ⟨((60,-2115,720),(2205,-60,-360),(-360,-720,-2085)),0,0,71⟩
/-- Rotation entry 419 in the panel certificates modulo 149. -/
noncomputable def e149x419 : Entry := ⟨((-2205,-60,-360),(-360,720,2085),(-60,-2115,720)),0,0,74⟩
/-- Rotation entry 420 in the panel certificates modulo 149. -/
noncomputable def e149x420 : Entry := ⟨((-2235,0,0),(0,-2100,-765),(0,-765,2100)),0,0,78⟩
/-- Rotation entry 421 in the panel certificates modulo 149. -/
noncomputable def e149x421 : Entry :=
  ⟨((-1620,-1140,-1035),(-1260,1845,-60),(-885,-540,1980)),0,0,82⟩
/-- Rotation entry 422 in the panel certificates modulo 149. -/
noncomputable def e149x422 : Entry := ⟨((-60,-1845,1260),(1035,-1140,-1620),(1980,540,885)),0,0,89⟩
/-- Rotation entry 423 in the panel certificates modulo 149. -/
noncomputable def e149x423 : Entry := ⟨((60,-1845,1260),(1980,-540,-885),(1035,1140,1620)),0,0,92⟩
/-- Rotation entry 424 in the panel certificates modulo 149. -/
noncomputable def e149x424 : Entry := ⟨((540,-1980,885),(-1140,-1035,-1620),(-1845,60,1260)),0,0,99⟩
/-- Rotation entry 425 in the panel certificates modulo 149. -/
noncomputable def e149x425 : Entry := ⟨((-540,885,1980),(1140,-1620,1035),(-1845,-1260,60)),0,0,102⟩
/-- Rotation entry 426 in the panel certificates modulo 149. -/
noncomputable def e149x426 : Entry :=
  ⟨((-1845,-60,1260),(-1140,1035,-1620),(-540,-1980,-885)),0,0,108⟩
/-- Rotation entry 427 in the panel certificates modulo 149. -/
noncomputable def e149x427 : Entry :=
  ⟨((60,-1260,1845),(1035,-1620,-1140),(-1980,-885,-540)),0,0,118⟩
/-- Rotation entry 428 in the panel certificates modulo 149. -/
noncomputable def e149x428 : Entry :=
  ⟨((-1800,-1140,-675),(1275,-1800,-360),(-360,-675,2100)),0,0,141⟩
/-- Rotation entry 429 in the panel certificates modulo 149. -/
noncomputable def e149x429 : Entry := ⟨((-1275,360,1800),(-360,2100,-675),(1800,675,1140)),0,0,143⟩
/-- Rotation entry 430 in the panel certificates modulo 149. -/
noncomputable def e149x430 : Entry :=
  ⟨((-1275,-1800,-360),(1800,-1140,-675),(-360,675,-2100)),0,0,144⟩
/-- Rotation entry 431 in the panel certificates modulo 149. -/
noncomputable def e149x431 : Entry := ⟨((-1870,-1210,185),(-790,935,-1870),(935,-1630,-1210)),1,0,5⟩
/-- Rotation entry 432 in the panel certificates modulo 149. -/
noncomputable def e149x432 : Entry := ⟨((1910,-745,890),(1145,1490,-1210),(190,-1490,-1655)),1,0,10⟩
/-- Rotation entry 433 in the panel certificates modulo 149. -/
noncomputable def e149x433 : Entry :=
  ⟨((1730,-535,1310),(-265,1910,1130),(-1390,-1030,1415)),1,0,24⟩
/-- Rotation entry 434 in the panel certificates modulo 149. -/
noncomputable def e149x434 : Entry :=
  ⟨((-1070,-1385,1390),(-1865,1210,-230),(610,1270,1735)),1,0,28⟩
/-- Rotation entry 435 in the panel certificates modulo 149. -/
noncomputable def e149x435 : Entry :=
  ⟨((-1250,-1550,1015),(1225,-1610,-950),(-1390,-25,-1750)),1,0,29⟩
/-- Rotation entry 436 in the panel certificates modulo 149. -/
noncomputable def e149x436 : Entry := ⟨((1310,-1705,-610),(55,790,-2090),(-1810,-1210,-505)),1,0,34⟩
/-- Rotation entry 437 in the panel certificates modulo 149. -/
noncomputable def e149x437 : Entry := ⟨((910,-1865,-830),(1930,490,1015),(-665,-1130,1810)),1,0,55⟩
/-- Rotation entry 438 in the panel certificates modulo 149. -/
noncomputable def e149x438 : Entry := ⟨((-1550,-1250,1015),(-1610,1225,-950),(25,1390,1750)),1,0,64⟩
/-- Rotation entry 439 in the panel certificates modulo 149. -/
noncomputable def e149x439 : Entry :=
  ⟨((-25,-1750,-1390),(1550,-1015,1250),(-1610,-950,1225)),1,0,66⟩
/-- Rotation entry 440 in the panel certificates modulo 149. -/
noncomputable def e149x440 : Entry :=
  ⟨((-1625,-650,1390),(-1250,1735,-650),(-890,-1250,-1625)),1,0,83⟩
/-- Rotation entry 441 in the panel certificates modulo 149. -/
noncomputable def e149x441 : Entry :=
  ⟨((1390,-1625,-650),(650,1250,-1735),(-1625,-890,-1250)),1,0,88⟩
/-- Rotation entry 442 in the panel certificates modulo 149. -/
noncomputable def e149x442 : Entry := ⟨((-1705,-790,-1210),(-610,2090,-505),(-1310,55,1810)),1,0,93⟩
/-- Rotation entry 443 in the panel certificates modulo 149. -/
noncomputable def e149x443 : Entry := ⟨((-265,-550,2150),(-2050,890,-25),(-850,-1975,-610)),1,0,103⟩
/-- Rotation entry 444 in the panel certificates modulo 149. -/
noncomputable def e149x444 : Entry := ⟨((-1990,-70,-1015),(-1015,290,1970),(-70,-2215,290)),1,0,111⟩
/-- Rotation entry 445 in the panel certificates modulo 149. -/
noncomputable def e149x445 : Entry :=
  ⟨((665,-1930,-910),(1130,-490,1865),(-1810,-1015,830)),1,0,130⟩
/-- Rotation entry 446 in the panel certificates modulo 149. -/
noncomputable def e149x446 : Entry := ⟨((-1970,535,910),(490,2170,-215),(935,-10,2030)),1,0,132⟩
/-- Rotation entry 447 in the panel certificates modulo 149. -/
noncomputable def e149x447 : Entry := ⟨((1810,-830,1015),(-665,910,1930),(-1130,-1865,490)),1,0,135⟩
/-- Rotation entry 448 in the panel certificates modulo 149. -/
noncomputable def e149x448 : Entry :=
  ⟨((-540,1404,1653),(-2160,-195,-540),(-195,-1728,1404)),0,6,21⟩
/-- Rotation entry 449 in the panel certificates modulo 149. -/
noncomputable def e149x449 : Entry := ⟨((-480,-1548,1539),(-540,1611,1452),(-2115,-60,-720)),0,6,62⟩
/-- Rotation entry 450 in the panel certificates modulo 149. -/
noncomputable def e149x450 : Entry := ⟨((720,-1539,1452),(2115,480,-540),(-60,-1548,-1611)),0,6,63⟩
/-- Rotation entry 451 in the panel certificates modulo 149. -/
noncomputable def e149x451 : Entry := ⟨((-1035,-1884,612),(-1980,963,-384),(-60,720,2115)),0,6,75⟩
/-- Rotation entry 452 in the panel certificates modulo 149. -/
noncomputable def e149x452 : Entry := ⟨((195,-864,2052),(-540,1980,885),(2160,573,36)),0,6,105⟩
/-- Rotation entry 453 in the panel certificates modulo 149. -/
noncomputable def e149x453 : Entry :=
  ⟨((-1035,-1236,1548),(1620,477,1464),(-1140,1800,675)),0,6,131⟩
/-- Rotation entry 454 in the panel certificates modulo 149. -/
noncomputable def e149x454 : Entry :=
  ⟨((-1140,675,1800),(-540,1896,-1053),(-1845,-972,-804)),0,6,138⟩
/-- Rotation entry 455 in the panel certificates modulo 149. -/
noncomputable def e149x455 : Entry := ⟨((-675,756,1992),(-2100,117,-756),(-360,-2100,675)),0,6,142⟩
/-- Rotation entry 456 in the panel certificates modulo 149. -/
noncomputable def e149x456 : Entry :=
  ⟨((-1275,1224,1368),(-1800,-507,-1224),(-360,-1800,1275)),0,6,147⟩
/-- Rotation entry 457 in the panel certificates modulo 149. -/
noncomputable def e149x457 : Entry := ⟨((1210,-281,1858),(1490,1490,-745),(1145,-1642,-994)),1,6,36⟩
/-- Rotation entry 458 in the panel certificates modulo 149. -/
noncomputable def e149x458 : Entry :=
  ⟨((-1440,-1260,-1155),(-315,1680,-1440),(1680,-765,-1260)),0,0,24⟩
/-- Rotation entry 459 in the panel certificates modulo 149. -/
noncomputable def e149x459 : Entry :=
  ⟨((-540,885,1980),(-1140,1620,-1035),(-1845,-1260,60)),0,0,102⟩
/-- Rotation entry 460 in the panel certificates modulo 149. -/
noncomputable def e149x460 : Entry := ⟨((-535,-2170,-10),(1970,-490,935),(-910,215,2030)),1,0,124⟩
/-- Rotation entry 461 in the panel certificates modulo 149. -/
noncomputable def e149x461 : Entry :=
  ⟨((-890,-1625,-1250),(-1625,1390,-650),(-1250,-650,1735)),1,0,125⟩
/-- Rotation entry 462 in the panel certificates modulo 149. -/
noncomputable def e149x462 : Entry := ⟨((1680,-1341,-612),(-765,0,-2100),(-1260,-1788,459)),0,6,10⟩
/-- Rotation entry 463 in the panel certificates modulo 149. -/
noncomputable def e149x463 : Entry :=
  ⟨((-410,-1886,-1127),(2185,-230,-410),(-230,1177,-1886)),1,6,23⟩
/-- Rotation entry 464 in the panel certificates modulo 149. -/
noncomputable def e149x464 : Entry := ⟨((-720,-60,2115),(-360,2205,-60),(2085,360,720)),0,0,3⟩
/-- Rotation entry 465 in the panel certificates modulo 149. -/
noncomputable def e149x465 : Entry := ⟨((-2085,720,-360),(360,-60,-2205),(-720,-2115,-60)),0,0,7⟩
/-- Rotation entry 466 in the panel certificates modulo 149. -/
noncomputable def e149x466 : Entry := ⟨((-2160,-480,-315),(-195,-540,2160),(540,-2115,-480)),0,0,16⟩
/-- Rotation entry 467 in the panel certificates modulo 149. -/
noncomputable def e149x467 : Entry := ⟨((-2160,540,-195),(315,480,-2160),(-480,-2115,-540)),0,0,29⟩
/-- Rotation entry 468 in the panel certificates modulo 149. -/
noncomputable def e149x468 : Entry :=
  ⟨((-1440,-1680,315),(-1155,1260,1440),(1260,-765,1680)),0,0,47⟩
/-- Rotation entry 469 in the panel certificates modulo 149. -/
noncomputable def e149x469 : Entry :=
  ⟨((1260,-765,-1680),(1155,-1260,1440),(-1440,-1680,-315)),0,0,48⟩
/-- Rotation entry 470 in the panel certificates modulo 149. -/
noncomputable def e149x470 : Entry :=
  ⟨((-1440,-315,-1680),(1155,1440,-1260),(1260,-1680,-765)),0,0,51⟩
/-- Rotation entry 471 in the panel certificates modulo 149. -/
noncomputable def e149x471 : Entry := ⟨((-2115,-540,-480),(-480,2160,-315),(540,-195,-2160)),0,0,66⟩
/-- Rotation entry 472 in the panel certificates modulo 149. -/
noncomputable def e149x472 : Entry := ⟨((60,-360,2205),(2115,720,60),(720,-2085,-360)),0,0,68⟩
/-- Rotation entry 473 in the panel certificates modulo 149. -/
noncomputable def e149x473 : Entry := ⟨((-2205,60,-360),(-360,-720,2085),(60,-2115,-720)),0,0,72⟩
/-- Rotation entry 474 in the panel certificates modulo 149. -/
noncomputable def e149x474 : Entry := ⟨((360,-2085,-720),(60,-720,2115),(-2205,-360,-60)),0,0,76⟩
/-- Rotation entry 475 in the panel certificates modulo 149. -/
noncomputable def e149x475 : Entry :=
  ⟨((-1035,-1620,1140),(1980,-885,540),(-60,-1260,-1845)),0,0,93⟩
/-- Rotation entry 476 in the panel certificates modulo 149. -/
noncomputable def e149x476 : Entry :=
  ⟨((-1260,-1620,-885),(1845,-1140,-540),(60,1035,-1980)),0,0,97⟩
/-- Rotation entry 477 in the panel certificates modulo 149. -/
noncomputable def e149x477 : Entry :=
  ⟨((-1845,60,-1260),(540,-1980,-885),(-1140,-1035,1620)),0,0,105⟩
/-- Rotation entry 478 in the panel certificates modulo 149. -/
noncomputable def e149x478 : Entry :=
  ⟨((-1260,-885,-1620),(-60,1980,-1035),(1845,-540,-1140)),0,0,110⟩
/-- Rotation entry 479 in the panel certificates modulo 149. -/
noncomputable def e149x479 : Entry :=
  ⟨((-1980,-885,-540),(-1035,1620,1140),(-60,1260,-1845)),0,0,118⟩
/-- Rotation entry 480 in the panel certificates modulo 149. -/
noncomputable def e149x480 : Entry :=
  ⟨((-1140,-675,-1800),(-675,2100,-360),(-1800,-360,1275)),0,0,135⟩
/-- Rotation entry 481 in the panel certificates modulo 149. -/
noncomputable def e149x481 : Entry :=
  ⟨((-2100,360,-675),(-360,1275,1800),(-675,-1800,1140)),0,0,148⟩
/-- Rotation entry 482 in the panel certificates modulo 149. -/
noncomputable def e149x482 : Entry := ⟨((-190,-1490,1655),(1145,-1490,-1210),(1910,745,890)),3,0,10⟩
/-- Rotation entry 483 in the panel certificates modulo 149. -/
noncomputable def e149x483 : Entry := ⟨((-1910,890,745),(1145,1210,1490),(-190,-1655,1490)),3,0,12⟩
/-- Rotation entry 484 in the panel certificates modulo 149. -/
noncomputable def e149x484 : Entry := ⟨((490,-1930,1015),(1865,910,830),(-1130,665,1810)),3,0,17⟩
/-- Rotation entry 485 in the panel certificates modulo 149. -/
noncomputable def e149x485 : Entry := ⟨((910,-1990,-455),(1690,455,1390),(-1145,-910,1690)),3,0,54⟩
/-- Rotation entry 486 in the panel certificates modulo 149. -/
noncomputable def e149x486 : Entry :=
  ⟨((-265,-1730,-1390),(1130,-1310,1415),(-1910,-535,1030)),3,0,62⟩
/-- Rotation entry 487 in the panel certificates modulo 149. -/
noncomputable def e149x487 : Entry :=
  ⟨((-1210,-1865,230),(-1270,610,-1735),(1385,-1070,-1390)),3,0,64⟩
/-- Rotation entry 488 in the panel certificates modulo 149. -/
noncomputable def e149x488 : Entry :=
  ⟨((1015,-1750,-950),(-1550,-25,-1610),(-1250,-1390,1225)),3,0,75⟩
/-- Rotation entry 489 in the panel certificates modulo 149. -/
noncomputable def e149x489 : Entry := ⟨((-1990,70,-1015),(-1015,-290,1970),(70,-2215,-290)),3,0,88⟩
/-- Rotation entry 490 in the panel certificates modulo 149. -/
noncomputable def e149x490 : Entry :=
  ⟨((1625,-890,1250),(1390,1625,-650),(650,-1250,-1735)),3,0,111⟩
/-- Rotation entry 491 in the panel certificates modulo 149. -/
noncomputable def e149x491 : Entry :=
  ⟨((-1250,-1735,-650),(-890,1250,-1625),(-1625,650,1390)),3,0,124⟩
/-- Rotation entry 492 in the panel certificates modulo 149. -/
noncomputable def e149x492 : Entry := ⟨((-215,-2170,490),(910,-535,-1970),(-2030,-10,-935)),3,0,131⟩
/-- Rotation entry 493 in the panel certificates modulo 149. -/
noncomputable def e149x493 : Entry :=
  ⟨((-610,-1070,1865),(-1735,1390,230),(-1270,-1385,-1210)),3,0,138⟩
/-- Rotation entry 494 in the panel certificates modulo 149. -/
noncomputable def e149x494 : Entry :=
  ⟨((-1385,-1270,1210),(-1070,-610,-1865),(1390,-1735,-230)),3,0,150⟩
/-- Rotation entry 495 in the panel certificates modulo 149. -/
noncomputable def e149x495 : Entry := ⟨((-1827,264,1260),(360,2205,60),(1236,-252,1845)),0,1,5⟩
/-- Rotation entry 496 in the panel certificates modulo 149. -/
noncomputable def e149x496 : Entry := ⟨((-1872,-1221,0),(0,0,-2235),(-1221,1872,0)),0,1,9⟩
/-- Rotation entry 497 in the panel certificates modulo 149. -/
noncomputable def e149x497 : Entry := ⟨((-1539,-1452,-720),(-1548,1611,60),(480,540,-2115)),0,1,21⟩
/-- Rotation entry 498 in the panel certificates modulo 149. -/
noncomputable def e149x498 : Entry := ⟨((315,-480,2160),(2016,-837,-480),(-912,-2016,-315)),0,1,28⟩
/-- Rotation entry 499 in the panel certificates modulo 149. -/
noncomputable def e149x499 : Entry := ⟨((-1653,-1404,540),(540,195,2160),(-1404,1728,195)),0,1,55⟩
/-- Rotation entry 500 in the panel certificates modulo 149. -/
noncomputable def e149x500 : Entry := ⟨((-837,-2016,480),(-2016,912,315),(-480,-315,-2160)),0,1,63⟩
/-- Rotation entry 501 in the panel certificates modulo 149. -/
noncomputable def e149x501 : Entry :=
  ⟨((-1539,-1152,-1140),(48,1539,-1620),(1620,-1140,-1035)),0,1,83⟩
/-- Rotation entry 502 in the panel certificates modulo 149. -/
noncomputable def e149x502 : Entry := ⟨((-885,-1980,540),(36,573,2160),(-2052,864,-195)),0,1,125⟩
/-- Rotation entry 503 in the panel certificates modulo 149. -/
noncomputable def e149x503 : Entry := ⟨((-1317,-1656,720),(144,792,2085),(-1800,1275,-360)),0,1,130⟩
/-- Rotation entry 504 in the panel certificates modulo 149. -/
noncomputable def e149x504 : Entry := ⟨((-693,-2124,-60),(-324,168,-2205),(-2100,675,360)),0,1,147⟩
/-- Rotation entry 505 in the panel certificates modulo 149. -/
noncomputable def e149x505 : Entry := ⟨((144,-1800,-1317),(792,1275,-1656),(2085,-360,720)),0,3,5⟩
/-- Rotation entry 506 in the panel certificates modulo 149. -/
noncomputable def e149x506 : Entry := ⟨((-612,-1680,1341),(2100,-765,0),(459,1260,1788)),0,3,9⟩
/-- Rotation entry 507 in the panel certificates modulo 149. -/
noncomputable def e149x507 : Entry := ⟨((-1044,-1845,-708),(480,540,-2115),(1917,-1140,144)),0,3,21⟩
/-- Rotation entry 508 in the panel certificates modulo 149. -/
noncomputable def e149x508 : Entry := ⟨((-1539,-720,1452),(1548,-60,1611),(-480,2115,540)),0,3,28⟩
/-- Rotation entry 509 in the panel certificates modulo 149. -/
noncomputable def e149x509 : Entry := ⟨((-912,-315,2016),(315,2160,480),(2016,-480,837)),0,3,36⟩
/-- Rotation entry 510 in the panel certificates modulo 149. -/
noncomputable def e149x510 : Entry := ⟨((837,-480,-2016),(-2016,315,-912),(-480,-2160,315)),0,3,55⟩
/-- Rotation entry 511 in the panel certificates modulo 149. -/
noncomputable def e149x511 : Entry := ⟨((480,315,2160),(-1701,1440,168),(-1368,-1680,549)),0,3,63⟩
/-- Rotation entry 512 in the panel certificates modulo 149. -/
noncomputable def e149x512 : Entry :=
  ⟨((-1845,-540,-1140),(708,-2115,-144),(-1044,-480,1917)),0,3,103⟩
/-- Rotation entry 513 in the panel certificates modulo 149. -/
noncomputable def e149x513 : Entry := ⟨((264,-2205,-252),(1827,360,-1236),(1260,-60,1845)),0,3,125⟩
/-- Rotation entry 514 in the panel certificates modulo 149. -/
noncomputable def e149x514 : Entry := ⟨((-675,-360,2100),(2124,60,693),(168,-2205,-324)),0,3,130⟩
/-- Rotation entry 515 in the panel certificates modulo 149. -/
noncomputable def e149x515 : Entry := ⟨((972,-1845,804),(1896,540,-1053),(675,1140,1800)),0,3,147⟩
/-- Rotation entry 516 in the panel certificates modulo 149. -/
noncomputable def e149x516 : Entry := ⟨((1452,-1611,540),(1539,1548,480),(720,-60,-2115)),0,4,5⟩
/-- Rotation entry 517 in the panel certificates modulo 149. -/
noncomputable def e149x517 : Entry := ⟨((648,-2139,0),(2139,648,0),(0,0,2235)),0,4,9⟩
/-- Rotation entry 518 in the panel certificates modulo 149. -/
noncomputable def e149x518 : Entry := ⟨((480,-2115,-540),(1917,144,1140),(-1044,-708,1845)),0,4,28⟩
/-- Rotation entry 519 in the panel certificates modulo 149. -/
noncomputable def e149x519 : Entry :=
  ⟨((-1548,-1611,-60),(-480,540,-2115),(1539,-1452,-720)),0,4,36⟩
/-- Rotation entry 520 in the panel certificates modulo 149. -/
noncomputable def e149x520 : Entry :=
  ⟨((-1701,168,-1440),(1368,-549,-1680),(-480,-2160,315)),0,4,55⟩
/-- Rotation entry 521 in the panel certificates modulo 149. -/
noncomputable def e149x521 : Entry := ⟨((-2115,-480,540),(144,-1917,-1140),(708,-1044,1845)),0,4,63⟩
/-- Rotation entry 522 in the panel certificates modulo 149. -/
noncomputable def e149x522 : Entry :=
  ⟨((-1845,-540,-1140),(-972,1896,675),(-804,-1053,1800)),0,4,103⟩
/-- Rotation entry 523 in the panel certificates modulo 149. -/
noncomputable def e149x523 : Entry :=
  ⟨((1620,-1035,-1140),(-477,1236,-1800),(-1464,-1548,-675)),0,4,125⟩
/-- Rotation entry 524 in the panel certificates modulo 149. -/
noncomputable def e149x524 : Entry :=
  ⟨((-507,-1224,-1800),(1224,1368,-1275),(-1800,1275,-360)),0,4,130⟩
/-- Rotation entry 525 in the panel certificates modulo 149. -/
noncomputable def e149x525 : Entry :=
  ⟨((2100,-675,-360),(-117,756,-2100),(-756,-1992,-675)),0,4,147⟩
/-- Rotation entry 526 in the panel certificates modulo 149. -/
noncomputable def e149x526 : Entry := ⟨((675,-168,2124),(-2100,324,693),(-360,-2205,-60)),0,6,5⟩
/-- Rotation entry 527 in the panel certificates modulo 149. -/
noncomputable def e149x527 : Entry := ⟨((-765,-2100,0),(-1260,459,1788),(-1680,612,-1341)),0,6,9⟩
/-- Rotation entry 528 in the panel certificates modulo 149. -/
noncomputable def e149x528 : Entry := ⟨((195,-1404,-1728),(-540,1653,-1404),(2160,540,-195)),0,6,28⟩
/-- Rotation entry 529 in the panel certificates modulo 149. -/
noncomputable def e149x529 : Entry := ⟨((-60,-1611,1548),(720,1452,1539),(-2115,540,480)),0,6,55⟩
/-- Rotation entry 530 in the panel certificates modulo 149. -/
noncomputable def e149x530 : Entry := ⟨((-1260,-1845,60),(-1680,1116,-963),(-765,588,2016)),0,6,83⟩
/-- Rotation entry 531 in the panel certificates modulo 149. -/
noncomputable def e149x531 : Entry := ⟨((-885,-1980,540),(1980,-669,792),(540,-792,-2019)),0,6,125⟩
/-- Rotation entry 532 in the panel certificates modulo 149. -/
noncomputable def e149x532 : Entry :=
  ⟨((-1620,477,1464),(1035,-1236,1548),(-1140,-1800,-675)),0,6,130⟩
/-- Rotation entry 533 in the panel certificates modulo 149. -/
noncomputable def e149x533 : Entry := ⟨((-1735,-1382,-274),(230,151,-2218),(-1390,1750,-25)),3,6,36⟩
/-- Rotation entry 534 in the panel certificates modulo 149. -/
noncomputable def e149x534 : Entry :=
  ⟨((-360,-675,-2100),(1275,-1800,360),(-1800,-1140,675)),0,0,139⟩
/-- Rotation entry 535 in the panel certificates modulo 149. -/
noncomputable def e149x535 : Entry :=
  ⟨((1145,-1490,-1210),(-190,-1490,1655),(-1910,-745,-890)),3,0,10⟩
/-- Rotation entry 536 in the panel certificates modulo 149. -/
noncomputable def e149x536 : Entry := ⟨((-1620,1140,1035),(1464,675,1548),(-477,-1800,1236)),0,3,83⟩
/-- Rotation entry 537 in the panel certificates modulo 149. -/
noncomputable def e149x537 : Entry := ⟨((708,-1044,1845),(-144,1917,1140),(2115,480,-540)),0,4,63⟩
/-- Rotation entry 538 in the panel certificates modulo 149. -/
noncomputable def e149x538 : Entry := ⟨((-1827,1236,-360),(-264,252,2205),(-1260,-1845,60)),0,4,83⟩
/-- Rotation entry 539 in the panel certificates modulo 149. -/
noncomputable def e149x539 : Entry := ⟨((-1788,1341,0),(0,0,2235),(-1341,-1788,0)),0,1,0⟩
/-- Rotation entry 540 in the panel certificates modulo 149. -/
noncomputable def e149x540 : Entry := ⟨((-360,-2205,-60),(-720,60,2115),(2085,-360,720)),0,0,5⟩
/-- Rotation entry 541 in the panel certificates modulo 149. -/
noncomputable def e149x541 : Entry :=
  ⟨((-1260,-1680,-765),(-1440,315,1680),(-1155,1440,-1260)),0,0,46⟩
/-- Rotation entry 542 in the panel certificates modulo 149. -/
noncomputable def e149x542 : Entry := ⟨((-2115,-60,-720),(60,2205,-360),(720,-360,-2085)),0,0,62⟩
/-- Rotation entry 543 in the panel certificates modulo 149. -/
noncomputable def e149x543 : Entry := ⟨((60,-1260,-1845),(1980,885,-540),(-1035,1620,-1140)),0,0,88⟩
/-- Rotation entry 544 in the panel certificates modulo 149. -/
noncomputable def e149x544 : Entry := ⟨((-950,-1750,1015),(1225,-1390,-1250),(1610,25,1550)),3,0,67⟩
/-- Rotation entry 545 in the panel certificates modulo 149. -/
noncomputable def e149x545 : Entry := ⟨((-2085,-360,-720),(-792,1275,1656),(144,1800,-1317)),0,3,3⟩
/-- Rotation entry 546 in the panel certificates modulo 149. -/
noncomputable def e149x546 : Entry := ⟨((2100,-675,-360),(117,-756,2100),(-756,-1992,-675)),0,4,147⟩
/-- Rotation entry 547 in the panel certificates modulo 149. -/
noncomputable def e149x547 : Entry := ⟨((-2160,-195,-540),(-540,1404,1653),(195,1728,-1404)),0,6,21⟩
/-- Rotation entry 548 in the panel certificates modulo 149. -/
noncomputable def e149x548 : Entry := ⟨((-1870,1210,185),(-790,-935,-1870),(-935,-1630,1210)),3,0,3⟩
/-- Rotation entry 549 in the panel certificates modulo 149. -/
noncomputable def e149x549 : Entry := ⟨((850,-1975,610),(265,-550,-2150),(2050,890,25)),3,0,96⟩
/-- Rotation entry 550 in the panel certificates modulo 149. -/
noncomputable def e149x550 : Entry := ⟨((-1980,885,540),(792,540,2019),(-669,-1980,792)),0,3,111⟩
/-- Rotation entry 551 in the panel certificates modulo 149. -/
noncomputable def e149x551 : Entry := ⟨((1548,-1464,675),(1236,477,-1800),(1035,1620,1140)),0,4,111⟩
/-- Rotation entry 552 in the panel certificates modulo 149. -/
noncomputable def e149x552 : Entry :=
  ⟨((-1035,-1620,-1140),(1620,48,-1539),(-1140,1539,-1152)),0,6,111⟩
/-- Rotation entry 553 in the panel certificates modulo 149. -/
noncomputable def e149x553 : Entry :=
  ⟨((-1385,-1390,-1070),(1270,-1735,610),(-1210,-230,1865)),3,0,55⟩
/-- Rotation entry 554 in the panel certificates modulo 149. -/
noncomputable def e149x554 : Entry := ⟨((-2160,-540,-195),(-315,480,2160),(-480,2115,-540)),0,0,27⟩
/-- Rotation entry 555 in the panel certificates modulo 149. -/
noncomputable def e149x555 : Entry := ⟨((-540,-1140,1845),(885,1620,1260),(1980,-1035,-60)),0,0,126⟩
/-- Rotation entry 556 in the panel certificates modulo 149. -/
noncomputable def e149x556 : Entry := ⟨((-1210,-1655,890),(1145,190,1910),(1490,-1490,-745)),3,0,13⟩
/-- Rotation entry 557 in the panel certificates modulo 149. -/
noncomputable def e149x557 : Entry := ⟨((-230,-2215,190),(2185,-190,430),(-410,230,2185)),3,0,49⟩
/-- Rotation entry 558 in the panel certificates modulo 149. -/
noncomputable def e149x558 : Entry := ⟨((25,-1750,1390),(-1610,950,1225),(1550,1015,1250)),3,0,56⟩
/-- Rotation entry 559 in the panel certificates modulo 149. -/
noncomputable def e149x559 : Entry := ⟨((1550,-1610,-25),(1015,950,1750),(-1250,-1225,1390)),3,0,73⟩
/-- Rotation entry 560 in the panel certificates modulo 149. -/
noncomputable def e149x560 : Entry :=
  ⟨((-10,-1415,1730),(2185,-370,-290),(-470,-1690,-1385)),3,0,90⟩
/-- Rotation entry 561 in the panel certificates modulo 149. -/
noncomputable def e149x561 : Entry := ⟨((-1730,290,-1385),(-10,2185,470),(-1415,-370,1690)),3,0,147⟩
/-- Rotation entry 562 in the panel certificates modulo 149. -/
noncomputable def e149x562 : Entry := ⟨((708,-2115,-144),(1845,540,1140),(1044,480,-1917)),0,3,103⟩
/-- Rotation entry 563 in the panel certificates modulo 149. -/
noncomputable def e149x563 : Entry := ⟨((-137,-1834,1270),(-650,1250,1735),(2134,263,610)),3,4,111⟩
/-- Rotation entry 564 in the panel certificates modulo 149. -/
noncomputable def e149x564 : Entry := ⟨((-1975,-890,-550),(610,-25,-2150),(850,-2050,265)),3,0,23⟩
/-- Rotation entry 565 in the panel certificates modulo 149. -/
noncomputable def e149x565 : Entry := ⟨((298,-2086,745),(-1490,-745,-1490),(1639,-298,-1490)),3,1,0⟩
/-- Rotation entry 566 in the panel certificates modulo 149. -/
noncomputable def e149x566 : Entry :=
  ⟨((-1980,885,-540),(-60,-1260,-1845),(-1035,-1620,1140)),0,0,93⟩
/-- Rotation entry 567 in the panel certificates modulo 149. -/
noncomputable def e149x567 : Entry := ⟨((1015,-1930,490),(1810,665,-1130),(-830,-910,-1865)),3,0,29⟩
/-- Rotation entry 568 in the panel certificates modulo 149. -/
noncomputable def e149x568 : Entry := ⟨((25,-1390,1750),(1550,-1250,-1015),(1610,1225,950)),3,0,58⟩
/-- Rotation entry 569 in the panel certificates modulo 149. -/
noncomputable def e149x569 : Entry :=
  ⟨((-1810,-1310,-55),(505,-610,-2090),(1210,-1705,790)),3,0,105⟩
/-- Rotation entry 570 in the panel certificates modulo 149. -/
noncomputable def e149x570 : Entry :=
  ⟨((1495,-910,1390),(-410,1610,1495),(-1610,-1255,910)),3,0,110⟩
/-- Rotation entry 571 in the panel certificates modulo 149. -/
noncomputable def e149x571 : Entry := ⟨((669,-1980,-792),(-792,540,-2019),(1980,885,-540)),0,3,88⟩
/-- Rotation entry 572 in the panel certificates modulo 149. -/
noncomputable def e149x572 : Entry := ⟨((-252,-2205,-264),(1845,-60,-1260),(1236,-360,1827)),0,3,99⟩
/-- Rotation entry 573 in the panel certificates modulo 149. -/
noncomputable def e149x573 : Entry :=
  ⟨((-1800,-360,1275),(507,1800,1224),(1224,-1275,1368)),0,3,135⟩
/-- Rotation entry 574 in the panel certificates modulo 149. -/
noncomputable def e149x574 : Entry := ⟨((-2160,-540,195),(-540,1653,-1404),(-195,1404,1728)),0,6,28⟩
/-- Rotation entry 575 in the panel certificates modulo 149. -/
noncomputable def e149x575 : Entry := ⟨((2205,-264,252),(-60,1260,1845),(-360,-1827,1236)),0,6,88⟩
/-- Rotation entry 576 in the panel certificates modulo 149. -/
noncomputable def e149x576 : Entry :=
  ⟨((-675,-1548,1464),(1140,1035,1620),(1800,-1236,-477)),0,6,99⟩
/-- Rotation entry 577 in the panel certificates modulo 149. -/
noncomputable def e149x577 : Entry :=
  ⟨((-540,-1896,1053),(-1845,972,804),(-1140,-675,-1800)),0,6,135⟩
/-- Rotation entry 578 in the panel certificates modulo 149. -/
noncomputable def e149x578 : Entry := ⟨((1130,-554,1847),(490,2153,346),(1865,-230,-1210)),3,6,21⟩
/-- Rotation entry 579 in the panel certificates modulo 149. -/
noncomputable def e149x579 : Entry :=
  ⟨((540,-1980,-885),(-1845,60,-1260),(1140,1035,-1620)),0,0,105⟩
/-- Rotation entry 580 in the panel certificates modulo 149. -/
noncomputable def e149x580 : Entry :=
  ⟨((-1260,-885,-1620),(-60,1980,-1035),(-1845,540,1140)),0,0,110⟩
/-- Rotation entry 581 in the panel certificates modulo 149. -/
noncomputable def e149x581 : Entry := ⟨((1730,-1415,-10),(1385,1690,470),(-290,-370,2185)),3,0,84⟩
/-- Rotation entry 582 in the panel certificates modulo 149. -/
noncomputable def e149x582 : Entry := ⟨((10,-535,2170),(935,-1970,-490),(-2030,-910,-215)),3,0,93⟩
/-- Rotation entry 583 in the panel certificates modulo 149. -/
noncomputable def e149x583 : Entry := ⟨((-195,-2160,-540),(-864,573,-1980),(-2052,-36,885)),0,1,13⟩
/-- Rotation entry 584 in the panel certificates modulo 149. -/
noncomputable def e149x584 : Entry :=
  ⟨((-396,-1803,-1260),(1872,396,-1155),(-1155,1260,-1440)),0,1,48⟩
/-- Rotation entry 585 in the panel certificates modulo 149. -/
noncomputable def e149x585 : Entry :=
  ⟨((144,-1533,-1620),(1908,-756,885),(-1155,-1440,1260)),0,1,51⟩
/-- Rotation entry 586 in the panel certificates modulo 149. -/
noncomputable def e149x586 : Entry := ⟨((-1728,-195,1404),(-1404,540,-1653),(195,2160,540)),0,3,13⟩
/-- Rotation entry 587 in the panel certificates modulo 149. -/
noncomputable def e149x587 : Entry := ⟨((-1260,765,1680),(1788,0,1341),(-459,-2100,612)),0,3,48⟩
/-- Rotation entry 588 in the panel certificates modulo 149. -/
noncomputable def e149x588 : Entry := ⟨((1611,-1548,60),(540,480,-2115),(1452,1539,720)),0,4,13⟩
/-- Rotation entry 589 in the panel certificates modulo 149. -/
noncomputable def e149x589 : Entry := ⟨((168,-549,2160),(-1701,1368,480),(1440,1680,315)),0,4,48⟩
/-- Rotation entry 590 in the panel certificates modulo 149. -/
noncomputable def e149x590 : Entry := ⟨((459,-612,2100),(-1260,1680,765),(1788,1341,0)),0,4,51⟩
/-- Rotation entry 591 in the panel certificates modulo 149. -/
noncomputable def e149x591 : Entry :=
  ⟨((-588,-2016,-765),(-1116,963,-1680),(1845,-60,-1260)),0,4,99⟩
/-- Rotation entry 592 in the panel certificates modulo 149. -/
noncomputable def e149x592 : Entry :=
  ⟨((1800,-1275,360),(507,1224,1800),(-1224,-1368,1275)),0,4,130⟩
/-- Rotation entry 593 in the panel certificates modulo 149. -/
noncomputable def e149x593 : Entry := ⟨((117,-756,2100),(2100,-675,-360),(756,1992,675)),0,4,147⟩
/-- Rotation entry 594 in the panel certificates modulo 149. -/
noncomputable def e149x594 : Entry :=
  ⟨((-1845,-1044,-708),(1140,-1917,-144),(-540,-480,2115)),0,6,13⟩
/-- Rotation entry 595 in the panel certificates modulo 149. -/
noncomputable def e149x595 : Entry := ⟨((1260,-765,-1680),(-1845,-588,-1116),(60,-2016,963)),0,6,48⟩
/-- Rotation entry 596 in the panel certificates modulo 149. -/
noncomputable def e149x596 : Entry :=
  ⟨((-1680,-144,1467),(-315,2208,-144),(-1440,-315,-1680)),0,6,51⟩
/-- Rotation entry 597 in the panel certificates modulo 149. -/
noncomputable def e149x597 : Entry := ⟨((215,-2030,-910),(1694,742,-1255),(1442,-569,1610)),3,1,99⟩
/-- Rotation entry 598 in the panel certificates modulo 149. -/
noncomputable def e149x598 : Entry := ⟨((-1639,-1490,-298),(230,190,-2215),(1502,-1655,14)),3,3,51⟩
/-- Rotation entry 599 in the panel certificates modulo 149. -/
noncomputable def e149x599 : Entry := ⟨((291,-1620,1512),(1512,1260,1059),(1620,-885,-1260)),0,3,94⟩
/-- Rotation entry 600 in the panel certificates modulo 149. -/
noncomputable def e149x600 : Entry :=
  ⟨((-1533,-756,-1440),(1620,-885,-1260),(-144,-1908,1155)),0,4,94⟩
/-- Rotation entry 601 in the panel certificates modulo 149. -/
noncomputable def e149x601 : Entry :=
  ⟨((675,-1896,-972),(-1140,540,-1845),(-1800,-1053,804)),0,6,94⟩
/-- Rotation entry 602 in the panel certificates modulo 149. -/
noncomputable def e149x602 : Entry := ⟨((-407,-1474,1630),(974,-1607,-1210),(1970,490,935)),3,4,83⟩
/-- Rotation entry 603 in the panel certificates modulo 149. -/
noncomputable def e149x603 : Entry := ⟨((-1845,60,1260),(-1116,963,-1680),(588,2016,765)),0,4,99⟩
/-- Rotation entry 604 in the panel certificates modulo 149. -/
noncomputable def e149x604 : Entry := ⟨((-2115,60,-720),(60,-2205,-360),(-720,-360,2085)),0,0,60⟩
/-- Rotation entry 605 in the panel certificates modulo 149. -/
noncomputable def e149x605 : Entry :=
  ⟨((-1680,765,-1260),(315,-1680,-1440),(-1440,-1260,1155)),0,0,23⟩
/-- Rotation entry 606 in the panel certificates modulo 149. -/
noncomputable def e149x606 : Entry := ⟨((-1845,1140,-540),(60,1035,1980),(-1260,-1620,885)),0,0,107⟩
/-- Rotation entry 607 in the panel certificates modulo 149. -/
noncomputable def e149x607 : Entry := ⟨((-1701,1440,168),(480,315,2160),(-1368,-1680,549)),0,3,63⟩
/-- Rotation entry 608 in the panel certificates modulo 149. -/
noncomputable def e149x608 : Entry :=
  ⟨((-1620,1035,1140),(-477,1236,-1800),(-1464,-1548,-675)),0,4,125⟩
/-- Rotation entry 609 in the panel certificates modulo 149. -/
noncomputable def e149x609 : Entry := ⟨((-2160,195,540),(540,1404,1653),(-195,1728,-1404)),0,6,36⟩
/-- Rotation entry 610 in the panel certificates modulo 149. -/
noncomputable def e149x610 : Entry := ⟨((-1015,-290,1970),(-1990,70,-1015),(-70,2215,290)),3,0,88⟩
/-- Rotation entry 611 in the panel certificates modulo 149. -/
noncomputable def e149x611 : Entry := ⟨((60,-2205,-360),(720,360,-2085),(-2115,60,-720)),0,0,60⟩
/-- Rotation entry 612 in the panel certificates modulo 149. -/
noncomputable def e149x612 : Entry :=
  ⟨((-1800,-360,-1275),(675,-2100,-360),(-1140,-675,1800)),0,0,134⟩
/-- Rotation entry 613 in the panel certificates modulo 149. -/
noncomputable def e149x613 : Entry := ⟨((-1870,1210,185),(790,935,1870),(-935,-1630,1210)),3,0,3⟩
/-- Rotation entry 614 in the panel certificates modulo 149. -/
noncomputable def e149x614 : Entry := ⟨((-1970,290,1015),(290,2215,-70),(-1015,70,-1990)),3,0,102⟩
/-- Rotation entry 615 in the panel certificates modulo 149. -/
noncomputable def e149x615 : Entry :=
  ⟨((1390,-1735,-230),(-1070,-610,-1865),(-1385,-1270,1210)),3,0,150⟩
/-- Rotation entry 616 in the panel certificates modulo 149. -/
noncomputable def e149x616 : Entry := ⟨((384,-2115,-612),(963,720,-1884),(1980,60,1035)),0,3,84⟩
/-- Rotation entry 617 in the panel certificates modulo 149. -/
noncomputable def e149x617 : Entry := ⟨((540,-885,1980),(2019,-540,-792),(-792,-1980,-669)),0,3,104⟩
/-- Rotation entry 618 in the panel certificates modulo 149. -/
noncomputable def e149x618 : Entry := ⟨((99,-2232,-60),(1980,60,1035),(1032,99,-1980)),0,4,84⟩
/-- Rotation entry 619 in the panel certificates modulo 149. -/
noncomputable def e149x619 : Entry :=
  ⟨((1140,-1620,-1035),(1152,1539,-1140),(-1539,-48,-1620)),0,4,104⟩
/-- Rotation entry 620 in the panel certificates modulo 149. -/
noncomputable def e149x620 : Entry := ⟨((-1260,459,1788),(1680,-612,1341),(-765,-2100,0)),0,6,9⟩
/-- Rotation entry 621 in the panel certificates modulo 149. -/
noncomputable def e149x621 : Entry :=
  ⟨((1260,-1059,1512),(-885,1260,1620),(-1620,-1512,291)),0,6,84⟩
/-- Rotation entry 622 in the panel certificates modulo 149. -/
noncomputable def e149x622 : Entry := ⟨((-2160,-36,573),(-540,885,-1980),(195,2052,864)),0,6,104⟩
/-- Rotation entry 623 in the panel certificates modulo 149. -/
noncomputable def e149x623 : Entry :=
  ⟨((329,-422,-2170),(-1930,1015,-490),(-1078,-1946,215)),3,4,63⟩
/-- Rotation entry 624 in the panel certificates modulo 149. -/
noncomputable def e149x624 : Entry := ⟨((-2115,540,480),(480,2160,-315),(-540,-195,-2160)),0,0,55⟩
/-- Rotation entry 625 in the panel certificates modulo 149. -/
noncomputable def e149x625 : Entry :=
  ⟨((1260,-1620,-885),(-60,1035,-1980),(-1845,-1140,-540)),0,0,100⟩
/-- Rotation entry 626 in the panel certificates modulo 149. -/
noncomputable def e149x626 : Entry := ⟨((-1140,-1845,540),(-1620,1260,885),(1035,-60,1980)),0,0,113⟩
/-- Rotation entry 627 in the panel certificates modulo 149. -/
noncomputable def e149x627 : Entry :=
  ⟨((-1260,-60,1845),(-885,1980,-540),(-1620,-1035,-1140)),0,0,120⟩
/-- Rotation entry 628 in the panel certificates modulo 149. -/
noncomputable def e149x628 : Entry :=
  ⟨((-1390,265,1730),(1415,-1130,1310),(-1030,-1910,-535)),3,0,2⟩
/-- Rotation entry 629 in the panel certificates modulo 149. -/
noncomputable def e149x629 : Entry := ⟨((610,-1270,1735),(1865,1210,230),(-1070,1385,1390)),3,0,30⟩
/-- Rotation entry 630 in the panel certificates modulo 149. -/
noncomputable def e149x630 : Entry :=
  ⟨((-1930,1015,-490),(910,830,-1865),(-665,-1810,-1130)),3,0,63⟩
/-- Rotation entry 631 in the panel certificates modulo 149. -/
noncomputable def e149x631 : Entry :=
  ⟨((-1610,-1495,-410),(1255,-910,-1610),(910,-1390,1495)),3,0,80⟩
/-- Rotation entry 632 in the panel certificates modulo 149. -/
noncomputable def e149x632 : Entry := ⟨((265,-550,-2150),(850,-1975,610),(-2050,-890,-25)),3,0,96⟩
/-- Rotation entry 633 in the panel certificates modulo 149. -/
noncomputable def e149x633 : Entry :=
  ⟨((-1735,-1250,650),(-650,1625,1390),(1250,-890,1625)),3,0,109⟩
/-- Rotation entry 634 in the panel certificates modulo 149. -/
noncomputable def e149x634 : Entry := ⟨((1865,-1130,-490),(910,665,1930),(-830,-1810,1015)),3,0,133⟩
/-- Rotation entry 635 in the panel certificates modulo 149. -/
noncomputable def e149x635 : Entry := ⟨((-1884,-720,-963),(1035,-60,-1980),(612,-2115,384)),0,3,91⟩
/-- Rotation entry 636 in the panel certificates modulo 149. -/
noncomputable def e149x636 : Entry :=
  ⟨((1620,-1260,885),(1512,1059,-1260),(-291,-1512,-1620)),0,4,91⟩
/-- Rotation entry 637 in the panel certificates modulo 149. -/
noncomputable def e149x637 : Entry :=
  ⟨((1275,-1800,-360),(-792,-144,-2085),(-1656,-1317,720)),0,4,141⟩
/-- Rotation entry 638 in the panel certificates modulo 149. -/
noncomputable def e149x638 : Entry :=
  ⟨((675,-972,1896),(1800,-804,-1053),(-1140,-1845,-540)),0,6,91⟩
/-- Rotation entry 639 in the panel certificates modulo 149. -/
noncomputable def e149x639 : Entry := ⟨((-360,-675,2100),(2205,-168,324),(60,2124,693)),0,6,141⟩
/-- Rotation entry 640 in the panel certificates modulo 149. -/
noncomputable def e149x640 : Entry := ⟨((-910,-215,2030),(754,2030,553),(1897,-910,754)),3,3,83⟩
/-- Rotation entry 641 in the panel certificates modulo 149. -/
noncomputable def e149x641 : Entry := ⟨((-1490,298,1639),(-1490,745,-1490),(745,2086,298)),1,5,0⟩
/-- Rotation entry 642 in the panel certificates modulo 149. -/
noncomputable def e149x642 : Entry := ⟨((1490,298,1639),(1490,745,-1490),(-745,2086,298)),4,5,0⟩
/-- Rotation entry 643 in the panel certificates modulo 149. -/
noncomputable def e149x643 : Entry := ⟨((-360,2205,60),(-2085,-360,720),(-720,-60,-2115)),0,0,4⟩
/-- Rotation entry 644 in the panel certificates modulo 149. -/
noncomputable def e149x644 : Entry := ⟨((0,2235,0),(-765,0,-2100),(-2100,0,765)),0,0,10⟩
/-- Rotation entry 645 in the panel certificates modulo 149. -/
noncomputable def e149x645 : Entry := ⟨((0,2235,0),(765,0,-2100),(2100,0,765)),0,0,11⟩
/-- Rotation entry 646 in the panel certificates modulo 149. -/
noncomputable def e149x646 : Entry := ⟨((2100,765,0),(-765,2100,0),(0,0,2235)),0,0,12⟩
/-- Rotation entry 647 in the panel certificates modulo 149. -/
noncomputable def e149x647 : Entry := ⟨((195,2160,540),(540,480,-2115),(2160,-315,480)),0,0,13⟩
/-- Rotation entry 648 in the panel certificates modulo 149. -/
noncomputable def e149x648 : Entry := ⟨((-195,2160,540),(-540,480,-2115),(-2160,-315,480)),0,0,20⟩
/-- Rotation entry 649 in the panel certificates modulo 149. -/
noncomputable def e149x649 : Entry := ⟨((-480,-540,2115),(315,-2160,-480),(-2160,-195,-540)),0,0,21⟩
/-- Rotation entry 650 in the panel certificates modulo 149. -/
noncomputable def e149x650 : Entry := ⟨((480,540,2115),(315,-2160,480),(2160,195,-540)),0,0,22⟩
/-- Rotation entry 651 in the panel certificates modulo 149. -/
noncomputable def e149x651 : Entry :=
  ⟨((-315,1440,1680),(-1440,1155,-1260),(1680,1260,-765)),0,0,25⟩
/-- Rotation entry 652 in the panel certificates modulo 149. -/
noncomputable def e149x652 : Entry :=
  ⟨((-1440,1155,1260),(-1680,-1260,-765),(315,-1440,1680)),0,0,26⟩
/-- Rotation entry 653 in the panel certificates modulo 149. -/
noncomputable def e149x653 : Entry := ⟨((-315,480,2160),(-2160,-540,-195),(-480,2115,-540)),0,0,27⟩
/-- Rotation entry 654 in the panel certificates modulo 149. -/
noncomputable def e149x654 : Entry := ⟨((-480,2115,540),(2160,540,-195),(-315,480,-2160)),0,0,28⟩
/-- Rotation entry 655 in the panel certificates modulo 149. -/
noncomputable def e149x655 : Entry := ⟨((480,2115,540),(-2160,540,-195),(315,480,-2160)),0,0,29⟩
/-- Rotation entry 656 in the panel certificates modulo 149. -/
noncomputable def e149x656 : Entry := ⟨((315,480,2160),(2160,-540,-195),(480,2115,-540)),0,0,30⟩
/-- Rotation entry 657 in the panel certificates modulo 149. -/
noncomputable def e149x657 : Entry :=
  ⟨((1440,1155,1260),(1680,-1260,-765),(-315,-1440,1680)),0,0,31⟩
/-- Rotation entry 658 in the panel certificates modulo 149. -/
noncomputable def e149x658 : Entry := ⟨((315,1440,1680),(1440,1155,-1260),(-1680,1260,-765)),0,0,32⟩
/-- Rotation entry 659 in the panel certificates modulo 149. -/
noncomputable def e149x659 : Entry := ⟨((-480,540,2115),(-315,-2160,480),(-2160,195,-540)),0,0,35⟩
/-- Rotation entry 660 in the panel certificates modulo 149. -/
noncomputable def e149x660 : Entry := ⟨((480,-540,2115),(-315,-2160,-480),(2160,-195,-540)),0,0,36⟩
/-- Rotation entry 661 in the panel certificates modulo 149. -/
noncomputable def e149x661 : Entry :=
  ⟨((-765,1680,1260),(-1260,-1440,1155),(1680,-315,1440)),0,0,37⟩
/-- Rotation entry 662 in the panel certificates modulo 149. -/
noncomputable def e149x662 : Entry := ⟨((-765,1680,-1260),(-1680,315,1440),(1260,1440,1155)),0,0,38⟩
/-- Rotation entry 663 in the panel certificates modulo 149. -/
noncomputable def e149x663 : Entry :=
  ⟨((-765,1260,1680),(1260,-1155,1440),(-1680,-1440,315)),0,0,39⟩
/-- Rotation entry 664 in the panel certificates modulo 149. -/
noncomputable def e149x664 : Entry := ⟨((1680,1440,315),(765,-1260,1680),(-1260,1155,1440)),0,0,40⟩
/-- Rotation entry 665 in the panel certificates modulo 149. -/
noncomputable def e149x665 : Entry := ⟨((-1680,1440,315),(-765,-1260,1680),(1260,1155,1440)),0,0,41⟩
/-- Rotation entry 666 in the panel certificates modulo 149. -/
noncomputable def e149x666 : Entry := ⟨((765,1260,1680),(-1260,-1155,1440),(1680,-1440,315)),0,0,42⟩
/-- Rotation entry 667 in the panel certificates modulo 149. -/
noncomputable def e149x667 : Entry := ⟨((1680,315,1440),(1260,-1440,-1155),(765,1680,-1260)),0,0,43⟩
/-- Rotation entry 668 in the panel certificates modulo 149. -/
noncomputable def e149x668 : Entry :=
  ⟨((-1155,1440,1260),(-1260,-1680,765),(1440,-315,1680)),0,0,45⟩
/-- Rotation entry 669 in the panel certificates modulo 149. -/
noncomputable def e149x669 : Entry :=
  ⟨((-1155,1260,1440),(-1440,-1680,315),(-1260,765,-1680)),0,0,47⟩
/-- Rotation entry 670 in the panel certificates modulo 149. -/
noncomputable def e149x670 : Entry := ⟨((1155,1260,1440),(1440,-1680,315),(1260,765,-1680)),0,0,50⟩
/-- Rotation entry 671 in the panel certificates modulo 149. -/
noncomputable def e149x671 : Entry := ⟨((1155,1440,1260),(1260,-1680,765),(-1440,-315,1680)),0,0,52⟩
/-- Rotation entry 672 in the panel certificates modulo 149. -/
noncomputable def e149x672 : Entry := ⟨((720,2085,-360),(-2115,720,-60),(60,360,2205)),0,0,54⟩
/-- Rotation entry 673 in the panel certificates modulo 149. -/
noncomputable def e149x673 : Entry := ⟨((480,2160,-315),(2115,-540,-480),(540,195,2160)),0,0,55⟩
/-- Rotation entry 674 in the panel certificates modulo 149. -/
noncomputable def e149x674 : Entry := ⟨((480,2160,315),(-2115,540,-480),(-540,-195,2160)),0,0,56⟩
/-- Rotation entry 675 in the panel certificates modulo 149. -/
noncomputable def e149x675 : Entry := ⟨((540,2160,195),(-2115,480,540),(-480,315,-2160)),0,0,57⟩
/-- Rotation entry 676 in the panel certificates modulo 149. -/
noncomputable def e149x676 : Entry := ⟨((540,2160,-195),(480,-315,-2160),(2115,-480,540)),0,0,58⟩
/-- Rotation entry 677 in the panel certificates modulo 149. -/
noncomputable def e149x677 : Entry := ⟨((-60,2205,-360),(2115,-60,-720),(720,360,2085)),0,0,59⟩
/-- Rotation entry 678 in the panel certificates modulo 149. -/
noncomputable def e149x678 : Entry := ⟨((60,2205,-360),(-2115,-60,-720),(-720,360,2085)),0,0,62⟩
/-- Rotation entry 679 in the panel certificates modulo 149. -/
noncomputable def e149x679 : Entry := ⟨((-540,2160,-195),(-480,-315,-2160),(-2115,-480,540)),0,0,63⟩
/-- Rotation entry 680 in the panel certificates modulo 149. -/
noncomputable def e149x680 : Entry := ⟨((2115,480,540),(-540,2160,195),(-480,-315,2160)),0,0,64⟩
/-- Rotation entry 681 in the panel certificates modulo 149. -/
noncomputable def e149x681 : Entry := ⟨((-480,2160,315),(2115,540,-480),(540,-195,2160)),0,0,65⟩
/-- Rotation entry 682 in the panel certificates modulo 149. -/
noncomputable def e149x682 : Entry := ⟨((-480,2160,-315),(2115,540,480),(-540,195,2160)),0,0,66⟩
/-- Rotation entry 683 in the panel certificates modulo 149. -/
noncomputable def e149x683 : Entry := ⟨((-720,2085,-360),(2115,720,-60),(-60,360,2205)),0,0,67⟩
/-- Rotation entry 684 in the panel certificates modulo 149. -/
noncomputable def e149x684 : Entry := ⟨((2115,720,60),(60,-360,2205),(-720,2085,360)),0,0,68⟩
/-- Rotation entry 685 in the panel certificates modulo 149. -/
noncomputable def e149x685 : Entry := ⟨((-60,-720,2115),(-360,-2085,-720),(-2205,360,60)),0,0,69⟩
/-- Rotation entry 686 in the panel certificates modulo 149. -/
noncomputable def e149x686 : Entry := ⟨((2205,-360,60),(-360,-2085,720),(60,720,2115)),0,0,70⟩
/-- Rotation entry 687 in the panel certificates modulo 149. -/
noncomputable def e149x687 : Entry := ⟨((360,720,2085),(2205,-60,-360),(-60,2115,-720)),0,0,71⟩
/-- Rotation entry 688 in the panel certificates modulo 149. -/
noncomputable def e149x688 : Entry := ⟨((-60,2115,720),(360,720,-2085),(-2205,60,-360)),0,0,72⟩
/-- Rotation entry 689 in the panel certificates modulo 149. -/
noncomputable def e149x689 : Entry := ⟨((60,2115,720),(-360,720,-2085),(2205,60,-360)),0,0,73⟩
/-- Rotation entry 690 in the panel certificates modulo 149. -/
noncomputable def e149x690 : Entry := ⟨((-360,720,2085),(-2205,-60,-360),(60,2115,-720)),0,0,74⟩
/-- Rotation entry 691 in the panel certificates modulo 149. -/
noncomputable def e149x691 : Entry := ⟨((2205,360,60),(60,-720,2115),(-360,2085,720)),0,0,76⟩
/-- Rotation entry 692 in the panel certificates modulo 149. -/
noncomputable def e149x692 : Entry := ⟨((885,1980,540),(-1620,1035,-1140),(1260,-60,-1845)),0,0,79⟩
/-- Rotation entry 693 in the panel certificates modulo 149. -/
noncomputable def e149x693 : Entry :=
  ⟨((-1260,1845,-60),(885,540,-1980),(-1620,-1140,-1035)),0,0,82⟩
/-- Rotation entry 694 in the panel certificates modulo 149. -/
noncomputable def e149x694 : Entry := ⟨((1260,1845,-60),(-885,540,-1980),(1620,-1140,-1035)),0,0,83⟩
/-- Rotation entry 695 in the panel certificates modulo 149. -/
noncomputable def e149x695 : Entry := ⟨((-540,1140,1845),(-885,1620,-1260),(1980,1035,-60)),0,0,85⟩
/-- Rotation entry 696 in the panel certificates modulo 149. -/
noncomputable def e149x696 : Entry := ⟨((-885,1980,540),(1620,1035,-1140),(-1260,-60,-1845)),0,0,86⟩
/-- Rotation entry 697 in the panel certificates modulo 149. -/
noncomputable def e149x697 : Entry := ⟨((1620,885,1260),(1035,-1980,60),(1140,540,-1845)),0,0,87⟩
/-- Rotation entry 698 in the panel certificates modulo 149. -/
noncomputable def e149x698 : Entry := ⟨((1035,60,1980),(1140,-1845,-540),(-1620,-1260,885)),0,0,90⟩
/-- Rotation entry 699 in the panel certificates modulo 149. -/
noncomputable def e149x699 : Entry := ⟨((-1035,60,1980),(-1140,-1845,-540),(1620,-1260,885)),0,0,91⟩
/-- Rotation entry 700 in the panel certificates modulo 149. -/
noncomputable def e149x700 : Entry := ⟨((1980,-885,540),(-1035,-1620,1140),(60,1260,1845)),0,0,93⟩
/-- Rotation entry 701 in the panel certificates modulo 149. -/
noncomputable def e149x701 : Entry := ⟨((-1620,885,1260),(-1035,-1980,60),(-1140,540,-1845)),0,0,94⟩
/-- Rotation entry 702 in the panel certificates modulo 149. -/
noncomputable def e149x702 : Entry := ⟨((-60,1980,1035),(-1845,540,-1140),(-1260,-885,1620)),0,0,96⟩
/-- Rotation entry 703 in the panel certificates modulo 149. -/
noncomputable def e149x703 : Entry := ⟨((1845,60,1260),(-540,-1980,885),(-1140,1035,1620)),0,0,98⟩
/-- Rotation entry 704 in the panel certificates modulo 149. -/
noncomputable def e149x704 : Entry := ⟨((-1845,60,1260),(540,-1980,885),(1140,1035,1620)),0,0,99⟩
/-- Rotation entry 705 in the panel certificates modulo 149. -/
noncomputable def e149x705 : Entry := ⟨((60,1980,1035),(1845,540,-1140),(1260,-885,1620)),0,0,101⟩
/-- Rotation entry 706 in the panel certificates modulo 149. -/
noncomputable def e149x706 : Entry := ⟨((60,1980,-1035),(1260,-885,-1620),(1845,540,1140)),0,0,103⟩
/-- Rotation entry 707 in the panel certificates modulo 149. -/
noncomputable def e149x707 : Entry := ⟨((1845,1140,-540),(1260,-1620,885),(-60,1035,1980)),0,0,106⟩
/-- Rotation entry 708 in the panel certificates modulo 149. -/
noncomputable def e149x708 : Entry := ⟨((-1845,1140,-540),(-1260,-1620,885),(60,1035,1980)),0,0,107⟩
/-- Rotation entry 709 in the panel certificates modulo 149. -/
noncomputable def e149x709 : Entry :=
  ⟨((-60,1980,-1035),(-1260,-885,-1620),(-1845,540,1140)),0,0,110⟩
/-- Rotation entry 710 in the panel certificates modulo 149. -/
noncomputable def e149x710 : Entry := ⟨((1035,1620,1140),(1980,-885,-540),(-60,-1260,1845)),0,0,111⟩
/-- Rotation entry 711 in the panel certificates modulo 149. -/
noncomputable def e149x711 : Entry := ⟨((-1140,540,1845),(1620,-885,1260),(1035,1980,60)),0,0,112⟩
/-- Rotation entry 712 in the panel certificates modulo 149. -/
noncomputable def e149x712 : Entry :=
  ⟨((-1620,1260,885),(-1140,-1845,540),(-1035,60,-1980)),0,0,113⟩
/-- Rotation entry 713 in the panel certificates modulo 149. -/
noncomputable def e149x713 : Entry := ⟨((1980,-540,885),(-1035,-1140,1620),(-60,1845,1260)),0,0,114⟩
/-- Rotation entry 714 in the panel certificates modulo 149. -/
noncomputable def e149x714 : Entry := ⟨((-1980,-540,885),(1035,-1140,1620),(60,1845,1260)),0,0,115⟩
/-- Rotation entry 715 in the panel certificates modulo 149. -/
noncomputable def e149x715 : Entry := ⟨((1620,1260,885),(1140,-1845,540),(1035,60,-1980)),0,0,116⟩
/-- Rotation entry 716 in the panel certificates modulo 149. -/
noncomputable def e149x716 : Entry := ⟨((1140,540,1845),(-1620,-885,1260),(-1035,1980,60)),0,0,117⟩
/-- Rotation entry 717 in the panel certificates modulo 149. -/
noncomputable def e149x717 : Entry :=
  ⟨((-1035,1620,1140),(-1980,-885,-540),(60,-1260,1845)),0,0,118⟩
/-- Rotation entry 718 in the panel certificates modulo 149. -/
noncomputable def e149x718 : Entry :=
  ⟨((-885,1620,1260),(-1980,-1035,-60),(-540,1140,-1845)),0,0,119⟩
/-- Rotation entry 719 in the panel certificates modulo 149. -/
noncomputable def e149x719 : Entry := ⟨((-885,1980,-540),(-1260,-60,1845),(1620,1035,1140)),0,0,120⟩
/-- Rotation entry 720 in the panel certificates modulo 149. -/
noncomputable def e149x720 : Entry := ⟨((885,1980,-540),(1260,-60,1845),(-1620,1035,1140)),0,0,125⟩
/-- Rotation entry 721 in the panel certificates modulo 149. -/
noncomputable def e149x721 : Entry := ⟨((885,1620,1260),(1980,-1035,-60),(540,1140,-1845)),0,0,126⟩
/-- Rotation entry 722 in the panel certificates modulo 149. -/
noncomputable def e149x722 : Entry :=
  ⟨((1140,-675,1800),(-675,-2100,-360),(1800,-360,-1275)),0,0,127⟩
/-- Rotation entry 723 in the panel certificates modulo 149. -/
noncomputable def e149x723 : Entry := ⟨((1140,1800,675),(-1800,1275,-360),(-675,-360,2100)),0,0,130⟩
/-- Rotation entry 724 in the panel certificates modulo 149. -/
noncomputable def e149x724 : Entry := ⟨((1800,1275,-360),(-1140,1800,675),(675,-360,2100)),0,0,131⟩
/-- Rotation entry 725 in the panel certificates modulo 149. -/
noncomputable def e149x725 : Entry :=
  ⟨((-675,2100,-360),(-1140,-675,-1800),(-1800,-360,1275)),0,0,135⟩
/-- Rotation entry 726 in the panel certificates modulo 149. -/
noncomputable def e149x726 : Entry := ⟨((675,2100,-360),(1140,-675,-1800),(1800,-360,1275)),0,0,138⟩
/-- Rotation entry 727 in the panel certificates modulo 149. -/
noncomputable def e149x727 : Entry := ⟨((-360,2100,675),(1800,675,-1140),(1275,-360,1800)),0,0,140⟩
/-- Rotation entry 728 in the panel certificates modulo 149. -/
noncomputable def e149x728 : Entry := ⟨((-1275,1800,360),(360,675,-2100),(1800,1140,675)),0,0,141⟩
/-- Rotation entry 729 in the panel certificates modulo 149. -/
noncomputable def e149x729 : Entry :=
  ⟨((-1800,675,1140),(-360,-2100,675),(-1275,-360,-1800)),0,0,142⟩
/-- Rotation entry 730 in the panel certificates modulo 149. -/
noncomputable def e149x730 : Entry := ⟨((1275,1800,360),(-360,675,-2100),(-1800,1140,675)),0,0,144⟩
/-- Rotation entry 731 in the panel certificates modulo 149. -/
noncomputable def e149x731 : Entry := ⟨((360,2100,675),(-1800,675,-1140),(-1275,-360,1800)),0,0,145⟩
/-- Rotation entry 732 in the panel certificates modulo 149. -/
noncomputable def e149x732 : Entry := ⟨((-2100,675,360),(360,1800,-1275),(675,1140,1800)),0,0,147⟩
/-- Rotation entry 733 in the panel certificates modulo 149. -/
noncomputable def e149x733 : Entry := ⟨((-360,1275,1800),(-2100,360,-675),(675,1800,-1140)),0,0,148⟩
/-- Rotation entry 734 in the panel certificates modulo 149. -/
noncomputable def e149x734 : Entry := ⟨((360,1275,1800),(2100,360,-675),(-675,1800,-1140)),0,0,149⟩
/-- Rotation entry 735 in the panel certificates modulo 149. -/
noncomputable def e149x735 : Entry := ⟨((-675,1140,1800),(-360,1800,-1275),(2100,675,360)),0,0,150⟩
/-- Rotation entry 736 in the panel certificates modulo 149. -/
noncomputable def e149x736 : Entry := ⟨((790,1870,-935),(935,-1210,-1630),(1870,-185,1210)),1,0,2⟩
/-- Rotation entry 737 in the panel certificates modulo 149. -/
noncomputable def e149x737 : Entry := ⟨((910,-1145,1690),(1990,910,-455),(-455,1690,1390)),1,0,7⟩
/-- Rotation entry 738 in the panel certificates modulo 149. -/
noncomputable def e149x738 : Entry := ⟨((-1390,-265,1730),(-1030,1910,-535),(1415,1130,1310)),1,0,8⟩
/-- Rotation entry 739 in the panel certificates modulo 149. -/
noncomputable def e149x739 : Entry := ⟨((-190,1655,1490),(-1145,1210,-1490),(1910,890,-745)),1,0,9⟩
/-- Rotation entry 740 in the panel certificates modulo 149. -/
noncomputable def e149x740 : Entry := ⟨((1145,-190,1910),(1210,-1655,-890),(1490,1490,-745)),1,0,19⟩
/-- Rotation entry 741 in the panel certificates modulo 149. -/
noncomputable def e149x741 : Entry := ⟨((190,2215,-230),(-430,-190,-2185),(2185,-230,-410)),1,0,23⟩
/-- Rotation entry 742 in the panel certificates modulo 149. -/
noncomputable def e149x742 : Entry := ⟨((-610,-25,2150),(-850,-2050,-265),(-1975,890,-550)),1,0,33⟩
/-- Rotation entry 743 in the panel certificates modulo 149. -/
noncomputable def e149x743 : Entry :=
  ⟨((-55,-790,2090),(-1810,-1210,-505),(1310,-1705,-610)),1,0,34⟩
/-- Rotation entry 744 in the panel certificates modulo 149. -/
noncomputable def e149x744 : Entry := ⟨((2050,850,265),(-25,-610,2150),(-890,1975,550)),1,0,44⟩
/-- Rotation entry 745 in the panel certificates modulo 149. -/
noncomputable def e149x745 : Entry := ⟨((265,2050,850),(-550,890,-1975),(-2150,25,610)),1,0,49⟩
/-- Rotation entry 746 in the panel certificates modulo 149. -/
noncomputable def e149x746 : Entry := ⟨((-950,1750,1015),(-1225,-1390,1250),(1610,-25,1550)),1,0,53⟩
/-- Rotation entry 747 in the panel certificates modulo 149. -/
noncomputable def e149x747 : Entry :=
  ⟨((1130,1310,1415),(1910,-535,-1030),(-265,1730,-1390)),1,0,60⟩
/-- Rotation entry 748 in the panel certificates modulo 149. -/
noncomputable def e149x748 : Entry := ⟨((-745,1910,890),(1490,1145,-1210),(1490,-190,1655)),1,0,77⟩
/-- Rotation entry 749 in the panel certificates modulo 149. -/
noncomputable def e149x749 : Entry := ⟨((1975,610,850),(-550,2150,-265),(-890,25,2050)),1,0,80⟩
/-- Rotation entry 750 in the panel certificates modulo 149. -/
noncomputable def e149x750 : Entry := ⟨((2090,185,770),(430,-2090,-665),(-665,-770,1990)),1,0,81⟩
/-- Rotation entry 751 in the panel certificates modulo 149. -/
noncomputable def e149x751 : Entry :=
  ⟨((-1390,1625,650),(650,1250,-1735),(-1625,-890,-1250)),1,0,88⟩
/-- Rotation entry 752 in the panel certificates modulo 149. -/
noncomputable def e149x752 : Entry := ⟨((10,2170,535),(-935,490,-1970),(-2030,-215,910)),1,0,89⟩
/-- Rotation entry 753 in the panel certificates modulo 149. -/
noncomputable def e149x753 : Entry := ⟨((-1015,1970,290),(-70,290,-2215),(-1990,-1015,-70)),1,0,92⟩
/-- Rotation entry 754 in the panel certificates modulo 149. -/
noncomputable def e149x754 : Entry := ⟨((185,770,2090),(770,-1990,665),(2090,665,-430)),1,0,97⟩
/-- Rotation entry 755 in the panel certificates modulo 149. -/
noncomputable def e149x755 : Entry := ⟨((1250,1625,890),(1735,-650,-1250),(650,-1390,1625)),1,0,105⟩
/-- Rotation entry 756 in the panel certificates modulo 149. -/
noncomputable def e149x756 : Entry := ⟨((-490,935,1970),(-2170,-10,-535),(215,2030,-910)),1,0,108⟩
/-- Rotation entry 757 in the panel certificates modulo 149. -/
noncomputable def e149x757 : Entry := ⟨((1975,850,610),(890,-2050,-25),(-550,-265,2150)),1,0,122⟩
/-- Rotation entry 758 in the panel certificates modulo 149. -/
noncomputable def e149x758 : Entry := ⟨((910,1930,-665),(-1865,490,-1130),(-830,1015,1810)),1,0,129⟩
/-- Rotation entry 759 in the panel certificates modulo 149. -/
noncomputable def e149x759 : Entry :=
  ⟨((1270,-1385,1210),(-1735,-1390,230),(-610,1070,1865)),1,0,134⟩
/-- Rotation entry 760 in the panel certificates modulo 149. -/
noncomputable def e149x760 : Entry := ⟨((2030,-10,935),(910,535,-1970),(-215,2170,490)),1,0,136⟩
/-- Rotation entry 761 in the panel certificates modulo 149. -/
noncomputable def e149x761 : Entry := ⟨((-535,-910,1970),(-2170,215,-490),(-10,2030,935)),1,0,139⟩
/-- Rotation entry 762 in the panel certificates modulo 149. -/
noncomputable def e149x762 : Entry := ⟨((1385,290,1730),(-1690,-370,1415),(470,-2185,-10)),1,0,146⟩
/-- Rotation entry 763 in the panel certificates modulo 149. -/
noncomputable def e149x763 : Entry := ⟨((1390,-265,1730),(1030,1910,-535),(-1415,1130,1310)),4,0,1⟩
/-- Rotation entry 764 in the panel certificates modulo 149. -/
noncomputable def e149x764 : Entry := ⟨((-910,-1145,1690),(-1990,910,-455),(455,1690,1390)),4,0,2⟩
/-- Rotation entry 765 in the panel certificates modulo 149. -/
noncomputable def e149x765 : Entry :=
  ⟨((-1145,-190,1910),(-1210,-1655,-890),(-1490,1490,-745)),4,0,14⟩
/-- Rotation entry 766 in the panel certificates modulo 149. -/
noncomputable def e149x766 : Entry := ⟨((55,-790,2090),(1810,-1210,-505),(-1310,-1705,-610)),4,0,23⟩
/-- Rotation entry 767 in the panel certificates modulo 149. -/
noncomputable def e149x767 : Entry := ⟨((610,-25,2150),(850,-2050,-265),(1975,890,-550)),4,0,24⟩
/-- Rotation entry 768 in the panel certificates modulo 149. -/
noncomputable def e149x768 : Entry :=
  ⟨((265,1910,1130),(-1730,-535,1310),(-1390,1030,-1415)),4,0,33⟩
/-- Rotation entry 769 in the panel certificates modulo 149. -/
noncomputable def e149x769 : Entry := ⟨((-190,2215,-230),(430,-190,-2185),(-2185,-230,-410)),4,0,34⟩
/-- Rotation entry 770 in the panel certificates modulo 149. -/
noncomputable def e149x770 : Entry := ⟨((-190,430,2185),(2215,-190,230),(-230,-2185,410)),4,0,44⟩
/-- Rotation entry 771 in the panel certificates modulo 149. -/
noncomputable def e149x771 : Entry := ⟨((185,1210,1870),(-1870,-935,790),(-1210,1630,-935)),4,0,60⟩
/-- Rotation entry 772 in the panel certificates modulo 149. -/
noncomputable def e149x772 : Entry :=
  ⟨((-1130,1310,1415),(-1910,-535,-1030),(265,1730,-1390)),4,0,61⟩
/-- Rotation entry 773 in the panel certificates modulo 149. -/
noncomputable def e149x773 : Entry :=
  ⟨((-1390,-455,1690),(-455,-1990,-910),(1690,-910,1145)),4,0,75⟩
/-- Rotation entry 774 in the panel certificates modulo 149. -/
noncomputable def e149x774 : Entry := ⟨((745,1910,890),(-1490,1145,-1210),(-1490,-190,1655)),4,0,77⟩
/-- Rotation entry 775 in the panel certificates modulo 149. -/
noncomputable def e149x775 : Entry := ⟨((-1730,-10,1415),(-290,-2185,-370),(1385,-470,1690)),4,0,80⟩
/-- Rotation entry 776 in the panel certificates modulo 149. -/
noncomputable def e149x776 : Entry :=
  ⟨((1610,-410,1495),(910,-1495,-1390),(-1255,-1610,910)),4,0,81⟩
/-- Rotation entry 777 in the panel certificates modulo 149. -/
noncomputable def e149x777 : Entry := ⟨((-2090,185,770),(-430,-2090,-665),(665,-770,1990)),4,0,84⟩
/-- Rotation entry 778 in the panel certificates modulo 149. -/
noncomputable def e149x778 : Entry := ⟨((610,2090,-505),(1705,-790,-1210),(-1310,-55,-1810)),4,0,88⟩
/-- Rotation entry 779 in the panel certificates modulo 149. -/
noncomputable def e149x779 : Entry := ⟨((1015,1970,290),(70,290,-2215),(1990,-1015,-70)),4,0,89⟩
/-- Rotation entry 780 in the panel certificates modulo 149. -/
noncomputable def e149x780 : Entry := ⟨((-10,2170,535),(935,490,-1970),(2030,-215,910)),4,0,92⟩
/-- Rotation entry 781 in the panel certificates modulo 149. -/
noncomputable def e149x781 : Entry := ⟨((-185,770,2090),(-770,-1990,665),(-2090,665,-430)),4,0,100⟩
/-- Rotation entry 782 in the panel certificates modulo 149. -/
noncomputable def e149x782 : Entry := ⟨((490,935,1970),(2170,-10,-535),(-215,2030,-910)),4,0,105⟩
/-- Rotation entry 783 in the panel certificates modulo 149. -/
noncomputable def e149x783 : Entry :=
  ⟨((-1250,1625,890),(-1735,-650,-1250),(-650,-1390,1625)),4,0,108⟩
/-- Rotation entry 784 in the panel certificates modulo 149. -/
noncomputable def e149x784 : Entry := ⟨((-1975,850,610),(-890,-2050,-25),(550,-265,2150)),4,0,123⟩
/-- Rotation entry 785 in the panel certificates modulo 149. -/
noncomputable def e149x785 : Entry := ⟨((-910,1930,-665),(1865,490,-1130),(830,1015,1810)),4,0,132⟩
/-- Rotation entry 786 in the panel certificates modulo 149. -/
noncomputable def e149x786 : Entry := ⟨((-2030,935,-10),(910,1970,-535),(215,490,2170)),4,0,134⟩
/-- Rotation entry 787 in the panel certificates modulo 149. -/
noncomputable def e149x787 : Entry := ⟨((-2030,-10,935),(-910,535,-1970),(215,2170,490)),4,0,137⟩
/-- Rotation entry 788 in the panel certificates modulo 149. -/
noncomputable def e149x788 : Entry := ⟨((1690,-370,1415),(-1385,290,1730),(470,2185,10)),4,0,139⟩
/-- Rotation entry 789 in the panel certificates modulo 149. -/
noncomputable def e149x789 : Entry := ⟨((535,-910,1970),(2170,215,-490),(10,2030,935)),4,0,146⟩
/-- Rotation entry 790 in the panel certificates modulo 149. -/
noncomputable def e149x790 : Entry := ⟨((2085,-720,360),(720,1221,-1728),(360,1728,1371)),0,6,7⟩
/-- Rotation entry 791 in the panel certificates modulo 149. -/
noncomputable def e149x791 : Entry := ⟨((-1260,459,1788),(-765,-2100,0),(1680,-612,1341)),0,6,9⟩
/-- Rotation entry 792 in the panel certificates modulo 149. -/
noncomputable def e149x792 : Entry := ⟨((-2160,315,480),(315,-912,2016),(480,2016,837)),0,6,14⟩
/-- Rotation entry 793 in the panel certificates modulo 149. -/
noncomputable def e149x793 : Entry := ⟨((2160,315,480),(-315,-912,2016),(-480,2016,837)),0,6,19⟩
/-- Rotation entry 794 in the panel certificates modulo 149. -/
noncomputable def e149x794 : Entry := ⟨((-1845,588,1116),(60,2016,-963),(1260,765,1680)),0,6,49⟩
/-- Rotation entry 795 in the panel certificates modulo 149. -/
noncomputable def e149x795 : Entry := ⟨((1845,1236,252),(60,360,-2205),(1260,-1827,-264)),0,6,53⟩
/-- Rotation entry 796 in the panel certificates modulo 149. -/
noncomputable def e149x796 : Entry := ⟨((1845,-252,1236),(-1260,-264,1827),(60,2205,360)),0,6,61⟩
/-- Rotation entry 797 in the panel certificates modulo 149. -/
noncomputable def e149x797 : Entry := ⟨((-60,720,2115),(1980,-963,384),(1035,1884,-612)),0,6,75⟩
/-- Rotation entry 798 in the panel certificates modulo 149. -/
noncomputable def e149x798 : Entry := ⟨((2115,708,-144),(540,-1845,-1140),(480,-1044,1917)),0,6,123⟩
/-- Rotation entry 799 in the panel certificates modulo 149. -/
noncomputable def e149x799 : Entry :=
  ⟨((-1070,1858,631),(1390,1225,-1250),(-1385,-206,-1742)),1,6,1⟩
/-- Rotation entry 800 in the panel certificates modulo 149. -/
noncomputable def e149x800 : Entry := ⟨((-1490,1438,841),(-1490,-1655,190),(745,-434,2062)),1,6,78⟩
/-- Rotation entry 801 in the panel certificates modulo 149. -/
noncomputable def e149x801 : Entry := ⟨((910,1495,1390),(-535,-1294,1742),(1970,-1042,-169)),1,6,84⟩
/-- Rotation entry 802 in the panel certificates modulo 149. -/
noncomputable def e149x802 : Entry :=
  ⟨((-265,2150,-550),(-1910,-503,-1046),(-1130,346,1897)),1,6,100⟩
/-- Rotation entry 803 in the panel certificates modulo 149. -/
noncomputable def e149x803 : Entry := ⟨((1735,-230,1390),(1250,-766,-1687),(650,2087,-466)),1,6,137⟩
/-- Rotation entry 804 in the panel certificates modulo 149. -/
noncomputable def e149x804 : Entry := ⟨((1070,1858,631),(-1390,1225,-1250),(1385,-206,-1742)),4,6,8⟩
/-- Rotation entry 805 in the panel certificates modulo 149. -/
noncomputable def e149x805 : Entry := ⟨((1490,1438,841),(1490,-1655,190),(-745,-434,2062)),4,6,78⟩
/-- Rotation entry 806 in the panel certificates modulo 149. -/
noncomputable def e149x806 : Entry := ⟨((265,2150,-550),(1910,-503,-1046),(1130,346,1897)),4,6,97⟩
/-- Rotation entry 807 in the panel certificates modulo 149. -/
noncomputable def e149x807 : Entry :=
  ⟨((-1735,-230,1390),(-1250,-766,-1687),(-650,2087,-466)),4,6,136⟩
/-- Rotation entry 808 in the panel certificates modulo 149. -/
noncomputable def e149x808 : Entry := ⟨((0,-1341,1788),(0,-1788,-1341),(2235,0,0)),0,6,0⟩
/-- Rotation entry 809 in the panel certificates modulo 149. -/
noncomputable def e149x809 : Entry := ⟨((480,540,2115),(-2160,-195,540),(-315,2160,-480)),0,0,22⟩
/-- Rotation entry 810 in the panel certificates modulo 149. -/
noncomputable def e149x810 : Entry := ⟨((2160,540,-195),(-480,2115,540),(315,-480,2160)),0,0,28⟩
/-- Rotation entry 811 in the panel certificates modulo 149. -/
noncomputable def e149x811 : Entry := ⟨((765,1680,1260),(-1680,-315,1440),(1260,-1440,1155)),0,0,44⟩
/-- Rotation entry 812 in the panel certificates modulo 149. -/
noncomputable def e149x812 : Entry := ⟨((-2115,480,540),(540,2160,195),(480,-315,2160)),0,0,57⟩
/-- Rotation entry 813 in the panel certificates modulo 149. -/
noncomputable def e149x813 : Entry := ⟨((2205,-60,-360),(60,-2115,720),(360,720,2085)),0,0,71⟩
/-- Rotation entry 814 in the panel certificates modulo 149. -/
noncomputable def e149x814 : Entry := ⟨((-60,720,2115),(-360,2085,-720),(2205,360,-60)),0,0,75⟩
/-- Rotation entry 815 in the panel certificates modulo 149. -/
noncomputable def e149x815 : Entry := ⟨((60,-720,2115),(360,-2085,-720),(2205,360,60)),0,0,76⟩
/-- Rotation entry 816 in the panel certificates modulo 149. -/
noncomputable def e149x816 : Entry := ⟨((-1140,1620,1035),(1845,1260,60),(540,-885,1980)),0,0,104⟩
/-- Rotation entry 817 in the panel certificates modulo 149. -/
noncomputable def e149x817 : Entry := ⟨((-60,1035,1980),(1845,1140,-540),(-1260,1620,-885)),0,0,106⟩
/-- Rotation entry 818 in the panel certificates modulo 149. -/
noncomputable def e149x818 : Entry := ⟨((60,1035,1980),(-1845,1140,-540),(1260,1620,-885)),0,0,107⟩
/-- Rotation entry 819 in the panel certificates modulo 149. -/
noncomputable def e149x819 : Entry :=
  ⟨((360,-1275,1800),(-675,-1800,-1140),(2100,-360,-675)),0,0,129⟩
/-- Rotation entry 820 in the panel certificates modulo 149. -/
noncomputable def e149x820 : Entry :=
  ⟨((-360,-1275,1800),(675,-1800,-1140),(-2100,-360,-675)),0,0,132⟩
/-- Rotation entry 821 in the panel certificates modulo 149. -/
noncomputable def e149x821 : Entry :=
  ⟨((-1140,-675,1800),(675,-2100,-360),(-1800,-360,-1275)),0,0,134⟩
/-- Rotation entry 822 in the panel certificates modulo 149. -/
noncomputable def e149x822 : Entry := ⟨((1800,-1275,-360),(1140,1800,-675),(675,360,2100)),0,0,136⟩
/-- Rotation entry 823 in the panel certificates modulo 149. -/
noncomputable def e149x823 : Entry := ⟨((675,1140,1800),(360,1800,-1275),(-2100,675,360)),0,0,147⟩
/-- Rotation entry 824 in the panel certificates modulo 149. -/
noncomputable def e149x824 : Entry := ⟨((890,-745,1910),(1210,-1490,-1145),(1655,1490,-190)),1,0,11⟩
/-- Rotation entry 825 in the panel certificates modulo 149. -/
noncomputable def e149x825 : Entry :=
  ⟨((-1015,1550,1250),(-1750,-25,-1390),(-950,-1610,1225)),1,0,17⟩
/-- Rotation entry 826 in the panel certificates modulo 149. -/
noncomputable def e149x826 : Entry := ⟨((430,190,2185),(2185,-230,-410),(190,2215,-230)),1,0,23⟩
/-- Rotation entry 827 in the panel certificates modulo 149. -/
noncomputable def e149x827 : Entry :=
  ⟨((-535,1730,1310),(-1910,265,-1130),(-1030,-1390,1415)),1,0,38⟩
/-- Rotation entry 828 in the panel certificates modulo 149. -/
noncomputable def e149x828 : Entry :=
  ⟨((-950,1015,1750),(-1610,-1550,25),(-1225,1250,-1390)),1,0,59⟩
/-- Rotation entry 829 in the panel certificates modulo 149. -/
noncomputable def e149x829 : Entry := ⟨((-1145,910,1690),(910,1990,-455),(-1690,455,-1390)),1,0,68⟩
/-- Rotation entry 830 in the panel certificates modulo 149. -/
noncomputable def e149x830 : Entry := ⟨((910,-2030,-215),(-1970,-935,490),(535,10,2170)),1,0,79⟩
/-- Rotation entry 831 in the panel certificates modulo 149. -/
noncomputable def e149x831 : Entry := ⟨((2215,-290,70),(-290,-1970,1015),(70,1015,1990)),1,0,82⟩
/-- Rotation entry 832 in the panel certificates modulo 149. -/
noncomputable def e149x832 : Entry := ⟨((790,1705,1210),(-55,1310,-1810),(-2090,610,505)),1,0,86⟩
/-- Rotation entry 833 in the panel certificates modulo 149. -/
noncomputable def e149x833 : Entry := ⟨((-265,-550,2150),(-850,-1975,-610),(-2050,890,-25)),1,0,103⟩
/-- Rotation entry 834 in the panel certificates modulo 149. -/
noncomputable def e149x834 : Entry := ⟨((-215,-2030,910),(2170,10,535),(-490,935,1970)),1,0,108⟩
/-- Rotation entry 835 in the panel certificates modulo 149. -/
noncomputable def e149x835 : Entry := ⟨((1390,910,1495),(910,1255,-1610),(1495,-1610,-410)),1,0,112⟩
/-- Rotation entry 836 in the panel certificates modulo 149. -/
noncomputable def e149x836 : Entry := ⟨((-1390,650,1625),(650,-1735,1250),(1625,1250,890)),1,0,114⟩
/-- Rotation entry 837 in the panel certificates modulo 149. -/
noncomputable def e149x837 : Entry :=
  ⟨((-1255,-910,1610),(-1610,1495,-410),(910,1390,1495)),1,0,119⟩
/-- Rotation entry 838 in the panel certificates modulo 149. -/
noncomputable def e149x838 : Entry := ⟨((1810,-830,1015),(-1130,-1865,490),(-665,910,1930)),1,0,135⟩
/-- Rotation entry 839 in the panel certificates modulo 149. -/
noncomputable def e149x839 : Entry :=
  ⟨((1735,-230,1390),(1270,1210,-1385),(610,-1865,-1070)),1,0,137⟩
/-- Rotation entry 840 in the panel certificates modulo 149. -/
noncomputable def e149x840 : Entry :=
  ⟨((-1015,-1810,830),(490,-1130,-1865),(1930,-665,910)),1,0,141⟩
/-- Rotation entry 841 in the panel certificates modulo 149. -/
noncomputable def e149x841 : Entry := ⟨((36,885,2052),(573,1980,-864),(-2160,540,-195)),0,3,29⟩
/-- Rotation entry 842 in the panel certificates modulo 149. -/
noncomputable def e149x842 : Entry := ⟨((588,-1845,1116),(2016,60,-963),(-765,-1260,-1680)),0,3,42⟩
/-- Rotation entry 843 in the panel certificates modulo 149. -/
noncomputable def e149x843 : Entry := ⟨((-1548,-480,1539),(-60,-2115,-720),(1611,-540,1452)),0,3,73⟩
/-- Rotation entry 844 in the panel certificates modulo 149. -/
noncomputable def e149x844 : Entry := ⟨((1845,1140,540),(972,-675,-1896),(-804,1800,-1053)),0,3,100⟩
/-- Rotation entry 845 in the panel certificates modulo 149. -/
noncomputable def e149x845 : Entry :=
  ⟨((-1059,-1260,1512),(-1512,1620,291),(-1260,-885,-1620)),0,3,110⟩
/-- Rotation entry 846 in the panel certificates modulo 149. -/
noncomputable def e149x846 : Entry :=
  ⟨((1800,-360,1275),(144,-2085,-792),(-1317,-720,1656)),0,3,138⟩
/-- Rotation entry 847 in the panel certificates modulo 149. -/
noncomputable def e149x847 : Entry :=
  ⟨((477,1620,1464),(1236,1035,-1548),(-1800,1140,-675)),0,3,146⟩
/-- Rotation entry 848 in the panel certificates modulo 149. -/
noncomputable def e149x848 : Entry := ⟨((360,2205,60),(2085,-360,720),(720,-60,-2115)),0,0,5⟩
/-- Rotation entry 849 in the panel certificates modulo 149. -/
noncomputable def e149x849 : Entry := ⟨((-2100,765,0),(765,2100,0),(0,0,2235)),0,0,9⟩
/-- Rotation entry 850 in the panel certificates modulo 149. -/
noncomputable def e149x850 : Entry :=
  ⟨((-1680,315,1440),(-1260,-1440,-1155),(-765,1680,-1260)),0,0,38⟩
/-- Rotation entry 851 in the panel certificates modulo 149. -/
noncomputable def e149x851 : Entry := ⟨((765,1680,-1260),(1680,315,1440),(-1260,1440,1155)),0,0,43⟩
/-- Rotation entry 852 in the panel certificates modulo 149. -/
noncomputable def e149x852 : Entry := ⟨((765,1680,1260),(1260,-1440,1155),(-1680,-315,1440)),0,0,44⟩
/-- Rotation entry 853 in the panel certificates modulo 149. -/
noncomputable def e149x853 : Entry := ⟨((-2115,720,60),(-60,-360,2205),(720,2085,360)),0,0,53⟩
/-- Rotation entry 854 in the panel certificates modulo 149. -/
noncomputable def e149x854 : Entry := ⟨((-540,2160,195),(2115,480,540),(480,315,-2160)),0,0,64⟩
/-- Rotation entry 855 in the panel certificates modulo 149. -/
noncomputable def e149x855 : Entry := ⟨((-2205,360,60),(-60,-720,2115),(360,2085,720)),0,0,69⟩
/-- Rotation entry 856 in the panel certificates modulo 149. -/
noncomputable def e149x856 : Entry := ⟨((-2205,-360,60),(360,-2085,720),(-60,720,2115)),0,0,75⟩
/-- Rotation entry 857 in the panel certificates modulo 149. -/
noncomputable def e149x857 : Entry := ⟨((540,1140,1845),(885,1620,-1260),(-1980,1035,-60)),0,0,80⟩
/-- Rotation entry 858 in the panel certificates modulo 149. -/
noncomputable def e149x858 : Entry := ⟨((-1980,-885,540),(1035,-1620,1140),(-60,1260,1845)),0,0,88⟩
/-- Rotation entry 859 in the panel certificates modulo 149. -/
noncomputable def e149x859 : Entry := ⟨((-1800,1275,-360),(1140,1800,675),(-675,-360,2100)),0,0,130⟩
/-- Rotation entry 860 in the panel certificates modulo 149. -/
noncomputable def e149x860 : Entry := ⟨((-1140,1800,675),(1800,1275,-360),(-675,360,-2100)),0,0,131⟩
/-- Rotation entry 861 in the panel certificates modulo 149. -/
noncomputable def e149x861 : Entry := ⟨((1800,675,1140),(360,-2100,675),(1275,-360,-1800)),0,0,143⟩
/-- Rotation entry 862 in the panel certificates modulo 149. -/
noncomputable def e149x862 : Entry := ⟨((2100,675,360),(-360,1800,-1275),(-675,1140,1800)),0,0,150⟩
/-- Rotation entry 863 in the panel certificates modulo 149. -/
noncomputable def e149x863 : Entry := ⟨((-265,1910,1130),(1730,-535,1310),(1390,1030,-1415)),1,0,24⟩
/-- Rotation entry 864 in the panel certificates modulo 149. -/
noncomputable def e149x864 : Entry := ⟨((190,430,2185),(-2215,-190,230),(230,-2185,410)),1,0,37⟩
/-- Rotation entry 865 in the panel certificates modulo 149. -/
noncomputable def e149x865 : Entry := ⟨((-185,1210,1870),(1870,-935,790),(1210,1630,-935)),1,0,61⟩
/-- Rotation entry 866 in the panel certificates modulo 149. -/
noncomputable def e149x866 : Entry := ⟨((1390,-455,1690),(455,-1990,-910),(-1690,-910,1145)),1,0,70⟩
/-- Rotation entry 867 in the panel certificates modulo 149. -/
noncomputable def e149x867 : Entry :=
  ⟨((-1610,-410,1495),(-910,-1495,-1390),(1255,-1610,910)),1,0,84⟩
/-- Rotation entry 868 in the panel certificates modulo 149. -/
noncomputable def e149x868 : Entry := ⟨((1730,-10,1415),(290,-2185,-370),(-1385,-470,1690)),1,0,85⟩
/-- Rotation entry 869 in the panel certificates modulo 149. -/
noncomputable def e149x869 : Entry :=
  ⟨((-610,2090,-505),(-1705,-790,-1210),(1310,-55,-1810)),1,0,93⟩
/-- Rotation entry 870 in the panel certificates modulo 149. -/
noncomputable def e149x870 : Entry := ⟨((2030,935,-10),(-910,1970,-535),(-215,490,2170)),1,0,127⟩
/-- Rotation entry 871 in the panel certificates modulo 149. -/
noncomputable def e149x871 : Entry := ⟨((-1690,-370,1415),(1385,290,1730),(-470,2185,10)),1,0,146⟩
/-- Rotation entry 872 in the panel certificates modulo 149. -/
noncomputable def e149x872 : Entry :=
  ⟨((-790,1870,-935),(-935,-1210,-1630),(-1870,-185,1210)),4,0,7⟩
/-- Rotation entry 873 in the panel certificates modulo 149. -/
noncomputable def e149x873 : Entry := ⟨((190,1655,1490),(1145,1210,-1490),(-1910,890,-745)),4,0,12⟩
/-- Rotation entry 874 in the panel certificates modulo 149. -/
noncomputable def e149x874 : Entry := ⟨((-2050,850,265),(25,-610,2150),(890,1975,550)),4,0,37⟩
/-- Rotation entry 875 in the panel certificates modulo 149. -/
noncomputable def e149x875 : Entry := ⟨((-265,2050,850),(550,890,-1975),(2150,25,610)),4,0,48⟩
/-- Rotation entry 876 in the panel certificates modulo 149. -/
noncomputable def e149x876 : Entry := ⟨((950,1750,1015),(1225,-1390,1250),(-1610,-25,1550)),4,0,68⟩
/-- Rotation entry 877 in the panel certificates modulo 149. -/
noncomputable def e149x877 : Entry := ⟨((-1975,610,850),(550,2150,-265),(890,25,2050)),4,0,85⟩
/-- Rotation entry 878 in the panel certificates modulo 149. -/
noncomputable def e149x878 : Entry := ⟨((1390,1625,650),(-650,1250,-1735),(1625,-890,-1250)),4,0,93⟩
/-- Rotation entry 879 in the panel certificates modulo 149. -/
noncomputable def e149x879 : Entry :=
  ⟨((-1270,-1385,1210),(1735,-1390,230),(610,1070,1865)),4,0,127⟩
/-- Rotation entry 880 in the panel certificates modulo 149. -/
noncomputable def e149x880 : Entry := ⟨((-1385,290,1730),(1690,-370,1415),(-470,-2185,-10)),4,0,139⟩
/-- Rotation entry 881 in the panel certificates modulo 149. -/
noncomputable def e149x881 : Entry := ⟨((-2085,-720,360),(-720,1221,-1728),(-360,1728,1371)),0,6,2⟩
/-- Rotation entry 882 in the panel certificates modulo 149. -/
noncomputable def e149x882 : Entry := ⟨((1260,459,1788),(765,-2100,0),(-1680,-612,1341)),0,6,12⟩
/-- Rotation entry 883 in the panel certificates modulo 149. -/
noncomputable def e149x883 : Entry := ⟨((1845,588,1116),(-60,2016,-963),(-1260,765,1680)),0,6,48⟩
/-- Rotation entry 884 in the panel certificates modulo 149. -/
noncomputable def e149x884 : Entry := ⟨((-1845,-252,1236),(1260,-264,1827),(-60,2205,360)),0,6,60⟩
/-- Rotation entry 885 in the panel certificates modulo 149. -/
noncomputable def e149x885 : Entry := ⟨((-1845,1236,252),(-60,360,-2205),(-1260,-1827,-264)),0,6,68⟩
/-- Rotation entry 886 in the panel certificates modulo 149. -/
noncomputable def e149x886 : Entry := ⟨((60,720,2115),(-1980,-963,384),(-1035,1884,-612)),0,6,70⟩
/-- Rotation entry 887 in the panel certificates modulo 149. -/
noncomputable def e149x887 : Entry :=
  ⟨((-2115,708,-144),(-540,-1845,-1140),(-480,-1044,1917)),0,6,122⟩
/-- Rotation entry 888 in the panel certificates modulo 149. -/
noncomputable def e149x888 : Entry :=
  ⟨((-910,1495,1390),(535,-1294,1742),(-1970,-1042,-169)),4,6,81⟩
/-- Rotation entry 889 in the panel certificates modulo 149. -/
noncomputable def e149x889 : Entry := ⟨((0,-1341,1788),(0,-1788,-1341),(-2235,0,0)),0,6,0⟩
/-- Rotation entry 890 in the panel certificates modulo 149. -/
noncomputable def e149x890 : Entry := ⟨((-2160,540,-195),(480,2115,540),(-315,-480,2160)),0,0,29⟩
/-- Rotation entry 891 in the panel certificates modulo 149. -/
noncomputable def e149x891 : Entry := ⟨((-480,540,2115),(2160,-195,540),(315,2160,-480)),0,0,35⟩
/-- Rotation entry 892 in the panel certificates modulo 149. -/
noncomputable def e149x892 : Entry :=
  ⟨((-765,1680,1260),(1680,-315,1440),(-1260,-1440,1155)),0,0,37⟩
/-- Rotation entry 893 in the panel certificates modulo 149. -/
noncomputable def e149x893 : Entry := ⟨((60,720,2115),(360,2085,-720),(-2205,360,-60)),0,0,70⟩
/-- Rotation entry 894 in the panel certificates modulo 149. -/
noncomputable def e149x894 : Entry := ⟨((-2205,-60,-360),(-60,-2115,720),(-360,720,2085)),0,0,74⟩
/-- Rotation entry 895 in the panel certificates modulo 149. -/
noncomputable def e149x895 : Entry := ⟨((1140,1620,1035),(-1845,1260,60),(-540,-885,1980)),0,0,109⟩
/-- Rotation entry 896 in the panel certificates modulo 149. -/
noncomputable def e149x896 : Entry := ⟨((-1140,1800,675),(1800,1275,-360),(675,-360,2100)),0,0,131⟩
/-- Rotation entry 897 in the panel certificates modulo 149. -/
noncomputable def e149x897 : Entry :=
  ⟨((-1800,-1275,-360),(-1140,1800,-675),(-675,360,2100)),0,0,137⟩
/-- Rotation entry 898 in the panel certificates modulo 149. -/
noncomputable def e149x898 : Entry :=
  ⟨((-890,-745,1910),(-1210,-1490,-1145),(-1655,1490,-190)),4,0,10⟩
/-- Rotation entry 899 in the panel certificates modulo 149. -/
noncomputable def e149x899 : Entry := ⟨((1015,1550,1250),(1750,-25,-1390),(950,-1610,1225)),4,0,16⟩
/-- Rotation entry 900 in the panel certificates modulo 149. -/
noncomputable def e149x900 : Entry := ⟨((-430,190,2185),(-2185,-230,-410),(-190,2215,-230)),4,0,34⟩
/-- Rotation entry 901 in the panel certificates modulo 149. -/
noncomputable def e149x901 : Entry := ⟨((535,1730,1310),(1910,265,-1130),(1030,-1390,1415)),4,0,43⟩
/-- Rotation entry 902 in the panel certificates modulo 149. -/
noncomputable def e149x902 : Entry := ⟨((1145,910,1690),(-910,1990,-455),(1690,455,-1390)),4,0,53⟩
/-- Rotation entry 903 in the panel certificates modulo 149. -/
noncomputable def e149x903 : Entry := ⟨((950,1015,1750),(1610,-1550,25),(1225,1250,-1390)),4,0,62⟩
/-- Rotation entry 904 in the panel certificates modulo 149. -/
noncomputable def e149x904 : Entry := ⟨((-790,1705,1210),(55,1310,-1810),(2090,610,505)),4,0,79⟩
/-- Rotation entry 905 in the panel certificates modulo 149. -/
noncomputable def e149x905 : Entry := ⟨((-2215,-290,70),(290,-1970,1015),(-70,1015,1990)),4,0,83⟩
/-- Rotation entry 906 in the panel certificates modulo 149. -/
noncomputable def e149x906 : Entry := ⟨((-910,-2030,-215),(1970,-935,490),(-535,10,2170)),4,0,86⟩
/-- Rotation entry 907 in the panel certificates modulo 149. -/
noncomputable def e149x907 : Entry := ⟨((215,-2030,910),(-2170,10,535),(490,935,1970)),4,0,105⟩
/-- Rotation entry 908 in the panel certificates modulo 149. -/
noncomputable def e149x908 : Entry := ⟨((265,-550,2150),(850,-1975,-610),(2050,890,-25)),4,0,110⟩
/-- Rotation entry 909 in the panel certificates modulo 149. -/
noncomputable def e149x909 : Entry := ⟨((1390,650,1625),(-650,-1735,1250),(-1625,1250,890)),4,0,115⟩
/-- Rotation entry 910 in the panel certificates modulo 149. -/
noncomputable def e149x910 : Entry :=
  ⟨((-1390,910,1495),(-910,1255,-1610),(-1495,-1610,-410)),4,0,117⟩
/-- Rotation entry 911 in the panel certificates modulo 149. -/
noncomputable def e149x911 : Entry := ⟨((1255,-910,1610),(1610,1495,-410),(-910,1390,1495)),4,0,126⟩
/-- Rotation entry 912 in the panel certificates modulo 149. -/
noncomputable def e149x912 : Entry :=
  ⟨((-1735,-230,1390),(-1270,1210,-1385),(-610,-1865,-1070)),4,0,136⟩
/-- Rotation entry 913 in the panel certificates modulo 149. -/
noncomputable def e149x913 : Entry := ⟨((-1810,-830,1015),(1130,-1865,490),(665,910,1930)),4,0,138⟩
/-- Rotation entry 914 in the panel certificates modulo 149. -/
noncomputable def e149x914 : Entry :=
  ⟨((1015,-1810,830),(-490,-1130,-1865),(-1930,-665,910)),4,0,144⟩
/-- Rotation entry 915 in the panel certificates modulo 149. -/
noncomputable def e149x915 : Entry := ⟨((-36,885,2052),(-573,1980,-864),(2160,540,-195)),0,2,28⟩
/-- Rotation entry 916 in the panel certificates modulo 149. -/
noncomputable def e149x916 : Entry := ⟨((-588,-1845,1116),(-2016,60,-963),(765,-1260,-1680)),0,2,39⟩
/-- Rotation entry 917 in the panel certificates modulo 149. -/
noncomputable def e149x917 : Entry := ⟨((1548,-480,1539),(60,-2115,-720),(-1611,-540,1452)),0,2,72⟩
/-- Rotation entry 918 in the panel certificates modulo 149. -/
noncomputable def e149x918 : Entry := ⟨((-1845,1140,540),(-972,-675,-1896),(804,1800,-1053)),0,2,97⟩
/-- Rotation entry 919 in the panel certificates modulo 149. -/
noncomputable def e149x919 : Entry :=
  ⟨((1059,-1260,1512),(1512,1620,291),(1260,-885,-1620)),0,2,103⟩
/-- Rotation entry 920 in the panel certificates modulo 149. -/
noncomputable def e149x920 : Entry :=
  ⟨((-1800,-360,1275),(-144,-2085,-792),(1317,-720,1656)),0,2,135⟩
/-- Rotation entry 921 in the panel certificates modulo 149. -/
noncomputable def e149x921 : Entry :=
  ⟨((-477,1620,1464),(-1236,1035,-1548),(1800,1140,-675)),0,2,139⟩
/-- Rotation entry 922 in the panel certificates modulo 149. -/
noncomputable def e149x922 : Entry := ⟨((1490,298,-1639),(-745,2086,-298),(-1490,-745,-1490)),3,6,0⟩
/-- Rotation entry 923 in the panel certificates modulo 149. -/
noncomputable def e149x923 : Entry := ⟨((-1490,298,-1639),(745,2086,-298),(1490,-745,-1490)),2,6,0⟩
/-- Rotation entry 924 in the panel certificates modulo 149. -/
noncomputable def e149x924 : Entry := ⟨((2160,-540,-195),(315,480,2160),(-480,-2115,540)),0,0,30⟩
/-- Rotation entry 925 in the panel certificates modulo 149. -/
noncomputable def e149x925 : Entry := ⟨((675,-2100,-360),(-1140,-675,1800),(1800,360,1275)),0,0,134⟩
/-- Rotation entry 926 in the panel certificates modulo 149. -/
noncomputable def e149x926 : Entry := ⟨((265,-1910,1130),(-1730,535,1310),(1390,1030,1415)),2,0,23⟩
/-- Rotation entry 927 in the panel certificates modulo 149. -/
noncomputable def e149x927 : Entry := ⟨((2185,-410,230),(190,-230,-2215),(430,2185,-190)),2,0,26⟩
/-- Rotation entry 928 in the panel certificates modulo 149. -/
noncomputable def e149x928 : Entry := ⟨((2215,190,230),(-230,2185,410),(190,430,-2185)),2,0,38⟩
/-- Rotation entry 929 in the panel certificates modulo 149. -/
noncomputable def e149x929 : Entry := ⟨((-190,-2185,430),(-230,-410,-2185),(2215,-230,-190)),2,0,40⟩
/-- Rotation entry 930 in the panel certificates modulo 149. -/
noncomputable def e149x930 : Entry := ⟨((-265,-850,2050),(-2150,610,-25),(-550,-1975,-890)),2,0,45⟩
/-- Rotation entry 931 in the panel certificates modulo 149. -/
noncomputable def e149x931 : Entry := ⟨((1610,950,1225),(25,1750,-1390),(1550,-1015,-1250)),2,0,65⟩
/-- Rotation entry 932 in the panel certificates modulo 149. -/
noncomputable def e149x932 : Entry := ⟨((935,-1870,790),(-1630,-1210,-935),(-1210,185,1870)),2,0,73⟩
/-- Rotation entry 933 in the panel certificates modulo 149. -/
noncomputable def e149x933 : Entry := ⟨((-70,-1990,1015),(-2215,-70,-290),(290,-1015,-1970)),2,0,86⟩
/-- Rotation entry 934 in the panel certificates modulo 149. -/
noncomputable def e149x934 : Entry := ⟨((2050,-890,-25),(850,1975,-610),(265,550,2150)),2,0,101⟩
/-- Rotation entry 935 in the panel certificates modulo 149. -/
noncomputable def e149x935 : Entry := ⟨((770,-1990,-665),(2090,665,430),(-185,-770,2090)),2,0,107⟩
/-- Rotation entry 936 in the panel certificates modulo 149. -/
noncomputable def e149x936 : Entry := ⟨((10,-1730,1415),(470,1385,1690),(-2185,290,370)),2,0,112⟩
/-- Rotation entry 937 in the panel certificates modulo 149. -/
noncomputable def e149x937 : Entry :=
  ⟨((1255,-1610,-910),(-1610,-410,-1495),(910,1495,-1390)),2,0,122⟩
/-- Rotation entry 938 in the panel certificates modulo 149. -/
noncomputable def e149x938 : Entry := ⟨((1415,-1690,370),(-1730,-1385,290),(10,-470,-2185)),2,0,129⟩
/-- Rotation entry 939 in the panel certificates modulo 149. -/
noncomputable def e149x939 : Entry := ⟨((-290,-1385,1730),(370,1690,1415),(-2185,470,10)),2,0,137⟩
/-- Rotation entry 940 in the panel certificates modulo 149. -/
noncomputable def e149x940 : Entry :=
  ⟨((1690,-1415,-370),(-470,10,-2185),(-1385,-1730,290)),2,0,143⟩
/-- Rotation entry 941 in the panel certificates modulo 149. -/
noncomputable def e149x941 : Entry := ⟨((2160,-315,480),(168,-1440,-1701),(-549,-1680,1368)),0,2,13⟩
/-- Rotation entry 942 in the panel certificates modulo 149. -/
noncomputable def e149x942 : Entry :=
  ⟨((-1044,-1845,708),(-480,-540,-2115),(1917,-1140,-144)),0,2,22⟩
/-- Rotation entry 943 in the panel certificates modulo 149. -/
noncomputable def e149x943 : Entry := ⟨((144,-1680,1467),(-315,1440,1680),(-2208,-315,-144)),0,2,25⟩
/-- Rotation entry 944 in the panel certificates modulo 149. -/
noncomputable def e149x944 : Entry := ⟨((756,-885,1908),(1533,1620,144),(1440,-1260,-1155)),0,2,33⟩
/-- Rotation entry 945 in the panel certificates modulo 149. -/
noncomputable def e149x945 : Entry :=
  ⟨((-144,-1620,1533),(-1908,885,756),(-1155,-1260,-1440)),0,2,50⟩
/-- Rotation entry 946 in the panel certificates modulo 149. -/
noncomputable def e149x946 : Entry :=
  ⟨((-1155,-1440,1260),(-396,-1260,-1803),(1872,-1155,396)),0,2,51⟩
/-- Rotation entry 947 in the panel certificates modulo 149. -/
noncomputable def e149x947 : Entry := ⟨((264,-2205,252),(-1827,-360,-1236),(1260,-60,-1845)),0,2,79⟩
/-- Rotation entry 948 in the panel certificates modulo 149. -/
noncomputable def e149x948 : Entry := ⟨((1980,-60,-1035),(384,2115,612),(963,-720,1884)),0,2,81⟩
/-- Rotation entry 949 in the panel certificates modulo 149. -/
noncomputable def e149x949 : Entry := ⟨((1800,-1140,675),(1053,540,-1896),(804,1845,972)),0,2,146⟩
/-- Rotation entry 950 in the panel certificates modulo 149. -/
noncomputable def e149x950 : Entry :=
  ⟨((-1260,-1680,765),(1440,-315,1680),(1155,-1440,-1260)),0,0,45⟩
/-- Rotation entry 951 in the panel certificates modulo 149. -/
noncomputable def e149x951 : Entry := ⟨((1035,-1980,60),(-1140,-540,1845),(1620,885,1260)),0,0,87⟩
/-- Rotation entry 952 in the panel certificates modulo 149. -/
noncomputable def e149x952 : Entry :=
  ⟨((360,-1800,-1275),(-2100,-675,360),(675,-1140,1800)),0,0,133⟩
/-- Rotation entry 953 in the panel certificates modulo 149. -/
noncomputable def e149x953 : Entry := ⟨((430,-665,2090),(-665,1990,770),(2090,770,-185)),2,0,80⟩
/-- Rotation entry 954 in the panel certificates modulo 149. -/
noncomputable def e149x954 : Entry :=
  ⟨((-1390,-1250,1225),(-25,-1550,-1610),(1750,-1015,950)),4,0,6⟩
/-- Rotation entry 955 in the panel certificates modulo 149. -/
noncomputable def e149x955 : Entry := ⟨((790,-1870,935),(-935,-1210,-1630),(-1870,-185,1210)),4,0,7⟩
/-- Rotation entry 956 in the panel certificates modulo 149. -/
noncomputable def e149x956 : Entry := ⟨((-1210,-1145,-1490),(1655,190,-1490),(890,-1910,745)),4,0,9⟩
/-- Rotation entry 957 in the panel certificates modulo 149. -/
noncomputable def e149x957 : Entry :=
  ⟨((-1015,-1550,-1250),(-950,1610,-1225),(1750,-25,-1390)),4,0,16⟩
/-- Rotation entry 958 in the panel certificates modulo 149. -/
noncomputable def e149x958 : Entry := ⟨((-1130,-1810,665),(-490,1015,1930),(1865,-830,910)),4,0,20⟩
/-- Rotation entry 959 in the panel certificates modulo 149. -/
noncomputable def e149x959 : Entry := ⟨((1655,-890,1210),(1490,745,-1490),(190,1910,1145)),4,0,27⟩
/-- Rotation entry 960 in the panel certificates modulo 149. -/
noncomputable def e149x960 : Entry := ⟨((610,-1705,1310),(-2090,-790,-55),(505,-1210,-1810)),4,0,49⟩
/-- Rotation entry 961 in the panel certificates modulo 149. -/
noncomputable def e149x961 : Entry :=
  ⟨((1910,190,-1145),(-890,1655,-1210),(-745,-1490,-1490)),4,0,58⟩
/-- Rotation entry 962 in the panel certificates modulo 149. -/
noncomputable def e149x962 : Entry := ⟨((-185,-1870,-1210),(1210,935,-1630),(1870,-790,935)),4,0,67⟩
/-- Rotation entry 963 in the panel certificates modulo 149. -/
noncomputable def e149x963 : Entry := ⟨((1690,1145,-910),(-455,-910,-1990),(1390,-1690,455)),4,0,72⟩
/-- Rotation entry 964 in the panel certificates modulo 149. -/
noncomputable def e149x964 : Entry :=
  ⟨((-290,-2185,-370),(-1730,-10,1415),(-1385,470,-1690)),4,0,80⟩
/-- Rotation entry 965 in the panel certificates modulo 149. -/
noncomputable def e149x965 : Entry := ⟨((1610,-410,1495),(-910,1495,1390),(-1255,-1610,910)),4,0,81⟩
/-- Rotation entry 966 in the panel certificates modulo 149. -/
noncomputable def e149x966 : Entry := ⟨((-550,-2150,265),(-890,-25,-2050),(1975,-610,-850)),4,0,85⟩
/-- Rotation entry 967 in the panel certificates modulo 149. -/
noncomputable def e149x967 : Entry :=
  ⟨((650,-1625,1390),(-1735,-1250,-650),(-1250,890,1625)),4,0,95⟩
/-- Rotation entry 968 in the panel certificates modulo 149. -/
noncomputable def e149x968 : Entry :=
  ⟨((-1690,-1385,-470),(-370,-290,2185),(1415,-1730,10)),4,0,101⟩
/-- Rotation entry 969 in the panel certificates modulo 149. -/
noncomputable def e149x969 : Entry :=
  ⟨((-290,-2215,-70),(1015,-70,-1990),(-1970,290,-1015)),4,0,104⟩
/-- Rotation entry 970 in the panel certificates modulo 149. -/
noncomputable def e149x970 : Entry := ⟨((1810,-55,1310),(1210,-790,-1705),(-505,-2090,610)),4,0,109⟩
/-- Rotation entry 971 in the panel certificates modulo 149. -/
noncomputable def e149x971 : Entry := ⟨((1415,370,1690),(1730,-290,-1385),(10,-2185,470)),4,0,128⟩
/-- Rotation entry 972 in the panel certificates modulo 149. -/
noncomputable def e149x972 : Entry := ⟨((1440,-1155,1260),(756,1908,885),(1533,144,-1620)),0,1,25⟩
/-- Rotation entry 973 in the panel certificates modulo 149. -/
noncomputable def e149x973 : Entry := ⟨((963,-2016,60),(-1116,-588,-1845),(1680,765,-1260)),0,1,34⟩
/-- Rotation entry 974 in the panel certificates modulo 149. -/
noncomputable def e149x974 : Entry :=
  ⟨((1872,396,-1155),(-396,-1803,-1260),(1155,-1260,1440)),0,1,48⟩
/-- Rotation entry 975 in the panel certificates modulo 149. -/
noncomputable def e149x975 : Entry := ⟨((-720,-2085,360),(1317,-144,1800),(1656,-792,-1275)),0,1,54⟩
/-- Rotation entry 976 in the panel certificates modulo 149. -/
noncomputable def e149x976 : Entry := ⟨((480,-2160,-315),(1368,549,-1680),(1701,168,1440)),0,1,65⟩
/-- Rotation entry 977 in the panel certificates modulo 149. -/
noncomputable def e149x977 : Entry := ⟨((2205,-360,60),(-252,-1236,1845),(-264,-1827,-1260)),0,1,70⟩
/-- Rotation entry 978 in the panel certificates modulo 149. -/
noncomputable def e149x978 : Entry :=
  ⟨((-1140,-1845,-540),(144,-708,2115),(1917,-1044,-480)),0,1,91⟩
/-- Rotation entry 979 in the panel certificates modulo 149. -/
noncomputable def e149x979 : Entry := ⟨((-1053,-804,1800),(540,1845,1140),(1896,-972,675)),0,1,122⟩
/-- Rotation entry 980 in the panel certificates modulo 149. -/
noncomputable def e149x980 : Entry :=
  ⟨((1800,-1275,360),(1317,1656,-720),(-144,-792,-2085)),0,1,130⟩
/-- Rotation entry 981 in the panel certificates modulo 149. -/
noncomputable def e149x981 : Entry := ⟨((675,-2100,360),(-1992,-756,-675),(-756,117,2100)),0,1,135⟩
/-- Rotation entry 982 in the panel certificates modulo 149. -/
noncomputable def e149x982 : Entry := ⟨((2139,0,-648),(0,2235,0),(648,0,2139)),0,2,11⟩
/-- Rotation entry 983 in the panel certificates modulo 149. -/
noncomputable def e149x983 : Entry := ⟨((360,-675,2100),(-60,2124,693),(-2205,-168,324)),0,6,144⟩
/-- Rotation entry 984 in the panel certificates modulo 149. -/
noncomputable def e149x984 : Entry := ⟨((1415,-1030,1390),(118,1849,1250),(-1726,-718,1225)),2,1,49⟩
/-- Rotation entry 985 in the panel certificates modulo 149. -/
noncomputable def e149x985 : Entry :=
  ⟨((-1310,-1730,-535),(454,-953,1970),(1753,-1046,-910)),2,1,51⟩
/-- Rotation entry 986 in the panel certificates modulo 149. -/
noncomputable def e149x986 : Entry := ⟨((-610,-1310,1705),(-505,1810,1210),(2090,55,790)),4,0,46⟩
/-- Rotation entry 987 in the panel certificates modulo 149. -/
noncomputable def e149x987 : Entry := ⟨((2185,290,-370),(-470,1385,-1690),(-10,-1730,-1415)),4,0,87⟩
/-- Rotation entry 988 in the panel certificates modulo 149. -/
noncomputable def e149x988 : Entry := ⟨((-1385,-1690,470),(-1730,1415,-10),(290,370,2185)),4,0,122⟩
/-- Rotation entry 989 in the panel certificates modulo 149. -/
noncomputable def e149x989 : Entry := ⟨((720,60,2115),(1452,1611,-540),(1539,-1548,-480)),0,1,4⟩
/-- Rotation entry 990 in the panel certificates modulo 149. -/
noncomputable def e149x990 : Entry := ⟨((-612,-1341,1680),(-459,1788,1260),(-2100,0,-765)),0,1,11⟩
/-- Rotation entry 991 in the panel certificates modulo 149. -/
noncomputable def e149x991 : Entry := ⟨((1788,-1341,0),(1260,1680,765),(459,612,-2100)),0,1,46⟩
/-- Rotation entry 992 in the panel certificates modulo 149. -/
noncomputable def e149x992 : Entry := ⟨((1980,-885,540),(573,-36,-2160),(864,2052,195)),0,1,93⟩
/-- Rotation entry 993 in the panel certificates modulo 149. -/
noncomputable def e149x993 : Entry := ⟨((1800,675,1140),(804,972,-1845),(1053,-1896,-540)),0,1,143⟩
/-- Rotation entry 994 in the panel certificates modulo 149. -/
noncomputable def e149x994 : Entry := ⟨((-459,-1788,1260),(-2100,0,-765),(612,-1341,-1680)),0,4,11⟩
/-- Rotation entry 995 in the panel certificates modulo 149. -/
noncomputable def e149x995 : Entry :=
  ⟨((-195,-540,2160),(-1404,-1653,-540),(1728,-1404,-195)),0,4,16⟩
/-- Rotation entry 996 in the panel certificates modulo 149. -/
noncomputable def e149x996 : Entry := ⟨((540,-195,2160),(-1404,-1728,195),(1653,-1404,-540)),0,4,65⟩
/-- Rotation entry 997 in the panel certificates modulo 149. -/
noncomputable def e149x997 : Entry := ⟨((-60,-720,-2115),(1611,1452,-540),(1548,-1539,480)),0,4,70⟩
/-- Rotation entry 998 in the panel certificates modulo 149. -/
noncomputable def e149x998 : Entry := ⟨((1053,-804,-1800),(1896,972,675),(540,-1845,1140)),0,4,81⟩
/-- Rotation entry 999 in the panel certificates modulo 149. -/
noncomputable def e149x999 : Entry := ⟨((60,-1980,1035),(99,-1032,-1980),(2232,99,60)),0,4,110⟩
/-- Rotation entry 1000 in the panel certificates modulo 149. -/
noncomputable def e149x1000 : Entry := ⟨((864,-2052,195),(-573,-36,2160),(-1980,-885,-540)),0,4,118⟩
/-- Rotation entry 1001 in the panel certificates modulo 149. -/
noncomputable def e149x1001 : Entry := ⟨((-2052,-864,195),(36,-573,-2160),(885,-1980,540)),0,4,120⟩
/-- Rotation entry 1002 in the panel certificates modulo 149. -/
noncomputable def e149x1002 : Entry := ⟨((675,-2100,360),(168,-324,-2205),(2124,693,60)),0,4,135⟩
/-- Rotation entry 1003 in the panel certificates modulo 149. -/
noncomputable def e149x1003 : Entry :=
  ⟨((-477,-1464,1620),(-1800,-675,-1140),(1236,-1548,-1035)),0,4,143⟩
/-- Rotation entry 1004 in the panel certificates modulo 149. -/
noncomputable def e149x1004 : Entry :=
  ⟨((1368,-1224,-1275),(1275,1800,-360),(-1224,507,-1800)),0,4,146⟩
/-- Rotation entry 1005 in the panel certificates modulo 149. -/
noncomputable def e149x1005 : Entry := ⟨((540,-2115,-480),(1845,708,-1044),(1140,-144,1917)),0,6,16⟩
/-- Rotation entry 1006 in the panel certificates modulo 149. -/
noncomputable def e149x1006 : Entry := ⟨((315,-1440,-1680),(480,1701,-1368),(2160,-168,549)),0,6,25⟩
/-- Rotation entry 1007 in the panel certificates modulo 149. -/
noncomputable def e149x1007 : Entry :=
  ⟨((675,-1992,756),(-2100,-756,-117),(360,-675,-2100)),0,6,146⟩
/-- Rotation entry 1008 in the panel certificates modulo 149. -/
noncomputable def e149x1008 : Entry :=
  ⟨((1810,-1271,-322),(-1310,-1730,-535),(55,622,-2146)),2,6,51⟩
/-- Rotation entry 1009 in the panel certificates modulo 149. -/
noncomputable def e149x1009 : Entry := ⟨((1273,-1786,-430),(314,727,-2090),(1810,1130,665)),4,1,36⟩
/-- Rotation entry 1010 in the panel certificates modulo 149. -/
noncomputable def e149x1010 : Entry :=
  ⟨((2134,263,-610),(-137,-1834,-1270),(650,-1250,1735)),4,4,93⟩
/-- Rotation entry 1011 in the panel certificates modulo 149. -/
noncomputable def e149x1011 : Entry := ⟨((470,-1385,1690),(2185,290,-370),(10,1730,1415)),4,0,87⟩
/-- Rotation entry 1012 in the panel certificates modulo 149. -/
noncomputable def e149x1012 : Entry :=
  ⟨((792,-144,2085),(1656,-1317,-720),(-1275,-1800,360)),0,1,146⟩
/-- Rotation entry 1013 in the panel certificates modulo 149. -/
noncomputable def e149x1013 : Entry := ⟨((573,36,-2160),(-1980,-885,-540),(864,-2052,195)),0,4,118⟩
/-- Rotation entry 1014 in the panel certificates modulo 149. -/
noncomputable def e149x1014 : Entry :=
  ⟨((-1210,-1270,-1385),(-230,1735,-1390),(1865,-610,-1070)),2,0,146⟩
/-- Rotation entry 1015 in the panel certificates modulo 149. -/
noncomputable def e149x1015 : Entry :=
  ⟨((1865,-490,-1130),(-910,-1930,-665),(830,-1015,1810)),2,0,148⟩
/-- Rotation entry 1016 in the panel certificates modulo 149. -/
noncomputable def e149x1016 : Entry :=
  ⟨((-2100,-675,-360),(117,756,-2100),(756,-1992,-675)),0,1,150⟩
/-- Rotation entry 1017 in the panel certificates modulo 149. -/
noncomputable def e149x1017 : Entry := ⟨((-612,-1680,-1341),(459,1260,-1788),(-2100,765,0)),0,2,9⟩
/-- Rotation entry 1018 in the panel certificates modulo 149. -/
noncomputable def e149x1018 : Entry := ⟨((0,-2235,0),(-648,0,-2139),(-2139,0,648)),0,2,11⟩
/-- Rotation entry 1019 in the panel certificates modulo 149. -/
noncomputable def e149x1019 : Entry := ⟨((-60,-360,-2205),(2124,675,-168),(693,-2100,324)),0,2,54⟩
/-- Rotation entry 1020 in the panel certificates modulo 149. -/
noncomputable def e149x1020 : Entry :=
  ⟨((-1236,-1035,-1548),(-1800,1140,675),(-477,-1620,1464)),0,2,144⟩
/-- Rotation entry 1021 in the panel certificates modulo 149. -/
noncomputable def e149x1021 : Entry := ⟨((2115,-720,60),(384,963,-1980),(-612,-1884,-1035)),0,4,54⟩
/-- Rotation entry 1022 in the panel certificates modulo 149. -/
noncomputable def e149x1022 : Entry :=
  ⟨((1368,-1224,1275),(-1224,507,1800),(1275,1800,360)),0,4,144⟩
/-- Rotation entry 1023 in the panel certificates modulo 149. -/
noncomputable def e149x1023 : Entry := ⟨((-540,-1452,1611),(-2115,720,-60),(480,1539,1548)),0,6,54⟩
/-- Rotation entry 1024 in the panel certificates modulo 149. -/
noncomputable def e149x1024 : Entry :=
  ⟨((-974,-1607,-1210),(-1970,490,935),(-407,1474,-1630)),2,1,82⟩
/-- Rotation entry 1025 in the panel certificates modulo 149. -/
noncomputable def e149x1025 : Entry :=
  ⟨((-1910,-1145,-190),(-890,1210,1655),(745,-1490,1490)),2,0,55⟩
/-- Rotation entry 1026 in the panel certificates modulo 149. -/
noncomputable def e149x1026 : Entry := ⟨((-10,470,2185),(1730,1385,-290),(1415,-1690,370)),2,0,129⟩
/-- Rotation entry 1027 in the panel certificates modulo 149. -/
noncomputable def e149x1027 : Entry :=
  ⟨((-1070,-1390,1385),(-610,1735,1270),(1865,-230,1210)),4,0,22⟩
/-- Rotation entry 1028 in the panel certificates modulo 149. -/
noncomputable def e149x1028 : Entry :=
  ⟨((1735,-1390,230),(-610,-1070,-1865),(-1270,-1385,1210)),4,0,127⟩
/-- Rotation entry 1029 in the panel certificates modulo 149. -/
noncomputable def e149x1029 : Entry := ⟨((1845,540,1140),(-972,1896,675),(-804,-1053,1800)),0,4,103⟩
/-- Rotation entry 1030 in the panel certificates modulo 149. -/
noncomputable def e149x1030 : Entry := ⟨((-540,-1980,-885),(792,669,-1980),(2019,-792,540)),0,4,108⟩
/-- Rotation entry 1031 in the panel certificates modulo 149. -/
noncomputable def e149x1031 : Entry := ⟨((60,1260,1845),(-2205,-264,252),(360,-1827,1236)),0,6,93⟩
/-- Rotation entry 1032 in the panel certificates modulo 149. -/
noncomputable def e149x1032 : Entry := ⟨((190,-1490,1655),(1910,-745,-890),(1145,1490,1210)),2,0,11⟩
/-- Rotation entry 1033 in the panel certificates modulo 149. -/
noncomputable def e149x1033 : Entry := ⟨((745,-1490,1490),(-1910,190,1145),(890,1655,1210)),2,0,64⟩
/-- Rotation entry 1034 in the panel certificates modulo 149. -/
noncomputable def e149x1034 : Entry :=
  ⟨((745,-1910,890),(1490,-190,-1655),(-1490,-1145,-1210)),2,0,78⟩
/-- Rotation entry 1035 in the panel certificates modulo 149. -/
noncomputable def e149x1035 : Entry := ⟨((2030,-910,-215),(10,535,-2170),(-935,-1970,-490)),2,0,88⟩
/-- Rotation entry 1036 in the panel certificates modulo 149. -/
noncomputable def e149x1036 : Entry := ⟨((1310,-55,1810),(1705,790,-1210),(610,-2090,-505)),2,0,111⟩
/-- Rotation entry 1037 in the panel certificates modulo 149. -/
noncomputable def e149x1037 : Entry := ⟨((10,-2030,935),(-535,-910,-1970),(2170,-215,-490)),2,0,141⟩
/-- Rotation entry 1038 in the panel certificates modulo 149. -/
noncomputable def e149x1038 : Entry := ⟨((10,-935,2030),(-2170,-490,-215),(-535,1970,910)),2,0,142⟩
/-- Rotation entry 1039 in the panel certificates modulo 149. -/
noncomputable def e149x1039 : Entry := ⟨((-935,10,2030),(490,2170,215),(1970,-535,910)),2,0,149⟩
/-- Rotation entry 1040 in the panel certificates modulo 149. -/
noncomputable def e149x1040 : Entry := ⟨((850,-2050,-265),(-1975,-890,550),(610,-25,2150)),4,0,24⟩
/-- Rotation entry 1041 in the panel certificates modulo 149. -/
noncomputable def e149x1041 : Entry :=
  ⟨((1385,-1070,1390),(-1270,610,1735),(-1210,-1865,-230)),4,0,63⟩
/-- Rotation entry 1042 in the panel certificates modulo 149. -/
noncomputable def e149x1042 : Entry :=
  ⟨((-1490,-1210,1145),(-745,-890,-1910),(1490,-1655,190)),4,0,78⟩
/-- Rotation entry 1043 in the panel certificates modulo 149. -/
noncomputable def e149x1043 : Entry := ⟨((290,70,2215),(-1015,1990,70),(-1970,-1015,290)),4,0,98⟩
/-- Rotation entry 1044 in the panel certificates modulo 149. -/
noncomputable def e149x1044 : Entry :=
  ⟨((-1015,-830,1810),(-490,-1865,-1130),(1930,-910,665)),4,0,142⟩
/-- Rotation entry 1045 in the panel certificates modulo 149. -/
noncomputable def e149x1045 : Entry :=
  ⟨((1070,-1865,610),(-1385,-1210,-1270),(1390,230,-1735)),4,0,148⟩
/-- Rotation entry 1046 in the panel certificates modulo 149. -/
noncomputable def e149x1046 : Entry :=
  ⟨((-1415,-1690,-370),(-1730,1385,290),(10,470,-2185)),4,0,149⟩
/-- Rotation entry 1047 in the panel certificates modulo 149. -/
noncomputable def e149x1047 : Entry := ⟨((1341,0,1788),(1680,-765,-1260),(-612,-2100,459)),0,2,24⟩
/-- Rotation entry 1048 in the panel certificates modulo 149. -/
noncomputable def e149x1048 : Entry := ⟨((480,-2160,315),(2016,315,-912),(-837,-480,-2016)),0,2,66⟩
/-- Rotation entry 1049 in the panel certificates modulo 149. -/
noncomputable def e149x1049 : Entry := ⟨((1917,-1140,144),(1044,1845,708),(480,540,-2115)),0,3,21⟩
/-- Rotation entry 1050 in the panel certificates modulo 149. -/
noncomputable def e149x1050 : Entry := ⟨((1548,-60,1611),(-1539,-720,1452),(480,-2115,-540)),0,3,28⟩
/-- Rotation entry 1051 in the panel certificates modulo 149. -/
noncomputable def e149x1051 : Entry := ⟨((1440,-1260,1155),(1533,1620,-144),(-756,885,1908)),0,3,34⟩
/-- Rotation entry 1052 in the panel certificates modulo 149. -/
noncomputable def e149x1052 : Entry :=
  ⟨((540,-2160,-195),(-1404,-195,-1728),(-1653,-540,1404)),0,3,64⟩
/-- Rotation entry 1053 in the panel certificates modulo 149. -/
noncomputable def e149x1053 : Entry := ⟨((-324,-2100,-693),(-2205,360,-60),(-168,-675,2124)),0,3,70⟩
/-- Rotation entry 1054 in the panel certificates modulo 149. -/
noncomputable def e149x1054 : Entry :=
  ⟨((708,-2115,-144),(-1845,-540,-1140),(1044,480,-1917)),0,3,103⟩
/-- Rotation entry 1055 in the panel certificates modulo 149. -/
noncomputable def e149x1055 : Entry := ⟨((792,540,2019),(-1980,885,540),(-669,-1980,792)),0,3,111⟩
/-- Rotation entry 1056 in the panel certificates modulo 149. -/
noncomputable def e149x1056 : Entry :=
  ⟨((1236,-1035,-1548),(1800,1140,675),(477,-1620,1464)),0,3,141⟩
/-- Rotation entry 1057 in the panel certificates modulo 149. -/
noncomputable def e149x1057 : Entry :=
  ⟨((-792,-2085,-144),(-1656,720,-1317),(-1275,360,1800)),0,3,143⟩
/-- Rotation entry 1058 in the panel certificates modulo 149. -/
noncomputable def e149x1058 : Entry := ⟨((675,1140,1800),(1896,540,-1053),(972,-1845,804)),0,3,147⟩
/-- Rotation entry 1059 in the panel certificates modulo 149. -/
noncomputable def e149x1059 : Entry :=
  ⟨((1548,-1035,1236),(675,-1140,-1800),(1464,1620,-477)),0,3,150⟩
/-- Rotation entry 1060 in the panel certificates modulo 149. -/
noncomputable def e149x1060 : Entry :=
  ⟨((1275,-1368,1224),(1800,1224,-507),(-360,1275,1800)),0,6,148⟩
/-- Rotation entry 1061 in the panel certificates modulo 149. -/
noncomputable def e149x1061 : Entry :=
  ⟨((230,-1865,1210),(-1390,-1070,-1385),(-1735,610,1270)),4,0,13⟩
/-- Rotation entry 1062 in the panel certificates modulo 149. -/
noncomputable def e149x1062 : Entry := ⟨((935,-1970,490),(-2030,-910,215),(10,-535,-2170)),4,0,111⟩
/-- Rotation entry 1063 in the panel certificates modulo 149. -/
noncomputable def e149x1063 : Entry :=
  ⟨((-665,-1930,-910),(1810,-1015,830),(-1130,-490,1865)),4,0,131⟩
/-- Rotation entry 1064 in the panel certificates modulo 149. -/
noncomputable def e149x1064 : Entry := ⟨((-480,-2160,315),(-2016,315,-912),(837,-480,-2016)),0,3,55⟩
/-- Rotation entry 1065 in the panel certificates modulo 149. -/
noncomputable def e149x1065 : Entry :=
  ⟨((-117,-2100,756),(2100,-360,-675),(-756,-675,-1992)),0,3,129⟩
/-- Rotation entry 1066 in the panel certificates modulo 149. -/
noncomputable def e149x1066 : Entry := ⟨((765,-2016,588),(1260,-60,-1845),(1680,963,1116)),0,6,79⟩
/-- Rotation entry 1067 in the panel certificates modulo 149. -/
noncomputable def e149x1067 : Entry :=
  ⟨((-1140,-1539,1152),(-1035,1620,1140),(1620,-48,1539)),0,6,118⟩
/-- Rotation entry 1068 in the panel certificates modulo 149. -/
noncomputable def e149x1068 : Entry :=
  ⟨((-230,-1865,1210),(1390,-1070,-1385),(1735,610,1270)),1,0,20⟩
/-- Rotation entry 1069 in the panel certificates modulo 149. -/
noncomputable def e149x1069 : Entry :=
  ⟨((1490,-1210,1145),(745,-890,-1910),(-1490,-1655,190)),1,0,78⟩
/-- Rotation entry 1070 in the panel certificates modulo 149. -/
noncomputable def e149x1070 : Entry := ⟨((-935,-1970,490),(2030,-910,215),(-10,-535,-2170)),1,0,118⟩
/-- Rotation entry 1071 in the panel certificates modulo 149. -/
noncomputable def e149x1071 : Entry :=
  ⟨((665,-1930,-910),(-1810,-1015,830),(1130,-490,1865)),1,0,130⟩
/-- Rotation entry 1072 in the panel certificates modulo 149. -/
noncomputable def e149x1072 : Entry :=
  ⟨((-1735,-1390,230),(610,-1070,-1865),(1270,-1385,1210)),1,0,134⟩
/-- Rotation entry 1073 in the panel certificates modulo 149. -/
noncomputable def e149x1073 : Entry :=
  ⟨((-1440,-1260,1155),(-1533,1620,-144),(756,885,1908)),0,2,23⟩
/-- Rotation entry 1074 in the panel certificates modulo 149. -/
noncomputable def e149x1074 : Entry :=
  ⟨((-540,-2160,-195),(1404,-195,-1728),(1653,-540,1404)),0,2,57⟩
/-- Rotation entry 1075 in the panel certificates modulo 149. -/
noncomputable def e149x1075 : Entry :=
  ⟨((-708,-2115,-144),(1845,-540,-1140),(-1044,480,-1917)),0,2,110⟩
/-- Rotation entry 1076 in the panel certificates modulo 149. -/
noncomputable def e149x1076 : Entry :=
  ⟨((117,-2100,756),(-2100,-360,-675),(756,-675,-1992)),0,2,132⟩
/-- Rotation entry 1077 in the panel certificates modulo 149. -/
noncomputable def e149x1077 : Entry :=
  ⟨((-1548,-1035,1236),(-675,-1140,-1800),(-1464,1620,-477)),0,2,147⟩
/-- Rotation entry 1078 in the panel certificates modulo 149. -/
noncomputable def e149x1078 : Entry :=
  ⟨((-675,1140,1800),(-1896,540,-1053),(-972,-1845,804)),0,2,150⟩
/-- Rotation entry 1079 in the panel certificates modulo 149. -/
noncomputable def e149x1079 : Entry :=
  ⟨((-765,-2016,588),(-1260,-60,-1845),(-1680,963,1116)),0,6,86⟩
/-- Rotation entry 1080 in the panel certificates modulo 149. -/
noncomputable def e149x1080 : Entry :=
  ⟨((1140,-1539,1152),(1035,1620,1140),(-1620,-48,1539)),0,6,111⟩
/-- Rotation entry 1081 in the panel certificates modulo 149. -/
noncomputable def e149x1081 : Entry := ⟨((-2160,-480,-315),(195,540,-2160),(540,-2115,-480)),0,0,16⟩
/-- Rotation entry 1082 in the panel certificates modulo 149. -/
noncomputable def e149x1082 : Entry := ⟨((1130,-1810,665),(490,1015,1930),(-1865,-830,910)),1,0,13⟩
/-- Rotation entry 1083 in the panel certificates modulo 149. -/
noncomputable def e149x1083 : Entry := ⟨((-850,-2050,-265),(1975,-890,550),(-610,-25,2150)),1,0,33⟩
/-- Rotation entry 1084 in the panel certificates modulo 149. -/
noncomputable def e149x1084 : Entry :=
  ⟨((-1385,-1070,1390),(1270,610,1735),(1210,-1865,-230)),1,0,58⟩
/-- Rotation entry 1085 in the panel certificates modulo 149. -/
noncomputable def e149x1085 : Entry := ⟨((-290,70,2215),(1015,1990,70),(1970,-1015,290)),1,0,99⟩
/-- Rotation entry 1086 in the panel certificates modulo 149. -/
noncomputable def e149x1086 : Entry :=
  ⟨((1015,-830,1810),(490,-1865,-1130),(-1930,-910,665)),1,0,143⟩
/-- Rotation entry 1087 in the panel certificates modulo 149. -/
noncomputable def e149x1087 : Entry := ⟨((1415,-1690,-370),(1730,1385,290),(-10,470,-2185)),1,0,148⟩
/-- Rotation entry 1088 in the panel certificates modulo 149. -/
noncomputable def e149x1088 : Entry :=
  ⟨((-1070,-1865,610),(1385,-1210,-1270),(-1390,230,-1735)),1,0,149⟩
/-- Rotation entry 1089 in the panel certificates modulo 149. -/
noncomputable def e149x1089 : Entry :=
  ⟨((-190,-1490,1655),(-1910,-745,-890),(-1145,1490,1210)),3,0,10⟩
/-- Rotation entry 1090 in the panel certificates modulo 149. -/
noncomputable def e149x1090 : Entry :=
  ⟨((-265,-1910,1130),(1730,535,1310),(-1390,1030,1415)),3,0,34⟩
/-- Rotation entry 1091 in the panel certificates modulo 149. -/
noncomputable def e149x1091 : Entry := ⟨((-745,-1490,1490),(1910,190,1145),(-890,1655,1210)),3,0,57⟩
/-- Rotation entry 1092 in the panel certificates modulo 149. -/
noncomputable def e149x1092 : Entry :=
  ⟨((1910,-1145,-190),(890,1210,1655),(-745,-1490,1490)),3,0,66⟩
/-- Rotation entry 1093 in the panel certificates modulo 149. -/
noncomputable def e149x1093 : Entry :=
  ⟨((-745,-1910,890),(-1490,-190,-1655),(1490,-1145,-1210)),3,0,78⟩
/-- Rotation entry 1094 in the panel certificates modulo 149. -/
noncomputable def e149x1094 : Entry := ⟨((-2030,-910,-215),(-10,535,-2170),(935,-1970,-490)),3,0,93⟩
/-- Rotation entry 1095 in the panel certificates modulo 149. -/
noncomputable def e149x1095 : Entry :=
  ⟨((-1310,-55,1810),(-1705,790,-1210),(-610,-2090,-505)),3,0,118⟩
/-- Rotation entry 1096 in the panel certificates modulo 149. -/
noncomputable def e149x1096 : Entry :=
  ⟨((-1690,-1415,-370),(470,10,-2185),(1385,-1730,290)),3,0,142⟩
/-- Rotation entry 1097 in the panel certificates modulo 149. -/
noncomputable def e149x1097 : Entry := ⟨((-10,-935,2030),(2170,-490,-215),(535,1970,910)),3,0,143⟩
/-- Rotation entry 1098 in the panel certificates modulo 149. -/
noncomputable def e149x1098 : Entry :=
  ⟨((-10,-2030,935),(535,-910,-1970),(-2170,-215,-490)),3,0,144⟩
/-- Rotation entry 1099 in the panel certificates modulo 149. -/
noncomputable def e149x1099 : Entry := ⟨((935,10,2030),(-490,2170,215),(-1970,-535,910)),3,0,148⟩
/-- Rotation entry 1100 in the panel certificates modulo 149. -/
noncomputable def e149x1100 : Entry :=
  ⟨((-1548,-60,1611),(1539,-720,1452),(-480,-2115,-540)),0,2,29⟩
/-- Rotation entry 1101 in the panel certificates modulo 149. -/
noncomputable def e149x1101 : Entry :=
  ⟨((-1917,-1140,144),(-1044,1845,708),(-480,540,-2115)),0,2,36⟩
/-- Rotation entry 1102 in the panel certificates modulo 149. -/
noncomputable def e149x1102 : Entry := ⟨((324,-2100,-693),(2205,360,-60),(168,-675,2124)),0,2,75⟩
/-- Rotation entry 1103 in the panel certificates modulo 149. -/
noncomputable def e149x1103 : Entry := ⟨((-792,540,2019),(1980,885,540),(669,-1980,792)),0,2,118⟩
/-- Rotation entry 1104 in the panel certificates modulo 149. -/
noncomputable def e149x1104 : Entry := ⟨((792,-2085,-144),(1656,720,-1317),(1275,360,1800)),0,2,142⟩
/-- Rotation entry 1105 in the panel certificates modulo 149. -/
noncomputable def e149x1105 : Entry :=
  ⟨((-756,-885,1908),(-1533,1620,144),(-1440,-1260,-1155)),0,3,24⟩
/-- Rotation entry 1106 in the panel certificates modulo 149. -/
noncomputable def e149x1106 : Entry := ⟨((-1341,0,1788),(-1680,-765,-1260),(612,-2100,459)),0,3,33⟩
/-- Rotation entry 1107 in the panel certificates modulo 149. -/
noncomputable def e149x1107 : Entry :=
  ⟨((-1275,-1368,1224),(-1800,1224,-507),(360,1275,1800)),0,6,149⟩
/-- Rotation entry 1108 in the panel certificates modulo 149. -/
noncomputable def e149x1108 : Entry :=
  ⟨((1070,-1390,1385),(610,1735,1270),(-1865,-230,1210)),1,0,35⟩
/-- Rotation entry 1109 in the panel certificates modulo 149. -/
noncomputable def e149x1109 : Entry :=
  ⟨((185,-1870,-1210),(-1210,935,-1630),(-1870,-790,935)),1,0,54⟩
/-- Rotation entry 1110 in the panel certificates modulo 149. -/
noncomputable def e149x1110 : Entry := ⟨((-470,-1385,1690),(-2185,290,-370),(-10,1730,1415)),1,0,94⟩
/-- Rotation entry 1111 in the panel certificates modulo 149. -/
noncomputable def e149x1111 : Entry := ⟨((1690,-1385,-470),(370,-290,2185),(-1415,-1730,10)),1,0,96⟩
/-- Rotation entry 1112 in the panel certificates modulo 149. -/
noncomputable def e149x1112 : Entry := ⟨((1385,-1690,470),(1730,1415,-10),(-290,370,2185)),1,0,123⟩
/-- Rotation entry 1113 in the panel certificates modulo 149. -/
noncomputable def e149x1113 : Entry :=
  ⟨((-1255,-1610,-910),(1610,-410,-1495),(-910,1495,-1390)),3,0,123⟩
/-- Rotation entry 1114 in the panel certificates modulo 149. -/
noncomputable def e149x1114 : Entry := ⟨((10,470,2185),(-1730,1385,-290),(-1415,-1690,370)),3,0,132⟩
/-- Rotation entry 1115 in the panel certificates modulo 149. -/
noncomputable def e149x1115 : Entry := ⟨((459,-1788,1260),(2100,0,-765),(-612,-1341,-1680)),0,1,10⟩
/-- Rotation entry 1116 in the panel certificates modulo 149. -/
noncomputable def e149x1116 : Entry :=
  ⟨((-540,-195,2160),(1404,-1728,195),(-1653,-1404,-540)),0,1,56⟩
/-- Rotation entry 1117 in the panel certificates modulo 149. -/
noncomputable def e149x1117 : Entry :=
  ⟨((540,-1980,-885),(-792,669,-1980),(-2019,-792,540)),0,1,105⟩
/-- Rotation entry 1118 in the panel certificates modulo 149. -/
noncomputable def e149x1118 : Entry := ⟨((-1845,540,1140),(972,1896,675),(804,-1053,1800)),0,1,110⟩
/-- Rotation entry 1119 in the panel certificates modulo 149. -/
noncomputable def e149x1119 : Entry := ⟨((-675,-2100,360),(-168,-324,-2205),(-2124,693,60)),0,1,138⟩
/-- Rotation entry 1120 in the panel certificates modulo 149. -/
noncomputable def e149x1120 : Entry :=
  ⟨((477,-1464,1620),(1800,-675,-1140),(-1236,-1548,-1035)),0,1,142⟩
/-- Rotation entry 1121 in the panel certificates modulo 149. -/
noncomputable def e149x1121 : Entry :=
  ⟨((1044,-1845,708),(480,-540,-2115),(-1917,-1140,-144)),0,3,35⟩
/-- Rotation entry 1122 in the panel certificates modulo 149. -/
noncomputable def e149x1122 : Entry :=
  ⟨((-1800,-1140,675),(-1053,540,-1896),(-804,1845,972)),0,3,139⟩
/-- Rotation entry 1123 in the panel certificates modulo 149. -/
noncomputable def e149x1123 : Entry := ⟨((-60,1260,1845),(2205,-264,252),(-360,-1827,1236)),0,6,88⟩
/-- Rotation entry 1124 in the panel certificates modulo 149. -/
noncomputable def e149x1124 : Entry := ⟨((-2160,-540,-195),(-315,480,2160),(480,-2115,540)),0,0,27⟩
/-- Rotation entry 1125 in the panel certificates modulo 149. -/
noncomputable def e149x1125 : Entry :=
  ⟨((1210,-1270,-1385),(230,1735,-1390),(-1865,-610,-1070)),3,0,139⟩
/-- Rotation entry 1126 in the panel certificates modulo 149. -/
noncomputable def e149x1126 : Entry :=
  ⟨((-1865,-490,-1130),(910,-1930,-665),(-830,-1015,1810)),3,0,149⟩
/-- Rotation entry 1127 in the panel certificates modulo 149. -/
noncomputable def e149x1127 : Entry := ⟨((-2115,-720,60),(-384,963,-1980),(612,-1884,-1035)),0,1,67⟩
/-- Rotation entry 1128 in the panel certificates modulo 149. -/
noncomputable def e149x1128 : Entry :=
  ⟨((-1368,-1224,1275),(1224,507,1800),(-1275,1800,360)),0,1,141⟩
/-- Rotation entry 1129 in the panel certificates modulo 149. -/
noncomputable def e149x1129 : Entry := ⟨((0,-2235,0),(648,0,-2139),(2139,0,648)),0,3,10⟩
/-- Rotation entry 1130 in the panel certificates modulo 149. -/
noncomputable def e149x1130 : Entry := ⟨((612,-1680,-1341),(-459,1260,-1788),(2100,765,0)),0,3,12⟩
/-- Rotation entry 1131 in the panel certificates modulo 149. -/
noncomputable def e149x1131 : Entry := ⟨((60,-360,-2205),(-2124,675,-168),(-693,-2100,324)),0,3,67⟩
/-- Rotation entry 1132 in the panel certificates modulo 149. -/
noncomputable def e149x1132 : Entry := ⟨((612,-1341,1680),(459,1788,1260),(2100,0,-765)),0,4,10⟩
/-- Rotation entry 1133 in the panel certificates modulo 149. -/
noncomputable def e149x1133 : Entry := ⟨((540,-1452,1611),(2115,720,-60),(-480,1539,1548)),0,6,67⟩
/-- Rotation entry 1134 in the panel certificates modulo 149. -/
noncomputable def e149x1134 : Entry := ⟨((-573,36,-2160),(1980,-885,-540),(-864,-2052,195)),0,1,111⟩
/-- Rotation entry 1135 in the panel certificates modulo 149. -/
noncomputable def e149x1135 : Entry :=
  ⟨((-1415,-1030,1390),(-118,1849,1250),(1726,-718,1225)),3,4,48⟩
/-- Rotation entry 1136 in the panel certificates modulo 149. -/
noncomputable def e149x1136 : Entry := ⟨((-935,-1870,790),(1630,-1210,-935),(1210,185,1870)),3,0,72⟩
/-- Rotation entry 1137 in the panel certificates modulo 149. -/
noncomputable def e149x1137 : Entry :=
  ⟨((-1368,-1224,-1275),(-1275,1800,-360),(1224,507,-1800)),0,1,139⟩
/-- Rotation entry 1138 in the panel certificates modulo 149. -/
noncomputable def e149x1138 : Entry :=
  ⟨((-1800,-1140,675),(1053,-540,1896),(-804,1845,972)),0,3,139⟩
/-- Rotation entry 1139 in the panel certificates modulo 149. -/
noncomputable def e149x1139 : Entry :=
  ⟨((-792,-144,2085),(-1656,-1317,-720),(1275,-1800,360)),0,4,139⟩
/-- Rotation entry 1140 in the panel certificates modulo 149. -/
noncomputable def e149x1140 : Entry := ⟨((-864,-2052,195),(573,-36,2160),(1980,-885,-540)),0,1,111⟩
/-- Rotation entry 1141 in the panel certificates modulo 149. -/
noncomputable def e149x1141 : Entry := ⟨((-1788,-1341,0),(-1260,1680,765),(-459,612,-2100)),0,4,51⟩
/-- Rotation entry 1142 in the panel certificates modulo 149. -/
noncomputable def e149x1142 : Entry :=
  ⟨((1210,-1145,-1490),(-1655,190,-1490),(-890,-1910,745)),1,0,12⟩
/-- Rotation entry 1143 in the panel certificates modulo 149. -/
noncomputable def e149x1143 : Entry :=
  ⟨((-610,-1705,1310),(2090,-790,-55),(-505,-1210,-1810)),1,0,48⟩
/-- Rotation entry 1144 in the panel certificates modulo 149. -/
noncomputable def e149x1144 : Entry := ⟨((-1610,-410,1495),(910,1495,1390),(1255,-1610,910)),1,0,84⟩
/-- Rotation entry 1145 in the panel certificates modulo 149. -/
noncomputable def e149x1145 : Entry :=
  ⟨((195,-540,2160),(1404,-1653,-540),(-1728,-1404,-195)),0,1,17⟩
/-- Rotation entry 1146 in the panel certificates modulo 149. -/
noncomputable def e149x1146 : Entry :=
  ⟨((1260,-1680,765),(-1440,-315,1680),(-1155,-1440,-1260)),0,0,52⟩
/-- Rotation entry 1147 in the panel certificates modulo 149. -/
noncomputable def e149x1147 : Entry := ⟨((610,-1310,1705),(505,1810,1210),(-2090,55,790)),1,0,51⟩
/-- Rotation entry 1148 in the panel certificates modulo 149. -/
noncomputable def e149x1148 : Entry := ⟨((550,-2150,265),(890,-25,-2050),(-1975,-610,-850)),1,0,80⟩
/-- Rotation entry 1149 in the panel certificates modulo 149. -/
noncomputable def e149x1149 : Entry := ⟨((-2185,290,-370),(470,1385,-1690),(10,-1730,-1415)),1,0,94⟩
/-- Rotation entry 1150 in the panel certificates modulo 149. -/
noncomputable def e149x1150 : Entry := ⟨((-2050,-890,-25),(-850,1975,-610),(-265,550,2150)),3,0,96⟩
/-- Rotation entry 1151 in the panel certificates modulo 149. -/
noncomputable def e149x1151 : Entry :=
  ⟨((60,-720,-2115),(-1611,1452,-540),(-1548,-1539,480)),0,1,75⟩
/-- Rotation entry 1152 in the panel certificates modulo 149. -/
noncomputable def e149x1152 : Entry :=
  ⟨((-1053,-804,-1800),(-1896,972,675),(-540,-1845,1140)),0,1,84⟩
/-- Rotation entry 1153 in the panel certificates modulo 149. -/
noncomputable def e149x1153 : Entry := ⟨((-60,-1980,1035),(-99,-1032,-1980),(-2232,99,60)),0,1,103⟩
/-- Rotation entry 1154 in the panel certificates modulo 149. -/
noncomputable def e149x1154 : Entry := ⟨((2052,-864,195),(-36,-573,-2160),(-885,-1980,540)),0,1,125⟩
/-- Rotation entry 1155 in the panel certificates modulo 149. -/
noncomputable def e149x1155 : Entry := ⟨((-144,-1680,1467),(315,1440,1680),(2208,-315,-144)),0,3,32⟩
/-- Rotation entry 1156 in the panel certificates modulo 149. -/
noncomputable def e149x1156 : Entry :=
  ⟨((1155,-1440,1260),(396,-1260,-1803),(-1872,-1155,396)),0,3,46⟩
/-- Rotation entry 1157 in the panel certificates modulo 149. -/
noncomputable def e149x1157 : Entry := ⟨((-720,60,2115),(-1452,1611,-540),(-1539,-1548,-480)),0,4,5⟩
/-- Rotation entry 1158 in the panel certificates modulo 149. -/
noncomputable def e149x1158 : Entry :=
  ⟨((-963,-2016,60),(1116,-588,-1845),(-1680,765,-1260)),0,4,23⟩
/-- Rotation entry 1159 in the panel certificates modulo 149. -/
noncomputable def e149x1159 : Entry :=
  ⟨((-1440,-1155,1260),(-756,1908,885),(-1533,144,-1620)),0,4,32⟩
/-- Rotation entry 1160 in the panel certificates modulo 149. -/
noncomputable def e149x1160 : Entry :=
  ⟨((-1872,396,-1155),(396,-1803,-1260),(-1155,-1260,1440)),0,4,49⟩
/-- Rotation entry 1161 in the panel certificates modulo 149. -/
noncomputable def e149x1161 : Entry :=
  ⟨((-480,-2160,-315),(-1368,549,-1680),(1701,-168,-1440)),0,4,56⟩
/-- Rotation entry 1162 in the panel certificates modulo 149. -/
noncomputable def e149x1162 : Entry := ⟨((-1980,-885,540),(-573,-36,-2160),(-864,2052,195)),0,4,88⟩
/-- Rotation entry 1163 in the panel certificates modulo 149. -/
noncomputable def e149x1163 : Entry :=
  ⟨((-1800,-1275,360),(-1317,1656,-720),(144,-792,-2085)),0,4,131⟩
/-- Rotation entry 1164 in the panel certificates modulo 149. -/
noncomputable def e149x1164 : Entry := ⟨((-675,-2100,360),(1992,-756,-675),(756,117,2100)),0,4,138⟩
/-- Rotation entry 1165 in the panel certificates modulo 149. -/
noncomputable def e149x1165 : Entry :=
  ⟨((-1800,675,1140),(-804,972,-1845),(-1053,-1896,-540)),0,4,142⟩
/-- Rotation entry 1166 in the panel certificates modulo 149. -/
noncomputable def e149x1166 : Entry :=
  ⟨((-540,-2115,-480),(-1845,708,-1044),(-1140,-144,1917)),0,6,17⟩
/-- Rotation entry 1167 in the panel certificates modulo 149. -/
noncomputable def e149x1167 : Entry :=
  ⟨((-315,-1440,-1680),(-480,1701,-1368),(-2160,-168,549)),0,6,32⟩
/-- Rotation entry 1168 in the panel certificates modulo 149. -/
noncomputable def e149x1168 : Entry :=
  ⟨((-675,-1992,756),(2100,-756,-117),(-360,-675,-2100)),0,6,139⟩
/-- Rotation entry 1169 in the panel certificates modulo 149. -/
noncomputable def e149x1169 : Entry :=
  ⟨((-2134,263,-610),(137,-1834,-1270),(-650,-1250,1735)),1,1,88⟩
/-- Rotation entry 1170 in the panel certificates modulo 149. -/
noncomputable def e149x1170 : Entry :=
  ⟨((-1273,-1786,-430),(-314,727,-2090),(-1810,1130,665)),1,4,21⟩
/-- Rotation entry 1171 in the panel certificates modulo 149. -/
noncomputable def e149x1171 : Entry :=
  ⟨((-1810,-1271,-322),(1310,-1730,-535),(-55,622,-2146)),3,6,46⟩
/-- Rotation entry 1172 in the panel certificates modulo 149. -/
noncomputable def e149x1172 : Entry := ⟨((-1035,-1980,60),(1140,-540,1845),(-1620,885,1260)),0,0,94⟩
/-- Rotation entry 1173 in the panel certificates modulo 149. -/
noncomputable def e149x1173 : Entry :=
  ⟨((-360,-1800,-1275),(2100,-675,360),(-675,-1140,1800)),0,0,128⟩
/-- Rotation entry 1174 in the panel certificates modulo 149. -/
noncomputable def e149x1174 : Entry := ⟨((-790,-1870,935),(935,-1210,-1630),(1870,-185,1210)),1,0,2⟩
/-- Rotation entry 1175 in the panel certificates modulo 149. -/
noncomputable def e149x1175 : Entry := ⟨((1390,-1250,1225),(-25,1550,1610),(-1750,-1015,950)),1,0,3⟩
/-- Rotation entry 1176 in the panel certificates modulo 149. -/
noncomputable def e149x1176 : Entry :=
  ⟨((1015,-1550,-1250),(950,1610,-1225),(-1750,-25,-1390)),1,0,17⟩
/-- Rotation entry 1177 in the panel certificates modulo 149. -/
noncomputable def e149x1177 : Entry :=
  ⟨((-1655,-890,1210),(-1490,745,-1490),(-190,1910,1145)),1,0,30⟩
/-- Rotation entry 1178 in the panel certificates modulo 149. -/
noncomputable def e149x1178 : Entry :=
  ⟨((-1910,190,-1145),(890,1655,-1210),(745,-1490,-1490)),1,0,63⟩
/-- Rotation entry 1179 in the panel certificates modulo 149. -/
noncomputable def e149x1179 : Entry :=
  ⟨((-1690,1145,-910),(455,-910,-1990),(-1390,-1690,455)),1,0,73⟩
/-- Rotation entry 1180 in the panel certificates modulo 149. -/
noncomputable def e149x1180 : Entry := ⟨((290,-2185,-370),(1730,-10,1415),(1385,470,-1690)),1,0,85⟩
/-- Rotation entry 1181 in the panel certificates modulo 149. -/
noncomputable def e149x1181 : Entry :=
  ⟨((-650,-1625,1390),(1735,-1250,-650),(1250,890,1625)),1,0,102⟩
/-- Rotation entry 1182 in the panel certificates modulo 149. -/
noncomputable def e149x1182 : Entry :=
  ⟨((-1810,-55,1310),(-1210,-790,-1705),(505,-2090,610)),1,0,104⟩
/-- Rotation entry 1183 in the panel certificates modulo 149. -/
noncomputable def e149x1183 : Entry :=
  ⟨((290,-2215,-70),(-1015,-70,-1990),(1970,290,-1015)),1,0,109⟩
/-- Rotation entry 1184 in the panel certificates modulo 149. -/
noncomputable def e149x1184 : Entry :=
  ⟨((-1415,370,1690),(-1730,-290,-1385),(-10,-2185,470)),1,0,133⟩
/-- Rotation entry 1185 in the panel certificates modulo 149. -/
noncomputable def e149x1185 : Entry := ⟨((-430,-665,2090),(665,1990,770),(-2090,770,-185)),3,0,85⟩
/-- Rotation entry 1186 in the panel certificates modulo 149. -/
noncomputable def e149x1186 : Entry := ⟨((-2139,0,-648),(0,2235,0),(-648,0,2139)),0,3,10⟩
/-- Rotation entry 1187 in the panel certificates modulo 149. -/
noncomputable def e149x1187 : Entry :=
  ⟨((720,-2085,360),(-1317,-144,1800),(-1656,-792,-1275)),0,4,67⟩
/-- Rotation entry 1188 in the panel certificates modulo 149. -/
noncomputable def e149x1188 : Entry := ⟨((-2205,-360,60),(252,-1236,1845),(264,-1827,-1260)),0,4,75⟩
/-- Rotation entry 1189 in the panel certificates modulo 149. -/
noncomputable def e149x1189 : Entry :=
  ⟨((1140,-1845,-540),(-144,-708,2115),(-1917,-1044,-480)),0,4,90⟩
/-- Rotation entry 1190 in the panel certificates modulo 149. -/
noncomputable def e149x1190 : Entry :=
  ⟨((1053,-804,1800),(-540,1845,1140),(-1896,-972,675)),0,4,123⟩
/-- Rotation entry 1191 in the panel certificates modulo 149. -/
noncomputable def e149x1191 : Entry := ⟨((-360,-675,2100),(60,2124,693),(2205,-168,324)),0,6,141⟩
/-- Rotation entry 1192 in the panel certificates modulo 149. -/
noncomputable def e149x1192 : Entry := ⟨((-1886,-55,1198),(665,1810,1130),(-998,1310,-1511)),3,3,63⟩
/-- Rotation entry 1193 in the panel certificates modulo 149. -/
noncomputable def e149x1193 : Entry :=
  ⟨((1310,-1730,-535),(-454,-953,1970),(-1753,-1046,-910)),3,4,46⟩
/-- Rotation entry 1194 in the panel certificates modulo 149. -/
noncomputable def e149x1194 : Entry :=
  ⟨((-675,-2100,-360),(1140,-675,1800),(-1800,360,1275)),0,0,127⟩
/-- Rotation entry 1195 in the panel certificates modulo 149. -/
noncomputable def e149x1195 : Entry :=
  ⟨((-2185,-410,230),(-190,-230,-2215),(-430,2185,-190)),3,0,31⟩
/-- Rotation entry 1196 in the panel certificates modulo 149. -/
noncomputable def e149x1196 : Entry := ⟨((190,-2185,430),(230,-410,-2185),(-2215,-230,-190)),3,0,41⟩
/-- Rotation entry 1197 in the panel certificates modulo 149. -/
noncomputable def e149x1197 : Entry := ⟨((-2215,190,230),(230,2185,410),(-190,430,-2185)),3,0,43⟩
/-- Rotation entry 1198 in the panel certificates modulo 149. -/
noncomputable def e149x1198 : Entry := ⟨((265,-850,2050),(2150,610,-25),(550,-1975,-890)),3,0,52⟩
/-- Rotation entry 1199 in the panel certificates modulo 149. -/
noncomputable def e149x1199 : Entry :=
  ⟨((-1610,950,1225),(-25,1750,-1390),(-1550,-1015,-1250)),3,0,56⟩
/-- Rotation entry 1200 in the panel certificates modulo 149. -/
noncomputable def e149x1200 : Entry := ⟨((70,-1990,1015),(2215,-70,-290),(-290,-1015,-1970)),3,0,79⟩
/-- Rotation entry 1201 in the panel certificates modulo 149. -/
noncomputable def e149x1201 : Entry := ⟨((-770,-1990,-665),(-2090,665,430),(185,-770,2090)),3,0,106⟩
/-- Rotation entry 1202 in the panel certificates modulo 149. -/
noncomputable def e149x1202 : Entry := ⟨((-10,-1730,1415),(-470,1385,1690),(2185,290,370)),3,0,117⟩
/-- Rotation entry 1203 in the panel certificates modulo 149. -/
noncomputable def e149x1203 : Entry :=
  ⟨((-1415,-1690,370),(1730,-1385,290),(-10,-470,-2185)),3,0,132⟩
/-- Rotation entry 1204 in the panel certificates modulo 149. -/
noncomputable def e149x1204 : Entry := ⟨((290,-1385,1730),(-370,1690,1415),(2185,470,10)),3,0,136⟩
/-- Rotation entry 1205 in the panel certificates modulo 149. -/
noncomputable def e149x1205 : Entry :=
  ⟨((-396,-1803,1260),(1155,-1260,-1440),(-1872,-396,-1155)),0,1,47⟩
/-- Rotation entry 1206 in the panel certificates modulo 149. -/
noncomputable def e149x1206 : Entry :=
  ⟨((-1620,-1035,1140),(-1464,1548,-675),(-477,-1236,-1800)),0,1,86⟩
/-- Rotation entry 1207 in the panel certificates modulo 149. -/
noncomputable def e149x1207 : Entry :=
  ⟨((-1236,477,1800),(1548,1464,675),(-1035,1620,-1140)),0,1,88⟩
/-- Rotation entry 1208 in the panel certificates modulo 149. -/
noncomputable def e149x1208 : Entry := ⟨((0,2235,0),(0,0,2235),(2235,0,0)),0,0,0⟩
/-- Rotation entry 1209 in the panel certificates modulo 149. -/
noncomputable def e149x1209 : Entry := ⟨((0,0,2235),(0,2235,0),(2235,0,0)),0,0,0⟩
/-- Rotation entry 1210 in the panel certificates modulo 149. -/
noncomputable def e149x1210 : Entry :=
  ⟨((745,-1490,-1490),(-1490,745,-1490),(-1490,-1490,745)),1,0,0⟩
/-- Rotation entry 1211 in the panel certificates modulo 149. -/
noncomputable def e149x1211 : Entry := ⟨((1490,1490,745),(-1490,745,1490),(745,-1490,1490)),2,0,0⟩
/-- Rotation entry 1212 in the panel certificates modulo 149. -/
noncomputable def e149x1212 : Entry := ⟨((1490,745,1490),(-1490,1490,745),(745,1490,-1490)),3,0,0⟩
/-- Rotation entry 1213 in the panel certificates modulo 149. -/
noncomputable def e149x1213 : Entry :=
  ⟨((1490,745,-1490),(-745,-1490,-1490),(-1490,1490,-745)),4,0,0⟩
/-- Rotation entry 1214 in the panel certificates modulo 149. -/
noncomputable def e149x1214 : Entry :=
  ⟨((-745,-1490,-1490),(1490,745,-1490),(1490,-1490,745)),4,0,0⟩
/-- Rotation entry 1215 in the panel certificates modulo 149. -/
noncomputable def e149x1215 : Entry := ⟨((0,0,-2235),(1341,1788,0),(1788,-1341,0)),0,1,0⟩
/-- Rotation entry 1216 in the panel certificates modulo 149. -/
noncomputable def e149x1216 : Entry := ⟨((0,-2235,0),(1341,0,1788),(1788,0,-1341)),0,2,0⟩
/-- Rotation entry 1217 in the panel certificates modulo 149. -/
noncomputable def e149x1217 : Entry := ⟨((0,-2235,0),(-1341,0,1788),(-1788,0,-1341)),0,3,0⟩
/-- Rotation entry 1218 in the panel certificates modulo 149. -/
noncomputable def e149x1218 : Entry := ⟨((0,0,-2235),(-1341,1788,0),(-1788,-1341,0)),0,4,0⟩
/-- Rotation entry 1219 in the panel certificates modulo 149. -/
noncomputable def e149x1219 : Entry := ⟨((2235,0,0),(0,-1788,1341),(0,-1341,-1788)),0,5,0⟩
/-- Rotation entry 1220 in the panel certificates modulo 149. -/
noncomputable def e149x1220 : Entry := ⟨((2235,0,0),(0,1341,-1788),(0,-1788,-1341)),0,6,0⟩
/-- Rotation entry 1221 in the panel certificates modulo 149. -/
noncomputable def e149x1221 : Entry :=
  ⟨((-745,-1490,-1490),(1490,-1490,745),(1490,745,-1490)),4,0,0⟩
/-- Rotation entry 1222 in the panel certificates modulo 149. -/
noncomputable def e149x1222 : Entry :=
  ⟨((1490,-1490,745),(-745,-1490,-1490),(-1490,-745,1490)),4,0,0⟩
/-- Rotation entry 1223 in the panel certificates modulo 149. -/
noncomputable def e149x1223 : Entry := ⟨((1341,0,-1788),(1788,0,1341),(0,2235,0)),0,3,0⟩
/-- Rotation entry 1224 in the panel certificates modulo 149. -/
noncomputable def e149x1224 : Entry := ⟨((1341,-1788,0),(1788,1341,0),(0,0,2235)),0,4,0⟩
/-- Rotation entry 1225 in the panel certificates modulo 149. -/
noncomputable def e149x1225 : Entry := ⟨((1788,1341,0),(1341,-1788,0),(0,0,-2235)),0,4,0⟩
/-- Rotation entry 1226 in the panel certificates modulo 149. -/
noncomputable def e149x1226 : Entry := ⟨((2085,720,360),(720,-2115,60),(360,60,-2205)),0,0,1⟩
/-- Rotation entry 1227 in the panel certificates modulo 149. -/
noncomputable def e149x1227 : Entry := ⟨((720,-2115,-60),(-360,-60,-2205),(2085,720,-360)),0,0,2⟩
/-- Rotation entry 1228 in the panel certificates modulo 149. -/
noncomputable def e149x1228 : Entry := ⟨((2085,360,-720),(360,-2205,-60),(720,60,2115)),0,0,4⟩
/-- Rotation entry 1229 in the panel certificates modulo 149. -/
noncomputable def e149x1229 : Entry := ⟨((-360,-2205,-60),(-2085,360,-720),(720,-60,-2115)),0,0,5⟩
/-- Rotation entry 1230 in the panel certificates modulo 149. -/
noncomputable def e149x1230 : Entry := ⟨((-720,60,-2115),(-2085,360,720),(360,2205,-60)),0,0,6⟩
/-- Rotation entry 1231 in the panel certificates modulo 149. -/
noncomputable def e149x1231 : Entry := ⟨((360,-60,-2205),(-720,-2115,-60),(2085,-720,360)),0,0,7⟩
/-- Rotation entry 1232 in the panel certificates modulo 149. -/
noncomputable def e149x1232 : Entry := ⟨((2100,-765,0),(765,2100,0),(0,0,2235)),0,0,9⟩
/-- Rotation entry 1233 in the panel certificates modulo 149. -/
noncomputable def e149x1233 : Entry := ⟨((2100,0,-765),(765,0,2100),(0,2235,0)),0,0,10⟩
/-- Rotation entry 1234 in the panel certificates modulo 149. -/
noncomputable def e149x1234 : Entry := ⟨((0,-2235,0),(2100,0,765),(765,0,-2100)),0,0,11⟩
/-- Rotation entry 1235 in the panel certificates modulo 149. -/
noncomputable def e149x1235 : Entry := ⟨((540,480,-2115),(-2160,315,-480),(195,2160,540)),0,0,13⟩
/-- Rotation entry 1236 in the panel certificates modulo 149. -/
noncomputable def e149x1236 : Entry := ⟨((195,2160,-540),(-540,-480,-2115),(2160,-315,-480)),0,0,14⟩
/-- Rotation entry 1237 in the panel certificates modulo 149. -/
noncomputable def e149x1237 : Entry := ⟨((2160,480,-315),(540,-2115,480),(-195,-540,-2160)),0,0,15⟩
/-- Rotation entry 1238 in the panel certificates modulo 149. -/
noncomputable def e149x1238 : Entry := ⟨((540,-2115,-480),(-195,-540,2160),(2160,480,315)),0,0,16⟩
/-- Rotation entry 1239 in the panel certificates modulo 149. -/
noncomputable def e149x1239 : Entry := ⟨((2160,-480,315),(-540,-2115,480),(195,-540,-2160)),0,0,18⟩
/-- Rotation entry 1240 in the panel certificates modulo 149. -/
noncomputable def e149x1240 : Entry := ⟨((540,-480,-2115),(-195,2160,-540),(2160,315,480)),0,0,19⟩
/-- Rotation entry 1241 in the panel certificates modulo 149. -/
noncomputable def e149x1241 : Entry := ⟨((2160,195,-540),(-315,2160,-480),(-480,-540,-2115)),0,0,22⟩
/-- Rotation entry 1242 in the panel certificates modulo 149. -/
noncomputable def e149x1242 : Entry :=
  ⟨((315,-1680,-1440),(-1680,765,-1260),(-1440,-1260,1155)),0,0,23⟩
/-- Rotation entry 1243 in the panel certificates modulo 149. -/
noncomputable def e149x1243 : Entry :=
  ⟨((1680,-765,-1260),(-1440,-1260,-1155),(-315,1680,-1440)),0,0,24⟩
/-- Rotation entry 1244 in the panel certificates modulo 149. -/
noncomputable def e149x1244 : Entry :=
  ⟨((315,-1440,-1680),(-1680,-1260,765),(-1440,1155,-1260)),0,0,25⟩
/-- Rotation entry 1245 in the panel certificates modulo 149. -/
noncomputable def e149x1245 : Entry :=
  ⟨((1440,-1155,-1260),(-1680,-1260,-765),(-315,1440,-1680)),0,0,26⟩
/-- Rotation entry 1246 in the panel certificates modulo 149. -/
noncomputable def e149x1246 : Entry := ⟨((480,-2115,-540),(315,-480,2160),(-2160,-540,195)),0,0,28⟩
/-- Rotation entry 1247 in the panel certificates modulo 149. -/
noncomputable def e149x1247 : Entry := ⟨((-480,-2115,-540),(-315,-480,2160),(2160,-540,195)),0,0,29⟩
/-- Rotation entry 1248 in the panel certificates modulo 149. -/
noncomputable def e149x1248 : Entry := ⟨((2160,-540,-195),(480,2115,-540),(315,480,2160)),0,0,30⟩
/-- Rotation entry 1249 in the panel certificates modulo 149. -/
noncomputable def e149x1249 : Entry :=
  ⟨((1440,1155,1260),(-315,-1440,1680),(1680,-1260,-765)),0,0,31⟩
/-- Rotation entry 1250 in the panel certificates modulo 149. -/
noncomputable def e149x1250 : Entry :=
  ⟨((-315,-1440,-1680),(1680,-1260,765),(1440,1155,-1260)),0,0,32⟩
/-- Rotation entry 1251 in the panel certificates modulo 149. -/
noncomputable def e149x1251 : Entry := ⟨((315,1680,-1440),(-1440,1260,1155),(1680,765,1260)),0,0,33⟩
/-- Rotation entry 1252 in the panel certificates modulo 149. -/
noncomputable def e149x1252 : Entry :=
  ⟨((-315,-1680,-1440),(-1680,-765,1260),(1440,-1260,1155)),0,0,34⟩
/-- Rotation entry 1253 in the panel certificates modulo 149. -/
noncomputable def e149x1253 : Entry := ⟨((480,-540,-2115),(315,2160,-480),(-2160,195,-540)),0,0,35⟩
/-- Rotation entry 1254 in the panel certificates modulo 149. -/
noncomputable def e149x1254 : Entry := ⟨((2160,-195,-540),(480,-540,2115),(315,2160,480)),0,0,36⟩
/-- Rotation entry 1255 in the panel certificates modulo 149. -/
noncomputable def e149x1255 : Entry :=
  ⟨((1680,-315,1440),(-1260,-1440,1155),(765,-1680,-1260)),0,0,37⟩
/-- Rotation entry 1256 in the panel certificates modulo 149. -/
noncomputable def e149x1256 : Entry :=
  ⟨((1680,-315,-1440),(1260,1440,1155),(-765,1680,-1260)),0,0,38⟩
/-- Rotation entry 1257 in the panel certificates modulo 149. -/
noncomputable def e149x1257 : Entry :=
  ⟨((1680,1440,-315),(-1260,1155,-1440),(765,-1260,-1680)),0,0,39⟩
/-- Rotation entry 1258 in the panel certificates modulo 149. -/
noncomputable def e149x1258 : Entry :=
  ⟨((-765,1260,-1680),(1680,1440,315),(1260,-1155,-1440)),0,0,40⟩
/-- Rotation entry 1259 in the panel certificates modulo 149. -/
noncomputable def e149x1259 : Entry :=
  ⟨((765,1260,-1680),(-1680,1440,315),(-1260,-1155,-1440)),0,0,41⟩
/-- Rotation entry 1260 in the panel certificates modulo 149. -/
noncomputable def e149x1260 : Entry :=
  ⟨((1260,1155,-1440),(765,1260,1680),(-1680,1440,-315)),0,0,42⟩
/-- Rotation entry 1261 in the panel certificates modulo 149. -/
noncomputable def e149x1261 : Entry := ⟨((765,1680,1260),(1260,-1440,1155),(1680,315,-1440)),0,0,44⟩
/-- Rotation entry 1262 in the panel certificates modulo 149. -/
noncomputable def e149x1262 : Entry :=
  ⟨((1155,-1440,-1260),(-1260,-1680,765),(-1440,315,-1680)),0,0,45⟩
/-- Rotation entry 1263 in the panel certificates modulo 149. -/
noncomputable def e149x1263 : Entry :=
  ⟨((1155,-1440,1260),(-1260,-1680,-765),(1440,-315,-1680)),0,0,46⟩
/-- Rotation entry 1264 in the panel certificates modulo 149. -/
noncomputable def e149x1264 : Entry :=
  ⟨((1155,-1260,-1440),(-1260,765,-1680),(-1440,-1680,315)),0,0,47⟩
/-- Rotation entry 1265 in the panel certificates modulo 149. -/
noncomputable def e149x1265 : Entry :=
  ⟨((1260,-765,-1680),(-1155,1260,-1440),(1440,1680,315)),0,0,48⟩
/-- Rotation entry 1266 in the panel certificates modulo 149. -/
noncomputable def e149x1266 : Entry :=
  ⟨((1155,1260,-1440),(-1260,-765,-1680),(1440,-1680,-315)),0,0,49⟩
/-- Rotation entry 1267 in the panel certificates modulo 149. -/
noncomputable def e149x1267 : Entry :=
  ⟨((1260,765,-1680),(-1155,-1260,-1440),(-1440,1680,-315)),0,0,50⟩
/-- Rotation entry 1268 in the panel certificates modulo 149. -/
noncomputable def e149x1268 : Entry :=
  ⟨((1260,-1680,-765),(-1155,-1440,1260),(1440,315,1680)),0,0,51⟩
/-- Rotation entry 1269 in the panel certificates modulo 149. -/
noncomputable def e149x1269 : Entry :=
  ⟨((-1155,-1440,-1260),(1260,-1680,765),(1440,315,-1680)),0,0,52⟩
/-- Rotation entry 1270 in the panel certificates modulo 149. -/
noncomputable def e149x1270 : Entry := ⟨((2115,-720,-60),(720,2085,360),(60,360,-2205)),0,0,53⟩
/-- Rotation entry 1271 in the panel certificates modulo 149. -/
noncomputable def e149x1271 : Entry := ⟨((2115,-540,-480),(540,195,2160),(480,2160,-315)),0,0,55⟩
/-- Rotation entry 1272 in the panel certificates modulo 149. -/
noncomputable def e149x1272 : Entry := ⟨((540,195,-2160),(480,2160,315),(-2115,540,-480)),0,0,56⟩
/-- Rotation entry 1273 in the panel certificates modulo 149. -/
noncomputable def e149x1273 : Entry := ⟨((2115,-480,-540),(540,2160,195),(480,-315,2160)),0,0,57⟩
/-- Rotation entry 1274 in the panel certificates modulo 149. -/
noncomputable def e149x1274 : Entry := ⟨((480,-315,-2160),(-540,-2160,195),(-2115,480,-540)),0,0,58⟩
/-- Rotation entry 1275 in the panel certificates modulo 149. -/
noncomputable def e149x1275 : Entry := ⟨((2115,-60,-720),(60,-2205,360),(720,360,2085)),0,0,59⟩
/-- Rotation entry 1276 in the panel certificates modulo 149. -/
noncomputable def e149x1276 : Entry := ⟨((720,360,-2085),(-60,2205,360),(2115,-60,720)),0,0,60⟩
/-- Rotation entry 1277 in the panel certificates modulo 149. -/
noncomputable def e149x1277 : Entry := ⟨((-720,360,-2085),(60,2205,360),(2115,60,-720)),0,0,61⟩
/-- Rotation entry 1278 in the panel certificates modulo 149. -/
noncomputable def e149x1278 : Entry := ⟨((-60,-2205,360),(-2115,-60,-720),(720,-360,-2085)),0,0,62⟩
/-- Rotation entry 1279 in the panel certificates modulo 149. -/
noncomputable def e149x1279 : Entry := ⟨((-480,-315,-2160),(540,-2160,195),(2115,480,-540)),0,0,63⟩
/-- Rotation entry 1280 in the panel certificates modulo 149. -/
noncomputable def e149x1280 : Entry := ⟨((480,315,-2160),(-540,2160,195),(2115,480,540)),0,0,64⟩
/-- Rotation entry 1281 in the panel certificates modulo 149. -/
noncomputable def e149x1281 : Entry := ⟨((-540,195,-2160),(-480,2160,315),(2115,540,-480)),0,0,65⟩
/-- Rotation entry 1282 in the panel certificates modulo 149. -/
noncomputable def e149x1282 : Entry := ⟨((480,-2160,315),(-540,195,2160),(2115,540,480)),0,0,66⟩
/-- Rotation entry 1283 in the panel certificates modulo 149. -/
noncomputable def e149x1283 : Entry := ⟨((720,-2085,360),(-60,360,2205),(2115,720,-60)),0,0,67⟩
/-- Rotation entry 1284 in the panel certificates modulo 149. -/
noncomputable def e149x1284 : Entry := ⟨((-60,360,-2205),(-2115,-720,-60),(720,-2085,-360)),0,0,68⟩
/-- Rotation entry 1285 in the panel certificates modulo 149. -/
noncomputable def e149x1285 : Entry := ⟨((60,720,-2115),(-2205,360,60),(-360,-2085,-720)),0,0,69⟩
/-- Rotation entry 1286 in the panel certificates modulo 149. -/
noncomputable def e149x1286 : Entry := ⟨((360,2085,-720),(-2205,360,-60),(-60,-720,-2115)),0,0,70⟩
/-- Rotation entry 1287 in the panel certificates modulo 149. -/
noncomputable def e149x1287 : Entry := ⟨((2205,-60,360),(-360,-720,2085),(-60,2115,720)),0,0,72⟩
/-- Rotation entry 1288 in the panel certificates modulo 149. -/
noncomputable def e149x1288 : Entry := ⟨((-60,-2115,-720),(360,-720,2085),(2205,60,-360)),0,0,73⟩
/-- Rotation entry 1289 in the panel certificates modulo 149. -/
noncomputable def e149x1289 : Entry := ⟨((2205,60,360),(-60,-2115,720),(360,-720,-2085)),0,0,74⟩
/-- Rotation entry 1290 in the panel certificates modulo 149. -/
noncomputable def e149x1290 : Entry := ⟨((2205,360,-60),(-360,2085,-720),(-60,720,2115)),0,0,75⟩
/-- Rotation entry 1291 in the panel certificates modulo 149. -/
noncomputable def e149x1291 : Entry := ⟨((2205,360,60),(-60,720,-2115),(360,-2085,-720)),0,0,76⟩
/-- Rotation entry 1292 in the panel certificates modulo 149. -/
noncomputable def e149x1292 : Entry := ⟨((2235,0,0),(0,2100,-765),(0,-765,-2100)),0,0,77⟩
/-- Rotation entry 1293 in the panel certificates modulo 149. -/
noncomputable def e149x1293 : Entry := ⟨((2235,0,0),(0,-765,2100),(0,-2100,-765)),0,0,78⟩
/-- Rotation entry 1294 in the panel certificates modulo 149. -/
noncomputable def e149x1294 : Entry :=
  ⟨((-885,-1980,-540),(-1620,1035,-1140),(1260,-60,-1845)),0,0,79⟩
/-- Rotation entry 1295 in the panel certificates modulo 149. -/
noncomputable def e149x1295 : Entry := ⟨((885,1620,-1260),(-1980,1035,-60),(540,1140,1845)),0,0,80⟩
/-- Rotation entry 1296 in the panel certificates modulo 149. -/
noncomputable def e149x1296 : Entry :=
  ⟨((1980,-60,-1035),(540,-1845,1140),(-885,-1260,-1620)),0,0,81⟩
/-- Rotation entry 1297 in the panel certificates modulo 149. -/
noncomputable def e149x1297 : Entry :=
  ⟨((885,540,-1980),(-1260,1845,-60),(-1620,-1140,-1035)),0,0,82⟩
/-- Rotation entry 1298 in the panel certificates modulo 149. -/
noncomputable def e149x1298 : Entry :=
  ⟨((-885,540,-1980),(1260,1845,-60),(1620,-1140,-1035)),0,0,83⟩
/-- Rotation entry 1299 in the panel certificates modulo 149. -/
noncomputable def e149x1299 : Entry := ⟨((1980,60,1035),(-885,1260,1620),(-540,-1845,1140)),0,0,84⟩
/-- Rotation entry 1300 in the panel certificates modulo 149. -/
noncomputable def e149x1300 : Entry :=
  ⟨((1980,1035,-60),(-885,1620,-1260),(540,-1140,-1845)),0,0,85⟩
/-- Rotation entry 1301 in the panel certificates modulo 149. -/
noncomputable def e149x1301 : Entry :=
  ⟨((1140,540,-1845),(-1620,-885,-1260),(1035,-1980,60)),0,0,87⟩
/-- Rotation entry 1302 in the panel certificates modulo 149. -/
noncomputable def e149x1302 : Entry :=
  ⟨((60,-1260,-1845),(-1035,1620,-1140),(1980,885,-540)),0,0,88⟩
/-- Rotation entry 1303 in the panel certificates modulo 149. -/
noncomputable def e149x1303 : Entry := ⟨((1035,-60,-1980),(1140,1845,540),(1620,-1260,885)),0,0,91⟩
/-- Rotation entry 1304 in the panel certificates modulo 149. -/
noncomputable def e149x1304 : Entry := ⟨((1980,-540,-885),(1035,1140,1620),(-60,1845,-1260)),0,0,92⟩
/-- Rotation entry 1305 in the panel certificates modulo 149. -/
noncomputable def e149x1305 : Entry :=
  ⟨((1035,1620,-1140),(-60,-1260,-1845),(1980,-885,540)),0,0,93⟩
/-- Rotation entry 1306 in the panel certificates modulo 149. -/
noncomputable def e149x1306 : Entry :=
  ⟨((1620,-885,-1260),(-1140,540,-1845),(1035,1980,-60)),0,0,94⟩
/-- Rotation entry 1307 in the panel certificates modulo 149. -/
noncomputable def e149x1307 : Entry := ⟨((1845,-1260,60),(540,885,1980),(-1140,-1620,1035)),0,0,95⟩
/-- Rotation entry 1308 in the panel certificates modulo 149. -/
noncomputable def e149x1308 : Entry :=
  ⟨((1845,-540,1140),(-1260,-885,1620),(60,-1980,-1035)),0,0,96⟩
/-- Rotation entry 1309 in the panel certificates modulo 149. -/
noncomputable def e149x1309 : Entry :=
  ⟨((60,1035,-1980),(-1260,-1620,-885),(1845,-1140,-540)),0,0,97⟩
/-- Rotation entry 1310 in the panel certificates modulo 149. -/
noncomputable def e149x1310 : Entry := ⟨((1845,60,1260),(-1140,1035,1620),(540,1980,-885)),0,0,98⟩
/-- Rotation entry 1311 in the panel certificates modulo 149. -/
noncomputable def e149x1311 : Entry := ⟨((1845,-60,-1260),(1140,1035,1620),(-540,1980,-885)),0,0,99⟩
/-- Rotation entry 1312 in the panel certificates modulo 149. -/
noncomputable def e149x1312 : Entry :=
  ⟨((-60,1035,-1980),(-1845,-1140,-540),(1260,-1620,-885)),0,0,100⟩
/-- Rotation entry 1313 in the panel certificates modulo 149. -/
noncomputable def e149x1313 : Entry :=
  ⟨((540,-885,-1980),(1140,-1620,1035),(-1845,-1260,60)),0,0,102⟩
/-- Rotation entry 1314 in the panel certificates modulo 149. -/
noncomputable def e149x1314 : Entry :=
  ⟨((1260,-885,-1620),(-60,-1980,1035),(1845,540,1140)),0,0,103⟩
/-- Rotation entry 1315 in the panel certificates modulo 149. -/
noncomputable def e149x1315 : Entry := ⟨((1845,1260,60),(-1140,1620,1035),(540,-885,1980)),0,0,104⟩
/-- Rotation entry 1316 in the panel certificates modulo 149. -/
noncomputable def e149x1316 : Entry :=
  ⟨((1845,1140,-540),(-1260,1620,-885),(60,-1035,-1980)),0,0,106⟩
/-- Rotation entry 1317 in the panel certificates modulo 149. -/
noncomputable def e149x1317 : Entry :=
  ⟨((-60,-1035,-1980),(1845,-1140,540),(1260,1620,-885)),0,0,107⟩
/-- Rotation entry 1318 in the panel certificates modulo 149. -/
noncomputable def e149x1318 : Entry := ⟨((1845,60,-1260),(540,1980,885),(-1140,1035,-1620)),0,0,108⟩
/-- Rotation entry 1319 in the panel certificates modulo 149. -/
noncomputable def e149x1319 : Entry :=
  ⟨((1845,-1260,-60),(1140,1620,1035),(-540,-885,1980)),0,0,109⟩
/-- Rotation entry 1320 in the panel certificates modulo 149. -/
noncomputable def e149x1320 : Entry := ⟨((1845,-540,-1140),(60,-1980,1035),(1260,885,1620)),0,0,110⟩
/-- Rotation entry 1321 in the panel certificates modulo 149. -/
noncomputable def e149x1321 : Entry :=
  ⟨((1980,-885,-540),(1035,1620,1140),(-60,-1260,1845)),0,0,111⟩
/-- Rotation entry 1322 in the panel certificates modulo 149. -/
noncomputable def e149x1322 : Entry :=
  ⟨((1035,1980,60),(-1620,885,-1260),(1140,-540,-1845)),0,0,112⟩
/-- Rotation entry 1323 in the panel certificates modulo 149. -/
noncomputable def e149x1323 : Entry :=
  ⟨((1620,-1260,-885),(-1140,-1845,540),(1035,-60,1980)),0,0,113⟩
/-- Rotation entry 1324 in the panel certificates modulo 149. -/
noncomputable def e149x1324 : Entry :=
  ⟨((60,-1845,-1260),(-1035,-1140,1620),(1980,-540,885)),0,0,114⟩
/-- Rotation entry 1325 in the panel certificates modulo 149. -/
noncomputable def e149x1325 : Entry :=
  ⟨((1035,-1140,1620),(-60,-1845,-1260),(1980,540,-885)),0,0,115⟩
/-- Rotation entry 1326 in the panel certificates modulo 149. -/
noncomputable def e149x1326 : Entry :=
  ⟨((1140,-1845,540),(-1620,-1260,-885),(1035,60,-1980)),0,0,116⟩
/-- Rotation entry 1327 in the panel certificates modulo 149. -/
noncomputable def e149x1327 : Entry := ⟨((1035,-1980,-60),(1140,540,1845),(1620,885,-1260)),0,0,117⟩
/-- Rotation entry 1328 in the panel certificates modulo 149. -/
noncomputable def e149x1328 : Entry :=
  ⟨((-60,1260,-1845),(1980,885,540),(1035,-1620,-1140)),0,0,118⟩
/-- Rotation entry 1329 in the panel certificates modulo 149. -/
noncomputable def e149x1329 : Entry := ⟨((1980,1035,60),(-885,1620,1260),(-540,1140,-1845)),0,0,119⟩
/-- Rotation entry 1330 in the panel certificates modulo 149. -/
noncomputable def e149x1330 : Entry :=
  ⟨((885,-1980,540),(-1260,-60,1845),(-1620,-1035,-1140)),0,0,120⟩
/-- Rotation entry 1331 in the panel certificates modulo 149. -/
noncomputable def e149x1331 : Entry :=
  ⟨((885,-1260,1620),(-540,-1845,-1140),(1980,60,-1035)),0,0,122⟩
/-- Rotation entry 1332 in the panel certificates modulo 149. -/
noncomputable def e149x1332 : Entry :=
  ⟨((540,-1845,-1140),(-885,-1260,1620),(1980,-60,1035)),0,0,123⟩
/-- Rotation entry 1333 in the panel certificates modulo 149. -/
noncomputable def e149x1333 : Entry :=
  ⟨((-885,-540,-1980),(-1620,-1140,1035),(1260,-1845,-60)),0,0,124⟩
/-- Rotation entry 1334 in the panel certificates modulo 149. -/
noncomputable def e149x1334 : Entry :=
  ⟨((1620,-1035,-1140),(-885,-1980,540),(-1260,60,-1845)),0,0,125⟩
/-- Rotation entry 1335 in the panel certificates modulo 149. -/
noncomputable def e149x1335 : Entry :=
  ⟨((-1140,675,-1800),(675,2100,360),(1800,-360,-1275)),0,0,127⟩
/-- Rotation entry 1336 in the panel certificates modulo 149. -/
noncomputable def e149x1336 : Entry :=
  ⟨((2100,-675,360),(-675,-1140,1800),(-360,-1800,-1275)),0,0,128⟩
/-- Rotation entry 1337 in the panel certificates modulo 149. -/
noncomputable def e149x1337 : Entry :=
  ⟨((-360,1275,-1800),(-2100,360,675),(-675,-1800,-1140)),0,0,129⟩
/-- Rotation entry 1338 in the panel certificates modulo 149. -/
noncomputable def e149x1338 : Entry := ⟨((1800,1275,-360),(675,-360,2100),(-1140,1800,675)),0,0,131⟩
/-- Rotation entry 1339 in the panel certificates modulo 149. -/
noncomputable def e149x1339 : Entry := ⟨((360,1275,-1800),(2100,360,675),(675,-1800,-1140)),0,0,132⟩
/-- Rotation entry 1340 in the panel certificates modulo 149. -/
noncomputable def e149x1340 : Entry :=
  ⟨((1140,675,-1800),(-675,2100,360),(-1800,-360,-1275)),0,0,134⟩
/-- Rotation entry 1341 in the panel certificates modulo 149. -/
noncomputable def e149x1341 : Entry :=
  ⟨((1140,-1800,675),(-675,360,2100),(-1800,-1275,-360)),0,0,137⟩
/-- Rotation entry 1342 in the panel certificates modulo 149. -/
noncomputable def e149x1342 : Entry :=
  ⟨((675,2100,-360),(1800,-360,1275),(1140,-675,-1800)),0,0,138⟩
/-- Rotation entry 1343 in the panel certificates modulo 149. -/
noncomputable def e149x1343 : Entry := ⟨((1275,-1800,360),(360,675,2100),(1800,1140,-675)),0,0,139⟩
/-- Rotation entry 1344 in the panel certificates modulo 149. -/
noncomputable def e149x1344 : Entry := ⟨((1800,1140,675),(-1275,1800,360),(-360,-675,2100)),0,0,141⟩
/-- Rotation entry 1345 in the panel certificates modulo 149. -/
noncomputable def e149x1345 : Entry := ⟨((1800,-675,-1140),(1275,360,1800),(360,2100,-675)),0,0,142⟩
/-- Rotation entry 1346 in the panel certificates modulo 149. -/
noncomputable def e149x1346 : Entry := ⟨((1800,675,1140),(-1275,360,1800),(-360,2100,-675)),0,0,143⟩
/-- Rotation entry 1347 in the panel certificates modulo 149. -/
noncomputable def e149x1347 : Entry := ⟨((1275,1800,360),(-1800,1140,675),(-360,675,-2100)),0,0,144⟩
/-- Rotation entry 1348 in the panel certificates modulo 149. -/
noncomputable def e149x1348 : Entry := ⟨((1275,360,-1800),(360,2100,675),(1800,-675,1140)),0,0,145⟩
/-- Rotation entry 1349 in the panel certificates modulo 149. -/
noncomputable def e149x1349 : Entry :=
  ⟨((675,1800,-1140),(-2100,360,-675),(-360,1275,1800)),0,0,148⟩
/-- Rotation entry 1350 in the panel certificates modulo 149. -/
noncomputable def e149x1350 : Entry :=
  ⟨((2100,360,-675),(675,-1800,1140),(-360,-1275,-1800)),0,0,149⟩
/-- Rotation entry 1351 in the panel certificates modulo 149. -/
noncomputable def e149x1351 : Entry := ⟨((2100,675,360),(-675,1140,1800),(360,-1800,1275)),0,0,150⟩
/-- Rotation entry 1352 in the panel certificates modulo 149. -/
noncomputable def e149x1352 : Entry := ⟨((1990,910,455),(-455,1690,-1390),(910,-1145,-1690)),2,0,8⟩
/-- Rotation entry 1353 in the panel certificates modulo 149. -/
noncomputable def e149x1353 : Entry :=
  ⟨((1735,1270,-610),(1390,-1385,1070),(-230,1210,1865)),2,0,17⟩
/-- Rotation entry 1354 in the panel certificates modulo 149. -/
noncomputable def e149x1354 : Entry := ⟨((1210,-1655,890),(-1145,190,1910),(1490,1490,745)),2,0,20⟩
/-- Rotation entry 1355 in the panel certificates modulo 149. -/
noncomputable def e149x1355 : Entry :=
  ⟨((1865,-1210,-230),(1070,1385,1390),(-610,-1270,1735)),2,0,27⟩
/-- Rotation entry 1356 in the panel certificates modulo 149. -/
noncomputable def e149x1356 : Entry := ⟨((890,-1975,550),(25,610,2150),(2050,850,-265)),2,0,43⟩
/-- Rotation entry 1357 in the panel certificates modulo 149. -/
noncomputable def e149x1357 : Entry :=
  ⟨((1730,-265,1390),(1310,1130,-1415),(535,-1910,-1030)),2,0,71⟩
/-- Rotation entry 1358 in the panel certificates modulo 149. -/
noncomputable def e149x1358 : Entry := ⟨((2215,70,290),(70,1990,-1015),(-290,1015,1970)),2,0,86⟩
/-- Rotation entry 1359 in the panel certificates modulo 149. -/
noncomputable def e149x1359 : Entry := ⟨((1310,-1810,55),(610,505,2090),(1705,1210,-790)),2,0,89⟩
/-- Rotation entry 1360 in the panel certificates modulo 149. -/
noncomputable def e149x1360 : Entry := ⟨((-665,-2090,-430),(1990,-770,665),(770,185,-2090)),2,0,90⟩
/-- Rotation entry 1361 in the panel certificates modulo 149. -/
noncomputable def e149x1361 : Entry := ⟨((1970,-1015,-290),(290,-70,2215),(-1015,-1990,70)),2,0,105⟩
/-- Rotation entry 1362 in the panel certificates modulo 149. -/
noncomputable def e149x1362 : Entry :=
  ⟨((1625,650,1390),(890,1250,-1625),(1250,-1735,-650)),2,0,121⟩
/-- Rotation entry 1363 in the panel certificates modulo 149. -/
noncomputable def e149x1363 : Entry := ⟨((550,-2150,-265),(-890,25,-2050),(1975,610,-850)),2,0,126⟩
/-- Rotation entry 1364 in the panel certificates modulo 149. -/
noncomputable def e149x1364 : Entry := ⟨((935,2030,10),(1970,-910,535),(490,-215,-2170)),2,0,133⟩
/-- Rotation entry 1365 in the panel certificates modulo 149. -/
noncomputable def e149x1365 : Entry :=
  ⟨((1270,-1385,-1210),(610,-1070,1865),(1735,1390,230)),2,0,135⟩
/-- Rotation entry 1366 in the panel certificates modulo 149. -/
noncomputable def e149x1366 : Entry := ⟨((490,-1865,1130),(1930,910,665),(1015,-830,-1810)),2,0,140⟩
/-- Rotation entry 1367 in the panel certificates modulo 149. -/
noncomputable def e149x1367 : Entry :=
  ⟨((1070,-610,-1865),(-1390,-1735,-230),(1385,-1270,1210)),2,0,147⟩
/-- Rotation entry 1368 in the panel certificates modulo 149. -/
noncomputable def e149x1368 : Entry :=
  ⟨((1910,-890,-745),(-190,-1655,1490),(1145,1210,1490)),3,0,12⟩
/-- Rotation entry 1369 in the panel certificates modulo 149. -/
noncomputable def e149x1369 : Entry := ⟨((1865,910,830),(-490,1930,-1015),(1130,-665,-1810)),3,0,17⟩
/-- Rotation entry 1370 in the panel certificates modulo 149. -/
noncomputable def e149x1370 : Entry :=
  ⟨((-950,-1225,-1610),(-1750,1390,-25),(1015,1250,-1550)),3,0,20⟩
/-- Rotation entry 1371 in the panel certificates modulo 149. -/
noncomputable def e149x1371 : Entry :=
  ⟨((1865,-230,-1210),(-610,1735,-1270),(1070,1390,1385)),3,0,21⟩
/-- Rotation entry 1372 in the panel certificates modulo 149. -/
noncomputable def e149x1372 : Entry := ⟨((2215,-190,-230),(190,-430,2185),(-230,-2185,-410)),3,0,43⟩
/-- Rotation entry 1373 in the panel certificates modulo 149. -/
noncomputable def e149x1373 : Entry :=
  ⟨((1145,910,-1690),(-1690,-455,-1390),(-910,1990,455)),3,0,54⟩
/-- Rotation entry 1374 in the panel certificates modulo 149. -/
noncomputable def e149x1374 : Entry := ⟨((1625,1390,650),(890,-1625,1250),(1250,-650,-1735)),3,0,86⟩
/-- Rotation entry 1375 in the panel certificates modulo 149. -/
noncomputable def e149x1375 : Entry := ⟨((2185,-370,-290),(10,1415,-1730),(470,1690,1385)),3,0,90⟩
/-- Rotation entry 1376 in the panel certificates modulo 149. -/
noncomputable def e149x1376 : Entry :=
  ⟨((505,-610,-2090),(1210,-1705,790),(-1810,-1310,-55)),3,0,105⟩
/-- Rotation entry 1377 in the panel certificates modulo 149. -/
noncomputable def e149x1377 : Entry := ⟨((2215,290,70),(70,-1015,1990),(-290,1970,1015)),3,0,121⟩
/-- Rotation entry 1378 in the panel certificates modulo 149. -/
noncomputable def e149x1378 : Entry :=
  ⟨((-910,-665,-1930),(-1865,1130,490),(830,1810,-1015)),3,0,133⟩
/-- Rotation entry 1379 in the panel certificates modulo 149. -/
noncomputable def e149x1379 : Entry := ⟨((2030,-935,-10),(-910,-1970,-535),(215,490,-2170)),3,0,135⟩
/-- Rotation entry 1380 in the panel certificates modulo 149. -/
noncomputable def e149x1380 : Entry := ⟨((-290,1385,-1730),(370,-1690,-1415),(2185,470,10)),3,0,136⟩
/-- Rotation entry 1381 in the panel certificates modulo 149. -/
noncomputable def e149x1381 : Entry :=
  ⟨((230,1390,-1735),(-1865,1070,610),(-1210,-1385,-1270)),3,0,140⟩
/-- Rotation entry 1382 in the panel certificates modulo 149. -/
noncomputable def e149x1382 : Entry := ⟨((1930,665,910),(490,1130,-1865),(1015,-1810,-830)),3,0,146⟩
/-- Rotation entry 1383 in the panel certificates modulo 149. -/
noncomputable def e149x1383 : Entry := ⟨((1415,370,-1690),(-10,2185,470),(1730,-290,1385)),3,0,147⟩
/-- Rotation entry 1384 in the panel certificates modulo 149. -/
noncomputable def e149x1384 : Entry :=
  ⟨((792,-1275,-1656),(-2085,-360,-720),(144,1800,-1317)),0,3,3⟩
/-- Rotation entry 1385 in the panel certificates modulo 149. -/
noncomputable def e149x1385 : Entry := ⟨((1452,-540,-1611),(-1539,480,-1548),(-720,-2115,60)),0,3,8⟩
/-- Rotation entry 1386 in the panel certificates modulo 149. -/
noncomputable def e149x1386 : Entry := ⟨((-459,1260,-1788),(612,-1680,-1341),(2100,765,0)),0,3,12⟩
/-- Rotation entry 1387 in the panel certificates modulo 149. -/
noncomputable def e149x1387 : Entry :=
  ⟨((1917,-1140,144),(-1044,-1845,-708),(-480,-540,2115)),0,3,21⟩
/-- Rotation entry 1388 in the panel certificates modulo 149. -/
noncomputable def e149x1388 : Entry := ⟨((-36,885,-2052),(573,-1980,-864),(2160,540,195)),0,3,27⟩
/-- Rotation entry 1389 in the panel certificates modulo 149. -/
noncomputable def e149x1389 : Entry :=
  ⟨((1548,-480,-1539),(-1611,-540,-1452),(60,-2115,720)),0,3,71⟩
/-- Rotation entry 1390 in the panel certificates modulo 149. -/
noncomputable def e149x1390 : Entry := ⟨((573,-2160,36),(-1980,-540,-885),(-864,-195,2052)),0,3,89⟩
/-- Rotation entry 1391 in the panel certificates modulo 149. -/
noncomputable def e149x1391 : Entry :=
  ⟨((1053,-1800,-804),(-540,-1140,1845),(1896,675,972)),0,3,126⟩
/-- Rotation entry 1392 in the panel certificates modulo 149. -/
noncomputable def e149x1392 : Entry := ⟨((675,360,-2100),(-2124,-60,-693),(168,-2205,-324)),0,3,130⟩
/-- Rotation entry 1393 in the panel certificates modulo 149. -/
noncomputable def e149x1393 : Entry := ⟨((756,-2100,117),(675,360,2100),(-1992,-675,756)),0,3,136⟩
/-- Rotation entry 1394 in the panel certificates modulo 149. -/
noncomputable def e149x1394 : Entry :=
  ⟨((1800,-1140,675),(-477,-1620,-1464),(1236,1035,-1548)),0,3,146⟩
/-- Rotation entry 1395 in the panel certificates modulo 149. -/
noncomputable def e149x1395 : Entry :=
  ⟨((-722,-1625,-1354),(-2050,890,25),(521,1250,-1778)),2,3,101⟩
/-- Rotation entry 1396 in the panel certificates modulo 149. -/
noncomputable def e149x1396 : Entry := ⟨((60,2205,360),(-720,360,-2085),(2115,60,-720)),0,0,61⟩
/-- Rotation entry 1397 in the panel certificates modulo 149. -/
noncomputable def e149x1397 : Entry := ⟨((1980,540,885),(-60,-1845,1260),(-1035,1140,1620)),0,0,89⟩
/-- Rotation entry 1398 in the panel certificates modulo 149. -/
noncomputable def e149x1398 : Entry := ⟨((1140,-1800,675),(1800,1275,360),(675,-360,-2100)),0,0,137⟩
/-- Rotation entry 1399 in the panel certificates modulo 149. -/
noncomputable def e149x1399 : Entry := ⟨((770,185,-2090),(-1990,770,-665),(665,2090,430)),2,0,90⟩
/-- Rotation entry 1400 in the panel certificates modulo 149. -/
noncomputable def e149x1400 : Entry := ⟨((55,-1310,-1810),(790,1705,-1210),(2090,-610,505)),2,0,120⟩
/-- Rotation entry 1401 in the panel certificates modulo 149. -/
noncomputable def e149x1401 : Entry := ⟨((2030,-10,-935),(215,-2170,490),(-910,-535,-1970)),2,0,130⟩
/-- Rotation entry 1402 in the panel certificates modulo 149. -/
noncomputable def e149x1402 : Entry :=
  ⟨((1221,-720,-1728),(1728,-360,1371),(-720,-2085,360)),0,3,54⟩
/-- Rotation entry 1403 in the panel certificates modulo 149. -/
noncomputable def e149x1403 : Entry := ⟨((168,-675,-2124),(-2205,-360,-60),(-324,2100,-693)),0,3,76⟩
/-- Rotation entry 1404 in the panel certificates modulo 149. -/
noncomputable def e149x1404 : Entry := ⟨((360,-2205,-60),(-720,-60,-2115),(2085,360,-720)),0,0,4⟩
/-- Rotation entry 1405 in the panel certificates modulo 149. -/
noncomputable def e149x1405 : Entry := ⟨((1415,-1690,370),(-10,470,2185),(1730,1385,-290)),2,0,129⟩
/-- Rotation entry 1406 in the panel certificates modulo 149. -/
noncomputable def e149x1406 : Entry := ⟨((665,-1930,910),(-1130,490,1865),(1810,1015,830)),2,0,136⟩
/-- Rotation entry 1407 in the panel certificates modulo 149. -/
noncomputable def e149x1407 : Entry := ⟨((1884,1035,-612),(-963,1980,384),(-720,60,-2115)),0,3,6⟩
/-- Rotation entry 1408 in the panel certificates modulo 149. -/
noncomputable def e149x1408 : Entry := ⟨((0,1341,-1788),(-2235,0,0),(0,1788,1341)),0,6,0⟩
/-- Rotation entry 1409 in the panel certificates modulo 149. -/
noncomputable def e149x1409 : Entry := ⟨((720,-60,-2115),(-360,-2205,-60),(2085,-360,720)),0,0,5⟩
/-- Rotation entry 1410 in the panel certificates modulo 149. -/
noncomputable def e149x1410 : Entry := ⟨((-540,480,-2115),(-2160,-315,480),(-195,2160,540)),0,0,20⟩
/-- Rotation entry 1411 in the panel certificates modulo 149. -/
noncomputable def e149x1411 : Entry := ⟨((2160,-540,195),(-315,-480,2160),(-480,-2115,-540)),0,0,29⟩
/-- Rotation entry 1412 in the panel certificates modulo 149. -/
noncomputable def e149x1412 : Entry :=
  ⟨((1260,-765,-1680),(-1440,-1680,-315),(1155,-1260,1440)),0,0,48⟩
/-- Rotation entry 1413 in the panel certificates modulo 149. -/
noncomputable def e149x1413 : Entry := ⟨((1620,-1260,885),(-1035,60,1980),(1140,1845,540)),0,0,91⟩
/-- Rotation entry 1414 in the panel certificates modulo 149. -/
noncomputable def e149x1414 : Entry :=
  ⟨((-1620,-1035,-1140),(885,-1980,540),(1260,60,-1845)),0,0,120⟩
/-- Rotation entry 1415 in the panel certificates modulo 149. -/
noncomputable def e149x1415 : Entry :=
  ⟨((1810,-665,1130),(-1015,-1930,490),(830,-910,-1865)),2,0,28⟩
/-- Rotation entry 1416 in the panel certificates modulo 149. -/
noncomputable def e149x1416 : Entry := ⟨((1870,-935,-790),(1210,1630,935),(-185,1210,-1870)),2,0,62⟩
/-- Rotation entry 1417 in the panel certificates modulo 149. -/
noncomputable def e149x1417 : Entry :=
  ⟨((1310,1130,-1415),(-535,1910,1030),(1730,-265,1390)),2,0,71⟩
/-- Rotation entry 1418 in the panel certificates modulo 149. -/
noncomputable def e149x1418 : Entry :=
  ⟨((1625,-1390,-650),(1250,650,1735),(-890,-1625,1250)),2,0,79⟩
/-- Rotation entry 1419 in the panel certificates modulo 149. -/
noncomputable def e149x1419 : Entry := ⟨((1975,850,-610),(550,265,2150),(-890,2050,-25)),2,0,84⟩
/-- Rotation entry 1420 in the panel certificates modulo 149. -/
noncomputable def e149x1420 : Entry := ⟨((70,1990,-1015),(2215,70,290),(290,-1015,-1970)),2,0,86⟩
/-- Rotation entry 1421 in the panel certificates modulo 149. -/
noncomputable def e149x1421 : Entry := ⟨((1495,-1610,410),(910,1255,1610),(1390,910,-1495)),2,0,94⟩
/-- Rotation entry 1422 in the panel certificates modulo 149. -/
noncomputable def e149x1422 : Entry := ⟨((890,1250,-1625),(1625,650,1390),(-1250,1735,650)),2,0,121⟩
/-- Rotation entry 1423 in the panel certificates modulo 149. -/
noncomputable def e149x1423 : Entry := ⟨((1930,910,665),(490,-1865,1130),(1015,-830,-1810)),2,0,140⟩
/-- Rotation entry 1424 in the panel certificates modulo 149. -/
noncomputable def e149x1424 : Entry := ⟨((2170,-215,-490),(10,-2030,935),(535,910,1970)),2,0,141⟩
/-- Rotation entry 1425 in the panel certificates modulo 149. -/
noncomputable def e149x1425 : Entry :=
  ⟨((-470,10,-2185),(-1385,-1730,290),(1690,-1415,-370)),2,0,143⟩
/-- Rotation entry 1426 in the panel certificates modulo 149. -/
noncomputable def e149x1426 : Entry :=
  ⟨((-1490,-745,-1490),(190,1910,-1145),(1655,-890,-1210)),3,0,28⟩
/-- Rotation entry 1427 in the panel certificates modulo 149. -/
noncomputable def e149x1427 : Entry :=
  ⟨((535,1730,-1310),(-1910,-265,-1130),(-1030,1390,1415)),3,0,44⟩
/-- Rotation entry 1428 in the panel certificates modulo 149. -/
noncomputable def e149x1428 : Entry :=
  ⟨((-265,-1730,-1390),(-1910,-535,1030),(-1130,1310,-1415)),3,0,62⟩
/-- Rotation entry 1429 in the panel certificates modulo 149. -/
noncomputable def e149x1429 : Entry :=
  ⟨((745,1490,-1490),(-1910,1145,190),(-890,-1210,-1655)),3,0,66⟩
/-- Rotation entry 1430 in the panel certificates modulo 149. -/
noncomputable def e149x1430 : Entry := ⟨((-290,-1015,-1970),(-2215,70,290),(-70,1990,-1015)),3,0,79⟩
/-- Rotation entry 1431 in the panel certificates modulo 149. -/
noncomputable def e149x1431 : Entry := ⟨((1385,1690,470),(-290,-370,2185),(1730,-1415,-10)),3,0,84⟩
/-- Rotation entry 1432 in the panel certificates modulo 149. -/
noncomputable def e149x1432 : Entry := ⟨((10,1415,-1730),(-2185,370,290),(-470,-1690,-1385)),3,0,90⟩
/-- Rotation entry 1433 in the panel certificates modulo 149. -/
noncomputable def e149x1433 : Entry :=
  ⟨((1990,-1015,70),(-1015,-1970,290),(-70,-290,-2215)),3,0,115⟩
/-- Rotation entry 1434 in the panel certificates modulo 149. -/
noncomputable def e149x1434 : Entry :=
  ⟨((-470,-2185,10),(-1385,290,-1730),(1690,-370,-1415)),3,0,141⟩
/-- Rotation entry 1435 in the panel certificates modulo 149. -/
noncomputable def e149x1435 : Entry := ⟨((1368,480,1701),(-549,2160,-168),(1680,315,-1440)),0,3,44⟩
/-- Rotation entry 1436 in the panel certificates modulo 149. -/
noncomputable def e149x1436 : Entry := ⟨((2115,540,480),(-708,1845,1044),(144,1140,-1917)),0,3,66⟩
/-- Rotation entry 1437 in the panel certificates modulo 149. -/
noncomputable def e149x1437 : Entry := ⟨((1980,540,885),(-864,-195,2052),(573,-2160,36)),0,3,89⟩
/-- Rotation entry 1438 in the panel certificates modulo 149. -/
noncomputable def e149x1438 : Entry :=
  ⟨((-1260,885,-1620),(-1512,-1620,291),(1059,-1260,-1512)),0,3,101⟩
/-- Rotation entry 1439 in the panel certificates modulo 149. -/
noncomputable def e149x1439 : Entry :=
  ⟨((1236,1800,477),(-1035,1140,-1620),(1548,-675,-1464)),0,3,115⟩
/-- Rotation entry 1440 in the panel certificates modulo 149. -/
noncomputable def e149x1440 : Entry :=
  ⟨((1275,-360,-1800),(-1656,720,-1317),(792,2085,144)),0,3,143⟩
/-- Rotation entry 1441 in the panel certificates modulo 149. -/
noncomputable def e149x1441 : Entry := ⟨((0,-2235,0),(-2100,0,765),(-765,0,-2100)),0,0,10⟩
/-- Rotation entry 1442 in the panel certificates modulo 149. -/
noncomputable def e149x1442 : Entry := ⟨((2160,315,-480),(-540,480,-2115),(195,-2160,-540)),0,0,20⟩
/-- Rotation entry 1443 in the panel certificates modulo 149. -/
noncomputable def e149x1443 : Entry :=
  ⟨((1440,-1260,-1155),(-1680,-765,-1260),(-315,-1680,1440)),0,0,33⟩
/-- Rotation entry 1444 in the panel certificates modulo 149. -/
noncomputable def e149x1444 : Entry := ⟨((2115,-60,-720),(720,360,2085),(60,-2205,360)),0,0,59⟩
/-- Rotation entry 1445 in the panel certificates modulo 149. -/
noncomputable def e149x1445 : Entry := ⟨((-60,-720,-2115),(360,2085,-720),(2205,-360,60)),0,0,70⟩
/-- Rotation entry 1446 in the panel certificates modulo 149. -/
noncomputable def e149x1446 : Entry :=
  ⟨((885,1620,-1260),(-540,-1140,-1845),(1980,-1035,60)),0,0,80⟩
/-- Rotation entry 1447 in the panel certificates modulo 149. -/
noncomputable def e149x1447 : Entry :=
  ⟨((-60,-1980,1035),(-1845,-540,-1140),(1260,-885,-1620)),0,0,103⟩
/-- Rotation entry 1448 in the panel certificates modulo 149. -/
noncomputable def e149x1448 : Entry := ⟨((1800,-1140,-675),(1275,1800,360),(360,-675,2100)),0,0,144⟩
/-- Rotation entry 1449 in the panel certificates modulo 149. -/
noncomputable def e149x1449 : Entry :=
  ⟨((2100,360,-675),(-675,1800,-1140),(-360,-1275,-1800)),0,0,149⟩
/-- Rotation entry 1450 in the panel certificates modulo 149. -/
noncomputable def e149x1450 : Entry := ⟨((1865,830,910),(-490,-1015,1930),(1130,-1810,-665)),2,0,14⟩
/-- Rotation entry 1451 in the panel certificates modulo 149. -/
noncomputable def e149x1451 : Entry :=
  ⟨((1145,1910,190),(-1210,890,-1655),(1490,-745,-1490)),2,0,15⟩
/-- Rotation entry 1452 in the panel certificates modulo 149. -/
noncomputable def e149x1452 : Entry :=
  ⟨((1390,-1385,1070),(-1735,-1270,610),(230,-1210,-1865)),2,0,17⟩
/-- Rotation entry 1453 in the panel certificates modulo 149. -/
noncomputable def e149x1453 : Entry := ⟨((-290,370,-2185),(-1385,1690,470),(1730,1415,10)),2,0,81⟩
/-- Rotation entry 1454 in the panel certificates modulo 149. -/
noncomputable def e149x1454 : Entry := ⟨((185,770,-2090),(-770,1990,665),(2090,665,430)),2,0,107⟩
/-- Rotation entry 1455 in the panel certificates modulo 149. -/
noncomputable def e149x1455 : Entry :=
  ⟨((370,-1415,-1690),(-290,-1730,1385),(-2185,-10,-470)),2,0,127⟩
/-- Rotation entry 1456 in the panel certificates modulo 149. -/
noncomputable def e149x1456 : Entry := ⟨((1970,-910,535),(935,2030,10),(-490,215,2170)),2,0,133⟩
/-- Rotation entry 1457 in the panel certificates modulo 149. -/
noncomputable def e149x1457 : Entry :=
  ⟨((830,-1015,1810),(-910,-1930,-665),(1865,-490,-1130)),2,0,148⟩
/-- Rotation entry 1458 in the panel certificates modulo 149. -/
noncomputable def e149x1458 : Entry := ⟨((1990,455,910),(-455,-1390,1690),(910,-1690,-1145)),3,0,6⟩
/-- Rotation entry 1459 in the panel certificates modulo 149. -/
noncomputable def e149x1459 : Entry :=
  ⟨((1390,1070,-1385),(1735,-610,1270),(230,-1865,-1210)),3,0,14⟩
/-- Rotation entry 1460 in the panel certificates modulo 149. -/
noncomputable def e149x1460 : Entry :=
  ⟨((1750,-25,1390),(1015,1550,-1250),(950,-1610,-1225)),3,0,15⟩
/-- Rotation entry 1461 in the panel certificates modulo 149. -/
noncomputable def e149x1461 : Entry :=
  ⟨((535,1730,-1310),(-1910,-265,-1130),(1030,-1390,-1415)),3,0,44⟩
/-- Rotation entry 1462 in the panel certificates modulo 149. -/
noncomputable def e149x1462 : Entry := ⟨((550,-265,-2150),(-890,-2050,25),(1975,-850,610)),3,0,81⟩
/-- Rotation entry 1463 in the panel certificates modulo 149. -/
noncomputable def e149x1463 : Entry := ⟨((1970,-290,-1015),(290,2215,-70),(-1015,70,-1990)),3,0,102⟩
/-- Rotation entry 1464 in the panel certificates modulo 149. -/
noncomputable def e149x1464 : Entry := ⟨((-850,610,-1975),(265,2150,550),(2050,-25,-890)),3,0,107⟩
/-- Rotation entry 1465 in the panel certificates modulo 149. -/
noncomputable def e149x1465 : Entry := ⟨((665,910,-1930),(-1130,1865,490),(1810,830,1015)),3,0,127⟩
/-- Rotation entry 1466 in the panel certificates modulo 149. -/
noncomputable def e149x1466 : Entry :=
  ⟨((1070,-1865,-610),(-1390,-230,-1735),(1385,1210,-1270)),3,0,129⟩
/-- Rotation entry 1467 in the panel certificates modulo 149. -/
noncomputable def e149x1467 : Entry :=
  ⟨((830,1810,-1015),(-910,-665,-1930),(1865,-1130,-490)),3,0,133⟩
/-- Rotation entry 1468 in the panel certificates modulo 149. -/
noncomputable def e149x1468 : Entry :=
  ⟨((370,-1690,-1415),(-290,1385,-1730),(-2185,-470,-10)),3,0,136⟩
/-- Rotation entry 1469 in the panel certificates modulo 149. -/
noncomputable def e149x1469 : Entry := ⟨((-935,-10,-2030),(-490,2170,215),(1970,535,-910)),3,0,148⟩
/-- Rotation entry 1470 in the panel certificates modulo 149. -/
noncomputable def e149x1470 : Entry := ⟨((612,-1680,-1341),(-459,1260,-1788),(-2100,-765,0)),0,3,12⟩
/-- Rotation entry 1471 in the panel certificates modulo 149. -/
noncomputable def e149x1471 : Entry := ⟨((1845,1260,-60),(-1116,1680,963),(-588,765,-2016)),0,3,102⟩
/-- Rotation entry 1472 in the panel certificates modulo 149. -/
noncomputable def e149x1472 : Entry :=
  ⟨((1140,1035,-1620),(1152,1140,1539),(1539,-1620,48)),0,3,105⟩
/-- Rotation entry 1473 in the panel certificates modulo 149. -/
noncomputable def e149x1473 : Entry :=
  ⟨((1275,-360,1800),(-1224,-1800,507),(1368,-1275,-1224)),0,3,140⟩
/-- Rotation entry 1474 in the panel certificates modulo 149. -/
noncomputable def e149x1474 : Entry := ⟨((2085,360,720),(720,60,-2115),(360,-2205,60)),0,0,3⟩
/-- Rotation entry 1475 in the panel certificates modulo 149. -/
noncomputable def e149x1475 : Entry := ⟨((2085,-720,360),(360,-60,-2205),(720,2115,60)),0,0,7⟩
/-- Rotation entry 1476 in the panel certificates modulo 149. -/
noncomputable def e149x1476 : Entry := ⟨((-720,-2115,60),(-2085,720,360),(360,-60,2205)),0,0,8⟩
/-- Rotation entry 1477 in the panel certificates modulo 149. -/
noncomputable def e149x1477 : Entry := ⟨((0,0,-2235),(2100,765,0),(765,-2100,0)),0,0,12⟩
/-- Rotation entry 1478 in the panel certificates modulo 149. -/
noncomputable def e149x1478 : Entry := ⟨((2160,-315,480),(540,480,-2115),(-195,-2160,-540)),0,0,13⟩
/-- Rotation entry 1479 in the panel certificates modulo 149. -/
noncomputable def e149x1479 : Entry := ⟨((540,-2115,480),(-2160,-480,315),(195,540,2160)),0,0,15⟩
/-- Rotation entry 1480 in the panel certificates modulo 149. -/
noncomputable def e149x1480 : Entry := ⟨((195,-540,2160),(-540,-2115,-480),(2160,-480,-315)),0,0,17⟩
/-- Rotation entry 1481 in the panel certificates modulo 149. -/
noncomputable def e149x1481 : Entry := ⟨((2160,315,480),(540,-480,-2115),(195,-2160,540)),0,0,19⟩
/-- Rotation entry 1482 in the panel certificates modulo 149. -/
noncomputable def e149x1482 : Entry := ⟨((315,-1440,1680),(-1440,1155,1260),(1680,1260,765)),0,0,26⟩
/-- Rotation entry 1483 in the panel certificates modulo 149. -/
noncomputable def e149x1483 : Entry :=
  ⟨((-315,-1440,-1680),(-1680,1260,-765),(1440,1155,-1260)),0,0,32⟩
/-- Rotation entry 1484 in the panel certificates modulo 149. -/
noncomputable def e149x1484 : Entry :=
  ⟨((-315,-1680,-1440),(1680,765,-1260),(1440,-1260,1155)),0,0,34⟩
/-- Rotation entry 1485 in the panel certificates modulo 149. -/
noncomputable def e149x1485 : Entry :=
  ⟨((765,-1680,1260),(-1680,315,1440),(-1260,-1440,-1155)),0,0,38⟩
/-- Rotation entry 1486 in the panel certificates modulo 149. -/
noncomputable def e149x1486 : Entry :=
  ⟨((1680,-1440,-315),(1260,1155,1440),(-765,-1260,1680)),0,0,41⟩
/-- Rotation entry 1487 in the panel certificates modulo 149. -/
noncomputable def e149x1487 : Entry := ⟨((765,1260,1680),(1260,1155,-1440),(1680,-1440,315)),0,0,42⟩
/-- Rotation entry 1488 in the panel certificates modulo 149. -/
noncomputable def e149x1488 : Entry :=
  ⟨((-765,-1680,1260),(1680,315,1440),(1260,-1440,-1155)),0,0,43⟩
/-- Rotation entry 1489 in the panel certificates modulo 149. -/
noncomputable def e149x1489 : Entry :=
  ⟨((1260,-1440,1155),(765,1680,1260),(-1680,-315,1440)),0,0,44⟩
/-- Rotation entry 1490 in the panel certificates modulo 149. -/
noncomputable def e149x1490 : Entry :=
  ⟨((-1155,-1260,-1440),(1260,765,-1680),(1440,-1680,315)),0,0,50⟩
/-- Rotation entry 1491 in the panel certificates modulo 149. -/
noncomputable def e149x1491 : Entry := ⟨((1440,315,-1680),(1155,1440,1260),(1260,-1680,765)),0,0,52⟩
/-- Rotation entry 1492 in the panel certificates modulo 149. -/
noncomputable def e149x1492 : Entry := ⟨((-720,-2085,360),(60,360,2205),(2115,-720,60)),0,0,54⟩
/-- Rotation entry 1493 in the panel certificates modulo 149. -/
noncomputable def e149x1493 : Entry := ⟨((-480,-2160,-315),(540,195,-2160),(2115,-540,480)),0,0,56⟩
/-- Rotation entry 1494 in the panel certificates modulo 149. -/
noncomputable def e149x1494 : Entry := ⟨((-540,-2160,195),(-480,315,2160),(2115,-480,540)),0,0,58⟩
/-- Rotation entry 1495 in the panel certificates modulo 149. -/
noncomputable def e149x1495 : Entry := ⟨((540,-2160,195),(480,315,2160),(-2115,-480,540)),0,0,63⟩
/-- Rotation entry 1496 in the panel certificates modulo 149. -/
noncomputable def e149x1496 : Entry := ⟨((480,-2160,-315),(-540,195,-2160),(-2115,-540,480)),0,0,65⟩
/-- Rotation entry 1497 in the panel certificates modulo 149. -/
noncomputable def e149x1497 : Entry := ⟨((60,-2115,720),(-2205,60,360),(-360,-720,-2085)),0,0,71⟩
/-- Rotation entry 1498 in the panel certificates modulo 149. -/
noncomputable def e149x1498 : Entry :=
  ⟨((1620,-1140,-1035),(-885,540,-1980),(-1260,-1845,60)),0,0,83⟩
/-- Rotation entry 1499 in the panel certificates modulo 149. -/
noncomputable def e149x1499 : Entry := ⟨((-60,-1845,1260),(1980,540,885),(1035,-1140,-1620)),0,0,89⟩
/-- Rotation entry 1500 in the panel certificates modulo 149. -/
noncomputable def e149x1500 : Entry := ⟨((1035,60,1980),(-1620,-1260,885),(1140,-1845,-540)),0,0,90⟩
/-- Rotation entry 1501 in the panel certificates modulo 149. -/
noncomputable def e149x1501 : Entry :=
  ⟨((60,-1845,1260),(-1980,540,885),(-1035,-1140,-1620)),0,0,92⟩
/-- Rotation entry 1502 in the panel certificates modulo 149. -/
noncomputable def e149x1502 : Entry := ⟨((1845,-1140,-540),(60,1035,-1980),(1260,1620,885)),0,0,97⟩
/-- Rotation entry 1503 in the panel certificates modulo 149. -/
noncomputable def e149x1503 : Entry :=
  ⟨((1260,-1620,-885),(-60,1035,-1980),(1845,1140,540)),0,0,100⟩
/-- Rotation entry 1504 in the panel certificates modulo 149. -/
noncomputable def e149x1504 : Entry := ⟨((1260,-885,1620),(-1845,-540,1140),(60,1980,1035)),0,0,101⟩
/-- Rotation entry 1505 in the panel certificates modulo 149. -/
noncomputable def e149x1505 : Entry :=
  ⟨((1140,1035,-1620),(540,-1980,-885),(1845,-60,1260)),0,0,105⟩
/-- Rotation entry 1506 in the panel certificates modulo 149. -/
noncomputable def e149x1506 : Entry :=
  ⟨((60,-1980,1035),(-1260,-885,-1620),(1845,-540,-1140)),0,0,110⟩
/-- Rotation entry 1507 in the panel certificates modulo 149. -/
noncomputable def e149x1507 : Entry :=
  ⟨((885,-1980,540),(-1620,-1035,-1140),(-1260,-60,1845)),0,0,120⟩
/-- Rotation entry 1508 in the panel certificates modulo 149. -/
noncomputable def e149x1508 : Entry :=
  ⟨((-885,-1980,540),(1260,-60,1845),(1620,-1035,-1140)),0,0,125⟩
/-- Rotation entry 1509 in the panel certificates modulo 149. -/
noncomputable def e149x1509 : Entry :=
  ⟨((1980,-1035,-60),(540,1140,-1845),(-885,-1620,-1260)),0,0,126⟩
/-- Rotation entry 1510 in the panel certificates modulo 149. -/
noncomputable def e149x1510 : Entry :=
  ⟨((675,-360,2100),(1800,1275,-360),(1140,-1800,-675)),0,0,131⟩
/-- Rotation entry 1511 in the panel certificates modulo 149. -/
noncomputable def e149x1511 : Entry := ⟨((2100,360,675),(-675,1800,1140),(360,1275,-1800)),0,0,132⟩
/-- Rotation entry 1512 in the panel certificates modulo 149. -/
noncomputable def e149x1512 : Entry :=
  ⟨((675,-1140,1800),(-2100,-675,360),(-360,1800,1275)),0,0,133⟩
/-- Rotation entry 1513 in the panel certificates modulo 149. -/
noncomputable def e149x1513 : Entry :=
  ⟨((-1140,-1800,675),(675,360,2100),(1800,-1275,-360)),0,0,136⟩
/-- Rotation entry 1514 in the panel certificates modulo 149. -/
noncomputable def e149x1514 : Entry :=
  ⟨((1800,-360,1275),(675,2100,-360),(1140,-675,-1800)),0,0,138⟩
/-- Rotation entry 1515 in the panel certificates modulo 149. -/
noncomputable def e149x1515 : Entry := ⟨((1275,360,1800),(-1800,675,1140),(-360,-2100,675)),0,0,142⟩
/-- Rotation entry 1516 in the panel certificates modulo 149. -/
noncomputable def e149x1516 : Entry :=
  ⟨((-360,-1800,1275),(-2100,675,360),(-675,-1140,-1800)),0,0,147⟩
/-- Rotation entry 1517 in the panel certificates modulo 149. -/
noncomputable def e149x1517 : Entry :=
  ⟨((1910,-745,-890),(-190,1490,-1655),(1145,1490,1210)),2,0,11⟩
/-- Rotation entry 1518 in the panel certificates modulo 149. -/
noncomputable def e149x1518 : Entry :=
  ⟨((-950,-1610,-1225),(-1750,-25,1390),(1015,-1550,1250)),2,0,18⟩
/-- Rotation entry 1519 in the panel certificates modulo 149. -/
noncomputable def e149x1519 : Entry := ⟨((2215,-230,-190),(190,2185,-430),(-230,-410,-2185)),2,0,40⟩
/-- Rotation entry 1520 in the panel certificates modulo 149. -/
noncomputable def e149x1520 : Entry :=
  ⟨((1145,-1690,910),(-910,455,1990),(-1690,-1390,-455)),2,0,61⟩
/-- Rotation entry 1521 in the panel certificates modulo 149. -/
noncomputable def e149x1521 : Entry :=
  ⟨((505,-2090,-610),(1210,790,-1705),(-1810,-55,-1310)),2,0,102⟩
/-- Rotation entry 1522 in the panel certificates modulo 149. -/
noncomputable def e149x1522 : Entry := ⟨((2185,-290,-370),(10,-1730,1415),(470,1385,1690)),2,0,112⟩
/-- Rotation entry 1523 in the panel certificates modulo 149. -/
noncomputable def e149x1523 : Entry := ⟨((2030,-10,-935),(-910,-535,-1970),(215,-2170,490)),2,0,130⟩
/-- Rotation entry 1524 in the panel certificates modulo 149. -/
noncomputable def e149x1524 : Entry :=
  ⟨((230,-1735,1390),(-1865,610,1070),(-1210,-1270,-1385)),2,0,146⟩
/-- Rotation entry 1525 in the panel certificates modulo 149. -/
noncomputable def e149x1525 : Entry :=
  ⟨((1735,-610,1270),(1390,1070,-1385),(-230,1865,1210)),3,0,14⟩
/-- Rotation entry 1526 in the panel certificates modulo 149. -/
noncomputable def e149x1526 : Entry := ⟨((1210,890,-1655),(-1145,1910,190),(1490,745,1490)),3,0,18⟩
/-- Rotation entry 1527 in the panel certificates modulo 149. -/
noncomputable def e149x1527 : Entry := ⟨((890,550,-1975),(25,2150,610),(2050,-265,850)),3,0,40⟩
/-- Rotation entry 1528 in the panel certificates modulo 149. -/
noncomputable def e149x1528 : Entry :=
  ⟨((1310,-1415,1130),(-535,1030,1910),(1730,1390,-265)),3,0,69⟩
/-- Rotation entry 1529 in the panel certificates modulo 149. -/
noncomputable def e149x1529 : Entry := ⟨((-665,-430,-2090),(1990,665,-770),(770,-2090,185)),3,0,112⟩
/-- Rotation entry 1530 in the panel certificates modulo 149. -/
noncomputable def e149x1530 : Entry := ⟨((1310,55,-1810),(610,2090,505),(1705,-790,1210)),3,0,118⟩
/-- Rotation entry 1531 in the panel certificates modulo 149. -/
noncomputable def e149x1531 : Entry :=
  ⟨((1270,-1210,-1385),(610,1865,-1070),(1735,230,1390)),3,0,130⟩
/-- Rotation entry 1532 in the panel certificates modulo 149. -/
noncomputable def e149x1532 : Entry := ⟨((935,10,2030),(1970,535,-910),(490,-2170,-215)),3,0,148⟩
/-- Rotation entry 1533 in the panel certificates modulo 149. -/
noncomputable def e149x1533 : Entry :=
  ⟨((792,-1656,-1275),(-2085,-720,-360),(144,-1317,1800)),0,4,1⟩
/-- Rotation entry 1534 in the panel certificates modulo 149. -/
noncomputable def e149x1534 : Entry := ⟨((1452,-1611,-540),(-1539,-1548,480),(-720,60,-2115)),0,4,6⟩
/-- Rotation entry 1535 in the panel certificates modulo 149. -/
noncomputable def e149x1535 : Entry := ⟨((-459,-1788,1260),(612,-1341,-1680),(2100,0,765)),0,4,11⟩
/-- Rotation entry 1536 in the panel certificates modulo 149. -/
noncomputable def e149x1536 : Entry := ⟨((2160,195,540),(-573,864,1980),(36,2052,-885)),0,4,21⟩
/-- Rotation entry 1537 in the panel certificates modulo 149. -/
noncomputable def e149x1537 : Entry :=
  ⟨((1917,144,-1140),(-1044,-708,-1845),(-480,2115,-540)),0,4,27⟩
/-- Rotation entry 1538 in the panel certificates modulo 149. -/
noncomputable def e149x1538 : Entry :=
  ⟨((1548,-1539,-480),(-1611,-1452,-540),(60,720,-2115)),0,4,69⟩
/-- Rotation entry 1539 in the panel certificates modulo 149. -/
noncomputable def e149x1539 : Entry := ⟨((1053,-804,-1800),(-540,1845,-1140),(1896,972,675)),0,4,81⟩
/-- Rotation entry 1540 in the panel certificates modulo 149. -/
noncomputable def e149x1540 : Entry := ⟨((573,36,-2160),(-1980,-885,-540),(-864,2052,-195)),0,4,118⟩
/-- Rotation entry 1541 in the panel certificates modulo 149. -/
noncomputable def e149x1541 : Entry := ⟨((756,117,-2100),(675,2100,360),(-1992,756,-675)),0,4,127⟩
/-- Rotation entry 1542 in the panel certificates modulo 149. -/
noncomputable def e149x1542 : Entry := ⟨((675,-2100,360),(-2124,-693,-60),(168,-324,-2205)),0,4,135⟩
/-- Rotation entry 1543 in the panel certificates modulo 149. -/
noncomputable def e149x1543 : Entry :=
  ⟨((1800,675,-1140),(-477,-1464,-1620),(1236,-1548,1035)),0,4,140⟩
/-- Rotation entry 1544 in the panel certificates modulo 149. -/
noncomputable def e149x1544 : Entry :=
  ⟨((-722,-1354,-1625),(-2050,25,890),(521,-1778,1250)),3,4,107⟩
/-- Rotation entry 1545 in the panel certificates modulo 149. -/
noncomputable def e149x1545 : Entry := ⟨((1980,885,540),(-60,1260,-1845),(-1035,1620,1140)),0,0,118⟩
/-- Rotation entry 1546 in the panel certificates modulo 149. -/
noncomputable def e149x1546 : Entry :=
  ⟨((1990,665,-770),(-665,-430,-2090),(-770,2090,-185)),3,0,112⟩
/-- Rotation entry 1547 in the panel certificates modulo 149. -/
noncomputable def e149x1547 : Entry := ⟨((1884,-612,1035),(-963,384,1980),(-720,-2115,60)),0,4,8⟩
/-- Rotation entry 1548 in the panel certificates modulo 149. -/
noncomputable def e149x1548 : Entry := ⟨((1140,675,-1800),(1800,360,1275),(675,-2100,-360)),0,0,134⟩
/-- Rotation entry 1549 in the panel certificates modulo 149. -/
noncomputable def e149x1549 : Entry := ⟨((55,-1810,-1310),(790,-1210,1705),(2090,505,-610)),3,0,82⟩
/-- Rotation entry 1550 in the panel certificates modulo 149. -/
noncomputable def e149x1550 : Entry := ⟨((2030,-935,-10),(215,490,-2170),(-910,-1970,-535)),3,0,135⟩
/-- Rotation entry 1551 in the panel certificates modulo 149. -/
noncomputable def e149x1551 : Entry :=
  ⟨((1221,-1728,-720),(1728,1371,-360),(-720,360,-2085)),0,4,61⟩
/-- Rotation entry 1552 in the panel certificates modulo 149. -/
noncomputable def e149x1552 : Entry := ⟨((168,-2124,-675),(-2205,-60,-360),(-324,-693,2100)),0,4,74⟩
/-- Rotation entry 1553 in the panel certificates modulo 149. -/
noncomputable def e149x1553 : Entry :=
  ⟨((1750,1390,-25),(1015,-1250,1550),(950,-1225,-1610)),2,0,13⟩
/-- Rotation entry 1554 in the panel certificates modulo 149. -/
noncomputable def e149x1554 : Entry :=
  ⟨((535,-1310,1730),(-1910,-1130,-265),(1030,-1415,-1390)),2,0,42⟩
/-- Rotation entry 1555 in the panel certificates modulo 149. -/
noncomputable def e149x1555 : Entry := ⟨((-850,-1975,610),(265,550,2150),(2050,-890,-25)),2,0,101⟩
/-- Rotation entry 1556 in the panel certificates modulo 149. -/
noncomputable def e149x1556 : Entry := ⟨((-935,-2030,-10),(-490,215,2170),(1970,-910,535)),2,0,133⟩
/-- Rotation entry 1557 in the panel certificates modulo 149. -/
noncomputable def e149x1557 : Entry :=
  ⟨((1145,190,1910),(-1210,-1655,890),(1490,-1490,-745)),3,0,13⟩
/-- Rotation entry 1558 in the panel certificates modulo 149. -/
noncomputable def e149x1558 : Entry := ⟨((185,-2090,770),(-770,665,1990),(2090,430,665)),3,0,101⟩
/-- Rotation entry 1559 in the panel certificates modulo 149. -/
noncomputable def e149x1559 : Entry := ⟨((-290,-2185,370),(-1385,470,1690),(1730,10,1415)),3,0,126⟩
/-- Rotation entry 1560 in the panel certificates modulo 149. -/
noncomputable def e149x1560 : Entry := ⟨((2170,-490,-215),(10,935,-2030),(535,1970,910)),3,0,143⟩
/-- Rotation entry 1561 in the panel certificates modulo 149. -/
noncomputable def e149x1561 : Entry := ⟨((1970,535,-910),(935,10,2030),(-490,2170,215)),3,0,148⟩
/-- Rotation entry 1562 in the panel certificates modulo 149. -/
noncomputable def e149x1562 : Entry := ⟨((612,-1341,-1680),(-459,-1788,1260),(-2100,0,-765)),0,4,11⟩
/-- Rotation entry 1563 in the panel certificates modulo 149. -/
noncomputable def e149x1563 : Entry := ⟨((1368,1701,480),(-549,-168,2160),(1680,-1440,315)),0,4,42⟩
/-- Rotation entry 1564 in the panel certificates modulo 149. -/
noncomputable def e149x1564 : Entry :=
  ⟨((1140,-1620,1035),(1152,1539,1140),(1539,48,-1620)),0,4,102⟩
/-- Rotation entry 1565 in the panel certificates modulo 149. -/
noncomputable def e149x1565 : Entry := ⟨((1845,-60,1260),(-1116,963,1680),(-588,-2016,765)),0,4,105⟩
/-- Rotation entry 1566 in the panel certificates modulo 149. -/
noncomputable def e149x1566 : Entry :=
  ⟨((1275,-1800,-360),(-1656,-1317,720),(792,144,2085)),0,4,141⟩
/-- Rotation entry 1567 in the panel certificates modulo 149. -/
noncomputable def e149x1567 : Entry :=
  ⟨((1275,1800,-360),(-1224,507,-1800),(1368,-1224,-1275)),0,4,146⟩
/-- Rotation entry 1568 in the panel certificates modulo 149. -/
noncomputable def e149x1568 : Entry := ⟨((0,-1788,1341),(-2235,0,0),(0,1341,1788)),0,5,0⟩
/-- Rotation entry 1569 in the panel certificates modulo 149. -/
noncomputable def e149x1569 : Entry := ⟨((-540,-2115,480),(-2160,480,-315),(-195,540,2160)),0,0,18⟩
/-- Rotation entry 1570 in the panel certificates modulo 149. -/
noncomputable def e149x1570 : Entry :=
  ⟨((1260,-1680,-765),(-1440,-315,-1680),(1155,1440,-1260)),0,0,51⟩
/-- Rotation entry 1571 in the panel certificates modulo 149. -/
noncomputable def e149x1571 : Entry :=
  ⟨((-1620,-1140,-1035),(885,540,-1980),(1260,-1845,60)),0,0,82⟩
/-- Rotation entry 1572 in the panel certificates modulo 149. -/
noncomputable def e149x1572 : Entry :=
  ⟨((540,-1980,-885),(1140,1035,-1620),(-1845,60,-1260)),0,0,105⟩
/-- Rotation entry 1573 in the panel certificates modulo 149. -/
noncomputable def e149x1573 : Entry := ⟨((1620,885,-1260),(-1035,1980,60),(1140,540,1845)),0,0,117⟩
/-- Rotation entry 1574 in the panel certificates modulo 149. -/
noncomputable def e149x1574 : Entry :=
  ⟨((-1490,-1490,-745),(190,-1145,1910),(1655,-1210,-890)),2,0,35⟩
/-- Rotation entry 1575 in the panel certificates modulo 149. -/
noncomputable def e149x1575 : Entry :=
  ⟨((535,-1310,1730),(-1910,-1130,-265),(-1030,1415,1390)),2,0,42⟩
/-- Rotation entry 1576 in the panel certificates modulo 149. -/
noncomputable def e149x1576 : Entry :=
  ⟨((745,-1490,1490),(-1910,190,1145),(-890,-1655,-1210)),2,0,64⟩
/-- Rotation entry 1577 in the panel certificates modulo 149. -/
noncomputable def e149x1577 : Entry :=
  ⟨((-265,-1390,-1730),(-1910,1030,-535),(-1130,-1415,1310)),2,0,68⟩
/-- Rotation entry 1578 in the panel certificates modulo 149. -/
noncomputable def e149x1578 : Entry := ⟨((1990,70,-1015),(-1015,290,-1970),(-70,-2215,-290)),2,0,93⟩
/-- Rotation entry 1579 in the panel certificates modulo 149. -/
noncomputable def e149x1579 : Entry :=
  ⟨((10,-1730,1415),(-2185,290,370),(-470,-1385,-1690)),2,0,112⟩
/-- Rotation entry 1580 in the panel certificates modulo 149. -/
noncomputable def e149x1580 : Entry := ⟨((1385,470,1690),(290,-2185,370),(1730,-10,-1415)),2,0,119⟩
/-- Rotation entry 1581 in the panel certificates modulo 149. -/
noncomputable def e149x1581 : Entry :=
  ⟨((-290,-1970,-1015),(-2215,290,70),(-70,-1015,1990)),2,0,124⟩
/-- Rotation entry 1582 in the panel certificates modulo 149. -/
noncomputable def e149x1582 : Entry := ⟨((-290,-1730,1385),(370,-1415,-1690),(2185,10,470)),2,0,127⟩
/-- Rotation entry 1583 in the panel certificates modulo 149. -/
noncomputable def e149x1583 : Entry :=
  ⟨((1810,1130,-665),(-1015,490,-1930),(830,-1865,-910)),3,0,35⟩
/-- Rotation entry 1584 in the panel certificates modulo 149. -/
noncomputable def e149x1584 : Entry := ⟨((1870,-790,-935),(1210,935,1630),(-185,-1870,1210)),3,0,68⟩
/-- Rotation entry 1585 in the panel certificates modulo 149. -/
noncomputable def e149x1585 : Entry := ⟨((890,-1625,1250),(1625,1390,650),(-1250,650,1735)),3,0,86⟩
/-- Rotation entry 1586 in the panel certificates modulo 149. -/
noncomputable def e149x1586 : Entry := ⟨((770,-2090,185),(-1990,-665,770),(665,430,2090)),3,0,112⟩
/-- Rotation entry 1587 in the panel certificates modulo 149. -/
noncomputable def e149x1587 : Entry := ⟨((1495,410,-1610),(910,1610,1255),(1390,-1495,910)),3,0,113⟩
/-- Rotation entry 1588 in the panel certificates modulo 149. -/
noncomputable def e149x1588 : Entry := ⟨((1975,-610,850),(550,2150,265),(-890,-25,2050)),3,0,119⟩
/-- Rotation entry 1589 in the panel certificates modulo 149. -/
noncomputable def e149x1589 : Entry := ⟨((70,-1015,1990),(2215,290,70),(290,-1970,-1015)),3,0,121⟩
/-- Rotation entry 1590 in the panel certificates modulo 149. -/
noncomputable def e149x1590 : Entry :=
  ⟨((1625,-650,-1390),(1250,1735,650),(-890,1250,-1625)),3,0,124⟩
/-- Rotation entry 1591 in the panel certificates modulo 149. -/
noncomputable def e149x1591 : Entry := ⟨((-10,-935,2030),(535,1970,910),(2170,-490,-215)),3,0,143⟩
/-- Rotation entry 1592 in the panel certificates modulo 149. -/
noncomputable def e149x1592 : Entry := ⟨((2115,480,540),(-144,1917,-1140),(708,-1044,-1845)),0,4,64⟩
/-- Rotation entry 1593 in the panel certificates modulo 149. -/
noncomputable def e149x1593 : Entry :=
  ⟨((1236,477,1800),(-1035,-1620,1140),(1548,-1464,-675)),0,4,93⟩
/-- Rotation entry 1594 in the panel certificates modulo 149. -/
noncomputable def e149x1594 : Entry :=
  ⟨((-1260,-1620,885),(-1512,291,-1620),(1059,-1512,-1260)),0,4,107⟩
/-- Rotation entry 1595 in the panel certificates modulo 149. -/
noncomputable def e149x1595 : Entry := ⟨((1980,885,540),(-864,2052,-195),(573,36,-2160)),0,4,118⟩
/-- Rotation entry 1596 in the panel certificates modulo 149. -/
noncomputable def e149x1596 : Entry := ⟨((0,2235,0),(0,0,2235),(-2235,0,0)),0,0,0⟩
/-- Rotation entry 1597 in the panel certificates modulo 149. -/
noncomputable def e149x1597 : Entry := ⟨((0,0,2235),(0,2235,0),(-2235,0,0)),0,0,0⟩
/-- Rotation entry 1598 in the panel certificates modulo 149. -/
noncomputable def e149x1598 : Entry :=
  ⟨((-1490,745,-1490),(745,-1490,-1490),(1490,1490,-745)),1,0,0⟩
/-- Rotation entry 1599 in the panel certificates modulo 149. -/
noncomputable def e149x1599 : Entry := ⟨((-1490,745,1490),(1490,1490,745),(745,-1490,1490)),2,0,0⟩
/-- Rotation entry 1600 in the panel certificates modulo 149. -/
noncomputable def e149x1600 : Entry := ⟨((-1490,1490,745),(1490,745,1490),(745,1490,-1490)),3,0,0⟩
/-- Rotation entry 1601 in the panel certificates modulo 149. -/
noncomputable def e149x1601 : Entry := ⟨((-1490,745,1490),(1490,1490,745),(-745,1490,-1490)),2,0,0⟩
/-- Rotation entry 1602 in the panel certificates modulo 149. -/
noncomputable def e149x1602 : Entry := ⟨((-1490,1490,745),(1490,745,1490),(-745,-1490,1490)),3,0,0⟩
/-- Rotation entry 1603 in the panel certificates modulo 149. -/
noncomputable def e149x1603 : Entry := ⟨((-2235,0,0),(0,-1788,1341),(0,-1341,-1788)),0,5,0⟩
/-- Rotation entry 1604 in the panel certificates modulo 149. -/
noncomputable def e149x1604 : Entry := ⟨((-2235,0,0),(0,1341,-1788),(0,-1788,-1341)),0,6,0⟩
/-- Rotation entry 1605 in the panel certificates modulo 149. -/
noncomputable def e149x1605 : Entry :=
  ⟨((745,-1490,-1490),(-1490,-1490,745),(-1490,745,-1490)),1,0,0⟩
/-- Rotation entry 1606 in the panel certificates modulo 149. -/
noncomputable def e149x1606 : Entry :=
  ⟨((-1490,-1490,745),(745,-1490,-1490),(1490,-745,1490)),1,0,0⟩
/-- Rotation entry 1607 in the panel certificates modulo 149. -/
noncomputable def e149x1607 : Entry := ⟨((-1341,-1788,0),(-1788,1341,0),(0,0,2235)),0,1,0⟩
/-- Rotation entry 1608 in the panel certificates modulo 149. -/
noncomputable def e149x1608 : Entry := ⟨((-1341,0,-1788),(-1788,0,1341),(0,2235,0)),0,2,0⟩
/-- Rotation entry 1609 in the panel certificates modulo 149. -/
noncomputable def e149x1609 : Entry := ⟨((-1788,1341,0),(-1341,-1788,0),(0,0,-2235)),0,1,0⟩
/-- Rotation entry 1610 in the panel certificates modulo 149. -/
noncomputable def e149x1610 : Entry := ⟨((-360,-60,-2205),(720,-2115,-60),(-2085,-720,360)),0,0,2⟩
/-- Rotation entry 1611 in the panel certificates modulo 149. -/
noncomputable def e149x1611 : Entry := ⟨((720,60,-2115),(2085,360,720),(-360,2205,-60)),0,0,3⟩
/-- Rotation entry 1612 in the panel certificates modulo 149. -/
noncomputable def e149x1612 : Entry := ⟨((360,-2205,-60),(2085,360,-720),(-720,-60,-2115)),0,0,4⟩
/-- Rotation entry 1613 in the panel certificates modulo 149. -/
noncomputable def e149x1613 : Entry := ⟨((-2085,360,-720),(-360,-2205,-60),(-720,60,2115)),0,0,5⟩
/-- Rotation entry 1614 in the panel certificates modulo 149. -/
noncomputable def e149x1614 : Entry := ⟨((-720,-2115,-60),(360,-60,-2205),(-2085,720,-360)),0,0,7⟩
/-- Rotation entry 1615 in the panel certificates modulo 149. -/
noncomputable def e149x1615 : Entry := ⟨((-2085,720,360),(-720,-2115,60),(-360,60,-2205)),0,0,8⟩
/-- Rotation entry 1616 in the panel certificates modulo 149. -/
noncomputable def e149x1616 : Entry := ⟨((-2100,0,-765),(-765,0,2100),(0,2235,0)),0,0,11⟩
/-- Rotation entry 1617 in the panel certificates modulo 149. -/
noncomputable def e149x1617 : Entry := ⟨((-2100,-765,0),(-765,2100,0),(0,0,2235)),0,0,12⟩
/-- Rotation entry 1618 in the panel certificates modulo 149. -/
noncomputable def e149x1618 : Entry := ⟨((-540,-480,-2115),(195,2160,-540),(-2160,315,480)),0,0,14⟩
/-- Rotation entry 1619 in the panel certificates modulo 149. -/
noncomputable def e149x1619 : Entry := ⟨((-2160,-480,315),(540,-2115,480),(-195,-540,-2160)),0,0,15⟩
/-- Rotation entry 1620 in the panel certificates modulo 149. -/
noncomputable def e149x1620 : Entry := ⟨((-540,-2115,-480),(195,-540,2160),(-2160,480,315)),0,0,17⟩
/-- Rotation entry 1621 in the panel certificates modulo 149. -/
noncomputable def e149x1621 : Entry := ⟨((-2160,480,-315),(-540,-2115,480),(195,-540,-2160)),0,0,18⟩
/-- Rotation entry 1622 in the panel certificates modulo 149. -/
noncomputable def e149x1622 : Entry :=
  ⟨((-195,2160,-540),(540,-480,-2115),(-2160,-315,-480)),0,0,19⟩
/-- Rotation entry 1623 in the panel certificates modulo 149. -/
noncomputable def e149x1623 : Entry := ⟨((-540,480,-2115),(2160,315,-480),(-195,2160,540)),0,0,20⟩
/-- Rotation entry 1624 in the panel certificates modulo 149. -/
noncomputable def e149x1624 : Entry :=
  ⟨((-2160,-195,-540),(-480,-540,2115),(315,-2160,-480)),0,0,21⟩
/-- Rotation entry 1625 in the panel certificates modulo 149. -/
noncomputable def e149x1625 : Entry := ⟨((-480,-540,-2115),(-315,2160,-480),(2160,195,-540)),0,0,22⟩
/-- Rotation entry 1626 in the panel certificates modulo 149. -/
noncomputable def e149x1626 : Entry :=
  ⟨((315,-1680,-1440),(1680,-765,1260),(-1440,-1260,1155)),0,0,23⟩
/-- Rotation entry 1627 in the panel certificates modulo 149. -/
noncomputable def e149x1627 : Entry :=
  ⟨((-315,1680,-1440),(1440,1260,1155),(-1680,765,1260)),0,0,24⟩
/-- Rotation entry 1628 in the panel certificates modulo 149. -/
noncomputable def e149x1628 : Entry :=
  ⟨((-1440,1155,1260),(315,-1440,1680),(-1680,-1260,-765)),0,0,26⟩
/-- Rotation entry 1629 in the panel certificates modulo 149. -/
noncomputable def e149x1629 : Entry :=
  ⟨((-2160,-540,-195),(-480,2115,-540),(315,-480,-2160)),0,0,27⟩
/-- Rotation entry 1630 in the panel certificates modulo 149. -/
noncomputable def e149x1630 : Entry :=
  ⟨((-1440,-1155,-1260),(1680,-1260,-765),(315,1440,-1680)),0,0,31⟩
/-- Rotation entry 1631 in the panel certificates modulo 149. -/
noncomputable def e149x1631 : Entry :=
  ⟨((-1680,-765,-1260),(1440,-1260,-1155),(315,1680,-1440)),0,0,33⟩
/-- Rotation entry 1632 in the panel certificates modulo 149. -/
noncomputable def e149x1632 : Entry := ⟨((-2160,195,-540),(315,2160,-480),(480,-540,-2115)),0,0,35⟩
/-- Rotation entry 1633 in the panel certificates modulo 149. -/
noncomputable def e149x1633 : Entry :=
  ⟨((-765,1680,1260),(-1260,-1440,1155),(-1680,315,-1440)),0,0,37⟩
/-- Rotation entry 1634 in the panel certificates modulo 149. -/
noncomputable def e149x1634 : Entry :=
  ⟨((-1260,1155,-1440),(-765,1260,1680),(1680,1440,-315)),0,0,39⟩
/-- Rotation entry 1635 in the panel certificates modulo 149. -/
noncomputable def e149x1635 : Entry :=
  ⟨((-1680,1440,-315),(1260,1155,-1440),(-765,-1260,-1680)),0,0,42⟩
/-- Rotation entry 1636 in the panel certificates modulo 149. -/
noncomputable def e149x1636 : Entry :=
  ⟨((-1680,-315,-1440),(-1260,1440,1155),(765,1680,-1260)),0,0,43⟩
/-- Rotation entry 1637 in the panel certificates modulo 149. -/
noncomputable def e149x1637 : Entry :=
  ⟨((-1680,-315,1440),(1260,-1440,1155),(-765,-1680,-1260)),0,0,44⟩
/-- Rotation entry 1638 in the panel certificates modulo 149. -/
noncomputable def e149x1638 : Entry :=
  ⟨((-1260,-1680,-765),(1155,-1440,1260),(-1440,315,1680)),0,0,46⟩
/-- Rotation entry 1639 in the panel certificates modulo 149. -/
noncomputable def e149x1639 : Entry :=
  ⟨((-1260,765,-1680),(1155,-1260,-1440),(1440,1680,-315)),0,0,47⟩
/-- Rotation entry 1640 in the panel certificates modulo 149. -/
noncomputable def e149x1640 : Entry :=
  ⟨((-1155,1260,-1440),(1260,-765,-1680),(-1440,-1680,-315)),0,0,48⟩
/-- Rotation entry 1641 in the panel certificates modulo 149. -/
noncomputable def e149x1641 : Entry :=
  ⟨((-1260,-765,-1680),(1155,1260,-1440),(-1440,1680,315)),0,0,49⟩
/-- Rotation entry 1642 in the panel certificates modulo 149. -/
noncomputable def e149x1642 : Entry :=
  ⟨((-1155,-1440,1260),(1260,-1680,-765),(-1440,-315,-1680)),0,0,51⟩
/-- Rotation entry 1643 in the panel certificates modulo 149. -/
noncomputable def e149x1643 : Entry := ⟨((60,360,-2205),(2115,-720,-60),(-720,-2085,-360)),0,0,53⟩
/-- Rotation entry 1644 in the panel certificates modulo 149. -/
noncomputable def e149x1644 : Entry := ⟨((-720,-2085,360),(60,360,2205),(-2115,720,-60)),0,0,54⟩
/-- Rotation entry 1645 in the panel certificates modulo 149. -/
noncomputable def e149x1645 : Entry := ⟨((-480,-2160,315),(540,195,2160),(-2115,540,480)),0,0,55⟩
/-- Rotation entry 1646 in the panel certificates modulo 149. -/
noncomputable def e149x1646 : Entry := ⟨((-480,315,-2160),(540,2160,195),(-2115,480,540)),0,0,57⟩
/-- Rotation entry 1647 in the panel certificates modulo 149. -/
noncomputable def e149x1647 : Entry := ⟨((60,-2205,360),(2115,-60,-720),(-720,-360,-2085)),0,0,59⟩
/-- Rotation entry 1648 in the panel certificates modulo 149. -/
noncomputable def e149x1648 : Entry := ⟨((720,360,-2085),(-60,2205,360),(-2115,60,-720)),0,0,60⟩
/-- Rotation entry 1649 in the panel certificates modulo 149. -/
noncomputable def e149x1649 : Entry := ⟨((-2115,-60,-720),(-60,-2205,360),(-720,360,2085)),0,0,62⟩
/-- Rotation entry 1650 in the panel certificates modulo 149. -/
noncomputable def e149x1650 : Entry := ⟨((-2115,-480,-540),(-540,2160,195),(-480,-315,2160)),0,0,64⟩
/-- Rotation entry 1651 in the panel certificates modulo 149. -/
noncomputable def e149x1651 : Entry := ⟨((-2115,-540,-480),(-540,195,2160),(-480,2160,-315)),0,0,66⟩
/-- Rotation entry 1652 in the panel certificates modulo 149. -/
noncomputable def e149x1652 : Entry := ⟨((-2115,-720,-60),(-720,2085,360),(-60,360,-2205)),0,0,68⟩
/-- Rotation entry 1653 in the panel certificates modulo 149. -/
noncomputable def e149x1653 : Entry := ⟨((-2205,360,60),(60,720,-2115),(-360,-2085,-720)),0,0,69⟩
/-- Rotation entry 1654 in the panel certificates modulo 149. -/
noncomputable def e149x1654 : Entry := ⟨((-2205,360,-60),(360,2085,-720),(60,720,2115)),0,0,70⟩
/-- Rotation entry 1655 in the panel certificates modulo 149. -/
noncomputable def e149x1655 : Entry := ⟨((-2205,60,360),(60,-2115,720),(-360,-720,-2085)),0,0,71⟩
/-- Rotation entry 1656 in the panel certificates modulo 149. -/
noncomputable def e149x1656 : Entry := ⟨((60,-2115,-720),(-360,-720,2085),(-2205,60,-360)),0,0,72⟩
/-- Rotation entry 1657 in the panel certificates modulo 149. -/
noncomputable def e149x1657 : Entry := ⟨((-2205,-60,360),(360,-720,2085),(60,2115,720)),0,0,73⟩
/-- Rotation entry 1658 in the panel certificates modulo 149. -/
noncomputable def e149x1658 : Entry := ⟨((-360,2085,-720),(2205,360,-60),(60,-720,-2115)),0,0,75⟩
/-- Rotation entry 1659 in the panel certificates modulo 149. -/
noncomputable def e149x1659 : Entry := ⟨((-60,720,-2115),(2205,360,60),(360,-2085,-720)),0,0,76⟩
/-- Rotation entry 1660 in the panel certificates modulo 149. -/
noncomputable def e149x1660 : Entry := ⟨((-2235,0,0),(0,2100,-765),(0,-765,-2100)),0,0,77⟩
/-- Rotation entry 1661 in the panel certificates modulo 149. -/
noncomputable def e149x1661 : Entry := ⟨((-2235,0,0),(0,-765,2100),(0,-2100,-765)),0,0,78⟩
/-- Rotation entry 1662 in the panel certificates modulo 149. -/
noncomputable def e149x1662 : Entry :=
  ⟨((-1980,1035,-60),(885,1620,-1260),(-540,-1140,-1845)),0,0,80⟩
/-- Rotation entry 1663 in the panel certificates modulo 149. -/
noncomputable def e149x1663 : Entry := ⟨((-1980,60,1035),(885,1260,1620),(540,-1845,1140)),0,0,81⟩
/-- Rotation entry 1664 in the panel certificates modulo 149. -/
noncomputable def e149x1664 : Entry :=
  ⟨((-1980,-60,-1035),(-540,-1845,1140),(885,-1260,-1620)),0,0,84⟩
/-- Rotation entry 1665 in the panel certificates modulo 149. -/
noncomputable def e149x1665 : Entry := ⟨((-885,1620,-1260),(1980,1035,-60),(-540,1140,1845)),0,0,85⟩
/-- Rotation entry 1666 in the panel certificates modulo 149. -/
noncomputable def e149x1666 : Entry :=
  ⟨((885,-1980,-540),(1620,1035,-1140),(-1260,-60,-1845)),0,0,86⟩
/-- Rotation entry 1667 in the panel certificates modulo 149. -/
noncomputable def e149x1667 : Entry :=
  ⟨((-1620,-885,-1260),(1140,540,-1845),(-1035,1980,-60)),0,0,87⟩
/-- Rotation entry 1668 in the panel certificates modulo 149. -/
noncomputable def e149x1668 : Entry :=
  ⟨((-1035,1620,-1140),(60,-1260,-1845),(-1980,-885,540)),0,0,88⟩
/-- Rotation entry 1669 in the panel certificates modulo 149. -/
noncomputable def e149x1669 : Entry :=
  ⟨((-1980,-540,-885),(-1035,1140,1620),(60,1845,-1260)),0,0,89⟩
/-- Rotation entry 1670 in the panel certificates modulo 149. -/
noncomputable def e149x1670 : Entry :=
  ⟨((-1035,-60,-1980),(-1140,1845,540),(-1620,-1260,885)),0,0,90⟩
/-- Rotation entry 1671 in the panel certificates modulo 149. -/
noncomputable def e149x1671 : Entry :=
  ⟨((-60,-1260,-1845),(1035,1620,-1140),(-1980,885,-540)),0,0,93⟩
/-- Rotation entry 1672 in the panel certificates modulo 149. -/
noncomputable def e149x1672 : Entry :=
  ⟨((-1140,540,-1845),(1620,-885,-1260),(-1035,-1980,60)),0,0,94⟩
/-- Rotation entry 1673 in the panel certificates modulo 149. -/
noncomputable def e149x1673 : Entry :=
  ⟨((-540,-885,-1980),(-1140,-1620,1035),(1845,-1260,60)),0,0,95⟩
/-- Rotation entry 1674 in the panel certificates modulo 149. -/
noncomputable def e149x1674 : Entry :=
  ⟨((60,1035,-1980),(1845,-1140,-540),(-1260,-1620,-885)),0,0,97⟩
/-- Rotation entry 1675 in the panel certificates modulo 149. -/
noncomputable def e149x1675 : Entry :=
  ⟨((-1845,-60,-1260),(-1140,1035,1620),(540,1980,-885)),0,0,98⟩
/-- Rotation entry 1676 in the panel certificates modulo 149. -/
noncomputable def e149x1676 : Entry := ⟨((-1845,60,1260),(1140,1035,1620),(-540,1980,-885)),0,0,99⟩
/-- Rotation entry 1677 in the panel certificates modulo 149. -/
noncomputable def e149x1677 : Entry :=
  ⟨((-60,1035,-1980),(1260,-1620,-885),(-1845,-1140,-540)),0,0,100⟩
/-- Rotation entry 1678 in the panel certificates modulo 149. -/
noncomputable def e149x1678 : Entry :=
  ⟨((-1845,-540,1140),(1260,-885,1620),(-60,-1980,-1035)),0,0,101⟩
/-- Rotation entry 1679 in the panel certificates modulo 149. -/
noncomputable def e149x1679 : Entry :=
  ⟨((-1845,-1260,60),(-540,885,1980),(1140,-1620,1035)),0,0,102⟩
/-- Rotation entry 1680 in the panel certificates modulo 149. -/
noncomputable def e149x1680 : Entry :=
  ⟨((-1845,-540,-1140),(-60,-1980,1035),(-1260,885,1620)),0,0,103⟩
/-- Rotation entry 1681 in the panel certificates modulo 149. -/
noncomputable def e149x1681 : Entry :=
  ⟨((-1845,-1260,-60),(-1140,1620,1035),(540,-885,1980)),0,0,104⟩
/-- Rotation entry 1682 in the panel certificates modulo 149. -/
noncomputable def e149x1682 : Entry :=
  ⟨((-1845,60,-1260),(-540,1980,885),(1140,1035,-1620)),0,0,105⟩
/-- Rotation entry 1683 in the panel certificates modulo 149. -/
noncomputable def e149x1683 : Entry :=
  ⟨((60,-1035,-1980),(-1845,-1140,540),(-1260,1620,-885)),0,0,106⟩
/-- Rotation entry 1684 in the panel certificates modulo 149. -/
noncomputable def e149x1684 : Entry :=
  ⟨((-1845,1140,-540),(1260,1620,-885),(-60,-1035,-1980)),0,0,107⟩
/-- Rotation entry 1685 in the panel certificates modulo 149. -/
noncomputable def e149x1685 : Entry := ⟨((-1845,1260,60),(1140,1620,1035),(-540,-885,1980)),0,0,109⟩
/-- Rotation entry 1686 in the panel certificates modulo 149. -/
noncomputable def e149x1686 : Entry :=
  ⟨((-1260,-885,-1620),(60,-1980,1035),(-1845,540,1140)),0,0,110⟩
/-- Rotation entry 1687 in the panel certificates modulo 149. -/
noncomputable def e149x1687 : Entry :=
  ⟨((60,1260,-1845),(-1980,885,540),(-1035,-1620,-1140)),0,0,111⟩
/-- Rotation entry 1688 in the panel certificates modulo 149. -/
noncomputable def e149x1688 : Entry :=
  ⟨((-1035,-1980,-60),(-1140,540,1845),(-1620,885,-1260)),0,0,112⟩
/-- Rotation entry 1689 in the panel certificates modulo 149. -/
noncomputable def e149x1689 : Entry :=
  ⟨((-1140,-1845,540),(1620,-1260,-885),(-1035,60,-1980)),0,0,113⟩
/-- Rotation entry 1690 in the panel certificates modulo 149. -/
noncomputable def e149x1690 : Entry :=
  ⟨((-1035,-1140,1620),(60,-1845,-1260),(-1980,540,-885)),0,0,114⟩
/-- Rotation entry 1691 in the panel certificates modulo 149. -/
noncomputable def e149x1691 : Entry :=
  ⟨((-60,-1845,-1260),(1035,-1140,1620),(-1980,-540,885)),0,0,115⟩
/-- Rotation entry 1692 in the panel certificates modulo 149. -/
noncomputable def e149x1692 : Entry :=
  ⟨((-1620,-1260,-885),(1140,-1845,540),(-1035,-60,1980)),0,0,116⟩
/-- Rotation entry 1693 in the panel certificates modulo 149. -/
noncomputable def e149x1693 : Entry :=
  ⟨((-1035,1980,60),(1620,885,-1260),(-1140,-540,-1845)),0,0,117⟩
/-- Rotation entry 1694 in the panel certificates modulo 149. -/
noncomputable def e149x1694 : Entry :=
  ⟨((-1980,-885,-540),(-1035,1620,1140),(60,-1260,1845)),0,0,118⟩
/-- Rotation entry 1695 in the panel certificates modulo 149. -/
noncomputable def e149x1695 : Entry :=
  ⟨((885,-540,-1980),(1620,-1140,1035),(-1260,-1845,-60)),0,0,121⟩
/-- Rotation entry 1696 in the panel certificates modulo 149. -/
noncomputable def e149x1696 : Entry :=
  ⟨((-540,-1845,-1140),(885,-1260,1620),(-1980,-60,1035)),0,0,122⟩
/-- Rotation entry 1697 in the panel certificates modulo 149. -/
noncomputable def e149x1697 : Entry :=
  ⟨((-885,-1260,1620),(540,-1845,-1140),(-1980,60,-1035)),0,0,123⟩
/-- Rotation entry 1698 in the panel certificates modulo 149. -/
noncomputable def e149x1698 : Entry := ⟨((-1980,1035,60),(885,1620,1260),(540,1140,-1845)),0,0,126⟩
/-- Rotation entry 1699 in the panel certificates modulo 149. -/
noncomputable def e149x1699 : Entry :=
  ⟨((-1800,1275,-360),(-675,-360,2100),(1140,1800,675)),0,0,130⟩
/-- Rotation entry 1700 in the panel certificates modulo 149. -/
noncomputable def e149x1700 : Entry :=
  ⟨((-2100,-675,360),(675,-1140,1800),(360,-1800,-1275)),0,0,133⟩
/-- Rotation entry 1701 in the panel certificates modulo 149. -/
noncomputable def e149x1701 : Entry :=
  ⟨((-675,2100,-360),(-1800,-360,1275),(-1140,-675,-1800)),0,0,135⟩
/-- Rotation entry 1702 in the panel certificates modulo 149. -/
noncomputable def e149x1702 : Entry :=
  ⟨((-1275,360,-1800),(-360,2100,675),(-1800,-675,1140)),0,0,140⟩
/-- Rotation entry 1703 in the panel certificates modulo 149. -/
noncomputable def e149x1703 : Entry := ⟨((-1275,1800,360),(1800,1140,675),(360,675,-2100)),0,0,141⟩
/-- Rotation entry 1704 in the panel certificates modulo 149. -/
noncomputable def e149x1704 : Entry := ⟨((-1800,675,1140),(1275,360,1800),(360,2100,-675)),0,0,142⟩
/-- Rotation entry 1705 in the panel certificates modulo 149. -/
noncomputable def e149x1705 : Entry :=
  ⟨((-1800,-675,-1140),(-1275,360,1800),(-360,2100,-675)),0,0,143⟩
/-- Rotation entry 1706 in the panel certificates modulo 149. -/
noncomputable def e149x1706 : Entry := ⟨((-1800,1140,675),(1275,1800,360),(360,-675,2100)),0,0,144⟩
/-- Rotation entry 1707 in the panel certificates modulo 149. -/
noncomputable def e149x1707 : Entry :=
  ⟨((-1275,-1800,360),(-360,675,2100),(-1800,1140,-675)),0,0,146⟩
/-- Rotation entry 1708 in the panel certificates modulo 149. -/
noncomputable def e149x1708 : Entry := ⟨((-2100,675,360),(675,1140,1800),(-360,-1800,1275)),0,0,147⟩
/-- Rotation entry 1709 in the panel certificates modulo 149. -/
noncomputable def e149x1709 : Entry :=
  ⟨((-2100,360,-675),(675,1800,-1140),(360,-1275,-1800)),0,0,148⟩
/-- Rotation entry 1710 in the panel certificates modulo 149. -/
noncomputable def e149x1710 : Entry := ⟨((-675,1800,-1140),(2100,360,-675),(360,1275,1800)),0,0,149⟩
/-- Rotation entry 1711 in the panel certificates modulo 149. -/
noncomputable def e149x1711 : Entry :=
  ⟨((-1910,-890,-745),(190,-1655,1490),(-1145,1210,1490)),2,0,9⟩
/-- Rotation entry 1712 in the panel certificates modulo 149. -/
noncomputable def e149x1712 : Entry :=
  ⟨((950,-1225,-1610),(1750,1390,-25),(-1015,1250,-1550)),2,0,13⟩
/-- Rotation entry 1713 in the panel certificates modulo 149. -/
noncomputable def e149x1713 : Entry :=
  ⟨((-1865,910,830),(490,1930,-1015),(-1130,-665,-1810)),2,0,16⟩
/-- Rotation entry 1714 in the panel certificates modulo 149. -/
noncomputable def e149x1714 : Entry :=
  ⟨((-1865,-230,-1210),(610,1735,-1270),(-1070,1390,1385)),2,0,36⟩
/-- Rotation entry 1715 in the panel certificates modulo 149. -/
noncomputable def e149x1715 : Entry :=
  ⟨((-2215,-190,-230),(-190,-430,2185),(230,-2185,-410)),2,0,38⟩
/-- Rotation entry 1716 in the panel certificates modulo 149. -/
noncomputable def e149x1716 : Entry := ⟨((-1145,910,-1690),(1690,-455,-1390),(910,1990,455)),2,0,67⟩
/-- Rotation entry 1717 in the panel certificates modulo 149. -/
noncomputable def e149x1717 : Entry :=
  ⟨((-1625,1390,650),(-890,-1625,1250),(-1250,-650,-1735)),2,0,79⟩
/-- Rotation entry 1718 in the panel certificates modulo 149. -/
noncomputable def e149x1718 : Entry :=
  ⟨((-2185,-370,-290),(-10,1415,-1730),(-470,1690,1385)),2,0,91⟩
/-- Rotation entry 1719 in the panel certificates modulo 149. -/
noncomputable def e149x1719 : Entry :=
  ⟨((-505,-610,-2090),(-1210,-1705,790),(1810,-1310,-55)),2,0,108⟩
/-- Rotation entry 1720 in the panel certificates modulo 149. -/
noncomputable def e149x1720 : Entry := ⟨((-2215,290,70),(-70,-1015,1990),(290,1970,1015)),2,0,124⟩
/-- Rotation entry 1721 in the panel certificates modulo 149. -/
noncomputable def e149x1721 : Entry :=
  ⟨((910,-665,-1930),(1865,1130,490),(-830,1810,-1015)),2,0,128⟩
/-- Rotation entry 1722 in the panel certificates modulo 149. -/
noncomputable def e149x1722 : Entry :=
  ⟨((290,1385,-1730),(-370,-1690,-1415),(-2185,470,10)),2,0,137⟩
/-- Rotation entry 1723 in the panel certificates modulo 149. -/
noncomputable def e149x1723 : Entry :=
  ⟨((-2030,-935,-10),(910,-1970,-535),(-215,490,-2170)),2,0,138⟩
/-- Rotation entry 1724 in the panel certificates modulo 149. -/
noncomputable def e149x1724 : Entry :=
  ⟨((-1930,665,910),(-490,1130,-1865),(-1015,-1810,-830)),2,0,139⟩
/-- Rotation entry 1725 in the panel certificates modulo 149. -/
noncomputable def e149x1725 : Entry :=
  ⟨((-230,1390,-1735),(1865,1070,610),(1210,-1385,-1270)),2,0,145⟩
/-- Rotation entry 1726 in the panel certificates modulo 149. -/
noncomputable def e149x1726 : Entry := ⟨((-1415,370,-1690),(10,2185,470),(-1730,-290,1385)),2,0,150⟩
/-- Rotation entry 1727 in the panel certificates modulo 149. -/
noncomputable def e149x1727 : Entry := ⟨((-1990,910,455),(455,1690,-1390),(-910,-1145,-1690)),3,0,1⟩
/-- Rotation entry 1728 in the panel certificates modulo 149. -/
noncomputable def e149x1728 : Entry := ⟨((-1210,-1655,890),(1145,190,1910),(-1490,1490,745)),3,0,13⟩
/-- Rotation entry 1729 in the panel certificates modulo 149. -/
noncomputable def e149x1729 : Entry :=
  ⟨((-1735,1270,-610),(-1390,-1385,1070),(230,1210,1865)),3,0,16⟩
/-- Rotation entry 1730 in the panel certificates modulo 149. -/
noncomputable def e149x1730 : Entry :=
  ⟨((-1865,-1210,-230),(-1070,1385,1390),(610,-1270,1735)),3,0,30⟩
/-- Rotation entry 1731 in the panel certificates modulo 149. -/
noncomputable def e149x1731 : Entry := ⟨((-890,-1975,550),(-25,610,2150),(-2050,850,-265)),3,0,38⟩
/-- Rotation entry 1732 in the panel certificates modulo 149. -/
noncomputable def e149x1732 : Entry :=
  ⟨((-1730,-265,1390),(-1310,1130,-1415),(-535,-1910,-1030)),3,0,74⟩
/-- Rotation entry 1733 in the panel certificates modulo 149. -/
noncomputable def e149x1733 : Entry := ⟨((-2215,70,290),(-70,1990,-1015),(290,1015,1970)),3,0,79⟩
/-- Rotation entry 1734 in the panel certificates modulo 149. -/
noncomputable def e149x1734 : Entry := ⟨((665,-2090,-430),(-1990,-770,665),(-770,185,-2090)),3,0,91⟩
/-- Rotation entry 1735 in the panel certificates modulo 149. -/
noncomputable def e149x1735 : Entry := ⟨((-1310,-1810,55),(-610,505,2090),(-1705,1210,-790)),3,0,92⟩
/-- Rotation entry 1736 in the panel certificates modulo 149. -/
noncomputable def e149x1736 : Entry :=
  ⟨((-1970,-1015,-290),(-290,-70,2215),(1015,-1990,70)),3,0,108⟩
/-- Rotation entry 1737 in the panel certificates modulo 149. -/
noncomputable def e149x1737 : Entry := ⟨((-550,-2150,-265),(890,25,-2050),(-1975,610,-850)),3,0,119⟩
/-- Rotation entry 1738 in the panel certificates modulo 149. -/
noncomputable def e149x1738 : Entry :=
  ⟨((-1625,650,1390),(-890,1250,-1625),(-1250,-1735,-650)),3,0,124⟩
/-- Rotation entry 1739 in the panel certificates modulo 149. -/
noncomputable def e149x1739 : Entry := ⟨((-935,2030,10),(-1970,-910,535),(-490,-215,-2170)),3,0,128⟩
/-- Rotation entry 1740 in the panel certificates modulo 149. -/
noncomputable def e149x1740 : Entry :=
  ⟨((-1270,-1385,-1210),(-610,-1070,1865),(-1735,1390,230)),3,0,138⟩
/-- Rotation entry 1741 in the panel certificates modulo 149. -/
noncomputable def e149x1741 : Entry :=
  ⟨((-490,-1865,1130),(-1930,910,665),(-1015,-830,-1810)),3,0,145⟩
/-- Rotation entry 1742 in the panel certificates modulo 149. -/
noncomputable def e149x1742 : Entry :=
  ⟨((-1070,-610,-1865),(1390,-1735,-230),(-1385,-1270,1210)),3,0,150⟩
/-- Rotation entry 1743 in the panel certificates modulo 149. -/
noncomputable def e149x1743 : Entry := ⟨((-1452,-540,-1611),(1539,480,-1548),(720,-2115,60)),0,2,1⟩
/-- Rotation entry 1744 in the panel certificates modulo 149. -/
noncomputable def e149x1744 : Entry :=
  ⟨((-792,-1275,-1656),(2085,-360,-720),(-144,1800,-1317)),0,2,6⟩
/-- Rotation entry 1745 in the panel certificates modulo 149. -/
noncomputable def e149x1745 : Entry := ⟨((459,1260,-1788),(-612,-1680,-1341),(-2100,765,0)),0,2,9⟩
/-- Rotation entry 1746 in the panel certificates modulo 149. -/
noncomputable def e149x1746 : Entry := ⟨((36,885,-2052),(-573,-1980,-864),(-2160,540,195)),0,2,30⟩
/-- Rotation entry 1747 in the panel certificates modulo 149. -/
noncomputable def e149x1747 : Entry :=
  ⟨((-1917,-1140,144),(1044,-1845,-708),(480,-540,2115)),0,2,36⟩
/-- Rotation entry 1748 in the panel certificates modulo 149. -/
noncomputable def e149x1748 : Entry :=
  ⟨((-1548,-480,-1539),(1611,-540,-1452),(-60,-2115,720)),0,2,74⟩
/-- Rotation entry 1749 in the panel certificates modulo 149. -/
noncomputable def e149x1749 : Entry := ⟨((-573,-2160,36),(1980,-540,-885),(864,-195,2052)),0,2,92⟩
/-- Rotation entry 1750 in the panel certificates modulo 149. -/
noncomputable def e149x1750 : Entry :=
  ⟨((-1053,-1800,-804),(540,-1140,1845),(-1896,675,972)),0,2,119⟩
/-- Rotation entry 1751 in the panel certificates modulo 149. -/
noncomputable def e149x1751 : Entry :=
  ⟨((-675,360,-2100),(2124,-60,-693),(-168,-2205,-324)),0,2,131⟩
/-- Rotation entry 1752 in the panel certificates modulo 149. -/
noncomputable def e149x1752 : Entry := ⟨((-756,-2100,117),(-675,360,2100),(1992,-675,756)),0,2,137⟩
/-- Rotation entry 1753 in the panel certificates modulo 149. -/
noncomputable def e149x1753 : Entry :=
  ⟨((-1800,-1140,675),(477,-1620,-1464),(-1236,1035,-1548)),0,2,139⟩
/-- Rotation entry 1754 in the panel certificates modulo 149. -/
noncomputable def e149x1754 : Entry := ⟨((722,-1625,-1354),(2050,890,25),(-521,1250,-1778)),3,2,96⟩
/-- Rotation entry 1755 in the panel certificates modulo 149. -/
noncomputable def e149x1755 : Entry := ⟨((-60,2205,360),(720,360,-2085),(-2115,60,-720)),0,0,60⟩
/-- Rotation entry 1756 in the panel certificates modulo 149. -/
noncomputable def e149x1756 : Entry := ⟨((-1980,540,885),(60,-1845,1260),(1035,1140,1620)),0,0,92⟩
/-- Rotation entry 1757 in the panel certificates modulo 149. -/
noncomputable def e149x1757 : Entry :=
  ⟨((-1140,-1800,675),(-1800,1275,360),(-675,-360,-2100)),0,0,136⟩
/-- Rotation entry 1758 in the panel certificates modulo 149. -/
noncomputable def e149x1758 : Entry := ⟨((-770,185,-2090),(1990,770,-665),(-665,2090,430)),3,0,91⟩
/-- Rotation entry 1759 in the panel certificates modulo 149. -/
noncomputable def e149x1759 : Entry :=
  ⟨((-55,-1310,-1810),(-790,1705,-1210),(-2090,-610,505)),3,0,125⟩
/-- Rotation entry 1760 in the panel certificates modulo 149. -/
noncomputable def e149x1760 : Entry :=
  ⟨((-2030,-10,-935),(-215,-2170,490),(910,-535,-1970)),3,0,131⟩
/-- Rotation entry 1761 in the panel certificates modulo 149. -/
noncomputable def e149x1761 : Entry :=
  ⟨((-1221,-720,-1728),(-1728,-360,1371),(720,-2085,360)),0,2,67⟩
/-- Rotation entry 1762 in the panel certificates modulo 149. -/
noncomputable def e149x1762 : Entry := ⟨((-168,-675,-2124),(2205,-360,-60),(324,2100,-693)),0,2,69⟩
/-- Rotation entry 1763 in the panel certificates modulo 149. -/
noncomputable def e149x1763 : Entry := ⟨((-360,-2205,-60),(720,-60,-2115),(-2085,360,-720)),0,0,5⟩
/-- Rotation entry 1764 in the panel certificates modulo 149. -/
noncomputable def e149x1764 : Entry := ⟨((-1415,-1690,370),(10,470,2185),(-1730,1385,-290)),3,0,132⟩
/-- Rotation entry 1765 in the panel certificates modulo 149. -/
noncomputable def e149x1765 : Entry := ⟨((-665,-1930,910),(1130,490,1865),(-1810,1015,830)),3,0,137⟩
/-- Rotation entry 1766 in the panel certificates modulo 149. -/
noncomputable def e149x1766 : Entry := ⟨((-1884,1035,-612),(963,1980,384),(720,60,-2115)),0,2,3⟩
/-- Rotation entry 1767 in the panel certificates modulo 149. -/
noncomputable def e149x1767 : Entry := ⟨((0,1341,-1788),(2235,0,0),(0,1788,1341)),0,6,0⟩
/-- Rotation entry 1768 in the panel certificates modulo 149. -/
noncomputable def e149x1768 : Entry := ⟨((-720,-60,-2115),(360,-2205,-60),(-2085,-360,720)),0,0,4⟩
/-- Rotation entry 1769 in the panel certificates modulo 149. -/
noncomputable def e149x1769 : Entry := ⟨((540,480,-2115),(2160,-315,480),(195,2160,540)),0,0,13⟩
/-- Rotation entry 1770 in the panel certificates modulo 149. -/
noncomputable def e149x1770 : Entry := ⟨((-2160,-540,195),(315,-480,2160),(480,-2115,-540)),0,0,28⟩
/-- Rotation entry 1771 in the panel certificates modulo 149. -/
noncomputable def e149x1771 : Entry :=
  ⟨((-1260,-765,-1680),(1440,-1680,-315),(-1155,-1260,1440)),0,0,49⟩
/-- Rotation entry 1772 in the panel certificates modulo 149. -/
noncomputable def e149x1772 : Entry := ⟨((-1620,-1260,885),(1035,60,1980),(-1140,1845,540)),0,0,90⟩
/-- Rotation entry 1773 in the panel certificates modulo 149. -/
noncomputable def e149x1773 : Entry :=
  ⟨((1490,-745,-1490),(-190,1910,-1145),(-1655,-890,-1210)),2,0,29⟩
/-- Rotation entry 1774 in the panel certificates modulo 149. -/
noncomputable def e149x1774 : Entry :=
  ⟨((-535,1730,-1310),(1910,-265,-1130),(1030,1390,1415)),2,0,37⟩
/-- Rotation entry 1775 in the panel certificates modulo 149. -/
noncomputable def e149x1775 : Entry :=
  ⟨((-745,1490,-1490),(1910,1145,190),(890,-1210,-1655)),2,0,55⟩
/-- Rotation entry 1776 in the panel certificates modulo 149. -/
noncomputable def e149x1776 : Entry :=
  ⟨((265,-1730,-1390),(1910,-535,1030),(1130,1310,-1415)),2,0,59⟩
/-- Rotation entry 1777 in the panel certificates modulo 149. -/
noncomputable def e149x1777 : Entry := ⟨((-1385,1690,470),(290,-370,2185),(-1730,-1415,-10)),2,0,81⟩
/-- Rotation entry 1778 in the panel certificates modulo 149. -/
noncomputable def e149x1778 : Entry := ⟨((290,-1015,-1970),(2215,70,290),(70,1990,-1015)),2,0,86⟩
/-- Rotation entry 1779 in the panel certificates modulo 149. -/
noncomputable def e149x1779 : Entry := ⟨((-10,1415,-1730),(2185,370,290),(470,-1690,-1385)),2,0,91⟩
/-- Rotation entry 1780 in the panel certificates modulo 149. -/
noncomputable def e149x1780 : Entry := ⟨((-1990,-1015,70),(1015,-1970,290),(70,-290,-2215)),2,0,114⟩
/-- Rotation entry 1781 in the panel certificates modulo 149. -/
noncomputable def e149x1781 : Entry :=
  ⟨((470,-2185,10),(1385,290,-1730),(-1690,-370,-1415)),2,0,144⟩
/-- Rotation entry 1782 in the panel certificates modulo 149. -/
noncomputable def e149x1782 : Entry :=
  ⟨((-1810,-665,1130),(1015,-1930,490),(-830,-910,-1865)),3,0,29⟩
/-- Rotation entry 1783 in the panel certificates modulo 149. -/
noncomputable def e149x1783 : Entry :=
  ⟨((-1870,-935,-790),(-1210,1630,935),(-185,-1210,1870)),3,0,59⟩
/-- Rotation entry 1784 in the panel certificates modulo 149. -/
noncomputable def e149x1784 : Entry :=
  ⟨((-1310,1130,-1415),(535,1910,1030),(-1730,-265,1390)),3,0,74⟩
/-- Rotation entry 1785 in the panel certificates modulo 149. -/
noncomputable def e149x1785 : Entry := ⟨((-70,1990,-1015),(-2215,70,290),(-290,-1015,-1970)),3,0,79⟩
/-- Rotation entry 1786 in the panel certificates modulo 149. -/
noncomputable def e149x1786 : Entry := ⟨((-1975,850,-610),(-550,265,2150),(890,2050,-25)),3,0,81⟩
/-- Rotation entry 1787 in the panel certificates modulo 149. -/
noncomputable def e149x1787 : Entry :=
  ⟨((-1625,-1390,-650),(-1250,650,1735),(890,-1625,1250)),3,0,86⟩
/-- Rotation entry 1788 in the panel certificates modulo 149. -/
noncomputable def e149x1788 : Entry :=
  ⟨((-1495,-1610,410),(-910,1255,1610),(-1390,910,-1495)),3,0,87⟩
/-- Rotation entry 1789 in the panel certificates modulo 149. -/
noncomputable def e149x1789 : Entry :=
  ⟨((-890,1250,-1625),(-1625,650,1390),(1250,1735,650)),3,0,124⟩
/-- Rotation entry 1790 in the panel certificates modulo 149. -/
noncomputable def e149x1790 : Entry :=
  ⟨((470,10,-2185),(1385,-1730,290),(-1690,-1415,-370)),3,0,142⟩
/-- Rotation entry 1791 in the panel certificates modulo 149. -/
noncomputable def e149x1791 : Entry := ⟨((-2170,-215,-490),(-10,-2030,935),(-535,910,1970)),3,0,144⟩
/-- Rotation entry 1792 in the panel certificates modulo 149. -/
noncomputable def e149x1792 : Entry :=
  ⟨((-1930,910,665),(-490,-1865,1130),(-1015,-830,-1810)),3,0,145⟩
/-- Rotation entry 1793 in the panel certificates modulo 149. -/
noncomputable def e149x1793 : Entry := ⟨((-1368,480,1701),(549,2160,-168),(-1680,315,-1440)),0,2,37⟩
/-- Rotation entry 1794 in the panel certificates modulo 149. -/
noncomputable def e149x1794 : Entry := ⟨((-2115,540,480),(708,1845,1044),(-144,1140,-1917)),0,2,55⟩
/-- Rotation entry 1795 in the panel certificates modulo 149. -/
noncomputable def e149x1795 : Entry := ⟨((-1980,540,885),(864,-195,2052),(-573,-2160,36)),0,2,92⟩
/-- Rotation entry 1796 in the panel certificates modulo 149. -/
noncomputable def e149x1796 : Entry :=
  ⟨((1260,885,-1620),(1512,-1620,291),(-1059,-1260,-1512)),0,2,96⟩
/-- Rotation entry 1797 in the panel certificates modulo 149. -/
noncomputable def e149x1797 : Entry :=
  ⟨((-1236,1800,477),(1035,1140,-1620),(-1548,-675,-1464)),0,2,114⟩
/-- Rotation entry 1798 in the panel certificates modulo 149. -/
noncomputable def e149x1798 : Entry :=
  ⟨((-1275,-360,-1800),(1656,720,-1317),(-792,2085,144)),0,2,142⟩
/-- Rotation entry 1799 in the panel certificates modulo 149. -/
noncomputable def e149x1799 : Entry := ⟨((-2160,315,-480),(540,480,-2115),(-195,-2160,-540)),0,0,13⟩
/-- Rotation entry 1800 in the panel certificates modulo 149. -/
noncomputable def e149x1800 : Entry :=
  ⟨((-1440,-1260,-1155),(1680,-765,-1260),(315,-1680,1440)),0,0,24⟩
/-- Rotation entry 1801 in the panel certificates modulo 149. -/
noncomputable def e149x1801 : Entry := ⟨((-2115,-60,-720),(-720,360,2085),(-60,-2205,360)),0,0,62⟩
/-- Rotation entry 1802 in the panel certificates modulo 149. -/
noncomputable def e149x1802 : Entry := ⟨((60,-720,-2115),(-360,2085,-720),(-2205,-360,60)),0,0,75⟩
/-- Rotation entry 1803 in the panel certificates modulo 149. -/
noncomputable def e149x1803 : Entry :=
  ⟨((-885,1620,-1260),(540,-1140,-1845),(-1980,-1035,60)),0,0,85⟩
/-- Rotation entry 1804 in the panel certificates modulo 149. -/
noncomputable def e149x1804 : Entry :=
  ⟨((60,-1980,1035),(1845,-540,-1140),(-1260,-885,-1620)),0,0,110⟩
/-- Rotation entry 1805 in the panel certificates modulo 149. -/
noncomputable def e149x1805 : Entry :=
  ⟨((-1800,-1140,-675),(-1275,1800,360),(-360,-675,2100)),0,0,141⟩
/-- Rotation entry 1806 in the panel certificates modulo 149. -/
noncomputable def e149x1806 : Entry := ⟨((-1990,455,910),(455,-1390,1690),(-910,-1690,-1145)),2,0,3⟩
/-- Rotation entry 1807 in the panel certificates modulo 149. -/
noncomputable def e149x1807 : Entry :=
  ⟨((-1750,-25,1390),(-1015,1550,-1250),(-950,-1610,-1225)),2,0,18⟩
/-- Rotation entry 1808 in the panel certificates modulo 149. -/
noncomputable def e149x1808 : Entry :=
  ⟨((-1390,1070,-1385),(1735,610,-1270),(-230,-1865,-1210)),2,0,19⟩
/-- Rotation entry 1809 in the panel certificates modulo 149. -/
noncomputable def e149x1809 : Entry :=
  ⟨((-535,1730,-1310),(1910,-265,-1130),(-1030,-1390,-1415)),2,0,37⟩
/-- Rotation entry 1810 in the panel certificates modulo 149. -/
noncomputable def e149x1810 : Entry := ⟨((-550,-265,-2150),(890,-2050,25),(-1975,-850,610)),2,0,84⟩
/-- Rotation entry 1811 in the panel certificates modulo 149. -/
noncomputable def e149x1811 : Entry := ⟨((-1970,-290,-1015),(-290,2215,-70),(1015,70,-1990)),2,0,95⟩
/-- Rotation entry 1812 in the panel certificates modulo 149. -/
noncomputable def e149x1812 : Entry := ⟨((850,610,-1975),(-265,2150,550),(-2050,-25,-890)),2,0,106⟩
/-- Rotation entry 1813 in the panel certificates modulo 149. -/
noncomputable def e149x1813 : Entry :=
  ⟨((-830,1810,-1015),(910,-665,-1930),(-1865,-1130,-490)),2,0,128⟩
/-- Rotation entry 1814 in the panel certificates modulo 149. -/
noncomputable def e149x1814 : Entry :=
  ⟨((-1070,-1865,-610),(1390,-230,-1735),(-1385,1210,-1270)),2,0,132⟩
/-- Rotation entry 1815 in the panel certificates modulo 149. -/
noncomputable def e149x1815 : Entry := ⟨((-665,910,-1930),(1130,1865,490),(-1810,830,1015)),2,0,134⟩
/-- Rotation entry 1816 in the panel certificates modulo 149. -/
noncomputable def e149x1816 : Entry :=
  ⟨((-370,-1690,-1415),(290,1385,-1730),(2185,-470,-10)),2,0,137⟩
/-- Rotation entry 1817 in the panel certificates modulo 149. -/
noncomputable def e149x1817 : Entry := ⟨((935,-10,-2030),(490,2170,215),(-1970,535,-910)),2,0,149⟩
/-- Rotation entry 1818 in the panel certificates modulo 149. -/
noncomputable def e149x1818 : Entry :=
  ⟨((-1390,-1385,1070),(-1735,1270,-610),(-230,-1210,-1865)),3,0,16⟩
/-- Rotation entry 1819 in the panel certificates modulo 149. -/
noncomputable def e149x1819 : Entry :=
  ⟨((-1145,1910,190),(1210,890,-1655),(-1490,-745,-1490)),3,0,18⟩
/-- Rotation entry 1820 in the panel certificates modulo 149. -/
noncomputable def e149x1820 : Entry :=
  ⟨((-1865,830,910),(490,-1015,1930),(-1130,-1810,-665)),3,0,19⟩
/-- Rotation entry 1821 in the panel certificates modulo 149. -/
noncomputable def e149x1821 : Entry := ⟨((290,370,-2185),(1385,1690,470),(-1730,1415,10)),3,0,84⟩
/-- Rotation entry 1822 in the panel certificates modulo 149. -/
noncomputable def e149x1822 : Entry := ⟨((-185,770,-2090),(770,1990,665),(-2090,665,430)),3,0,106⟩
/-- Rotation entry 1823 in the panel certificates modulo 149. -/
noncomputable def e149x1823 : Entry := ⟨((-1970,-910,535),(-935,2030,10),(490,215,2170)),3,0,128⟩
/-- Rotation entry 1824 in the panel certificates modulo 149. -/
noncomputable def e149x1824 : Entry :=
  ⟨((-370,-1415,-1690),(290,-1730,1385),(2185,-10,-470)),3,0,134⟩
/-- Rotation entry 1825 in the panel certificates modulo 149. -/
noncomputable def e149x1825 : Entry :=
  ⟨((-830,-1015,1810),(910,-1930,-665),(-1865,-490,-1130)),3,0,149⟩
/-- Rotation entry 1826 in the panel certificates modulo 149. -/
noncomputable def e149x1826 : Entry := ⟨((-612,-1680,-1341),(-459,-1260,1788),(2100,-765,0)),0,2,9⟩
/-- Rotation entry 1827 in the panel certificates modulo 149. -/
noncomputable def e149x1827 : Entry := ⟨((-1845,1260,-60),(1116,1680,963),(588,765,-2016)),0,2,95⟩
/-- Rotation entry 1828 in the panel certificates modulo 149. -/
noncomputable def e149x1828 : Entry :=
  ⟨((-1140,1035,-1620),(-1152,1140,1539),(-1539,-1620,48)),0,2,108⟩
/-- Rotation entry 1829 in the panel certificates modulo 149. -/
noncomputable def e149x1829 : Entry :=
  ⟨((-1275,-360,1800),(1224,-1800,507),(-1368,-1275,-1224)),0,2,145⟩
/-- Rotation entry 1830 in the panel certificates modulo 149. -/
noncomputable def e149x1830 : Entry := ⟨((720,-2115,60),(2085,720,360),(-360,-60,2205)),0,0,1⟩
/-- Rotation entry 1831 in the panel certificates modulo 149. -/
noncomputable def e149x1831 : Entry := ⟨((-2085,-720,360),(-360,-60,-2205),(-720,2115,60)),0,0,2⟩
/-- Rotation entry 1832 in the panel certificates modulo 149. -/
noncomputable def e149x1832 : Entry := ⟨((-2085,360,720),(-720,60,-2115),(-360,-2205,60)),0,0,6⟩
/-- Rotation entry 1833 in the panel certificates modulo 149. -/
noncomputable def e149x1833 : Entry := ⟨((0,0,-2235),(-2100,765,0),(-765,-2100,0)),0,0,9⟩
/-- Rotation entry 1834 in the panel certificates modulo 149. -/
noncomputable def e149x1834 : Entry := ⟨((-2160,315,480),(-540,-480,-2115),(-195,-2160,540)),0,0,14⟩
/-- Rotation entry 1835 in the panel certificates modulo 149. -/
noncomputable def e149x1835 : Entry :=
  ⟨((-195,-540,2160),(540,-2115,-480),(-2160,-480,-315)),0,0,16⟩
/-- Rotation entry 1836 in the panel certificates modulo 149. -/
noncomputable def e149x1836 : Entry := ⟨((-540,-2115,480),(2160,-480,315),(-195,540,2160)),0,0,18⟩
/-- Rotation entry 1837 in the panel certificates modulo 149. -/
noncomputable def e149x1837 : Entry := ⟨((-2160,-315,480),(-540,480,-2115),(195,-2160,-540)),0,0,20⟩
/-- Rotation entry 1838 in the panel certificates modulo 149. -/
noncomputable def e149x1838 : Entry :=
  ⟨((315,-1440,-1680),(1680,1260,-765),(-1440,1155,-1260)),0,0,25⟩
/-- Rotation entry 1839 in the panel certificates modulo 149. -/
noncomputable def e149x1839 : Entry :=
  ⟨((-315,-1440,1680),(1440,1155,1260),(-1680,1260,765)),0,0,31⟩
/-- Rotation entry 1840 in the panel certificates modulo 149. -/
noncomputable def e149x1840 : Entry :=
  ⟨((-1260,-1440,1155),(-765,1680,1260),(1680,-315,1440)),0,0,37⟩
/-- Rotation entry 1841 in the panel certificates modulo 149. -/
noncomputable def e149x1841 : Entry :=
  ⟨((-765,1260,1680),(-1260,1155,-1440),(-1680,-1440,315)),0,0,39⟩
/-- Rotation entry 1842 in the panel certificates modulo 149. -/
noncomputable def e149x1842 : Entry :=
  ⟨((-1680,-1440,-315),(-1260,1155,1440),(765,-1260,1680)),0,0,40⟩
/-- Rotation entry 1843 in the panel certificates modulo 149. -/
noncomputable def e149x1843 : Entry :=
  ⟨((-1440,315,-1680),(-1155,1440,1260),(-1260,-1680,765)),0,0,45⟩
/-- Rotation entry 1844 in the panel certificates modulo 149. -/
noncomputable def e149x1844 : Entry := ⟨((-720,360,-2085),(60,2205,360),(-2115,-60,720)),0,0,61⟩
/-- Rotation entry 1845 in the panel certificates modulo 149. -/
noncomputable def e149x1845 : Entry := ⟨((720,-2085,360),(-60,360,2205),(-2115,-720,60)),0,0,67⟩
/-- Rotation entry 1846 in the panel certificates modulo 149. -/
noncomputable def e149x1846 : Entry := ⟨((-60,-2115,720),(2205,60,360),(360,-720,-2085)),0,0,74⟩
/-- Rotation entry 1847 in the panel certificates modulo 149. -/
noncomputable def e149x1847 : Entry :=
  ⟨((-1035,60,1980),(1620,-1260,885),(-1140,-1845,-540)),0,0,91⟩
/-- Rotation entry 1848 in the panel certificates modulo 149. -/
noncomputable def e149x1848 : Entry := ⟨((-1260,-885,1620),(1845,-540,1140),(-60,1980,1035)),0,0,96⟩
/-- Rotation entry 1849 in the panel certificates modulo 149. -/
noncomputable def e149x1849 : Entry :=
  ⟨((-1260,-1620,-885),(60,1035,-1980),(-1845,1140,540)),0,0,97⟩
/-- Rotation entry 1850 in the panel certificates modulo 149. -/
noncomputable def e149x1850 : Entry :=
  ⟨((-1845,-1140,-540),(-60,1035,-1980),(-1260,1620,885)),0,0,100⟩
/-- Rotation entry 1851 in the panel certificates modulo 149. -/
noncomputable def e149x1851 : Entry :=
  ⟨((-60,-1980,1035),(1260,-885,-1620),(-1845,-540,-1140)),0,0,103⟩
/-- Rotation entry 1852 in the panel certificates modulo 149. -/
noncomputable def e149x1852 : Entry :=
  ⟨((-1140,1035,-1620),(-540,-1980,-885),(-1845,-60,1260)),0,0,108⟩
/-- Rotation entry 1853 in the panel certificates modulo 149. -/
noncomputable def e149x1853 : Entry :=
  ⟨((-1980,-1035,-60),(-540,1140,-1845),(885,-1620,-1260)),0,0,119⟩
/-- Rotation entry 1854 in the panel certificates modulo 149. -/
noncomputable def e149x1854 : Entry :=
  ⟨((-885,-1980,540),(1620,-1035,-1140),(1260,-60,1845)),0,0,125⟩
/-- Rotation entry 1855 in the panel certificates modulo 149. -/
noncomputable def e149x1855 : Entry := ⟨((-675,-1140,1800),(2100,-675,360),(360,1800,1275)),0,0,128⟩
/-- Rotation entry 1856 in the panel certificates modulo 149. -/
noncomputable def e149x1856 : Entry := ⟨((-2100,360,675),(675,1800,1140),(-360,1275,-1800)),0,0,129⟩
/-- Rotation entry 1857 in the panel certificates modulo 149. -/
noncomputable def e149x1857 : Entry :=
  ⟨((-675,-360,2100),(-1800,1275,-360),(-1140,-1800,-675)),0,0,130⟩
/-- Rotation entry 1858 in the panel certificates modulo 149. -/
noncomputable def e149x1858 : Entry :=
  ⟨((-2100,-675,360),(-675,1140,-1800),(360,-1800,-1275)),0,0,133⟩
/-- Rotation entry 1859 in the panel certificates modulo 149. -/
noncomputable def e149x1859 : Entry :=
  ⟨((-1800,-360,1275),(-675,2100,-360),(-1140,-675,-1800)),0,0,135⟩
/-- Rotation entry 1860 in the panel certificates modulo 149. -/
noncomputable def e149x1860 : Entry := ⟨((-1275,360,1800),(1800,675,1140),(360,-2100,675)),0,0,143⟩
/-- Rotation entry 1861 in the panel certificates modulo 149. -/
noncomputable def e149x1861 : Entry := ⟨((360,-1800,1275),(2100,675,360),(675,-1140,-1800)),0,0,150⟩
/-- Rotation entry 1862 in the panel certificates modulo 149. -/
noncomputable def e149x1862 : Entry := ⟨((-1210,890,-1655),(1145,1910,190),(-1490,745,1490)),2,0,15⟩
/-- Rotation entry 1863 in the panel certificates modulo 149. -/
noncomputable def e149x1863 : Entry :=
  ⟨((-1735,-610,1270),(-1390,1070,-1385),(230,1865,1210)),2,0,19⟩
/-- Rotation entry 1864 in the panel certificates modulo 149. -/
noncomputable def e149x1864 : Entry := ⟨((-890,550,-1975),(-25,2150,610),(-2050,-265,850)),2,0,41⟩
/-- Rotation entry 1865 in the panel certificates modulo 149. -/
noncomputable def e149x1865 : Entry :=
  ⟨((-1310,-1415,1130),(535,1030,1910),(-1730,1390,-265)),2,0,76⟩
/-- Rotation entry 1866 in the panel certificates modulo 149. -/
noncomputable def e149x1866 : Entry :=
  ⟨((-1310,55,-1810),(-610,2090,505),(-1705,-790,1210)),2,0,111⟩
/-- Rotation entry 1867 in the panel certificates modulo 149. -/
noncomputable def e149x1867 : Entry :=
  ⟨((665,-430,-2090),(-1990,665,-770),(-770,-2090,185)),2,0,117⟩
/-- Rotation entry 1868 in the panel certificates modulo 149. -/
noncomputable def e149x1868 : Entry :=
  ⟨((-1270,-1210,-1385),(-610,1865,-1070),(-1735,230,1390)),2,0,131⟩
/-- Rotation entry 1869 in the panel certificates modulo 149. -/
noncomputable def e149x1869 : Entry := ⟨((-935,10,2030),(-1970,535,-910),(-490,-2170,-215)),2,0,149⟩
/-- Rotation entry 1870 in the panel certificates modulo 149. -/
noncomputable def e149x1870 : Entry :=
  ⟨((-1910,-745,-890),(190,1490,-1655),(-1145,1490,1210)),3,0,10⟩
/-- Rotation entry 1871 in the panel certificates modulo 149. -/
noncomputable def e149x1871 : Entry :=
  ⟨((950,-1610,-1225),(1750,-25,1390),(-1015,-1550,1250)),3,0,15⟩
/-- Rotation entry 1872 in the panel certificates modulo 149. -/
noncomputable def e149x1872 : Entry :=
  ⟨((-2215,-230,-190),(-190,2185,-430),(230,-410,-2185)),3,0,41⟩
/-- Rotation entry 1873 in the panel certificates modulo 149. -/
noncomputable def e149x1873 : Entry := ⟨((-1145,-1690,910),(910,455,1990),(1690,-1390,-455)),3,0,60⟩
/-- Rotation entry 1874 in the panel certificates modulo 149. -/
noncomputable def e149x1874 : Entry :=
  ⟨((-505,-2090,-610),(-1210,790,-1705),(1810,-55,-1310)),3,0,95⟩
/-- Rotation entry 1875 in the panel certificates modulo 149. -/
noncomputable def e149x1875 : Entry :=
  ⟨((-2185,-290,-370),(-10,-1730,1415),(-470,1385,1690)),3,0,117⟩
/-- Rotation entry 1876 in the panel certificates modulo 149. -/
noncomputable def e149x1876 : Entry :=
  ⟨((-2030,-10,-935),(910,-535,-1970),(-215,-2170,490)),3,0,131⟩
/-- Rotation entry 1877 in the panel certificates modulo 149. -/
noncomputable def e149x1877 : Entry :=
  ⟨((-230,-1735,1390),(1865,610,1070),(1210,-1270,-1385)),3,0,139⟩
/-- Rotation entry 1878 in the panel certificates modulo 149. -/
noncomputable def e149x1878 : Entry := ⟨((-1452,-1611,-540),(1539,-1548,480),(720,60,-2115)),0,1,3⟩
/-- Rotation entry 1879 in the panel certificates modulo 149. -/
noncomputable def e149x1879 : Entry :=
  ⟨((-792,-1656,-1275),(2085,-720,-360),(-144,-1317,1800)),0,1,8⟩
/-- Rotation entry 1880 in the panel certificates modulo 149. -/
noncomputable def e149x1880 : Entry := ⟨((459,-1788,1260),(-612,-1341,-1680),(-2100,0,765)),0,1,10⟩
/-- Rotation entry 1881 in the panel certificates modulo 149. -/
noncomputable def e149x1881 : Entry :=
  ⟨((-1917,144,-1140),(1044,-708,-1845),(480,2115,-540)),0,1,30⟩
/-- Rotation entry 1882 in the panel certificates modulo 149. -/
noncomputable def e149x1882 : Entry := ⟨((-2160,195,540),(573,864,1980),(-36,2052,-885)),0,1,36⟩
/-- Rotation entry 1883 in the panel certificates modulo 149. -/
noncomputable def e149x1883 : Entry :=
  ⟨((-1548,-1539,-480),(1611,-1452,-540),(-60,720,-2115)),0,1,76⟩
/-- Rotation entry 1884 in the panel certificates modulo 149. -/
noncomputable def e149x1884 : Entry :=
  ⟨((-1053,-804,-1800),(540,1845,-1140),(-1896,972,675)),0,1,84⟩
/-- Rotation entry 1885 in the panel certificates modulo 149. -/
noncomputable def e149x1885 : Entry := ⟨((-573,36,-2160),(1980,-885,-540),(864,2052,-195)),0,1,111⟩
/-- Rotation entry 1886 in the panel certificates modulo 149. -/
noncomputable def e149x1886 : Entry := ⟨((-756,117,-2100),(-675,2100,360),(1992,756,-675)),0,1,134⟩
/-- Rotation entry 1887 in the panel certificates modulo 149. -/
noncomputable def e149x1887 : Entry :=
  ⟨((-675,-2100,360),(2124,-693,-60),(-168,-324,-2205)),0,1,138⟩
/-- Rotation entry 1888 in the panel certificates modulo 149. -/
noncomputable def e149x1888 : Entry :=
  ⟨((-1800,675,-1140),(477,-1464,-1620),(-1236,-1548,1035)),0,1,145⟩
/-- Rotation entry 1889 in the panel certificates modulo 149. -/
noncomputable def e149x1889 : Entry := ⟨((722,-1354,-1625),(2050,25,890),(-521,-1778,1250)),2,1,106⟩
/-- Rotation entry 1890 in the panel certificates modulo 149. -/
noncomputable def e149x1890 : Entry := ⟨((-1980,885,540),(60,1260,-1845),(1035,1620,1140)),0,0,111⟩
/-- Rotation entry 1891 in the panel certificates modulo 149. -/
noncomputable def e149x1891 : Entry := ⟨((-1990,665,-770),(665,-430,-2090),(770,2090,-185)),2,0,117⟩
/-- Rotation entry 1892 in the panel certificates modulo 149. -/
noncomputable def e149x1892 : Entry := ⟨((-1884,-612,1035),(963,384,1980),(720,-2115,60)),0,1,1⟩
/-- Rotation entry 1893 in the panel certificates modulo 149. -/
noncomputable def e149x1893 : Entry :=
  ⟨((-1140,675,-1800),(-1800,360,1275),(-675,-2100,-360)),0,0,127⟩
/-- Rotation entry 1894 in the panel certificates modulo 149. -/
noncomputable def e149x1894 : Entry :=
  ⟨((-55,-1810,-1310),(-790,-1210,1705),(-2090,505,-610)),2,0,83⟩
/-- Rotation entry 1895 in the panel certificates modulo 149. -/
noncomputable def e149x1895 : Entry :=
  ⟨((-2030,-935,-10),(-215,490,-2170),(910,-1970,-535)),2,0,138⟩
/-- Rotation entry 1896 in the panel certificates modulo 149. -/
noncomputable def e149x1896 : Entry :=
  ⟨((-1221,-1728,-720),(-1728,1371,-360),(720,360,-2085)),0,1,60⟩
/-- Rotation entry 1897 in the panel certificates modulo 149. -/
noncomputable def e149x1897 : Entry := ⟨((-168,-2124,-675),(2205,-60,-360),(324,-693,2100)),0,1,71⟩
/-- Rotation entry 1898 in the panel certificates modulo 149. -/
noncomputable def e149x1898 : Entry :=
  ⟨((-1145,190,1910),(1210,-1655,890),(-1490,-1490,-745)),2,0,20⟩
/-- Rotation entry 1899 in the panel certificates modulo 149. -/
noncomputable def e149x1899 : Entry := ⟨((-185,-2090,770),(770,665,1990),(-2090,430,665)),2,0,96⟩
/-- Rotation entry 1900 in the panel certificates modulo 149. -/
noncomputable def e149x1900 : Entry := ⟨((290,-2185,370),(1385,470,1690),(-1730,10,1415)),2,0,119⟩
/-- Rotation entry 1901 in the panel certificates modulo 149. -/
noncomputable def e149x1901 : Entry := ⟨((-2170,-490,-215),(-10,935,-2030),(-535,1970,910)),2,0,142⟩
/-- Rotation entry 1902 in the panel certificates modulo 149. -/
noncomputable def e149x1902 : Entry := ⟨((-1970,535,-910),(-935,10,2030),(490,2170,215)),2,0,149⟩
/-- Rotation entry 1903 in the panel certificates modulo 149. -/
noncomputable def e149x1903 : Entry :=
  ⟨((-1750,1390,-25),(-1015,-1250,1550),(-950,-1225,-1610)),3,0,20⟩
/-- Rotation entry 1904 in the panel certificates modulo 149. -/
noncomputable def e149x1904 : Entry :=
  ⟨((-535,-1310,1730),(1910,-1130,-265),(-1030,-1415,-1390)),3,0,39⟩
/-- Rotation entry 1905 in the panel certificates modulo 149. -/
noncomputable def e149x1905 : Entry := ⟨((850,-1975,610),(-265,550,2150),(-2050,-890,-25)),3,0,96⟩
/-- Rotation entry 1906 in the panel certificates modulo 149. -/
noncomputable def e149x1906 : Entry := ⟨((935,-2030,-10),(490,215,2170),(-1970,-910,535)),3,0,128⟩
/-- Rotation entry 1907 in the panel certificates modulo 149. -/
noncomputable def e149x1907 : Entry := ⟨((-612,-1341,-1680),(-459,1788,-1260),(2100,0,-765)),0,1,10⟩
/-- Rotation entry 1908 in the panel certificates modulo 149. -/
noncomputable def e149x1908 : Entry := ⟨((-1368,1701,480),(549,-168,2160),(-1680,-1440,315)),0,1,39⟩
/-- Rotation entry 1909 in the panel certificates modulo 149. -/
noncomputable def e149x1909 : Entry :=
  ⟨((-1140,-1620,1035),(-1152,1539,1140),(-1539,48,-1620)),0,1,95⟩
/-- Rotation entry 1910 in the panel certificates modulo 149. -/
noncomputable def e149x1910 : Entry := ⟨((-1845,-60,1260),(1116,963,1680),(588,-2016,765)),0,1,108⟩
/-- Rotation entry 1911 in the panel certificates modulo 149. -/
noncomputable def e149x1911 : Entry :=
  ⟨((-1275,1800,-360),(1224,507,-1800),(-1368,-1224,-1275)),0,1,139⟩
/-- Rotation entry 1912 in the panel certificates modulo 149. -/
noncomputable def e149x1912 : Entry :=
  ⟨((-1275,-1800,-360),(1656,-1317,720),(-792,144,2085)),0,1,144⟩
/-- Rotation entry 1913 in the panel certificates modulo 149. -/
noncomputable def e149x1913 : Entry := ⟨((0,-1788,1341),(2235,0,0),(0,1341,1788)),0,5,0⟩
/-- Rotation entry 1914 in the panel certificates modulo 149. -/
noncomputable def e149x1914 : Entry := ⟨((540,-2115,480),(2160,480,-315),(195,540,2160)),0,0,15⟩
/-- Rotation entry 1915 in the panel certificates modulo 149. -/
noncomputable def e149x1915 : Entry :=
  ⟨((-1260,-1680,-765),(1440,-315,-1680),(-1155,1440,-1260)),0,0,46⟩
/-- Rotation entry 1916 in the panel certificates modulo 149. -/
noncomputable def e149x1916 : Entry :=
  ⟨((-540,-1980,-885),(-1140,1035,-1620),(1845,60,-1260)),0,0,108⟩
/-- Rotation entry 1917 in the panel certificates modulo 149. -/
noncomputable def e149x1917 : Entry := ⟨((-1620,885,-1260),(1035,1980,60),(-1140,540,1845)),0,0,112⟩
/-- Rotation entry 1918 in the panel certificates modulo 149. -/
noncomputable def e149x1918 : Entry :=
  ⟨((-1810,1130,-665),(1015,490,-1930),(-830,-1865,-910)),2,0,22⟩
/-- Rotation entry 1919 in the panel certificates modulo 149. -/
noncomputable def e149x1919 : Entry :=
  ⟨((-1870,-790,-935),(-1210,935,1630),(-185,1870,-1210)),2,0,53⟩
/-- Rotation entry 1920 in the panel certificates modulo 149. -/
noncomputable def e149x1920 : Entry := ⟨((-890,-1625,1250),(-1625,1390,650),(1250,650,1735)),2,0,79⟩
/-- Rotation entry 1921 in the panel certificates modulo 149. -/
noncomputable def e149x1921 : Entry :=
  ⟨((-1495,410,-1610),(-910,1610,1255),(-1390,-1495,910)),2,0,116⟩
/-- Rotation entry 1922 in the panel certificates modulo 149. -/
noncomputable def e149x1922 : Entry := ⟨((-770,-2090,185),(1990,-665,770),(-665,430,2090)),2,0,117⟩
/-- Rotation entry 1923 in the panel certificates modulo 149. -/
noncomputable def e149x1923 : Entry :=
  ⟨((-1625,-650,-1390),(-1250,1735,650),(890,1250,-1625)),2,0,121⟩
/-- Rotation entry 1924 in the panel certificates modulo 149. -/
noncomputable def e149x1924 : Entry :=
  ⟨((-70,-1015,1990),(-2215,290,70),(-290,-1970,-1015)),2,0,124⟩
/-- Rotation entry 1925 in the panel certificates modulo 149. -/
noncomputable def e149x1925 : Entry := ⟨((-1975,-610,850),(-550,2150,265),(890,-25,2050)),2,0,126⟩
/-- Rotation entry 1926 in the panel certificates modulo 149. -/
noncomputable def e149x1926 : Entry := ⟨((10,-935,2030),(-535,1970,910),(-2170,-490,-215)),2,0,142⟩
/-- Rotation entry 1927 in the panel certificates modulo 149. -/
noncomputable def e149x1927 : Entry :=
  ⟨((1490,-1490,-745),(-190,-1145,1910),(-1655,-1210,-890)),3,0,22⟩
/-- Rotation entry 1928 in the panel certificates modulo 149. -/
noncomputable def e149x1928 : Entry :=
  ⟨((-535,-1310,1730),(1910,-1130,-265),(1030,1415,1390)),3,0,39⟩
/-- Rotation entry 1929 in the panel certificates modulo 149. -/
noncomputable def e149x1929 : Entry :=
  ⟨((265,-1390,-1730),(1910,1030,-535),(1130,-1415,1310)),3,0,53⟩
/-- Rotation entry 1930 in the panel certificates modulo 149. -/
noncomputable def e149x1930 : Entry :=
  ⟨((-745,-1490,1490),(1910,190,1145),(890,-1655,-1210)),3,0,57⟩
/-- Rotation entry 1931 in the panel certificates modulo 149. -/
noncomputable def e149x1931 : Entry := ⟨((-1990,70,-1015),(1015,290,-1970),(70,-2215,-290)),3,0,88⟩
/-- Rotation entry 1932 in the panel certificates modulo 149. -/
noncomputable def e149x1932 : Entry := ⟨((-10,-1730,1415),(2185,290,370),(470,-1385,-1690)),3,0,117⟩
/-- Rotation entry 1933 in the panel certificates modulo 149. -/
noncomputable def e149x1933 : Entry := ⟨((290,-1970,-1015),(2215,290,70),(70,-1015,1990)),3,0,121⟩
/-- Rotation entry 1934 in the panel certificates modulo 149. -/
noncomputable def e149x1934 : Entry :=
  ⟨((-1385,470,1690),(-290,-2185,370),(-1730,-10,-1415)),3,0,126⟩
/-- Rotation entry 1935 in the panel certificates modulo 149. -/
noncomputable def e149x1935 : Entry :=
  ⟨((290,-1730,1385),(-370,-1415,-1690),(-2185,10,470)),3,0,134⟩
/-- Rotation entry 1936 in the panel certificates modulo 149. -/
noncomputable def e149x1936 : Entry :=
  ⟨((-2115,480,540),(144,1917,-1140),(-708,-1044,-1845)),0,1,57⟩
/-- Rotation entry 1937 in the panel certificates modulo 149. -/
noncomputable def e149x1937 : Entry :=
  ⟨((-1236,477,1800),(1035,-1620,1140),(-1548,-1464,-675)),0,1,88⟩
/-- Rotation entry 1938 in the panel certificates modulo 149. -/
noncomputable def e149x1938 : Entry :=
  ⟨((1260,-1620,885),(1512,291,-1620),(-1059,-1512,-1260)),0,1,106⟩
/-- Rotation entry 1939 in the panel certificates modulo 149. -/
noncomputable def e149x1939 : Entry := ⟨((-1980,885,540),(864,2052,-195),(-573,36,-2160)),0,1,111⟩
/-- Rotation entry 1940 in the panel certificates modulo 149. -/
noncomputable def e149x1940 : Entry := ⟨((1341,1788,0),(0,0,-2235),(-1788,1341,0)),0,1,0⟩
/-- Rotation entry 1941 in the panel certificates modulo 149. -/
noncomputable def e149x1941 : Entry := ⟨((1341,0,1788),(0,-2235,0),(-1788,0,1341)),0,2,0⟩
/-- Rotation entry 1942 in the panel certificates modulo 149. -/
noncomputable def e149x1942 : Entry := ⟨((1788,0,1341),(1341,0,-1788),(0,-2235,0)),0,3,0⟩
/-- Rotation entry 1943 in the panel certificates modulo 149. -/
noncomputable def e149x1943 : Entry := ⟨((-1341,1788,0),(0,0,-2235),(1788,1341,0)),0,4,0⟩
/-- Rotation entry 1944 in the panel certificates modulo 149. -/
noncomputable def e149x1944 : Entry := ⟨((-1341,0,1788),(0,-2235,0),(1788,0,1341)),0,3,0⟩
/-- Rotation entry 1945 in the panel certificates modulo 149. -/
noncomputable def e149x1945 : Entry :=
  ⟨((-745,-298,2086),(-1490,-1490,-745),(-1490,1639,-298)),2,5,0⟩
/-- Rotation entry 1946 in the panel certificates modulo 149. -/
noncomputable def e149x1946 : Entry := ⟨((745,-298,2086),(1490,-1490,-745),(1490,1639,-298)),3,5,0⟩
/-- Rotation entry 1947 in the panel certificates modulo 149. -/
noncomputable def e149x1947 : Entry := ⟨((1490,298,1639),(745,-2086,-298),(1490,745,-1490)),4,5,0⟩
/-- Rotation entry 1948 in the panel certificates modulo 149. -/
noncomputable def e149x1948 : Entry := ⟨((2085,720,360),(720,-2115,60),(-360,-60,2205)),0,0,1⟩
/-- Rotation entry 1949 in the panel certificates modulo 149. -/
noncomputable def e149x1949 : Entry := ⟨((2085,360,720),(720,60,-2115),(-360,2205,-60)),0,0,3⟩
/-- Rotation entry 1950 in the panel certificates modulo 149. -/
noncomputable def e149x1950 : Entry := ⟨((765,2100,0),(2100,-765,0),(0,0,-2235)),0,0,9⟩
/-- Rotation entry 1951 in the panel certificates modulo 149. -/
noncomputable def e149x1951 : Entry := ⟨((765,0,2100),(2100,0,-765),(0,-2235,0)),0,0,10⟩
/-- Rotation entry 1952 in the panel certificates modulo 149. -/
noncomputable def e149x1952 : Entry := ⟨((-765,0,2100),(-2100,0,-765),(0,-2235,0)),0,0,11⟩
/-- Rotation entry 1953 in the panel certificates modulo 149. -/
noncomputable def e149x1953 : Entry := ⟨((-765,2100,0),(-2100,-765,0),(0,0,-2235)),0,0,12⟩
/-- Rotation entry 1954 in the panel certificates modulo 149. -/
noncomputable def e149x1954 : Entry := ⟨((2160,480,315),(540,-2115,-480),(195,540,-2160)),0,0,16⟩
/-- Rotation entry 1955 in the panel certificates modulo 149. -/
noncomputable def e149x1955 : Entry := ⟨((-480,-540,2115),(-2160,-195,-540),(-315,2160,480)),0,0,21⟩
/-- Rotation entry 1956 in the panel certificates modulo 149. -/
noncomputable def e149x1956 : Entry := ⟨((-315,2160,-480),(2160,195,-540),(480,540,2115)),0,0,22⟩
/-- Rotation entry 1957 in the panel certificates modulo 149. -/
noncomputable def e149x1957 : Entry :=
  ⟨((1680,-765,1260),(315,-1680,-1440),(1440,1260,-1155)),0,0,23⟩
/-- Rotation entry 1958 in the panel certificates modulo 149. -/
noncomputable def e149x1958 : Entry :=
  ⟨((1440,1260,1155),(-315,1680,-1440),(1680,-765,-1260)),0,0,24⟩
/-- Rotation entry 1959 in the panel certificates modulo 149. -/
noncomputable def e149x1959 : Entry :=
  ⟨((1680,1260,-765),(315,-1440,-1680),(1440,-1155,1260)),0,0,25⟩
/-- Rotation entry 1960 in the panel certificates modulo 149. -/
noncomputable def e149x1960 : Entry :=
  ⟨((-480,2115,-540),(-2160,-540,-195),(315,-480,-2160)),0,0,27⟩
/-- Rotation entry 1961 in the panel certificates modulo 149. -/
noncomputable def e149x1961 : Entry := ⟨((315,-480,2160),(480,-2115,-540),(2160,540,-195)),0,0,28⟩
/-- Rotation entry 1962 in the panel certificates modulo 149. -/
noncomputable def e149x1962 : Entry := ⟨((-315,-480,2160),(2160,-540,195),(480,2115,540)),0,0,29⟩
/-- Rotation entry 1963 in the panel certificates modulo 149. -/
noncomputable def e149x1963 : Entry := ⟨((480,2115,-540),(2160,-540,-195),(315,480,2160)),0,0,30⟩
/-- Rotation entry 1964 in the panel certificates modulo 149. -/
noncomputable def e149x1964 : Entry := ⟨((315,2160,-480),(-2160,195,-540),(-480,540,2115)),0,0,35⟩
/-- Rotation entry 1965 in the panel certificates modulo 149. -/
noncomputable def e149x1965 : Entry := ⟨((-1680,315,1440),(765,-1680,1260),(1260,1440,1155)),0,0,38⟩
/-- Rotation entry 1966 in the panel certificates modulo 149. -/
noncomputable def e149x1966 : Entry :=
  ⟨((-1260,1155,1440),(-1680,-1440,-315),(-765,1260,-1680)),0,0,40⟩
/-- Rotation entry 1967 in the panel certificates modulo 149. -/
noncomputable def e149x1967 : Entry :=
  ⟨((1260,1155,1440),(1680,-1440,-315),(765,1260,-1680)),0,0,41⟩
/-- Rotation entry 1968 in the panel certificates modulo 149. -/
noncomputable def e149x1968 : Entry :=
  ⟨((1680,315,1440),(-765,-1680,1260),(-1260,1440,1155)),0,0,43⟩
/-- Rotation entry 1969 in the panel certificates modulo 149. -/
noncomputable def e149x1969 : Entry :=
  ⟨((-1155,1440,1260),(-1440,315,-1680),(1260,1680,-765)),0,0,45⟩
/-- Rotation entry 1970 in the panel certificates modulo 149. -/
noncomputable def e149x1970 : Entry :=
  ⟨((-1155,1260,1440),(-1440,-1680,315),(1260,-765,1680)),0,0,47⟩
/-- Rotation entry 1971 in the panel certificates modulo 149. -/
noncomputable def e149x1971 : Entry :=
  ⟨((1155,1260,1440),(1440,-1680,315),(-1260,-765,1680)),0,0,50⟩
/-- Rotation entry 1972 in the panel certificates modulo 149. -/
noncomputable def e149x1972 : Entry :=
  ⟨((1155,1440,1260),(1440,315,-1680),(-1260,1680,-765)),0,0,52⟩
/-- Rotation entry 1973 in the panel certificates modulo 149. -/
noncomputable def e149x1973 : Entry := ⟨((2115,-720,-60),(60,360,-2205),(720,2085,360)),0,0,53⟩
/-- Rotation entry 1974 in the panel certificates modulo 149. -/
noncomputable def e149x1974 : Entry := ⟨((60,360,2205),(-720,-2085,360),(2115,-720,60)),0,0,54⟩
/-- Rotation entry 1975 in the panel certificates modulo 149. -/
noncomputable def e149x1975 : Entry := ⟨((480,2160,315),(540,195,-2160),(2115,-540,480)),0,0,56⟩
/-- Rotation entry 1976 in the panel certificates modulo 149. -/
noncomputable def e149x1976 : Entry := ⟨((540,2160,195),(2115,-480,-540),(-480,315,-2160)),0,0,57⟩
/-- Rotation entry 1977 in the panel certificates modulo 149. -/
noncomputable def e149x1977 : Entry := ⟨((-480,315,2160),(-540,-2160,195),(-2115,480,-540)),0,0,58⟩
/-- Rotation entry 1978 in the panel certificates modulo 149. -/
noncomputable def e149x1978 : Entry := ⟨((-60,2205,360),(720,360,-2085),(2115,-60,720)),0,0,60⟩
/-- Rotation entry 1979 in the panel certificates modulo 149. -/
noncomputable def e149x1979 : Entry := ⟨((-720,360,2085),(-2115,-60,-720),(60,2205,-360)),0,0,62⟩
/-- Rotation entry 1980 in the panel certificates modulo 149. -/
noncomputable def e149x1980 : Entry := ⟨((480,315,2160),(540,-2160,195),(2115,480,-540)),0,0,63⟩
/-- Rotation entry 1981 in the panel certificates modulo 149. -/
noncomputable def e149x1981 : Entry := ⟨((-540,2160,195),(-2115,-480,-540),(480,315,-2160)),0,0,64⟩
/-- Rotation entry 1982 in the panel certificates modulo 149. -/
noncomputable def e149x1982 : Entry := ⟨((-480,2160,315),(-540,195,-2160),(-2115,-540,480)),0,0,65⟩
/-- Rotation entry 1983 in the panel certificates modulo 149. -/
noncomputable def e149x1983 : Entry := ⟨((-540,195,2160),(-2115,-540,-480),(480,-2160,315)),0,0,66⟩
/-- Rotation entry 1984 in the panel certificates modulo 149. -/
noncomputable def e149x1984 : Entry := ⟨((-60,360,2205),(720,-2085,360),(2115,720,-60)),0,0,67⟩
/-- Rotation entry 1985 in the panel certificates modulo 149. -/
noncomputable def e149x1985 : Entry := ⟨((-720,2085,360),(-2115,-720,-60),(60,-360,2205)),0,0,68⟩
/-- Rotation entry 1986 in the panel certificates modulo 149. -/
noncomputable def e149x1986 : Entry := ⟨((360,-720,2085),(-60,-2115,-720),(-2205,-60,360)),0,0,73⟩
/-- Rotation entry 1987 in the panel certificates modulo 149. -/
noncomputable def e149x1987 : Entry := ⟨((0,2100,-765),(2235,0,0),(0,765,2100)),0,0,77⟩
/-- Rotation entry 1988 in the panel certificates modulo 149. -/
noncomputable def e149x1988 : Entry := ⟨((0,-765,2100),(2235,0,0),(0,2100,765)),0,0,78⟩
/-- Rotation entry 1989 in the panel certificates modulo 149. -/
noncomputable def e149x1989 : Entry := ⟨((1260,-60,-1845),(1620,-1035,1140),(885,1980,540)),0,0,79⟩
/-- Rotation entry 1990 in the panel certificates modulo 149. -/
noncomputable def e149x1990 : Entry := ⟨((885,1260,1620),(-1980,60,1035),(-540,1845,-1140)),0,0,81⟩
/-- Rotation entry 1991 in the panel certificates modulo 149. -/
noncomputable def e149x1991 : Entry := ⟨((-1260,1845,-60),(885,540,-1980),(1620,1140,1035)),0,0,82⟩
/-- Rotation entry 1992 in the panel certificates modulo 149. -/
noncomputable def e149x1992 : Entry := ⟨((1260,1845,-60),(-885,540,-1980),(-1620,1140,1035)),0,0,83⟩
/-- Rotation entry 1993 in the panel certificates modulo 149. -/
noncomputable def e149x1993 : Entry := ⟨((1620,1035,-1140),(885,-1980,-540),(1260,60,1845)),0,0,86⟩
/-- Rotation entry 1994 in the panel certificates modulo 149. -/
noncomputable def e149x1994 : Entry := ⟨((1620,885,1260),(1140,540,-1845),(-1035,1980,-60)),0,0,87⟩
/-- Rotation entry 1995 in the panel certificates modulo 149. -/
noncomputable def e149x1995 : Entry :=
  ⟨((-1035,1140,1620),(-1980,-540,-885),(-60,-1845,1260)),0,0,89⟩
/-- Rotation entry 1996 in the panel certificates modulo 149. -/
noncomputable def e149x1996 : Entry := ⟨((1140,1845,540),(1035,-60,-1980),(-1620,1260,-885)),0,0,91⟩
/-- Rotation entry 1997 in the panel certificates modulo 149. -/
noncomputable def e149x1997 : Entry := ⟨((1035,1140,1620),(1980,-540,-885),(60,-1845,1260)),0,0,92⟩
/-- Rotation entry 1998 in the panel certificates modulo 149. -/
noncomputable def e149x1998 : Entry := ⟨((-1620,885,1260),(-1140,540,-1845),(1035,1980,-60)),0,0,94⟩
/-- Rotation entry 1999 in the panel certificates modulo 149. -/
noncomputable def e149x1999 : Entry := ⟨((540,885,1980),(1845,-1260,60),(1140,1620,-1035)),0,0,95⟩
/-- Rotation entry 2000 in the panel certificates modulo 149. -/
noncomputable def e149x2000 : Entry := ⟨((1140,1035,1620),(1845,-60,-1260),(540,-1980,885)),0,0,99⟩
/-- Rotation entry 2001 in the panel certificates modulo 149. -/
noncomputable def e149x2001 : Entry :=
  ⟨((-540,885,1980),(-1845,-1260,60),(-1140,1620,-1035)),0,0,102⟩
/-- Rotation entry 2002 in the panel certificates modulo 149. -/
noncomputable def e149x2002 : Entry :=
  ⟨((-1140,1620,1035),(-1845,-1260,-60),(-540,885,-1980)),0,0,104⟩
/-- Rotation entry 2003 in the panel certificates modulo 149. -/
noncomputable def e149x2003 : Entry := ⟨((1260,1620,-885),(-1845,1140,-540),(60,1035,1980)),0,0,107⟩
/-- Rotation entry 2004 in the panel certificates modulo 149. -/
noncomputable def e149x2004 : Entry := ⟨((540,1980,885),(1845,60,-1260),(1140,-1035,1620)),0,0,108⟩
/-- Rotation entry 2005 in the panel certificates modulo 149. -/
noncomputable def e149x2005 : Entry := ⟨((1140,1620,1035),(1845,-1260,-60),(540,885,-1980)),0,0,109⟩
/-- Rotation entry 2006 in the panel certificates modulo 149. -/
noncomputable def e149x2006 : Entry := ⟨((1035,1620,1140),(1980,-885,-540),(60,1260,-1845)),0,0,111⟩
/-- Rotation entry 2007 in the panel certificates modulo 149. -/
noncomputable def e149x2007 : Entry :=
  ⟨((-1620,1260,885),(-1140,-1845,540),(1035,-60,1980)),0,0,113⟩
/-- Rotation entry 2008 in the panel certificates modulo 149. -/
noncomputable def e149x2008 : Entry := ⟨((1620,1260,885),(1140,-1845,540),(-1035,-60,1980)),0,0,116⟩
/-- Rotation entry 2009 in the panel certificates modulo 149. -/
noncomputable def e149x2009 : Entry :=
  ⟨((-1035,1620,1140),(-1980,-885,-540),(-60,1260,-1845)),0,0,118⟩
/-- Rotation entry 2010 in the panel certificates modulo 149. -/
noncomputable def e149x2010 : Entry := ⟨((-1260,-60,1845),(885,-1980,540),(1620,1035,1140)),0,0,120⟩
/-- Rotation entry 2011 in the panel certificates modulo 149. -/
noncomputable def e149x2011 : Entry := ⟨((1620,-1140,1035),(885,-540,-1980),(1260,1845,60)),0,0,121⟩
/-- Rotation entry 2012 in the panel certificates modulo 149. -/
noncomputable def e149x2012 : Entry := ⟨((885,-1260,1620),(-1980,-60,1035),(540,1845,1140)),0,0,122⟩
/-- Rotation entry 2013 in the panel certificates modulo 149. -/
noncomputable def e149x2013 : Entry :=
  ⟨((1980,-60,1035),(-885,-1260,1620),(540,-1845,-1140)),0,0,123⟩
/-- Rotation entry 2014 in the panel certificates modulo 149. -/
noncomputable def e149x2014 : Entry :=
  ⟨((1620,1140,-1035),(1260,-1845,-60),(-885,-540,-1980)),0,0,124⟩
/-- Rotation entry 2015 in the panel certificates modulo 149. -/
noncomputable def e149x2015 : Entry :=
  ⟨((1260,-60,1845),(-885,-1980,540),(-1620,1035,1140)),0,0,125⟩
/-- Rotation entry 2016 in the panel certificates modulo 149. -/
noncomputable def e149x2016 : Entry := ⟨((885,1620,1260),(-1980,1035,60),(-540,-1140,1845)),0,0,126⟩
/-- Rotation entry 2017 in the panel certificates modulo 149. -/
noncomputable def e149x2017 : Entry := ⟨((675,2100,360),(-1140,675,-1800),(-1800,360,1275)),0,0,127⟩
/-- Rotation entry 2018 in the panel certificates modulo 149. -/
noncomputable def e149x2018 : Entry := ⟨((675,1800,1140),(-2100,360,675),(360,-1275,1800)),0,0,129⟩
/-- Rotation entry 2019 in the panel certificates modulo 149. -/
noncomputable def e149x2019 : Entry :=
  ⟨((-675,-360,2100),(-1800,1275,-360),(1140,1800,675)),0,0,130⟩
/-- Rotation entry 2020 in the panel certificates modulo 149. -/
noncomputable def e149x2020 : Entry := ⟨((675,-360,2100),(1800,1275,-360),(-1140,1800,675)),0,0,131⟩
/-- Rotation entry 2021 in the panel certificates modulo 149. -/
noncomputable def e149x2021 : Entry := ⟨((2100,360,675),(360,1275,-1800),(-675,1800,1140)),0,0,132⟩
/-- Rotation entry 2022 in the panel certificates modulo 149. -/
noncomputable def e149x2022 : Entry := ⟨((-675,2100,360),(1140,675,-1800),(1800,360,1275)),0,0,134⟩
/-- Rotation entry 2023 in the panel certificates modulo 149. -/
noncomputable def e149x2023 : Entry := ⟨((675,360,2100),(-1140,-1800,675),(-1800,1275,360)),0,0,136⟩
/-- Rotation entry 2024 in the panel certificates modulo 149. -/
noncomputable def e149x2024 : Entry := ⟨((-675,360,2100),(1140,-1800,675),(1800,1275,360)),0,0,137⟩
/-- Rotation entry 2025 in the panel certificates modulo 149. -/
noncomputable def e149x2025 : Entry := ⟨((360,675,2100),(1275,-1800,360),(-1800,-1140,675)),0,0,139⟩
/-- Rotation entry 2026 in the panel certificates modulo 149. -/
noncomputable def e149x2026 : Entry :=
  ⟨((-360,2100,675),(-1275,360,-1800),(1800,675,-1140)),0,0,140⟩
/-- Rotation entry 2027 in the panel certificates modulo 149. -/
noncomputable def e149x2027 : Entry :=
  ⟨((-1275,1800,360),(-1800,-1140,-675),(360,675,-2100)),0,0,141⟩
/-- Rotation entry 2028 in the panel certificates modulo 149. -/
noncomputable def e149x2028 : Entry :=
  ⟨((1275,1800,360),(1800,-1140,-675),(-360,675,-2100)),0,0,144⟩
/-- Rotation entry 2029 in the panel certificates modulo 149. -/
noncomputable def e149x2029 : Entry := ⟨((1275,360,-1800),(1800,-675,1140),(360,2100,675)),0,0,145⟩
/-- Rotation entry 2030 in the panel certificates modulo 149. -/
noncomputable def e149x2030 : Entry :=
  ⟨((-360,675,2100),(-1275,-1800,360),(1800,-1140,675)),0,0,146⟩
/-- Rotation entry 2031 in the panel certificates modulo 149. -/
noncomputable def e149x2031 : Entry := ⟨((675,1140,1800),(-2100,675,360),(360,1800,-1275)),0,0,147⟩
/-- Rotation entry 2032 in the panel certificates modulo 149. -/
noncomputable def e149x2032 : Entry := ⟨((675,-1800,1140),(2100,360,-675),(360,1275,1800)),0,0,149⟩
/-- Rotation entry 2033 in the panel certificates modulo 149. -/
noncomputable def e149x2033 : Entry := ⟨((2100,675,360),(360,-1800,1275),(-675,1140,1800)),0,0,150⟩
/-- Rotation entry 2034 in the panel certificates modulo 149. -/
noncomputable def e149x2034 : Entry := ⟨((-935,1210,1630),(1870,-185,1210),(790,1870,-935)),1,0,2⟩
/-- Rotation entry 2035 in the panel certificates modulo 149. -/
noncomputable def e149x2035 : Entry :=
  ⟨((-1390,1730,-265),(-1415,-1310,-1130),(-1030,-535,1910)),1,0,6⟩
/-- Rotation entry 2036 in the panel certificates modulo 149. -/
noncomputable def e149x2036 : Entry :=
  ⟨((1735,1270,610),(-230,1210,-1865),(1390,-1385,-1070)),1,0,18⟩
/-- Rotation entry 2037 in the panel certificates modulo 149. -/
noncomputable def e149x2037 : Entry := ⟨((1810,505,1210),(-1310,610,1705),(55,-2090,790)),1,0,32⟩
/-- Rotation entry 2038 in the panel certificates modulo 149. -/
noncomputable def e149x2038 : Entry := ⟨((265,850,2050),(-2150,610,25),(550,1975,-890)),1,0,46⟩
/-- Rotation entry 2039 in the panel certificates modulo 149. -/
noncomputable def e149x2039 : Entry := ⟨((505,1210,1810),(-2090,790,55),(610,1705,-1310)),1,0,48⟩
/-- Rotation entry 2040 in the panel certificates modulo 149. -/
noncomputable def e149x2040 : Entry := ⟨((265,2050,850),(-2150,25,610),(550,-890,1975)),1,0,49⟩
/-- Rotation entry 2041 in the panel certificates modulo 149. -/
noncomputable def e149x2041 : Entry := ⟨((505,1810,1210),(-2090,55,790),(610,-1310,1705)),1,0,51⟩
/-- Rotation entry 2042 in the panel certificates modulo 149. -/
noncomputable def e149x2042 : Entry :=
  ⟨((1550,-25,1610),(-1015,-1750,950),(1250,-1390,-1225)),1,0,69⟩
/-- Rotation entry 2043 in the panel certificates modulo 149. -/
noncomputable def e149x2043 : Entry :=
  ⟨((1550,1610,-25),(-1015,950,-1750),(1250,-1225,-1390)),1,0,71⟩
/-- Rotation entry 2044 in the panel certificates modulo 149. -/
noncomputable def e149x2044 : Entry := ⟨((2050,25,-890),(-850,-610,-1975),(-265,2150,-550)),1,0,100⟩
/-- Rotation entry 2045 in the panel certificates modulo 149. -/
noncomputable def e149x2045 : Entry := ⟨((850,1975,610),(2050,-890,25),(265,550,-2150)),1,0,103⟩
/-- Rotation entry 2046 in the panel certificates modulo 149. -/
noncomputable def e149x2046 : Entry :=
  ⟨((2090,-430,665),(-185,-2090,-770),(-770,-665,1990)),1,0,110⟩
/-- Rotation entry 2047 in the panel certificates modulo 149. -/
noncomputable def e149x2047 : Entry := ⟨((720,1728,-1221),(-2085,360,-720),(360,-1371,-1728)),0,5,5⟩
/-- Rotation entry 2048 in the panel certificates modulo 149. -/
noncomputable def e149x2048 : Entry := ⟨((2085,-720,-360),(-360,-1728,1371),(720,1221,1728)),0,5,8⟩
/-- Rotation entry 2049 in the panel certificates modulo 149. -/
noncomputable def e149x2049 : Entry := ⟨((315,1680,1440),(480,1368,-1701),(-2160,549,-168)),0,5,34⟩
/-- Rotation entry 2050 in the panel certificates modulo 149. -/
noncomputable def e149x2050 : Entry :=
  ⟨((-1035,1620,-1140),(1620,-48,-1539),(1140,1539,1152)),0,5,88⟩
/-- Rotation entry 2051 in the panel certificates modulo 149. -/
noncomputable def e149x2051 : Entry := ⟨((-60,1845,1260),(-2205,-252,264),(360,-1236,1827)),0,5,114⟩
/-- Rotation entry 2052 in the panel certificates modulo 149. -/
noncomputable def e149x2052 : Entry :=
  ⟨((1260,1512,-1059),(885,-1620,-1260),(1620,-291,1512)),0,5,119⟩
/-- Rotation entry 2053 in the panel certificates modulo 149. -/
noncomputable def e149x2053 : Entry :=
  ⟨((-1035,1548,-1236),(-1140,675,1800),(1620,1464,477)),0,5,138⟩
/-- Rotation entry 2054 in the panel certificates modulo 149. -/
noncomputable def e149x2054 : Entry := ⟨((-25,2162,566),(1610,410,-1495),(-1550,391,-1562)),1,5,84⟩
/-- Rotation entry 2055 in the panel certificates modulo 149. -/
noncomputable def e149x2055 : Entry := ⟨((1490,745,-1490),(1490,298,1639),(-745,2086,298)),4,5,0⟩
/-- Rotation entry 2056 in the panel certificates modulo 149. -/
noncomputable def e149x2056 : Entry := ⟨((675,2100,-360),(1800,-360,1275),(-1140,675,1800)),0,0,138⟩
/-- Rotation entry 2057 in the panel certificates modulo 149. -/
noncomputable def e149x2057 : Entry := ⟨((-455,910,1990),(-1390,-1690,455),(1690,-1145,910)),1,0,73⟩
/-- Rotation entry 2058 in the panel certificates modulo 149. -/
noncomputable def e149x2058 : Entry :=
  ⟨((650,1250,-1735),(-1625,-890,-1250),(-1390,1625,650)),1,0,88⟩
/-- Rotation entry 2059 in the panel certificates modulo 149. -/
noncomputable def e149x2059 : Entry := ⟨((-2115,708,144),(-540,-1845,1140),(480,1044,1917)),0,5,84⟩
/-- Rotation entry 2060 in the panel certificates modulo 149. -/
noncomputable def e149x2060 : Entry :=
  ⟨((-315,-480,2160),(-480,-2115,-540),(-2160,540,-195)),0,0,29⟩
/-- Rotation entry 2061 in the panel certificates modulo 149. -/
noncomputable def e149x2061 : Entry := ⟨((540,195,2160),(2115,-540,-480),(-480,-2160,315)),0,0,55⟩
/-- Rotation entry 2062 in the panel certificates modulo 149. -/
noncomputable def e149x2062 : Entry :=
  ⟨((-1260,1620,-885),(1845,1140,-540),(-60,1035,1980)),0,0,106⟩
/-- Rotation entry 2063 in the panel certificates modulo 149. -/
noncomputable def e149x2063 : Entry :=
  ⟨((-1275,360,1800),(-1800,-675,-1140),(360,-2100,675)),0,0,143⟩
/-- Rotation entry 2064 in the panel certificates modulo 149. -/
noncomputable def e149x2064 : Entry := ⟨((745,2086,-298),(1490,-745,-1490),(1490,-298,1639)),2,6,0⟩
/-- Rotation entry 2065 in the panel certificates modulo 149. -/
noncomputable def e149x2065 : Entry :=
  ⟨((-745,2086,-298),(-1490,-745,-1490),(-1490,-298,1639)),3,6,0⟩
/-- Rotation entry 2066 in the panel certificates modulo 149. -/
noncomputable def e149x2066 : Entry := ⟨((1490,1639,298),(745,-298,-2086),(1490,-1490,745)),4,6,0⟩
/-- Rotation entry 2067 in the panel certificates modulo 149. -/
noncomputable def e149x2067 : Entry :=
  ⟨((1260,1155,-1440),(-1680,1440,-315),(765,1260,1680)),0,0,42⟩
/-- Rotation entry 2068 in the panel certificates modulo 149. -/
noncomputable def e149x2068 : Entry := ⟨((360,-720,2085),(-2205,-60,360),(-60,-2115,-720)),0,0,73⟩
/-- Rotation entry 2069 in the panel certificates modulo 149. -/
noncomputable def e149x2069 : Entry :=
  ⟨((-1140,1035,1620),(-1845,-60,-1260),(-540,-1980,885)),0,0,98⟩
/-- Rotation entry 2070 in the panel certificates modulo 149. -/
noncomputable def e149x2070 : Entry :=
  ⟨((-675,2100,-360),(-1800,-360,1275),(1140,675,1800)),0,0,135⟩
/-- Rotation entry 2071 in the panel certificates modulo 149. -/
noncomputable def e149x2071 : Entry := ⟨((360,2100,675),(1275,360,-1800),(-1800,675,-1140)),0,0,145⟩
/-- Rotation entry 2072 in the panel certificates modulo 149. -/
noncomputable def e149x2072 : Entry := ⟨((1970,935,-490),(910,-2030,-215),(535,10,2170)),1,0,79⟩
/-- Rotation entry 2073 in the panel certificates modulo 149. -/
noncomputable def e149x2073 : Entry := ⟨((850,610,1975),(2050,25,-890),(265,-2150,550)),1,0,100⟩
/-- Rotation entry 2074 in the panel certificates modulo 149. -/
noncomputable def e149x2074 : Entry := ⟨((1970,-490,935),(910,-215,-2030),(535,2170,10)),1,0,124⟩
/-- Rotation entry 2075 in the panel certificates modulo 149. -/
noncomputable def e149x2075 : Entry := ⟨((1015,-830,1810),(1930,910,-665),(-490,1865,1130)),1,0,143⟩
/-- Rotation entry 2076 in the panel certificates modulo 149. -/
noncomputable def e149x2076 : Entry := ⟨((675,2124,-168),(2100,-693,-324),(-360,-60,-2205)),0,5,2⟩
/-- Rotation entry 2077 in the panel certificates modulo 149. -/
noncomputable def e149x2077 : Entry := ⟨((-675,168,2124),(-360,-2205,60),(-2100,324,-693)),0,5,6⟩
/-- Rotation entry 2078 in the panel certificates modulo 149. -/
noncomputable def e149x2078 : Entry :=
  ⟨((1260,396,1803),(1440,1155,-1260),(1155,-1872,-396)),0,5,32⟩
/-- Rotation entry 2079 in the panel certificates modulo 149. -/
noncomputable def e149x2079 : Entry := ⟨((-1260,-885,1620),(-1155,1908,144),(1440,756,1533)),0,5,96⟩
/-- Rotation entry 2080 in the panel certificates modulo 149. -/
noncomputable def e149x2080 : Entry := ⟨((-60,1035,1980),(2115,-612,384),(-720,-1884,963)),0,5,106⟩
/-- Rotation entry 2081 in the panel certificates modulo 149. -/
noncomputable def e149x2081 : Entry := ⟨((675,-168,2124),(2100,-324,-693),(-360,-2205,-60)),0,6,5⟩
/-- Rotation entry 2082 in the panel certificates modulo 149. -/
noncomputable def e149x2082 : Entry := ⟨((2085,-360,-720),(-360,1371,-1728),(720,1728,1221)),0,6,6⟩
/-- Rotation entry 2083 in the panel certificates modulo 149. -/
noncomputable def e149x2083 : Entry := ⟨((-675,2124,168),(-360,60,-2205),(-2100,-693,324)),0,6,8⟩
/-- Rotation entry 2084 in the panel certificates modulo 149. -/
noncomputable def e149x2084 : Entry := ⟨((315,1440,1680),(480,-1701,1368),(-2160,-168,549)),0,6,32⟩
/-- Rotation entry 2085 in the panel certificates modulo 149. -/
noncomputable def e149x2085 : Entry :=
  ⟨((1260,1803,396),(1440,-1260,1155),(1155,-396,-1872)),0,6,34⟩
/-- Rotation entry 2086 in the panel certificates modulo 149. -/
noncomputable def e149x2086 : Entry :=
  ⟨((1260,-1059,1512),(885,-1260,-1620),(1620,1512,-291)),0,6,84⟩
/-- Rotation entry 2087 in the panel certificates modulo 149. -/
noncomputable def e149x2087 : Entry := ⟨((-60,1260,1845),(-2205,264,-252),(360,1827,-1236)),0,6,88⟩
/-- Rotation entry 2088 in the panel certificates modulo 149. -/
noncomputable def e149x2088 : Entry := ⟨((-60,1980,1035),(-720,963,-1884),(2115,384,-612)),0,6,96⟩
/-- Rotation entry 2089 in the panel certificates modulo 149. -/
noncomputable def e149x2089 : Entry :=
  ⟨((-1260,1620,-885),(-1155,144,1908),(1440,1533,756)),0,6,106⟩
/-- Rotation entry 2090 in the panel certificates modulo 149. -/
noncomputable def e149x2090 : Entry :=
  ⟨((-1035,-1140,1620),(1620,-1539,-48),(1140,1152,1539)),0,6,114⟩
/-- Rotation entry 2091 in the panel certificates modulo 149. -/
noncomputable def e149x2091 : Entry := ⟨((1870,-578,-1079),(790,-935,1870),(935,1946,578)),1,5,5⟩
/-- Rotation entry 2092 in the panel certificates modulo 149. -/
noncomputable def e149x2092 : Entry :=
  ⟨((1970,638,-841),(-290,-1385,-1730),(1015,-1634,1138)),1,5,131⟩
/-- Rotation entry 2093 in the panel certificates modulo 149. -/
noncomputable def e149x2093 : Entry := ⟨((-25,566,2162),(1610,-1495,410),(-1550,-1562,391)),1,6,119⟩
/-- Rotation entry 2094 in the panel certificates modulo 149. -/
noncomputable def e149x2094 : Entry := ⟨((470,2183,-94),(-10,-94,-2233),(-2185,470,-10)),1,6,131⟩
/-- Rotation entry 2095 in the panel certificates modulo 149. -/
noncomputable def e149x2095 : Entry :=
  ⟨((1970,-841,638),(-290,-1730,-1385),(1015,1138,-1634)),1,6,138⟩
/-- Rotation entry 2096 in the panel certificates modulo 149. -/
noncomputable def e149x2096 : Entry := ⟨((2100,0,765),(0,-2235,0),(-765,0,2100)),0,0,11⟩
/-- Rotation entry 2097 in the panel certificates modulo 149. -/
noncomputable def e149x2097 : Entry := ⟨((1390,1225,1250),(1750,-950,-1015),(25,-1610,1550)),2,0,2⟩
/-- Rotation entry 2098 in the panel certificates modulo 149. -/
noncomputable def e149x2098 : Entry :=
  ⟨((-1390,1415,1030),(-265,1130,-1910),(1730,1310,535)),2,0,32⟩
/-- Rotation entry 2099 in the panel certificates modulo 149. -/
noncomputable def e149x2099 : Entry := ⟨((850,2050,-265),(1975,-890,-550),(610,25,2150)),2,0,34⟩
/-- Rotation entry 2100 in the panel certificates modulo 149. -/
noncomputable def e149x2100 : Entry := ⟨((2185,430,-190),(-410,2185,230),(230,-190,2215)),2,0,46⟩
/-- Rotation entry 2101 in the panel certificates modulo 149. -/
noncomputable def e149x2101 : Entry := ⟨((410,230,2185),(-2185,-190,430),(230,-2215,190)),2,0,48⟩
/-- Rotation entry 2102 in the panel certificates modulo 149. -/
noncomputable def e149x2102 : Entry :=
  ⟨((-455,1990,-910),(-1690,-910,-1145),(-1390,455,1690)),2,0,69⟩
/-- Rotation entry 2103 in the panel certificates modulo 149. -/
noncomputable def e149x2103 : Entry :=
  ⟨((-535,1910,1030),(1310,1130,-1415),(-1730,265,-1390)),2,0,71⟩
/-- Rotation entry 2104 in the panel certificates modulo 149. -/
noncomputable def e149x2104 : Entry := ⟨((1250,650,1735),(1625,-1390,-650),(890,1625,-1250)),2,0,79⟩
/-- Rotation entry 2105 in the panel certificates modulo 149. -/
noncomputable def e149x2105 : Entry := ⟨((935,1970,490),(2030,-910,-215),(-10,-535,2170)),2,0,88⟩
/-- Rotation entry 2106 in the panel certificates modulo 149. -/
noncomputable def e149x2106 : Entry := ⟨((-1415,10,1730),(1690,-470,1385),(370,2185,290)),2,0,100⟩
/-- Rotation entry 2107 in the panel certificates modulo 149. -/
noncomputable def e149x2107 : Entry := ⟨((-1690,1415,370),(-1385,-1730,290),(470,-10,2185)),2,0,143⟩
/-- Rotation entry 2108 in the panel certificates modulo 149. -/
noncomputable def e149x2108 : Entry :=
  ⟨((315,-144,2208),(-1680,-1467,144),(1440,-1680,-315)),0,5,49⟩
/-- Rotation entry 2109 in the panel certificates modulo 149. -/
noncomputable def e149x2109 : Entry :=
  ⟨((-1260,1680,765),(-1845,-1116,-588),(-60,-963,2016)),0,5,51⟩
/-- Rotation entry 2110 in the panel certificates modulo 149. -/
noncomputable def e149x2110 : Entry := ⟨((720,963,1884),(-2115,384,612),(-60,-1980,1035)),0,5,103⟩
/-- Rotation entry 2111 in the panel certificates modulo 149. -/
noncomputable def e149x2111 : Entry := ⟨((540,1053,-1896),(-1140,1800,675),(1845,804,972)),0,5,131⟩
/-- Rotation entry 2112 in the panel certificates modulo 149. -/
noncomputable def e149x2112 : Entry :=
  ⟨((1735,610,1270),(-230,-1865,1210),(1390,-1070,-1385)),1,0,20⟩
/-- Rotation entry 2113 in the panel certificates modulo 149. -/
noncomputable def e149x2113 : Entry := ⟨((2090,665,-430),(-185,-770,-2090),(-770,1990,-665)),1,0,97⟩
/-- Rotation entry 2114 in the panel certificates modulo 149. -/
noncomputable def e149x2114 : Entry :=
  ⟨((-540,1980,885),(-1845,60,-1260),(-1140,-1035,1620)),0,0,105⟩
/-- Rotation entry 2115 in the panel certificates modulo 149. -/
noncomputable def e149x2115 : Entry := ⟨((1490,1490,-745),(1639,-1490,298),(298,745,2086)),1,3,0⟩
/-- Rotation entry 2116 in the panel certificates modulo 149. -/
noncomputable def e149x2116 : Entry := ⟨((-1490,745,-1490),(-1490,298,1639),(745,2086,298)),1,5,0⟩
/-- Rotation entry 2117 in the panel certificates modulo 149. -/
noncomputable def e149x2117 : Entry := ⟨((1639,1490,298),(1490,-1490,-745),(298,-745,2086)),3,3,0⟩
/-- Rotation entry 2118 in the panel certificates modulo 149. -/
noncomputable def e149x2118 : Entry := ⟨((315,-480,2160),(-2160,-540,195),(-480,2115,540)),0,0,28⟩
/-- Rotation entry 2119 in the panel certificates modulo 149. -/
noncomputable def e149x2119 : Entry :=
  ⟨((1680,765,-1260),(-315,-1680,-1440),(-1440,1260,-1155)),0,0,34⟩
/-- Rotation entry 2120 in the panel certificates modulo 149. -/
noncomputable def e149x2120 : Entry := ⟨((540,195,2160),(-480,-2160,315),(2115,-540,-480)),0,0,55⟩
/-- Rotation entry 2121 in the panel certificates modulo 149. -/
noncomputable def e149x2121 : Entry := ⟨((60,720,-2115),(-2205,360,60),(360,2085,720)),0,0,69⟩
/-- Rotation entry 2122 in the panel certificates modulo 149. -/
noncomputable def e149x2122 : Entry := ⟨((2205,60,360),(-60,-2115,720),(-360,720,2085)),0,0,74⟩
/-- Rotation entry 2123 in the panel certificates modulo 149. -/
noncomputable def e149x2123 : Entry := ⟨((-360,2085,-720),(60,-720,-2115),(2205,360,-60)),0,0,75⟩
/-- Rotation entry 2124 in the panel certificates modulo 149. -/
noncomputable def e149x2124 : Entry := ⟨((2205,360,60),(-60,720,-2115),(-360,2085,720)),0,0,76⟩
/-- Rotation entry 2125 in the panel certificates modulo 149. -/
noncomputable def e149x2125 : Entry := ⟨((-885,1260,1620),(1980,60,1035),(540,1845,-1140)),0,0,84⟩
/-- Rotation entry 2126 in the panel certificates modulo 149. -/
noncomputable def e149x2126 : Entry := ⟨((675,1140,-1800),(2100,-675,360),(360,1800,1275)),0,0,128⟩
/-- Rotation entry 2127 in the panel certificates modulo 149. -/
noncomputable def e149x2127 : Entry :=
  ⟨((-675,1140,-1800),(-2100,-675,360),(-360,1800,1275)),0,0,133⟩
/-- Rotation entry 2128 in the panel certificates modulo 149. -/
noncomputable def e149x2128 : Entry :=
  ⟨((1275,360,1800),(1800,-675,-1140),(-360,-2100,675)),0,0,142⟩
/-- Rotation entry 2129 in the panel certificates modulo 149. -/
noncomputable def e149x2129 : Entry :=
  ⟨((-935,1630,-1210),(-1870,-1210,-185),(-790,935,1870)),2,0,6⟩
/-- Rotation entry 2130 in the panel certificates modulo 149. -/
noncomputable def e149x2130 : Entry := ⟨((1990,910,455),(910,-1145,-1690),(-455,1690,-1390)),2,0,8⟩
/-- Rotation entry 2131 in the panel certificates modulo 149. -/
noncomputable def e149x2131 : Entry :=
  ⟨((-1015,1550,-1250),(-1750,-25,1390),(950,1610,1225)),2,0,18⟩
/-- Rotation entry 2132 in the panel certificates modulo 149. -/
noncomputable def e149x2132 : Entry :=
  ⟨((-1210,1655,-890),(-1490,-1490,-745),(-1145,190,1910)),2,0,20⟩
/-- Rotation entry 2133 in the panel certificates modulo 149. -/
noncomputable def e149x2133 : Entry :=
  ⟨((-1250,1015,1550),(-1390,-1750,25),(-1225,950,-1610)),2,0,21⟩
/-- Rotation entry 2134 in the panel certificates modulo 149. -/
noncomputable def e149x2134 : Entry := ⟨((1390,1030,1415),(265,-1910,1130),(-1730,535,1310)),2,0,23⟩
/-- Rotation entry 2135 in the panel certificates modulo 149. -/
noncomputable def e149x2135 : Entry :=
  ⟨((-1415,1030,-1390),(1310,-535,-1730),(1130,1910,265)),2,0,49⟩
/-- Rotation entry 2136 in the panel certificates modulo 149. -/
noncomputable def e149x2136 : Entry := ⟨((2090,-55,790),(505,1810,-1210),(-610,1310,1705)),2,0,52⟩
/-- Rotation entry 2137 in the panel certificates modulo 149. -/
noncomputable def e149x2137 : Entry := ⟨((-665,1810,1130),(910,-830,1865),(1930,1015,-490)),2,0,58⟩
/-- Rotation entry 2138 in the panel certificates modulo 149. -/
noncomputable def e149x2138 : Entry :=
  ⟨((-1385,1390,1070),(-1270,-1735,610),(1210,-230,1865)),2,0,66⟩
/-- Rotation entry 2139 in the panel certificates modulo 149. -/
noncomputable def e149x2139 : Entry :=
  ⟨((1310,1130,-1415),(1730,-265,1390),(-535,1910,1030)),2,0,71⟩
/-- Rotation entry 2140 in the panel certificates modulo 149. -/
noncomputable def e149x2140 : Entry := ⟨((-935,1870,-790),(1210,-185,-1870),(1630,1210,935)),2,0,73⟩
/-- Rotation entry 2141 in the panel certificates modulo 149. -/
noncomputable def e149x2141 : Entry := ⟨((770,665,1990),(-185,-2090,770),(2090,-430,-665)),2,0,96⟩
/-- Rotation entry 2142 in the panel certificates modulo 149. -/
noncomputable def e149x2142 : Entry :=
  ⟨((1495,1390,-910),(410,-1495,-1610),(-1610,910,-1255)),2,0,97⟩
/-- Rotation entry 2143 in the panel certificates modulo 149. -/
noncomputable def e149x2143 : Entry := ⟨((505,610,2090),(1810,-1310,-55),(1210,1705,-790)),2,0,108⟩
/-- Rotation entry 2144 in the panel certificates modulo 149. -/
noncomputable def e149x2144 : Entry := ⟨((1415,1730,10),(-1690,1385,-470),(370,-290,-2185)),2,0,110⟩
/-- Rotation entry 2145 in the panel certificates modulo 149. -/
noncomputable def e149x2145 : Entry := ⟨((-935,490,1970),(-2030,-215,-910),(10,2170,-535)),2,0,115⟩
/-- Rotation entry 2146 in the panel certificates modulo 149. -/
noncomputable def e149x2146 : Entry :=
  ⟨((790,1705,-1210),(55,-1310,-1810),(-2090,610,-505)),2,0,120⟩
/-- Rotation entry 2147 in the panel certificates modulo 149. -/
noncomputable def e149x2147 : Entry :=
  ⟨((-1250,1735,650),(-1625,-650,-1390),(-890,-1250,1625)),2,0,121⟩
/-- Rotation entry 2148 in the panel certificates modulo 149. -/
noncomputable def e149x2148 : Entry :=
  ⟨((910,1495,-1390),(-1610,-410,-1495),(1255,-1610,-910)),2,0,122⟩
/-- Rotation entry 2149 in the panel certificates modulo 149. -/
noncomputable def e149x2149 : Entry := ⟨((665,770,1990),(430,-2090,665),(2090,185,-770)),2,0,123⟩
/-- Rotation entry 2150 in the panel certificates modulo 149. -/
noncomputable def e149x2150 : Entry := ⟨((455,1690,1390),(-1990,910,-455),(-910,-1145,1690)),4,0,2⟩
/-- Rotation entry 2151 in the panel certificates modulo 149. -/
noncomputable def e149x2151 : Entry := ⟨((455,1390,1690),(-1990,-455,910),(-910,1690,-1145)),4,0,5⟩
/-- Rotation entry 2152 in the panel certificates modulo 149. -/
noncomputable def e149x2152 : Entry := ⟨((25,1550,1610),(1750,-1015,950),(-1390,-1250,1225)),4,0,6⟩
/-- Rotation entry 2153 in the panel certificates modulo 149. -/
noncomputable def e149x2153 : Entry := ⟨((1750,950,-1015),(1390,-1225,1250),(25,1610,1550)),4,0,8⟩
/-- Rotation entry 2154 in the panel certificates modulo 149. -/
noncomputable def e149x2154 : Entry := ⟨((1865,910,-830),(1130,-665,1810),(-490,1930,1015)),4,0,18⟩
/-- Rotation entry 2155 in the panel certificates modulo 149. -/
noncomputable def e149x2155 : Entry := ⟨((1130,1810,-665),(1865,-830,910),(490,-1015,-1930)),4,0,20⟩
/-- Rotation entry 2156 in the panel certificates modulo 149. -/
noncomputable def e149x2156 : Entry :=
  ⟨((1655,1210,-890),(-190,-1145,-1910),(1490,-1490,745)),4,0,21⟩
/-- Rotation entry 2157 in the panel certificates modulo 149. -/
noncomputable def e149x2157 : Entry :=
  ⟨((265,1130,1910),(-1390,-1415,1030),(-1730,1310,-535)),4,0,26⟩
/-- Rotation entry 2158 in the panel certificates modulo 149. -/
noncomputable def e149x2158 : Entry := ⟨((-430,2185,190),(-190,-230,2215),(-2185,-410,-230)),4,0,32⟩
/-- Rotation entry 2159 in the panel certificates modulo 149. -/
noncomputable def e149x2159 : Entry := ⟨((-610,1705,-1310),(505,-1210,-1810),(2090,790,55)),4,0,49⟩
/-- Rotation entry 2160 in the panel certificates modulo 149. -/
noncomputable def e149x2160 : Entry := ⟨((-550,1975,-890),(2150,610,25),(-265,850,2050)),4,0,51⟩
/-- Rotation entry 2161 in the panel certificates modulo 149. -/
noncomputable def e149x2161 : Entry := ⟨((410,2185,-230),(2185,-430,-190),(-230,-190,-2215)),4,0,52⟩
/-- Rotation entry 2162 in the panel certificates modulo 149. -/
noncomputable def e149x2162 : Entry := ⟨((-665,1130,-1810),(1930,-490,-1015),(910,1865,830)),4,0,66⟩
/-- Rotation entry 2163 in the panel certificates modulo 149. -/
noncomputable def e149x2163 : Entry :=
  ⟨((-1310,1130,1415),(-535,-1910,1030),(1730,265,1390)),4,0,73⟩
/-- Rotation entry 2164 in the panel certificates modulo 149. -/
noncomputable def e149x2164 : Entry := ⟨((2090,610,505),(790,-1705,-1210),(-55,-1310,1810)),4,0,79⟩
/-- Rotation entry 2165 in the panel certificates modulo 149. -/
noncomputable def e149x2165 : Entry := ⟨((-1705,790,1210),(1310,55,1810),(610,2090,-505)),4,0,88⟩
/-- Rotation entry 2166 in the panel certificates modulo 149. -/
noncomputable def e149x2166 : Entry := ⟨((1610,1255,910),(410,-1610,1495),(-1495,910,1390)),4,0,96⟩
/-- Rotation entry 2167 in the panel certificates modulo 149. -/
noncomputable def e149x2167 : Entry := ⟨((-185,2090,770),(-2090,-430,665),(-770,665,-1990)),4,0,103⟩
/-- Rotation entry 2168 in the panel certificates modulo 149. -/
noncomputable def e149x2168 : Entry := ⟨((-850,1975,610),(-2050,-890,25),(-265,550,-2150)),4,0,110⟩
/-- Rotation entry 2169 in the panel certificates modulo 149. -/
noncomputable def e149x2169 : Entry := ⟨((1390,650,1625),(-1625,1250,890),(650,1735,-1250)),4,0,115⟩
/-- Rotation entry 2170 in the panel certificates modulo 149. -/
noncomputable def e149x2170 : Entry := ⟨((290,370,2185),(-1385,-1690,470),(-1730,1415,-10)),4,0,122⟩
/-- Rotation entry 2171 in the panel certificates modulo 149. -/
noncomputable def e149x2171 : Entry := ⟨((890,2050,25),(-1975,850,610),(-550,265,-2150)),4,0,123⟩
/-- Rotation entry 2172 in the panel certificates modulo 149. -/
noncomputable def e149x2172 : Entry := ⟨((2085,-360,720),(-792,-1275,1656),(-144,1800,1317)),0,3,5⟩
/-- Rotation entry 2173 in the panel certificates modulo 149. -/
noncomputable def e149x2173 : Entry := ⟨((756,885,-1908),(-1533,1620,144),(1440,1260,1155)),0,3,24⟩
/-- Rotation entry 2174 in the panel certificates modulo 149. -/
noncomputable def e149x2174 : Entry :=
  ⟨((-1155,1440,-1260),(-1872,-1155,396),(-396,1260,1803)),0,3,46⟩
/-- Rotation entry 2175 in the panel certificates modulo 149. -/
noncomputable def e149x2175 : Entry := ⟨((459,2100,-612),(-1788,0,-1341),(1260,-765,-1680)),0,3,48⟩
/-- Rotation entry 2176 in the panel certificates modulo 149. -/
noncomputable def e149x2176 : Entry := ⟨((1440,315,1680),(1701,-480,-1368),(168,2160,-549)),0,3,51⟩
/-- Rotation entry 2177 in the panel certificates modulo 149. -/
noncomputable def e149x2177 : Entry := ⟨((540,2160,-195),(-1653,540,1404),(-1404,195,-1728)),0,3,58⟩
/-- Rotation entry 2178 in the panel certificates modulo 149. -/
noncomputable def e149x2178 : Entry := ⟨((-60,2115,-720),(-1548,480,1539),(1611,540,1452)),0,3,71⟩
/-- Rotation entry 2179 in the panel certificates modulo 149. -/
noncomputable def e149x2179 : Entry := ⟨((-99,1980,1032),(-2232,-60,-99),(60,1035,-1980)),0,3,97⟩
/-- Rotation entry 2180 in the panel certificates modulo 149. -/
noncomputable def e149x2180 : Entry := ⟨((1845,540,1140),(708,-2115,-144),(1044,480,-1917)),0,3,103⟩
/-- Rotation entry 2181 in the panel certificates modulo 149. -/
noncomputable def e149x2181 : Entry :=
  ⟨((-252,2205,-264),(1845,60,-1260),(-1236,-360,-1827)),0,3,108⟩
/-- Rotation entry 2182 in the panel certificates modulo 149. -/
noncomputable def e149x2182 : Entry := ⟨((573,2160,36),(864,-195,-2052),(-1980,540,-885)),0,3,114⟩
/-- Rotation entry 2183 in the panel certificates modulo 149. -/
noncomputable def e149x2183 : Entry := ⟨((-1032,1980,-99),(-99,60,2232),(1980,1035,60)),0,3,119⟩
/-- Rotation entry 2184 in the panel certificates modulo 149. -/
noncomputable def e149x2184 : Entry :=
  ⟨((1620,1035,1140),(1539,-1140,-1152),(48,1620,-1539)),0,3,120⟩
/-- Rotation entry 2185 in the panel certificates modulo 149. -/
noncomputable def e149x2185 : Entry := ⟨((-885,540,1980),(2052,195,864),(36,2160,-573)),0,3,121⟩
/-- Rotation entry 2186 in the panel certificates modulo 149. -/
noncomputable def e149x2186 : Entry :=
  ⟨((-144,2085,792),(-1800,360,-1275),(1317,720,-1656)),0,3,138⟩
/-- Rotation entry 2187 in the panel certificates modulo 149. -/
noncomputable def e149x2187 : Entry :=
  ⟨((-1260,1803,-396),(-1440,-1260,-1155),(1155,396,-1872)),0,5,24⟩
/-- Rotation entry 2188 in the panel certificates modulo 149. -/
noncomputable def e149x2188 : Entry := ⟨((-315,1440,-1680),(-2160,168,549),(480,1701,1368)),0,5,26⟩
/-- Rotation entry 2189 in the panel certificates modulo 149. -/
noncomputable def e149x2189 : Entry := ⟨((1260,1680,765),(1845,-1116,-588),(60,-963,2016)),0,5,46⟩
/-- Rotation entry 2190 in the panel certificates modulo 149. -/
noncomputable def e149x2190 : Entry := ⟨((74,265,2218),(1145,-1910,190),(-1918,-1130,199)),4,3,17⟩
/-- Rotation entry 2191 in the panel certificates modulo 149. -/
noncomputable def e149x2191 : Entry := ⟨((1081,890,1742),(1810,-1210,-505),(742,1655,-1306)),4,3,23⟩
/-- Rotation entry 2192 in the panel certificates modulo 149. -/
noncomputable def e149x2192 : Entry := ⟨((-2085,360,720),(-720,60,-2115),(360,2205,-60)),0,0,6⟩
/-- Rotation entry 2193 in the panel certificates modulo 149. -/
noncomputable def e149x2193 : Entry := ⟨((720,2085,360),(2115,-720,-60),(-60,-360,2205)),0,0,53⟩
/-- Rotation entry 2194 in the panel certificates modulo 149. -/
noncomputable def e149x2194 : Entry := ⟨((720,360,2085),(2115,-60,-720),(-60,2205,-360)),0,0,59⟩
/-- Rotation entry 2195 in the panel certificates modulo 149. -/
noncomputable def e149x2195 : Entry := ⟨((-2205,360,60),(60,720,-2115),(360,2085,720)),0,0,69⟩
/-- Rotation entry 2196 in the panel certificates modulo 149. -/
noncomputable def e149x2196 : Entry :=
  ⟨((-1140,1845,540),(-1035,-60,-1980),(1620,1260,-885)),0,0,90⟩
/-- Rotation entry 2197 in the panel certificates modulo 149. -/
noncomputable def e149x2197 : Entry :=
  ⟨((-540,1140,-1845),(-1980,-1035,-60),(-885,1620,1260)),0,0,119⟩
/-- Rotation entry 2198 in the panel certificates modulo 149. -/
noncomputable def e149x2198 : Entry := ⟨((540,1140,-1845),(1980,-1035,-60),(885,1620,1260)),0,0,126⟩
/-- Rotation entry 2199 in the panel certificates modulo 149. -/
noncomputable def e149x2199 : Entry := ⟨((-675,1140,1800),(2100,675,360),(-360,1800,-1275)),0,0,150⟩
/-- Rotation entry 2200 in the panel certificates modulo 149. -/
noncomputable def e149x2200 : Entry := ⟨((-455,1690,-1390),(1990,910,455),(-910,1145,1690)),2,0,8⟩
/-- Rotation entry 2201 in the panel certificates modulo 149. -/
noncomputable def e149x2201 : Entry :=
  ⟨((-265,1130,-1910),(-1730,-1310,-535),(-1390,1415,1030)),2,0,32⟩
/-- Rotation entry 2202 in the panel certificates modulo 149. -/
noncomputable def e149x2202 : Entry := ⟨((2115,384,612),(-720,963,1884),(-60,1980,-1035)),0,5,110⟩
/-- Rotation entry 2203 in the panel certificates modulo 149. -/
noncomputable def e149x2203 : Entry := ⟨((2086,745,298),(298,-1490,1639),(745,-1490,-1490)),1,2,0⟩
/-- Rotation entry 2204 in the panel certificates modulo 149. -/
noncomputable def e149x2204 : Entry :=
  ⟨((-1639,1490,298),(-1490,-1490,-745),(-298,-745,2086)),2,2,0⟩
/-- Rotation entry 2205 in the panel certificates modulo 149. -/
noncomputable def e149x2205 : Entry := ⟨((-1490,1490,-745),(-1639,-1490,298),(-298,745,2086)),4,2,0⟩
/-- Rotation entry 2206 in the panel certificates modulo 149. -/
noncomputable def e149x2206 : Entry := ⟨((-2085,720,360),(-720,-2115,60),(360,-60,2205)),0,0,8⟩
/-- Rotation entry 2207 in the panel certificates modulo 149. -/
noncomputable def e149x2207 : Entry :=
  ⟨((-1680,1260,-765),(-315,-1440,-1680),(-1440,-1155,1260)),0,0,32⟩
/-- Rotation entry 2208 in the panel certificates modulo 149. -/
noncomputable def e149x2208 : Entry := ⟨((-1800,360,1275),(-1140,675,-1800),(675,2100,360)),0,0,127⟩
/-- Rotation entry 2209 in the panel certificates modulo 149. -/
noncomputable def e149x2209 : Entry :=
  ⟨((-1390,1250,1225),(-1750,-1015,-950),(-25,1550,-1610)),2,0,4⟩
/-- Rotation entry 2210 in the panel certificates modulo 149. -/
noncomputable def e149x2210 : Entry := ⟨((-1865,910,830),(490,1930,-1015),(1130,665,1810)),2,0,16⟩
/-- Rotation entry 2211 in the panel certificates modulo 149. -/
noncomputable def e149x2211 : Entry := ⟨((-410,2185,230),(2185,430,-190),(-230,190,-2215)),2,0,46⟩
/-- Rotation entry 2212 in the panel certificates modulo 149. -/
noncomputable def e149x2212 : Entry := ⟨((-2185,-190,430),(410,230,2185),(-230,2215,-190)),2,0,48⟩
/-- Rotation entry 2213 in the panel certificates modulo 149. -/
noncomputable def e149x2213 : Entry := ⟨((1390,1250,1225),(1750,-1015,-950),(25,1550,-1610)),3,0,5⟩
/-- Rotation entry 2214 in the panel certificates modulo 149. -/
noncomputable def e149x2214 : Entry :=
  ⟨((-1390,1225,1250),(-1750,-950,-1015),(-25,-1610,1550)),3,0,7⟩
/-- Rotation entry 2215 in the panel certificates modulo 149. -/
noncomputable def e149x2215 : Entry := ⟨((1015,1550,-1250),(1750,-25,1390),(-950,1610,1225)),3,0,15⟩
/-- Rotation entry 2216 in the panel certificates modulo 149. -/
noncomputable def e149x2216 : Entry := ⟨((-850,2050,-265),(-1975,-890,-550),(-610,25,2150)),3,0,23⟩
/-- Rotation entry 2217 in the panel certificates modulo 149. -/
noncomputable def e149x2217 : Entry :=
  ⟨((-1390,1030,1415),(-265,-1910,1130),(1730,535,1310)),3,0,34⟩
/-- Rotation entry 2218 in the panel certificates modulo 149. -/
noncomputable def e149x2218 : Entry :=
  ⟨((1415,1030,-1390),(-1310,-535,-1730),(-1130,1910,265)),3,0,48⟩
/-- Rotation entry 2219 in the panel certificates modulo 149. -/
noncomputable def e149x2219 : Entry := ⟨((2185,-190,430),(-410,230,2185),(230,2215,-190)),3,0,49⟩
/-- Rotation entry 2220 in the panel certificates modulo 149. -/
noncomputable def e149x2220 : Entry := ⟨((410,2185,230),(-2185,430,-190),(230,190,-2215)),3,0,51⟩
/-- Rotation entry 2221 in the panel certificates modulo 149. -/
noncomputable def e149x2221 : Entry := ⟨((-1910,1145,190),(-745,-1490,1490),(890,1210,1655)),3,0,66⟩
/-- Rotation entry 2222 in the panel certificates modulo 149. -/
noncomputable def e149x2222 : Entry :=
  ⟨((-1310,1130,-1415),(-1730,-265,1390),(535,1910,1030)),3,0,74⟩
/-- Rotation entry 2223 in the panel certificates modulo 149. -/
noncomputable def e149x2223 : Entry := ⟨((-265,550,2150),(850,-1975,610),(2050,890,25)),3,0,96⟩
/-- Rotation entry 2224 in the panel certificates modulo 149. -/
noncomputable def e149x2224 : Entry := ⟨((1415,10,1730),(-1690,-470,1385),(-370,2185,290)),3,0,97⟩
/-- Rotation entry 2225 in the panel certificates modulo 149. -/
noncomputable def e149x2225 : Entry :=
  ⟨((-1495,1390,-910),(-410,-1495,-1610),(1610,910,-1255)),3,0,100⟩
/-- Rotation entry 2226 in the panel certificates modulo 149. -/
noncomputable def e149x2226 : Entry := ⟨((935,490,1970),(2030,-215,-910),(-10,2170,-535)),3,0,114⟩
/-- Rotation entry 2227 in the panel certificates modulo 149. -/
noncomputable def e149x2227 : Entry := ⟨((-665,770,1990),(-430,-2090,665),(-2090,185,-770)),3,0,122⟩
/-- Rotation entry 2228 in the panel certificates modulo 149. -/
noncomputable def e149x2228 : Entry :=
  ⟨((1250,1735,650),(1625,-650,-1390),(890,-1250,1625)),3,0,124⟩
/-- Rotation entry 2229 in the panel certificates modulo 149. -/
noncomputable def e149x2229 : Entry := ⟨((935,1210,1630),(-1870,-185,1210),(790,-1870,935)),4,0,7⟩
/-- Rotation entry 2230 in the panel certificates modulo 149. -/
noncomputable def e149x2230 : Entry := ⟨((230,1210,-1865),(-1735,1270,610),(1390,1385,1070)),4,0,15⟩
/-- Rotation entry 2231 in the panel certificates modulo 149. -/
noncomputable def e149x2231 : Entry :=
  ⟨((-950,1610,-1225),(1750,-25,-1390),(1015,1550,1250)),4,0,16⟩
/-- Rotation entry 2232 in the panel certificates modulo 149. -/
noncomputable def e149x2232 : Entry :=
  ⟨((265,1910,1130),(1390,-1030,1415),(-1730,-535,1310)),4,0,33⟩
/-- Rotation entry 2233 in the panel certificates modulo 149. -/
noncomputable def e149x2233 : Entry := ⟨((-505,1810,1210),(2090,55,790),(-610,-1310,1705)),4,0,46⟩
/-- Rotation entry 2234 in the panel certificates modulo 149. -/
noncomputable def e149x2234 : Entry := ⟨((-265,2050,850),(2150,25,610),(-550,-890,1975)),4,0,48⟩
/-- Rotation entry 2235 in the panel certificates modulo 149. -/
noncomputable def e149x2235 : Entry := ⟨((-505,1210,1810),(2090,790,55),(-610,1705,-1310)),4,0,49⟩
/-- Rotation entry 2236 in the panel certificates modulo 149. -/
noncomputable def e149x2236 : Entry := ⟨((-265,850,2050),(2150,610,25),(-550,1975,-890)),4,0,51⟩
/-- Rotation entry 2237 in the panel certificates modulo 149. -/
noncomputable def e149x2237 : Entry := ⟨((1015,950,-1750),(-1550,1610,-25),(1250,1225,1390)),4,0,74⟩
/-- Rotation entry 2238 in the panel certificates modulo 149. -/
noncomputable def e149x2238 : Entry := ⟨((-2090,665,-430),(185,-770,-2090),(770,1990,-665)),4,0,100⟩
/-- Rotation entry 2239 in the panel certificates modulo 149. -/
noncomputable def e149x2239 : Entry := ⟨((2090,505,610),(-790,1210,1705),(-55,1810,-1310)),4,0,124⟩
/-- Rotation entry 2240 in the panel certificates modulo 149. -/
noncomputable def e149x2240 : Entry := ⟨((360,60,2205),(1827,-1260,-264),(1236,1845,-252)),0,2,2⟩
/-- Rotation entry 2241 in the panel certificates modulo 149. -/
noncomputable def e149x2241 : Entry := ⟨((-864,1980,573),(195,-540,2160),(-2052,-885,-36)),0,2,17⟩
/-- Rotation entry 2242 in the panel certificates modulo 149. -/
noncomputable def e149x2242 : Entry :=
  ⟨((1533,1620,144),(-756,885,-1908),(1440,-1260,-1155)),0,2,33⟩
/-- Rotation entry 2243 in the panel certificates modulo 149. -/
noncomputable def e149x2243 : Entry := ⟨((-1440,315,1680),(1701,480,1368),(-168,2160,-549)),0,2,46⟩
/-- Rotation entry 2244 in the panel certificates modulo 149. -/
noncomputable def e149x2244 : Entry := ⟨((2205,-60,-360),(264,-1260,1827),(252,1845,1236)),0,2,71⟩
/-- Rotation entry 2245 in the panel certificates modulo 149. -/
noncomputable def e149x2245 : Entry :=
  ⟨((-1845,540,1140),(-708,-2115,-144),(-1044,480,-1917)),0,2,110⟩
/-- Rotation entry 2246 in the panel certificates modulo 149. -/
noncomputable def e149x2246 : Entry := ⟨((-573,2160,36),(-864,-195,-2052),(1980,540,-885)),0,2,115⟩
/-- Rotation entry 2247 in the panel certificates modulo 149. -/
noncomputable def e149x2247 : Entry :=
  ⟨((756,1440,1533),(1908,-1155,144),(-885,-1260,1620)),0,2,123⟩
/-- Rotation entry 2248 in the panel certificates modulo 149. -/
noncomputable def e149x2248 : Entry := ⟨((963,1980,-384),(1884,-1035,-612),(-720,-60,-2115)),0,3,4⟩
/-- Rotation entry 2249 in the panel certificates modulo 149. -/
noncomputable def e149x2249 : Entry := ⟨((-360,60,2205),(-1827,-1260,-264),(-1236,1845,-252)),0,3,7⟩
/-- Rotation entry 2250 in the panel certificates modulo 149. -/
noncomputable def e149x2250 : Entry := ⟨((540,2115,480),(1452,-720,1539),(1611,-60,-1548)),0,3,17⟩
/-- Rotation entry 2251 in the panel certificates modulo 149. -/
noncomputable def e149x2251 : Entry :=
  ⟨((-1533,1620,144),(756,885,-1908),(-1440,-1260,-1155)),0,3,24⟩
/-- Rotation entry 2252 in the panel certificates modulo 149. -/
noncomputable def e149x2252 : Entry :=
  ⟨((-756,885,1908),(1440,-1260,1155),(-1533,-1620,144)),0,3,34⟩
/-- Rotation entry 2253 in the panel certificates modulo 149. -/
noncomputable def e149x2253 : Entry := ⟨((264,1260,-1827),(252,-1845,-1236),(2205,60,360)),0,3,74⟩
/-- Rotation entry 2254 in the panel certificates modulo 149. -/
noncomputable def e149x2254 : Entry := ⟨((1980,-60,1035),(-963,720,1884),(384,2115,-612)),0,3,123⟩
/-- Rotation entry 2255 in the panel certificates modulo 149. -/
noncomputable def e149x2255 : Entry := ⟨((2201,-70,382),(-370,290,2185),(118,2215,-274)),2,3,110⟩
/-- Rotation entry 2256 in the panel certificates modulo 149. -/
noncomputable def e149x2256 : Entry := ⟨((-1030,535,1910),(-263,-2170,466),(1966,-10,1063)),3,2,4⟩
/-- Rotation entry 2257 in the panel certificates modulo 149. -/
noncomputable def e149x2257 : Entry := ⟨((-2201,-70,382),(370,290,2185),(-118,2215,-274)),3,2,103⟩
/-- Rotation entry 2258 in the panel certificates modulo 149. -/
noncomputable def e149x2258 : Entry := ⟨((720,1728,-1221),(360,-1371,-1728),(-2085,360,-720)),0,5,5⟩
/-- Rotation entry 2259 in the panel certificates modulo 149. -/
noncomputable def e149x2259 : Entry := ⟨((1440,1155,-1260),(1260,396,1803),(-1155,1872,396)),0,5,32⟩
/-- Rotation entry 2260 in the panel certificates modulo 149. -/
noncomputable def e149x2260 : Entry :=
  ⟨((-1390,-265,1730),(-1415,-1130,-1310),(-1030,1910,-535)),1,0,8⟩
/-- Rotation entry 2261 in the panel certificates modulo 149. -/
noncomputable def e149x2261 : Entry :=
  ⟨((-1490,298,1639),(-745,-2086,-298),(-1490,745,-1490)),1,5,0⟩
/-- Rotation entry 2262 in the panel certificates modulo 149. -/
noncomputable def e149x2262 : Entry := ⟨((2205,-252,264),(360,1236,-1827),(60,1845,1260)),0,5,115⟩
/-- Rotation entry 2263 in the panel certificates modulo 149. -/
noncomputable def e149x2263 : Entry := ⟨((-1865,910,-830),(-1130,-665,1810),(490,1930,1015)),1,0,15⟩
/-- Rotation entry 2264 in the panel certificates modulo 149. -/
noncomputable def e149x2264 : Entry :=
  ⟨((950,1610,-1225),(-1750,-25,-1390),(-1015,1550,1250)),1,0,17⟩
/-- Rotation entry 2265 in the panel certificates modulo 149. -/
noncomputable def e149x2265 : Entry := ⟨((850,265,2050),(-1975,-550,890),(-610,2150,-25)),1,0,26⟩
/-- Rotation entry 2266 in the panel certificates modulo 149. -/
noncomputable def e149x2266 : Entry := ⟨((-1310,610,1705),(1810,505,1210),(-55,2090,-790)),1,0,32⟩
/-- Rotation entry 2267 in the panel certificates modulo 149. -/
noncomputable def e149x2267 : Entry := ⟨((-290,370,2185),(1385,-1690,470),(1730,1415,-10)),1,0,123⟩
/-- Rotation entry 2268 in the panel certificates modulo 149. -/
noncomputable def e149x2268 : Entry :=
  ⟨((1655,1490,190),(890,-745,-1910),(-1210,1490,-1145)),2,0,10⟩
/-- Rotation entry 2269 in the panel certificates modulo 149. -/
noncomputable def e149x2269 : Entry :=
  ⟨((-455,1990,-910),(-1690,-910,-1145),(1390,-455,-1690)),2,0,69⟩
/-- Rotation entry 2270 in the panel certificates modulo 149. -/
noncomputable def e149x2270 : Entry := ⟨((360,1728,-1371),(-720,-1221,-1728),(-2085,720,360)),0,5,8⟩
/-- Rotation entry 2271 in the panel certificates modulo 149. -/
noncomputable def e149x2271 : Entry := ⟨((1680,1341,-612),(-765,0,-2100),(1260,-1788,-459)),0,5,10⟩
/-- Rotation entry 2272 in the panel certificates modulo 149. -/
noncomputable def e149x2272 : Entry := ⟨((-315,1680,1440),(-480,1368,-1701),(2160,549,-168)),0,5,23⟩
/-- Rotation entry 2273 in the panel certificates modulo 149. -/
noncomputable def e149x2273 : Entry :=
  ⟨((-1155,1908,144),(-1260,-885,1620),(-1440,-756,-1533)),0,5,96⟩
/-- Rotation entry 2274 in the panel certificates modulo 149. -/
noncomputable def e149x2274 : Entry :=
  ⟨((-60,1980,-1035),(-2115,-384,-612),(-720,963,1884)),0,5,110⟩
/-- Rotation entry 2275 in the panel certificates modulo 149. -/
noncomputable def e149x2275 : Entry := ⟨((-1260,1845,60),(765,588,-2016),(1680,1116,963)),0,5,124⟩
/-- Rotation entry 2276 in the panel certificates modulo 149. -/
noncomputable def e149x2276 : Entry := ⟨((-2100,0,765),(0,-2235,0),(765,0,2100)),0,0,10⟩
/-- Rotation entry 2277 in the panel certificates modulo 149. -/
noncomputable def e149x2277 : Entry := ⟨((-2160,480,315),(-540,-2115,-480),(-195,540,-2160)),0,0,17⟩
/-- Rotation entry 2278 in the panel certificates modulo 149. -/
noncomputable def e149x2278 : Entry := ⟨((-2160,-195,-540),(-480,-540,2115),(-315,2160,480)),0,0,21⟩
/-- Rotation entry 2279 in the panel certificates modulo 149. -/
noncomputable def e149x2279 : Entry :=
  ⟨((-1440,1260,1155),(315,1680,-1440),(-1680,-765,-1260)),0,0,33⟩
/-- Rotation entry 2280 in the panel certificates modulo 149. -/
noncomputable def e149x2280 : Entry := ⟨((480,-540,2115),(2160,-195,-540),(315,2160,480)),0,0,36⟩
/-- Rotation entry 2281 in the panel certificates modulo 149. -/
noncomputable def e149x2281 : Entry :=
  ⟨((-1260,1155,-1440),(1680,1440,-315),(-765,1260,1680)),0,0,39⟩
/-- Rotation entry 2282 in the panel certificates modulo 149. -/
noncomputable def e149x2282 : Entry := ⟨((-2115,-720,-60),(-60,360,-2205),(-720,2085,360)),0,0,68⟩
/-- Rotation entry 2283 in the panel certificates modulo 149. -/
noncomputable def e149x2283 : Entry := ⟨((-2205,60,360),(60,-2115,720),(360,720,2085)),0,0,71⟩
/-- Rotation entry 2284 in the panel certificates modulo 149. -/
noncomputable def e149x2284 : Entry :=
  ⟨((-1620,1035,-1140),(-885,-1980,-540),(-1260,60,1845)),0,0,79⟩
/-- Rotation entry 2285 in the panel certificates modulo 149. -/
noncomputable def e149x2285 : Entry := ⟨((-1140,1035,1620),(1845,60,1260),(-540,-1980,885)),0,0,98⟩
/-- Rotation entry 2286 in the panel certificates modulo 149. -/
noncomputable def e149x2286 : Entry := ⟨((-885,1620,1260),(1980,1035,60),(540,-1140,1845)),0,0,119⟩
/-- Rotation entry 2287 in the panel certificates modulo 149. -/
noncomputable def e149x2287 : Entry :=
  ⟨((-885,-1260,1620),(1980,-60,1035),(-540,1845,1140)),0,0,123⟩
/-- Rotation entry 2288 in the panel certificates modulo 149. -/
noncomputable def e149x2288 : Entry :=
  ⟨((-1620,-1140,1035),(-885,-540,-1980),(-1260,1845,60)),0,0,124⟩
/-- Rotation entry 2289 in the panel certificates modulo 149. -/
noncomputable def e149x2289 : Entry := ⟨((-2100,360,675),(-360,1275,-1800),(675,1800,1140)),0,0,129⟩
/-- Rotation entry 2290 in the panel certificates modulo 149. -/
noncomputable def e149x2290 : Entry := ⟨((-675,1800,1140),(2100,360,675),(-360,-1275,1800)),0,0,132⟩
/-- Rotation entry 2291 in the panel certificates modulo 149. -/
noncomputable def e149x2291 : Entry :=
  ⟨((-1275,360,-1800),(-1800,-675,1140),(-360,2100,675)),0,0,140⟩
/-- Rotation entry 2292 in the panel certificates modulo 149. -/
noncomputable def e149x2292 : Entry := ⟨((-2100,675,360),(-360,-1800,1275),(675,1140,1800)),0,0,147⟩
/-- Rotation entry 2293 in the panel certificates modulo 149. -/
noncomputable def e149x2293 : Entry := ⟨((455,1690,-1390),(-1990,910,455),(910,1145,1690)),3,0,1⟩
/-- Rotation entry 2294 in the panel certificates modulo 149. -/
noncomputable def e149x2294 : Entry := ⟨((935,1630,-1210),(1870,-1210,-185),(790,935,1870)),3,0,3⟩
/-- Rotation entry 2295 in the panel certificates modulo 149. -/
noncomputable def e149x2295 : Entry :=
  ⟨((-1655,1490,190),(-890,-745,-1910),(1210,1490,-1145)),3,0,11⟩
/-- Rotation entry 2296 in the panel certificates modulo 149. -/
noncomputable def e149x2296 : Entry := ⟨((1390,1415,1030),(265,1130,-1910),(-1730,1310,535)),3,0,25⟩
/-- Rotation entry 2297 in the panel certificates modulo 149. -/
noncomputable def e149x2297 : Entry := ⟨((-410,230,2185),(2185,-190,430),(-230,-2215,190)),3,0,49⟩
/-- Rotation entry 2298 in the panel certificates modulo 149. -/
noncomputable def e149x2298 : Entry :=
  ⟨((935,1870,-790),(-1210,-185,-1870),(-1630,1210,935)),3,0,72⟩
/-- Rotation entry 2299 in the panel certificates modulo 149. -/
noncomputable def e149x2299 : Entry :=
  ⟨((535,1910,1030),(-1310,1130,-1415),(1730,265,-1390)),3,0,74⟩
/-- Rotation entry 2300 in the panel certificates modulo 149. -/
noncomputable def e149x2300 : Entry :=
  ⟨((455,1990,-910),(1690,-910,-1145),(-1390,-455,-1690)),3,0,76⟩
/-- Rotation entry 2301 in the panel certificates modulo 149. -/
noncomputable def e149x2301 : Entry := ⟨((-935,1970,490),(-2030,-910,-215),(10,-535,2170)),3,0,93⟩
/-- Rotation entry 2302 in the panel certificates modulo 149. -/
noncomputable def e149x2302 : Entry := ⟨((-770,665,1990),(185,-2090,770),(-2090,-430,-665)),3,0,101⟩
/-- Rotation entry 2303 in the panel certificates modulo 149. -/
noncomputable def e149x2303 : Entry :=
  ⟨((-1415,1730,10),(1690,1385,-470),(-370,-290,-2185)),3,0,103⟩
/-- Rotation entry 2304 in the panel certificates modulo 149. -/
noncomputable def e149x2304 : Entry :=
  ⟨((1390,1730,-265),(1415,-1310,-1130),(1030,-535,1910)),4,0,3⟩
/-- Rotation entry 2305 in the panel certificates modulo 149. -/
noncomputable def e149x2305 : Entry := ⟨((935,1210,1630),(-1870,-185,1210),(-790,1870,-935)),4,0,7⟩
/-- Rotation entry 2306 in the panel certificates modulo 149. -/
noncomputable def e149x2306 : Entry :=
  ⟨((-1735,610,1270),(230,-1865,1210),(-1390,-1070,-1385)),4,0,13⟩
/-- Rotation entry 2307 in the panel certificates modulo 149. -/
noncomputable def e149x2307 : Entry :=
  ⟨((-1735,1270,610),(230,1210,-1865),(-1390,-1385,-1070)),4,0,15⟩
/-- Rotation entry 2308 in the panel certificates modulo 149. -/
noncomputable def e149x2308 : Entry := ⟨((1310,610,1705),(-1810,505,1210),(55,2090,-790)),4,0,25⟩
/-- Rotation entry 2309 in the panel certificates modulo 149. -/
noncomputable def e149x2309 : Entry := ⟨((-850,265,2050),(1975,-550,890),(610,2150,-25)),4,0,31⟩
/-- Rotation entry 2310 in the panel certificates modulo 149. -/
noncomputable def e149x2310 : Entry := ⟨((455,910,1990),(1390,-1690,455),(-1690,-1145,910)),4,0,72⟩
/-- Rotation entry 2311 in the panel certificates modulo 149. -/
noncomputable def e149x2311 : Entry :=
  ⟨((-1550,1610,-25),(1015,950,-1750),(-1250,-1225,-1390)),4,0,74⟩
/-- Rotation entry 2312 in the panel certificates modulo 149. -/
noncomputable def e149x2312 : Entry :=
  ⟨((-1550,-25,1610),(1015,-1750,950),(-1250,-1390,-1225)),4,0,76⟩
/-- Rotation entry 2313 in the panel certificates modulo 149. -/
noncomputable def e149x2313 : Entry := ⟨((-1970,935,-490),(-910,-2030,-215),(-535,10,2170)),4,0,86⟩
/-- Rotation entry 2314 in the panel certificates modulo 149. -/
noncomputable def e149x2314 : Entry := ⟨((-850,610,1975),(-2050,25,-890),(-265,-2150,550)),4,0,97⟩
/-- Rotation entry 2315 in the panel certificates modulo 149. -/
noncomputable def e149x2315 : Entry := ⟨((-1970,-490,935),(-910,-215,-2030),(-535,2170,10)),4,0,121⟩
/-- Rotation entry 2316 in the panel certificates modulo 149. -/
noncomputable def e149x2316 : Entry := ⟨((-360,1728,-1371),(720,-1221,-1728),(2085,720,360)),0,5,1⟩
/-- Rotation entry 2317 in the panel certificates modulo 149. -/
noncomputable def e149x2317 : Entry :=
  ⟨((-720,1728,-1221),(-360,-1371,-1728),(2085,360,-720)),0,5,4⟩
/-- Rotation entry 2318 in the panel certificates modulo 149. -/
noncomputable def e149x2318 : Entry := ⟨((-1680,1341,-612),(765,0,-2100),(-1260,-1788,-459)),0,5,11⟩
/-- Rotation entry 2319 in the panel certificates modulo 149. -/
noncomputable def e149x2319 : Entry := ⟨((315,1440,-1680),(2160,168,549),(-480,1701,1368)),0,5,31⟩
/-- Rotation entry 2320 in the panel certificates modulo 149. -/
noncomputable def e149x2320 : Entry :=
  ⟨((-315,-144,2208),(1680,-1467,144),(-1440,-1680,-315)),0,5,48⟩
/-- Rotation entry 2321 in the panel certificates modulo 149. -/
noncomputable def e149x2321 : Entry :=
  ⟨((1035,1620,-1140),(-1620,-48,-1539),(-1140,1539,1152)),0,5,93⟩
/-- Rotation entry 2322 in the panel certificates modulo 149. -/
noncomputable def e149x2322 : Entry :=
  ⟨((1155,1908,144),(1260,-885,1620),(1440,-756,-1533)),0,5,101⟩
/-- Rotation entry 2323 in the panel certificates modulo 149. -/
noncomputable def e149x2323 : Entry := ⟨((60,1980,-1035),(2115,-384,-612),(720,963,1884)),0,5,103⟩
/-- Rotation entry 2324 in the panel certificates modulo 149. -/
noncomputable def e149x2324 : Entry := ⟨((-720,963,1884),(2115,384,612),(60,-1980,1035)),0,5,110⟩
/-- Rotation entry 2325 in the panel certificates modulo 149. -/
noncomputable def e149x2325 : Entry :=
  ⟨((-2205,-252,264),(-360,1236,-1827),(-60,1845,1260)),0,5,114⟩
/-- Rotation entry 2326 in the panel certificates modulo 149. -/
noncomputable def e149x2326 : Entry := ⟨((60,1845,1260),(2205,-252,264),(-360,-1236,1827)),0,5,115⟩
/-- Rotation entry 2327 in the panel certificates modulo 149. -/
noncomputable def e149x2327 : Entry := ⟨((1260,1845,60),(-765,588,-2016),(-1680,1116,963)),0,5,121⟩
/-- Rotation entry 2328 in the panel certificates modulo 149. -/
noncomputable def e149x2328 : Entry :=
  ⟨((-1260,1512,-1059),(-885,-1620,-1260),(-1620,-291,1512)),0,5,126⟩
/-- Rotation entry 2329 in the panel certificates modulo 149. -/
noncomputable def e149x2329 : Entry :=
  ⟨((1035,1548,-1236),(1140,675,1800),(-1620,1464,477)),0,5,135⟩
/-- Rotation entry 2330 in the panel certificates modulo 149. -/
noncomputable def e149x2330 : Entry := ⟨((25,2162,566),(-1610,410,-1495),(1550,391,-1562)),4,5,81⟩
/-- Rotation entry 2331 in the panel certificates modulo 149. -/
noncomputable def e149x2331 : Entry :=
  ⟨((-1680,-765,1260),(-315,-1680,-1440),(-1440,1260,-1155)),0,0,34⟩
/-- Rotation entry 2332 in the panel certificates modulo 149. -/
noncomputable def e149x2332 : Entry := ⟨((-360,-720,2085),(60,-2115,-720),(2205,-60,360)),0,0,72⟩
/-- Rotation entry 2333 in the panel certificates modulo 149. -/
noncomputable def e149x2333 : Entry := ⟨((-1140,1620,1035),(1845,1260,60),(-540,885,-1980)),0,0,104⟩
/-- Rotation entry 2334 in the panel certificates modulo 149. -/
noncomputable def e149x2334 : Entry :=
  ⟨((-1980,-60,1035),(885,-1260,1620),(-540,-1845,-1140)),0,0,122⟩
/-- Rotation entry 2335 in the panel certificates modulo 149. -/
noncomputable def e149x2335 : Entry :=
  ⟨((1390,-265,1730),(1415,-1130,-1310),(1030,1910,-535)),4,0,1⟩
/-- Rotation entry 2336 in the panel certificates modulo 149. -/
noncomputable def e149x2336 : Entry := ⟨((-2090,-430,665),(185,-2090,-770),(770,-665,1990)),4,0,103⟩
/-- Rotation entry 2337 in the panel certificates modulo 149. -/
noncomputable def e149x2337 : Entry :=
  ⟨((-1440,1155,-1260),(-1260,396,1803),(1155,1872,396)),0,5,25⟩
/-- Rotation entry 2338 in the panel certificates modulo 149. -/
noncomputable def e149x2338 : Entry := ⟨((2115,708,144),(540,-1845,1140),(-480,1044,1917)),0,5,81⟩
/-- Rotation entry 2339 in the panel certificates modulo 149. -/
noncomputable def e149x2339 : Entry :=
  ⟨((-1620,1140,-1035),(-1260,-1845,-60),(885,-540,-1980)),0,0,121⟩
/-- Rotation entry 2340 in the panel certificates modulo 149. -/
noncomputable def e149x2340 : Entry := ⟨((-2085,-720,-360),(360,-1728,1371),(-720,1221,1728)),0,5,1⟩
/-- Rotation entry 2341 in the panel certificates modulo 149. -/
noncomputable def e149x2341 : Entry :=
  ⟨((-720,1728,-1221),(2085,360,-720),(-360,-1371,-1728)),0,5,4⟩
/-- Rotation entry 2342 in the panel certificates modulo 149. -/
noncomputable def e149x2342 : Entry := ⟨((-675,2124,-168),(-2100,-693,-324),(360,-60,-2205)),0,5,7⟩
/-- Rotation entry 2343 in the panel certificates modulo 149. -/
noncomputable def e149x2343 : Entry :=
  ⟨((-2086,745,298),(-298,-1490,1639),(-745,-1490,-1490)),4,3,0⟩
/-- Rotation entry 2344 in the panel certificates modulo 149. -/
noncomputable def e149x2344 : Entry := ⟨((-540,195,2160),(480,-2160,315),(-2115,-540,-480)),0,0,66⟩
/-- Rotation entry 2345 in the panel certificates modulo 149. -/
noncomputable def e149x2345 : Entry := ⟨((1800,360,1275),(1140,675,-1800),(-675,2100,360)),0,0,134⟩
/-- Rotation entry 2346 in the panel certificates modulo 149. -/
noncomputable def e149x2346 : Entry := ⟨((-935,1210,1630),(1870,-185,1210),(-790,-1870,935)),1,0,2⟩
/-- Rotation entry 2347 in the panel certificates modulo 149. -/
noncomputable def e149x2347 : Entry := ⟨((-455,1390,1690),(1990,-455,910),(910,1690,-1145)),1,0,4⟩
/-- Rotation entry 2348 in the panel certificates modulo 149. -/
noncomputable def e149x2348 : Entry := ⟨((-455,1690,1390),(1990,910,-455),(910,-1145,1690)),1,0,7⟩
/-- Rotation entry 2349 in the panel certificates modulo 149. -/
noncomputable def e149x2349 : Entry :=
  ⟨((-230,1210,-1865),(1735,1270,610),(-1390,1385,1070)),1,0,18⟩
/-- Rotation entry 2350 in the panel certificates modulo 149. -/
noncomputable def e149x2350 : Entry :=
  ⟨((-265,1910,1130),(-1390,-1030,1415),(1730,-535,1310)),1,0,24⟩
/-- Rotation entry 2351 in the panel certificates modulo 149. -/
noncomputable def e149x2351 : Entry :=
  ⟨((665,1130,-1810),(-1930,-490,-1015),(-910,1865,830)),1,0,55⟩
/-- Rotation entry 2352 in the panel certificates modulo 149. -/
noncomputable def e149x2352 : Entry :=
  ⟨((-1015,950,-1750),(1550,1610,-25),(-1250,1225,1390)),1,0,71⟩
/-- Rotation entry 2353 in the panel certificates modulo 149. -/
noncomputable def e149x2353 : Entry := ⟨((-2090,610,505),(-790,-1705,-1210),(55,-1310,1810)),1,0,86⟩
/-- Rotation entry 2354 in the panel certificates modulo 149. -/
noncomputable def e149x2354 : Entry := ⟨((2090,665,-430),(185,770,2090),(-770,1990,-665)),1,0,97⟩
/-- Rotation entry 2355 in the panel certificates modulo 149. -/
noncomputable def e149x2355 : Entry :=
  ⟨((-1610,1255,910),(-410,-1610,1495),(1495,910,1390)),1,0,101⟩
/-- Rotation entry 2356 in the panel certificates modulo 149. -/
noncomputable def e149x2356 : Entry := ⟨((185,2090,770),(2090,-430,665),(770,665,-1990)),1,0,110⟩
/-- Rotation entry 2357 in the panel certificates modulo 149. -/
noncomputable def e149x2357 : Entry :=
  ⟨((-1390,650,1625),(1625,1250,890),(-650,1735,-1250)),1,0,114⟩
/-- Rotation entry 2358 in the panel certificates modulo 149. -/
noncomputable def e149x2358 : Entry := ⟨((-2090,505,610),(790,1210,1705),(55,1810,-1310)),1,0,121⟩
/-- Rotation entry 2359 in the panel certificates modulo 149. -/
noncomputable def e149x2359 : Entry := ⟨((1910,1145,190),(-745,1490,-1490),(-890,1210,1655)),2,0,55⟩
/-- Rotation entry 2360 in the panel certificates modulo 149. -/
noncomputable def e149x2360 : Entry := ⟨((265,550,2150),(-850,-1975,610),(-2050,890,25)),2,0,101⟩
/-- Rotation entry 2361 in the panel certificates modulo 149. -/
noncomputable def e149x2361 : Entry := ⟨((1865,910,830),(-490,1930,-1015),(-1130,665,1810)),3,0,17⟩
/-- Rotation entry 2362 in the panel certificates modulo 149. -/
noncomputable def e149x2362 : Entry :=
  ⟨((1385,1390,1070),(1270,-1735,610),(-1210,-230,1865)),3,0,55⟩
/-- Rotation entry 2363 in the panel certificates modulo 149. -/
noncomputable def e149x2363 : Entry :=
  ⟨((-910,1495,-1390),(1610,-410,-1495),(-1255,-1610,-910)),3,0,123⟩
/-- Rotation entry 2364 in the panel certificates modulo 149. -/
noncomputable def e149x2364 : Entry := ⟨((-2085,-360,720),(792,-1275,1656),(144,1800,1317)),0,2,4⟩
/-- Rotation entry 2365 in the panel certificates modulo 149. -/
noncomputable def e149x2365 : Entry := ⟨((-963,1980,-384),(-1884,-1035,-612),(720,-60,-2115)),0,2,5⟩
/-- Rotation entry 2366 in the panel certificates modulo 149. -/
noncomputable def e149x2366 : Entry :=
  ⟨((-540,2115,480),(-1452,-720,1539),(-1611,-60,-1548)),0,2,16⟩
/-- Rotation entry 2367 in the panel certificates modulo 149. -/
noncomputable def e149x2367 : Entry := ⟨((756,885,1908),(-1440,-1260,1155),(1533,-1620,144)),0,2,23⟩
/-- Rotation entry 2368 in the panel certificates modulo 149. -/
noncomputable def e149x2368 : Entry :=
  ⟨((-264,1260,-1827),(-252,-1845,-1236),(-2205,60,360)),0,2,71⟩
/-- Rotation entry 2369 in the panel certificates modulo 149. -/
noncomputable def e149x2369 : Entry := ⟨((99,1980,1032),(2232,-60,-99),(-60,1035,-1980)),0,2,100⟩
/-- Rotation entry 2370 in the panel certificates modulo 149. -/
noncomputable def e149x2370 : Entry := ⟨((-1980,-60,1035),(963,720,1884),(-384,2115,-612)),0,2,122⟩
/-- Rotation entry 2371 in the panel certificates modulo 149. -/
noncomputable def e149x2371 : Entry := ⟨((885,540,1980),(-2052,195,864),(-36,2160,-573)),0,2,124⟩
/-- Rotation entry 2372 in the panel certificates modulo 149. -/
noncomputable def e149x2372 : Entry := ⟨((864,1980,573),(-195,-540,2160),(2052,-885,-36)),0,3,16⟩
/-- Rotation entry 2373 in the panel certificates modulo 149. -/
noncomputable def e149x2373 : Entry :=
  ⟨((-2205,-60,-360),(-264,-1260,1827),(-252,1845,1236)),0,3,74⟩
/-- Rotation entry 2374 in the panel certificates modulo 149. -/
noncomputable def e149x2374 : Entry :=
  ⟨((-756,1440,1533),(-1908,-1155,144),(885,-1260,1620)),0,3,122⟩
/-- Rotation entry 2375 in the panel certificates modulo 149. -/
noncomputable def e149x2375 : Entry :=
  ⟨((-1081,890,1742),(-1810,-1210,-505),(-742,1655,-1306)),1,2,34⟩
/-- Rotation entry 2376 in the panel certificates modulo 149. -/
noncomputable def e149x2376 : Entry := ⟨((1030,535,1910),(263,-2170,466),(-1966,-10,1063)),2,3,5⟩
/-- Rotation entry 2377 in the panel certificates modulo 149. -/
noncomputable def e149x2377 : Entry :=
  ⟨((-1680,765,-1260),(315,-1680,-1440),(1440,1260,-1155)),0,0,23⟩
/-- Rotation entry 2378 in the panel certificates modulo 149. -/
noncomputable def e149x2378 : Entry :=
  ⟨((265,1130,-1910),(1730,-1310,-535),(1390,1415,1030)),3,0,25⟩
/-- Rotation entry 2379 in the panel certificates modulo 149. -/
noncomputable def e149x2379 : Entry :=
  ⟨((1260,1803,-396),(1440,-1260,-1155),(-1155,396,-1872)),0,5,33⟩
/-- Rotation entry 2380 in the panel certificates modulo 149. -/
noncomputable def e149x2380 : Entry := ⟨((-2115,384,612),(720,963,1884),(60,1980,-1035)),0,5,103⟩
/-- Rotation entry 2381 in the panel certificates modulo 149. -/
noncomputable def e149x2381 : Entry := ⟨((360,2085,-720),(-60,-720,-2115),(-2205,360,-60)),0,0,70⟩
/-- Rotation entry 2382 in the panel certificates modulo 149. -/
noncomputable def e149x2382 : Entry := ⟨((-60,720,-2115),(2205,360,60),(-360,2085,720)),0,0,76⟩
/-- Rotation entry 2383 in the panel certificates modulo 149. -/
noncomputable def e149x2383 : Entry :=
  ⟨((-1750,950,-1015),(-1390,-1225,1250),(-25,1610,1550)),1,0,1⟩
/-- Rotation entry 2384 in the panel certificates modulo 149. -/
noncomputable def e149x2384 : Entry := ⟨((-25,1550,1610),(-1750,-1015,950),(1390,-1250,1225)),1,0,3⟩
/-- Rotation entry 2385 in the panel certificates modulo 149. -/
noncomputable def e149x2385 : Entry :=
  ⟨((-1130,1810,-665),(-1865,-830,910),(-490,-1015,-1930)),1,0,13⟩
/-- Rotation entry 2386 in the panel certificates modulo 149. -/
noncomputable def e149x2386 : Entry := ⟨((430,2185,190),(190,-230,2215),(2185,-410,-230)),1,0,25⟩
/-- Rotation entry 2387 in the panel certificates modulo 149. -/
noncomputable def e149x2387 : Entry :=
  ⟨((-265,1130,1910),(1390,-1415,1030),(1730,1310,-535)),1,0,31⟩
/-- Rotation entry 2388 in the panel certificates modulo 149. -/
noncomputable def e149x2388 : Entry :=
  ⟨((-1655,1210,-890),(190,-1145,-1910),(-1490,-1490,745)),1,0,36⟩
/-- Rotation entry 2389 in the panel certificates modulo 149. -/
noncomputable def e149x2389 : Entry :=
  ⟨((-410,2185,-230),(-2185,-430,-190),(230,-190,-2215)),1,0,45⟩
/-- Rotation entry 2390 in the panel certificates modulo 149. -/
noncomputable def e149x2390 : Entry := ⟨((550,1975,-890),(-2150,610,25),(265,850,2050)),1,0,46⟩
/-- Rotation entry 2391 in the panel certificates modulo 149. -/
noncomputable def e149x2391 : Entry := ⟨((610,1705,-1310),(-505,-1210,-1810),(-2090,790,55)),1,0,48⟩
/-- Rotation entry 2392 in the panel certificates modulo 149. -/
noncomputable def e149x2392 : Entry := ⟨((1310,1130,1415),(535,-1910,1030),(-1730,265,1390)),1,0,72⟩
/-- Rotation entry 2393 in the panel certificates modulo 149. -/
noncomputable def e149x2393 : Entry := ⟨((1705,790,1210),(-1310,55,1810),(-610,2090,-505)),1,0,93⟩
/-- Rotation entry 2394 in the panel certificates modulo 149. -/
noncomputable def e149x2394 : Entry := ⟨((-890,2050,25),(1975,850,610),(550,265,-2150)),1,0,122⟩
/-- Rotation entry 2395 in the panel certificates modulo 149. -/
noncomputable def e149x2395 : Entry := ⟨((-1990,910,455),(-910,-1145,-1690),(455,1690,-1390)),3,0,1⟩
/-- Rotation entry 2396 in the panel certificates modulo 149. -/
noncomputable def e149x2396 : Entry := ⟨((1210,1655,-890),(1490,-1490,-745),(1145,190,1910)),3,0,13⟩
/-- Rotation entry 2397 in the panel certificates modulo 149. -/
noncomputable def e149x2397 : Entry := ⟨((1250,1015,1550),(1390,-1750,25),(-1225,-950,1610)),3,0,36⟩
/-- Rotation entry 2398 in the panel certificates modulo 149. -/
noncomputable def e149x2398 : Entry := ⟨((-2090,-55,790),(-505,1810,-1210),(610,1310,1705)),3,0,45⟩
/-- Rotation entry 2399 in the panel certificates modulo 149. -/
noncomputable def e149x2399 : Entry := ⟨((665,1810,1130),(-910,-830,1865),(-1930,1015,-490)),3,0,63⟩
/-- Rotation entry 2400 in the panel certificates modulo 149. -/
noncomputable def e149x2400 : Entry :=
  ⟨((-1250,650,1735),(-1625,-1390,-650),(-890,1625,-1250)),3,0,86⟩
/-- Rotation entry 2401 in the panel certificates modulo 149. -/
noncomputable def e149x2401 : Entry :=
  ⟨((-505,610,2090),(-1810,-1310,-55),(-1210,1705,-790)),3,0,105⟩
/-- Rotation entry 2402 in the panel certificates modulo 149. -/
noncomputable def e149x2402 : Entry :=
  ⟨((-790,1705,-1210),(-55,-1310,-1810),(2090,610,-505)),3,0,125⟩
/-- Rotation entry 2403 in the panel certificates modulo 149. -/
noncomputable def e149x2403 : Entry := ⟨((-756,885,-1908),(1533,1620,144),(-1440,1260,1155)),0,2,33⟩
/-- Rotation entry 2404 in the panel certificates modulo 149. -/
noncomputable def e149x2404 : Entry := ⟨((-459,2100,-612),(1788,0,-1341),(-1260,-765,-1680)),0,2,49⟩
/-- Rotation entry 2405 in the panel certificates modulo 149. -/
noncomputable def e149x2405 : Entry := ⟨((1155,1440,-1260),(1872,-1155,396),(396,1260,1803)),0,2,51⟩
/-- Rotation entry 2406 in the panel certificates modulo 149. -/
noncomputable def e149x2406 : Entry := ⟨((-540,2160,-195),(1653,540,1404),(1404,195,-1728)),0,2,63⟩
/-- Rotation entry 2407 in the panel certificates modulo 149. -/
noncomputable def e149x2407 : Entry := ⟨((60,2115,-720),(1548,480,1539),(-1611,540,1452)),0,2,74⟩
/-- Rotation entry 2408 in the panel certificates modulo 149. -/
noncomputable def e149x2408 : Entry :=
  ⟨((252,2205,-264),(-1845,60,-1260),(1236,-360,-1827)),0,2,105⟩
/-- Rotation entry 2409 in the panel certificates modulo 149. -/
noncomputable def e149x2409 : Entry :=
  ⟨((-1620,1035,1140),(-1539,-1140,-1152),(-48,1620,-1539)),0,2,125⟩
/-- Rotation entry 2410 in the panel certificates modulo 149. -/
noncomputable def e149x2410 : Entry := ⟨((1032,1980,-99),(99,60,2232),(-1980,1035,60)),0,2,126⟩
/-- Rotation entry 2411 in the panel certificates modulo 149. -/
noncomputable def e149x2411 : Entry := ⟨((144,2085,792),(1800,360,-1275),(-1317,720,-1656)),0,2,135⟩
/-- Rotation entry 2412 in the panel certificates modulo 149. -/
noncomputable def e149x2412 : Entry := ⟨((-74,265,2218),(-1145,-1910,190),(1918,-1130,199)),1,2,16⟩
/-- Rotation entry 2413 in the panel certificates modulo 149. -/
noncomputable def e149x2413 : Entry := ⟨((-480,2115,-540),(-2160,-540,-195),(-315,480,2160)),0,0,27⟩
/-- Rotation entry 2414 in the panel certificates modulo 149. -/
noncomputable def e149x2414 : Entry := ⟨((-360,-720,2085),(2205,-60,360),(60,-2115,-720)),0,0,72⟩
/-- Rotation entry 2415 in the panel certificates modulo 149. -/
noncomputable def e149x2415 : Entry := ⟨((675,168,2124),(360,-2205,60),(2100,324,-693)),0,5,3⟩
/-- Rotation entry 2416 in the panel certificates modulo 149. -/
noncomputable def e149x2416 : Entry :=
  ⟨((-1260,396,1803),(-1440,1155,-1260),(-1155,-1872,-396)),0,5,25⟩
/-- Rotation entry 2417 in the panel certificates modulo 149. -/
noncomputable def e149x2417 : Entry := ⟨((1260,-885,1620),(1155,1908,144),(-1440,756,1533)),0,5,101⟩
/-- Rotation entry 2418 in the panel certificates modulo 149. -/
noncomputable def e149x2418 : Entry := ⟨((-2185,430,-190),(410,2185,230),(-230,-190,2215)),3,0,51⟩
/-- Rotation entry 2419 in the panel certificates modulo 149. -/
noncomputable def e149x2419 : Entry := ⟨((455,1990,-910),(1690,-910,-1145),(1390,455,1690)),3,0,76⟩
/-- Rotation entry 2420 in the panel certificates modulo 149. -/
noncomputable def e149x2420 : Entry := ⟨((1690,1415,370),(1385,-1730,290),(-470,-10,2185)),3,0,142⟩
/-- Rotation entry 2421 in the panel certificates modulo 149. -/
noncomputable def e149x2421 : Entry := ⟨((-1810,505,1210),(1310,610,1705),(-55,-2090,790)),4,0,25⟩
/-- Rotation entry 2422 in the panel certificates modulo 149. -/
noncomputable def e149x2422 : Entry := ⟨((-2050,25,-890),(850,-610,-1975),(265,2150,-550)),4,0,97⟩
/-- Rotation entry 2423 in the panel certificates modulo 149. -/
noncomputable def e149x2423 : Entry :=
  ⟨((-1015,-830,1810),(-1930,910,-665),(490,1865,1130)),4,0,142⟩
/-- Rotation entry 2424 in the panel certificates modulo 149. -/
noncomputable def e149x2424 : Entry := ⟨((-540,1053,-1896),(1140,1800,675),(-1845,804,972)),0,5,130⟩
/-- Rotation entry 2425 in the panel certificates modulo 149. -/
noncomputable def e149x2425 : Entry :=
  ⟨((-1490,1639,298),(-745,-298,-2086),(-1490,-1490,745)),1,6,0⟩
/-- Rotation entry 2426 in the panel certificates modulo 149. -/
noncomputable def e149x2426 : Entry := ⟨((60,1035,1980),(-2115,-612,384),(720,-1884,963)),0,5,107⟩
/-- Rotation entry 2427 in the panel certificates modulo 149. -/
noncomputable def e149x2427 : Entry := ⟨((675,2124,168),(360,60,-2205),(2100,-693,324)),0,6,1⟩
/-- Rotation entry 2428 in the panel certificates modulo 149. -/
noncomputable def e149x2428 : Entry := ⟨((-2085,-360,-720),(360,1371,-1728),(-720,1728,1221)),0,6,3⟩
/-- Rotation entry 2429 in the panel certificates modulo 149. -/
noncomputable def e149x2429 : Entry := ⟨((-675,-168,2124),(-2100,-324,-693),(360,-2205,-60)),0,6,4⟩
/-- Rotation entry 2430 in the panel certificates modulo 149. -/
noncomputable def e149x2430 : Entry :=
  ⟨((-1260,1803,396),(-1440,-1260,1155),(-1155,-396,-1872)),0,6,23⟩
/-- Rotation entry 2431 in the panel certificates modulo 149. -/
noncomputable def e149x2431 : Entry := ⟨((-315,1440,1680),(-480,-1701,1368),(2160,-168,549)),0,6,25⟩
/-- Rotation entry 2432 in the panel certificates modulo 149. -/
noncomputable def e149x2432 : Entry :=
  ⟨((-1260,-1059,1512),(-885,-1260,-1620),(-1620,1512,-291)),0,6,81⟩
/-- Rotation entry 2433 in the panel certificates modulo 149. -/
noncomputable def e149x2433 : Entry := ⟨((60,1260,1845),(2205,264,-252),(-360,1827,-1236)),0,6,93⟩
/-- Rotation entry 2434 in the panel certificates modulo 149. -/
noncomputable def e149x2434 : Entry := ⟨((60,1980,1035),(720,963,-1884),(-2115,384,-612)),0,6,101⟩
/-- Rotation entry 2435 in the panel certificates modulo 149. -/
noncomputable def e149x2435 : Entry := ⟨((1260,1620,-885),(1155,144,1908),(-1440,1533,756)),0,6,107⟩
/-- Rotation entry 2436 in the panel certificates modulo 149. -/
noncomputable def e149x2436 : Entry :=
  ⟨((1035,-1140,1620),(-1620,-1539,-48),(-1140,1152,1539)),0,6,115⟩
/-- Rotation entry 2437 in the panel certificates modulo 149. -/
noncomputable def e149x2437 : Entry := ⟨((-1870,-578,-1079),(-790,-935,1870),(-935,1946,578)),4,5,4⟩
/-- Rotation entry 2438 in the panel certificates modulo 149. -/
noncomputable def e149x2438 : Entry :=
  ⟨((-1970,638,-841),(290,-1385,-1730),(-1015,-1634,1138)),4,5,130⟩
/-- Rotation entry 2439 in the panel certificates modulo 149. -/
noncomputable def e149x2439 : Entry := ⟨((25,566,2162),(-1610,-1495,410),(1550,-1562,391)),4,6,126⟩
/-- Rotation entry 2440 in the panel certificates modulo 149. -/
noncomputable def e149x2440 : Entry := ⟨((-470,2183,-94),(10,-94,-2233),(2185,470,-10)),4,6,130⟩
/-- Rotation entry 2441 in the panel certificates modulo 149. -/
noncomputable def e149x2441 : Entry :=
  ⟨((-1970,-841,638),(290,-1730,-1385),(-1015,1138,-1634)),4,6,135⟩
/-- Rotation entry 2442 in the panel certificates modulo 149. -/
noncomputable def e149x2442 : Entry :=
  ⟨((-1260,-60,-1845),(-1620,-1035,1140),(-885,1980,540)),0,0,86⟩
/-- Rotation entry 2443 in the panel certificates modulo 149. -/
noncomputable def e149x2443 : Entry :=
  ⟨((-650,1250,-1735),(1625,-890,-1250),(1390,1625,650)),4,0,93⟩
/-- Rotation entry 2444 in the panel certificates modulo 149. -/
noncomputable def e149x2444 : Entry := ⟨((-1788,0,1341),(-1341,0,-1788),(0,-2235,0)),0,2,0⟩
/-- Rotation entry 2445 in the panel certificates modulo 149. -/
noncomputable def e149x2445 : Entry := ⟨((2086,298,-745),(-745,1490,-1490),(298,1639,1490)),2,1,0⟩
/-- Rotation entry 2446 in the panel certificates modulo 149. -/
noncomputable def e149x2446 : Entry := ⟨((1639,-298,-1490),(-298,2086,-745),(1490,745,1490)),3,1,0⟩
/-- Rotation entry 2447 in the panel certificates modulo 149. -/
noncomputable def e149x2447 : Entry := ⟨((2086,-745,298),(745,1490,-1490),(298,1490,1639)),3,2,0⟩
/-- Rotation entry 2448 in the panel certificates modulo 149. -/
noncomputable def e149x2448 : Entry :=
  ⟨((-480,-540,2115),(-2160,-195,-540),(315,-2160,-480)),0,0,21⟩
/-- Rotation entry 2449 in the panel certificates modulo 149. -/
noncomputable def e149x2449 : Entry := ⟨((2160,-195,-540),(480,-540,2115),(-315,-2160,-480)),0,0,36⟩
/-- Rotation entry 2450 in the panel certificates modulo 149. -/
noncomputable def e149x2450 : Entry :=
  ⟨((1440,-1680,-315),(-1260,-765,-1680),(1155,1260,-1440)),0,0,49⟩
/-- Rotation entry 2451 in the panel certificates modulo 149. -/
noncomputable def e149x2451 : Entry :=
  ⟨((-540,-1845,1140),(-1980,-60,-1035),(-885,1260,1620)),0,0,84⟩
/-- Rotation entry 2452 in the panel certificates modulo 149. -/
noncomputable def e149x2452 : Entry :=
  ⟨((1980,540,-885),(-60,-1845,-1260),(1035,-1140,1620)),0,0,115⟩
/-- Rotation entry 2453 in the panel certificates modulo 149. -/
noncomputable def e149x2453 : Entry := ⟨((1260,-1845,-60),(1620,1140,-1035),(885,540,1980)),0,0,124⟩
/-- Rotation entry 2454 in the panel certificates modulo 149. -/
noncomputable def e149x2454 : Entry :=
  ⟨((2100,-675,360),(675,1140,-1800),(-360,-1800,-1275)),0,0,128⟩
/-- Rotation entry 2455 in the panel certificates modulo 149. -/
noncomputable def e149x2455 : Entry :=
  ⟨((-675,-1800,1140),(-2100,360,-675),(-360,1275,1800)),0,0,148⟩
/-- Rotation entry 2456 in the panel certificates modulo 149. -/
noncomputable def e149x2456 : Entry := ⟨((-1015,-1930,490),(-830,910,1865),(1810,-665,1130)),2,0,28⟩
/-- Rotation entry 2457 in the panel certificates modulo 149. -/
noncomputable def e149x2457 : Entry := ⟨((2050,265,-850),(890,-550,1975),(25,-2150,-610)),2,0,41⟩
/-- Rotation entry 2458 in the panel certificates modulo 149. -/
noncomputable def e149x2458 : Entry := ⟨((265,-2150,-550),(-2050,-25,-890),(850,610,-1975)),2,0,106⟩
/-- Rotation entry 2459 in the panel certificates modulo 149. -/
noncomputable def e149x2459 : Entry := ⟨((-185,-770,2090),(-770,1990,665),(2090,665,430)),2,0,107⟩
/-- Rotation entry 2460 in the panel certificates modulo 149. -/
noncomputable def e149x2460 : Entry :=
  ⟨((-610,-850,1975),(-2150,265,-550),(-25,-2050,-890)),2,0,113⟩
/-- Rotation entry 2461 in the panel certificates modulo 149. -/
noncomputable def e149x2461 : Entry :=
  ⟨((-1625,-890,1250),(-650,-1250,-1735),(1390,-1625,650)),2,0,118⟩
/-- Rotation entry 2462 in the panel certificates modulo 149. -/
noncomputable def e149x2462 : Entry := ⟨((1385,470,1690),(-290,2185,-370),(1730,-10,-1415)),2,0,119⟩
/-- Rotation entry 2463 in the panel certificates modulo 149. -/
noncomputable def e149x2463 : Entry := ⟨((2185,10,470),(370,-1415,-1690),(-290,-1730,1385)),2,0,127⟩
/-- Rotation entry 2464 in the panel certificates modulo 149. -/
noncomputable def e149x2464 : Entry :=
  ⟨((1270,-1385,-1210),(1735,1390,230),(610,-1070,1865)),2,0,135⟩
/-- Rotation entry 2465 in the panel certificates modulo 149. -/
noncomputable def e149x2465 : Entry := ⟨((1452,540,1611),(-720,2115,-60),(1539,480,-1548)),0,2,1⟩
/-- Rotation entry 2466 in the panel certificates modulo 149. -/
noncomputable def e149x2466 : Entry :=
  ⟨((2085,-360,-720),(-792,-1275,-1656),(144,-1800,1317)),0,2,6⟩
/-- Rotation entry 2467 in the panel certificates modulo 149. -/
noncomputable def e149x2467 : Entry := ⟨((459,-1260,-1788),(-2100,-765,0),(-612,1680,-1341)),0,2,12⟩
/-- Rotation entry 2468 in the panel certificates modulo 149. -/
noncomputable def e149x2468 : Entry := ⟨((963,60,-2016),(1116,1845,588),(1680,-1260,765)),0,2,32⟩
/-- Rotation entry 2469 in the panel certificates modulo 149. -/
noncomputable def e149x2469 : Entry := ⟨((-315,-2160,480),(-912,-315,-2016),(-2016,480,837)),0,2,35⟩
/-- Rotation entry 2470 in the panel certificates modulo 149. -/
noncomputable def e149x2470 : Entry := ⟨((2016,-60,963),(-765,1260,1680),(588,1845,-1116)),0,2,39⟩
/-- Rotation entry 2471 in the panel certificates modulo 149. -/
noncomputable def e149x2471 : Entry := ⟨((2115,-60,720),(-612,1035,1884),(-384,-1980,963)),0,2,60⟩
/-- Rotation entry 2472 in the panel certificates modulo 149. -/
noncomputable def e149x2472 : Entry := ⟨((2205,-360,-60),(-168,-675,-2124),(-324,-2100,693)),0,2,69⟩
/-- Rotation entry 2473 in the panel certificates modulo 149. -/
noncomputable def e149x2473 : Entry :=
  ⟨((1611,-540,-1452),(-1548,-480,-1539),(60,2115,-720)),0,2,74⟩
/-- Rotation entry 2474 in the panel certificates modulo 149. -/
noncomputable def e149x2474 : Entry := ⟨((963,-720,1884),(-1980,60,1035),(-384,-2115,-612)),0,2,81⟩
/-- Rotation entry 2475 in the panel certificates modulo 149. -/
noncomputable def e149x2475 : Entry := ⟨((588,-765,-2016),(-1116,1680,-963),(1845,1260,60)),0,2,104⟩
/-- Rotation entry 2476 in the panel certificates modulo 149. -/
noncomputable def e149x2476 : Entry :=
  ⟨((430,-665,2090),(-1786,1130,727),(-1273,-1810,-314)),2,2,80⟩
/-- Rotation entry 2477 in the panel certificates modulo 149. -/
noncomputable def e149x2477 : Entry := ⟨((-313,-2170,-434),(-2170,215,490),(434,-490,2137)),2,2,141⟩
/-- Rotation entry 2478 in the panel certificates modulo 149. -/
noncomputable def e149x2478 : Entry :=
  ⟨((-1680,-1260,765),(315,-1440,-1680),(1440,-1155,1260)),0,0,25⟩
/-- Rotation entry 2479 in the panel certificates modulo 149. -/
noncomputable def e149x2479 : Entry :=
  ⟨((1680,-1260,-765),(-1440,-1155,-1260),(-315,-1440,1680)),0,0,31⟩
/-- Rotation entry 2480 in the panel certificates modulo 149. -/
noncomputable def e149x2480 : Entry :=
  ⟨((1440,-315,-1680),(-1260,-1680,-765),(1155,-1440,1260)),0,0,46⟩
/-- Rotation entry 2481 in the panel certificates modulo 149. -/
noncomputable def e149x2481 : Entry :=
  ⟨((540,-1140,-1845),(-885,1620,-1260),(1980,1035,-60)),0,0,85⟩
/-- Rotation entry 2482 in the panel certificates modulo 149. -/
noncomputable def e149x2482 : Entry :=
  ⟨((-1845,-1140,540),(60,-1035,-1980),(1260,-1620,885)),0,0,106⟩
/-- Rotation entry 2483 in the panel certificates modulo 149. -/
noncomputable def e149x2483 : Entry :=
  ⟨((-1140,-1845,540),(-1620,1260,885),(-1035,60,-1980)),0,0,113⟩
/-- Rotation entry 2484 in the panel certificates modulo 149. -/
noncomputable def e149x2484 : Entry := ⟨((1140,-1845,540),(1620,1260,885),(1035,60,-1980)),0,0,116⟩
/-- Rotation entry 2485 in the panel certificates modulo 149. -/
noncomputable def e149x2485 : Entry :=
  ⟨((-1260,-1845,-60),(-1620,1140,-1035),(-885,540,1980)),0,0,121⟩
/-- Rotation entry 2486 in the panel certificates modulo 149. -/
noncomputable def e149x2486 : Entry :=
  ⟨((1800,-675,1140),(1275,360,-1800),(-360,-2100,-675)),0,0,145⟩
/-- Rotation entry 2487 in the panel certificates modulo 149. -/
noncomputable def e149x2487 : Entry :=
  ⟨((-190,-2215,-230),(-2185,230,-410),(-430,-190,2185)),2,0,24⟩
/-- Rotation entry 2488 in the panel certificates modulo 149. -/
noncomputable def e149x2488 : Entry :=
  ⟨((935,-790,1870),(-1210,-1870,-185),(1630,-935,-1210)),2,0,75⟩
/-- Rotation entry 2489 in the panel certificates modulo 149. -/
noncomputable def e149x2489 : Entry :=
  ⟨((1735,-650,1250),(1250,1625,-890),(650,-1390,-1625)),2,0,99⟩
/-- Rotation entry 2490 in the panel certificates modulo 149. -/
noncomputable def e149x2490 : Entry :=
  ⟨((1390,-230,-1735),(-1070,-1865,-610),(1385,-1210,1270)),2,0,132⟩
/-- Rotation entry 2491 in the panel certificates modulo 149. -/
noncomputable def e149x2491 : Entry := ⟨((1810,-830,-1015),(1130,1865,490),(665,-910,1930)),2,0,134⟩
/-- Rotation entry 2492 in the panel certificates modulo 149. -/
noncomputable def e149x2492 : Entry :=
  ⟨((396,-1260,1803),(-1872,-1155,-396),(-1155,1440,1260)),0,2,45⟩
/-- Rotation entry 2493 in the panel certificates modulo 149. -/
noncomputable def e149x2493 : Entry := ⟨((1548,480,1539),(60,2115,-720),(1611,-540,-1452)),0,2,74⟩
/-- Rotation entry 2494 in the panel certificates modulo 149. -/
noncomputable def e149x2494 : Entry := ⟨((1022,-1270,-1529),(-935,1210,-1630),(1754,1385,22)),2,2,1⟩
/-- Rotation entry 2495 in the panel certificates modulo 149. -/
noncomputable def e149x2495 : Entry :=
  ⟨((1865,-910,-830),(-286,1145,-1898),(-1198,-1690,-839)),2,2,16⟩
/-- Rotation entry 2496 in the panel certificates modulo 149. -/
noncomputable def e149x2496 : Entry := ⟨((521,-2170,-122),(470,-10,2185),(-2122,-535,454)),2,2,143⟩
/-- Rotation entry 2497 in the panel certificates modulo 149. -/
noncomputable def e149x2497 : Entry := ⟨((720,-2115,60),(2085,720,360),(360,60,-2205)),0,0,1⟩
/-- Rotation entry 2498 in the panel certificates modulo 149. -/
noncomputable def e149x2498 : Entry := ⟨((-540,-2115,-480),(-2160,480,315),(195,-540,2160)),0,0,17⟩
/-- Rotation entry 2499 in the panel certificates modulo 149. -/
noncomputable def e149x2499 : Entry :=
  ⟨((-60,-1980,-1035),(1845,540,-1140),(1260,-885,1620)),0,0,101⟩

end Sun273568.Panels
