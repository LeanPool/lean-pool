/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves181 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds181 data for the panel moves181 construction. -/
def ds181 : List Vec :=
  [(1, 91, 166), (1, 91, 15), (1, 166, 91), (1, 166, 90), (1, 15, 91), (1, 15, 90), (1, 90, 166),
    (1, 90, 15), (1, 19, 0), (1, 0, 19), (1, 0, 162), (1, 162, 0), (1, 21, 61), (1, 21, 120), (1,
    61, 21), (1, 61, 160), (1, 120, 21), (1, 120, 160), (1, 160, 61), (1, 160, 120), (1, 69, 46),
    (1, 69, 135), (1, 46, 69), (1, 46, 112), (1, 135, 69), (1, 135, 112), (1, 112, 46), (1, 112,
    135), (1, 2, 151), (1, 2, 30), (1, 92, 122), (1, 92, 59), (1, 122, 92), (1, 122, 89), (1,
    151, 2), (1, 151, 179), (1, 30, 2), (1, 30, 179), (1, 59, 92), (1, 59, 89), (1, 89, 122), (1,
    89, 59), (1, 179, 151), (1, 179, 30), (1, 12, 6), (1, 12, 175), (1, 6, 12), (1, 6, 169), (1,
    175, 12), (1, 175, 169), (1, 169, 6), (1, 169, 175), (0, 1, 19), (0, 1, 162), (1, 8, 72), (1,
    171, 73), (1, 108, 171), (1, 72, 173), (1, 109, 8), (1, 73, 10), (1, 10, 108), (1, 173, 109),
    (1, 18, 134), (1, 68, 172), (1, 9, 68), (1, 134, 163), (1, 47, 18), (1, 172, 113), (1, 113,
    9), (1, 163, 47), (1, 88, 161), (1, 119, 104), (1, 77, 119), (1, 161, 93), (1, 20, 88), (1,
    104, 62), (1, 62, 77), (1, 93, 20), (1, 62, 104), (1, 93, 161), (1, 20, 93), (1, 104, 119),
    (1, 77, 62), (1, 161, 88), (1, 88, 20), (1, 119, 77), (1, 113, 172), (1, 163, 134), (1, 47,
    163), (1, 172, 68), (1, 9, 113), (1, 134, 18), (1, 18, 47), (1, 68, 9), (1, 10, 73), (1, 173,
    72), (1, 109, 173), (1, 73, 171), (1, 108, 10), (1, 72, 8), (1, 8, 109), (1, 171, 108), (1,
    132, 133), (1, 133, 49), (1, 48, 132), (1, 49, 48), (1, 81, 139), (1, 38, 148), (1, 33, 38),
    (1, 139, 100), (1, 42, 81), (1, 148, 143), (1, 143, 33), (1, 100, 42), (1, 56, 11), (1, 11,
    125), (1, 170, 56), (1, 125, 170), (1, 49, 133), (1, 133, 132), (1, 48, 49), (1, 132, 48),
    (1, 170, 125), (1, 125, 11), (1, 56, 170), (1, 11, 56), (1, 143, 148), (1, 100, 139), (1, 42,
    100), (1, 148, 38), (1, 33, 143), (1, 139, 81), (1, 81, 42), (1, 38, 33), (1, 14, 105), (1,
    105, 167), (1, 76, 14), (1, 167, 76), (1, 50, 157), (1, 13, 83), (1, 98, 13), (1, 157, 131),
    (1, 24, 50), (1, 83, 168), (1, 168, 98), (1, 131, 24), (1, 168, 83), (1, 131, 157), (1, 24,
    131), (1, 83, 13), (1, 98, 168), (1, 157, 50), (1, 50, 24), (1, 13, 98), (1, 76, 167), (1,
    167, 105), (1, 14, 76), (1, 105, 14), (1, 85, 75), (1, 66, 118), (1, 63, 66), (1, 75, 96),
    (1, 106, 85), (1, 118, 115), (1, 115, 63), (1, 96, 106), (1, 96, 75), (1, 75, 85), (1, 106,
    96), (1, 85, 106), (1, 70, 158), (1, 23, 111), (1, 70, 23), (1, 158, 111), (1, 23, 70), (1,
    111, 158), (1, 158, 70), (1, 111, 23), (1, 66, 63), (1, 63, 115), (1, 118, 66), (1, 115,
    118)]

/-- Rotation entry 0 in the panel certificates modulo 181. -/
noncomputable def e181x0 : Entry := ⟨((2715,0,0),(0,0,-2715),(0,2715,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 181. -/
noncomputable def e181x1 : Entry := ⟨((0,0,-2715),(-2715,0,0),(0,-2715,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 181. -/
noncomputable def e181x2 : Entry := ⟨((1810,-905,1810),(-905,1810,1810),(1810,1810,-905)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 181. -/
noncomputable def e181x3 : Entry := ⟨((1810,-1810,-905),(905,1810,-1810),(1810,905,1810)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 181. -/
noncomputable def e181x4 : Entry := ⟨((905,1810,1810),(-1810,-905,1810),(1810,-1810,905)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 181. -/
noncomputable def e181x5 : Entry := ⟨((1629,2172,0),(-2172,1629,0),(0,0,2715)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 181. -/
noncomputable def e181x6 : Entry := ⟨((1629,0,2172),(0,-2715,0),(2172,0,-1629)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 181. -/
noncomputable def e181x7 : Entry := ⟨((2172,1629,0),(-1629,2172,0),(0,0,-2715)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 181. -/
noncomputable def e181x8 : Entry := ⟨((2715,0,0),(0,-1629,-2172),(0,-2172,1629)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 181. -/
noncomputable def e181x9 : Entry := ⟨((905,-1810,1810),(362,-1810,-1991),(2534,905,-362)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 181. -/
noncomputable def e181x10 : Entry := ⟨((905,2534,-362),(-1810,905,1810),(-1810,362,-1991)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 181. -/
noncomputable def e181x11 : Entry := ⟨((1810,-1810,-905),(1810,905,1810),(905,1810,-1810)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 181. -/
noncomputable def e181x12 : Entry := ⟨((0,-2172,-1629),(0,-1629,2172),(2715,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 181. -/
noncomputable def e181x13 : Entry := ⟨((362,1810,-1991),(-2534,905,362),(905,1810,1810)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 181. -/
noncomputable def e181x14 : Entry :=
  ⟨((-905,1810,-1810),(-1810,-1810,-905),(1810,-905,-1810)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 181. -/
noncomputable def e181x15 : Entry := ⟨((1810,-1810,905),(-1810,-1991,-362),(905,-362,-2534)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 181. -/
noncomputable def e181x16 : Entry := ⟨((-2715,0,0),(0,0,-2715),(0,2715,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 181. -/
noncomputable def e181x17 : Entry := ⟨((0,0,-2715),(2715,0,0),(0,-2715,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 181. -/
noncomputable def e181x18 : Entry := ⟨((-905,1810,1810),(1810,-905,1810),(-1810,-1810,905)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 181. -/
noncomputable def e181x19 : Entry := ⟨((-1810,-1810,-905),(-905,1810,-1810),(-1810,905,1810)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 181. -/
noncomputable def e181x20 : Entry := ⟨((-1810,-905,1810),(905,1810,1810),(-1810,1810,-905)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 181. -/
noncomputable def e181x21 : Entry := ⟨((-2172,1629,0),(1629,2172,0),(0,0,-2715)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 181. -/
noncomputable def e181x22 : Entry := ⟨((-1629,0,2172),(0,-2715,0),(-2172,0,-1629)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 181. -/
noncomputable def e181x23 : Entry := ⟨((-1629,2172,0),(2172,1629,0),(0,0,2715)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 181. -/
noncomputable def e181x24 : Entry := ⟨((-2715,0,0),(0,-1629,-2172),(0,-2172,1629)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 181. -/
noncomputable def e181x25 : Entry := ⟨((-905,-1810,1810),(-362,-1810,-1991),(-2534,905,-362)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 181. -/
noncomputable def e181x26 : Entry := ⟨((-905,2534,-362),(1810,905,1810),(1810,362,-1991)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 181. -/
noncomputable def e181x27 : Entry := ⟨((-1810,-1810,-905),(-1810,905,1810),(-905,1810,-1810)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 181. -/
noncomputable def e181x28 : Entry := ⟨((0,-2172,-1629),(0,-1629,2172),(-2715,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 181. -/
noncomputable def e181x29 : Entry := ⟨((-362,1810,-1991),(2534,905,362),(-905,1810,1810)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 181. -/
noncomputable def e181x30 : Entry := ⟨((905,1810,-1810),(1810,-1810,-905),(-1810,-905,-1810)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 181. -/
noncomputable def e181x31 : Entry := ⟨((-1810,-1810,905),(1810,-1991,-362),(-905,-362,-2534)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 181. -/
noncomputable def e181x32 : Entry := ⟨((1810,1810,-905),(905,-1810,-1810),(-1810,905,-1810)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 181. -/
noncomputable def e181x33 : Entry := ⟨((-1810,1810,-905),(-905,-1810,-1810),(1810,905,-1810)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 181. -/
noncomputable def e181x34 : Entry := ⟨((905,-1810,-1810),(1810,1810,-905),(1810,-905,1810)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 181. -/
noncomputable def e181x35 : Entry :=
  ⟨((-905,-1810,-1810),(-1810,1810,-905),(-1810,-905,1810)),4,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 181. -/
noncomputable def e181x36 : Entry := ⟨((0,-2715,0),(-1629,0,2172),(2172,0,1629)),0,3,0⟩
/-- Rotation entry 37 in the panel certificates modulo 181. -/
noncomputable def e181x37 : Entry := ⟨((2172,1629,0),(0,0,2715),(1629,-2172,0)),0,4,0⟩
/-- Rotation entry 38 in the panel certificates modulo 181. -/
noncomputable def e181x38 : Entry := ⟨((-1605,-2160,-360),(360,180,-2685),(2160,-1635,180)),0,0,1⟩
/-- Rotation entry 39 in the panel certificates modulo 181. -/
noncomputable def e181x39 : Entry := ⟨((-1605,-2160,360),(-2160,1635,180),(-360,-180,-2685)),0,0,2⟩
/-- Rotation entry 40 in the panel certificates modulo 181. -/
noncomputable def e181x40 : Entry := ⟨((360,-2685,180),(-2160,-180,1635),(1605,360,2160)),0,0,3⟩
/-- Rotation entry 41 in the panel certificates modulo 181. -/
noncomputable def e181x41 : Entry := ⟨((360,-2685,-180),(-2160,-180,-1635),(-1605,-360,2160)),0,0,4⟩
/-- Rotation entry 42 in the panel certificates modulo 181. -/
noncomputable def e181x42 : Entry := ⟨((1605,-360,2160),(360,2685,180),(2160,-180,-1635)),0,0,5⟩
/-- Rotation entry 43 in the panel certificates modulo 181. -/
noncomputable def e181x43 : Entry := ⟨((2160,-180,1635),(360,2685,-180),(1605,-360,-2160)),0,0,6⟩
/-- Rotation entry 44 in the panel certificates modulo 181. -/
noncomputable def e181x44 : Entry := ⟨((1605,-2160,360),(2160,1635,180),(360,-180,-2685)),0,0,7⟩
/-- Rotation entry 45 in the panel certificates modulo 181. -/
noncomputable def e181x45 : Entry := ⟨((1605,-2160,-360),(-360,180,-2685),(-2160,-1635,180)),0,0,8⟩
/-- Rotation entry 46 in the panel certificates modulo 181. -/
noncomputable def e181x46 : Entry := ⟨((2700,-285,0),(285,2700,0),(0,0,-2715)),0,0,9⟩
/-- Rotation entry 47 in the panel certificates modulo 181. -/
noncomputable def e181x47 : Entry := ⟨((0,-2715,0),(285,0,2700),(2700,0,-285)),0,0,10⟩
/-- Rotation entry 48 in the panel certificates modulo 181. -/
noncomputable def e181x48 : Entry := ⟨((0,-2715,0),(-285,0,2700),(-2700,0,-285)),0,0,11⟩
/-- Rotation entry 49 in the panel certificates modulo 181. -/
noncomputable def e181x49 : Entry :=
  ⟨((-1620,-1440,1635),(-2160,795,-1440),(285,-2160,-1620)),0,0,13⟩
/-- Rotation entry 50 in the panel certificates modulo 181. -/
noncomputable def e181x50 : Entry := ⟨((2160,-795,-1440),(-285,2160,-1620),(1620,1440,1635)),0,0,14⟩
/-- Rotation entry 51 in the panel certificates modulo 181. -/
noncomputable def e181x51 : Entry :=
  ⟨((285,-1620,-2160),(-1620,1635,-1440),(-2160,-1440,795)),0,0,15⟩
/-- Rotation entry 52 in the panel certificates modulo 181. -/
noncomputable def e181x52 : Entry := ⟨((285,-1620,2160),(2160,1440,795),(-1620,1635,1440)),0,0,16⟩
/-- Rotation entry 53 in the panel certificates modulo 181. -/
noncomputable def e181x53 : Entry := ⟨((-285,-1620,2160),(-2160,1440,795),(1620,1635,1440)),0,0,17⟩
/-- Rotation entry 54 in the panel certificates modulo 181. -/
noncomputable def e181x54 : Entry :=
  ⟨((-285,-1620,-2160),(1620,1635,-1440),(2160,-1440,795)),0,0,18⟩
/-- Rotation entry 55 in the panel certificates modulo 181. -/
noncomputable def e181x55 : Entry :=
  ⟨((1620,-1440,1635),(2160,795,-1440),(-285,-2160,-1620)),0,0,20⟩
/-- Rotation entry 56 in the panel certificates modulo 181. -/
noncomputable def e181x56 : Entry :=
  ⟨((795,-2160,-1440),(-1440,-1620,1635),(-2160,285,-1620)),0,0,21⟩
/-- Rotation entry 57 in the panel certificates modulo 181. -/
noncomputable def e181x57 : Entry := ⟨((795,-2160,1440),(1440,1620,1635),(-2160,285,1620)),0,0,22⟩
/-- Rotation entry 58 in the panel certificates modulo 181. -/
noncomputable def e181x58 : Entry :=
  ⟨((795,-1440,-2160),(2160,1620,-285),(-1440,1635,-1620)),0,0,23⟩
/-- Rotation entry 59 in the panel certificates modulo 181. -/
noncomputable def e181x59 : Entry := ⟨((1440,-1635,-1620),(2160,1620,285),(795,-1440,2160)),0,0,24⟩
/-- Rotation entry 60 in the panel certificates modulo 181. -/
noncomputable def e181x60 : Entry :=
  ⟨((-1440,-1635,-1620),(-2160,1620,285),(-795,-1440,2160)),0,0,25⟩
/-- Rotation entry 61 in the panel certificates modulo 181. -/
noncomputable def e181x61 : Entry := ⟨((-795,-2160,1440),(-1440,1620,1635),(2160,285,1620)),0,0,27⟩
/-- Rotation entry 62 in the panel certificates modulo 181. -/
noncomputable def e181x62 : Entry :=
  ⟨((1440,-1620,1635),(-2160,-285,1620),(-795,-2160,-1440)),0,0,28⟩
/-- Rotation entry 63 in the panel certificates modulo 181. -/
noncomputable def e181x63 : Entry := ⟨((2160,1605,360),(180,360,-2685),(1635,-2160,-180)),0,0,29⟩
/-- Rotation entry 64 in the panel certificates modulo 181. -/
noncomputable def e181x64 : Entry :=
  ⟨((1635,-1620,-1440),(1440,2160,-795),(-1620,285,-2160)),0,0,31⟩
/-- Rotation entry 65 in the panel certificates modulo 181. -/
noncomputable def e181x65 : Entry :=
  ⟨((1620,-285,-2160),(-1635,1620,-1440),(-1440,-2160,-795)),0,0,32⟩
/-- Rotation entry 66 in the panel certificates modulo 181. -/
noncomputable def e181x66 : Entry := ⟨((1440,-795,2160),(-1635,1440,1620),(-1620,-2160,285)),0,0,33⟩
/-- Rotation entry 67 in the panel certificates modulo 181. -/
noncomputable def e181x67 : Entry :=
  ⟨((1440,-795,-2160),(-1620,-2160,-285),(1635,-1440,1620)),0,0,34⟩
/-- Rotation entry 68 in the panel certificates modulo 181. -/
noncomputable def e181x68 : Entry := ⟨((180,-2685,360),(-1635,180,2160),(-2160,-360,-1605)),0,0,35⟩
/-- Rotation entry 69 in the panel certificates modulo 181. -/
noncomputable def e181x69 : Entry := ⟨((1635,180,-2160),(180,2685,360),(2160,-360,1605)),0,0,37⟩
/-- Rotation entry 70 in the panel certificates modulo 181. -/
noncomputable def e181x70 : Entry := ⟨((-180,-2685,360),(1635,180,2160),(2160,-360,-1605)),0,0,38⟩
/-- Rotation entry 71 in the panel certificates modulo 181. -/
noncomputable def e181x71 : Entry :=
  ⟨((-1440,-795,-2160),(-1635,-1440,1620),(1620,-2160,-285)),0,0,39⟩
/-- Rotation entry 72 in the panel certificates modulo 181. -/
noncomputable def e181x72 : Entry := ⟨((-1440,-795,2160),(1635,1440,1620),(1620,-2160,285)),0,0,40⟩
/-- Rotation entry 73 in the panel certificates modulo 181. -/
noncomputable def e181x73 : Entry := ⟨((1620,285,2160),(1635,1620,-1440),(1440,-2160,-795)),0,0,41⟩
/-- Rotation entry 74 in the panel certificates modulo 181. -/
noncomputable def e181x74 : Entry := ⟨((2160,-1605,360),(1635,2160,-180),(-180,360,2685)),0,0,43⟩
/-- Rotation entry 75 in the panel certificates modulo 181. -/
noncomputable def e181x75 : Entry :=
  ⟨((-180,-2160,1635),(-360,-1605,-2160),(2685,-360,-180)),0,0,45⟩
/-- Rotation entry 76 in the panel certificates modulo 181. -/
noncomputable def e181x76 : Entry := ⟨((2685,-360,180),(-360,-1605,2160),(-180,-2160,-1635)),0,0,46⟩
/-- Rotation entry 77 in the panel certificates modulo 181. -/
noncomputable def e181x77 : Entry := ⟨((2685,-180,-360),(360,2160,1605),(180,-1635,2160)),0,0,47⟩
/-- Rotation entry 78 in the panel certificates modulo 181. -/
noncomputable def e181x78 : Entry := ⟨((2685,-180,360),(-180,1635,2160),(-360,-2160,1605)),0,0,48⟩
/-- Rotation entry 79 in the panel certificates modulo 181. -/
noncomputable def e181x79 : Entry := ⟨((-180,-1635,2160),(-360,2160,1605),(-2685,-180,-360)),0,0,50⟩
/-- Rotation entry 80 in the panel certificates modulo 181. -/
noncomputable def e181x80 : Entry := ⟨((360,-1605,2160),(-2685,-360,180),(-180,2160,1635)),0,0,51⟩
/-- Rotation entry 81 in the panel certificates modulo 181. -/
noncomputable def e181x81 : Entry := ⟨((180,-2160,1635),(-360,1605,2160),(-2685,-360,-180)),0,0,52⟩
/-- Rotation entry 82 in the panel certificates modulo 181. -/
noncomputable def e181x82 : Entry := ⟨((0,-2700,285),(0,285,2700),(2715,0,0)),0,0,53⟩
/-- Rotation entry 83 in the panel certificates modulo 181. -/
noncomputable def e181x83 : Entry := ⟨((2715,0,0),(0,285,-2700),(0,-2700,-285)),0,0,54⟩
/-- Rotation entry 84 in the panel certificates modulo 181. -/
noncomputable def e181x84 : Entry :=
  ⟨((-315,-2280,1440),(-960,-1260,-2205),(2520,-765,-660)),0,0,56⟩
/-- Rotation entry 85 in the panel certificates modulo 181. -/
noncomputable def e181x85 : Entry := ⟨((1440,-2205,-660),(315,960,-2520),(2280,1260,765)),0,0,58⟩
/-- Rotation entry 86 in the panel certificates modulo 181. -/
noncomputable def e181x86 : Entry := ⟨((315,-960,2520),(-1440,-2205,-660),(2280,-1260,-765)),0,0,59⟩
/-- Rotation entry 87 in the panel certificates modulo 181. -/
noncomputable def e181x87 : Entry := ⟨((-960,-2205,1260),(-2520,660,-765),(315,-1440,-2280)),0,0,60⟩
/-- Rotation entry 88 in the panel certificates modulo 181. -/
noncomputable def e181x88 : Entry :=
  ⟨((960,-1260,-2205),(-2520,-765,-660),(-315,2280,-1440)),0,0,61⟩
/-- Rotation entry 89 in the panel certificates modulo 181. -/
noncomputable def e181x89 : Entry := ⟨((2280,765,-1260),(-1440,660,-2205),(315,-2520,-960)),0,0,62⟩
/-- Rotation entry 90 in the panel certificates modulo 181. -/
noncomputable def e181x90 : Entry :=
  ⟨((765,-2520,-660),(-2280,-315,-1440),(-1260,-960,2205)),0,0,63⟩
/-- Rotation entry 91 in the panel certificates modulo 181. -/
noncomputable def e181x91 : Entry := ⟨((765,-2280,1260),(-2520,-315,960),(-660,-1440,-2205)),0,0,64⟩
/-- Rotation entry 92 in the panel certificates modulo 181. -/
noncomputable def e181x92 : Entry := ⟨((2520,960,315),(-765,1260,2280),(660,-2205,1440)),0,0,65⟩
/-- Rotation entry 93 in the panel certificates modulo 181. -/
noncomputable def e181x93 : Entry := ⟨((765,-660,2520),(-1260,2205,960),(2280,1440,-315)),0,0,66⟩
/-- Rotation entry 94 in the panel certificates modulo 181. -/
noncomputable def e181x94 : Entry := ⟨((-765,-660,2520),(1260,2205,960),(2280,-1440,315)),0,0,67⟩
/-- Rotation entry 95 in the panel certificates modulo 181. -/
noncomputable def e181x95 : Entry := ⟨((2520,-960,-315),(660,2205,-1440),(765,1260,2280)),0,0,68⟩
/-- Rotation entry 96 in the panel certificates modulo 181. -/
noncomputable def e181x96 : Entry := ⟨((-765,-2280,1260),(2520,-315,960),(660,-1440,-2205)),0,0,69⟩
/-- Rotation entry 97 in the panel certificates modulo 181. -/
noncomputable def e181x97 : Entry := ⟨((-765,-2520,-660),(2280,-315,-1440),(1260,-960,2205)),0,0,70⟩
/-- Rotation entry 98 in the panel certificates modulo 181. -/
noncomputable def e181x98 : Entry := ⟨((960,315,2520),(1260,2280,-765),(2205,-1440,-660)),0,0,71⟩
/-- Rotation entry 99 in the panel certificates modulo 181. -/
noncomputable def e181x99 : Entry := ⟨((2205,-960,1260),(-1440,-315,2280),(660,2520,765)),0,0,72⟩
/-- Rotation entry 100 in the panel certificates modulo 181. -/
noncomputable def e181x100 : Entry :=
  ⟨((660,-765,2520),(-1440,-2280,-315),(2205,-1260,-960)),0,0,73⟩
/-- Rotation entry 101 in the panel certificates modulo 181. -/
noncomputable def e181x101 : Entry := ⟨((960,-2520,315),(-2205,-660,1440),(1260,765,2280)),0,0,75⟩
/-- Rotation entry 102 in the panel certificates modulo 181. -/
noncomputable def e181x102 : Entry := ⟨((1440,-315,2280),(-2205,-960,1260),(660,-2520,-765)),0,0,77⟩
/-- Rotation entry 103 in the panel certificates modulo 181. -/
noncomputable def e181x103 : Entry := ⟨((2205,1440,-660),(960,-315,2520),(1260,-2280,-765)),0,0,80⟩
/-- Rotation entry 104 in the panel certificates modulo 181. -/
noncomputable def e181x104 : Entry :=
  ⟨((-1260,-765,2280),(-2205,-660,-1440),(960,-2520,-315)),0,0,81⟩
/-- Rotation entry 105 in the panel certificates modulo 181. -/
noncomputable def e181x105 : Entry := ⟨((2205,1260,-960),(660,765,2520),(1440,-2280,315)),0,0,82⟩
/-- Rotation entry 106 in the panel certificates modulo 181. -/
noncomputable def e181x106 : Entry := ⟨((660,-765,-2520),(1440,2280,-315),(2205,-1260,960)),0,0,83⟩
/-- Rotation entry 107 in the panel certificates modulo 181. -/
noncomputable def e181x107 : Entry :=
  ⟨((2205,-660,-1440),(1260,-765,2280),(-960,-2520,-315)),0,0,84⟩
/-- Rotation entry 108 in the panel certificates modulo 181. -/
noncomputable def e181x108 : Entry := ⟨((2205,-960,-1260),(1440,315,2280),(-660,-2520,765)),0,0,86⟩
/-- Rotation entry 109 in the panel certificates modulo 181. -/
noncomputable def e181x109 : Entry :=
  ⟨((-765,-2280,-1260),(-2520,315,960),(-660,1440,-2205)),0,0,87⟩
/-- Rotation entry 110 in the panel certificates modulo 181. -/
noncomputable def e181x110 : Entry := ⟨((-765,-2520,660),(-1260,960,2205),(2280,-315,1440)),0,0,88⟩
/-- Rotation entry 111 in the panel certificates modulo 181. -/
noncomputable def e181x111 : Entry :=
  ⟨((-660,-2205,-1440),(765,1260,-2280),(-2520,960,-315)),0,0,90⟩
/-- Rotation entry 112 in the panel certificates modulo 181. -/
noncomputable def e181x112 : Entry := ⟨((660,-2205,-1440),(-765,1260,-2280),(2520,960,-315)),0,0,91⟩
/-- Rotation entry 113 in the panel certificates modulo 181. -/
noncomputable def e181x113 : Entry := ⟨((2280,1440,315),(765,-660,-2520),(1260,-2205,960)),0,0,92⟩
/-- Rotation entry 114 in the panel certificates modulo 181. -/
noncomputable def e181x114 : Entry := ⟨((765,-2520,660),(1260,960,2205),(-2280,-315,1440)),0,0,93⟩
/-- Rotation entry 115 in the panel certificates modulo 181. -/
noncomputable def e181x115 : Entry := ⟨((315,-2280,-1440),(2520,765,-660),(960,-1260,2205)),0,0,95⟩
/-- Rotation entry 116 in the panel certificates modulo 181. -/
noncomputable def e181x116 : Entry :=
  ⟨((315,-2520,960),(-2280,-765,-1260),(1440,-660,-2205)),0,0,96⟩
/-- Rotation entry 117 in the panel certificates modulo 181. -/
noncomputable def e181x117 : Entry := ⟨((2280,-1260,765),(315,-960,-2520),(-1440,-2205,660)),0,0,97⟩
/-- Rotation entry 118 in the panel certificates modulo 181. -/
noncomputable def e181x118 : Entry := ⟨((315,-1440,2280),(-2520,660,765),(960,2205,1260)),0,0,98⟩
/-- Rotation entry 119 in the panel certificates modulo 181. -/
noncomputable def e181x119 : Entry := ⟨((960,-2205,-1260),(2520,660,765),(315,1440,-2280)),0,0,99⟩
/-- Rotation entry 120 in the panel certificates modulo 181. -/
noncomputable def e181x120 : Entry :=
  ⟨((-2280,-1260,765),(-315,-960,-2520),(1440,-2205,660)),0,0,100⟩
/-- Rotation entry 121 in the panel certificates modulo 181. -/
noncomputable def e181x121 : Entry := ⟨((1440,660,2205),(-2280,765,1260),(-315,-2520,960)),0,0,101⟩
/-- Rotation entry 122 in the panel certificates modulo 181. -/
noncomputable def e181x122 : Entry :=
  ⟨((-315,-2280,-1440),(-2520,765,-660),(-960,-1260,2205)),0,0,102⟩
/-- Rotation entry 123 in the panel certificates modulo 181. -/
noncomputable def e181x123 : Entry := ⟨((900,-660,-2475),(-660,2475,-900),(2475,900,660)),0,0,103⟩
/-- Rotation entry 124 in the panel certificates modulo 181. -/
noncomputable def e181x124 : Entry := ⟨((900,-2475,660),(2475,660,-900),(660,900,2475)),0,0,104⟩
/-- Rotation entry 125 in the panel certificates modulo 181. -/
noncomputable def e181x125 : Entry := ⟨((-900,-2475,660),(-2475,660,-900),(-660,900,2475)),0,0,105⟩
/-- Rotation entry 126 in the panel certificates modulo 181. -/
noncomputable def e181x126 : Entry :=
  ⟨((2340,-675,-1200),(1200,2160,1125),(675,-1500,2160)),0,0,108⟩
/-- Rotation entry 127 in the panel certificates modulo 181. -/
noncomputable def e181x127 : Entry :=
  ⟨((675,-2160,-1500),(-2340,-1200,675),(-1200,1125,-2160)),0,0,109⟩
/-- Rotation entry 128 in the panel certificates modulo 181. -/
noncomputable def e181x128 : Entry := ⟨((675,-1200,2340),(1500,2160,675),(-2160,1125,1200)),0,0,110⟩
/-- Rotation entry 129 in the panel certificates modulo 181. -/
noncomputable def e181x129 : Entry :=
  ⟨((-675,-1200,2340),(-2160,-1125,-1200),(1500,-2160,-675)),0,0,111⟩
/-- Rotation entry 130 in the panel certificates modulo 181. -/
noncomputable def e181x130 : Entry :=
  ⟨((-675,-2160,-1500),(-2340,1200,-675),(1200,1125,-2160)),0,0,112⟩
/-- Rotation entry 131 in the panel certificates modulo 181. -/
noncomputable def e181x131 : Entry :=
  ⟨((1125,-2160,-1200),(-1200,675,-2340),(-2160,-1500,675)),0,0,115⟩
/-- Rotation entry 132 in the panel certificates modulo 181. -/
noncomputable def e181x132 : Entry :=
  ⟨((2160,-675,-1500),(-1125,1200,-2160),(-1200,-2340,-675)),0,0,116⟩
/-- Rotation entry 133 in the panel certificates modulo 181. -/
noncomputable def e181x133 : Entry :=
  ⟨((-2160,-675,-1500),(-1125,-1200,2160),(1200,-2340,-675)),0,0,117⟩
/-- Rotation entry 134 in the panel certificates modulo 181. -/
noncomputable def e181x134 : Entry :=
  ⟨((-1125,-2160,-1200),(1200,675,-2340),(2160,-1500,675)),0,0,118⟩
/-- Rotation entry 135 in the panel certificates modulo 181. -/
noncomputable def e181x135 : Entry := ⟨((-660,-2475,-900),(-900,-660,2475),(2475,-900,660)),0,0,119⟩
/-- Rotation entry 136 in the panel certificates modulo 181. -/
noncomputable def e181x136 : Entry := ⟨((900,-2475,-660),(-2475,-660,-900),(660,900,-2475)),0,0,120⟩
/-- Rotation entry 137 in the panel certificates modulo 181. -/
noncomputable def e181x137 : Entry := ⟨((2475,-660,-900),(900,2475,660),(660,-900,2475)),0,0,121⟩
/-- Rotation entry 138 in the panel certificates modulo 181. -/
noncomputable def e181x138 : Entry := ⟨((660,-2475,-900),(-900,660,-2475),(-2475,-900,660)),0,0,122⟩
/-- Rotation entry 139 in the panel certificates modulo 181. -/
noncomputable def e181x139 : Entry :=
  ⟨((-1125,-1200,-2160),(-2160,-675,1500),(1200,-2340,675)),0,0,123⟩
/-- Rotation entry 140 in the panel certificates modulo 181. -/
noncomputable def e181x140 : Entry :=
  ⟨((1200,-675,-2340),(-1125,2160,-1200),(2160,1500,675)),0,0,125⟩
/-- Rotation entry 141 in the panel certificates modulo 181. -/
noncomputable def e181x141 : Entry :=
  ⟨((1125,-1200,-2160),(2160,-675,1500),(-1200,-2340,675)),0,0,126⟩
/-- Rotation entry 142 in the panel certificates modulo 181. -/
noncomputable def e181x142 : Entry := ⟨((1200,-2160,1125),(2340,675,-1200),(675,1500,2160)),0,0,127⟩
/-- Rotation entry 143 in the panel certificates modulo 181. -/
noncomputable def e181x143 : Entry :=
  ⟨((2160,-1200,-1125),(675,2340,-1200),(-1500,-675,-2160)),0,0,128⟩
/-- Rotation entry 144 in the panel certificates modulo 181. -/
noncomputable def e181x144 : Entry :=
  ⟨((675,-2160,1500),(-2340,-1200,-675),(1200,-1125,-2160)),0,0,131⟩
/-- Rotation entry 145 in the panel certificates modulo 181. -/
noncomputable def e181x145 : Entry :=
  ⟨((-2160,-1200,-1125),(-1500,675,2160),(675,-2340,1200)),0,0,133⟩
/-- Rotation entry 146 in the panel certificates modulo 181. -/
noncomputable def e181x146 : Entry :=
  ⟨((-1200,-2160,1125),(-2340,675,-1200),(-675,1500,2160)),0,0,134⟩
/-- Rotation entry 147 in the panel certificates modulo 181. -/
noncomputable def e181x147 : Entry :=
  ⟨((-555,-2340,-1260),(-2340,-180,1365),(1260,-1365,1980)),0,0,135⟩
/-- Rotation entry 148 in the panel certificates modulo 181. -/
noncomputable def e181x148 : Entry :=
  ⟨((1260,-1980,-1365),(-2340,-1365,-180),(555,-1260,2340)),0,0,137⟩
/-- Rotation entry 149 in the panel certificates modulo 181. -/
noncomputable def e181x149 : Entry :=
  ⟨((555,-2340,-1260),(-1260,-1365,1980),(2340,-180,1365)),0,0,138⟩
/-- Rotation entry 150 in the panel certificates modulo 181. -/
noncomputable def e181x150 : Entry :=
  ⟨((1365,-2340,-180),(-1260,-555,-2340),(1980,1260,-1365)),0,0,139⟩
/-- Rotation entry 151 in the panel certificates modulo 181. -/
noncomputable def e181x151 : Entry :=
  ⟨((-180,-2340,-1365),(-1365,1260,-1980),(2340,555,-1260)),0,0,140⟩
/-- Rotation entry 152 in the panel certificates modulo 181. -/
noncomputable def e181x152 : Entry :=
  ⟨((1980,1365,1260),(-1365,-180,2340),(1260,-2340,555)),0,0,143⟩
/-- Rotation entry 153 in the panel certificates modulo 181. -/
noncomputable def e181x153 : Entry :=
  ⟨((180,-2340,-1365),(1365,1260,-1980),(-2340,555,-1260)),0,0,145⟩
/-- Rotation entry 154 in the panel certificates modulo 181. -/
noncomputable def e181x154 : Entry :=
  ⟨((1260,-555,-2340),(-1365,-2340,-180),(1980,-1260,1365)),0,0,146⟩
/-- Rotation entry 155 in the panel certificates modulo 181. -/
noncomputable def e181x155 : Entry :=
  ⟨((1260,-555,2340),(-1980,1260,1365),(1365,2340,-180)),0,0,148⟩
/-- Rotation entry 156 in the panel certificates modulo 181. -/
noncomputable def e181x156 : Entry :=
  ⟨((180,-1365,-2340),(-2340,-1260,555),(1365,-1980,1260)),0,0,151⟩
/-- Rotation entry 157 in the panel certificates modulo 181. -/
noncomputable def e181x157 : Entry :=
  ⟨((1365,-2340,180),(-1980,-1260,-1365),(-1260,-555,2340)),0,0,153⟩
/-- Rotation entry 158 in the panel certificates modulo 181. -/
noncomputable def e181x158 : Entry :=
  ⟨((2340,555,1260),(1365,-1260,-1980),(-180,-2340,1365)),0,0,154⟩
/-- Rotation entry 159 in the panel certificates modulo 181. -/
noncomputable def e181x159 : Entry := ⟨((555,-2340,1260),(-2340,180,1365),(1260,1365,1980)),0,0,156⟩
/-- Rotation entry 160 in the panel certificates modulo 181. -/
noncomputable def e181x160 : Entry :=
  ⟨((-555,-2340,1260),(2340,180,1365),(-1260,1365,1980)),0,0,157⟩
/-- Rotation entry 161 in the panel certificates modulo 181. -/
noncomputable def e181x161 : Entry :=
  ⟨((-555,-1260,-2340),(-1260,-1980,1365),(2340,-1365,180)),0,0,158⟩
/-- Rotation entry 162 in the panel certificates modulo 181. -/
noncomputable def e181x162 : Entry := ⟨((1620,-765,2040),(765,2580,360),(-2040,360,1755)),0,0,159⟩
/-- Rotation entry 163 in the panel certificates modulo 181. -/
noncomputable def e181x163 : Entry :=
  ⟨((2580,-765,360),(765,1620,-2040),(-360,-2040,-1755)),0,0,160⟩
/-- Rotation entry 164 in the panel certificates modulo 181. -/
noncomputable def e181x164 : Entry :=
  ⟨((-765,-2040,-1620),(360,-1755,2040),(2580,-360,-765)),0,0,161⟩
/-- Rotation entry 165 in the panel certificates modulo 181. -/
noncomputable def e181x165 : Entry :=
  ⟨((2040,-1755,360),(-765,-360,2580),(-1620,-2040,-765)),0,0,162⟩
/-- Rotation entry 166 in the panel certificates modulo 181. -/
noncomputable def e181x166 : Entry :=
  ⟨((-2040,-1755,360),(765,-360,2580),(1620,-2040,-765)),0,0,163⟩
/-- Rotation entry 167 in the panel certificates modulo 181. -/
noncomputable def e181x167 : Entry := ⟨((2580,360,765),(360,1755,-2040),(765,-2040,-1620)),0,0,164⟩
/-- Rotation entry 168 in the panel certificates modulo 181. -/
noncomputable def e181x168 : Entry :=
  ⟨((360,-2040,-1755),(-2580,-765,360),(765,-1620,2040)),0,0,165⟩
/-- Rotation entry 169 in the panel certificates modulo 181. -/
noncomputable def e181x169 : Entry := ⟨((1620,765,-2040),(2040,360,1755),(765,-2580,-360)),0,0,166⟩
/-- Rotation entry 170 in the panel certificates modulo 181. -/
noncomputable def e181x170 : Entry := ⟨((765,-2580,360),(1620,765,2040),(-2040,-360,1755)),0,0,167⟩
/-- Rotation entry 171 in the panel certificates modulo 181. -/
noncomputable def e181x171 : Entry := ⟨((-1620,-2040,765),(765,360,2580),(2040,-1755,-360)),0,0,168⟩
/-- Rotation entry 172 in the panel certificates modulo 181. -/
noncomputable def e181x172 : Entry :=
  ⟨((1620,-2040,765),(-765,360,2580),(-2040,-1755,-360)),0,0,169⟩
/-- Rotation entry 173 in the panel certificates modulo 181. -/
noncomputable def e181x173 : Entry := ⟨((-765,-2580,360),(-1620,765,2040),(2040,-360,1755)),0,0,170⟩
/-- Rotation entry 174 in the panel certificates modulo 181. -/
noncomputable def e181x174 : Entry :=
  ⟨((1755,-2040,360),(-360,-765,-2580),(2040,1620,-765)),0,0,171⟩
/-- Rotation entry 175 in the panel certificates modulo 181. -/
noncomputable def e181x175 : Entry :=
  ⟨((360,-2580,-765),(2040,765,-1620),(-1755,360,-2040)),0,0,172⟩
/-- Rotation entry 176 in the panel certificates modulo 181. -/
noncomputable def e181x176 : Entry :=
  ⟨((2040,-765,-1620),(-1755,-360,-2040),(360,2580,-765)),0,0,174⟩
/-- Rotation entry 177 in the panel certificates modulo 181. -/
noncomputable def e181x177 : Entry :=
  ⟨((1755,-360,-2040),(-2040,-765,-1620),(360,-2580,765)),0,0,175⟩
/-- Rotation entry 178 in the panel certificates modulo 181. -/
noncomputable def e181x178 : Entry :=
  ⟨((-360,-2580,-765),(-2040,765,-1620),(1755,360,-2040)),0,0,177⟩
/-- Rotation entry 179 in the panel certificates modulo 181. -/
noncomputable def e181x179 : Entry :=
  ⟨((360,-765,-2580),(-1755,-2040,360),(2040,-1620,765)),0,0,178⟩
/-- Rotation entry 180 in the panel certificates modulo 181. -/
noncomputable def e181x180 : Entry :=
  ⟨((-360,-2040,1755),(-765,-1620,-2040),(2580,-765,-360)),0,0,179⟩
/-- Rotation entry 181 in the panel certificates modulo 181. -/
noncomputable def e181x181 : Entry := ⟨((2580,-360,765),(765,2040,-1620),(360,-1755,-2040)),0,0,180⟩
/-- Rotation entry 182 in the panel certificates modulo 181. -/
noncomputable def e181x182 : Entry :=
  ⟨((1705,1090,-1810),(-710,-1895,-1810),(1990,-1610,905)),2,0,12⟩
/-- Rotation entry 183 in the panel certificates modulo 181. -/
noncomputable def e181x183 : Entry := ⟨((1990,745,-1690),(455,2210,1510),(1790,-1390,1495)),2,0,19⟩
/-- Rotation entry 184 in the panel certificates modulo 181. -/
noncomputable def e181x184 : Entry := ⟨((2450,425,1090),(-1150,410,2425),(215,-2650,550)),2,0,26⟩
/-- Rotation entry 185 in the panel certificates modulo 181. -/
noncomputable def e181x185 : Entry := ⟨((1930,-1790,665),(-410,535,2630),(-1865,-1970,110)),2,0,36⟩
/-- Rotation entry 186 in the panel certificates modulo 181. -/
noncomputable def e181x186 : Entry := ⟨((1015,-2030,1490),(2470,490,-1015),(490,1735,2030)),2,0,44⟩
/-- Rotation entry 187 in the panel certificates modulo 181. -/
noncomputable def e181x187 : Entry :=
  ⟨((1790,-1690,-1145),(1610,2105,-590),(-1255,290,-2390)),2,0,49⟩
/-- Rotation entry 188 in the panel certificates modulo 181. -/
noncomputable def e181x188 : Entry :=
  ⟨((-410,-2375,1250),(-1250,-950,-2215),(-2375,910,950)),2,0,55⟩
/-- Rotation entry 189 in the panel certificates modulo 181. -/
noncomputable def e181x189 : Entry :=
  ⟨((1690,-290,2105),(1790,-1255,-1610),(-1145,-2390,590)),2,0,57⟩
/-- Rotation entry 190 in the panel certificates modulo 181. -/
noncomputable def e181x190 : Entry := ⟨((935,-2410,-830),(-310,770,-2585),(-2530,-985,10)),2,0,74⟩
/-- Rotation entry 191 in the panel certificates modulo 181. -/
noncomputable def e181x191 : Entry :=
  ⟨((2390,590,-1145),(-1255,1610,-1790),(-290,-2105,-1690)),2,0,76⟩
/-- Rotation entry 192 in the panel certificates modulo 181. -/
noncomputable def e181x192 : Entry :=
  ⟨((745,-2210,-1390),(1690,1510,-1495),(1990,-455,1790)),2,0,78⟩
/-- Rotation entry 193 in the panel certificates modulo 181. -/
noncomputable def e181x193 : Entry := ⟨((-1510,-2215,430),(-2135,1570,590),(730,10,2615)),2,0,79⟩
/-- Rotation entry 194 in the panel certificates modulo 181. -/
noncomputable def e181x194 : Entry := ⟨((-935,-830,-2410),(2530,10,-985),(310,-2585,770)),2,0,85⟩
/-- Rotation entry 195 in the panel certificates modulo 181. -/
noncomputable def e181x195 : Entry := ⟨((2450,215,1150),(-1090,-550,2425),(425,-2650,-410)),2,0,89⟩
/-- Rotation entry 196 in the panel certificates modulo 181. -/
noncomputable def e181x196 : Entry :=
  ⟨((-215,-2390,-1270),(-1790,-830,1865),(-2030,985,-1510)),2,0,106⟩
/-- Rotation entry 197 in the panel certificates modulo 181. -/
noncomputable def e181x197 : Entry := ⟨((-215,-2030,1790),(-2390,985,830),(1270,1510,1865)),2,0,107⟩
/-- Rotation entry 198 in the panel certificates modulo 181. -/
noncomputable def e181x198 : Entry :=
  ⟨((1790,215,-2030),(-1865,1270,-1510),(-830,-2390,-985)),2,0,124⟩
/-- Rotation entry 199 in the panel certificates modulo 181. -/
noncomputable def e181x199 : Entry :=
  ⟨((1270,-1865,-1510),(-2390,-830,-985),(-215,-1790,2030)),2,0,129⟩
/-- Rotation entry 200 in the panel certificates modulo 181. -/
noncomputable def e181x200 : Entry :=
  ⟨((535,-2270,-1390),(-1130,1090,-2215),(2410,1015,-730)),2,0,130⟩
/-- Rotation entry 201 in the panel certificates modulo 181. -/
noncomputable def e181x201 : Entry := ⟨((770,-2410,985),(-310,935,2530),(2585,830,10)),2,0,136⟩
/-- Rotation entry 202 in the panel certificates modulo 181. -/
noncomputable def e181x202 : Entry :=
  ⟨((-590,-2615,-430),(-2135,730,-1510),(1570,10,-2215)),2,0,141⟩
/-- Rotation entry 203 in the panel certificates modulo 181. -/
noncomputable def e181x203 : Entry := ⟨((830,-10,-2585),(-2410,-985,-770),(935,-2530,310)),2,0,142⟩
/-- Rotation entry 204 in the panel certificates modulo 181. -/
noncomputable def e181x204 : Entry :=
  ⟨((-250,-2650,535),(-1225,590,2350),(-2410,-25,-1250)),2,0,144⟩
/-- Rotation entry 205 in the panel certificates modulo 181. -/
noncomputable def e181x205 : Entry := ⟨((2135,-1510,730),(590,-430,-2615),(-1570,-2215,10)),2,0,147⟩
/-- Rotation entry 206 in the panel certificates modulo 181. -/
noncomputable def e181x206 : Entry := ⟨((2615,590,430),(10,1570,-2215),(730,-2135,-1510)),2,0,152⟩
/-- Rotation entry 207 in the panel certificates modulo 181. -/
noncomputable def e181x207 : Entry :=
  ⟨((-250,-2410,1225),(-535,1250,2350),(-2650,-25,-590)),2,0,176⟩
/-- Rotation entry 208 in the panel certificates modulo 181. -/
noncomputable def e181x208 : Entry := ⟨((590,-25,2650),(-1225,-2410,250),(2350,-1250,-535)),2,0,182⟩
/-- Rotation entry 209 in the panel certificates modulo 181. -/
noncomputable def e181x209 : Entry :=
  ⟨((1416,-1512,1755),(-837,1584,2040),(-2160,-1605,360)),0,1,30⟩
/-- Rotation entry 210 in the panel certificates modulo 181. -/
noncomputable def e181x210 : Entry := ⟨((2133,-756,1500),(-1620,-285,2160),(444,2592,675)),0,1,42⟩
/-- Rotation entry 211 in the panel certificates modulo 181. -/
noncomputable def e181x211 : Entry := ⟨((984,-963,2340),(-765,2280,1260),(-2412,-1116,555)),0,1,94⟩
/-- Rotation entry 212 in the panel certificates modulo 181. -/
noncomputable def e181x212 : Entry :=
  ⟨((-675,-1500,2160),(1152,1836,1635),(2364,-1323,-180)),0,1,113⟩
/-- Rotation entry 213 in the panel certificates modulo 181. -/
noncomputable def e181x213 : Entry :=
  ⟨((-1500,-675,2160),(-2133,-444,-1620),(756,-2592,-285)),0,1,114⟩
/-- Rotation entry 214 in the panel certificates modulo 181. -/
noncomputable def e181x214 : Entry := ⟨((675,-1200,-2340),(2496,1053,180),(828,-2196,1365)),0,1,132⟩
/-- Rotation entry 215 in the panel certificates modulo 181. -/
noncomputable def e181x215 : Entry := ⟨((1827,-1764,960),(336,1548,2205),(1980,1365,-1260)),0,1,149⟩
/-- Rotation entry 216 in the panel certificates modulo 181. -/
noncomputable def e181x216 : Entry :=
  ⟨((-180,-1365,-2340),(-2496,-828,675),(1053,-2196,1200)),0,1,150⟩
/-- Rotation entry 217 in the panel certificates modulo 181. -/
noncomputable def e181x217 : Entry := ⟨((-396,-2403,1200),(-555,1260,2340),(2628,-96,675)),0,1,155⟩
/-- Rotation entry 218 in the panel certificates modulo 181. -/
noncomputable def e181x218 : Entry :=
  ⟨((-2040,-1620,-765),(-1341,612,2280),(1188,-2091,1260)),0,1,173⟩
/-- Rotation entry 219 in the panel certificates modulo 181. -/
noncomputable def e181x219 : Entry :=
  ⟨((1635,-2160,180),(-1836,-1500,-1323),(1152,675,-2364)),0,2,30⟩
/-- Rotation entry 220 in the panel certificates modulo 181. -/
noncomputable def e181x220 : Entry :=
  ⟨((2277,1200,-864),(-336,-1125,-2448),(1440,-2160,795)),0,2,42⟩
/-- Rotation entry 221 in the panel certificates modulo 181. -/
noncomputable def e181x221 : Entry :=
  ⟨((1008,-960,-2331),(-2520,-315,-960),(-69,-2520,1008)),0,2,94⟩
/-- Rotation entry 222 in the panel certificates modulo 181. -/
noncomputable def e181x222 : Entry :=
  ⟨((-1944,-1605,1008),(1467,-360,2256),(1200,-2160,-1125)),0,2,113⟩
/-- Rotation entry 223 in the panel certificates modulo 181. -/
noncomputable def e181x223 : Entry := ⟨((2628,-555,-396),(675,2340,1200),(-96,1260,-2403)),0,2,114⟩
/-- Rotation entry 224 in the panel certificates modulo 181. -/
noncomputable def e181x224 : Entry :=
  ⟨((1836,-1635,-1152),(1323,-180,2364),(1500,2160,-675)),0,2,132⟩
/-- Rotation entry 225 in the panel certificates modulo 181. -/
noncomputable def e181x225 : Entry :=
  ⟨((189,-1980,-1848),(-1980,-1365,1260),(-1848,1260,-1539)),0,2,149⟩
/-- Rotation entry 226 in the panel certificates modulo 181. -/
noncomputable def e181x226 : Entry := ⟨((2691,180,-312),(180,1365,2340),(312,-2340,1341)),0,2,150⟩
/-- Rotation entry 227 in the panel certificates modulo 181. -/
noncomputable def e181x227 : Entry :=
  ⟨((312,-180,2691),(-2340,-1365,180),(1341,-2340,-312)),0,2,155⟩
/-- Rotation entry 228 in the panel certificates modulo 181. -/
noncomputable def e181x228 : Entry :=
  ⟨((1755,-2040,-360),(-936,-360,-2523),(-1848,-1755,936)),0,2,173⟩
/-- Rotation entry 229 in the panel certificates modulo 181. -/
noncomputable def e181x229 : Entry :=
  ⟨((1635,-2160,180),(-1620,-1068,1899),(1440,1251,1932)),0,6,30⟩
/-- Rotation entry 230 in the panel certificates modulo 181. -/
noncomputable def e181x230 : Entry :=
  ⟨((180,-1899,1932),(-2160,1068,1251),(-1635,-1620,-1440)),0,6,42⟩
/-- Rotation entry 231 in the panel certificates modulo 181. -/
noncomputable def e181x231 : Entry := ⟨((1620,-612,2091),(-765,2280,1260),(2040,1341,-1188)),0,6,94⟩
/-- Rotation entry 232 in the panel certificates modulo 181. -/
noncomputable def e181x232 : Entry :=
  ⟨((1365,-828,-2196),(-180,2496,-1053),(-2340,-675,-1200)),0,6,113⟩
/-- Rotation entry 233 in the panel certificates modulo 181. -/
noncomputable def e181x233 : Entry :=
  ⟨((2160,-1200,1125),(795,-864,-2448),(-1440,-2277,336)),0,6,114⟩
/-- Rotation entry 234 in the panel certificates modulo 181. -/
noncomputable def e181x234 : Entry :=
  ⟨((2160,-1125,1200),(-1605,-1008,1944),(-360,-2256,-1467)),0,6,132⟩
/-- Rotation entry 235 in the panel certificates modulo 181. -/
noncomputable def e181x235 : Entry :=
  ⟨((1260,-2340,-555),(765,984,-2412),(-2280,-963,-1116)),0,6,149⟩
/-- Rotation entry 236 in the panel certificates modulo 181. -/
noncomputable def e181x236 : Entry := ⟨((675,96,-2628),(-1200,-2403,-396),(2340,-1260,555)),0,6,150⟩
/-- Rotation entry 237 in the panel certificates modulo 181. -/
noncomputable def e181x237 : Entry :=
  ⟨((-960,-1827,-1764),(-1260,1980,-1365),(2205,336,-1548)),0,6,155⟩
/-- Rotation entry 238 in the panel certificates modulo 181. -/
noncomputable def e181x238 : Entry :=
  ⟨((1620,-1173,-1836),(-765,1836,-1848),(2040,1620,765)),0,6,173⟩
/-- Rotation entry 239 in the panel certificates modulo 181. -/
noncomputable def e181x239 : Entry :=
  ⟨((-180,-2685,360),(-2160,360,1605),(-1635,-180,-2160)),0,0,38⟩
/-- Rotation entry 240 in the panel certificates modulo 181. -/
noncomputable def e181x240 : Entry := ⟨((660,-1440,-2205),(-2520,315,-960),(765,2280,-1260)),0,0,69⟩
/-- Rotation entry 241 in the panel certificates modulo 181. -/
noncomputable def e181x241 : Entry := ⟨((-2205,-960,-1260),(-1440,315,2280),(660,-2520,765)),0,0,79⟩
/-- Rotation entry 242 in the panel certificates modulo 181. -/
noncomputable def e181x242 : Entry :=
  ⟨((-2205,-660,-1440),(-1260,-765,2280),(960,-2520,-315)),0,0,81⟩
/-- Rotation entry 243 in the panel certificates modulo 181. -/
noncomputable def e181x243 : Entry :=
  ⟨((1260,-2205,960),(-2280,-1440,-315),(765,-660,-2520)),0,0,92⟩
/-- Rotation entry 244 in the panel certificates modulo 181. -/
noncomputable def e181x244 : Entry := ⟨((765,-2280,-1260),(2520,315,960),(660,1440,-2205)),0,0,94⟩
/-- Rotation entry 245 in the panel certificates modulo 181. -/
noncomputable def e181x245 : Entry :=
  ⟨((2160,-675,-1500),(1125,-1200,2160),(-1200,-2340,-675)),0,0,116⟩
/-- Rotation entry 246 in the panel certificates modulo 181. -/
noncomputable def e181x246 : Entry :=
  ⟨((2340,-1365,-180),(-1260,-1980,-1365),(555,1260,-2340)),0,0,136⟩
/-- Rotation entry 247 in the panel certificates modulo 181. -/
noncomputable def e181x247 : Entry :=
  ⟨((1365,-180,2340),(-1980,1365,1260),(1260,2340,-555)),0,0,142⟩
/-- Rotation entry 248 in the panel certificates modulo 181. -/
noncomputable def e181x248 : Entry :=
  ⟨((-1365,-2340,180),(1980,-1260,-1365),(1260,-555,2340)),0,0,148⟩
/-- Rotation entry 249 in the panel certificates modulo 181. -/
noncomputable def e181x249 : Entry :=
  ⟨((2340,-1260,555),(-180,-1365,-2340),(1365,1980,-1260)),0,0,150⟩
/-- Rotation entry 250 in the panel certificates modulo 181. -/
noncomputable def e181x250 : Entry := ⟨((2133,444,1620),(-756,2592,285),(1500,675,-2160)),0,1,114⟩
/-- Rotation entry 251 in the panel certificates modulo 181. -/
noncomputable def e181x251 : Entry :=
  ⟨((-1125,-1200,2160),(-1008,-1944,-1605),(2256,-1467,360)),0,1,117⟩
/-- Rotation entry 252 in the panel certificates modulo 181. -/
noncomputable def e181x252 : Entry :=
  ⟨((1467,-360,2256),(1944,1605,-1008),(-1200,2160,1125)),0,2,113⟩
/-- Rotation entry 253 in the panel certificates modulo 181. -/
noncomputable def e181x253 : Entry :=
  ⟨((-675,-2340,-1200),(2628,-555,-396),(96,-1260,2403)),0,2,114⟩
/-- Rotation entry 254 in the panel certificates modulo 181. -/
noncomputable def e181x254 : Entry := ⟨((1200,-2340,-675),(2403,1260,-96),(396,-555,2628)),0,2,117⟩
/-- Rotation entry 255 in the panel certificates modulo 181. -/
noncomputable def e181x255 : Entry :=
  ⟨((-1500,-2160,675),(-1836,1635,1152),(-1323,180,-2364)),0,2,132⟩
/-- Rotation entry 256 in the panel certificates modulo 181. -/
noncomputable def e181x256 : Entry :=
  ⟨((-1980,-1365,1260),(-189,1980,1848),(1848,-1260,1539)),0,2,149⟩
/-- Rotation entry 257 in the panel certificates modulo 181. -/
noncomputable def e181x257 : Entry :=
  ⟨((765,-2040,1620),(-2280,-1341,-612),(1260,-1188,-2091)),0,6,181⟩
/-- Rotation entry 258 in the panel certificates modulo 181. -/
noncomputable def e181x258 : Entry := ⟨((1810,905,1810),(1810,-1810,-905),(-905,-1810,1810)),3,0,0⟩
/-- Rotation entry 259 in the panel certificates modulo 181. -/
noncomputable def e181x259 : Entry := ⟨((0,0,2715),(-2172,1629,0),(1629,2172,0)),0,1,0⟩
/-- Rotation entry 260 in the panel certificates modulo 181. -/
noncomputable def e181x260 : Entry :=
  ⟨((-362,-2534,905),(1810,-905,-1810),(-1991,-362,-1810)),2,4,0⟩
/-- Rotation entry 261 in the panel certificates modulo 181. -/
noncomputable def e181x261 : Entry := ⟨((-1991,-1810,362),(-362,905,2534),(1810,-1810,905)),4,2,0⟩
/-- Rotation entry 262 in the panel certificates modulo 181. -/
noncomputable def e181x262 : Entry :=
  ⟨((-1440,-1620,1635),(795,-2160,-1440),(2160,-285,1620)),0,0,21⟩
/-- Rotation entry 263 in the panel certificates modulo 181. -/
noncomputable def e181x263 : Entry :=
  ⟨((2160,-1620,-285),(-1440,-1635,-1620),(795,1440,-2160)),0,0,25⟩
/-- Rotation entry 264 in the panel certificates modulo 181. -/
noncomputable def e181x264 : Entry := ⟨((-2160,-1605,360),(-1635,2160,-180),(180,360,2685)),0,0,30⟩
/-- Rotation entry 265 in the panel certificates modulo 181. -/
noncomputable def e181x265 : Entry := ⟨((1635,-1440,1620),(1440,-795,-2160),(1620,2160,285)),0,0,34⟩
/-- Rotation entry 266 in the panel certificates modulo 181. -/
noncomputable def e181x266 : Entry :=
  ⟨((1620,-2160,-285),(-1440,-795,-2160),(1635,1440,-1620)),0,0,39⟩
/-- Rotation entry 267 in the panel certificates modulo 181. -/
noncomputable def e181x267 : Entry :=
  ⟨((-180,-2160,-1635),(360,1605,-2160),(-2685,360,-180)),0,0,46⟩
/-- Rotation entry 268 in the panel certificates modulo 181. -/
noncomputable def e181x268 : Entry := ⟨((360,-2160,1605),(2685,180,-360),(180,1635,2160)),0,0,49⟩
/-- Rotation entry 269 in the panel certificates modulo 181. -/
noncomputable def e181x269 : Entry :=
  ⟨((180,-2160,1635),(360,-1605,-2160),(-2685,-360,-180)),0,0,52⟩
/-- Rotation entry 270 in the panel certificates modulo 181. -/
noncomputable def e181x270 : Entry := ⟨((0,-2700,285),(0,285,2700),(-2715,0,0)),0,0,53⟩
/-- Rotation entry 271 in the panel certificates modulo 181. -/
noncomputable def e181x271 : Entry := ⟨((960,-2205,1260),(2520,660,-765),(-315,-1440,-2280)),0,0,57⟩
/-- Rotation entry 272 in the panel certificates modulo 181. -/
noncomputable def e181x272 : Entry :=
  ⟨((315,-2280,1440),(960,-1260,-2205),(-2520,-765,-660)),0,0,61⟩
/-- Rotation entry 273 in the panel certificates modulo 181. -/
noncomputable def e181x273 : Entry := ⟨((-765,-660,2520),(1260,2205,960),(-2280,1440,-315)),0,0,67⟩
/-- Rotation entry 274 in the panel certificates modulo 181. -/
noncomputable def e181x274 : Entry := ⟨((960,-315,2520),(2205,1440,-660),(-1260,2280,765)),0,0,80⟩
/-- Rotation entry 275 in the panel certificates modulo 181. -/
noncomputable def e181x275 : Entry := ⟨((-315,-1440,2280),(2520,660,765),(-960,2205,1260)),0,0,99⟩
/-- Rotation entry 276 in the panel certificates modulo 181. -/
noncomputable def e181x276 : Entry :=
  ⟨((675,-2160,-1500),(2340,1200,-675),(-1200,1125,-2160)),0,0,109⟩
/-- Rotation entry 277 in the panel certificates modulo 181. -/
noncomputable def e181x277 : Entry :=
  ⟨((2340,-1200,675),(-675,-2160,-1500),(-1200,-1125,2160)),0,0,112⟩
/-- Rotation entry 278 in the panel certificates modulo 181. -/
noncomputable def e181x278 : Entry :=
  ⟨((1125,-1200,2160),(2160,-675,-1500),(1200,2340,675)),0,0,116⟩
/-- Rotation entry 279 in the panel certificates modulo 181. -/
noncomputable def e181x279 : Entry :=
  ⟨((-1125,-1200,2160),(-2160,-675,-1500),(-1200,2340,675)),0,0,117⟩
/-- Rotation entry 280 in the panel certificates modulo 181. -/
noncomputable def e181x280 : Entry := ⟨((675,1500,2160),(2340,675,-1200),(1200,-2160,1125)),0,0,127⟩
/-- Rotation entry 281 in the panel certificates modulo 181. -/
noncomputable def e181x281 : Entry :=
  ⟨((1200,1125,2160),(-2340,1200,675),(-675,-2160,1500)),0,0,130⟩
/-- Rotation entry 282 in the panel certificates modulo 181. -/
noncomputable def e181x282 : Entry :=
  ⟨((1260,-1980,1365),(555,-1260,-2340),(2340,1365,-180)),0,0,155⟩
/-- Rotation entry 283 in the panel certificates modulo 181. -/
noncomputable def e181x283 : Entry :=
  ⟨((2340,180,1365),(1260,-1365,-1980),(-555,-2340,1260)),0,0,157⟩
/-- Rotation entry 284 in the panel certificates modulo 181. -/
noncomputable def e181x284 : Entry :=
  ⟨((-1260,-1980,1365),(-555,-1260,-2340),(-2340,1365,-180)),0,0,158⟩
/-- Rotation entry 285 in the panel certificates modulo 181. -/
noncomputable def e181x285 : Entry :=
  ⟨((360,-1755,2040),(-765,-2040,-1620),(-2580,360,765)),0,0,161⟩
/-- Rotation entry 286 in the panel certificates modulo 181. -/
noncomputable def e181x286 : Entry := ⟨((-1620,-765,2040),(-765,2580,360),(2040,360,1755)),0,0,166⟩
/-- Rotation entry 287 in the panel certificates modulo 181. -/
noncomputable def e181x287 : Entry :=
  ⟨((1990,-1610,905),(-710,-1895,-1810),(1705,1090,-1810)),2,0,12⟩
/-- Rotation entry 288 in the panel certificates modulo 181. -/
noncomputable def e181x288 : Entry := ⟨((1790,-1390,1495),(-1990,-745,1690),(455,2210,1510)),2,0,19⟩
/-- Rotation entry 289 in the panel certificates modulo 181. -/
noncomputable def e181x289 : Entry :=
  ⟨((2210,-1510,-455),(745,1690,-1990),(-1390,-1495,-1790)),2,0,23⟩
/-- Rotation entry 290 in the panel certificates modulo 181. -/
noncomputable def e181x290 : Entry := ⟨((1690,-1145,1790),(-2105,-590,1610),(290,2390,1255)),2,0,29⟩
/-- Rotation entry 291 in the panel certificates modulo 181. -/
noncomputable def e181x291 : Entry := ⟨((-470,-1610,2135),(-665,2170,1490),(2590,265,770)),2,0,32⟩
/-- Rotation entry 292 in the panel certificates modulo 181. -/
noncomputable def e181x292 : Entry := ⟨((1930,-1865,410),(-665,-110,2630),(1790,1970,535)),2,0,62⟩
/-- Rotation entry 293 in the panel certificates modulo 181. -/
noncomputable def e181x293 : Entry :=
  ⟨((-1970,-1790,-535),(110,665,-2630),(1865,-1930,-410)),2,0,69⟩
/-- Rotation entry 294 in the panel certificates modulo 181. -/
noncomputable def e181x294 : Entry := ⟨((2650,-425,410),(215,2450,1150),(-550,-1090,2425)),2,0,82⟩
/-- Rotation entry 295 in the panel certificates modulo 181. -/
noncomputable def e181x295 : Entry :=
  ⟨((-665,-1430,2210),(-1430,2110,935),(-2210,-935,-1270)),2,0,83⟩
/-- Rotation entry 296 in the panel certificates modulo 181. -/
noncomputable def e181x296 : Entry := ⟨((665,-910,2470),(-2470,665,910),(-910,-2470,-665)),2,0,103⟩
/-- Rotation entry 297 in the panel certificates modulo 181. -/
noncomputable def e181x297 : Entry :=
  ⟨((-1790,-830,1865),(-215,-2390,-1270),(2030,-985,1510)),2,0,106⟩
/-- Rotation entry 298 in the panel certificates modulo 181. -/
noncomputable def e181x298 : Entry :=
  ⟨((1090,-1895,1610),(1705,-710,-1990),(1810,1810,905)),2,0,149⟩
/-- Rotation entry 299 in the panel certificates modulo 181. -/
noncomputable def e181x299 : Entry :=
  ⟨((-25,-2650,-590),(-2410,-250,1225),(1250,-535,2350)),2,0,169⟩
/-- Rotation entry 300 in the panel certificates modulo 181. -/
noncomputable def e181x300 : Entry :=
  ⟨((-2185,-1330,910),(-70,1610,2185),(1610,-1735,1330)),2,0,174⟩
/-- Rotation entry 301 in the panel certificates modulo 181. -/
noncomputable def e181x301 : Entry :=
  ⟨((1705,-1810,-1090),(1990,905,1610),(-710,-1810,1895)),4,0,10⟩
/-- Rotation entry 302 in the panel certificates modulo 181. -/
noncomputable def e181x302 : Entry :=
  ⟨((-1610,-1990,905),(-1090,1705,1810),(1895,-710,1810)),4,0,12⟩
/-- Rotation entry 303 in the panel certificates modulo 181. -/
noncomputable def e181x303 : Entry :=
  ⟨((-550,-215,2650),(-1090,-2450,-425),(2425,-1150,410)),4,0,19⟩
/-- Rotation entry 304 in the panel certificates modulo 181. -/
noncomputable def e181x304 : Entry := ⟨((2665,-490,170),(290,670,-2615),(-430,-2585,-710)),4,0,23⟩
/-- Rotation entry 305 in the panel certificates modulo 181. -/
noncomputable def e181x305 : Entry :=
  ⟨((2135,-470,-1610),(1490,-665,2170),(-770,-2590,-265)),4,0,26⟩
/-- Rotation entry 306 in the panel certificates modulo 181. -/
noncomputable def e181x306 : Entry :=
  ⟨((2590,-250,-775),(-250,2215,-1550),(-775,-1550,-2090)),4,0,29⟩
/-- Rotation entry 307 in the panel certificates modulo 181. -/
noncomputable def e181x307 : Entry := ⟨((1690,-1990,-745),(1495,1790,-1390),(1510,455,2210)),4,0,32⟩
/-- Rotation entry 308 in the panel certificates modulo 181. -/
noncomputable def e181x308 : Entry :=
  ⟨((-490,-2030,1735),(-1015,-1490,-2030),(-2470,1015,490)),4,0,37⟩
/-- Rotation entry 309 in the panel certificates modulo 181. -/
noncomputable def e181x309 : Entry := ⟨((2590,-265,770),(-470,1610,2135),(-665,-2170,1490)),4,0,42⟩
/-- Rotation entry 310 in the panel certificates modulo 181. -/
noncomputable def e181x310 : Entry :=
  ⟨((410,-2630,535),(1865,-110,-1970),(-1930,-665,-1790)),4,0,44⟩
/-- Rotation entry 311 in the panel certificates modulo 181. -/
noncomputable def e181x311 : Entry := ⟨((455,-1790,1990),(2210,1390,745),(-1510,1495,1690)),4,0,55⟩
/-- Rotation entry 312 in the panel certificates modulo 181. -/
noncomputable def e181x312 : Entry :=
  ⟨((-910,-2375,-950),(-950,1250,-2215),(2375,-410,-1250)),4,0,69⟩
/-- Rotation entry 313 in the panel certificates modulo 181. -/
noncomputable def e181x313 : Entry := ⟨((410,-1865,1930),(-535,-1970,-1790),(-2630,110,665)),4,0,74⟩
/-- Rotation entry 314 in the panel certificates modulo 181. -/
noncomputable def e181x314 : Entry :=
  ⟨((745,-1390,2210),(-1990,-1790,-455),(-1690,1495,1510)),4,0,75⟩
/-- Rotation entry 315 in the panel certificates modulo 181. -/
noncomputable def e181x315 : Entry := ⟨((-310,-2585,-770),(-2530,10,985),(935,-830,2410)),4,0,78⟩
/-- Rotation entry 316 in the panel certificates modulo 181. -/
noncomputable def e181x316 : Entry := ⟨((2135,-590,1570),(730,2615,-10),(-1510,430,2215)),4,0,82⟩
/-- Rotation entry 317 in the panel certificates modulo 181. -/
noncomputable def e181x317 : Entry :=
  ⟨((2390,-590,-1145),(-1255,-1610,-1790),(290,-2105,1690)),4,0,83⟩
/-- Rotation entry 318 in the panel certificates modulo 181. -/
noncomputable def e181x318 : Entry := ⟨((1990,455,1790),(-1690,1510,1495),(-745,-2210,1390)),4,0,85⟩
/-- Rotation entry 319 in the panel certificates modulo 181. -/
noncomputable def e181x319 : Entry :=
  ⟨((1865,-1790,-830),(-1270,-215,-2390),(-1510,-2030,985)),4,0,103⟩
/-- Rotation entry 320 in the panel certificates modulo 181. -/
noncomputable def e181x320 : Entry :=
  ⟨((985,-1510,2030),(-2390,-1270,215),(-830,1865,1790)),4,0,106⟩
/-- Rotation entry 321 in the panel certificates modulo 181. -/
noncomputable def e181x321 : Entry :=
  ⟨((665,-470,2590),(-2170,-1610,265),(1490,-2135,-770)),4,0,114⟩
/-- Rotation entry 322 in the panel certificates modulo 181. -/
noncomputable def e181x322 : Entry :=
  ⟨((1090,-2215,1130),(-2270,-1390,-535),(1015,-730,-2410)),4,0,124⟩
/-- Rotation entry 323 in the panel certificates modulo 181. -/
noncomputable def e181x323 : Entry := ⟨((-290,-2665,-430),(-2615,170,710),(670,-490,2585)),4,0,125⟩
/-- Rotation entry 324 in the panel certificates modulo 181. -/
noncomputable def e181x324 : Entry := ⟨((170,-2615,-710),(-2665,-290,430),(-490,670,-2585)),4,0,132⟩
/-- Rotation entry 325 in the panel certificates modulo 181. -/
noncomputable def e181x325 : Entry :=
  ⟨((1810,-1810,905),(-710,-1705,-1990),(1895,1090,-1610)),4,0,141⟩
/-- Rotation entry 326 in the panel certificates modulo 181. -/
noncomputable def e181x326 : Entry := ⟨((2530,-310,935),(985,770,-2410),(10,2585,830)),4,0,147⟩
/-- Rotation entry 327 in the panel certificates modulo 181. -/
noncomputable def e181x327 : Entry := ⟨((-935,-2530,-310),(-830,-10,2585),(2410,-985,770)),4,0,149⟩
/-- Rotation entry 328 in the panel certificates modulo 181. -/
noncomputable def e181x328 : Entry :=
  ⟨((25,-2410,1250),(-590,-1225,-2350),(2650,-250,-535)),4,0,152⟩
/-- Rotation entry 329 in the panel certificates modulo 181. -/
noncomputable def e181x329 : Entry := ⟨((1250,535,2350),(-25,2650,-590),(2410,-250,-1225)),4,0,162⟩
/-- Rotation entry 330 in the panel certificates modulo 181. -/
noncomputable def e181x330 : Entry :=
  ⟨((-1250,-2350,-535),(-25,-590,2650),(2410,-1225,-250)),4,0,167⟩
/-- Rotation entry 331 in the panel certificates modulo 181. -/
noncomputable def e181x331 : Entry :=
  ⟨((2185,-70,1610),(-1330,-1610,1735),(910,-2185,-1330)),4,0,169⟩
/-- Rotation entry 332 in the panel certificates modulo 181. -/
noncomputable def e181x332 : Entry :=
  ⟨((310,-2695,110),(1705,110,-2110),(-2090,-310,-1705)),4,0,176⟩
/-- Rotation entry 333 in the panel certificates modulo 181. -/
noncomputable def e181x333 : Entry :=
  ⟨((837,-2040,-1584),(-2160,360,-1605),(1416,1755,-1512)),0,2,37⟩
/-- Rotation entry 334 in the panel certificates modulo 181. -/
noncomputable def e181x334 : Entry :=
  ⟨((1440,-2160,795),(-336,-1125,-2448),(2277,1200,-864)),0,2,42⟩
/-- Rotation entry 335 in the panel certificates modulo 181. -/
noncomputable def e181x335 : Entry := ⟨((2091,-1620,-612),(1188,2040,-1341),(1260,765,2280)),0,2,75⟩
/-- Rotation entry 336 in the panel certificates modulo 181. -/
noncomputable def e181x336 : Entry := ⟨((-660,-765,2520),(-2628,360,-579),(-171,-2580,-828)),0,2,76⟩
/-- Rotation entry 337 in the panel certificates modulo 181. -/
noncomputable def e181x337 : Entry :=
  ⟨((-1125,-2160,1200),(-2448,795,-864),(336,-1440,-2277)),0,2,124⟩
/-- Rotation entry 338 in the panel certificates modulo 181. -/
noncomputable def e181x338 : Entry :=
  ⟨((1125,-2160,1200),(2256,360,-1467),(1008,1605,1944)),0,2,125⟩
/-- Rotation entry 339 in the panel certificates modulo 181. -/
noncomputable def e181x339 : Entry :=
  ⟨((1323,-180,2364),(1836,-1635,-1152),(-1500,-2160,675)),0,2,132⟩
/-- Rotation entry 340 in the panel certificates modulo 181. -/
noncomputable def e181x340 : Entry := ⟨((-72,-2685,-396),(-2604,180,-747),(765,360,-2580)),0,2,162⟩
/-- Rotation entry 341 in the panel certificates modulo 181. -/
noncomputable def e181x341 : Entry :=
  ⟨((-837,-2160,-1416),(2040,360,-1755),(1584,-1605,1512)),0,2,167⟩
/-- Rotation entry 342 in the panel certificates modulo 181. -/
noncomputable def e181x342 : Entry :=
  ⟨((765,-2040,1620),(1836,1620,1173),(1848,-765,-1836)),0,2,181⟩
/-- Rotation entry 343 in the panel certificates modulo 181. -/
noncomputable def e181x343 : Entry :=
  ⟨((1635,-180,2160),(1152,2364,-675),(1836,-1323,-1500)),0,4,36⟩
/-- Rotation entry 344 in the panel certificates modulo 181. -/
noncomputable def e181x344 : Entry := ⟨((315,-2520,-960),(216,987,-2520),(2688,216,315)),0,4,62⟩
/-- Rotation entry 345 in the panel certificates modulo 181. -/
noncomputable def e181x345 : Entry :=
  ⟨((1392,-756,-2205),(-2205,-1260,-960),(756,-2283,1260)),0,4,76⟩
/-- Rotation entry 346 in the panel certificates modulo 181. -/
noncomputable def e181x346 : Entry :=
  ⟨((1500,-675,2160),(2133,-444,-1620),(-756,-2592,-285)),0,4,107⟩
/-- Rotation entry 347 in the panel certificates modulo 181. -/
noncomputable def e181x347 : Entry :=
  ⟨((-444,-2133,-1620),(675,1500,-2160),(2592,-756,285)),0,4,113⟩
/-- Rotation entry 348 in the panel certificates modulo 181. -/
noncomputable def e181x348 : Entry := ⟨((2496,-1053,-180),(828,2196,-1365),(675,1200,2340)),0,4,129⟩
/-- Rotation entry 349 in the panel certificates modulo 181. -/
noncomputable def e181x349 : Entry :=
  ⟨((-1365,-1980,-1260),(1548,336,-2205),(1764,-1827,960)),0,4,144⟩
/-- Rotation entry 350 in the panel certificates modulo 181. -/
noncomputable def e181x350 : Entry :=
  ⟨((1755,-2040,-360),(1416,837,2160),(-1512,-1584,1605)),0,4,173⟩
/-- Rotation entry 351 in the panel certificates modulo 181. -/
noncomputable def e181x351 : Entry := ⟨((828,-579,2520),(-171,2628,660),(-2580,-360,765)),0,4,181⟩
/-- Rotation entry 352 in the panel certificates modulo 181. -/
noncomputable def e181x352 : Entry :=
  ⟨((1836,-1173,1620),(765,-1620,-2040),(1848,1836,-765)),0,4,182⟩
/-- Rotation entry 353 in the panel certificates modulo 181. -/
noncomputable def e181x353 : Entry := ⟨((285,0,2700),(-1620,-2172,171),(2160,-1629,-228)),0,6,10⟩
/-- Rotation entry 354 in the panel certificates modulo 181. -/
noncomputable def e181x354 : Entry := ⟨((2160,360,-1605),(1200,1467,1944),(1125,-2256,1008)),0,6,36⟩
/-- Rotation entry 355 in the panel certificates modulo 181. -/
noncomputable def e181x355 : Entry :=
  ⟨((2160,-360,1605),(-1200,1467,1944),(-1125,-2256,1008)),0,6,37⟩
/-- Rotation entry 356 in the panel certificates modulo 181. -/
noncomputable def e181x356 : Entry :=
  ⟨((1620,-1557,-1524),(-1635,-2124,432),(1440,-660,2205)),0,6,62⟩
/-- Rotation entry 357 in the panel certificates modulo 181. -/
noncomputable def e181x357 : Entry :=
  ⟨((2340,-984,-963),(-1260,-765,-2280),(-555,-2412,1116)),0,6,75⟩
/-- Rotation entry 358 in the panel certificates modulo 181. -/
noncomputable def e181x358 : Entry := ⟨((2475,-1068,324),(660,765,-2520),(-900,-2376,-957)),0,6,76⟩
/-- Rotation entry 359 in the panel certificates modulo 181. -/
noncomputable def e181x359 : Entry := ⟨((765,660,2520),(-2580,-171,828),(360,-2628,579)),0,6,89⟩
/-- Rotation entry 360 in the panel certificates modulo 181. -/
noncomputable def e181x360 : Entry :=
  ⟨((-2160,-1200,1125),(-795,-864,-2448),(1440,-2277,336)),0,6,107⟩
/-- Rotation entry 361 in the panel certificates modulo 181. -/
noncomputable def e181x361 : Entry :=
  ⟨((-180,-1323,2364),(1635,1836,1152),(-2160,1500,675)),0,6,124⟩
/-- Rotation entry 362 in the panel certificates modulo 181. -/
noncomputable def e181x362 : Entry := ⟨((180,-1323,2364),(-1635,1836,1152),(2160,1500,675)),0,6,125⟩
/-- Rotation entry 363 in the panel certificates modulo 181. -/
noncomputable def e181x363 : Entry :=
  ⟨((1605,-1008,1944),(2160,1125,-1200),(-360,2256,1467)),0,6,129⟩
/-- Rotation entry 364 in the panel certificates modulo 181. -/
noncomputable def e181x364 : Entry :=
  ⟨((-1365,-1980,-1260),(-1980,189,1848),(1260,-1848,1539)),0,6,144⟩
/-- Rotation entry 365 in the panel certificates modulo 181. -/
noncomputable def e181x365 : Entry := ⟨((2520,579,828),(765,360,-2580),(660,-2628,-171)),0,6,162⟩
/-- Rotation entry 366 in the panel certificates modulo 181. -/
noncomputable def e181x366 : Entry := ⟨((1755,-936,1848),(360,2523,936),(2040,360,-1755)),0,6,167⟩
/-- Rotation entry 367 in the panel certificates modulo 181. -/
noncomputable def e181x367 : Entry :=
  ⟨((2040,1620,765),(1620,-1173,-1836),(765,-1836,1848)),0,6,173⟩
/-- Rotation entry 368 in the panel certificates modulo 181. -/
noncomputable def e181x368 : Entry :=
  ⟨((-1260,-2091,1188),(-765,1620,2040),(2280,-612,1341)),0,6,182⟩
/-- Rotation entry 369 in the panel certificates modulo 181. -/
noncomputable def e181x369 : Entry :=
  ⟨((1430,-665,-2210),(-2249,182,-1510),(-518,-2626,455)),4,4,89⟩
/-- Rotation entry 370 in the panel certificates modulo 181. -/
noncomputable def e181x370 : Entry := ⟨((-985,-2390,-830),(-10,-887,2566),(2530,-934,-313)),4,6,113⟩
/-- Rotation entry 371 in the panel certificates modulo 181. -/
noncomputable def e181x371 : Entry :=
  ⟨((-1705,-1810,1090),(1990,-905,1610),(710,-1810,-1895)),2,0,10⟩
/-- Rotation entry 372 in the panel certificates modulo 181. -/
noncomputable def e181x372 : Entry := ⟨((10,-2615,-730),(-1570,590,-2135),(2215,430,-1510)),2,0,61⟩
/-- Rotation entry 373 in the panel certificates modulo 181. -/
noncomputable def e181x373 : Entry :=
  ⟨((2590,-665,470),(-770,-1490,2135),(-265,-2170,-1610)),2,0,125⟩
/-- Rotation entry 374 in the panel certificates modulo 181. -/
noncomputable def e181x374 : Entry :=
  ⟨((2185,70,1610),(-910,-2185,1330),(1330,-1610,-1735)),2,0,162⟩
/-- Rotation entry 375 in the panel certificates modulo 181. -/
noncomputable def e181x375 : Entry := ⟨((0,0,2715),(-1392,-2331,0),(2331,-1392,0)),0,1,12⟩
/-- Rotation entry 376 in the panel certificates modulo 181. -/
noncomputable def e181x376 : Entry := ⟨((1152,-2364,675),(1836,1323,1500),(1635,180,-2160)),0,1,37⟩
/-- Rotation entry 377 in the panel certificates modulo 181. -/
noncomputable def e181x377 : Entry := ⟨((-1851,-1368,1440),(-1440,2280,315),(1368,549,2280)),0,1,76⟩
/-- Rotation entry 378 in the panel certificates modulo 181. -/
noncomputable def e181x378 : Entry := ⟨((1200,675,2340),(2196,828,-1365),(1053,-2496,180)),0,1,124⟩
/-- Rotation entry 379 in the panel certificates modulo 181. -/
noncomputable def e181x379 : Entry := ⟨((828,579,2520),(2580,-360,-765),(-171,-2628,660)),0,1,161⟩
/-- Rotation entry 380 in the panel certificates modulo 181. -/
noncomputable def e181x380 : Entry := ⟨((228,-2160,1629),(-171,1620,2172),(-2700,-285,0)),0,2,12⟩
/-- Rotation entry 381 in the panel certificates modulo 181. -/
noncomputable def e181x381 : Entry :=
  ⟨((-765,-2040,-1620),(1848,765,-1836),(1836,-1620,1173)),0,2,161⟩
/-- Rotation entry 382 in the panel certificates modulo 181. -/
noncomputable def e181x382 : Entry :=
  ⟨((-1440,-1251,-1932),(1620,1068,-1899),(1635,-2160,180)),0,6,30⟩
/-- Rotation entry 383 in the panel certificates modulo 181. -/
noncomputable def e181x383 : Entry := ⟨((-1620,444,2133),(2160,675,1500),(285,-2592,756)),0,6,117⟩
/-- Rotation entry 384 in the panel certificates modulo 181. -/
noncomputable def e181x384 : Entry :=
  ⟨((1605,-1512,-1584),(-2160,-1416,-837),(-360,1755,-2040)),0,6,161⟩
/-- Rotation entry 385 in the panel certificates modulo 181. -/
noncomputable def e181x385 : Entry := ⟨((-455,862,2534),(-1790,-2009,362),(1990,-1610,905)),2,6,12⟩
/-- Rotation entry 386 in the panel certificates modulo 181. -/
noncomputable def e181x386 : Entry :=
  ⟨((-2520,-765,-660),(960,-1260,-2205),(315,-2280,1440)),0,0,61⟩
/-- Rotation entry 387 in the panel certificates modulo 181. -/
noncomputable def e181x387 : Entry :=
  ⟨((-1365,-2340,-180),(1260,-555,-2340),(-1980,1260,-1365)),0,0,146⟩
/-- Rotation entry 388 in the panel certificates modulo 181. -/
noncomputable def e181x388 : Entry :=
  ⟨((-180,-1365,-2340),(2340,-1260,555),(-1365,-1980,1260)),0,0,150⟩
/-- Rotation entry 389 in the panel certificates modulo 181. -/
noncomputable def e181x389 : Entry :=
  ⟨((2040,-765,-1620),(360,2580,-765),(-1755,-360,-2040)),0,0,174⟩
/-- Rotation entry 390 in the panel certificates modulo 181. -/
noncomputable def e181x390 : Entry :=
  ⟨((1495,-1790,-1390),(1510,-455,2210),(-1690,-1990,745)),2,0,42⟩
/-- Rotation entry 391 in the panel certificates modulo 181. -/
noncomputable def e181x391 : Entry := ⟨((-1225,-2410,250),(590,-25,2650),(-2350,1250,535)),2,0,182⟩
/-- Rotation entry 392 in the panel certificates modulo 181. -/
noncomputable def e181x392 : Entry := ⟨((-180,-2685,-360),(2604,-72,-765),(747,-396,2580)),0,4,37⟩
/-- Rotation entry 393 in the panel certificates modulo 181. -/
noncomputable def e181x393 : Entry :=
  ⟨((-444,-2133,-1620),(675,1500,-2160),(-2592,756,-285)),0,4,113⟩
/-- Rotation entry 394 in the panel certificates modulo 181. -/
noncomputable def e181x394 : Entry :=
  ⟨((1323,-2364,180),(-1836,-1152,-1635),(1500,675,-2160)),0,4,114⟩
/-- Rotation entry 395 in the panel certificates modulo 181. -/
noncomputable def e181x395 : Entry := ⟨((-1200,-675,-2340),(2403,96,-1260),(396,-2628,555)),0,4,124⟩
/-- Rotation entry 396 in the panel certificates modulo 181. -/
noncomputable def e181x396 : Entry := ⟨((96,-2403,1260),(2628,396,555),(-675,1200,2340)),0,4,132⟩
/-- Rotation entry 397 in the panel certificates modulo 181. -/
noncomputable def e181x397 : Entry :=
  ⟨((-1848,189,1980),(-1539,-1848,-1260),(1260,-1980,1365)),0,4,155⟩
/-- Rotation entry 398 in the panel certificates modulo 181. -/
noncomputable def e181x398 : Entry :=
  ⟨((360,-1755,2040),(-2523,-936,-360),(936,-1848,-1755)),0,4,161⟩
/-- Rotation entry 399 in the panel certificates modulo 181. -/
noncomputable def e181x399 : Entry :=
  ⟨((1605,-1512,-1584),(2160,1416,837),(-360,1755,-2040)),0,6,161⟩
/-- Rotation entry 400 in the panel certificates modulo 181. -/
noncomputable def e181x400 : Entry := ⟨((1225,-938,2234),(2410,730,-1015),(-250,2441,1162)),2,6,113⟩
/-- Rotation entry 401 in the panel certificates modulo 181. -/
noncomputable def e181x401 : Entry := ⟨((765,-2580,360),(-2040,-360,1755),(1620,765,2040)),0,0,167⟩
/-- Rotation entry 402 in the panel certificates modulo 181. -/
noncomputable def e181x402 : Entry := ⟨((171,-2172,1620),(228,1629,2160),(-2700,0,285)),0,1,10⟩
/-- Rotation entry 403 in the panel certificates modulo 181. -/
noncomputable def e181x403 : Entry :=
  ⟨((1200,-675,-2340),(-2403,96,-1260),(-396,-2628,555)),0,1,125⟩
/-- Rotation entry 404 in the panel certificates modulo 181. -/
noncomputable def e181x404 : Entry := ⟨((-936,-1848,1755),(-2523,936,-360),(360,1755,2040)),0,1,181⟩
/-- Rotation entry 405 in the panel certificates modulo 181. -/
noncomputable def e181x405 : Entry :=
  ⟨((-1440,-1620,1635),(2160,-285,1620),(795,-2160,-1440)),0,0,21⟩
/-- Rotation entry 406 in the panel certificates modulo 181. -/
noncomputable def e181x406 : Entry := ⟨((-180,-2160,1635),(360,1605,2160),(2685,-360,-180)),0,0,45⟩
/-- Rotation entry 407 in the panel certificates modulo 181. -/
noncomputable def e181x407 : Entry :=
  ⟨((675,-1200,2340),(2160,-1125,-1200),(-1500,-2160,-675)),0,0,110⟩
/-- Rotation entry 408 in the panel certificates modulo 181. -/
noncomputable def e181x408 : Entry :=
  ⟨((555,-2340,-1260),(2340,-180,1365),(-1260,-1365,1980)),0,0,138⟩
/-- Rotation entry 409 in the panel certificates modulo 181. -/
noncomputable def e181x409 : Entry :=
  ⟨((1980,1260,1365),(-1260,-555,2340),(1365,-2340,180)),0,0,153⟩
/-- Rotation entry 410 in the panel certificates modulo 181. -/
noncomputable def e181x410 : Entry := ⟨((2170,-1490,665),(265,-770,-2590),(-1610,-2135,470)),2,0,14⟩
/-- Rotation entry 411 in the panel certificates modulo 181. -/
noncomputable def e181x411 : Entry :=
  ⟨((-1390,-1495,-1790),(2210,-1510,-455),(-745,-1690,1990)),2,0,23⟩
/-- Rotation entry 412 in the panel certificates modulo 181. -/
noncomputable def e181x412 : Entry := ⟨((2615,-730,10),(430,1510,-2215),(-590,-2135,-1570)),2,0,92⟩
/-- Rotation entry 413 in the panel certificates modulo 181. -/
noncomputable def e181x413 : Entry := ⟨((1610,-265,2170),(-470,2590,665),(2135,770,-1490)),2,0,131⟩
/-- Rotation entry 414 in the panel certificates modulo 181. -/
noncomputable def e181x414 : Entry := ⟨((-1008,-69,2520),(-2331,-1008,-960),(960,-2520,315)),0,1,75⟩
/-- Rotation entry 415 in the panel certificates modulo 181. -/
noncomputable def e181x415 : Entry :=
  ⟨((-837,-1416,-2160),(-2040,1755,-360),(-1584,-1512,1605)),0,1,162⟩
/-- Rotation entry 416 in the panel certificates modulo 181. -/
noncomputable def e181x416 : Entry := ⟨((2700,0,-285),(171,2172,1620),(228,-1629,2160)),0,4,10⟩
/-- Rotation entry 417 in the panel certificates modulo 181. -/
noncomputable def e181x417 : Entry :=
  ⟨((1524,-1557,1620),(2205,660,-1440),(-432,-2124,-1635)),0,4,75⟩
/-- Rotation entry 418 in the panel certificates modulo 181. -/
noncomputable def e181x418 : Entry := ⟨((612,-1341,2280),(-2091,1188,1260),(1620,2040,765)),0,4,162⟩
/-- Rotation entry 419 in the panel certificates modulo 181. -/
noncomputable def e181x419 : Entry :=
  ⟨((2280,1341,612),(1260,-1188,-2091),(765,-2040,1620)),0,6,181⟩
/-- Rotation entry 420 in the panel certificates modulo 181. -/
noncomputable def e181x420 : Entry := ⟨((2700,-285,0),(0,0,2715),(-285,-2700,0)),0,0,9⟩
/-- Rotation entry 421 in the panel certificates modulo 181. -/
noncomputable def e181x421 : Entry :=
  ⟨((-1635,-1440,1620),(-1440,-795,-2160),(-1620,2160,285)),0,0,39⟩
/-- Rotation entry 422 in the panel certificates modulo 181. -/
noncomputable def e181x422 : Entry :=
  ⟨((-1755,-2040,360),(360,-765,-2580),(-2040,1620,-765)),0,0,178⟩
/-- Rotation entry 423 in the panel certificates modulo 181. -/
noncomputable def e181x423 : Entry := ⟨((1610,905,1990),(1090,1810,-1705),(1895,-1810,-710)),2,0,11⟩
/-- Rotation entry 424 in the panel certificates modulo 181. -/
noncomputable def e181x424 : Entry := ⟨((730,-2615,-10),(1510,430,-2215),(-2135,-590,-1570)),2,0,73⟩
/-- Rotation entry 425 in the panel certificates modulo 181. -/
noncomputable def e181x425 : Entry := ⟨((-1629,-2160,228),(0,-285,-2700),(2172,-1620,171)),0,2,53⟩
/-- Rotation entry 426 in the panel certificates modulo 181. -/
noncomputable def e181x426 : Entry := ⟨((-765,-360,2580),(-2604,180,-747),(72,2685,396)),0,2,162⟩
/-- Rotation entry 427 in the panel certificates modulo 181. -/
noncomputable def e181x427 : Entry :=
  ⟨((-1365,828,2196),(-2340,-675,-1200),(180,-2496,1053)),0,6,113⟩
/-- Rotation entry 428 in the panel certificates modulo 181. -/
noncomputable def e181x428 : Entry :=
  ⟨((-1605,-1008,1944),(-2160,1125,-1200),(360,2256,1467)),0,6,132⟩
/-- Rotation entry 429 in the panel certificates modulo 181. -/
noncomputable def e181x429 : Entry :=
  ⟨((-2160,-1416,-837),(1605,-1512,-1584),(360,-1755,2040)),0,6,161⟩
/-- Rotation entry 430 in the panel certificates modulo 181. -/
noncomputable def e181x430 : Entry := ⟨((905,626,2482),(1810,1705,-1090),(1810,-2018,-151)),2,6,53⟩
/-- Rotation entry 431 in the panel certificates modulo 181. -/
noncomputable def e181x431 : Entry := ⟨((960,-315,2520),(-1260,2280,765),(2205,1440,-660)),0,0,80⟩
/-- Rotation entry 432 in the panel certificates modulo 181. -/
noncomputable def e181x432 : Entry :=
  ⟨((1930,-1865,410),(-665,-110,2630),(-1790,-1970,-535)),2,0,62⟩
/-- Rotation entry 433 in the panel certificates modulo 181. -/
noncomputable def e181x433 : Entry := ⟨((-2700,-285,0),(0,0,2715),(285,-2700,0)),0,0,12⟩
/-- Rotation entry 434 in the panel certificates modulo 181. -/
noncomputable def e181x434 : Entry :=
  ⟨((-1260,-1980,-1365),(2340,-1365,-180),(-555,-1260,2340)),0,0,136⟩
/-- Rotation entry 435 in the panel certificates modulo 181. -/
noncomputable def e181x435 : Entry := ⟨((-1810,905,1810),(-1810,-1810,-905),(905,-1810,1810)),2,0,0⟩
/-- Rotation entry 436 in the panel certificates modulo 181. -/
noncomputable def e181x436 : Entry := ⟨((0,0,2715),(2172,1629,0),(-1629,2172,0)),0,4,0⟩
/-- Rotation entry 437 in the panel certificates modulo 181. -/
noncomputable def e181x437 : Entry :=
  ⟨((-2160,-1440,795),(285,-1620,-2160),(1620,-1635,1440)),0,0,15⟩
/-- Rotation entry 438 in the panel certificates modulo 181. -/
noncomputable def e181x438 : Entry := ⟨((-2685,-180,360),(180,1635,2160),(360,-2160,1605)),0,0,49⟩
/-- Rotation entry 439 in the panel certificates modulo 181. -/
noncomputable def e181x439 : Entry :=
  ⟨((-1440,-2205,-660),(-315,960,-2520),(-2280,1260,765)),0,0,59⟩
/-- Rotation entry 440 in the panel certificates modulo 181. -/
noncomputable def e181x440 : Entry := ⟨((1260,765,2280),(-960,2520,-315),(-2205,-660,1440)),0,0,75⟩
/-- Rotation entry 441 in the panel certificates modulo 181. -/
noncomputable def e181x441 : Entry :=
  ⟨((1260,-765,2280),(2205,-660,-1440),(-960,-2520,-315)),0,0,84⟩
/-- Rotation entry 442 in the panel certificates modulo 181. -/
noncomputable def e181x442 : Entry := ⟨((-960,-315,2520),(-2205,1440,-660),(1260,2280,765)),0,0,85⟩
/-- Rotation entry 443 in the panel certificates modulo 181. -/
noncomputable def e181x443 : Entry := ⟨((1260,960,2205),(2280,315,-1440),(765,-2520,660)),0,0,93⟩
/-- Rotation entry 444 in the panel certificates modulo 181. -/
noncomputable def e181x444 : Entry := ⟨((2520,315,960),(765,-2280,-1260),(-660,-1440,2205)),0,0,94⟩
/-- Rotation entry 445 in the panel certificates modulo 181. -/
noncomputable def e181x445 : Entry :=
  ⟨((-315,-2520,960),(2280,-765,-1260),(-1440,-660,-2205)),0,0,101⟩
/-- Rotation entry 446 in the panel certificates modulo 181. -/
noncomputable def e181x446 : Entry :=
  ⟨((2040,-1755,360),(-1620,-2040,-765),(-765,-360,2580)),0,0,162⟩
/-- Rotation entry 447 in the panel certificates modulo 181. -/
noncomputable def e181x447 : Entry :=
  ⟨((1090,-1810,-1705),(-1895,-1810,710),(1610,-905,1990)),4,0,11⟩
/-- Rotation entry 448 in the panel certificates modulo 181. -/
noncomputable def e181x448 : Entry := ⟨((-710,-430,2585),(-2615,290,-670),(-170,-2665,-490)),4,0,14⟩
/-- Rotation entry 449 in the panel certificates modulo 181. -/
noncomputable def e181x449 : Entry := ⟨((1490,-665,2170),(2135,-470,-1610),(770,2590,265)),4,0,26⟩
/-- Rotation entry 450 in the panel certificates modulo 181. -/
noncomputable def e181x450 : Entry := ⟨((770,265,2590),(-1490,-2170,665),(2135,-1610,-470)),4,0,28⟩
/-- Rotation entry 451 in the panel certificates modulo 181. -/
noncomputable def e181x451 : Entry := ⟨((-1015,490,2470),(2030,1735,490),(1490,-2030,1015)),4,0,46⟩
/-- Rotation entry 452 in the panel certificates modulo 181. -/
noncomputable def e181x452 : Entry :=
  ⟨((1495,-1690,-1510),(-1390,745,-2210),(-1790,-1990,455)),4,0,90⟩
/-- Rotation entry 453 in the panel certificates modulo 181. -/
noncomputable def e181x453 : Entry := ⟨((-310,-110,2695),(2090,1705,310),(-1705,2110,-110)),4,0,174⟩
/-- Rotation entry 454 in the panel certificates modulo 181. -/
noncomputable def e181x454 : Entry := ⟨((-2110,-110,1705),(110,2695,310),(1705,-310,2090)),4,0,182⟩
/-- Rotation entry 455 in the panel certificates modulo 181. -/
noncomputable def e181x455 : Entry :=
  ⟨((-2160,-360,1605),(1200,1467,1944),(1125,-2256,1008)),0,6,36⟩
/-- Rotation entry 456 in the panel certificates modulo 181. -/
noncomputable def e181x456 : Entry := ⟨((-2475,-1068,324),(-660,765,-2520),(900,-2376,-957)),0,6,73⟩
/-- Rotation entry 457 in the panel certificates modulo 181. -/
noncomputable def e181x457 : Entry :=
  ⟨((-1620,-612,2091),(765,2280,1260),(-2040,1341,-1188)),0,6,87⟩
/-- Rotation entry 458 in the panel certificates modulo 181. -/
noncomputable def e181x458 : Entry :=
  ⟨((-2040,-1755,-360),(-1755,1848,936),(360,-936,2523)),0,6,169⟩
/-- Rotation entry 459 in the panel certificates modulo 181. -/
noncomputable def e181x459 : Entry := ⟨((1810,-151,2018),(905,2482,-626),(1810,-1090,-1705)),4,6,53⟩
/-- Rotation entry 460 in the panel certificates modulo 181. -/
noncomputable def e181x460 : Entry := ⟨((-1605,-360,2160),(-360,2685,180),(-2160,-180,-1635)),0,0,4⟩
/-- Rotation entry 461 in the panel certificates modulo 181. -/
noncomputable def e181x461 : Entry := ⟨((0,0,2715),(-2700,-285,0),(-285,2700,0)),0,0,12⟩
/-- Rotation entry 462 in the panel certificates modulo 181. -/
noncomputable def e181x462 : Entry :=
  ⟨((2160,-1440,795),(-285,-1620,-2160),(-1620,-1635,1440)),0,0,18⟩
/-- Rotation entry 463 in the panel certificates modulo 181. -/
noncomputable def e181x463 : Entry := ⟨((-1260,765,2280),(960,2520,-315),(2205,-660,1440)),0,0,74⟩
/-- Rotation entry 464 in the panel certificates modulo 181. -/
noncomputable def e181x464 : Entry :=
  ⟨((-960,315,2520),(-1260,2280,-765),(-2205,-1440,-660)),0,0,78⟩
/-- Rotation entry 465 in the panel certificates modulo 181. -/
noncomputable def e181x465 : Entry := ⟨((-2520,315,960),(-765,-2280,-1260),(660,-1440,2205)),0,0,87⟩
/-- Rotation entry 466 in the panel certificates modulo 181. -/
noncomputable def e181x466 : Entry := ⟨((900,660,2475),(660,2475,-900),(-2475,900,660)),0,0,106⟩
/-- Rotation entry 467 in the panel certificates modulo 181. -/
noncomputable def e181x467 : Entry :=
  ⟨((-2340,-1200,675),(675,-2160,-1500),(1200,-1125,2160)),0,0,109⟩
/-- Rotation entry 468 in the panel certificates modulo 181. -/
noncomputable def e181x468 : Entry :=
  ⟨((2160,-675,1500),(1125,-1200,-2160),(1200,2340,-675)),0,0,126⟩
/-- Rotation entry 469 in the panel certificates modulo 181. -/
noncomputable def e181x469 : Entry :=
  ⟨((2160,-1200,-1125),(1500,675,2160),(-675,-2340,1200)),0,0,128⟩
/-- Rotation entry 470 in the panel certificates modulo 181. -/
noncomputable def e181x470 : Entry :=
  ⟨((-675,1200,2340),(1500,2160,-675),(2160,-1125,1200)),0,0,132⟩
/-- Rotation entry 471 in the panel certificates modulo 181. -/
noncomputable def e181x471 : Entry := ⟨((2340,1260,555),(-1365,1980,1260),(180,-1365,2340)),0,0,141⟩
/-- Rotation entry 472 in the panel certificates modulo 181. -/
noncomputable def e181x472 : Entry :=
  ⟨((-2340,555,1260),(-1365,-1260,-1980),(180,-2340,1365)),0,0,147⟩
/-- Rotation entry 473 in the panel certificates modulo 181. -/
noncomputable def e181x473 : Entry := ⟨((765,-360,2580),(-2040,-1755,360),(-1620,2040,765)),0,0,163⟩
/-- Rotation entry 474 in the panel certificates modulo 181. -/
noncomputable def e181x474 : Entry :=
  ⟨((360,-2040,1755),(765,-1620,-2040),(-2580,-765,-360)),0,0,182⟩
/-- Rotation entry 475 in the panel certificates modulo 181. -/
noncomputable def e181x475 : Entry :=
  ⟨((-410,-2425,-1150),(2650,-550,215),(-425,-1090,2450)),4,0,31⟩
/-- Rotation entry 476 in the panel certificates modulo 181. -/
noncomputable def e181x476 : Entry := ⟨((-2135,-1570,590),(1510,-2215,-430),(730,-10,2615)),4,0,72⟩
/-- Rotation entry 477 in the panel certificates modulo 181. -/
noncomputable def e181x477 : Entry :=
  ⟨((730,-2215,-1390),(-1015,1090,-2270),(-2410,-1130,535)),4,0,175⟩
/-- Rotation entry 478 in the panel certificates modulo 181. -/
noncomputable def e181x478 : Entry := ⟨((0,-2715,0),(1629,0,2172),(-2172,0,1629)),0,2,0⟩
/-- Rotation entry 479 in the panel certificates modulo 181. -/
noncomputable def e181x479 : Entry := ⟨((1991,-1810,362),(362,905,2534),(-1810,-1810,905)),1,3,0⟩
/-- Rotation entry 480 in the panel certificates modulo 181. -/
noncomputable def e181x480 : Entry :=
  ⟨((-2160,-180,1635),(-360,2685,-180),(-1605,-360,-2160)),0,0,3⟩
/-- Rotation entry 481 in the panel certificates modulo 181. -/
noncomputable def e181x481 : Entry := ⟨((-360,-2685,180),(2160,-180,1635),(-1605,360,2160)),0,0,6⟩
/-- Rotation entry 482 in the panel certificates modulo 181. -/
noncomputable def e181x482 : Entry := ⟨((0,0,2715),(2700,-285,0),(285,2700,0)),0,0,9⟩
/-- Rotation entry 483 in the panel certificates modulo 181. -/
noncomputable def e181x483 : Entry :=
  ⟨((1440,-1620,1635),(-795,-2160,-1440),(-2160,-285,1620)),0,0,28⟩
/-- Rotation entry 484 in the panel certificates modulo 181. -/
noncomputable def e181x484 : Entry :=
  ⟨((-1620,285,2160),(-1635,1620,-1440),(-1440,-2160,-795)),0,0,32⟩
/-- Rotation entry 485 in the panel certificates modulo 181. -/
noncomputable def e181x485 : Entry := ⟨((180,-2685,360),(2160,360,1605),(1635,-180,-2160)),0,0,35⟩
/-- Rotation entry 486 in the panel certificates modulo 181. -/
noncomputable def e181x486 : Entry := ⟨((-360,-1605,2160),(2685,-360,180),(180,2160,1635)),0,0,46⟩
/-- Rotation entry 487 in the panel certificates modulo 181. -/
noncomputable def e181x487 : Entry := ⟨((180,-1635,2160),(360,2160,1605),(2685,-180,-360)),0,0,47⟩
/-- Rotation entry 488 in the panel certificates modulo 181. -/
noncomputable def e181x488 : Entry :=
  ⟨((-2685,-180,-360),(-360,2160,1605),(-180,-1635,2160)),0,0,50⟩
/-- Rotation entry 489 in the panel certificates modulo 181. -/
noncomputable def e181x489 : Entry := ⟨((-2715,0,0),(0,285,-2700),(0,-2700,-285)),0,0,54⟩
/-- Rotation entry 490 in the panel certificates modulo 181. -/
noncomputable def e181x490 : Entry :=
  ⟨((-2520,-960,-315),(-660,2205,-1440),(-765,1260,2280)),0,0,65⟩
/-- Rotation entry 491 in the panel certificates modulo 181. -/
noncomputable def e181x491 : Entry := ⟨((-2520,960,315),(765,1260,2280),(-660,-2205,1440)),0,0,68⟩
/-- Rotation entry 492 in the panel certificates modulo 181. -/
noncomputable def e181x492 : Entry :=
  ⟨((-1440,-315,2280),(2205,-960,1260),(-660,-2520,-765)),0,0,72⟩
/-- Rotation entry 493 in the panel certificates modulo 181. -/
noncomputable def e181x493 : Entry := ⟨((-1260,960,2205),(-2280,315,-1440),(-765,-2520,660)),0,0,88⟩
/-- Rotation entry 494 in the panel certificates modulo 181. -/
noncomputable def e181x494 : Entry :=
  ⟨((-1260,-2205,960),(2280,-1440,-315),(-765,-660,-2520)),0,0,89⟩
/-- Rotation entry 495 in the panel certificates modulo 181. -/
noncomputable def e181x495 : Entry := ⟨((-900,660,2475),(-660,2475,-900),(2475,900,660)),0,0,103⟩
/-- Rotation entry 496 in the panel certificates modulo 181. -/
noncomputable def e181x496 : Entry :=
  ⟨((-675,-1200,2340),(-1500,2160,675),(2160,1125,1200)),0,0,111⟩
/-- Rotation entry 497 in the panel certificates modulo 181. -/
noncomputable def e181x497 : Entry :=
  ⟨((-2340,-675,-1200),(-1200,2160,1125),(-675,-1500,2160)),0,0,113⟩
/-- Rotation entry 498 in the panel certificates modulo 181. -/
noncomputable def e181x498 : Entry := ⟨((-660,-2475,-900),(900,660,-2475),(2475,-900,660)),0,0,119⟩
/-- Rotation entry 499 in the panel certificates modulo 181. -/
noncomputable def e181x499 : Entry := ⟨((-2475,-660,-900),(-900,2475,660),(-660,-900,2475)),0,0,120⟩
/-- Rotation entry 500 in the panel certificates modulo 181. -/
noncomputable def e181x500 : Entry :=
  ⟨((-900,-2475,-660),(2475,-660,-900),(-660,900,-2475)),0,0,121⟩
/-- Rotation entry 501 in the panel certificates modulo 181. -/
noncomputable def e181x501 : Entry := ⟨((660,-2475,-900),(900,-660,2475),(-2475,-900,660)),0,0,122⟩
/-- Rotation entry 502 in the panel certificates modulo 181. -/
noncomputable def e181x502 : Entry :=
  ⟨((-2160,-675,1500),(-1125,-1200,-2160),(-1200,2340,-675)),0,0,123⟩
/-- Rotation entry 503 in the panel certificates modulo 181. -/
noncomputable def e181x503 : Entry :=
  ⟨((675,1200,2340),(-1500,2160,-675),(-2160,-1125,1200)),0,0,129⟩
/-- Rotation entry 504 in the panel certificates modulo 181. -/
noncomputable def e181x504 : Entry :=
  ⟨((-675,-2160,1500),(2340,-1200,-675),(-1200,-1125,-2160)),0,0,130⟩
/-- Rotation entry 505 in the panel certificates modulo 181. -/
noncomputable def e181x505 : Entry := ⟨((-1200,1125,2160),(2340,1200,675),(675,-2160,1500)),0,0,131⟩
/-- Rotation entry 506 in the panel certificates modulo 181. -/
noncomputable def e181x506 : Entry :=
  ⟨((-675,1500,2160),(-2340,675,-1200),(-1200,-2160,1125)),0,0,134⟩
/-- Rotation entry 507 in the panel certificates modulo 181. -/
noncomputable def e181x507 : Entry :=
  ⟨((-555,-2340,-1260),(1260,-1365,1980),(-2340,-180,1365)),0,0,135⟩
/-- Rotation entry 508 in the panel certificates modulo 181. -/
noncomputable def e181x508 : Entry :=
  ⟨((-1980,1365,1260),(1365,-180,2340),(-1260,-2340,555)),0,0,142⟩
/-- Rotation entry 509 in the panel certificates modulo 181. -/
noncomputable def e181x509 : Entry :=
  ⟨((-1365,-180,2340),(1980,1365,1260),(-1260,2340,-555)),0,0,143⟩
/-- Rotation entry 510 in the panel certificates modulo 181. -/
noncomputable def e181x510 : Entry :=
  ⟨((-2340,1260,555),(1365,1980,1260),(-180,-1365,2340)),0,0,144⟩
/-- Rotation entry 511 in the panel certificates modulo 181. -/
noncomputable def e181x511 : Entry :=
  ⟨((-2340,-1260,555),(180,-1365,-2340),(-1365,1980,-1260)),0,0,151⟩
/-- Rotation entry 512 in the panel certificates modulo 181. -/
noncomputable def e181x512 : Entry :=
  ⟨((-2340,180,1365),(-1260,-1365,-1980),(555,-2340,1260)),0,0,156⟩
/-- Rotation entry 513 in the panel certificates modulo 181. -/
noncomputable def e181x513 : Entry :=
  ⟨((-360,-2040,-1755),(2580,-765,360),(-765,-1620,2040)),0,0,160⟩
/-- Rotation entry 514 in the panel certificates modulo 181. -/
noncomputable def e181x514 : Entry :=
  ⟨((-2580,360,765),(-360,1755,-2040),(-765,-2040,-1620)),0,0,161⟩
/-- Rotation entry 515 in the panel certificates modulo 181. -/
noncomputable def e181x515 : Entry := ⟨((-765,-360,2580),(2040,-1755,360),(1620,2040,765)),0,0,162⟩
/-- Rotation entry 516 in the panel certificates modulo 181. -/
noncomputable def e181x516 : Entry :=
  ⟨((-2040,-1755,360),(1620,-2040,-765),(765,-360,2580)),0,0,163⟩
/-- Rotation entry 517 in the panel certificates modulo 181. -/
noncomputable def e181x517 : Entry := ⟨((-360,-1755,2040),(765,-2040,-1620),(2580,360,765)),0,0,164⟩
/-- Rotation entry 518 in the panel certificates modulo 181. -/
noncomputable def e181x518 : Entry :=
  ⟨((-2580,-765,360),(-765,1620,-2040),(360,-2040,-1755)),0,0,165⟩
/-- Rotation entry 519 in the panel certificates modulo 181. -/
noncomputable def e181x519 : Entry :=
  ⟨((-2580,-360,765),(-765,2040,-1620),(-360,-1755,-2040)),0,0,181⟩
/-- Rotation entry 520 in the panel certificates modulo 181. -/
noncomputable def e181x520 : Entry :=
  ⟨((-1090,-1810,-1705),(1895,-1810,710),(-1610,-905,1990)),1,0,10⟩
/-- Rotation entry 521 in the panel certificates modulo 181. -/
noncomputable def e181x521 : Entry :=
  ⟨((-1705,-1810,-1090),(-1990,905,1610),(710,-1810,1895)),1,0,11⟩
/-- Rotation entry 522 in the panel certificates modulo 181. -/
noncomputable def e181x522 : Entry := ⟨((550,-215,2650),(1090,-2450,-425),(-2425,-1150,410)),1,0,14⟩
/-- Rotation entry 523 in the panel certificates modulo 181. -/
noncomputable def e181x523 : Entry := ⟨((710,-430,2585),(2615,290,-670),(170,-2665,-490)),1,0,19⟩
/-- Rotation entry 524 in the panel certificates modulo 181. -/
noncomputable def e181x524 : Entry := ⟨((-770,265,2590),(1490,-2170,665),(-2135,-1610,-470)),1,0,21⟩
/-- Rotation entry 525 in the panel certificates modulo 181. -/
noncomputable def e181x525 : Entry :=
  ⟨((-1490,-665,2170),(-2135,-470,-1610),(-770,2590,265)),1,0,23⟩
/-- Rotation entry 526 in the panel certificates modulo 181. -/
noncomputable def e181x526 : Entry := ⟨((-2665,-490,170),(-290,670,-2615),(430,-2585,-710)),1,0,26⟩
/-- Rotation entry 527 in the panel certificates modulo 181. -/
noncomputable def e181x527 : Entry :=
  ⟨((-410,-2630,535),(-1865,-110,-1970),(1930,-665,-1790)),1,0,29⟩
/-- Rotation entry 528 in the panel certificates modulo 181. -/
noncomputable def e181x528 : Entry := ⟨((-2590,-265,770),(470,1610,2135),(665,-2170,1490)),1,0,31⟩
/-- Rotation entry 529 in the panel certificates modulo 181. -/
noncomputable def e181x529 : Entry := ⟨((490,-2030,1735),(1015,-1490,-2030),(2470,1015,490)),1,0,36⟩
/-- Rotation entry 530 in the panel certificates modulo 181. -/
noncomputable def e181x530 : Entry :=
  ⟨((-1690,-1990,-745),(-1495,1790,-1390),(-1510,455,2210)),1,0,41⟩
/-- Rotation entry 531 in the panel certificates modulo 181. -/
noncomputable def e181x531 : Entry := ⟨((410,-2425,-1150),(-2650,-550,215),(425,-1090,2450)),1,0,42⟩
/-- Rotation entry 532 in the panel certificates modulo 181. -/
noncomputable def e181x532 : Entry := ⟨((1015,490,2470),(-2030,1735,490),(-1490,-2030,1015)),1,0,51⟩
/-- Rotation entry 533 in the panel certificates modulo 181. -/
noncomputable def e181x533 : Entry := ⟨((-455,-1790,1990),(-2210,1390,745),(1510,1495,1690)),1,0,62⟩
/-- Rotation entry 534 in the panel certificates modulo 181. -/
noncomputable def e181x534 : Entry :=
  ⟨((910,-2375,-950),(950,1250,-2215),(-2375,-410,-1250)),1,0,64⟩
/-- Rotation entry 535 in the panel certificates modulo 181. -/
noncomputable def e181x535 : Entry := ⟨((2135,-1570,590),(-1510,-2215,-430),(-730,-10,2615)),1,0,77⟩
/-- Rotation entry 536 in the panel certificates modulo 181. -/
noncomputable def e181x536 : Entry :=
  ⟨((-2390,-590,-1145),(1255,-1610,-1790),(-290,-2105,1690)),1,0,82⟩
/-- Rotation entry 537 in the panel certificates modulo 181. -/
noncomputable def e181x537 : Entry := ⟨((-2135,-590,1570),(-730,2615,-10),(1510,430,2215)),1,0,83⟩
/-- Rotation entry 538 in the panel certificates modulo 181. -/
noncomputable def e181x538 : Entry :=
  ⟨((-1495,-1690,-1510),(1390,745,-2210),(1790,-1990,455)),1,0,91⟩
/-- Rotation entry 539 in the panel certificates modulo 181. -/
noncomputable def e181x539 : Entry :=
  ⟨((-1865,-1790,-830),(1270,-215,-2390),(1510,-2030,985)),1,0,106⟩
/-- Rotation entry 540 in the panel certificates modulo 181. -/
noncomputable def e181x540 : Entry :=
  ⟨((-665,-470,2590),(2170,-1610,265),(-1490,-2135,-770)),1,0,107⟩
/-- Rotation entry 541 in the panel certificates modulo 181. -/
noncomputable def e181x541 : Entry := ⟨((290,-2665,-430),(2615,170,710),(-670,-490,2585)),1,0,124⟩
/-- Rotation entry 542 in the panel certificates modulo 181. -/
noncomputable def e181x542 : Entry :=
  ⟨((-1090,-2215,1130),(2270,-1390,-535),(-1015,-730,-2410)),1,0,125⟩
/-- Rotation entry 543 in the panel certificates modulo 181. -/
noncomputable def e181x543 : Entry :=
  ⟨((-25,-2410,1250),(590,-1225,-2350),(-2650,-250,-535)),1,0,149⟩
/-- Rotation entry 544 in the panel certificates modulo 181. -/
noncomputable def e181x544 : Entry := ⟨((935,-2530,-310),(830,-10,2585),(-2410,-985,770)),1,0,152⟩
/-- Rotation entry 545 in the panel certificates modulo 181. -/
noncomputable def e181x545 : Entry :=
  ⟨((-310,-2695,110),(-1705,110,-2110),(2090,-310,-1705)),1,0,173⟩
/-- Rotation entry 546 in the panel certificates modulo 181. -/
noncomputable def e181x546 : Entry :=
  ⟨((-730,-2215,-1390),(1015,1090,-2270),(2410,-1130,535)),1,0,174⟩
/-- Rotation entry 547 in the panel certificates modulo 181. -/
noncomputable def e181x547 : Entry := ⟨((310,-110,2695),(-2090,1705,310),(1705,2110,-110)),1,0,175⟩
/-- Rotation entry 548 in the panel certificates modulo 181. -/
noncomputable def e181x548 : Entry :=
  ⟨((-1620,-1557,-1524),(1635,-2124,432),(-1440,-660,2205)),0,6,55⟩
/-- Rotation entry 549 in the panel certificates modulo 181. -/
noncomputable def e181x549 : Entry := ⟨((-765,660,2520),(2580,-171,828),(-360,-2628,579)),0,6,92⟩
/-- Rotation entry 550 in the panel certificates modulo 181. -/
noncomputable def e181x550 : Entry :=
  ⟨((1365,828,2196),(2340,-675,-1200),(-180,-2496,1053)),0,6,108⟩
/-- Rotation entry 551 in the panel certificates modulo 181. -/
noncomputable def e181x551 : Entry :=
  ⟨((1365,-1980,-1260),(1980,189,1848),(-1260,-1848,1539)),0,6,141⟩
/-- Rotation entry 552 in the panel certificates modulo 181. -/
noncomputable def e181x552 : Entry := ⟨((2040,-1755,-360),(1755,1848,936),(-360,-936,2523)),0,6,168⟩
/-- Rotation entry 553 in the panel certificates modulo 181. -/
noncomputable def e181x553 : Entry :=
  ⟨((-1755,-936,1848),(-360,2523,936),(-2040,360,-1755)),0,6,170⟩
/-- Rotation entry 554 in the panel certificates modulo 181. -/
noncomputable def e181x554 : Entry :=
  ⟨((-2040,1620,765),(-1620,-1173,-1836),(-765,-1836,1848)),0,6,176⟩
/-- Rotation entry 555 in the panel certificates modulo 181. -/
noncomputable def e181x555 : Entry :=
  ⟨((-765,-2040,1620),(2280,-1341,-612),(-1260,-1188,-2091)),0,6,180⟩
/-- Rotation entry 556 in the panel certificates modulo 181. -/
noncomputable def e181x556 : Entry :=
  ⟨((-1810,-151,2018),(-905,2482,-626),(-1810,-1090,-1705)),1,6,53⟩
/-- Rotation entry 557 in the panel certificates modulo 181. -/
noncomputable def e181x557 : Entry := ⟨((-360,-2685,-180),(2160,-180,-1635),(1605,-360,2160)),0,0,5⟩
/-- Rotation entry 558 in the panel certificates modulo 181. -/
noncomputable def e181x558 : Entry :=
  ⟨((-1635,-1620,-1440),(-1440,2160,-795),(1620,285,-2160)),0,0,42⟩
/-- Rotation entry 559 in the panel certificates modulo 181. -/
noncomputable def e181x559 : Entry := ⟨((-2205,-960,1260),(1440,-315,2280),(-660,2520,765)),0,0,77⟩
/-- Rotation entry 560 in the panel certificates modulo 181. -/
noncomputable def e181x560 : Entry :=
  ⟨((-2160,-1200,-1125),(-675,2340,-1200),(1500,-675,-2160)),0,0,133⟩
/-- Rotation entry 561 in the panel certificates modulo 181. -/
noncomputable def e181x561 : Entry :=
  ⟨((-1755,-360,-2040),(2040,-765,-1620),(-360,-2580,765)),0,0,174⟩
/-- Rotation entry 562 in the panel certificates modulo 181. -/
noncomputable def e181x562 : Entry := ⟨((1610,-1990,905),(1090,1705,1810),(-1895,-710,1810)),1,0,9⟩
/-- Rotation entry 563 in the panel certificates modulo 181. -/
noncomputable def e181x563 : Entry := ⟨((310,-2585,-770),(2530,10,985),(-935,-830,2410)),1,0,71⟩
/-- Rotation entry 564 in the panel certificates modulo 181. -/
noncomputable def e181x564 : Entry := ⟨((-410,-1865,1930),(535,-1970,-1790),(2630,110,665)),1,0,75⟩
/-- Rotation entry 565 in the panel certificates modulo 181. -/
noncomputable def e181x565 : Entry := ⟨((-985,-1510,2030),(2390,-1270,215),(830,1865,1790)),1,0,103⟩
/-- Rotation entry 566 in the panel certificates modulo 181. -/
noncomputable def e181x566 : Entry := ⟨((-170,-2615,-710),(2665,-290,430),(490,670,-2585)),1,0,129⟩
/-- Rotation entry 567 in the panel certificates modulo 181. -/
noncomputable def e181x567 : Entry :=
  ⟨((-1810,-1810,905),(710,-1705,-1990),(1895,-1090,1610)),1,0,144⟩
/-- Rotation entry 568 in the panel certificates modulo 181. -/
noncomputable def e181x568 : Entry := ⟨((-2530,-310,935),(-985,770,-2410),(-10,2585,830)),1,0,154⟩
/-- Rotation entry 569 in the panel certificates modulo 181. -/
noncomputable def e181x569 : Entry :=
  ⟨((1250,-2350,-535),(25,-590,2650),(-2410,-1225,-250)),1,0,170⟩
/-- Rotation entry 570 in the panel certificates modulo 181. -/
noncomputable def e181x570 : Entry := ⟨((2110,-110,1705),(-110,2695,310),(-1705,-310,2090)),1,0,179⟩
/-- Rotation entry 571 in the panel certificates modulo 181. -/
noncomputable def e181x571 : Entry :=
  ⟨((2160,-1416,-837),(-1605,-1512,-1584),(-360,-1755,2040)),0,6,164⟩
/-- Rotation entry 572 in the panel certificates modulo 181. -/
noncomputable def e181x572 : Entry := ⟨((-2700,-285,0),(-285,2700,0),(0,0,-2715)),0,0,12⟩
/-- Rotation entry 573 in the panel certificates modulo 181. -/
noncomputable def e181x573 : Entry :=
  ⟨((-2160,-795,-1440),(285,2160,-1620),(-1620,1440,1635)),0,0,19⟩
/-- Rotation entry 574 in the panel certificates modulo 181. -/
noncomputable def e181x574 : Entry :=
  ⟨((-795,-1440,-2160),(-2160,1620,-285),(1440,1635,-1620)),0,0,26⟩
/-- Rotation entry 575 in the panel certificates modulo 181. -/
noncomputable def e181x575 : Entry :=
  ⟨((1440,-795,-2160),(1635,-1440,1620),(-1620,-2160,-285)),0,0,34⟩
/-- Rotation entry 576 in the panel certificates modulo 181. -/
noncomputable def e181x576 : Entry :=
  ⟨((-1620,-285,-2160),(1635,1620,-1440),(1440,-2160,-795)),0,0,41⟩
/-- Rotation entry 577 in the panel certificates modulo 181. -/
noncomputable def e181x577 : Entry := ⟨((-360,-2160,1605),(-2685,180,-360),(-180,1635,2160)),0,0,48⟩
/-- Rotation entry 578 in the panel certificates modulo 181. -/
noncomputable def e181x578 : Entry := ⟨((-2685,-360,180),(360,-1605,2160),(180,-2160,-1635)),0,0,51⟩
/-- Rotation entry 579 in the panel certificates modulo 181. -/
noncomputable def e181x579 : Entry :=
  ⟨((2520,-765,-660),(-960,-1260,-2205),(-315,-2280,1440)),0,0,56⟩
/-- Rotation entry 580 in the panel certificates modulo 181. -/
noncomputable def e181x580 : Entry :=
  ⟨((-315,-960,2520),(1440,-2205,-660),(-2280,-1260,-765)),0,0,58⟩
/-- Rotation entry 581 in the panel certificates modulo 181. -/
noncomputable def e181x581 : Entry :=
  ⟨((-660,-1440,-2205),(2520,315,-960),(-765,2280,-1260)),0,0,64⟩
/-- Rotation entry 582 in the panel certificates modulo 181. -/
noncomputable def e181x582 : Entry := ⟨((765,-660,2520),(-1260,2205,960),(-2280,-1440,315)),0,0,66⟩
/-- Rotation entry 583 in the panel certificates modulo 181. -/
noncomputable def e181x583 : Entry := ⟨((-960,-2520,315),(2205,-660,1440),(-1260,765,2280)),0,0,74⟩
/-- Rotation entry 584 in the panel certificates modulo 181. -/
noncomputable def e181x584 : Entry :=
  ⟨((-660,-765,2520),(1440,-2280,-315),(-2205,-1260,-960)),0,0,76⟩
/-- Rotation entry 585 in the panel certificates modulo 181. -/
noncomputable def e181x585 : Entry :=
  ⟨((-660,-765,-2520),(-1440,2280,-315),(-2205,-1260,960)),0,0,82⟩
/-- Rotation entry 586 in the panel certificates modulo 181. -/
noncomputable def e181x586 : Entry :=
  ⟨((-2280,1440,315),(-765,-660,-2520),(-1260,-2205,960)),0,0,89⟩
/-- Rotation entry 587 in the panel certificates modulo 181. -/
noncomputable def e181x587 : Entry := ⟨((-1440,660,2205),(2280,765,1260),(315,-2520,960)),0,0,96⟩
/-- Rotation entry 588 in the panel certificates modulo 181. -/
noncomputable def e181x588 : Entry :=
  ⟨((-675,-2160,-1500),(2340,-1200,675),(1200,1125,-2160)),0,0,112⟩
/-- Rotation entry 589 in the panel certificates modulo 181. -/
noncomputable def e181x589 : Entry :=
  ⟨((555,-1260,-2340),(1260,-1980,1365),(-2340,-1365,180)),0,0,155⟩
/-- Rotation entry 590 in the panel certificates modulo 181. -/
noncomputable def e181x590 : Entry :=
  ⟨((-360,-765,-2580),(1755,-2040,360),(-2040,-1620,765)),0,0,171⟩
/-- Rotation entry 591 in the panel certificates modulo 181. -/
noncomputable def e181x591 : Entry :=
  ⟨((-2040,-765,-1620),(-360,2580,-765),(1755,-360,-2040)),0,0,175⟩
/-- Rotation entry 592 in the panel certificates modulo 181. -/
noncomputable def e181x592 : Entry :=
  ⟨((1705,-1810,1090),(-1990,-905,1610),(-710,-1810,-1895)),3,0,11⟩
/-- Rotation entry 593 in the panel certificates modulo 181. -/
noncomputable def e181x593 : Entry :=
  ⟨((-1790,-1390,1495),(1990,-745,1690),(-455,2210,1510)),3,0,14⟩
/-- Rotation entry 594 in the panel certificates modulo 181. -/
noncomputable def e181x594 : Entry := ⟨((-2450,425,1090),(1150,410,2425),(-215,-2650,550)),3,0,23⟩
/-- Rotation entry 595 in the panel certificates modulo 181. -/
noncomputable def e181x595 : Entry :=
  ⟨((-1015,-2030,1490),(-2470,490,-1015),(-490,1735,2030)),3,0,29⟩
/-- Rotation entry 596 in the panel certificates modulo 181. -/
noncomputable def e181x596 : Entry :=
  ⟨((-1495,-1790,-1390),(-1510,-455,2210),(1690,-1990,745)),3,0,31⟩
/-- Rotation entry 597 in the panel certificates modulo 181. -/
noncomputable def e181x597 : Entry := ⟨((-1930,-1790,665),(410,535,2630),(1865,-1970,110)),3,0,37⟩
/-- Rotation entry 598 in the panel certificates modulo 181. -/
noncomputable def e181x598 : Entry :=
  ⟨((-1690,-1145,1790),(2105,-590,1610),(-290,2390,1255)),3,0,44⟩
/-- Rotation entry 599 in the panel certificates modulo 181. -/
noncomputable def e181x599 : Entry := ⟨((-1930,-1865,410),(665,-110,2630),(1790,-1970,-535)),3,0,55⟩
/-- Rotation entry 600 in the panel certificates modulo 181. -/
noncomputable def e181x600 : Entry := ⟨((410,-2375,1250),(1250,-950,-2215),(2375,910,950)),3,0,62⟩
/-- Rotation entry 601 in the panel certificates modulo 181. -/
noncomputable def e181x601 : Entry :=
  ⟨((-745,-2210,-1390),(-1690,1510,-1495),(-1990,-455,1790)),3,0,71⟩
/-- Rotation entry 602 in the panel certificates modulo 181. -/
noncomputable def e181x602 : Entry := ⟨((-935,-2410,-830),(310,770,-2585),(2530,-985,10)),3,0,75⟩
/-- Rotation entry 603 in the panel certificates modulo 181. -/
noncomputable def e181x603 : Entry := ⟨((935,-830,-2410),(-2530,10,-985),(-310,-2585,770)),3,0,80⟩
/-- Rotation entry 604 in the panel certificates modulo 181. -/
noncomputable def e181x604 : Entry := ⟨((-2650,-425,410),(-215,2450,1150),(550,-1090,2425)),3,0,83⟩
/-- Rotation entry 605 in the panel certificates modulo 181. -/
noncomputable def e181x605 : Entry := ⟨((-2450,215,1150),(1090,-550,2425),(-425,-2650,-410)),3,0,92⟩
/-- Rotation entry 606 in the panel certificates modulo 181. -/
noncomputable def e181x606 : Entry :=
  ⟨((215,-2390,-1270),(1790,-830,1865),(2030,985,-1510)),3,0,103⟩
/-- Rotation entry 607 in the panel certificates modulo 181. -/
noncomputable def e181x607 : Entry := ⟨((-665,-910,2470),(2470,665,910),(910,-2470,-665)),3,0,106⟩
/-- Rotation entry 608 in the panel certificates modulo 181. -/
noncomputable def e181x608 : Entry := ⟨((215,-2030,1790),(2390,985,830),(-1270,1510,1865)),3,0,114⟩
/-- Rotation entry 609 in the panel certificates modulo 181. -/
noncomputable def e181x609 : Entry :=
  ⟨((-2590,-665,470),(770,-1490,2135),(265,-2170,-1610)),3,0,124⟩
/-- Rotation entry 610 in the panel certificates modulo 181. -/
noncomputable def e181x610 : Entry :=
  ⟨((-535,-2270,-1390),(1130,1090,-2215),(-2410,1015,-730)),3,0,131⟩
/-- Rotation entry 611 in the panel certificates modulo 181. -/
noncomputable def e181x611 : Entry :=
  ⟨((-1270,-1865,-1510),(2390,-830,-985),(215,-1790,2030)),3,0,132⟩
/-- Rotation entry 612 in the panel certificates modulo 181. -/
noncomputable def e181x612 : Entry := ⟨((250,-2650,535),(1225,590,2350),(2410,-25,-1250)),3,0,141⟩
/-- Rotation entry 613 in the panel certificates modulo 181. -/
noncomputable def e181x613 : Entry := ⟨((590,-2615,-430),(2135,730,-1510),(-1570,10,-2215)),3,0,144⟩
/-- Rotation entry 614 in the panel certificates modulo 181. -/
noncomputable def e181x614 : Entry :=
  ⟨((-2615,590,430),(-10,1570,-2215),(-730,-2135,-1510)),3,0,149⟩
/-- Rotation entry 615 in the panel certificates modulo 181. -/
noncomputable def e181x615 : Entry :=
  ⟨((-1090,-1895,1610),(-1705,-710,-1990),(-1810,1810,905)),3,0,152⟩
/-- Rotation entry 616 in the panel certificates modulo 181. -/
noncomputable def e181x616 : Entry :=
  ⟨((-2135,-1510,730),(-590,-430,-2615),(1570,-2215,10)),3,0,154⟩
/-- Rotation entry 617 in the panel certificates modulo 181. -/
noncomputable def e181x617 : Entry := ⟨((250,-2410,1225),(535,1250,2350),(2650,-25,-590)),3,0,173⟩
/-- Rotation entry 618 in the panel certificates modulo 181. -/
noncomputable def e181x618 : Entry := ⟨((1225,-2410,250),(-590,-25,2650),(2350,1250,535)),3,0,179⟩
/-- Rotation entry 619 in the panel certificates modulo 181. -/
noncomputable def e181x619 : Entry := ⟨((180,-2685,-360),(-2604,-72,-765),(-747,-396,2580)),0,1,36⟩
/-- Rotation entry 620 in the panel certificates modulo 181. -/
noncomputable def e181x620 : Entry :=
  ⟨((-1392,-756,-2205),(2205,-1260,-960),(-756,-2283,1260)),0,1,73⟩
/-- Rotation entry 621 in the panel certificates modulo 181. -/
noncomputable def e181x621 : Entry :=
  ⟨((-1323,-2364,180),(1836,-1152,-1635),(-1500,675,-2160)),0,1,107⟩
/-- Rotation entry 622 in the panel certificates modulo 181. -/
noncomputable def e181x622 : Entry :=
  ⟨((444,-2133,-1620),(-675,1500,-2160),(2592,756,-285)),0,1,108⟩
/-- Rotation entry 623 in the panel certificates modulo 181. -/
noncomputable def e181x623 : Entry := ⟨((-96,-2403,1260),(-2628,396,555),(675,1200,2340)),0,1,129⟩
/-- Rotation entry 624 in the panel certificates modulo 181. -/
noncomputable def e181x624 : Entry :=
  ⟨((1848,189,1980),(1539,-1848,-1260),(-1260,-1980,1365)),0,1,158⟩
/-- Rotation entry 625 in the panel certificates modulo 181. -/
noncomputable def e181x625 : Entry :=
  ⟨((-360,-1755,2040),(2523,-936,-360),(-936,-1848,-1755)),0,1,164⟩
/-- Rotation entry 626 in the panel certificates modulo 181. -/
noncomputable def e181x626 : Entry :=
  ⟨((-1755,-2040,-360),(-1416,837,2160),(1512,-1584,1605)),0,1,176⟩
/-- Rotation entry 627 in the panel certificates modulo 181. -/
noncomputable def e181x627 : Entry := ⟨((-828,-579,2520),(171,2628,660),(2580,-360,765)),0,1,180⟩
/-- Rotation entry 628 in the panel certificates modulo 181. -/
noncomputable def e181x628 : Entry :=
  ⟨((-837,-2040,-1584),(2160,360,-1605),(-1416,1755,-1512)),0,3,36⟩
/-- Rotation entry 629 in the panel certificates modulo 181. -/
noncomputable def e181x629 : Entry := ⟨((660,-765,2520),(2628,360,-579),(171,-2580,-828)),0,3,73⟩
/-- Rotation entry 630 in the panel certificates modulo 181. -/
noncomputable def e181x630 : Entry :=
  ⟨((675,-2340,-1200),(-2628,-555,-396),(-96,-1260,2403)),0,3,107⟩
/-- Rotation entry 631 in the panel certificates modulo 181. -/
noncomputable def e181x631 : Entry :=
  ⟨((-1467,-360,2256),(-1944,1605,-1008),(1200,2160,1125)),0,3,108⟩
/-- Rotation entry 632 in the panel certificates modulo 181. -/
noncomputable def e181x632 : Entry :=
  ⟨((-1200,-2340,-675),(-2403,1260,-96),(-396,-555,2628)),0,3,116⟩
/-- Rotation entry 633 in the panel certificates modulo 181. -/
noncomputable def e181x633 : Entry :=
  ⟨((1125,-2160,1200),(2448,795,-864),(-336,-1440,-2277)),0,3,125⟩
/-- Rotation entry 634 in the panel certificates modulo 181. -/
noncomputable def e181x634 : Entry :=
  ⟨((-1323,-180,2364),(-1836,-1635,-1152),(1500,-2160,675)),0,3,129⟩
/-- Rotation entry 635 in the panel certificates modulo 181. -/
noncomputable def e181x635 : Entry :=
  ⟨((-312,-180,2691),(2340,-1365,180),(-1341,-2340,-312)),0,3,158⟩
/-- Rotation entry 636 in the panel certificates modulo 181. -/
noncomputable def e181x636 : Entry :=
  ⟨((765,-2040,-1620),(-1848,765,-1836),(-1836,-1620,1173)),0,3,164⟩
/-- Rotation entry 637 in the panel certificates modulo 181. -/
noncomputable def e181x637 : Entry :=
  ⟨((-1755,-2040,-360),(936,-360,-2523),(1848,-1755,936)),0,3,176⟩
/-- Rotation entry 638 in the panel certificates modulo 181. -/
noncomputable def e181x638 : Entry :=
  ⟨((-1152,-2364,675),(-1836,1323,1500),(-1635,180,-2160)),0,4,36⟩
/-- Rotation entry 639 in the panel certificates modulo 181. -/
noncomputable def e181x639 : Entry := ⟨((1851,-1368,1440),(1440,2280,315),(-1368,549,2280)),0,4,73⟩
/-- Rotation entry 640 in the panel certificates modulo 181. -/
noncomputable def e181x640 : Entry :=
  ⟨((675,-1500,2160),(-1152,1836,1635),(-2364,-1323,-180)),0,4,108⟩
/-- Rotation entry 641 in the panel certificates modulo 181. -/
noncomputable def e181x641 : Entry :=
  ⟨((1125,-1200,2160),(1008,-1944,-1605),(-2256,-1467,360)),0,4,116⟩
/-- Rotation entry 642 in the panel certificates modulo 181. -/
noncomputable def e181x642 : Entry :=
  ⟨((-1200,675,2340),(-2196,828,-1365),(-1053,-2496,180)),0,4,125⟩
/-- Rotation entry 643 in the panel certificates modulo 181. -/
noncomputable def e181x643 : Entry :=
  ⟨((-675,-1200,-2340),(-2496,1053,180),(-828,-2196,1365)),0,4,129⟩
/-- Rotation entry 644 in the panel certificates modulo 181. -/
noncomputable def e181x644 : Entry := ⟨((396,-2403,1200),(555,1260,2340),(-2628,-96,675)),0,4,158⟩
/-- Rotation entry 645 in the panel certificates modulo 181. -/
noncomputable def e181x645 : Entry := ⟨((-828,579,2520),(-2580,-360,-765),(171,-2628,660)),0,4,164⟩
/-- Rotation entry 646 in the panel certificates modulo 181. -/
noncomputable def e181x646 : Entry :=
  ⟨((2040,-1620,-765),(1341,612,2280),(-1188,-2091,1260)),0,4,176⟩
/-- Rotation entry 647 in the panel certificates modulo 181. -/
noncomputable def e181x647 : Entry := ⟨((1620,444,2133),(-2160,675,1500),(-285,-2592,756)),0,6,116⟩
/-- Rotation entry 648 in the panel certificates modulo 181. -/
noncomputable def e181x648 : Entry :=
  ⟨((-2160,-1125,1200),(1605,-1008,1944),(360,-2256,-1467)),0,6,129⟩
/-- Rotation entry 649 in the panel certificates modulo 181. -/
noncomputable def e181x649 : Entry :=
  ⟨((960,-1827,-1764),(1260,1980,-1365),(-2205,336,-1548)),0,6,158⟩
/-- Rotation entry 650 in the panel certificates modulo 181. -/
noncomputable def e181x650 : Entry :=
  ⟨((-1605,-1512,-1584),(-2160,1416,837),(360,1755,-2040)),0,6,164⟩
/-- Rotation entry 651 in the panel certificates modulo 181. -/
noncomputable def e181x651 : Entry :=
  ⟨((-1620,-1173,-1836),(765,1836,-1848),(-2040,1620,765)),0,6,176⟩
/-- Rotation entry 652 in the panel certificates modulo 181. -/
noncomputable def e181x652 : Entry := ⟨((-2172,1629,0),(0,0,2715),(-1629,-2172,0)),0,1,0⟩
/-- Rotation entry 653 in the panel certificates modulo 181. -/
noncomputable def e181x653 : Entry := ⟨((-2205,1260,-960),(-660,765,2520),(-1440,-2280,315)),0,0,83⟩
/-- Rotation entry 654 in the panel certificates modulo 181. -/
noncomputable def e181x654 : Entry := ⟨((-960,-315,2520),(1260,2280,765),(-2205,1440,-660)),0,0,85⟩
/-- Rotation entry 655 in the panel certificates modulo 181. -/
noncomputable def e181x655 : Entry :=
  ⟨((-2340,-1365,-180),(1260,-1980,-1365),(-555,1260,-2340)),0,0,137⟩
/-- Rotation entry 656 in the panel certificates modulo 181. -/
noncomputable def e181x656 : Entry :=
  ⟨((-1260,-555,-2340),(1365,-2340,-180),(-1980,-1260,1365)),0,0,139⟩
/-- Rotation entry 657 in the panel certificates modulo 181. -/
noncomputable def e181x657 : Entry :=
  ⟨((-1620,765,-2040),(-2040,360,1755),(-765,-2580,-360)),0,0,159⟩
/-- Rotation entry 658 in the panel certificates modulo 181. -/
noncomputable def e181x658 : Entry :=
  ⟨((-2040,-765,-1620),(1755,-360,-2040),(-360,2580,-765)),0,0,175⟩
/-- Rotation entry 659 in the panel certificates modulo 181. -/
noncomputable def e181x659 : Entry :=
  ⟨((-1690,-290,2105),(-1790,-1255,-1610),(1145,-2390,590)),3,0,60⟩
/-- Rotation entry 660 in the panel certificates modulo 181. -/
noncomputable def e181x660 : Entry := ⟨((-228,-2160,1629),(171,1620,2172),(2700,-285,0)),0,3,9⟩
/-- Rotation entry 661 in the panel certificates modulo 181. -/
noncomputable def e181x661 : Entry := ⟨((0,0,2715),(1392,-2331,0),(-2331,-1392,0)),0,4,9⟩
/-- Rotation entry 662 in the panel certificates modulo 181. -/
noncomputable def e181x662 : Entry :=
  ⟨((-1605,-1512,-1584),(2160,-1416,-837),(360,1755,-2040)),0,6,164⟩
/-- Rotation entry 663 in the panel certificates modulo 181. -/
noncomputable def e181x663 : Entry :=
  ⟨((-1225,-938,2234),(-2410,730,-1015),(250,2441,1162)),3,6,108⟩
/-- Rotation entry 664 in the panel certificates modulo 181. -/
noncomputable def e181x664 : Entry :=
  ⟨((-795,-2160,-1440),(1440,-1620,1635),(2160,285,-1620)),0,0,28⟩
/-- Rotation entry 665 in the panel certificates modulo 181. -/
noncomputable def e181x665 : Entry :=
  ⟨((-2280,765,-1260),(1440,660,-2205),(-315,-2520,-960)),0,0,55⟩
/-- Rotation entry 666 in the panel certificates modulo 181. -/
noncomputable def e181x666 : Entry :=
  ⟨((-960,-2205,-1260),(-2520,660,765),(-315,1440,-2280)),0,0,98⟩
/-- Rotation entry 667 in the panel certificates modulo 181. -/
noncomputable def e181x667 : Entry :=
  ⟨((-2160,-675,-1500),(1125,1200,-2160),(1200,-2340,-675)),0,0,117⟩
/-- Rotation entry 668 in the panel certificates modulo 181. -/
noncomputable def e181x668 : Entry :=
  ⟨((-1260,-555,2340),(1980,1260,1365),(-1365,2340,-180)),0,0,153⟩
/-- Rotation entry 669 in the panel certificates modulo 181. -/
noncomputable def e181x669 : Entry := ⟨((-10,-2615,-730),(1570,590,-2135),(-2215,430,-1510)),3,0,56⟩
/-- Rotation entry 670 in the panel certificates modulo 181. -/
noncomputable def e181x670 : Entry :=
  ⟨((-2390,590,-1145),(1255,1610,-1790),(290,-2105,-1690)),3,0,73⟩
/-- Rotation entry 671 in the panel certificates modulo 181. -/
noncomputable def e181x671 : Entry :=
  ⟨((-1790,215,-2030),(1865,1270,-1510),(830,-2390,-985)),3,0,125⟩
/-- Rotation entry 672 in the panel certificates modulo 181. -/
noncomputable def e181x672 : Entry := ⟨((-770,-2410,985),(310,935,2530),(-2585,830,10)),3,0,137⟩
/-- Rotation entry 673 in the panel certificates modulo 181. -/
noncomputable def e181x673 : Entry :=
  ⟨((-2277,1200,-864),(336,-1125,-2448),(-1440,-2160,795)),0,3,31⟩
/-- Rotation entry 674 in the panel certificates modulo 181. -/
noncomputable def e181x674 : Entry :=
  ⟨((-1635,-2160,180),(1836,-1500,-1323),(-1152,675,-2364)),0,3,43⟩
/-- Rotation entry 675 in the panel certificates modulo 181. -/
noncomputable def e181x675 : Entry :=
  ⟨((1980,-1365,1260),(-189,-1980,-1848),(-1848,-1260,1539)),0,3,152⟩
/-- Rotation entry 676 in the panel certificates modulo 181. -/
noncomputable def e181x676 : Entry := ⟨((-2133,-756,1500),(1620,-285,2160),(-444,2592,675)),0,4,31⟩
/-- Rotation entry 677 in the panel certificates modulo 181. -/
noncomputable def e181x677 : Entry := ⟨((-1416,-1512,1755),(837,1584,2040),(2160,-1605,360)),0,4,43⟩
/-- Rotation entry 678 in the panel certificates modulo 181. -/
noncomputable def e181x678 : Entry :=
  ⟨((-1827,-1764,960),(-336,1548,2205),(-1980,1365,-1260)),0,4,152⟩
/-- Rotation entry 679 in the panel certificates modulo 181. -/
noncomputable def e181x679 : Entry :=
  ⟨((-180,-1899,1932),(2160,1068,1251),(-1635,1620,1440)),0,6,31⟩
/-- Rotation entry 680 in the panel certificates modulo 181. -/
noncomputable def e181x680 : Entry :=
  ⟨((-1635,-2160,180),(1620,-1068,1899),(-1440,1251,1932)),0,6,43⟩
/-- Rotation entry 681 in the panel certificates modulo 181. -/
noncomputable def e181x681 : Entry :=
  ⟨((-1365,-828,-2196),(180,2496,-1053),(2340,-675,-1200)),0,6,108⟩
/-- Rotation entry 682 in the panel certificates modulo 181. -/
noncomputable def e181x682 : Entry :=
  ⟨((-1260,-2340,-555),(-765,984,-2412),(2280,-963,-1116)),0,6,152⟩
/-- Rotation entry 683 in the panel certificates modulo 181. -/
noncomputable def e181x683 : Entry :=
  ⟨((1440,-1251,-1932),(-1620,1068,-1899),(-1635,-2160,180)),0,6,43⟩
/-- Rotation entry 684 in the panel certificates modulo 181. -/
noncomputable def e181x684 : Entry := ⟨((362,-2534,905),(-1810,-905,-1810),(1991,-362,-1810)),3,1,0⟩
/-- Rotation entry 685 in the panel certificates modulo 181. -/
noncomputable def e181x685 : Entry := ⟨((180,-2160,-1635),(-360,1605,-2160),(2685,360,-180)),0,0,51⟩
/-- Rotation entry 686 in the panel certificates modulo 181. -/
noncomputable def e181x686 : Entry :=
  ⟨((-1990,-1610,905),(710,-1895,-1810),(-1705,1090,-1810)),3,0,9⟩
/-- Rotation entry 687 in the panel certificates modulo 181. -/
noncomputable def e181x687 : Entry :=
  ⟨((-1610,905,1990),(-1090,1810,-1705),(-1895,-1810,-710)),3,0,10⟩
/-- Rotation entry 688 in the panel certificates modulo 181. -/
noncomputable def e181x688 : Entry :=
  ⟨((-2170,-1490,665),(-265,-770,-2590),(1610,-2135,470)),3,0,19⟩
/-- Rotation entry 689 in the panel certificates modulo 181. -/
noncomputable def e181x689 : Entry :=
  ⟨((1390,-1495,-1790),(-2210,-1510,-455),(745,-1690,1990)),3,0,26⟩
/-- Rotation entry 690 in the panel certificates modulo 181. -/
noncomputable def e181x690 : Entry := ⟨((470,-1610,2135),(665,2170,1490),(-2590,265,770)),3,0,41⟩
/-- Rotation entry 691 in the panel certificates modulo 181. -/
noncomputable def e181x691 : Entry := ⟨((-1930,-1865,410),(665,-110,2630),(-1790,1970,535)),3,0,55⟩
/-- Rotation entry 692 in the panel certificates modulo 181. -/
noncomputable def e181x692 : Entry :=
  ⟨((1970,-1790,-535),(-110,665,-2630),(-1865,-1930,-410)),3,0,64⟩
/-- Rotation entry 693 in the panel certificates modulo 181. -/
noncomputable def e181x693 : Entry :=
  ⟨((-730,-2615,-10),(-1510,430,-2215),(2135,-590,-1570)),3,0,76⟩
/-- Rotation entry 694 in the panel certificates modulo 181. -/
noncomputable def e181x694 : Entry := ⟨((665,-1430,2210),(1430,2110,935),(2210,-935,-1270)),3,0,82⟩
/-- Rotation entry 695 in the panel certificates modulo 181. -/
noncomputable def e181x695 : Entry :=
  ⟨((1790,-830,1865),(215,-2390,-1270),(-2030,-985,1510)),3,0,103⟩
/-- Rotation entry 696 in the panel certificates modulo 181. -/
noncomputable def e181x696 : Entry := ⟨((25,-2650,-590),(2410,-250,1225),(-1250,-535,2350)),3,0,168⟩
/-- Rotation entry 697 in the panel certificates modulo 181. -/
noncomputable def e181x697 : Entry := ⟨((2185,-1330,910),(70,1610,2185),(-1610,-1735,1330)),3,0,175⟩
/-- Rotation entry 698 in the panel certificates modulo 181. -/
noncomputable def e181x698 : Entry :=
  ⟨((-590,-25,2650),(1225,-2410,250),(-2350,-1250,-535)),3,0,179⟩
/-- Rotation entry 699 in the panel certificates modulo 181. -/
noncomputable def e181x699 : Entry := ⟨((1629,-2160,228),(0,-285,-2700),(-2172,-1620,171)),0,3,53⟩
/-- Rotation entry 700 in the panel certificates modulo 181. -/
noncomputable def e181x700 : Entry :=
  ⟨((-2091,-1620,-612),(-1188,2040,-1341),(-1260,765,2280)),0,3,74⟩
/-- Rotation entry 701 in the panel certificates modulo 181. -/
noncomputable def e181x701 : Entry :=
  ⟨((-1125,-2160,1200),(-2256,360,-1467),(-1008,1605,1944)),0,3,124⟩
/-- Rotation entry 702 in the panel certificates modulo 181. -/
noncomputable def e181x702 : Entry := ⟨((765,-360,2580),(2604,180,-747),(-72,2685,396)),0,3,163⟩
/-- Rotation entry 703 in the panel certificates modulo 181. -/
noncomputable def e181x703 : Entry :=
  ⟨((837,-2160,-1416),(-2040,360,-1755),(-1584,-1605,1512)),0,3,170⟩
/-- Rotation entry 704 in the panel certificates modulo 181. -/
noncomputable def e181x704 : Entry :=
  ⟨((-765,-2040,1620),(-1836,1620,1173),(-1848,-765,-1836)),0,3,180⟩
/-- Rotation entry 705 in the panel certificates modulo 181. -/
noncomputable def e181x705 : Entry := ⟨((-285,0,2700),(1620,-2172,171),(-2160,-1629,-228)),0,6,11⟩
/-- Rotation entry 706 in the panel certificates modulo 181. -/
noncomputable def e181x706 : Entry :=
  ⟨((-2340,-984,-963),(1260,-765,-2280),(555,-2412,1116)),0,6,74⟩
/-- Rotation entry 707 in the panel certificates modulo 181. -/
noncomputable def e181x707 : Entry := ⟨((-2520,579,828),(-765,360,-2580),(-660,-2628,-171)),0,6,163⟩
/-- Rotation entry 708 in the panel certificates modulo 181. -/
noncomputable def e181x708 : Entry :=
  ⟨((-2280,1341,612),(-1260,-1188,-2091),(-765,-2040,1620)),0,6,180⟩
/-- Rotation entry 709 in the panel certificates modulo 181. -/
noncomputable def e181x709 : Entry :=
  ⟨((-905,626,2482),(-1810,1705,-1090),(-1810,-2018,-151)),3,6,53⟩
/-- Rotation entry 710 in the panel certificates modulo 181. -/
noncomputable def e181x710 : Entry :=
  ⟨((-1620,-2160,-285),(1440,-795,-2160),(-1635,1440,-1620)),0,0,34⟩
/-- Rotation entry 711 in the panel certificates modulo 181. -/
noncomputable def e181x711 : Entry :=
  ⟨((-1980,1260,1365),(1260,-555,2340),(-1365,-2340,180)),0,0,148⟩
/-- Rotation entry 712 in the panel certificates modulo 181. -/
noncomputable def e181x712 : Entry := ⟨((-2615,-730,10),(-430,1510,-2215),(590,-2135,-1570)),3,0,89⟩
/-- Rotation entry 713 in the panel certificates modulo 181. -/
noncomputable def e181x713 : Entry := ⟨((-1610,-265,2170),(470,2590,665),(-2135,770,-1490)),3,0,130⟩
/-- Rotation entry 714 in the panel certificates modulo 181. -/
noncomputable def e181x714 : Entry := ⟨((-2700,0,-285),(-171,2172,1620),(-228,-1629,2160)),0,1,11⟩
/-- Rotation entry 715 in the panel certificates modulo 181. -/
noncomputable def e181x715 : Entry :=
  ⟨((-1524,-1557,1620),(-2205,660,-1440),(432,-2124,-1635)),0,1,74⟩
/-- Rotation entry 716 in the panel certificates modulo 181. -/
noncomputable def e181x716 : Entry :=
  ⟨((-612,-1341,2280),(2091,1188,1260),(-1620,2040,765)),0,1,163⟩
/-- Rotation entry 717 in the panel certificates modulo 181. -/
noncomputable def e181x717 : Entry := ⟨((72,-2685,-396),(2604,180,-747),(-765,360,-2580)),0,3,163⟩
/-- Rotation entry 718 in the panel certificates modulo 181. -/
noncomputable def e181x718 : Entry := ⟨((-171,-2172,1620),(-228,1629,2160),(2700,0,285)),0,4,11⟩
/-- Rotation entry 719 in the panel certificates modulo 181. -/
noncomputable def e181x719 : Entry := ⟨((1008,-69,2520),(2331,-1008,-960),(-960,-2520,315)),0,4,74⟩
/-- Rotation entry 720 in the panel certificates modulo 181. -/
noncomputable def e181x720 : Entry :=
  ⟨((837,-1416,-2160),(2040,1755,-360),(1584,-1512,1605)),0,4,163⟩
/-- Rotation entry 721 in the panel certificates modulo 181. -/
noncomputable def e181x721 : Entry := ⟨((-765,-2580,360),(2040,-360,1755),(-1620,765,2040)),0,0,170⟩
/-- Rotation entry 722 in the panel certificates modulo 181. -/
noncomputable def e181x722 : Entry :=
  ⟨((-2210,-1510,-455),(-745,1690,-1990),(1390,-1495,-1790)),3,0,26⟩
/-- Rotation entry 723 in the panel certificates modulo 181. -/
noncomputable def e181x723 : Entry := ⟨((936,-1848,1755),(2523,936,-360),(-360,1755,2040)),0,4,180⟩
/-- Rotation entry 724 in the panel certificates modulo 181. -/
noncomputable def e181x724 : Entry :=
  ⟨((-2185,70,1610),(910,-2185,1330),(-1330,-1610,-1735)),3,0,163⟩
/-- Rotation entry 725 in the panel certificates modulo 181. -/
noncomputable def e181x725 : Entry := ⟨((-2133,444,1620),(756,2592,285),(-1500,675,-2160)),0,4,107⟩
/-- Rotation entry 726 in the panel certificates modulo 181. -/
noncomputable def e181x726 : Entry := ⟨((455,862,2534),(1790,-2009,362),(-1990,-1610,905)),3,6,9⟩
/-- Rotation entry 727 in the panel certificates modulo 181. -/
noncomputable def e181x727 : Entry :=
  ⟨((-2160,-1620,-285),(1440,-1635,-1620),(-795,1440,-2160)),0,0,24⟩
/-- Rotation entry 728 in the panel certificates modulo 181. -/
noncomputable def e181x728 : Entry :=
  ⟨((-2135,-470,-1610),(-1490,-665,2170),(770,-2590,-265)),1,0,23⟩
/-- Rotation entry 729 in the panel certificates modulo 181. -/
noncomputable def e181x729 : Entry :=
  ⟨((-2590,-250,-775),(250,2215,-1550),(775,-1550,-2090)),1,0,44⟩
/-- Rotation entry 730 in the panel certificates modulo 181. -/
noncomputable def e181x730 : Entry :=
  ⟨((-745,-1390,2210),(1990,-1790,-455),(1690,1495,1510)),1,0,74⟩
/-- Rotation entry 731 in the panel certificates modulo 181. -/
noncomputable def e181x731 : Entry := ⟨((-1990,455,1790),(1690,1510,1495),(745,-2210,1390)),1,0,80⟩
/-- Rotation entry 732 in the panel certificates modulo 181. -/
noncomputable def e181x732 : Entry :=
  ⟨((-1810,-1810,905),(710,-1705,-1990),(-1895,1090,-1610)),1,0,144⟩
/-- Rotation entry 733 in the panel certificates modulo 181. -/
noncomputable def e181x733 : Entry := ⟨((-1250,535,2350),(25,2650,-590),(-2410,-250,-1225)),1,0,163⟩
/-- Rotation entry 734 in the panel certificates modulo 181. -/
noncomputable def e181x734 : Entry :=
  ⟨((-2185,-70,1610),(1330,-1610,1735),(-910,-2185,-1330)),1,0,168⟩
/-- Rotation entry 735 in the panel certificates modulo 181. -/
noncomputable def e181x735 : Entry :=
  ⟨((-1635,-180,2160),(-1152,2364,-675),(-1836,-1323,-1500)),0,1,37⟩
/-- Rotation entry 736 in the panel certificates modulo 181. -/
noncomputable def e181x736 : Entry := ⟨((-315,-2520,-960),(-216,987,-2520),(-2688,216,315)),0,1,55⟩
/-- Rotation entry 737 in the panel certificates modulo 181. -/
noncomputable def e181x737 : Entry :=
  ⟨((444,-2133,-1620),(-675,1500,-2160),(-2592,-756,285)),0,1,108⟩
/-- Rotation entry 738 in the panel certificates modulo 181. -/
noncomputable def e181x738 : Entry :=
  ⟨((-2496,-1053,-180),(-828,2196,-1365),(-675,1200,2340)),0,1,132⟩
/-- Rotation entry 739 in the panel certificates modulo 181. -/
noncomputable def e181x739 : Entry :=
  ⟨((1365,-1980,-1260),(-1548,336,-2205),(-1764,-1827,960)),0,1,141⟩
/-- Rotation entry 740 in the panel certificates modulo 181. -/
noncomputable def e181x740 : Entry :=
  ⟨((-1836,-1173,1620),(-765,-1620,-2040),(-1848,1836,-765)),0,1,179⟩
/-- Rotation entry 741 in the panel certificates modulo 181. -/
noncomputable def e181x741 : Entry :=
  ⟨((-1440,-2160,795),(336,-1125,-2448),(-2277,1200,-864)),0,3,31⟩
/-- Rotation entry 742 in the panel certificates modulo 181. -/
noncomputable def e181x742 : Entry :=
  ⟨((-2160,360,-1605),(-1200,1467,1944),(-1125,-2256,1008)),0,6,37⟩
/-- Rotation entry 743 in the panel certificates modulo 181. -/
noncomputable def e181x743 : Entry :=
  ⟨((1260,-2091,1188),(765,1620,2040),(-2280,-612,1341)),0,6,179⟩
/-- Rotation entry 744 in the panel certificates modulo 181. -/
noncomputable def e181x744 : Entry := ⟨((-1430,-665,-2210),(2249,182,-1510),(518,-2626,455)),1,1,92⟩
/-- Rotation entry 745 in the panel certificates modulo 181. -/
noncomputable def e181x745 : Entry := ⟨((985,-2390,-830),(10,-887,2566),(-2530,-934,-313)),1,6,108⟩
/-- Rotation entry 746 in the panel certificates modulo 181. -/
noncomputable def e181x746 : Entry := ⟨((-1635,180,-2160),(-180,2685,360),(-2160,-360,1605)),0,0,36⟩
/-- Rotation entry 747 in the panel certificates modulo 181. -/
noncomputable def e181x747 : Entry :=
  ⟨((-1440,-795,-2160),(1620,-2160,-285),(-1635,-1440,1620)),0,0,39⟩
/-- Rotation entry 748 in the panel certificates modulo 181. -/
noncomputable def e181x748 : Entry :=
  ⟨((-2160,1605,360),(-180,360,-2685),(-1635,-2160,-180)),0,0,44⟩
/-- Rotation entry 749 in the panel certificates modulo 181. -/
noncomputable def e181x749 : Entry :=
  ⟨((-960,-1260,-2205),(2520,-765,-660),(315,2280,-1440)),0,0,56⟩
/-- Rotation entry 750 in the panel certificates modulo 181. -/
noncomputable def e181x750 : Entry :=
  ⟨((-2205,1440,-660),(-960,-315,2520),(-1260,-2280,-765)),0,0,85⟩
/-- Rotation entry 751 in the panel certificates modulo 181. -/
noncomputable def e181x751 : Entry := ⟨((-900,-660,-2475),(660,2475,-900),(-2475,900,660)),0,0,106⟩
/-- Rotation entry 752 in the panel certificates modulo 181. -/
noncomputable def e181x752 : Entry :=
  ⟨((-1200,-675,-2340),(1125,2160,-1200),(-2160,1500,675)),0,0,124⟩
/-- Rotation entry 753 in the panel certificates modulo 181. -/
noncomputable def e181x753 : Entry :=
  ⟨((765,-2040,-1620),(-360,-1755,2040),(-2580,-360,-765)),0,0,164⟩
/-- Rotation entry 754 in the panel certificates modulo 181. -/
noncomputable def e181x754 : Entry :=
  ⟨((-1705,1090,-1810),(710,-1895,-1810),(-1990,-1610,905)),3,0,9⟩
/-- Rotation entry 755 in the panel certificates modulo 181. -/
noncomputable def e181x755 : Entry :=
  ⟨((-1990,745,-1690),(-455,2210,1510),(-1790,-1390,1495)),3,0,14⟩
/-- Rotation entry 756 in the panel certificates modulo 181. -/
noncomputable def e181x756 : Entry :=
  ⟨((-1790,-1690,-1145),(-1610,2105,-590),(1255,290,-2390)),3,0,48⟩
/-- Rotation entry 757 in the panel certificates modulo 181. -/
noncomputable def e181x757 : Entry := ⟨((1500,-2160,675),(1836,1635,1152),(1323,180,-2364)),0,3,129⟩
/-- Rotation entry 758 in the panel certificates modulo 181. -/
noncomputable def e181x758 : Entry := ⟨((1510,-2215,430),(2135,1570,590),(-730,10,2615)),3,0,86⟩
/-- Rotation entry 759 in the panel certificates modulo 181. -/
noncomputable def e181x759 : Entry := ⟨((-830,-10,-2585),(2410,-985,-770),(-935,-2530,310)),3,0,143⟩
/-- Rotation entry 760 in the panel certificates modulo 181. -/
noncomputable def e181x760 : Entry := ⟨((-1008,-960,-2331),(2520,-315,-960),(69,-2520,1008)),0,3,87⟩
/-- Rotation entry 761 in the panel certificates modulo 181. -/
noncomputable def e181x761 : Entry := ⟨((-2628,-555,-396),(-675,2340,1200),(96,1260,-2403)),0,3,107⟩
/-- Rotation entry 762 in the panel certificates modulo 181. -/
noncomputable def e181x762 : Entry :=
  ⟨((1944,-1605,1008),(-1467,-360,2256),(-1200,-2160,-1125)),0,3,108⟩
/-- Rotation entry 763 in the panel certificates modulo 181. -/
noncomputable def e181x763 : Entry :=
  ⟨((-1836,-1635,-1152),(-1323,-180,2364),(-1500,2160,-675)),0,3,129⟩
/-- Rotation entry 764 in the panel certificates modulo 181. -/
noncomputable def e181x764 : Entry :=
  ⟨((-2691,180,-312),(-180,1365,2340),(-312,-2340,1341)),0,3,151⟩
/-- Rotation entry 765 in the panel certificates modulo 181. -/
noncomputable def e181x765 : Entry :=
  ⟨((-189,-1980,-1848),(1980,-1365,1260),(1848,1260,-1539)),0,3,152⟩
/-- Rotation entry 766 in the panel certificates modulo 181. -/
noncomputable def e181x766 : Entry := ⟨((-984,-963,2340),(765,2280,1260),(2412,-1116,555)),0,4,87⟩
/-- Rotation entry 767 in the panel certificates modulo 181. -/
noncomputable def e181x767 : Entry :=
  ⟨((180,-1365,-2340),(2496,-828,675),(-1053,-2196,1200)),0,4,151⟩
/-- Rotation entry 768 in the panel certificates modulo 181. -/
noncomputable def e181x768 : Entry :=
  ⟨((-675,96,-2628),(1200,-2403,-396),(-2340,-1260,555)),0,6,151⟩
/-- Rotation entry 769 in the panel certificates modulo 181. -/
noncomputable def e181x769 : Entry := ⟨((-1810,362,1991),(-1810,905,-1810),(905,2534,362)),1,5,0⟩
/-- Rotation entry 770 in the panel certificates modulo 181. -/
noncomputable def e181x770 : Entry := ⟨((1810,362,1991),(1810,905,-1810),(-905,2534,362)),4,5,0⟩
/-- Rotation entry 771 in the panel certificates modulo 181. -/
noncomputable def e181x771 : Entry := ⟨((1605,2160,-360),(-360,-180,-2685),(2160,-1635,-180)),0,0,2⟩
/-- Rotation entry 772 in the panel certificates modulo 181. -/
noncomputable def e181x772 : Entry := ⟨((-360,2685,-180),(-2160,-180,1635),(1605,360,2160)),0,0,3⟩
/-- Rotation entry 773 in the panel certificates modulo 181. -/
noncomputable def e181x773 : Entry := ⟨((-360,2685,180),(-1605,-360,2160),(2160,180,1635)),0,0,4⟩
/-- Rotation entry 774 in the panel certificates modulo 181. -/
noncomputable def e181x774 : Entry := ⟨((360,2685,-180),(2160,-180,1635),(-1605,360,2160)),0,0,6⟩
/-- Rotation entry 775 in the panel certificates modulo 181. -/
noncomputable def e181x775 : Entry := ⟨((2160,1635,180),(1605,-2160,360),(-360,180,2685)),0,0,7⟩
/-- Rotation entry 776 in the panel certificates modulo 181. -/
noncomputable def e181x776 : Entry := ⟨((285,2700,0),(2700,-285,0),(0,0,2715)),0,0,9⟩
/-- Rotation entry 777 in the panel certificates modulo 181. -/
noncomputable def e181x777 : Entry := ⟨((285,0,2700),(0,-2715,0),(-2700,0,285)),0,0,10⟩
/-- Rotation entry 778 in the panel certificates modulo 181. -/
noncomputable def e181x778 : Entry := ⟨((-285,0,2700),(0,-2715,0),(2700,0,285)),0,0,11⟩
/-- Rotation entry 779 in the panel certificates modulo 181. -/
noncomputable def e181x779 : Entry := ⟨((-285,2700,0),(-2700,-285,0),(0,0,2715)),0,0,12⟩
/-- Rotation entry 780 in the panel certificates modulo 181. -/
noncomputable def e181x780 : Entry := ⟨((-2160,795,1440),(-285,2160,-1620),(1620,1440,1635)),0,0,14⟩
/-- Rotation entry 781 in the panel certificates modulo 181. -/
noncomputable def e181x781 : Entry := ⟨((2160,795,1440),(285,2160,-1620),(-1620,1440,1635)),0,0,19⟩
/-- Rotation entry 782 in the panel certificates modulo 181. -/
noncomputable def e181x782 : Entry := ⟨((2160,795,-1440),(1620,-1440,1635),(285,2160,1620)),0,0,20⟩
/-- Rotation entry 783 in the panel certificates modulo 181. -/
noncomputable def e181x783 : Entry :=
  ⟨((2160,-285,1620),(-1440,-1620,1635),(-795,2160,1440)),0,0,21⟩
/-- Rotation entry 784 in the panel certificates modulo 181. -/
noncomputable def e181x784 : Entry :=
  ⟨((-2160,285,1620),(-1440,-1620,-1635),(-795,2160,-1440)),0,0,22⟩
/-- Rotation entry 785 in the panel certificates modulo 181. -/
noncomputable def e181x785 : Entry :=
  ⟨((2160,1620,-285),(795,-1440,-2160),(1440,-1635,1620)),0,0,23⟩
/-- Rotation entry 786 in the panel certificates modulo 181. -/
noncomputable def e181x786 : Entry :=
  ⟨((2160,1620,285),(1440,-1635,-1620),(-795,1440,-2160)),0,0,24⟩
/-- Rotation entry 787 in the panel certificates modulo 181. -/
noncomputable def e181x787 : Entry := ⟨((2160,285,1620),(1440,-1620,-1635),(795,2160,-1440)),0,0,27⟩
/-- Rotation entry 788 in the panel certificates modulo 181. -/
noncomputable def e181x788 : Entry := ⟨((-2160,-285,1620),(1440,-1620,1635),(795,2160,1440)),0,0,28⟩
/-- Rotation entry 789 in the panel certificates modulo 181. -/
noncomputable def e181x789 : Entry := ⟨((2160,1605,360),(-1635,2160,180),(-180,-360,2685)),0,0,29⟩
/-- Rotation entry 790 in the panel certificates modulo 181. -/
noncomputable def e181x790 : Entry := ⟨((-1635,2160,-180),(-2160,-1605,360),(180,360,2685)),0,0,30⟩
/-- Rotation entry 791 in the panel certificates modulo 181. -/
noncomputable def e181x791 : Entry :=
  ⟨((-1635,1620,1440),(1440,2160,-795),(-1620,285,-2160)),0,0,31⟩
/-- Rotation entry 792 in the panel certificates modulo 181. -/
noncomputable def e181x792 : Entry := ⟨((-1635,180,2160),(180,-2685,360),(2160,360,1605)),0,0,35⟩
/-- Rotation entry 793 in the panel certificates modulo 181. -/
noncomputable def e181x793 : Entry := ⟨((-180,2685,360),(-1635,180,-2160),(2160,360,-1605)),0,0,36⟩
/-- Rotation entry 794 in the panel certificates modulo 181. -/
noncomputable def e181x794 : Entry := ⟨((180,2685,360),(1635,180,-2160),(-2160,360,-1605)),0,0,37⟩
/-- Rotation entry 795 in the panel certificates modulo 181. -/
noncomputable def e181x795 : Entry := ⟨((1635,180,2160),(-180,-2685,360),(-2160,360,1605)),0,0,38⟩
/-- Rotation entry 796 in the panel certificates modulo 181. -/
noncomputable def e181x796 : Entry := ⟨((1635,1620,1440),(-1440,2160,-795),(1620,285,-2160)),0,0,42⟩
/-- Rotation entry 797 in the panel certificates modulo 181. -/
noncomputable def e181x797 : Entry := ⟨((1635,2160,-180),(2160,-1605,360),(-180,360,2685)),0,0,43⟩
/-- Rotation entry 798 in the panel certificates modulo 181. -/
noncomputable def e181x798 : Entry := ⟨((-2160,1605,360),(1635,2160,180),(180,-360,2685)),0,0,44⟩
/-- Rotation entry 799 in the panel certificates modulo 181. -/
noncomputable def e181x799 : Entry := ⟨((360,1605,2160),(-180,-2160,1635),(-2685,360,180)),0,0,45⟩
/-- Rotation entry 800 in the panel certificates modulo 181. -/
noncomputable def e181x800 : Entry := ⟨((360,2160,1605),(2685,-180,-360),(-180,1635,-2160)),0,0,47⟩
/-- Rotation entry 801 in the panel certificates modulo 181. -/
noncomputable def e181x801 : Entry := ⟨((180,1635,2160),(-2685,-180,360),(-360,2160,-1605)),0,0,49⟩
/-- Rotation entry 802 in the panel certificates modulo 181. -/
noncomputable def e181x802 : Entry := ⟨((-360,2160,1605),(-2685,-180,-360),(180,1635,-2160)),0,0,50⟩
/-- Rotation entry 803 in the panel certificates modulo 181. -/
noncomputable def e181x803 : Entry := ⟨((-360,1605,2160),(180,-2160,1635),(2685,360,180)),0,0,52⟩
/-- Rotation entry 804 in the panel certificates modulo 181. -/
noncomputable def e181x804 : Entry := ⟨((0,285,2700),(0,-2700,285),(2715,0,0)),0,0,53⟩
/-- Rotation entry 805 in the panel certificates modulo 181. -/
noncomputable def e181x805 : Entry := ⟨((315,2520,960),(1440,660,-2205),(2280,-765,1260)),0,0,55⟩
/-- Rotation entry 806 in the panel certificates modulo 181. -/
noncomputable def e181x806 : Entry := ⟨((2520,660,-765),(960,-2205,1260),(315,1440,2280)),0,0,57⟩
/-- Rotation entry 807 in the panel certificates modulo 181. -/
noncomputable def e181x807 : Entry := ⟨((-315,2520,960),(-1440,660,-2205),(-2280,-765,1260)),0,0,62⟩
/-- Rotation entry 808 in the panel certificates modulo 181. -/
noncomputable def e181x808 : Entry := ⟨((-2520,-315,960),(765,-2280,1260),(660,1440,2205)),0,0,64⟩
/-- Rotation entry 809 in the panel certificates modulo 181. -/
noncomputable def e181x809 : Entry := ⟨((2520,-315,960),(-765,-2280,1260),(-660,1440,2205)),0,0,69⟩
/-- Rotation entry 810 in the panel certificates modulo 181. -/
noncomputable def e181x810 : Entry := ⟨((1260,2280,-765),(-2205,1440,660),(960,315,2520)),0,0,71⟩
/-- Rotation entry 811 in the panel certificates modulo 181. -/
noncomputable def e181x811 : Entry := ⟨((-660,2520,765),(-1440,315,-2280),(2205,960,-1260)),0,0,77⟩
/-- Rotation entry 812 in the panel certificates modulo 181. -/
noncomputable def e181x812 : Entry :=
  ⟨((-1440,315,2280),(-2205,-960,-1260),(-660,2520,-765)),0,0,79⟩
/-- Rotation entry 813 in the panel certificates modulo 181. -/
noncomputable def e181x813 : Entry :=
  ⟨((-1260,-765,2280),(-2205,-660,-1440),(-960,2520,315)),0,0,81⟩
/-- Rotation entry 814 in the panel certificates modulo 181. -/
noncomputable def e181x814 : Entry :=
  ⟨((-1440,2280,-315),(-660,-765,-2520),(2205,1260,-960)),0,0,82⟩
/-- Rotation entry 815 in the panel certificates modulo 181. -/
noncomputable def e181x815 : Entry := ⟨((-660,765,2520),(-2205,1260,-960),(1440,2280,-315)),0,0,83⟩
/-- Rotation entry 816 in the panel certificates modulo 181. -/
noncomputable def e181x816 : Entry := ⟨((1440,315,2280),(2205,-960,-1260),(660,2520,-765)),0,0,86⟩
/-- Rotation entry 817 in the panel certificates modulo 181. -/
noncomputable def e181x817 : Entry := ⟨((660,-1440,2205),(-765,-2280,-1260),(-2520,315,960)),0,0,87⟩
/-- Rotation entry 818 in the panel certificates modulo 181. -/
noncomputable def e181x818 : Entry := ⟨((-1260,960,2205),(-765,-2520,660),(-2280,315,-1440)),0,0,88⟩
/-- Rotation entry 819 in the panel certificates modulo 181. -/
noncomputable def e181x819 : Entry := ⟨((1260,960,2205),(765,-2520,660),(2280,315,-1440)),0,0,93⟩
/-- Rotation entry 820 in the panel certificates modulo 181. -/
noncomputable def e181x820 : Entry := ⟨((2280,-1260,765),(1440,2205,-660),(-315,960,2520)),0,0,97⟩
/-- Rotation entry 821 in the panel certificates modulo 181. -/
noncomputable def e181x821 : Entry := ⟨((315,2280,1440),(-2520,765,-660),(-960,-1260,2205)),0,0,102⟩
/-- Rotation entry 822 in the panel certificates modulo 181. -/
noncomputable def e181x822 : Entry := ⟨((-900,2475,-660),(2475,660,-900),(660,900,2475)),0,0,104⟩
/-- Rotation entry 823 in the panel certificates modulo 181. -/
noncomputable def e181x823 : Entry := ⟨((900,2475,-660),(-2475,660,-900),(-660,900,2475)),0,0,105⟩
/-- Rotation entry 824 in the panel certificates modulo 181. -/
noncomputable def e181x824 : Entry :=
  ⟨((2160,1200,-1125),(-1500,675,-2160),(-675,2340,1200)),0,0,107⟩
/-- Rotation entry 825 in the panel certificates modulo 181. -/
noncomputable def e181x825 : Entry :=
  ⟨((675,-1500,2160),(-1200,-2160,-1125),(-2340,675,1200)),0,0,108⟩
/-- Rotation entry 826 in the panel certificates modulo 181. -/
noncomputable def e181x826 : Entry :=
  ⟨((-675,-1500,2160),(1200,-2160,-1125),(2340,675,1200)),0,0,113⟩
/-- Rotation entry 827 in the panel certificates modulo 181. -/
noncomputable def e181x827 : Entry :=
  ⟨((1200,-675,2340),(-2160,-1500,675),(1125,-2160,-1200)),0,0,115⟩
/-- Rotation entry 828 in the panel certificates modulo 181. -/
noncomputable def e181x828 : Entry :=
  ⟨((-900,-660,2475),(-660,-2475,-900),(-2475,900,-660)),0,0,119⟩
/-- Rotation entry 829 in the panel certificates modulo 181. -/
noncomputable def e181x829 : Entry := ⟨((-900,2475,660),(-2475,-660,-900),(660,900,-2475)),0,0,120⟩
/-- Rotation entry 830 in the panel certificates modulo 181. -/
noncomputable def e181x830 : Entry := ⟨((900,2475,660),(2475,-660,-900),(-660,900,-2475)),0,0,121⟩
/-- Rotation entry 831 in the panel certificates modulo 181. -/
noncomputable def e181x831 : Entry := ⟨((900,-660,2475),(660,-2475,-900),(2475,900,-660)),0,0,122⟩
/-- Rotation entry 832 in the panel certificates modulo 181. -/
noncomputable def e181x832 : Entry := ⟨((1125,1200,2160),(1200,-2340,675),(2160,675,-1500)),0,0,123⟩
/-- Rotation entry 833 in the panel certificates modulo 181. -/
noncomputable def e181x833 : Entry := ⟨((1125,2160,-1200),(-2160,1500,675),(1200,675,2340)),0,0,124⟩
/-- Rotation entry 834 in the panel certificates modulo 181. -/
noncomputable def e181x834 : Entry :=
  ⟨((-1125,1200,2160),(-1200,-2340,675),(-2160,675,-1500)),0,0,126⟩
/-- Rotation entry 835 in the panel certificates modulo 181. -/
noncomputable def e181x835 : Entry :=
  ⟨((675,2340,-1200),(2160,-1200,-1125),(1500,675,2160)),0,0,128⟩
/-- Rotation entry 836 in the panel certificates modulo 181. -/
noncomputable def e181x836 : Entry :=
  ⟨((-675,2340,-1200),(-2160,-1200,-1125),(-1500,675,2160)),0,0,133⟩
/-- Rotation entry 837 in the panel certificates modulo 181. -/
noncomputable def e181x837 : Entry := ⟨((-2340,1365,180),(555,1260,-2340),(1260,1980,1365)),0,0,136⟩
/-- Rotation entry 838 in the panel certificates modulo 181. -/
noncomputable def e181x838 : Entry :=
  ⟨((2340,1365,180),(-555,1260,-2340),(-1260,1980,1365)),0,0,137⟩
/-- Rotation entry 839 in the panel certificates modulo 181. -/
noncomputable def e181x839 : Entry :=
  ⟨((2340,-180,1365),(555,-2340,-1260),(1260,1365,-1980)),0,0,138⟩
/-- Rotation entry 840 in the panel certificates modulo 181. -/
noncomputable def e181x840 : Entry :=
  ⟨((180,2340,1365),(-1365,1260,-1980),(2340,555,-1260)),0,0,140⟩
/-- Rotation entry 841 in the panel certificates modulo 181. -/
noncomputable def e181x841 : Entry :=
  ⟨((-1365,1980,1260),(-180,1365,-2340),(2340,1260,555)),0,0,141⟩
/-- Rotation entry 842 in the panel certificates modulo 181. -/
noncomputable def e181x842 : Entry :=
  ⟨((1260,2340,-555),(-1365,180,-2340),(-1980,1365,1260)),0,0,142⟩
/-- Rotation entry 843 in the panel certificates modulo 181. -/
noncomputable def e181x843 : Entry :=
  ⟨((-1260,2340,-555),(1365,180,-2340),(1980,1365,1260)),0,0,143⟩
/-- Rotation entry 844 in the panel certificates modulo 181. -/
noncomputable def e181x844 : Entry := ⟨((1365,1980,1260),(180,1365,-2340),(-2340,1260,555)),0,0,144⟩
/-- Rotation entry 845 in the panel certificates modulo 181. -/
noncomputable def e181x845 : Entry :=
  ⟨((-180,2340,1365),(1365,1260,-1980),(-2340,555,-1260)),0,0,145⟩
/-- Rotation entry 846 in the panel certificates modulo 181. -/
noncomputable def e181x846 : Entry :=
  ⟨((1365,2340,180),(1980,-1260,1365),(1260,-555,-2340)),0,0,146⟩
/-- Rotation entry 847 in the panel certificates modulo 181. -/
noncomputable def e181x847 : Entry :=
  ⟨((-1260,2340,555),(-1365,-180,-2340),(-1980,-1365,1260)),0,0,149⟩
/-- Rotation entry 848 in the panel certificates modulo 181. -/
noncomputable def e181x848 : Entry :=
  ⟨((-2340,1260,-555),(1365,1980,-1260),(180,1365,2340)),0,0,150⟩
/-- Rotation entry 849 in the panel certificates modulo 181. -/
noncomputable def e181x849 : Entry :=
  ⟨((2340,1260,-555),(-1365,1980,-1260),(-180,1365,2340)),0,0,151⟩
/-- Rotation entry 850 in the panel certificates modulo 181. -/
noncomputable def e181x850 : Entry :=
  ⟨((1260,2340,555),(1365,-180,-2340),(1980,-1365,1260)),0,0,152⟩
/-- Rotation entry 851 in the panel certificates modulo 181. -/
noncomputable def e181x851 : Entry :=
  ⟨((2340,180,1365),(-555,-2340,1260),(1260,-1365,-1980)),0,0,157⟩
/-- Rotation entry 852 in the panel certificates modulo 181. -/
noncomputable def e181x852 : Entry := ⟨((-2040,360,1755),(-1620,765,-2040),(765,2580,360)),0,0,159⟩
/-- Rotation entry 853 in the panel certificates modulo 181. -/
noncomputable def e181x853 : Entry := ⟨((-360,1755,-2040),(-2580,360,765),(765,2040,1620)),0,0,161⟩
/-- Rotation entry 854 in the panel certificates modulo 181. -/
noncomputable def e181x854 : Entry :=
  ⟨((-765,2580,360),(-1620,-765,2040),(-2040,-360,-1755)),0,0,166⟩
/-- Rotation entry 855 in the panel certificates modulo 181. -/
noncomputable def e181x855 : Entry := ⟨((1620,765,2040),(765,-2580,360),(2040,360,-1755)),0,0,167⟩
/-- Rotation entry 856 in the panel certificates modulo 181. -/
noncomputable def e181x856 : Entry := ⟨((765,360,2580),(-1620,-2040,765),(-2040,1755,360)),0,0,168⟩
/-- Rotation entry 857 in the panel certificates modulo 181. -/
noncomputable def e181x857 : Entry := ⟨((-765,360,2580),(1620,-2040,765),(2040,1755,360)),0,0,169⟩
/-- Rotation entry 858 in the panel certificates modulo 181. -/
noncomputable def e181x858 : Entry :=
  ⟨((-1620,765,2040),(-765,-2580,360),(-2040,360,-1755)),0,0,170⟩
/-- Rotation entry 859 in the panel certificates modulo 181. -/
noncomputable def e181x859 : Entry := ⟨((360,765,2580),(-2040,-1620,765),(-1755,2040,-360)),0,0,171⟩
/-- Rotation entry 860 in the panel certificates modulo 181. -/
noncomputable def e181x860 : Entry :=
  ⟨((-360,2580,765),(-1755,360,-2040),(-2040,-765,1620)),0,0,172⟩
/-- Rotation entry 861 in the panel certificates modulo 181. -/
noncomputable def e181x861 : Entry := ⟨((-1755,2040,360),(360,765,-2580),(2040,1620,765)),0,0,173⟩
/-- Rotation entry 862 in the panel certificates modulo 181. -/
noncomputable def e181x862 : Entry := ⟨((360,2580,-765),(2040,-765,-1620),(1755,360,2040)),0,0,174⟩
/-- Rotation entry 863 in the panel certificates modulo 181. -/
noncomputable def e181x863 : Entry :=
  ⟨((-360,2580,-765),(-2040,-765,-1620),(-1755,360,2040)),0,0,175⟩
/-- Rotation entry 864 in the panel certificates modulo 181. -/
noncomputable def e181x864 : Entry := ⟨((1755,2040,360),(-360,765,-2580),(-2040,1620,765)),0,0,176⟩
/-- Rotation entry 865 in the panel certificates modulo 181. -/
noncomputable def e181x865 : Entry := ⟨((360,2580,765),(1755,360,-2040),(2040,-765,1620)),0,0,177⟩
/-- Rotation entry 866 in the panel certificates modulo 181. -/
noncomputable def e181x866 : Entry := ⟨((-360,765,2580),(2040,-1620,765),(1755,2040,-360)),0,0,178⟩
/-- Rotation entry 867 in the panel certificates modulo 181. -/
noncomputable def e181x867 : Entry := ⟨((-2580,765,360),(360,2040,-1755),(765,1620,2040)),0,0,179⟩
/-- Rotation entry 868 in the panel certificates modulo 181. -/
noncomputable def e181x868 : Entry := ⟨((765,2040,-1620),(2580,-360,765),(-360,1755,2040)),0,0,180⟩
/-- Rotation entry 869 in the panel certificates modulo 181. -/
noncomputable def e181x869 : Entry := ⟨((-765,2040,-1620),(-2580,-360,765),(360,1755,2040)),0,0,181⟩
/-- Rotation entry 870 in the panel certificates modulo 181. -/
noncomputable def e181x870 : Entry := ⟨((2580,765,360),(-360,2040,-1755),(-765,1620,2040)),0,0,182⟩
/-- Rotation entry 871 in the panel certificates modulo 181. -/
noncomputable def e181x871 : Entry := ⟨((110,1865,1970),(665,-1930,1790),(2630,410,-535)),1,0,1⟩
/-- Rotation entry 872 in the panel certificates modulo 181. -/
noncomputable def e181x872 : Entry :=
  ⟨((265,-770,2590),(2170,-1490,-665),(-1610,-2135,-470)),1,0,13⟩
/-- Rotation entry 873 in the panel certificates modulo 181. -/
noncomputable def e181x873 : Entry := ⟨((1610,470,2135),(-265,-2590,770),(-2170,665,1490)),1,0,15⟩
/-- Rotation entry 874 in the panel certificates modulo 181. -/
noncomputable def e181x874 : Entry := ⟨((-1790,1495,1390),(-455,1510,-2210),(1990,1690,745)),1,0,18⟩
/-- Rotation entry 875 in the panel certificates modulo 181. -/
noncomputable def e181x875 : Entry := ⟨((-215,2650,550),(-2450,-425,1090),(1150,-410,2425)),1,0,25⟩
/-- Rotation entry 876 in the panel certificates modulo 181. -/
noncomputable def e181x876 : Entry := ⟨((425,2450,-1090),(410,-1150,-2425),(2650,-215,550)),1,0,40⟩
/-- Rotation entry 877 in the panel certificates modulo 181. -/
noncomputable def e181x877 : Entry :=
  ⟨((-1810,710,1895),(905,-1990,1610),(-1810,-1705,-1090)),1,0,54⟩
/-- Rotation entry 878 in the panel certificates modulo 181. -/
noncomputable def e181x878 : Entry := ⟨((2215,1510,430),(1570,-2135,-590),(10,730,-2615)),1,0,60⟩
/-- Rotation entry 879 in the panel certificates modulo 181. -/
noncomputable def e181x879 : Entry := ⟨((1145,590,2390),(1790,1610,-1255),(-1690,2105,290)),1,0,61⟩
/-- Rotation entry 880 in the panel certificates modulo 181. -/
noncomputable def e181x880 : Entry := ⟨((1430,2210,665),(935,-1270,2210),(-2110,935,1430)),1,0,63⟩
/-- Rotation entry 881 in the panel certificates modulo 181. -/
noncomputable def e181x881 : Entry := ⟨((-2410,935,830),(-770,310,-2585),(985,2530,10)),1,0,65⟩
/-- Rotation entry 882 in the panel certificates modulo 181. -/
noncomputable def e181x882 : Entry := ⟨((410,1865,-1930),(2630,110,665),(-535,1970,1790)),1,0,75⟩
/-- Rotation entry 883 in the panel certificates modulo 181. -/
noncomputable def e181x883 : Entry := ⟨((1610,-1255,1790),(2105,290,-1690),(590,2390,1145)),1,0,89⟩
/-- Rotation entry 884 in the panel certificates modulo 181. -/
noncomputable def e181x884 : Entry :=
  ⟨((-910,950,2375),(-950,2215,-1250),(-2375,-1250,-410)),1,0,90⟩
/-- Rotation entry 885 in the panel certificates modulo 181. -/
noncomputable def e181x885 : Entry :=
  ⟨((-1390,-745,2210),(-1495,-1690,-1510),(-1790,1990,-455)),1,0,91⟩
/-- Rotation entry 886 in the panel certificates modulo 181. -/
noncomputable def e181x886 : Entry := ⟨((-10,2615,-730),(2215,430,1510),(-1570,590,2135)),1,0,95⟩
/-- Rotation entry 887 in the panel certificates modulo 181. -/
noncomputable def e181x887 : Entry := ⟨((1790,1970,-535),(-1930,1865,410),(665,110,2630)),1,0,96⟩
/-- Rotation entry 888 in the panel certificates modulo 181. -/
noncomputable def e181x888 : Entry :=
  ⟨((-1510,2030,-985),(1270,-215,-2390),(1865,1790,830)),1,0,106⟩
/-- Rotation entry 889 in the panel certificates modulo 181. -/
noncomputable def e181x889 : Entry :=
  ⟨((-1610,265,2170),(-2135,-770,-1490),(-470,2590,-665)),1,0,109⟩
/-- Rotation entry 890 in the panel certificates modulo 181. -/
noncomputable def e181x890 : Entry :=
  ⟨((-2215,-1090,1130),(-1390,2270,-535),(730,1015,2410)),1,0,110⟩
/-- Rotation entry 891 in the panel certificates modulo 181. -/
noncomputable def e181x891 : Entry :=
  ⟨((-490,2585,-670),(-170,-710,-2615),(-2665,-430,290)),1,0,114⟩
/-- Rotation entry 892 in the panel certificates modulo 181. -/
noncomputable def e181x892 : Entry := ⟨((1790,215,2030),(-830,-2390,985),(-1865,1270,1510)),1,0,118⟩
/-- Rotation entry 893 in the panel certificates modulo 181. -/
noncomputable def e181x893 : Entry :=
  ⟨((1090,2215,-1130),(-1015,-730,-2410),(-2270,1390,535)),1,0,125⟩
/-- Rotation entry 894 in the panel certificates modulo 181. -/
noncomputable def e181x894 : Entry := ⟨((710,2615,170),(2585,-670,-490),(-430,290,-2665)),1,0,131⟩
/-- Rotation entry 895 in the panel certificates modulo 181. -/
noncomputable def e181x895 : Entry := ⟨((310,2530,-935),(-2585,10,-830),(-770,985,2410)),1,0,135⟩
/-- Rotation entry 896 in the panel certificates modulo 181. -/
noncomputable def e181x896 : Entry := ⟨((-935,310,2530),(-2410,770,-985),(830,2585,-10)),1,0,139⟩
/-- Rotation entry 897 in the panel certificates modulo 181. -/
noncomputable def e181x897 : Entry := ⟨((10,2215,1570),(730,1510,-2135),(-2615,430,-590)),1,0,148⟩
/-- Rotation entry 898 in the panel certificates modulo 181. -/
noncomputable def e181x898 : Entry :=
  ⟨((-430,2615,590),(-2215,-10,-1570),(-1510,-730,2135)),1,0,155⟩
/-- Rotation entry 899 in the panel certificates modulo 181. -/
noncomputable def e181x899 : Entry :=
  ⟨((2215,1390,730),(1130,-535,-2410),(1090,-2270,1015)),1,0,160⟩
/-- Rotation entry 900 in the panel certificates modulo 181. -/
noncomputable def e181x900 : Entry := ⟨((1330,2185,910),(1610,-70,-2185),(1735,-1610,1330)),1,0,164⟩
/-- Rotation entry 901 in the panel certificates modulo 181. -/
noncomputable def e181x901 : Entry := ⟨((1225,2410,250),(2350,-1250,535),(-590,25,2650)),1,0,165⟩
/-- Rotation entry 902 in the panel certificates modulo 181. -/
noncomputable def e181x902 : Entry := ⟨((-110,1865,1970),(-665,-1930,1790),(-2630,410,-535)),4,0,8⟩
/-- Rotation entry 903 in the panel certificates modulo 181. -/
noncomputable def e181x903 : Entry :=
  ⟨((-1990,745,1690),(455,-2210,1510),(-1790,-1390,-1495)),4,0,13⟩
/-- Rotation entry 904 in the panel certificates modulo 181. -/
noncomputable def e181x904 : Entry := ⟨((1790,1495,1390),(455,1510,-2210),(-1990,1690,745)),4,0,15⟩
/-- Rotation entry 905 in the panel certificates modulo 181. -/
noncomputable def e181x905 : Entry := ⟨((-1610,470,2135),(265,-2590,770),(2170,665,1490)),4,0,18⟩
/-- Rotation entry 906 in the panel certificates modulo 181. -/
noncomputable def e181x906 : Entry := ⟨((1510,2210,455),(1690,-745,-1990),(1495,-1390,1790)),4,0,39⟩
/-- Rotation entry 907 in the panel certificates modulo 181. -/
noncomputable def e181x907 : Entry :=
  ⟨((1810,710,1895),(-905,-1990,1610),(1810,-1705,-1090)),4,0,54⟩
/-- Rotation entry 908 in the panel certificates modulo 181. -/
noncomputable def e181x908 : Entry := ⟨((-1145,590,2390),(-1790,1610,-1255),(1690,2105,290)),4,0,56⟩
/-- Rotation entry 909 in the panel certificates modulo 181. -/
noncomputable def e181x909 : Entry :=
  ⟨((935,-1430,2110),(-1270,-2210,-935),(-2210,665,1430)),4,0,60⟩
/-- Rotation entry 910 in the panel certificates modulo 181. -/
noncomputable def e181x910 : Entry := ⟨((1865,-410,1930),(1970,535,-1790),(110,-2630,-665)),4,0,65⟩
/-- Rotation entry 911 in the panel certificates modulo 181. -/
noncomputable def e181x911 : Entry := ⟨((2410,935,830),(770,310,-2585),(-985,2530,10)),4,0,68⟩
/-- Rotation entry 912 in the panel certificates modulo 181. -/
noncomputable def e181x912 : Entry := ⟨((-935,-1270,2210),(-1430,2210,665),(2110,935,1430)),4,0,70⟩
/-- Rotation entry 913 in the panel certificates modulo 181. -/
noncomputable def e181x913 : Entry := ⟨((-410,1865,-1930),(-2630,110,665),(535,1970,1790)),4,0,74⟩
/-- Rotation entry 914 in the panel certificates modulo 181. -/
noncomputable def e181x914 : Entry :=
  ⟨((-935,2210,-1270),(-2110,-1430,-935),(-1430,665,2210)),4,0,89⟩
/-- Rotation entry 915 in the panel certificates modulo 181. -/
noncomputable def e181x915 : Entry :=
  ⟨((1390,-745,2210),(1495,-1690,-1510),(1790,1990,-455)),4,0,90⟩
/-- Rotation entry 916 in the panel certificates modulo 181. -/
noncomputable def e181x916 : Entry := ⟨((910,950,2375),(950,2215,-1250),(2375,-1250,-410)),4,0,91⟩
/-- Rotation entry 917 in the panel certificates modulo 181. -/
noncomputable def e181x917 : Entry := ⟨((1270,935,2210),(935,2110,-1430),(2210,-1430,-665)),4,0,95⟩
/-- Rotation entry 918 in the panel certificates modulo 181. -/
noncomputable def e181x918 : Entry := ⟨((2210,745,1390),(455,1990,-1790),(-1510,1690,1495)),4,0,100⟩
/-- Rotation entry 919 in the panel certificates modulo 181. -/
noncomputable def e181x919 : Entry := ⟨((-1790,1970,-535),(1930,1865,410),(-665,110,2630)),4,0,101⟩
/-- Rotation entry 920 in the panel certificates modulo 181. -/
noncomputable def e181x920 : Entry :=
  ⟨((1510,2030,-985),(-1270,-215,-2390),(-1865,1790,830)),4,0,103⟩
/-- Rotation entry 921 in the panel certificates modulo 181. -/
noncomputable def e181x921 : Entry := ⟨((1610,265,2170),(2135,-770,-1490),(470,2590,-665)),4,0,112⟩
/-- Rotation entry 922 in the panel certificates modulo 181. -/
noncomputable def e181x922 : Entry :=
  ⟨((665,-470,2590),(1490,-2135,-770),(-2170,-1610,265)),4,0,114⟩
/-- Rotation entry 923 in the panel certificates modulo 181. -/
noncomputable def e181x923 : Entry := ⟨((-770,1490,2135),(265,-2170,1610),(2590,665,470)),4,0,118⟩
/-- Rotation entry 924 in the panel certificates modulo 181. -/
noncomputable def e181x924 : Entry := ⟨((-710,2615,170),(-2585,-670,-490),(430,290,-2665)),4,0,130⟩
/-- Rotation entry 925 in the panel certificates modulo 181. -/
noncomputable def e181x925 : Entry := ⟨((1510,1865,-1270),(-2030,1790,215),(985,830,2390)),4,0,131⟩
/-- Rotation entry 926 in the panel certificates modulo 181. -/
noncomputable def e181x926 : Entry := ⟨((1510,2135,-730),(2215,-1570,-10),(430,590,2615)),4,0,135⟩
/-- Rotation entry 927 in the panel certificates modulo 181. -/
noncomputable def e181x927 : Entry := ⟨((-10,2215,1570),(-730,1510,-2135),(2615,430,-590)),4,0,153⟩
/-- Rotation entry 928 in the panel certificates modulo 181. -/
noncomputable def e181x928 : Entry :=
  ⟨((-535,250,2650),(-1250,-2410,-25),(-2350,1225,-590)),4,0,156⟩
/-- Rotation entry 929 in the panel certificates modulo 181. -/
noncomputable def e181x929 : Entry := ⟨((430,2615,590),(2215,-10,-1570),(1510,-730,2135)),4,0,158⟩
/-- Rotation entry 930 in the panel certificates modulo 181. -/
noncomputable def e181x930 : Entry := ⟨((-1225,2410,250),(-2350,-1250,535),(590,25,2650)),4,0,160⟩
/-- Rotation entry 931 in the panel certificates modulo 181. -/
noncomputable def e181x931 : Entry :=
  ⟨((-2215,1390,730),(-1130,-535,-2410),(-1090,-2270,1015)),4,0,165⟩
/-- Rotation entry 932 in the panel certificates modulo 181. -/
noncomputable def e181x932 : Entry := ⟨((675,1152,2364),(1500,1836,-1323),(2160,-1635,180)),0,6,1⟩
/-- Rotation entry 933 in the panel certificates modulo 181. -/
noncomputable def e181x933 : Entry := ⟨((-2160,180,1635),(675,-2364,1152),(1500,1323,1836)),0,6,5⟩
/-- Rotation entry 934 in the panel certificates modulo 181. -/
noncomputable def e181x934 : Entry :=
  ⟨((-675,1152,2364),(-1500,1836,-1323),(-2160,-1635,180)),0,6,8⟩
/-- Rotation entry 935 in the panel certificates modulo 181. -/
noncomputable def e181x935 : Entry :=
  ⟨((1440,1635,1620),(2205,-432,-1524),(-660,2124,-1557)),0,6,25⟩
/-- Rotation entry 936 in the panel certificates modulo 181. -/
noncomputable def e181x936 : Entry := ⟨((1500,2133,756),(675,444,-2592),(-2160,1620,-285)),0,6,26⟩
/-- Rotation entry 937 in the panel certificates modulo 181. -/
noncomputable def e181x937 : Entry := ⟨((315,2592,744),(2280,144,-1467),(-1440,795,-2160)),0,6,33⟩
/-- Rotation entry 938 in the panel certificates modulo 181. -/
noncomputable def e181x938 : Entry :=
  ⟨((1635,1440,-1620),(-2160,1251,-1068),(180,1932,1899)),0,6,39⟩
/-- Rotation entry 939 in the panel certificates modulo 181. -/
noncomputable def e181x939 : Entry := ⟨((-315,2592,744),(-2280,144,-1467),(1440,795,-2160)),0,6,40⟩
/-- Rotation entry 940 in the panel certificates modulo 181. -/
noncomputable def e181x940 : Entry :=
  ⟨((315,2280,-1440),(-2280,-549,-1368),(-1440,1368,1851)),0,6,56⟩
/-- Rotation entry 941 in the panel certificates modulo 181. -/
noncomputable def e181x941 : Entry :=
  ⟨((-315,2280,-1440),(2280,-549,-1368),(1440,1368,1851)),0,6,61⟩
/-- Rotation entry 942 in the panel certificates modulo 181. -/
noncomputable def e181x942 : Entry :=
  ⟨((-1260,-960,2205),(-1980,1827,-336),(1365,1764,1548)),0,6,63⟩
/-- Rotation entry 943 in the panel certificates modulo 181. -/
noncomputable def e181x943 : Entry :=
  ⟨((1980,336,1827),(1260,-2205,-960),(-1365,-1548,1764)),0,6,66⟩
/-- Rotation entry 944 in the panel certificates modulo 181. -/
noncomputable def e181x944 : Entry :=
  ⟨((-1980,336,1827),(-1260,-2205,-960),(1365,-1548,1764)),0,6,67⟩
/-- Rotation entry 945 in the panel certificates modulo 181. -/
noncomputable def e181x945 : Entry := ⟨((2475,-12,1116),(-660,-2205,1440),(-900,1584,2013)),0,6,68⟩
/-- Rotation entry 946 in the panel certificates modulo 181. -/
noncomputable def e181x946 : Entry :=
  ⟨((1260,-960,2205),(1365,-1764,-1548),(-1980,-1827,336)),0,6,70⟩
/-- Rotation entry 947 in the panel certificates modulo 181. -/
noncomputable def e181x947 : Entry := ⟨((960,1008,2331),(-2520,69,1008),(315,-2520,960)),0,6,96⟩
/-- Rotation entry 948 in the panel certificates modulo 181. -/
noncomputable def e181x948 : Entry := ⟨((315,960,2520),(-960,-2331,1008),(2520,-1008,69)),0,6,100⟩
/-- Rotation entry 949 in the panel certificates modulo 181. -/
noncomputable def e181x949 : Entry := ⟨((555,-396,2628),(2340,-1200,-675),(1260,2403,96)),0,6,130⟩
/-- Rotation entry 950 in the panel certificates modulo 181. -/
noncomputable def e181x950 : Entry :=
  ⟨((-180,-312,2691),(-2340,-1341,-312),(1365,-2340,-180)),0,6,139⟩
/-- Rotation entry 951 in the panel certificates modulo 181. -/
noncomputable def e181x951 : Entry := ⟨((1260,-555,2340),(2280,1116,-963),(-765,2412,984)),0,6,148⟩
/-- Rotation entry 952 in the panel certificates modulo 181. -/
noncomputable def e181x952 : Entry := ⟨((-1260,-555,2340),(-2280,1116,-963),(765,2412,984)),0,6,153⟩
/-- Rotation entry 953 in the panel certificates modulo 181. -/
noncomputable def e181x953 : Entry := ⟨((960,1827,1764),(2205,336,-1548),(1260,-1980,1365)),0,6,155⟩
/-- Rotation entry 954 in the panel certificates modulo 181. -/
noncomputable def e181x954 : Entry :=
  ⟨((-960,-1764,1827),(2205,-1548,-336),(1260,1365,1980)),0,6,156⟩
/-- Rotation entry 955 in the panel certificates modulo 181. -/
noncomputable def e181x955 : Entry :=
  ⟨((-960,1827,1764),(-2205,336,-1548),(-1260,-1980,1365)),0,6,158⟩
/-- Rotation entry 956 in the panel certificates modulo 181. -/
noncomputable def e181x956 : Entry :=
  ⟨((-2160,1416,837),(-1605,-1512,-1584),(-360,-1755,2040)),0,6,164⟩
/-- Rotation entry 957 in the panel certificates modulo 181. -/
noncomputable def e181x957 : Entry :=
  ⟨((-1225,2234,938),(-2410,-1015,-730),(-250,-1162,2441)),1,6,112⟩
/-- Rotation entry 958 in the panel certificates modulo 181. -/
noncomputable def e181x958 : Entry := ⟨((1225,2234,938),(2410,-1015,-730),(250,-1162,2441)),4,6,109⟩
/-- Rotation entry 959 in the panel certificates modulo 181. -/
noncomputable def e181x959 : Entry := ⟨((0,-1629,2172),(0,-2172,-1629),(2715,0,0)),0,6,0⟩
/-- Rotation entry 960 in the panel certificates modulo 181. -/
noncomputable def e181x960 : Entry := ⟨((2160,-1635,180),(360,180,-2685),(-1605,-2160,-360)),0,0,1⟩
/-- Rotation entry 961 in the panel certificates modulo 181. -/
noncomputable def e181x961 : Entry := ⟨((2160,1620,-285),(-795,1440,2160),(1440,-1635,1620)),0,0,23⟩
/-- Rotation entry 962 in the panel certificates modulo 181. -/
noncomputable def e181x962 : Entry := ⟨((795,1440,2160),(-2160,1620,-285),(1440,1635,-1620)),0,0,26⟩
/-- Rotation entry 963 in the panel certificates modulo 181. -/
noncomputable def e181x963 : Entry := ⟨((-2160,360,1605),(-180,-2685,360),(1635,180,2160)),0,0,38⟩
/-- Rotation entry 964 in the panel certificates modulo 181. -/
noncomputable def e181x964 : Entry := ⟨((1620,-2160,285),(1440,795,-2160),(1635,1440,1620)),0,0,40⟩
/-- Rotation entry 965 in the panel certificates modulo 181. -/
noncomputable def e181x965 : Entry := ⟨((315,1440,2280),(-960,2205,-1260),(-2520,-660,765)),0,0,57⟩
/-- Rotation entry 966 in the panel certificates modulo 181. -/
noncomputable def e181x966 : Entry := ⟨((-315,1440,2280),(960,2205,-1260),(2520,-660,765)),0,0,60⟩
/-- Rotation entry 967 in the panel certificates modulo 181. -/
noncomputable def e181x967 : Entry := ⟨((765,1260,2280),(-2520,960,315),(660,2205,-1440)),0,0,68⟩
/-- Rotation entry 968 in the panel certificates modulo 181. -/
noncomputable def e181x968 : Entry := ⟨((-2205,1260,960),(1440,2280,315),(660,-765,2520)),0,0,73⟩
/-- Rotation entry 969 in the panel certificates modulo 181. -/
noncomputable def e181x969 : Entry := ⟨((2205,-660,1440),(-960,-2520,315),(1260,-765,-2280)),0,0,74⟩
/-- Rotation entry 970 in the panel certificates modulo 181. -/
noncomputable def e181x970 : Entry := ⟨((2205,1260,960),(-1440,2280,315),(-660,-765,2520)),0,0,76⟩
/-- Rotation entry 971 in the panel certificates modulo 181. -/
noncomputable def e181x971 : Entry := ⟨((660,765,2520),(2205,1260,-960),(-1440,2280,-315)),0,0,82⟩
/-- Rotation entry 972 in the panel certificates modulo 181. -/
noncomputable def e181x972 : Entry := ⟨((2280,-1440,-315),(-1260,-2205,960),(765,660,2520)),0,0,89⟩
/-- Rotation entry 973 in the panel certificates modulo 181. -/
noncomputable def e181x973 : Entry := ⟨((660,2205,1440),(-2520,960,-315),(-765,-1260,2280)),0,0,90⟩
/-- Rotation entry 974 in the panel certificates modulo 181. -/
noncomputable def e181x974 : Entry := ⟨((-660,2205,1440),(2520,960,-315),(765,-1260,2280)),0,0,91⟩
/-- Rotation entry 975 in the panel certificates modulo 181. -/
noncomputable def e181x975 : Entry := ⟨((-315,2280,1440),(2520,765,-660),(960,-1260,2205)),0,0,95⟩
/-- Rotation entry 976 in the panel certificates modulo 181. -/
noncomputable def e181x976 : Entry := ⟨((2520,660,765),(960,-2205,-1260),(-315,-1440,2280)),0,0,99⟩
/-- Rotation entry 977 in the panel certificates modulo 181. -/
noncomputable def e181x977 : Entry := ⟨((-2280,-1260,765),(-1440,2205,-660),(315,960,2520)),0,0,100⟩
/-- Rotation entry 978 in the panel certificates modulo 181. -/
noncomputable def e181x978 : Entry :=
  ⟨((1500,675,2160),(2160,-1200,-1125),(675,2340,-1200)),0,0,128⟩
/-- Rotation entry 979 in the panel certificates modulo 181. -/
noncomputable def e181x979 : Entry :=
  ⟨((675,1200,2340),(-1500,2160,-675),(2160,1125,-1200)),0,0,129⟩
/-- Rotation entry 980 in the panel certificates modulo 181. -/
noncomputable def e181x980 : Entry :=
  ⟨((-675,1200,2340),(1500,2160,-675),(-2160,1125,-1200)),0,0,132⟩
/-- Rotation entry 981 in the panel certificates modulo 181. -/
noncomputable def e181x981 : Entry :=
  ⟨((1260,-1365,1980),(-555,-2340,-1260),(2340,180,-1365)),0,0,135⟩
/-- Rotation entry 982 in the panel certificates modulo 181. -/
noncomputable def e181x982 : Entry :=
  ⟨((-1260,-1365,1980),(555,-2340,-1260),(-2340,180,-1365)),0,0,138⟩
/-- Rotation entry 983 in the panel certificates modulo 181. -/
noncomputable def e181x983 : Entry :=
  ⟨((-1980,-1260,1365),(-1365,2340,180),(1260,555,2340)),0,0,139⟩
/-- Rotation entry 984 in the panel certificates modulo 181. -/
noncomputable def e181x984 : Entry := ⟨((1980,-1260,1365),(1365,2340,180),(-1260,555,2340)),0,0,146⟩
/-- Rotation entry 985 in the panel certificates modulo 181. -/
noncomputable def e181x985 : Entry := ⟨((2040,1620,765),(-1755,2040,360),(-360,-765,2580)),0,0,173⟩
/-- Rotation entry 986 in the panel certificates modulo 181. -/
noncomputable def e181x986 : Entry := ⟨((360,1755,2040),(-765,2040,-1620),(2580,360,-765)),0,0,181⟩
/-- Rotation entry 987 in the panel certificates modulo 181. -/
noncomputable def e181x987 : Entry := ⟨((1090,1705,1810),(1895,710,-1810),(1610,-1990,905)),1,0,9⟩
/-- Rotation entry 988 in the panel certificates modulo 181. -/
noncomputable def e181x988 : Entry :=
  ⟨((1895,-1810,710),(-1090,-1810,-1705),(1610,905,-1990)),1,0,10⟩
/-- Rotation entry 989 in the panel certificates modulo 181. -/
noncomputable def e181x989 : Entry := ⟨((1705,1810,1090),(-710,1810,-1895),(-1990,905,1610)),1,0,11⟩
/-- Rotation entry 990 in the panel certificates modulo 181. -/
noncomputable def e181x990 : Entry := ⟨((-1150,-2425,410),(-2450,1090,-425),(-215,550,2650)),1,0,22⟩
/-- Rotation entry 991 in the panel certificates modulo 181. -/
noncomputable def e181x991 : Entry := ⟨((745,1690,1990),(-2210,1510,-455),(1390,1495,-1790)),1,0,24⟩
/-- Rotation entry 992 in the panel certificates modulo 181. -/
noncomputable def e181x992 : Entry :=
  ⟨((-1690,1145,1790),(-2105,-590,-1610),(-290,-2390,1255)),1,0,30⟩
/-- Rotation entry 993 in the panel certificates modulo 181. -/
noncomputable def e181x993 : Entry := ⟨((470,1610,2135),(-665,2170,-1490),(-2590,-265,770)),1,0,31⟩
/-- Rotation entry 994 in the panel certificates modulo 181. -/
noncomputable def e181x994 : Entry := ⟨((-775,1550,2090),(250,2215,-1550),(2590,250,775)),1,0,44⟩
/-- Rotation entry 995 in the panel certificates modulo 181. -/
noncomputable def e181x995 : Entry := ⟨((775,250,2590),(-2090,-1550,775),(-1550,2215,250)),1,0,46⟩
/-- Rotation entry 996 in the panel certificates modulo 181. -/
noncomputable def e181x996 : Entry := ⟨((1495,1510,1690),(-1790,-455,1990),(1390,-2210,745)),1,0,69⟩
/-- Rotation entry 997 in the panel certificates modulo 181. -/
noncomputable def e181x997 : Entry :=
  ⟨((-665,-470,2590),(-1490,-2135,-770),(2170,-1610,265)),1,0,107⟩
/-- Rotation entry 998 in the panel certificates modulo 181. -/
noncomputable def e181x998 : Entry := ⟨((2590,-665,-470),(265,2170,-1610),(770,1490,2135)),1,0,115⟩
/-- Rotation entry 999 in the panel certificates modulo 181. -/
noncomputable def e181x999 : Entry := ⟨((1790,2030,215),(1865,-1510,-1270),(830,-985,2390)),1,0,123⟩
/-- Rotation entry 1000 in the panel certificates modulo 181. -/
noncomputable def e181x1000 : Entry :=
  ⟨((2270,-1390,-535),(-1090,-2215,1130),(1015,730,2410)),1,0,125⟩
/-- Rotation entry 1001 in the panel certificates modulo 181. -/
noncomputable def e181x1001 : Entry :=
  ⟨((2390,-985,830),(215,2030,1790),(-1270,-1510,1865)),1,0,133⟩
/-- Rotation entry 1002 in the panel certificates modulo 181. -/
noncomputable def e181x1002 : Entry :=
  ⟨((1610,-1090,1895),(905,-1810,-1810),(-1990,-1705,710)),1,0,136⟩
/-- Rotation entry 1003 in the panel certificates modulo 181. -/
noncomputable def e181x1003 : Entry :=
  ⟨((-1570,-2215,-10),(2135,-1510,-730),(590,-430,2615)),1,0,145⟩
/-- Rotation entry 1004 in the panel certificates modulo 181. -/
noncomputable def e181x1004 : Entry :=
  ⟨((-590,-2615,430),(-1570,-10,-2215),(-2135,730,1510)),1,0,151⟩
/-- Rotation entry 1005 in the panel certificates modulo 181. -/
noncomputable def e181x1005 : Entry := ⟨((830,-10,2585),(-2410,-985,770),(-935,2530,310)),1,0,152⟩
/-- Rotation entry 1006 in the panel certificates modulo 181. -/
noncomputable def e181x1006 : Entry := ⟨((2350,-1250,535),(1225,2410,250),(-590,25,2650)),1,0,165⟩
/-- Rotation entry 1007 in the panel certificates modulo 181. -/
noncomputable def e181x1007 : Entry :=
  ⟨((910,2185,1330),(-1330,1610,-1735),(-2185,-70,1610)),1,0,168⟩
/-- Rotation entry 1008 in the panel certificates modulo 181. -/
noncomputable def e181x1008 : Entry :=
  ⟨((2650,-590,25),(-250,-1225,-2410),(-535,-2350,1250)),1,0,172⟩
/-- Rotation entry 1009 in the panel certificates modulo 181. -/
noncomputable def e181x1009 : Entry :=
  ⟨((-1015,-1090,2270),(-730,-2215,-1390),(-2410,1130,-535)),1,0,174⟩
/-- Rotation entry 1010 in the panel certificates modulo 181. -/
noncomputable def e181x1010 : Entry :=
  ⟨((730,1390,2215),(-1015,2270,-1090),(2410,535,-1130)),1,0,176⟩
/-- Rotation entry 1011 in the panel certificates modulo 181. -/
noncomputable def e181x1011 : Entry := ⟨((2185,1330,910),(-1610,1735,1330),(70,-1610,2185)),1,0,177⟩
/-- Rotation entry 1012 in the panel certificates modulo 181. -/
noncomputable def e181x1012 : Entry := ⟨((250,2410,1225),(2650,25,-590),(535,-1250,2350)),1,0,178⟩
/-- Rotation entry 1013 in the panel certificates modulo 181. -/
noncomputable def e181x1013 : Entry :=
  ⟨((-1008,1125,2256),(-1944,1200,-1467),(1605,2160,-360)),0,2,2⟩
/-- Rotation entry 1014 in the panel certificates modulo 181. -/
noncomputable def e181x1014 : Entry :=
  ⟨((-1008,-1125,2256),(-1605,2160,360),(-1944,-1200,-1467)),0,2,8⟩
/-- Rotation entry 1015 in the panel certificates modulo 181. -/
noncomputable def e181x1015 : Entry :=
  ⟨((1524,-2205,432),(-1620,-1440,-1635),(1557,660,-2124)),0,2,14⟩
/-- Rotation entry 1016 in the panel certificates modulo 181. -/
noncomputable def e181x1016 : Entry :=
  ⟨((-1068,-2160,1251),(-1899,-180,-1932),(-1620,1635,1440)),0,2,16⟩
/-- Rotation entry 1017 in the panel certificates modulo 181. -/
noncomputable def e181x1017 : Entry :=
  ⟨((1440,1635,1620),(-1251,2160,-1068),(1932,180,-1899)),0,2,25⟩
/-- Rotation entry 1018 in the panel certificates modulo 181. -/
noncomputable def e181x1018 : Entry := ⟨((-1635,1440,1620),(432,2205,-1524),(2124,660,1557)),0,2,33⟩
/-- Rotation entry 1019 in the panel certificates modulo 181. -/
noncomputable def e181x1019 : Entry :=
  ⟨((2160,-360,1605),(837,-2040,-1584),(-1416,-1755,1512)),0,2,37⟩
/-- Rotation entry 1020 in the panel certificates modulo 181. -/
noncomputable def e181x1020 : Entry := ⟨((2013,900,1584),(1116,-2475,-12),(-1440,-660,2205)),0,2,55⟩
/-- Rotation entry 1021 in the panel certificates modulo 181. -/
noncomputable def e181x1021 : Entry :=
  ⟨((1851,1440,1368),(-1368,2280,-549),(1440,315,-2280)),0,2,72⟩
/-- Rotation entry 1022 in the panel certificates modulo 181. -/
noncomputable def e181x1022 : Entry := ⟨((675,2340,1200),(2628,-555,-396),(96,-1260,2403)),0,2,114⟩
/-- Rotation entry 1023 in the panel certificates modulo 181. -/
noncomputable def e181x1023 : Entry := ⟨((2475,660,900),(-324,2520,-957),(1068,-765,-2376)),0,2,120⟩
/-- Rotation entry 1024 in the panel certificates modulo 181. -/
noncomputable def e181x1024 : Entry :=
  ⟨((180,2340,1365),(-2496,675,-828),(-1053,-1200,2196)),0,2,140⟩
/-- Rotation entry 1025 in the panel certificates modulo 181. -/
noncomputable def e181x1025 : Entry :=
  ⟨((180,-2340,1365),(1053,-1200,-2196),(2496,675,828)),0,2,147⟩
/-- Rotation entry 1026 in the panel certificates modulo 181. -/
noncomputable def e181x1026 : Entry := ⟨((72,-2685,396),(765,-360,-2580),(2604,180,747)),0,2,169⟩
/-- Rotation entry 1027 in the panel certificates modulo 181. -/
noncomputable def e181x1027 : Entry :=
  ⟨((1810,1090,1705),(1991,-550,-1762),(362,-2425,1166)),1,2,53⟩
/-- Rotation entry 1028 in the panel certificates modulo 181. -/
noncomputable def e181x1028 : Entry :=
  ⟨((-2520,660,765),(-960,-2205,-1260),(315,-1440,2280)),0,0,98⟩
/-- Rotation entry 1029 in the panel certificates modulo 181. -/
noncomputable def e181x1029 : Entry :=
  ⟨((-1500,675,2160),(-2160,-1200,-1125),(-675,2340,-1200)),0,0,133⟩
/-- Rotation entry 1030 in the panel certificates modulo 181. -/
noncomputable def e181x1030 : Entry := ⟨((-2040,1620,765),(1755,2040,360),(360,-765,2580)),0,0,176⟩
/-- Rotation entry 1031 in the panel certificates modulo 181. -/
noncomputable def e181x1031 : Entry :=
  ⟨((-360,1755,2040),(765,2040,-1620),(-2580,360,-765)),0,0,180⟩
/-- Rotation entry 1032 in the panel certificates modulo 181. -/
noncomputable def e181x1032 : Entry := ⟨((1550,-775,2090),(2215,250,-1550),(-250,-2590,-775)),1,0,7⟩
/-- Rotation entry 1033 in the panel certificates modulo 181. -/
noncomputable def e181x1033 : Entry :=
  ⟨((2425,-410,1150),(1090,-425,-2450),(-550,-2650,215)),1,0,17⟩
/-- Rotation entry 1034 in the panel certificates modulo 181. -/
noncomputable def e181x1034 : Entry := ⟨((2135,470,1610),(-770,2590,265),(-1490,-665,2170)),1,0,23⟩
/-- Rotation entry 1035 in the panel certificates modulo 181. -/
noncomputable def e181x1035 : Entry :=
  ⟨((-1255,290,2390),(-1790,1690,-1145),(1610,2105,590)),1,0,50⟩
/-- Rotation entry 1036 in the panel certificates modulo 181. -/
noncomputable def e181x1036 : Entry := ⟨((770,-310,2585),(985,2530,10),(-2410,935,830)),1,0,65⟩
/-- Rotation entry 1037 in the panel certificates modulo 181. -/
noncomputable def e181x1037 : Entry :=
  ⟨((-2390,-215,1270),(-985,2030,-1510),(830,1790,1865)),1,0,120⟩
/-- Rotation entry 1038 in the panel certificates modulo 181. -/
noncomputable def e181x1038 : Entry := ⟨((1865,830,1790),(1510,985,-2030),(-1270,2390,215)),1,0,121⟩
/-- Rotation entry 1039 in the panel certificates modulo 181. -/
noncomputable def e181x1039 : Entry := ⟨((2350,-590,1225),(535,2650,250),(1250,-25,-2410)),1,0,137⟩
/-- Rotation entry 1040 in the panel certificates modulo 181. -/
noncomputable def e181x1040 : Entry := ⟨((250,535,2650),(2410,-1250,25),(1225,2350,-590)),1,0,140⟩
/-- Rotation entry 1041 in the panel certificates modulo 181. -/
noncomputable def e181x1041 : Entry :=
  ⟨((-250,-2650,-535),(2410,25,-1250),(1225,-590,2350)),1,0,150⟩
/-- Rotation entry 1042 in the panel certificates modulo 181. -/
noncomputable def e181x1042 : Entry :=
  ⟨((-535,-2410,1130),(2270,-1015,-1090),(-1390,-730,-2215)),1,0,169⟩
/-- Rotation entry 1043 in the panel certificates modulo 181. -/
noncomputable def e181x1043 : Entry :=
  ⟨((2185,910,1330),(-1610,1330,1735),(-70,-2185,1610)),1,0,171⟩
/-- Rotation entry 1044 in the panel certificates modulo 181. -/
noncomputable def e181x1044 : Entry :=
  ⟨((-1251,-1440,1932),(-2160,1635,-180),(-1068,-1620,-1899)),0,2,1⟩
/-- Rotation entry 1045 in the panel certificates modulo 181. -/
noncomputable def e181x1045 : Entry := ⟨((1392,0,2331),(0,2715,0),(-2331,0,1392)),0,2,11⟩
/-- Rotation entry 1046 in the panel certificates modulo 181. -/
noncomputable def e181x1046 : Entry := ⟨((2685,-360,180),(-396,-2580,747),(-72,765,2604)),0,2,46⟩
/-- Rotation entry 1047 in the panel certificates modulo 181. -/
noncomputable def e181x1047 : Entry := ⟨((1629,-2160,-228),(-2172,-1620,-171),(0,-285,2700)),0,2,54⟩
/-- Rotation entry 1048 in the panel certificates modulo 181. -/
noncomputable def e181x1048 : Entry :=
  ⟨((2448,795,864),(-1125,2160,1200),(-336,-1440,2277)),0,2,115⟩
/-- Rotation entry 1049 in the panel certificates modulo 181. -/
noncomputable def e181x1049 : Entry := ⟨((-2403,-1200,396),(1260,-2340,555),(96,675,2628)),0,2,143⟩
/-- Rotation entry 1050 in the panel certificates modulo 181. -/
noncomputable def e181x1050 : Entry :=
  ⟨((-1642,1865,1094),(1831,1930,-542),(1150,-410,2425)),1,2,25⟩
/-- Rotation entry 1051 in the panel certificates modulo 181. -/
noncomputable def e181x1051 : Entry := ⟨((122,935,2546),(-2329,-1270,578),(-1390,2210,-745)),1,2,69⟩
/-- Rotation entry 1052 in the panel certificates modulo 181. -/
noncomputable def e181x1052 : Entry :=
  ⟨((-1255,1790,1610),(1738,1930,-791),(1666,-665,2038)),1,2,72⟩
/-- Rotation entry 1053 in the panel certificates modulo 181. -/
noncomputable def e181x1053 : Entry := ⟨((-418,1145,2426),(-2551,590,-718),(830,2390,-985)),1,2,118⟩
/-- Rotation entry 1054 in the panel certificates modulo 181. -/
noncomputable def e181x1054 : Entry := ⟨((-2160,1635,180),(-1605,-2160,360),(360,180,2685)),0,0,2⟩
/-- Rotation entry 1055 in the panel certificates modulo 181. -/
noncomputable def e181x1055 : Entry := ⟨((360,2685,180),(1605,-360,2160),(-2160,180,1635)),0,0,5⟩
/-- Rotation entry 1056 in the panel certificates modulo 181. -/
noncomputable def e181x1056 : Entry :=
  ⟨((-1605,2160,-360),(360,-180,-2685),(-2160,-1635,-180)),0,0,7⟩
/-- Rotation entry 1057 in the panel certificates modulo 181. -/
noncomputable def e181x1057 : Entry :=
  ⟨((-2160,795,-1440),(-1620,-1440,1635),(-285,2160,1620)),0,0,13⟩
/-- Rotation entry 1058 in the panel certificates modulo 181. -/
noncomputable def e181x1058 : Entry :=
  ⟨((-2160,1620,285),(-1440,-1635,-1620),(795,1440,-2160)),0,0,25⟩
/-- Rotation entry 1059 in the panel certificates modulo 181. -/
noncomputable def e181x1059 : Entry :=
  ⟨((-2160,1620,-285),(-795,-1440,-2160),(-1440,-1635,1620)),0,0,26⟩
/-- Rotation entry 1060 in the panel certificates modulo 181. -/
noncomputable def e181x1060 : Entry := ⟨((-180,1635,2160),(2685,-180,360),(360,2160,-1605)),0,0,48⟩
/-- Rotation entry 1061 in the panel certificates modulo 181. -/
noncomputable def e181x1061 : Entry :=
  ⟨((-2520,660,-765),(-960,-2205,1260),(-315,1440,2280)),0,0,60⟩
/-- Rotation entry 1062 in the panel certificates modulo 181. -/
noncomputable def e181x1062 : Entry := ⟨((660,2520,765),(1440,315,-2280),(-2205,960,-1260)),0,0,72⟩
/-- Rotation entry 1063 in the panel certificates modulo 181. -/
noncomputable def e181x1063 : Entry := ⟨((-1260,2280,-765),(2205,1440,660),(-960,315,2520)),0,0,78⟩
/-- Rotation entry 1064 in the panel certificates modulo 181. -/
noncomputable def e181x1064 : Entry :=
  ⟨((1440,2280,-315),(660,-765,-2520),(-2205,1260,-960)),0,0,83⟩
/-- Rotation entry 1065 in the panel certificates modulo 181. -/
noncomputable def e181x1065 : Entry := ⟨((1260,-765,2280),(2205,-660,-1440),(960,2520,315)),0,0,84⟩
/-- Rotation entry 1066 in the panel certificates modulo 181. -/
noncomputable def e181x1066 : Entry := ⟨((-660,-1440,2205),(765,-2280,-1260),(2520,315,960)),0,0,94⟩
/-- Rotation entry 1067 in the panel certificates modulo 181. -/
noncomputable def e181x1067 : Entry :=
  ⟨((-2160,1200,-1125),(1500,675,-2160),(675,2340,1200)),0,0,114⟩
/-- Rotation entry 1068 in the panel certificates modulo 181. -/
noncomputable def e181x1068 : Entry :=
  ⟨((-1200,-675,2340),(2160,-1500,675),(-1125,-2160,-1200)),0,0,118⟩
/-- Rotation entry 1069 in the panel certificates modulo 181. -/
noncomputable def e181x1069 : Entry :=
  ⟨((-1125,2160,-1200),(2160,1500,675),(-1200,675,2340)),0,0,125⟩
/-- Rotation entry 1070 in the panel certificates modulo 181. -/
noncomputable def e181x1070 : Entry :=
  ⟨((-2340,-180,1365),(-555,-2340,-1260),(-1260,1365,-1980)),0,0,135⟩
/-- Rotation entry 1071 in the panel certificates modulo 181. -/
noncomputable def e181x1071 : Entry :=
  ⟨((-1365,2340,180),(-1980,-1260,1365),(-1260,-555,-2340)),0,0,139⟩
/-- Rotation entry 1072 in the panel certificates modulo 181. -/
noncomputable def e181x1072 : Entry :=
  ⟨((-2340,180,1365),(555,-2340,1260),(-1260,-1365,-1980)),0,0,156⟩
/-- Rotation entry 1073 in the panel certificates modulo 181. -/
noncomputable def e181x1073 : Entry := ⟨((765,2580,360),(1620,-765,2040),(2040,-360,-1755)),0,0,159⟩
/-- Rotation entry 1074 in the panel certificates modulo 181. -/
noncomputable def e181x1074 : Entry := ⟨((360,1755,-2040),(2580,360,765),(-765,2040,1620)),0,0,164⟩
/-- Rotation entry 1075 in the panel certificates modulo 181. -/
noncomputable def e181x1075 : Entry := ⟨((2040,360,1755),(1620,765,-2040),(-765,2580,360)),0,0,166⟩
/-- Rotation entry 1076 in the panel certificates modulo 181. -/
noncomputable def e181x1076 : Entry :=
  ⟨((1990,745,1690),(-455,-2210,1510),(1790,-1390,-1495)),1,0,20⟩
/-- Rotation entry 1077 in the panel certificates modulo 181. -/
noncomputable def e181x1077 : Entry :=
  ⟨((-1510,2210,455),(-1690,-745,-1990),(-1495,-1390,1790)),1,0,34⟩
/-- Rotation entry 1078 in the panel certificates modulo 181. -/
noncomputable def e181x1078 : Entry :=
  ⟨((-935,-1430,2110),(1270,-2210,-935),(2210,665,1430)),1,0,57⟩
/-- Rotation entry 1079 in the panel certificates modulo 181. -/
noncomputable def e181x1079 : Entry := ⟨((935,-1270,2210),(1430,2210,665),(-2110,935,1430)),1,0,63⟩
/-- Rotation entry 1080 in the panel certificates modulo 181. -/
noncomputable def e181x1080 : Entry :=
  ⟨((-1865,-410,1930),(-1970,535,-1790),(-110,-2630,-665)),1,0,68⟩
/-- Rotation entry 1081 in the panel certificates modulo 181. -/
noncomputable def e181x1081 : Entry := ⟨((935,2210,-1270),(2110,-1430,-935),(1430,665,2210)),1,0,92⟩
/-- Rotation entry 1082 in the panel certificates modulo 181. -/
noncomputable def e181x1082 : Entry :=
  ⟨((-2210,745,1390),(-455,1990,-1790),(1510,1690,1495)),1,0,97⟩
/-- Rotation entry 1083 in the panel certificates modulo 181. -/
noncomputable def e181x1083 : Entry :=
  ⟨((-1270,935,2210),(-935,2110,-1430),(-2210,-1430,-665)),1,0,102⟩
/-- Rotation entry 1084 in the panel certificates modulo 181. -/
noncomputable def e181x1084 : Entry := ⟨((770,1490,2135),(-265,-2170,1610),(-2590,665,470)),1,0,115⟩
/-- Rotation entry 1085 in the panel certificates modulo 181. -/
noncomputable def e181x1085 : Entry :=
  ⟨((-1510,1865,-1270),(2030,1790,215),(-985,830,2390)),1,0,130⟩
/-- Rotation entry 1086 in the panel certificates modulo 181. -/
noncomputable def e181x1086 : Entry :=
  ⟨((-1510,2135,-730),(-2215,-1570,-10),(-430,590,2615)),1,0,138⟩
/-- Rotation entry 1087 in the panel certificates modulo 181. -/
noncomputable def e181x1087 : Entry := ⟨((535,250,2650),(1250,-2410,-25),(2350,1225,-590)),1,0,157⟩
/-- Rotation entry 1088 in the panel certificates modulo 181. -/
noncomputable def e181x1088 : Entry :=
  ⟨((-265,-770,2590),(-2170,-1490,-665),(1610,-2135,-470)),4,0,20⟩
/-- Rotation entry 1089 in the panel certificates modulo 181. -/
noncomputable def e181x1089 : Entry := ⟨((215,2650,550),(2450,-425,1090),(-1150,-410,2425)),4,0,24⟩
/-- Rotation entry 1090 in the panel certificates modulo 181. -/
noncomputable def e181x1090 : Entry :=
  ⟨((-425,2450,-1090),(-410,-1150,-2425),(-2650,-215,550)),4,0,33⟩
/-- Rotation entry 1091 in the panel certificates modulo 181. -/
noncomputable def e181x1091 : Entry :=
  ⟨((-2215,1510,430),(-1570,-2135,-590),(-10,730,-2615)),4,0,57⟩
/-- Rotation entry 1092 in the panel certificates modulo 181. -/
noncomputable def e181x1092 : Entry := ⟨((-1430,2210,665),(-935,-1270,2210),(2110,935,1430)),4,0,70⟩
/-- Rotation entry 1093 in the panel certificates modulo 181. -/
noncomputable def e181x1093 : Entry :=
  ⟨((-1610,-1255,1790),(-2105,290,-1690),(-590,2390,1145)),4,0,92⟩
/-- Rotation entry 1094 in the panel certificates modulo 181. -/
noncomputable def e181x1094 : Entry := ⟨((10,2615,-730),(-2215,430,1510),(1570,590,2135)),4,0,102⟩
/-- Rotation entry 1095 in the panel certificates modulo 181. -/
noncomputable def e181x1095 : Entry := ⟨((490,2585,-670),(170,-710,-2615),(-2665,430,-290)),4,0,107⟩
/-- Rotation entry 1096 in the panel certificates modulo 181. -/
noncomputable def e181x1096 : Entry :=
  ⟨((2215,-1090,1130),(1390,2270,-535),(-730,1015,2410)),4,0,111⟩
/-- Rotation entry 1097 in the panel certificates modulo 181. -/
noncomputable def e181x1097 : Entry := ⟨((-1790,215,2030),(830,-2390,985),(1865,1270,1510)),4,0,115⟩
/-- Rotation entry 1098 in the panel certificates modulo 181. -/
noncomputable def e181x1098 : Entry :=
  ⟨((-1090,2215,-1130),(1015,-730,-2410),(2270,1390,535)),4,0,124⟩
/-- Rotation entry 1099 in the panel certificates modulo 181. -/
noncomputable def e181x1099 : Entry := ⟨((-310,2530,-935),(2585,10,-830),(770,985,2410)),4,0,138⟩
/-- Rotation entry 1100 in the panel certificates modulo 181. -/
noncomputable def e181x1100 : Entry := ⟨((935,310,2530),(2410,770,-985),(-830,2585,-10)),4,0,146⟩
/-- Rotation entry 1101 in the panel certificates modulo 181. -/
noncomputable def e181x1101 : Entry :=
  ⟨((-1330,2185,910),(-1610,-70,-2185),(-1735,-1610,1330)),4,0,161⟩
/-- Rotation entry 1102 in the panel certificates modulo 181. -/
noncomputable def e181x1102 : Entry := ⟨((2160,180,1635),(-675,-2364,1152),(-1500,1323,1836)),0,6,4⟩
/-- Rotation entry 1103 in the panel certificates modulo 181. -/
noncomputable def e181x1103 : Entry := ⟨((-1500,2133,756),(-675,444,-2592),(2160,1620,-285)),0,6,23⟩
/-- Rotation entry 1104 in the panel certificates modulo 181. -/
noncomputable def e181x1104 : Entry :=
  ⟨((-1440,1635,1620),(-2205,-432,-1524),(660,2124,-1557)),0,6,24⟩
/-- Rotation entry 1105 in the panel certificates modulo 181. -/
noncomputable def e181x1105 : Entry :=
  ⟨((-1635,1440,-1620),(2160,1251,-1068),(-180,1932,1899)),0,6,34⟩
/-- Rotation entry 1106 in the panel certificates modulo 181. -/
noncomputable def e181x1106 : Entry :=
  ⟨((-1260,-960,2205),(-1365,-1764,-1548),(1980,-1827,336)),0,6,63⟩
/-- Rotation entry 1107 in the panel certificates modulo 181. -/
noncomputable def e181x1107 : Entry := ⟨((-2475,-12,1116),(660,-2205,1440),(900,1584,2013)),0,6,65⟩
/-- Rotation entry 1108 in the panel certificates modulo 181. -/
noncomputable def e181x1108 : Entry :=
  ⟨((1260,-960,2205),(1980,1827,-336),(-1365,1764,1548)),0,6,70⟩
/-- Rotation entry 1109 in the panel certificates modulo 181. -/
noncomputable def e181x1109 : Entry := ⟨((-315,960,2520),(960,-2331,1008),(-2520,-1008,69)),0,6,97⟩
/-- Rotation entry 1110 in the panel certificates modulo 181. -/
noncomputable def e181x1110 : Entry := ⟨((-960,1008,2331),(2520,69,1008),(-315,-2520,960)),0,6,101⟩
/-- Rotation entry 1111 in the panel certificates modulo 181. -/
noncomputable def e181x1111 : Entry :=
  ⟨((-555,-396,2628),(-2340,-1200,-675),(-1260,2403,96)),0,6,131⟩
/-- Rotation entry 1112 in the panel certificates modulo 181. -/
noncomputable def e181x1112 : Entry :=
  ⟨((180,-312,2691),(2340,-1341,-312),(-1365,-2340,-180)),0,6,146⟩
/-- Rotation entry 1113 in the panel certificates modulo 181. -/
noncomputable def e181x1113 : Entry :=
  ⟨((960,-1764,1827),(-2205,-1548,-336),(-1260,1365,1980)),0,6,157⟩
/-- Rotation entry 1114 in the panel certificates modulo 181. -/
noncomputable def e181x1114 : Entry :=
  ⟨((2160,1416,837),(1605,-1512,-1584),(360,-1755,2040)),0,6,161⟩
/-- Rotation entry 1115 in the panel certificates modulo 181. -/
noncomputable def e181x1115 : Entry := ⟨((0,-1629,2172),(0,-2172,-1629),(-2715,0,0)),0,6,0⟩
/-- Rotation entry 1116 in the panel certificates modulo 181. -/
noncomputable def e181x1116 : Entry :=
  ⟨((-795,1440,2160),(2160,1620,-285),(-1440,1635,-1620)),0,0,23⟩
/-- Rotation entry 1117 in the panel certificates modulo 181. -/
noncomputable def e181x1117 : Entry :=
  ⟨((-1620,-2160,285),(-1440,795,-2160),(-1635,1440,1620)),0,0,33⟩
/-- Rotation entry 1118 in the panel certificates modulo 181. -/
noncomputable def e181x1118 : Entry := ⟨((2160,360,1605),(180,-2685,360),(-1635,180,2160)),0,0,35⟩
/-- Rotation entry 1119 in the panel certificates modulo 181. -/
noncomputable def e181x1119 : Entry := ⟨((-765,1260,2280),(2520,960,315),(-660,2205,-1440)),0,0,65⟩
/-- Rotation entry 1120 in the panel certificates modulo 181. -/
noncomputable def e181x1120 : Entry :=
  ⟨((-2280,-1440,-315),(1260,-2205,960),(-765,660,2520)),0,0,92⟩
/-- Rotation entry 1121 in the panel certificates modulo 181. -/
noncomputable def e181x1121 : Entry :=
  ⟨((-1550,-775,2090),(-2215,250,-1550),(250,-2590,-775)),4,0,2⟩
/-- Rotation entry 1122 in the panel certificates modulo 181. -/
noncomputable def e181x1122 : Entry :=
  ⟨((-1895,-1810,710),(1090,-1810,-1705),(-1610,905,-1990)),4,0,11⟩
/-- Rotation entry 1123 in the panel certificates modulo 181. -/
noncomputable def e181x1123 : Entry :=
  ⟨((-2425,-410,1150),(-1090,-425,-2450),(550,-2650,215)),4,0,16⟩
/-- Rotation entry 1124 in the panel certificates modulo 181. -/
noncomputable def e181x1124 : Entry :=
  ⟨((-745,1690,1990),(2210,1510,-455),(-1390,1495,-1790)),4,0,25⟩
/-- Rotation entry 1125 in the panel certificates modulo 181. -/
noncomputable def e181x1125 : Entry := ⟨((-2135,470,1610),(770,2590,265),(1490,-665,2170)),4,0,26⟩
/-- Rotation entry 1126 in the panel certificates modulo 181. -/
noncomputable def e181x1126 : Entry := ⟨((1150,-2425,410),(2450,1090,-425),(215,550,2650)),4,0,27⟩
/-- Rotation entry 1127 in the panel certificates modulo 181. -/
noncomputable def e181x1127 : Entry := ⟨((775,1550,2090),(-250,2215,-1550),(-2590,250,775)),4,0,29⟩
/-- Rotation entry 1128 in the panel certificates modulo 181. -/
noncomputable def e181x1128 : Entry := ⟨((1255,290,2390),(1790,1690,-1145),(-1610,2105,590)),4,0,47⟩
/-- Rotation entry 1129 in the panel certificates modulo 181. -/
noncomputable def e181x1129 : Entry := ⟨((-770,-310,2585),(-985,2530,10),(2410,935,830)),4,0,68⟩
/-- Rotation entry 1130 in the panel certificates modulo 181. -/
noncomputable def e181x1130 : Entry :=
  ⟨((-1865,830,1790),(-1510,985,-2030),(1270,2390,215)),4,0,120⟩
/-- Rotation entry 1131 in the panel certificates modulo 181. -/
noncomputable def e181x1131 : Entry :=
  ⟨((2390,-215,1270),(985,2030,-1510),(-830,1790,1865)),4,0,121⟩
/-- Rotation entry 1132 in the panel certificates modulo 181. -/
noncomputable def e181x1132 : Entry :=
  ⟨((-2350,-590,1225),(-535,2650,250),(-1250,-25,-2410)),4,0,136⟩
/-- Rotation entry 1133 in the panel certificates modulo 181. -/
noncomputable def e181x1133 : Entry :=
  ⟨((-1610,-1090,1895),(-905,-1810,-1810),(1990,-1705,710)),4,0,137⟩
/-- Rotation entry 1134 in the panel certificates modulo 181. -/
noncomputable def e181x1134 : Entry :=
  ⟨((1570,-2215,-10),(-2135,-1510,-730),(-590,-430,2615)),4,0,140⟩
/-- Rotation entry 1135 in the panel certificates modulo 181. -/
noncomputable def e181x1135 : Entry :=
  ⟨((-250,535,2650),(-2410,-1250,25),(-1225,2350,-590)),4,0,145⟩
/-- Rotation entry 1136 in the panel certificates modulo 181. -/
noncomputable def e181x1136 : Entry := ⟨((590,-2615,430),(1570,-10,-2215),(2135,730,1510)),4,0,150⟩
/-- Rotation entry 1137 in the panel certificates modulo 181. -/
noncomputable def e181x1137 : Entry :=
  ⟨((250,-2650,-535),(-2410,25,-1250),(-1225,-590,2350)),4,0,151⟩
/-- Rotation entry 1138 in the panel certificates modulo 181. -/
noncomputable def e181x1138 : Entry := ⟨((-2350,-1250,535),(-1225,2410,250),(590,25,2650)),4,0,160⟩
/-- Rotation entry 1139 in the panel certificates modulo 181. -/
noncomputable def e181x1139 : Entry :=
  ⟨((535,-2410,1130),(-2270,-1015,-1090),(1390,-730,-2215)),4,0,168⟩
/-- Rotation entry 1140 in the panel certificates modulo 181. -/
noncomputable def e181x1140 : Entry :=
  ⟨((-910,2185,1330),(1330,1610,-1735),(2185,-70,1610)),4,0,169⟩
/-- Rotation entry 1141 in the panel certificates modulo 181. -/
noncomputable def e181x1141 : Entry :=
  ⟨((-250,2410,1225),(-2650,25,-590),(-535,-1250,2350)),4,0,171⟩
/-- Rotation entry 1142 in the panel certificates modulo 181. -/
noncomputable def e181x1142 : Entry :=
  ⟨((-2185,1330,910),(1610,1735,1330),(-70,-1610,2185)),4,0,172⟩
/-- Rotation entry 1143 in the panel certificates modulo 181. -/
noncomputable def e181x1143 : Entry :=
  ⟨((1015,-1090,2270),(730,-2215,-1390),(2410,1130,-535)),4,0,175⟩
/-- Rotation entry 1144 in the panel certificates modulo 181. -/
noncomputable def e181x1144 : Entry :=
  ⟨((-2650,-590,25),(250,-1225,-2410),(535,-2350,1250)),4,0,177⟩
/-- Rotation entry 1145 in the panel certificates modulo 181. -/
noncomputable def e181x1145 : Entry := ⟨((-2185,910,1330),(1610,1330,1735),(70,-2185,1610)),4,0,178⟩
/-- Rotation entry 1146 in the panel certificates modulo 181. -/
noncomputable def e181x1146 : Entry :=
  ⟨((1008,-1125,2256),(1605,2160,360),(1944,-1200,-1467)),0,3,1⟩
/-- Rotation entry 1147 in the panel certificates modulo 181. -/
noncomputable def e181x1147 : Entry :=
  ⟨((1008,1125,2256),(1944,1200,-1467),(-1605,2160,-360)),0,3,7⟩
/-- Rotation entry 1148 in the panel certificates modulo 181. -/
noncomputable def e181x1148 : Entry :=
  ⟨((1251,-1440,1932),(2160,1635,-180),(1068,-1620,-1899)),0,3,8⟩
/-- Rotation entry 1149 in the panel certificates modulo 181. -/
noncomputable def e181x1149 : Entry := ⟨((-1392,0,2331),(0,2715,0),(2331,0,1392)),0,3,10⟩
/-- Rotation entry 1150 in the panel certificates modulo 181. -/
noncomputable def e181x1150 : Entry :=
  ⟨((1068,-2160,1251),(1899,-180,-1932),(1620,1635,1440)),0,3,17⟩
/-- Rotation entry 1151 in the panel certificates modulo 181. -/
noncomputable def e181x1151 : Entry :=
  ⟨((-2160,-360,1605),(-837,-2040,-1584),(1416,-1755,1512)),0,3,36⟩
/-- Rotation entry 1152 in the panel certificates modulo 181. -/
noncomputable def e181x1152 : Entry :=
  ⟨((1635,1440,1620),(-432,2205,-1524),(-2124,660,1557)),0,3,40⟩
/-- Rotation entry 1153 in the panel certificates modulo 181. -/
noncomputable def e181x1153 : Entry := ⟨((-2685,-360,180),(396,-2580,747),(72,765,2604)),0,3,51⟩
/-- Rotation entry 1154 in the panel certificates modulo 181. -/
noncomputable def e181x1154 : Entry := ⟨((-1629,-2160,-228),(2172,-1620,-171),(0,-285,2700)),0,3,54⟩
/-- Rotation entry 1155 in the panel certificates modulo 181. -/
noncomputable def e181x1155 : Entry :=
  ⟨((-2013,900,1584),(-1116,-2475,-12),(1440,-660,2205)),0,3,62⟩
/-- Rotation entry 1156 in the panel certificates modulo 181. -/
noncomputable def e181x1156 : Entry := ⟨((-2448,795,864),(1125,2160,1200),(336,-1440,2277)),0,3,118⟩
/-- Rotation entry 1157 in the panel certificates modulo 181. -/
noncomputable def e181x1157 : Entry := ⟨((2403,-1200,396),(-1260,-2340,555),(-96,675,2628)),0,3,142⟩
/-- Rotation entry 1158 in the panel certificates modulo 181. -/
noncomputable def e181x1158 : Entry :=
  ⟨((1642,1865,1094),(-1831,1930,-542),(-1150,-410,2425)),4,3,24⟩
/-- Rotation entry 1159 in the panel certificates modulo 181. -/
noncomputable def e181x1159 : Entry :=
  ⟨((-1810,1090,1705),(-1991,-550,-1762),(-362,-2425,1166)),4,3,53⟩
/-- Rotation entry 1160 in the panel certificates modulo 181. -/
noncomputable def e181x1160 : Entry := ⟨((-122,935,2546),(2329,-1270,578),(1390,2210,-745)),4,3,64⟩
/-- Rotation entry 1161 in the panel certificates modulo 181. -/
noncomputable def e181x1161 : Entry :=
  ⟨((1255,1790,1610),(-1738,1930,-791),(-1666,-665,2038)),4,3,77⟩
/-- Rotation entry 1162 in the panel certificates modulo 181. -/
noncomputable def e181x1162 : Entry := ⟨((418,1145,2426),(2551,590,-718),(-830,2390,-985)),4,3,115⟩
/-- Rotation entry 1163 in the panel certificates modulo 181. -/
noncomputable def e181x1163 : Entry :=
  ⟨((-2160,-1635,180),(-360,180,-2685),(1605,-2160,-360)),0,0,8⟩
/-- Rotation entry 1164 in the panel certificates modulo 181. -/
noncomputable def e181x1164 : Entry :=
  ⟨((-2160,1620,-285),(795,1440,2160),(-1440,-1635,1620)),0,0,26⟩
/-- Rotation entry 1165 in the panel certificates modulo 181. -/
noncomputable def e181x1165 : Entry :=
  ⟨((-2205,-660,1440),(960,-2520,315),(-1260,-765,-2280)),0,0,75⟩
/-- Rotation entry 1166 in the panel certificates modulo 181. -/
noncomputable def e181x1166 : Entry := ⟨((-1705,1810,1090),(710,1810,-1895),(1990,905,1610)),4,0,10⟩
/-- Rotation entry 1167 in the panel certificates modulo 181. -/
noncomputable def e181x1167 : Entry :=
  ⟨((-1090,1705,1810),(-1895,710,-1810),(-1610,-1990,905)),4,0,12⟩
/-- Rotation entry 1168 in the panel certificates modulo 181. -/
noncomputable def e181x1168 : Entry := ⟨((-470,1610,2135),(665,2170,-1490),(2590,-265,770)),4,0,42⟩
/-- Rotation entry 1169 in the panel certificates modulo 181. -/
noncomputable def e181x1169 : Entry :=
  ⟨((1690,1145,1790),(2105,-590,-1610),(290,-2390,1255)),4,0,43⟩
/-- Rotation entry 1170 in the panel certificates modulo 181. -/
noncomputable def e181x1170 : Entry := ⟨((-775,250,2590),(2090,-1550,775),(1550,2215,250)),4,0,51⟩
/-- Rotation entry 1171 in the panel certificates modulo 181. -/
noncomputable def e181x1171 : Entry :=
  ⟨((-1495,1510,1690),(1790,-455,1990),(-1390,-2210,745)),4,0,64⟩
/-- Rotation entry 1172 in the panel certificates modulo 181. -/
noncomputable def e181x1172 : Entry :=
  ⟨((-2590,-665,-470),(-265,2170,-1610),(-770,1490,2135)),4,0,118⟩
/-- Rotation entry 1173 in the panel certificates modulo 181. -/
noncomputable def e181x1173 : Entry :=
  ⟨((-2270,-1390,-535),(1090,-2215,1130),(-1015,730,2410)),4,0,124⟩
/-- Rotation entry 1174 in the panel certificates modulo 181. -/
noncomputable def e181x1174 : Entry :=
  ⟨((-1790,2030,215),(-1865,-1510,-1270),(-830,-985,2390)),4,0,126⟩
/-- Rotation entry 1175 in the panel certificates modulo 181. -/
noncomputable def e181x1175 : Entry :=
  ⟨((-2390,-985,830),(-215,2030,1790),(1270,-1510,1865)),4,0,128⟩
/-- Rotation entry 1176 in the panel certificates modulo 181. -/
noncomputable def e181x1176 : Entry :=
  ⟨((1810,-1810,905),(-710,-1705,-1990),(-1895,-1090,1610)),4,0,141⟩
/-- Rotation entry 1177 in the panel certificates modulo 181. -/
noncomputable def e181x1177 : Entry := ⟨((-830,-10,2585),(2410,-985,770),(935,2530,310)),4,0,149⟩
/-- Rotation entry 1178 in the panel certificates modulo 181. -/
noncomputable def e181x1178 : Entry :=
  ⟨((-730,1390,2215),(1015,2270,-1090),(-2410,535,-1130)),4,0,173⟩
/-- Rotation entry 1179 in the panel certificates modulo 181. -/
noncomputable def e181x1179 : Entry :=
  ⟨((-1524,-2205,432),(1620,-1440,-1635),(-1557,660,-2124)),0,3,19⟩
/-- Rotation entry 1180 in the panel certificates modulo 181. -/
noncomputable def e181x1180 : Entry :=
  ⟨((-1440,1635,1620),(1251,2160,-1068),(-1932,180,-1899)),0,3,24⟩
/-- Rotation entry 1181 in the panel certificates modulo 181. -/
noncomputable def e181x1181 : Entry :=
  ⟨((-1851,1440,1368),(1368,2280,-549),(-1440,315,-2280)),0,3,77⟩
/-- Rotation entry 1182 in the panel certificates modulo 181. -/
noncomputable def e181x1182 : Entry :=
  ⟨((-675,2340,1200),(-2628,-555,-396),(-96,-1260,2403)),0,3,107⟩
/-- Rotation entry 1183 in the panel certificates modulo 181. -/
noncomputable def e181x1183 : Entry :=
  ⟨((-2475,660,900),(324,2520,-957),(-1068,-765,-2376)),0,3,121⟩
/-- Rotation entry 1184 in the panel certificates modulo 181. -/
noncomputable def e181x1184 : Entry :=
  ⟨((-180,2340,1365),(2496,675,-828),(1053,-1200,2196)),0,3,145⟩
/-- Rotation entry 1185 in the panel certificates modulo 181. -/
noncomputable def e181x1185 : Entry :=
  ⟨((-180,-2340,1365),(-1053,-1200,-2196),(-2496,675,828)),0,3,154⟩
/-- Rotation entry 1186 in the panel certificates modulo 181. -/
noncomputable def e181x1186 : Entry := ⟨((-72,-2685,396),(-765,-360,-2580),(-2604,180,747)),0,3,168⟩
/-- Rotation entry 1187 in the panel certificates modulo 181. -/
noncomputable def e181x1187 : Entry :=
  ⟨((1810,362,-1991),(-905,2534,-362),(-1810,-905,-1810)),3,6,0⟩
/-- Rotation entry 1188 in the panel certificates modulo 181. -/
noncomputable def e181x1188 : Entry := ⟨((-1810,362,-1991),(905,2534,-362),(1810,-905,-1810)),2,6,0⟩
/-- Rotation entry 1189 in the panel certificates modulo 181. -/
noncomputable def e181x1189 : Entry :=
  ⟨((-1200,-2340,675),(-1125,1200,2160),(2160,-675,1500)),0,0,126⟩
/-- Rotation entry 1190 in the panel certificates modulo 181. -/
noncomputable def e181x1190 : Entry :=
  ⟨((2590,775,-250),(-775,2090,-1550),(250,-1550,-2215)),2,0,37⟩
/-- Rotation entry 1191 in the panel certificates modulo 181. -/
noncomputable def e181x1191 : Entry := ⟨((2215,-1250,950),(950,2375,910),(-1250,-410,2375)),2,0,80⟩
/-- Rotation entry 1192 in the panel certificates modulo 181. -/
noncomputable def e181x1192 : Entry := ⟨((2530,10,-985),(-935,-830,-2410),(310,-2585,770)),2,0,85⟩
/-- Rotation entry 1193 in the panel certificates modulo 181. -/
noncomputable def e181x1193 : Entry := ⟨((-1490,-2135,770),(-2170,1610,265),(665,470,2590)),2,0,133⟩
/-- Rotation entry 1194 in the panel certificates modulo 181. -/
noncomputable def e181x1194 : Entry :=
  ⟨((-1570,-2215,10),(-2135,1510,-730),(590,-430,-2615)),2,0,147⟩
/-- Rotation entry 1195 in the panel certificates modulo 181. -/
noncomputable def e181x1195 : Entry :=
  ⟨((2470,-490,-1015),(1015,2030,1490),(490,-1735,2030)),4,0,30⟩
/-- Rotation entry 1196 in the panel certificates modulo 181. -/
noncomputable def e181x1196 : Entry :=
  ⟨((-490,-2030,1735),(-2470,1015,490),(-1015,-1490,-2030)),4,0,37⟩
/-- Rotation entry 1197 in the panel certificates modulo 181. -/
noncomputable def e181x1197 : Entry := ⟨((-1570,-2135,-590),(-2215,1510,430),(10,-730,2615)),4,0,57⟩
/-- Rotation entry 1198 in the panel certificates modulo 181. -/
noncomputable def e181x1198 : Entry :=
  ⟨((-1150,-2450,-215),(-410,425,-2650),(2425,-1090,-550)),4,0,61⟩
/-- Rotation entry 1199 in the panel certificates modulo 181. -/
noncomputable def e181x1199 : Entry :=
  ⟨((665,-2210,-1430),(2210,1270,-935),(-1430,935,-2110)),4,0,79⟩
/-- Rotation entry 1200 in the panel certificates modulo 181. -/
noncomputable def e181x1200 : Entry :=
  ⟨((2630,-665,-110),(-535,-1790,-1970),(-410,-1930,1865)),4,0,80⟩
/-- Rotation entry 1201 in the panel certificates modulo 181. -/
noncomputable def e181x1201 : Entry := ⟨((-670,-2585,490),(-2615,710,170),(290,430,2665)),4,0,117⟩
/-- Rotation entry 1202 in the panel certificates modulo 181. -/
noncomputable def e181x1202 : Entry :=
  ⟨((730,-2410,-1015),(2215,1130,-1090),(-1390,535,-2270)),4,0,133⟩
/-- Rotation entry 1203 in the panel certificates modulo 181. -/
noncomputable def e181x1203 : Entry := ⟨((590,-2615,430),(-1570,10,2215),(2135,730,1510)),4,0,150⟩
/-- Rotation entry 1204 in the panel certificates modulo 181. -/
noncomputable def e181x1204 : Entry := ⟨((25,-2650,590),(1250,535,2350),(-2410,250,1225)),4,0,162⟩
/-- Rotation entry 1205 in the panel certificates modulo 181. -/
noncomputable def e181x1205 : Entry := ⟨((2110,110,-1705),(110,2695,310),(1705,-310,2090)),4,0,182⟩
/-- Rotation entry 1206 in the panel certificates modulo 181. -/
noncomputable def e181x1206 : Entry :=
  ⟨((-756,-2133,-1500),(2592,-444,-675),(285,-1620,2160)),0,1,16⟩
/-- Rotation entry 1207 in the panel certificates modulo 181. -/
noncomputable def e181x1207 : Entry := ⟨((180,-360,2685),(2709,12,-180),(-12,-2691,-360)),0,1,44⟩
/-- Rotation entry 1208 in the panel certificates modulo 181. -/
noncomputable def e181x1208 : Entry := ⟨((2685,180,-360),(-72,2604,765),(-396,747,-2580)),0,1,49⟩
/-- Rotation entry 1209 in the panel certificates modulo 181. -/
noncomputable def e181x1209 : Entry := ⟨((579,-2628,-360),(-2520,-660,765),(828,-171,2580)),0,1,57⟩
/-- Rotation entry 1210 in the panel certificates modulo 181. -/
noncomputable def e181x1210 : Entry :=
  ⟨((2283,-756,1260),(1260,2205,-960),(756,-1392,-2205)),0,1,89⟩
/-- Rotation entry 1211 in the panel certificates modulo 181. -/
noncomputable def e181x1211 : Entry :=
  ⟨((957,-324,-2520),(-2376,-1068,-765),(900,-2475,660)),0,1,104⟩
/-- Rotation entry 1212 in the panel certificates modulo 181. -/
noncomputable def e181x1212 : Entry :=
  ⟨((1500,-675,2160),(1323,2364,-180),(-1836,1152,1635)),0,1,107⟩
/-- Rotation entry 1213 in the panel certificates modulo 181. -/
noncomputable def e181x1213 : Entry :=
  ⟨((-675,-1200,-2340),(96,2403,-1260),(2628,-396,-555)),0,1,129⟩
/-- Rotation entry 1214 in the panel certificates modulo 181. -/
noncomputable def e181x1214 : Entry :=
  ⟨((-1260,-1980,-1365),(-1848,-189,1980),(1539,-1848,1260)),0,1,136⟩
/-- Rotation entry 1215 in the panel certificates modulo 181. -/
noncomputable def e181x1215 : Entry :=
  ⟨((828,-2496,-675),(-2196,-1053,1200),(1365,-180,2340)),0,1,142⟩
/-- Rotation entry 1216 in the panel certificates modulo 181. -/
noncomputable def e181x1216 : Entry :=
  ⟨((2340,-555,-1260),(-963,1116,-2280),(-984,-2412,-765)),0,1,147⟩
/-- Rotation entry 1217 in the panel certificates modulo 181. -/
noncomputable def e181x1217 : Entry := ⟨((2580,-360,-765),(171,2628,-660),(828,579,2520)),0,1,161⟩
/-- Rotation entry 1218 in the panel certificates modulo 181. -/
noncomputable def e181x1218 : Entry :=
  ⟨((324,-2475,-1068),(-957,900,-2376),(-2520,-660,765)),0,2,57⟩
/-- Rotation entry 1219 in the panel certificates modulo 181. -/
noncomputable def e181x1219 : Entry :=
  ⟨((1116,-1440,2013),(-2475,-660,900),(12,-2205,-1584)),0,2,104⟩
/-- Rotation entry 1220 in the panel certificates modulo 181. -/
noncomputable def e181x1220 : Entry :=
  ⟨((-612,-2280,-1341),(-2091,1260,-1188),(-1620,-765,2040)),0,2,166⟩
/-- Rotation entry 1221 in the panel certificates modulo 181. -/
noncomputable def e181x1221 : Entry := ⟨((2160,795,1440),(1200,864,-2277),(1125,-2448,-336)),0,6,19⟩
/-- Rotation entry 1222 in the panel certificates modulo 181. -/
noncomputable def e181x1222 : Entry :=
  ⟨((-1260,-2403,-96),(-2340,1200,675),(555,-396,2628)),0,6,130⟩
/-- Rotation entry 1223 in the panel certificates modulo 181. -/
noncomputable def e181x1223 : Entry := ⟨((-1810,-905,1810),(-362,2534,905),(1991,-362,1810)),4,1,0⟩
/-- Rotation entry 1224 in the panel certificates modulo 181. -/
noncomputable def e181x1224 : Entry := ⟨((180,-2685,-360),(-12,360,-2691),(2709,180,12)),0,2,36⟩
/-- Rotation entry 1225 in the panel certificates modulo 181. -/
noncomputable def e181x1225 : Entry :=
  ⟨((2040,-1620,765),(-360,765,2580),(-1755,-2040,360)),0,0,178⟩
/-- Rotation entry 1226 in the panel certificates modulo 181. -/
noncomputable def e181x1226 : Entry :=
  ⟨((-1495,-1510,1690),(-1790,-455,-1990),(1390,-2210,-745)),2,0,87⟩
/-- Rotation entry 1227 in the panel certificates modulo 181. -/
noncomputable def e181x1227 : Entry :=
  ⟨((-1260,-1980,1365),(-555,-1260,-2340),(2340,-1365,180)),0,0,158⟩
/-- Rotation entry 1228 in the panel certificates modulo 181. -/
noncomputable def e181x1228 : Entry :=
  ⟨((-1635,-1620,-1440),(-2124,1557,660),(-432,-1524,2205)),0,4,42⟩
/-- Rotation entry 1229 in the panel certificates modulo 181. -/
noncomputable def e181x1229 : Entry :=
  ⟨((675,-1200,-2340),(-96,2403,-1260),(-2628,-396,-555)),0,4,132⟩
/-- Rotation entry 1230 in the panel certificates modulo 181. -/
noncomputable def e181x1230 : Entry :=
  ⟨((1848,-189,-1980),(-1260,1980,-1365),(-1539,-1848,-1260)),0,4,155⟩
/-- Rotation entry 1231 in the panel certificates modulo 181. -/
noncomputable def e181x1231 : Entry := ⟨((660,-171,2628),(2520,828,-579),(765,-2580,-360)),0,6,166⟩
/-- Rotation entry 1232 in the panel certificates modulo 181. -/
noncomputable def e181x1232 : Entry :=
  ⟨((1390,-1790,-1495),(745,1990,-1690),(2210,455,1510)),2,0,28⟩
/-- Rotation entry 1233 in the panel certificates modulo 181. -/
noncomputable def e181x1233 : Entry := ⟨((2585,710,430),(490,-170,-2665),(670,-2615,290)),2,0,31⟩
/-- Rotation entry 1234 in the panel certificates modulo 181. -/
noncomputable def e181x1234 : Entry :=
  ⟨((455,-1990,-1790),(-2210,745,-1390),(-1510,-1690,1495)),2,0,59⟩
/-- Rotation entry 1235 in the panel certificates modulo 181. -/
noncomputable def e181x1235 : Entry :=
  ⟨((-665,-2210,1430),(-2210,1270,935),(-1430,-935,-2110)),2,0,72⟩
/-- Rotation entry 1236 in the panel certificates modulo 181. -/
noncomputable def e181x1236 : Entry :=
  ⟨((1970,-535,-1790),(-1865,-410,-1930),(-110,-2630,665)),2,0,90⟩
/-- Rotation entry 1237 in the panel certificates modulo 181. -/
noncomputable def e181x1237 : Entry :=
  ⟨((-1015,-2410,730),(-2270,535,-1390),(-1090,1130,2215)),2,0,123⟩
/-- Rotation entry 1238 in the panel certificates modulo 181. -/
noncomputable def e181x1238 : Entry :=
  ⟨((-1490,-1015,2030),(-1015,2470,490),(2030,490,1735)),4,0,49⟩
/-- Rotation entry 1239 in the panel certificates modulo 181. -/
noncomputable def e181x1239 : Entry := ⟨((-1790,-535,1970),(1930,410,1865),(665,-2630,-110)),4,0,59⟩
/-- Rotation entry 1240 in the panel certificates modulo 181. -/
noncomputable def e181x1240 : Entry := ⟨((-265,-1610,2170),(2590,470,665),(-770,2135,1490)),4,0,123⟩
/-- Rotation entry 1241 in the panel certificates modulo 181. -/
noncomputable def e181x1241 : Entry := ⟨((-285,-2160,1620),(756,1500,2133),(-2592,675,444)),0,2,19⟩
/-- Rotation entry 1242 in the panel certificates modulo 181. -/
noncomputable def e181x1242 : Entry :=
  ⟨((-2280,-765,1260),(-612,-1620,-2091),(1341,-2040,1188)),0,2,62⟩
/-- Rotation entry 1243 in the panel certificates modulo 181. -/
noncomputable def e181x1243 : Entry := ⟨((2403,-1200,-396),(-96,675,-2628),(1260,2340,555)),0,2,152⟩
/-- Rotation entry 1244 in the panel certificates modulo 181. -/
noncomputable def e181x1244 : Entry :=
  ⟨((2040,765,1620),(-1341,2280,612),(-1188,-1260,2091)),0,2,175⟩
/-- Rotation entry 1245 in the panel certificates modulo 181. -/
noncomputable def e181x1245 : Entry := ⟨((936,1755,1848),(2523,-360,-936),(360,-2040,1755)),0,2,182⟩
/-- Rotation entry 1246 in the panel certificates modulo 181. -/
noncomputable def e181x1246 : Entry := ⟨((-180,-360,2685),(2709,-12,180),(12,-2691,-360)),0,4,29⟩
/-- Rotation entry 1247 in the panel certificates modulo 181. -/
noncomputable def e181x1247 : Entry := ⟨((1629,228,2160),(0,2700,-285),(-2172,171,1620)),0,4,53⟩
/-- Rotation entry 1248 in the panel certificates modulo 181. -/
noncomputable def e181x1248 : Entry :=
  ⟨((-336,-1827,1980),(-1548,1764,1365),(-2205,-960,-1260)),0,4,79⟩
/-- Rotation entry 1249 in the panel certificates modulo 181. -/
noncomputable def e181x1249 : Entry :=
  ⟨((-1173,-1836,1620),(-1836,1848,765),(-1620,-765,-2040)),0,4,167⟩
/-- Rotation entry 1250 in the panel certificates modulo 181. -/
noncomputable def e181x1250 : Entry :=
  ⟨((837,-1416,2160),(-1584,1512,1605),(2040,1755,360)),0,4,169⟩
/-- Rotation entry 1251 in the panel certificates modulo 181. -/
noncomputable def e181x1251 : Entry := ⟨((1755,360,2040),(1848,936,-1755),(-936,2523,360)),0,4,174⟩
/-- Rotation entry 1252 in the panel certificates modulo 181. -/
noncomputable def e181x1252 : Entry :=
  ⟨((2475,-324,-1068),(-660,-2520,-765),(900,-957,2376)),0,6,72⟩
/-- Rotation entry 1253 in the panel certificates modulo 181. -/
noncomputable def e181x1253 : Entry :=
  ⟨((1200,-2340,675),(1125,1200,2160),(-2160,-675,1500)),0,0,123⟩
/-- Rotation entry 1254 in the panel certificates modulo 181. -/
noncomputable def e181x1254 : Entry :=
  ⟨((1495,-1510,-1690),(1390,2210,-745),(1790,-455,1990)),4,0,64⟩
/-- Rotation entry 1255 in the panel certificates modulo 181. -/
noncomputable def e181x1255 : Entry :=
  ⟨((1495,-1690,-1510),(1390,-745,2210),(-1790,-1990,455)),4,0,90⟩
/-- Rotation entry 1256 in the panel certificates modulo 181. -/
noncomputable def e181x1256 : Entry :=
  ⟨((-1705,-710,1990),(1090,1895,1610),(1810,-1810,905)),4,0,142⟩
/-- Rotation entry 1257 in the panel certificates modulo 181. -/
noncomputable def e181x1257 : Entry := ⟨((-730,-2135,1510),(-10,1570,2215),(2615,-590,430)),4,0,143⟩
/-- Rotation entry 1258 in the panel certificates modulo 181. -/
noncomputable def e181x1258 : Entry :=
  ⟨((-1705,-2090,310),(-2110,1705,-110),(110,310,2695)),4,0,164⟩
/-- Rotation entry 1259 in the panel certificates modulo 181. -/
noncomputable def e181x1259 : Entry :=
  ⟨((1735,-1330,1610),(1330,-910,-2185),(-1610,-2185,-70)),4,0,179⟩
/-- Rotation entry 1260 in the panel certificates modulo 181. -/
noncomputable def e181x1260 : Entry := ⟨((-228,-2700,-171),(1629,0,-2172),(-2160,285,-1620)),0,3,21⟩
/-- Rotation entry 1261 in the panel certificates modulo 181. -/
noncomputable def e181x1261 : Entry :=
  ⟨((-864,-1200,2277),(-2448,1125,-336),(795,2160,1440)),0,3,28⟩
/-- Rotation entry 1262 in the panel certificates modulo 181. -/
noncomputable def e181x1262 : Entry :=
  ⟨((1152,675,2364),(-1836,-1500,1323),(1635,-2160,-180)),0,3,29⟩
/-- Rotation entry 1263 in the panel certificates modulo 181. -/
noncomputable def e181x1263 : Entry := ⟨((-12,360,2691),(-180,2685,-360),(-2709,-180,12)),0,3,35⟩
/-- Rotation entry 1264 in the panel certificates modulo 181. -/
noncomputable def e181x1264 : Entry :=
  ⟨((-1116,-2475,-12),(-2013,900,1584),(-1440,660,-2205)),0,3,62⟩
/-- Rotation entry 1265 in the panel certificates modulo 181. -/
noncomputable def e181x1265 : Entry := ⟨((1008,960,2331),(2520,-315,-960),(69,-2520,1008)),0,3,87⟩
/-- Rotation entry 1266 in the panel certificates modulo 181. -/
noncomputable def e181x1266 : Entry :=
  ⟨((-1467,-2160,-744),(-2280,1440,315),(-144,-795,2592)),0,3,89⟩
/-- Rotation entry 1267 in the panel certificates modulo 181. -/
noncomputable def e181x1267 : Entry :=
  ⟨((957,-2520,324),(2376,765,-1068),(-900,-660,-2475)),0,3,106⟩
/-- Rotation entry 1268 in the panel certificates modulo 181. -/
noncomputable def e181x1268 : Entry :=
  ⟨((864,-795,2448),(-1200,2160,1125),(-2277,-1440,336)),0,3,113⟩
/-- Rotation entry 1269 in the panel certificates modulo 181. -/
noncomputable def e181x1269 : Entry :=
  ⟨((-180,-1365,2340),(2691,180,312),(312,-2340,-1341)),0,3,144⟩
/-- Rotation entry 1270 in the panel certificates modulo 181. -/
noncomputable def e181x1270 : Entry := ⟨((747,-180,2604),(396,2685,72),(-2580,360,765)),0,3,161⟩
/-- Rotation entry 1271 in the panel certificates modulo 181. -/
noncomputable def e181x1271 : Entry :=
  ⟨((2091,-1260,-1188),(-1620,-765,-2040),(-612,-2280,1341)),0,3,167⟩
/-- Rotation entry 1272 in the panel certificates modulo 181. -/
noncomputable def e181x1272 : Entry :=
  ⟨((490,-1015,-2470),(-2606,-730,-217),(583,-2410,1106)),4,3,3⟩
/-- Rotation entry 1273 in the panel certificates modulo 181. -/
noncomputable def e181x1273 : Entry :=
  ⟨((730,-1390,-2215),(2258,1495,-194),(1319,-1790,1558)),4,3,173⟩
/-- Rotation entry 1274 in the panel certificates modulo 181. -/
noncomputable def e181x1274 : Entry :=
  ⟨((-490,1015,2470),(-2030,1490,-1015),(-1735,-2030,490)),4,0,3⟩
/-- Rotation entry 1275 in the panel certificates modulo 181. -/
noncomputable def e181x1275 : Entry := ⟨((710,-1895,1810),(1990,1610,905),(-1705,1090,1810)),4,0,9⟩
/-- Rotation entry 1276 in the panel certificates modulo 181. -/
noncomputable def e181x1276 : Entry := ⟨((2135,-1610,-470),(-1490,-2170,665),(770,265,2590)),4,0,28⟩
/-- Rotation entry 1277 in the panel certificates modulo 181. -/
noncomputable def e181x1277 : Entry :=
  ⟨((1790,-455,1990),(-1495,1510,1690),(1390,2210,-745)),4,0,64⟩
/-- Rotation entry 1278 in the panel certificates modulo 181. -/
noncomputable def e181x1278 : Entry :=
  ⟨((1430,-935,2110),(665,-2210,-1430),(2210,1270,-935)),4,0,79⟩
/-- Rotation entry 1279 in the panel certificates modulo 181. -/
noncomputable def e181x1279 : Entry := ⟨((910,950,2375),(-2375,1250,410),(-950,-2215,1250)),4,0,91⟩
/-- Rotation entry 1280 in the panel certificates modulo 181. -/
noncomputable def e181x1280 : Entry :=
  ⟨((-2135,-1510,-730),(590,430,-2615),(1570,-2215,-10)),4,0,140⟩
/-- Rotation entry 1281 in the panel certificates modulo 181. -/
noncomputable def e181x1281 : Entry := ⟨((10,830,2585),(-985,2410,-770),(2530,935,-310)),4,0,144⟩
/-- Rotation entry 1282 in the panel certificates modulo 181. -/
noncomputable def e181x1282 : Entry := ⟨((-2410,-1250,25),(-250,535,2650),(1225,-2350,590)),4,0,145⟩
/-- Rotation entry 1283 in the panel certificates modulo 181. -/
noncomputable def e181x1283 : Entry := ⟨((2410,-985,770),(-830,-10,2585),(-935,-2530,-310)),4,0,149⟩
/-- Rotation entry 1284 in the panel certificates modulo 181. -/
noncomputable def e181x1284 : Entry := ⟨((-1705,-2090,310),(2110,-1705,110),(110,310,2695)),4,0,164⟩
/-- Rotation entry 1285 in the panel certificates modulo 181. -/
noncomputable def e181x1285 : Entry := ⟨((1989,0,1848),(1848,0,-1989),(0,2715,0)),0,3,11⟩
/-- Rotation entry 1286 in the panel certificates modulo 181. -/
noncomputable def e181x1286 : Entry :=
  ⟨((1440,-660,2205),(2013,-900,-1584),(-1116,-2475,-12)),0,3,62⟩
/-- Rotation entry 1287 in the panel certificates modulo 181. -/
noncomputable def e181x1287 : Entry := ⟨((-1548,1365,1764),(2205,1260,960),(336,-1980,1827)),0,3,76⟩
/-- Rotation entry 1288 in the panel certificates modulo 181. -/
noncomputable def e181x1288 : Entry :=
  ⟨((1368,-2280,-549),(-1440,-315,-2280),(1851,1440,-1368)),0,3,86⟩
/-- Rotation entry 1289 in the panel certificates modulo 181. -/
noncomputable def e181x1289 : Entry :=
  ⟨((-675,-2340,-1200),(-2496,180,1053),(828,-1365,2196)),0,3,114⟩
/-- Rotation entry 1290 in the panel certificates modulo 181. -/
noncomputable def e181x1290 : Entry := ⟨((1116,-1440,-2013),(2475,660,900),(12,-2205,1584)),0,3,120⟩
/-- Rotation entry 1291 in the panel certificates modulo 181. -/
noncomputable def e181x1291 : Entry :=
  ⟨((-1980,-1365,-1260),(-1848,1260,1539),(189,-1980,1848)),0,3,143⟩
/-- Rotation entry 1292 in the panel certificates modulo 181. -/
noncomputable def e181x1292 : Entry :=
  ⟨((660,-2520,-765),(-2475,-324,-1068),(-900,-957,2376)),0,6,77⟩
/-- Rotation entry 1293 in the panel certificates modulo 181. -/
noncomputable def e181x1293 : Entry := ⟨((490,1015,2470),(2030,1490,-1015),(1735,-2030,490)),1,0,6⟩
/-- Rotation entry 1294 in the panel certificates modulo 181. -/
noncomputable def e181x1294 : Entry :=
  ⟨((-710,-1895,1810),(-1990,1610,905),(1705,1090,1810)),1,0,12⟩
/-- Rotation entry 1295 in the panel certificates modulo 181. -/
noncomputable def e181x1295 : Entry :=
  ⟨((-2135,-1610,-470),(1490,-2170,665),(-770,265,2590)),1,0,21⟩
/-- Rotation entry 1296 in the panel certificates modulo 181. -/
noncomputable def e181x1296 : Entry :=
  ⟨((-1790,-455,1990),(1495,1510,1690),(-1390,2210,-745)),1,0,69⟩
/-- Rotation entry 1297 in the panel certificates modulo 181. -/
noncomputable def e181x1297 : Entry :=
  ⟨((-1430,-935,2110),(-665,-2210,-1430),(-2210,1270,-935)),1,0,86⟩
/-- Rotation entry 1298 in the panel certificates modulo 181. -/
noncomputable def e181x1298 : Entry := ⟨((-910,950,2375),(2375,1250,410),(950,-2215,1250)),1,0,90⟩
/-- Rotation entry 1299 in the panel certificates modulo 181. -/
noncomputable def e181x1299 : Entry := ⟨((2410,-1250,25),(250,535,2650),(-1225,-2350,590)),1,0,140⟩
/-- Rotation entry 1300 in the panel certificates modulo 181. -/
noncomputable def e181x1300 : Entry := ⟨((-10,830,2585),(985,2410,-770),(-2530,935,-310)),1,0,141⟩
/-- Rotation entry 1301 in the panel certificates modulo 181. -/
noncomputable def e181x1301 : Entry :=
  ⟨((2135,-1510,-730),(-590,430,-2615),(-1570,-2215,-10)),1,0,145⟩
/-- Rotation entry 1302 in the panel certificates modulo 181. -/
noncomputable def e181x1302 : Entry := ⟨((-2410,-985,770),(830,-10,2585),(935,-2530,-310)),1,0,152⟩
/-- Rotation entry 1303 in the panel certificates modulo 181. -/
noncomputable def e181x1303 : Entry :=
  ⟨((1705,-2090,310),(-2110,-1705,110),(-110,310,2695)),1,0,161⟩
/-- Rotation entry 1304 in the panel certificates modulo 181. -/
noncomputable def e181x1304 : Entry := ⟨((-1989,0,1848),(-1848,0,-1989),(0,2715,0)),0,2,10⟩
/-- Rotation entry 1305 in the panel certificates modulo 181. -/
noncomputable def e181x1305 : Entry := ⟨((12,360,2691),(180,2685,-360),(2709,-180,12)),0,2,38⟩
/-- Rotation entry 1306 in the panel certificates modulo 181. -/
noncomputable def e181x1306 : Entry :=
  ⟨((-1152,675,2364),(1836,-1500,1323),(-1635,-2160,-180)),0,2,44⟩
/-- Rotation entry 1307 in the panel certificates modulo 181. -/
noncomputable def e181x1307 : Entry :=
  ⟨((-1440,-660,2205),(-2013,-900,-1584),(1116,-2475,-12)),0,2,55⟩
/-- Rotation entry 1308 in the panel certificates modulo 181. -/
noncomputable def e181x1308 : Entry :=
  ⟨((1548,1365,1764),(-2205,1260,960),(-336,-1980,1827)),0,2,73⟩
/-- Rotation entry 1309 in the panel certificates modulo 181. -/
noncomputable def e181x1309 : Entry :=
  ⟨((-1368,-2280,-549),(1440,-315,-2280),(-1851,1440,-1368)),0,2,79⟩
/-- Rotation entry 1310 in the panel certificates modulo 181. -/
noncomputable def e181x1310 : Entry := ⟨((1467,-2160,-744),(2280,1440,315),(144,-795,2592)),0,2,92⟩
/-- Rotation entry 1311 in the panel certificates modulo 181. -/
noncomputable def e181x1311 : Entry :=
  ⟨((675,-2340,-1200),(2496,180,1053),(-828,-1365,2196)),0,2,107⟩
/-- Rotation entry 1312 in the panel certificates modulo 181. -/
noncomputable def e181x1312 : Entry :=
  ⟨((-864,-795,2448),(1200,2160,1125),(2277,-1440,336)),0,2,108⟩
/-- Rotation entry 1313 in the panel certificates modulo 181. -/
noncomputable def e181x1313 : Entry :=
  ⟨((-1116,-1440,-2013),(-2475,660,900),(-12,-2205,1584)),0,2,121⟩
/-- Rotation entry 1314 in the panel certificates modulo 181. -/
noncomputable def e181x1314 : Entry :=
  ⟨((1980,-1365,-1260),(1848,1260,1539),(-189,-1980,1848)),0,2,142⟩
/-- Rotation entry 1315 in the panel certificates modulo 181. -/
noncomputable def e181x1315 : Entry := ⟨((-747,-180,2604),(-396,2685,72),(2580,360,765)),0,2,164⟩
/-- Rotation entry 1316 in the panel certificates modulo 181. -/
noncomputable def e181x1316 : Entry :=
  ⟨((-2091,-1260,-1188),(1620,-765,-2040),(612,-2280,1341)),0,2,170⟩
/-- Rotation entry 1317 in the panel certificates modulo 181. -/
noncomputable def e181x1317 : Entry :=
  ⟨((-660,-2520,-765),(2475,-324,-1068),(900,-957,2376)),0,6,72⟩
/-- Rotation entry 1318 in the panel certificates modulo 181. -/
noncomputable def e181x1318 : Entry :=
  ⟨((-1495,-1510,-1690),(-1390,2210,-745),(-1790,-455,1990)),1,0,69⟩
/-- Rotation entry 1319 in the panel certificates modulo 181. -/
noncomputable def e181x1319 : Entry :=
  ⟨((-1495,-1690,-1510),(-1390,-745,2210),(1790,-1990,455)),1,0,91⟩
/-- Rotation entry 1320 in the panel certificates modulo 181. -/
noncomputable def e181x1320 : Entry := ⟨((730,-2135,1510),(10,1570,2215),(-2615,-590,430)),1,0,142⟩
/-- Rotation entry 1321 in the panel certificates modulo 181. -/
noncomputable def e181x1321 : Entry :=
  ⟨((1705,-710,1990),(-1090,1895,1610),(-1810,-1810,905)),1,0,143⟩
/-- Rotation entry 1322 in the panel certificates modulo 181. -/
noncomputable def e181x1322 : Entry := ⟨((1705,-2090,310),(2110,1705,-110),(-110,310,2695)),1,0,161⟩
/-- Rotation entry 1323 in the panel certificates modulo 181. -/
noncomputable def e181x1323 : Entry :=
  ⟨((-1735,-1330,1610),(-1330,-910,-2185),(1610,-2185,-70)),1,0,182⟩
/-- Rotation entry 1324 in the panel certificates modulo 181. -/
noncomputable def e181x1324 : Entry := ⟨((864,-1200,2277),(2448,1125,-336),(-795,2160,1440)),0,2,21⟩
/-- Rotation entry 1325 in the panel certificates modulo 181. -/
noncomputable def e181x1325 : Entry := ⟨((228,-2700,-171),(-1629,0,-2172),(2160,285,-1620)),0,2,28⟩
/-- Rotation entry 1326 in the panel certificates modulo 181. -/
noncomputable def e181x1326 : Entry := ⟨((1116,-2475,-12),(2013,900,1584),(1440,660,-2205)),0,2,55⟩
/-- Rotation entry 1327 in the panel certificates modulo 181. -/
noncomputable def e181x1327 : Entry :=
  ⟨((-1008,960,2331),(-2520,-315,-960),(-69,-2520,1008)),0,2,94⟩
/-- Rotation entry 1328 in the panel certificates modulo 181. -/
noncomputable def e181x1328 : Entry :=
  ⟨((-957,-2520,324),(-2376,765,-1068),(900,-660,-2475)),0,2,103⟩
/-- Rotation entry 1329 in the panel certificates modulo 181. -/
noncomputable def e181x1329 : Entry :=
  ⟨((180,-1365,2340),(-2691,180,312),(-312,-2340,-1341)),0,2,141⟩
/-- Rotation entry 1330 in the panel certificates modulo 181. -/
noncomputable def e181x1330 : Entry :=
  ⟨((-490,-1015,-2470),(2606,-730,-217),(-583,-2410,1106)),1,2,6⟩
/-- Rotation entry 1331 in the panel certificates modulo 181. -/
noncomputable def e181x1331 : Entry :=
  ⟨((-730,-1390,-2215),(-2258,1495,-194),(-1319,-1790,1558)),1,2,176⟩
/-- Rotation entry 1332 in the panel certificates modulo 181. -/
noncomputable def e181x1332 : Entry := ⟨((-2040,-1620,765),(360,765,2580),(1755,-2040,360)),0,0,171⟩
/-- Rotation entry 1333 in the panel certificates modulo 181. -/
noncomputable def e181x1333 : Entry := ⟨((1490,-1015,2030),(1015,2470,490),(-2030,490,1735)),1,0,48⟩
/-- Rotation entry 1334 in the panel certificates modulo 181. -/
noncomputable def e181x1334 : Entry :=
  ⟨((1790,-535,1970),(-1930,410,1865),(-665,-2630,-110)),1,0,58⟩
/-- Rotation entry 1335 in the panel certificates modulo 181. -/
noncomputable def e181x1335 : Entry := ⟨((265,-1610,2170),(-2590,470,665),(770,2135,1490)),1,0,126⟩
/-- Rotation entry 1336 in the panel certificates modulo 181. -/
noncomputable def e181x1336 : Entry :=
  ⟨((-1390,-1790,-1495),(-745,1990,-1690),(-2210,455,1510)),3,0,21⟩
/-- Rotation entry 1337 in the panel certificates modulo 181. -/
noncomputable def e181x1337 : Entry := ⟨((-2585,710,430),(-490,-170,-2665),(-670,-2615,290)),3,0,42⟩
/-- Rotation entry 1338 in the panel certificates modulo 181. -/
noncomputable def e181x1338 : Entry :=
  ⟨((-455,-1990,-1790),(2210,745,-1390),(1510,-1690,1495)),3,0,58⟩
/-- Rotation entry 1339 in the panel certificates modulo 181. -/
noncomputable def e181x1339 : Entry := ⟨((665,-2210,1430),(2210,1270,935),(1430,-935,-2110)),3,0,77⟩
/-- Rotation entry 1340 in the panel certificates modulo 181. -/
noncomputable def e181x1340 : Entry :=
  ⟨((-1970,-535,-1790),(1865,-410,-1930),(110,-2630,665)),3,0,91⟩
/-- Rotation entry 1341 in the panel certificates modulo 181. -/
noncomputable def e181x1341 : Entry :=
  ⟨((1495,-1510,1690),(1790,-455,-1990),(-1390,-2210,-745)),3,0,94⟩
/-- Rotation entry 1342 in the panel certificates modulo 181. -/
noncomputable def e181x1342 : Entry :=
  ⟨((1015,-2410,730),(2270,535,-1390),(1090,1130,2215)),3,0,126⟩
/-- Rotation entry 1343 in the panel certificates modulo 181. -/
noncomputable def e181x1343 : Entry := ⟨((-1629,228,2160),(0,2700,-285),(2172,171,1620)),0,1,53⟩
/-- Rotation entry 1344 in the panel certificates modulo 181. -/
noncomputable def e181x1344 : Entry :=
  ⟨((336,-1827,1980),(1548,1764,1365),(2205,-960,-1260)),0,1,86⟩
/-- Rotation entry 1345 in the panel certificates modulo 181. -/
noncomputable def e181x1345 : Entry :=
  ⟨((-837,-1416,2160),(1584,1512,1605),(-2040,1755,360)),0,1,168⟩
/-- Rotation entry 1346 in the panel certificates modulo 181. -/
noncomputable def e181x1346 : Entry :=
  ⟨((1173,-1836,1620),(1836,1848,765),(1620,-765,-2040)),0,1,170⟩
/-- Rotation entry 1347 in the panel certificates modulo 181. -/
noncomputable def e181x1347 : Entry := ⟨((-1755,360,2040),(-1848,936,-1755),(936,2523,360)),0,1,175⟩
/-- Rotation entry 1348 in the panel certificates modulo 181. -/
noncomputable def e181x1348 : Entry := ⟨((285,-2160,1620),(-756,1500,2133),(2592,675,444)),0,3,14⟩
/-- Rotation entry 1349 in the panel certificates modulo 181. -/
noncomputable def e181x1349 : Entry := ⟨((-180,-2685,-360),(12,360,-2691),(-2709,180,12)),0,3,37⟩
/-- Rotation entry 1350 in the panel certificates modulo 181. -/
noncomputable def e181x1350 : Entry :=
  ⟨((2280,-765,1260),(612,-1620,-2091),(-1341,-2040,1188)),0,3,55⟩
/-- Rotation entry 1351 in the panel certificates modulo 181. -/
noncomputable def e181x1351 : Entry :=
  ⟨((-2403,-1200,-396),(96,675,-2628),(-1260,2340,555)),0,3,149⟩
/-- Rotation entry 1352 in the panel certificates modulo 181. -/
noncomputable def e181x1352 : Entry :=
  ⟨((-2040,765,1620),(1341,2280,612),(1188,-1260,2091)),0,3,174⟩
/-- Rotation entry 1353 in the panel certificates modulo 181. -/
noncomputable def e181x1353 : Entry := ⟨((-936,1755,1848),(2523,360,936),(-360,-2040,1755)),0,3,179⟩
/-- Rotation entry 1354 in the panel certificates modulo 181. -/
noncomputable def e181x1354 : Entry :=
  ⟨((-2475,-324,-1068),(660,-2520,-765),(-900,-957,2376)),0,6,77⟩
/-- Rotation entry 1355 in the panel certificates modulo 181. -/
noncomputable def e181x1355 : Entry :=
  ⟨((612,-2280,-1341),(2091,1260,-1188),(1620,-765,2040)),0,3,159⟩
/-- Rotation entry 1356 in the panel certificates modulo 181. -/
noncomputable def e181x1356 : Entry :=
  ⟨((-660,-171,2628),(-2520,828,-579),(-765,-2580,-360)),0,6,159⟩
/-- Rotation entry 1357 in the panel certificates modulo 181. -/
noncomputable def e181x1357 : Entry :=
  ⟨((-1848,-189,-1980),(1260,1980,-1365),(1539,-1848,-1260)),0,1,158⟩
/-- Rotation entry 1358 in the panel certificates modulo 181. -/
noncomputable def e181x1358 : Entry :=
  ⟨((1635,-1620,-1440),(2124,1557,660),(432,-1524,2205)),0,1,31⟩
/-- Rotation entry 1359 in the panel certificates modulo 181. -/
noncomputable def e181x1359 : Entry :=
  ⟨((1260,-1980,1365),(555,-1260,-2340),(-2340,-1365,180)),0,0,155⟩
/-- Rotation entry 1360 in the panel certificates modulo 181. -/
noncomputable def e181x1360 : Entry := ⟨((-2530,10,-985),(935,-830,-2410),(-310,-2585,770)),3,0,80⟩
/-- Rotation entry 1361 in the panel certificates modulo 181. -/
noncomputable def e181x1361 : Entry := ⟨((1810,-905,1810),(362,2534,905),(-1991,-362,1810)),1,4,0⟩
/-- Rotation entry 1362 in the panel certificates modulo 181. -/
noncomputable def e181x1362 : Entry :=
  ⟨((490,-2030,1735),(2470,1015,490),(1015,-1490,-2030)),1,0,36⟩
/-- Rotation entry 1363 in the panel certificates modulo 181. -/
noncomputable def e181x1363 : Entry :=
  ⟨((-2470,-490,-1015),(-1015,2030,1490),(-490,-1735,2030)),1,0,43⟩
/-- Rotation entry 1364 in the panel certificates modulo 181. -/
noncomputable def e181x1364 : Entry :=
  ⟨((1150,-2450,-215),(410,425,-2650),(-2425,-1090,-550)),1,0,56⟩
/-- Rotation entry 1365 in the panel certificates modulo 181. -/
noncomputable def e181x1365 : Entry := ⟨((1570,-2135,-590),(2215,1510,430),(-10,-730,2615)),1,0,60⟩
/-- Rotation entry 1366 in the panel certificates modulo 181. -/
noncomputable def e181x1366 : Entry :=
  ⟨((-2630,-665,-110),(-535,1790,1970),(410,-1930,1865)),1,0,85⟩
/-- Rotation entry 1367 in the panel certificates modulo 181. -/
noncomputable def e181x1367 : Entry :=
  ⟨((-665,-2210,-1430),(-2210,1270,-935),(1430,935,-2110)),1,0,86⟩
/-- Rotation entry 1368 in the panel certificates modulo 181. -/
noncomputable def e181x1368 : Entry := ⟨((670,-2585,490),(2615,710,170),(-290,430,2665)),1,0,116⟩
/-- Rotation entry 1369 in the panel certificates modulo 181. -/
noncomputable def e181x1369 : Entry :=
  ⟨((-730,-2410,-1015),(-2215,1130,-1090),(1390,535,-2270)),1,0,128⟩
/-- Rotation entry 1370 in the panel certificates modulo 181. -/
noncomputable def e181x1370 : Entry := ⟨((-590,-2615,430),(1570,10,2215),(-2135,730,1510)),1,0,151⟩
/-- Rotation entry 1371 in the panel certificates modulo 181. -/
noncomputable def e181x1371 : Entry := ⟨((-25,-2650,590),(-1250,535,2350),(2410,250,1225)),1,0,163⟩
/-- Rotation entry 1372 in the panel certificates modulo 181. -/
noncomputable def e181x1372 : Entry :=
  ⟨((-2110,110,-1705),(-110,2695,310),(-1705,-310,2090)),1,0,179⟩
/-- Rotation entry 1373 in the panel certificates modulo 181. -/
noncomputable def e181x1373 : Entry :=
  ⟨((-2590,775,-250),(775,2090,-1550),(-250,-1550,-2215)),3,0,36⟩
/-- Rotation entry 1374 in the panel certificates modulo 181. -/
noncomputable def e181x1374 : Entry := ⟨((-2215,-1250,950),(-950,2375,910),(1250,-410,2375)),3,0,85⟩
/-- Rotation entry 1375 in the panel certificates modulo 181. -/
noncomputable def e181x1375 : Entry := ⟨((1490,-2135,770),(2170,1610,265),(-665,470,2590)),3,0,128⟩
/-- Rotation entry 1376 in the panel certificates modulo 181. -/
noncomputable def e181x1376 : Entry :=
  ⟨((1570,-2215,10),(2135,1510,-730),(-590,-430,-2615)),3,0,154⟩
/-- Rotation entry 1377 in the panel certificates modulo 181. -/
noncomputable def e181x1377 : Entry := ⟨((-324,-2475,-1068),(957,900,-2376),(2520,-660,765)),0,3,60⟩
/-- Rotation entry 1378 in the panel certificates modulo 181. -/
noncomputable def e181x1378 : Entry :=
  ⟨((-1116,-1440,2013),(2475,-660,900),(-12,-2205,-1584)),0,3,105⟩
/-- Rotation entry 1379 in the panel certificates modulo 181. -/
noncomputable def e181x1379 : Entry :=
  ⟨((1980,-1365,1260),(189,1980,1848),(-1848,-1260,1539)),0,3,152⟩
/-- Rotation entry 1380 in the panel certificates modulo 181. -/
noncomputable def e181x1380 : Entry :=
  ⟨((756,-2133,-1500),(-2592,-444,-675),(-285,-1620,2160)),0,4,17⟩
/-- Rotation entry 1381 in the panel certificates modulo 181. -/
noncomputable def e181x1381 : Entry := ⟨((-2685,180,-360),(72,2604,765),(396,747,-2580)),0,4,48⟩
/-- Rotation entry 1382 in the panel certificates modulo 181. -/
noncomputable def e181x1382 : Entry := ⟨((-579,-2628,-360),(2520,-660,765),(-828,-171,2580)),0,4,60⟩
/-- Rotation entry 1383 in the panel certificates modulo 181. -/
noncomputable def e181x1383 : Entry :=
  ⟨((-2283,-756,1260),(-1260,2205,-960),(-756,-1392,-2205)),0,4,92⟩
/-- Rotation entry 1384 in the panel certificates modulo 181. -/
noncomputable def e181x1384 : Entry :=
  ⟨((-957,-324,-2520),(2376,-1068,-765),(-900,-2475,660)),0,4,105⟩
/-- Rotation entry 1385 in the panel certificates modulo 181. -/
noncomputable def e181x1385 : Entry :=
  ⟨((-1500,-675,2160),(-1323,2364,-180),(1836,1152,1635)),0,4,114⟩
/-- Rotation entry 1386 in the panel certificates modulo 181. -/
noncomputable def e181x1386 : Entry :=
  ⟨((1260,-1980,-1365),(1848,-189,1980),(-1539,-1848,1260)),0,4,137⟩
/-- Rotation entry 1387 in the panel certificates modulo 181. -/
noncomputable def e181x1387 : Entry :=
  ⟨((-828,-2496,-675),(2196,-1053,1200),(-1365,-180,2340)),0,4,143⟩
/-- Rotation entry 1388 in the panel certificates modulo 181. -/
noncomputable def e181x1388 : Entry :=
  ⟨((-2340,-555,-1260),(963,1116,-2280),(984,-2412,-765)),0,4,154⟩
/-- Rotation entry 1389 in the panel certificates modulo 181. -/
noncomputable def e181x1389 : Entry :=
  ⟨((-2580,-360,-765),(-171,2628,-660),(-828,579,2520)),0,4,164⟩
/-- Rotation entry 1390 in the panel certificates modulo 181. -/
noncomputable def e181x1390 : Entry :=
  ⟨((-2160,795,1440),(-1200,864,-2277),(-1125,-2448,-336)),0,6,14⟩
/-- Rotation entry 1391 in the panel certificates modulo 181. -/
noncomputable def e181x1391 : Entry := ⟨((1260,-2403,-96),(2340,1200,675),(-555,-396,2628)),0,6,131⟩
/-- Rotation entry 1392 in the panel certificates modulo 181. -/
noncomputable def e181x1392 : Entry := ⟨((0,2715,0),(0,0,2715),(2715,0,0)),0,0,0⟩
/-- Rotation entry 1393 in the panel certificates modulo 181. -/
noncomputable def e181x1393 : Entry := ⟨((0,0,2715),(0,2715,0),(2715,0,0)),0,0,0⟩
/-- Rotation entry 1394 in the panel certificates modulo 181. -/
noncomputable def e181x1394 : Entry :=
  ⟨((905,-1810,-1810),(-1810,905,-1810),(-1810,-1810,905)),1,0,0⟩
/-- Rotation entry 1395 in the panel certificates modulo 181. -/
noncomputable def e181x1395 : Entry := ⟨((1810,1810,905),(-1810,905,1810),(905,-1810,1810)),2,0,0⟩
/-- Rotation entry 1396 in the panel certificates modulo 181. -/
noncomputable def e181x1396 : Entry := ⟨((1810,905,1810),(-1810,1810,905),(905,1810,-1810)),3,0,0⟩
/-- Rotation entry 1397 in the panel certificates modulo 181. -/
noncomputable def e181x1397 : Entry :=
  ⟨((1810,905,-1810),(-905,-1810,-1810),(-1810,1810,-905)),4,0,0⟩
/-- Rotation entry 1398 in the panel certificates modulo 181. -/
noncomputable def e181x1398 : Entry :=
  ⟨((-905,-1810,-1810),(1810,905,-1810),(1810,-1810,905)),4,0,0⟩
/-- Rotation entry 1399 in the panel certificates modulo 181. -/
noncomputable def e181x1399 : Entry := ⟨((0,0,-2715),(1629,2172,0),(2172,-1629,0)),0,1,0⟩
/-- Rotation entry 1400 in the panel certificates modulo 181. -/
noncomputable def e181x1400 : Entry := ⟨((0,-2715,0),(1629,0,2172),(2172,0,-1629)),0,2,0⟩
/-- Rotation entry 1401 in the panel certificates modulo 181. -/
noncomputable def e181x1401 : Entry := ⟨((0,-2715,0),(-1629,0,2172),(-2172,0,-1629)),0,3,0⟩
/-- Rotation entry 1402 in the panel certificates modulo 181. -/
noncomputable def e181x1402 : Entry := ⟨((0,0,-2715),(-1629,2172,0),(-2172,-1629,0)),0,4,0⟩
/-- Rotation entry 1403 in the panel certificates modulo 181. -/
noncomputable def e181x1403 : Entry := ⟨((2715,0,0),(0,-2172,1629),(0,-1629,-2172)),0,5,0⟩
/-- Rotation entry 1404 in the panel certificates modulo 181. -/
noncomputable def e181x1404 : Entry := ⟨((2715,0,0),(0,1629,-2172),(0,-2172,-1629)),0,6,0⟩
/-- Rotation entry 1405 in the panel certificates modulo 181. -/
noncomputable def e181x1405 : Entry :=
  ⟨((-905,-1810,-1810),(1810,-1810,905),(1810,905,-1810)),4,0,0⟩
/-- Rotation entry 1406 in the panel certificates modulo 181. -/
noncomputable def e181x1406 : Entry :=
  ⟨((1810,-1810,905),(-905,-1810,-1810),(-1810,-905,1810)),4,0,0⟩
/-- Rotation entry 1407 in the panel certificates modulo 181. -/
noncomputable def e181x1407 : Entry := ⟨((1629,0,-2172),(2172,0,1629),(0,2715,0)),0,3,0⟩
/-- Rotation entry 1408 in the panel certificates modulo 181. -/
noncomputable def e181x1408 : Entry := ⟨((1629,-2172,0),(2172,1629,0),(0,0,2715)),0,4,0⟩
/-- Rotation entry 1409 in the panel certificates modulo 181. -/
noncomputable def e181x1409 : Entry := ⟨((2172,1629,0),(1629,-2172,0),(0,0,-2715)),0,4,0⟩
/-- Rotation entry 1410 in the panel certificates modulo 181. -/
noncomputable def e181x1410 : Entry := ⟨((2160,-1635,180),(-1605,-2160,-360),(360,180,-2685)),0,0,1⟩
/-- Rotation entry 1411 in the panel certificates modulo 181. -/
noncomputable def e181x1411 : Entry := ⟨((1605,2160,-360),(-2160,1635,180),(-360,-180,-2685)),0,0,2⟩
/-- Rotation entry 1412 in the panel certificates modulo 181. -/
noncomputable def e181x1412 : Entry :=
  ⟨((-1605,-360,-2160),(-360,2685,-180),(2160,180,-1635)),0,0,3⟩
/-- Rotation entry 1413 in the panel certificates modulo 181. -/
noncomputable def e181x1413 : Entry := ⟨((2160,-180,-1635),(1605,-360,2160),(360,2685,180)),0,0,5⟩
/-- Rotation entry 1414 in the panel certificates modulo 181. -/
noncomputable def e181x1414 : Entry := ⟨((1605,-360,-2160),(360,2685,-180),(-2160,180,-1635)),0,0,6⟩
/-- Rotation entry 1415 in the panel certificates modulo 181. -/
noncomputable def e181x1415 : Entry := ⟨((2160,1635,180),(-1605,2160,-360),(-360,180,2685)),0,0,7⟩
/-- Rotation entry 1416 in the panel certificates modulo 181. -/
noncomputable def e181x1416 : Entry := ⟨((1605,-2160,-360),(-2160,-1635,180),(360,-180,2685)),0,0,8⟩
/-- Rotation entry 1417 in the panel certificates modulo 181. -/
noncomputable def e181x1417 : Entry := ⟨((2700,-285,0),(-285,-2700,0),(0,0,-2715)),0,0,9⟩
/-- Rotation entry 1418 in the panel certificates modulo 181. -/
noncomputable def e181x1418 : Entry := ⟨((285,0,-2700),(-2700,0,-285),(0,2715,0)),0,0,11⟩
/-- Rotation entry 1419 in the panel certificates modulo 181. -/
noncomputable def e181x1419 : Entry := ⟨((0,0,-2715),(-285,2700,0),(2700,285,0)),0,0,12⟩
/-- Rotation entry 1420 in the panel certificates modulo 181. -/
noncomputable def e181x1420 : Entry :=
  ⟨((1620,1440,-1635),(-2160,795,-1440),(-285,2160,1620)),0,0,13⟩
/-- Rotation entry 1421 in the panel certificates modulo 181. -/
noncomputable def e181x1421 : Entry :=
  ⟨((1620,1440,1635),(-285,2160,-1620),(2160,-795,-1440)),0,0,14⟩
/-- Rotation entry 1422 in the panel certificates modulo 181. -/
noncomputable def e181x1422 : Entry :=
  ⟨((1620,-1635,1440),(285,-1620,-2160),(2160,1440,-795)),0,0,15⟩
/-- Rotation entry 1423 in the panel certificates modulo 181. -/
noncomputable def e181x1423 : Entry :=
  ⟨((1620,1635,1440),(-285,-1620,2160),(2160,-1440,-795)),0,0,17⟩
/-- Rotation entry 1424 in the panel certificates modulo 181. -/
noncomputable def e181x1424 : Entry :=
  ⟨((-285,-1620,-2160),(-1620,-1635,1440),(2160,-1440,795)),0,0,18⟩
/-- Rotation entry 1425 in the panel certificates modulo 181. -/
noncomputable def e181x1425 : Entry := ⟨((285,2160,-1620),(-1620,1440,1635),(2160,795,1440)),0,0,19⟩
/-- Rotation entry 1426 in the panel certificates modulo 181. -/
noncomputable def e181x1426 : Entry :=
  ⟨((-285,-2160,-1620),(-1620,1440,-1635),(2160,795,-1440)),0,0,20⟩
/-- Rotation entry 1427 in the panel certificates modulo 181. -/
noncomputable def e181x1427 : Entry :=
  ⟨((795,-2160,1440),(-1440,-1620,-1635),(2160,-285,-1620)),0,0,22⟩
/-- Rotation entry 1428 in the panel certificates modulo 181. -/
noncomputable def e181x1428 : Entry :=
  ⟨((2160,1620,-285),(-795,1440,2160),(-1440,1635,-1620)),0,0,23⟩
/-- Rotation entry 1429 in the panel certificates modulo 181. -/
noncomputable def e181x1429 : Entry :=
  ⟨((1440,-1635,-1620),(-795,1440,-2160),(2160,1620,285)),0,0,24⟩
/-- Rotation entry 1430 in the panel certificates modulo 181. -/
noncomputable def e181x1430 : Entry :=
  ⟨((795,1440,-2160),(-1440,-1635,-1620),(2160,-1620,-285)),0,0,25⟩
/-- Rotation entry 1431 in the panel certificates modulo 181. -/
noncomputable def e181x1431 : Entry :=
  ⟨((1440,1635,-1620),(795,1440,2160),(-2160,1620,-285)),0,0,26⟩
/-- Rotation entry 1432 in the panel certificates modulo 181. -/
noncomputable def e181x1432 : Entry :=
  ⟨((795,2160,-1440),(2160,285,1620),(1440,-1620,-1635)),0,0,27⟩
/-- Rotation entry 1433 in the panel certificates modulo 181. -/
noncomputable def e181x1433 : Entry := ⟨((795,2160,1440),(1440,-1620,1635),(2160,285,-1620)),0,0,28⟩
/-- Rotation entry 1434 in the panel certificates modulo 181. -/
noncomputable def e181x1434 : Entry :=
  ⟨((1635,-2160,-180),(-2160,-1605,-360),(180,360,-2685)),0,0,29⟩
/-- Rotation entry 1435 in the panel certificates modulo 181. -/
noncomputable def e181x1435 : Entry :=
  ⟨((-1620,285,-2160),(1440,2160,-795),(1635,-1620,-1440)),0,0,31⟩
/-- Rotation entry 1436 in the panel certificates modulo 181. -/
noncomputable def e181x1436 : Entry :=
  ⟨((1620,2160,-285),(-1635,1440,1620),(1440,-795,2160)),0,0,33⟩
/-- Rotation entry 1437 in the panel certificates modulo 181. -/
noncomputable def e181x1437 : Entry :=
  ⟨((1635,-1440,1620),(1620,2160,285),(1440,-795,-2160)),0,0,34⟩
/-- Rotation entry 1438 in the panel certificates modulo 181. -/
noncomputable def e181x1438 : Entry := ⟨((1635,-180,-2160),(-180,2685,-360),(2160,360,1605)),0,0,35⟩
/-- Rotation entry 1439 in the panel certificates modulo 181. -/
noncomputable def e181x1439 : Entry := ⟨((2160,360,-1605),(-180,2685,360),(1635,-180,2160)),0,0,36⟩
/-- Rotation entry 1440 in the panel certificates modulo 181. -/
noncomputable def e181x1440 : Entry :=
  ⟨((180,2685,-360),(-1635,-180,-2160),(2160,-360,-1605)),0,0,38⟩
/-- Rotation entry 1441 in the panel certificates modulo 181. -/
noncomputable def e181x1441 : Entry :=
  ⟨((1635,1440,1620),(-1620,2160,-285),(1440,795,-2160)),0,0,40⟩
/-- Rotation entry 1442 in the panel certificates modulo 181. -/
noncomputable def e181x1442 : Entry :=
  ⟨((1635,1620,-1440),(1620,285,2160),(1440,-2160,-795)),0,0,41⟩
/-- Rotation entry 1443 in the panel certificates modulo 181. -/
noncomputable def e181x1443 : Entry :=
  ⟨((1620,285,-2160),(-1440,2160,-795),(-1635,-1620,-1440)),0,0,42⟩
/-- Rotation entry 1444 in the panel certificates modulo 181. -/
noncomputable def e181x1444 : Entry := ⟨((2160,-1605,360),(-180,360,2685),(1635,2160,-180)),0,0,43⟩
/-- Rotation entry 1445 in the panel certificates modulo 181. -/
noncomputable def e181x1445 : Entry :=
  ⟨((2160,-1605,-360),(-1635,-2160,-180),(180,-360,2685)),0,0,44⟩
/-- Rotation entry 1446 in the panel certificates modulo 181. -/
noncomputable def e181x1446 : Entry :=
  ⟨((2685,-360,-180),(180,2160,-1635),(-360,-1605,-2160)),0,0,45⟩
/-- Rotation entry 1447 in the panel certificates modulo 181. -/
noncomputable def e181x1447 : Entry := ⟨((2685,-360,180),(180,2160,1635),(360,1605,-2160)),0,0,46⟩
/-- Rotation entry 1448 in the panel certificates modulo 181. -/
noncomputable def e181x1448 : Entry :=
  ⟨((2685,-180,-360),(180,-1635,2160),(-360,-2160,-1605)),0,0,47⟩
/-- Rotation entry 1449 in the panel certificates modulo 181. -/
noncomputable def e181x1449 : Entry :=
  ⟨((180,-1635,-2160),(-2685,180,-360),(360,2160,-1605)),0,0,48⟩
/-- Rotation entry 1450 in the panel certificates modulo 181. -/
noncomputable def e181x1450 : Entry := ⟨((2685,180,-360),(180,1635,2160),(360,-2160,1605)),0,0,49⟩
/-- Rotation entry 1451 in the panel certificates modulo 181. -/
noncomputable def e181x1451 : Entry :=
  ⟨((360,-2160,-1605),(-2685,-180,-360),(180,1635,-2160)),0,0,50⟩
/-- Rotation entry 1452 in the panel certificates modulo 181. -/
noncomputable def e181x1452 : Entry :=
  ⟨((180,-2160,-1635),(-2685,-360,180),(360,-1605,2160)),0,0,51⟩
/-- Rotation entry 1453 in the panel certificates modulo 181. -/
noncomputable def e181x1453 : Entry :=
  ⟨((360,-1605,-2160),(-2685,-360,-180),(180,-2160,1635)),0,0,52⟩
/-- Rotation entry 1454 in the panel certificates modulo 181. -/
noncomputable def e181x1454 : Entry := ⟨((0,-285,-2700),(-2715,0,0),(0,2700,-285)),0,0,53⟩
/-- Rotation entry 1455 in the panel certificates modulo 181. -/
noncomputable def e181x1455 : Entry := ⟨((2715,0,0),(0,-2700,-285),(0,285,-2700)),0,0,54⟩
/-- Rotation entry 1456 in the panel certificates modulo 181. -/
noncomputable def e181x1456 : Entry :=
  ⟨((-315,-2520,-960),(-2280,765,-1260),(1440,660,-2205)),0,0,55⟩
/-- Rotation entry 1457 in the panel certificates modulo 181. -/
noncomputable def e181x1457 : Entry :=
  ⟨((-960,-1260,-2205),(-315,-2280,1440),(2520,-765,-660)),0,0,56⟩
/-- Rotation entry 1458 in the panel certificates modulo 181. -/
noncomputable def e181x1458 : Entry := ⟨((2520,660,-765),(315,1440,2280),(960,-2205,1260)),0,0,57⟩
/-- Rotation entry 1459 in the panel certificates modulo 181. -/
noncomputable def e181x1459 : Entry :=
  ⟨((315,960,-2520),(-1440,2205,660),(-2280,-1260,-765)),0,0,58⟩
/-- Rotation entry 1460 in the panel certificates modulo 181. -/
noncomputable def e181x1460 : Entry := ⟨((-315,960,-2520),(1440,2205,660),(2280,-1260,-765)),0,0,59⟩
/-- Rotation entry 1461 in the panel certificates modulo 181. -/
noncomputable def e181x1461 : Entry :=
  ⟨((2520,-660,765),(-960,-2205,1260),(315,-1440,-2280)),0,0,60⟩
/-- Rotation entry 1462 in the panel certificates modulo 181. -/
noncomputable def e181x1462 : Entry :=
  ⟨((960,-1260,-2205),(315,-2280,1440),(-2520,-765,-660)),0,0,61⟩
/-- Rotation entry 1463 in the panel certificates modulo 181. -/
noncomputable def e181x1463 : Entry :=
  ⟨((315,-2520,-960),(-2280,-765,1260),(-1440,660,-2205)),0,0,62⟩
/-- Rotation entry 1464 in the panel certificates modulo 181. -/
noncomputable def e181x1464 : Entry := ⟨((2280,315,1440),(-765,2520,660),(1260,960,-2205)),0,0,63⟩
/-- Rotation entry 1465 in the panel certificates modulo 181. -/
noncomputable def e181x1465 : Entry := ⟨((2520,315,-960),(765,-2280,1260),(660,1440,2205)),0,0,64⟩
/-- Rotation entry 1466 in the panel certificates modulo 181. -/
noncomputable def e181x1466 : Entry := ⟨((765,-1260,-2280),(660,-2205,1440),(2520,960,315)),0,0,65⟩
/-- Rotation entry 1467 in the panel certificates modulo 181. -/
noncomputable def e181x1467 : Entry := ⟨((765,660,-2520),(1260,2205,960),(2280,-1440,315)),0,0,67⟩
/-- Rotation entry 1468 in the panel certificates modulo 181. -/
noncomputable def e181x1468 : Entry := ⟨((2280,-315,-1440),(1260,-960,2205),(765,2520,660)),0,0,70⟩
/-- Rotation entry 1469 in the panel certificates modulo 181. -/
noncomputable def e181x1469 : Entry :=
  ⟨((1260,2280,-765),(-2205,1440,660),(-960,-315,-2520)),0,0,71⟩
/-- Rotation entry 1470 in the panel certificates modulo 181. -/
noncomputable def e181x1470 : Entry :=
  ⟨((-660,-2520,-765),(2205,-960,1260),(1440,315,-2280)),0,0,72⟩
/-- Rotation entry 1471 in the panel certificates modulo 181. -/
noncomputable def e181x1471 : Entry := ⟨((1260,-765,-2280),(960,2520,-315),(2205,-660,1440)),0,0,74⟩
/-- Rotation entry 1472 in the panel certificates modulo 181. -/
noncomputable def e181x1472 : Entry :=
  ⟨((660,765,-2520),(-2205,-1260,-960),(1440,-2280,-315)),0,0,76⟩
/-- Rotation entry 1473 in the panel certificates modulo 181. -/
noncomputable def e181x1473 : Entry :=
  ⟨((660,-2520,-765),(-2205,-960,1260),(-1440,315,-2280)),0,0,77⟩
/-- Rotation entry 1474 in the panel certificates modulo 181. -/
noncomputable def e181x1474 : Entry := ⟨((2205,1440,660),(-960,315,2520),(-1260,2280,-765)),0,0,78⟩
/-- Rotation entry 1475 in the panel certificates modulo 181. -/
noncomputable def e181x1475 : Entry :=
  ⟨((1440,-315,-2280),(-660,2520,-765),(-2205,-960,-1260)),0,0,79⟩
/-- Rotation entry 1476 in the panel certificates modulo 181. -/
noncomputable def e181x1476 : Entry := ⟨((1260,-2280,-765),(960,-315,2520),(2205,1440,-660)),0,0,80⟩
/-- Rotation entry 1477 in the panel certificates modulo 181. -/
noncomputable def e181x1477 : Entry :=
  ⟨((2205,1260,-960),(-660,-765,-2520),(-1440,2280,-315)),0,0,82⟩
/-- Rotation entry 1478 in the panel certificates modulo 181. -/
noncomputable def e181x1478 : Entry :=
  ⟨((660,-765,-2520),(-2205,1260,-960),(-1440,-2280,315)),0,0,83⟩
/-- Rotation entry 1479 in the panel certificates modulo 181. -/
noncomputable def e181x1479 : Entry := ⟨((2205,-960,-1260),(-660,-2520,765),(1440,315,2280)),0,0,86⟩
/-- Rotation entry 1480 in the panel certificates modulo 181. -/
noncomputable def e181x1480 : Entry :=
  ⟨((2520,-315,-960),(660,-1440,2205),(-765,-2280,-1260)),0,0,87⟩
/-- Rotation entry 1481 in the panel certificates modulo 181. -/
noncomputable def e181x1481 : Entry := ⟨((765,1260,-2280),(660,2205,1440),(-2520,960,-315)),0,0,90⟩
/-- Rotation entry 1482 in the panel certificates modulo 181. -/
noncomputable def e181x1482 : Entry := ⟨((-765,1260,-2280),(-660,2205,1440),(2520,960,-315)),0,0,91⟩
/-- Rotation entry 1483 in the panel certificates modulo 181. -/
noncomputable def e181x1483 : Entry := ⟨((2280,1440,315),(-765,660,2520),(1260,-2205,960)),0,0,92⟩
/-- Rotation entry 1484 in the panel certificates modulo 181. -/
noncomputable def e181x1484 : Entry := ⟨((765,-2520,660),(1260,960,2205),(2280,315,-1440)),0,0,93⟩
/-- Rotation entry 1485 in the panel certificates modulo 181. -/
noncomputable def e181x1485 : Entry := ⟨((765,-2280,-1260),(660,1440,-2205),(2520,315,960)),0,0,94⟩
/-- Rotation entry 1486 in the panel certificates modulo 181. -/
noncomputable def e181x1486 : Entry :=
  ⟨((2520,765,-660),(-960,1260,-2205),(315,-2280,-1440)),0,0,95⟩
/-- Rotation entry 1487 in the panel certificates modulo 181. -/
noncomputable def e181x1487 : Entry :=
  ⟨((315,-960,-2520),(-2280,1260,-765),(-1440,-2205,660)),0,0,97⟩
/-- Rotation entry 1488 in the panel certificates modulo 181. -/
noncomputable def e181x1488 : Entry := ⟨((960,2205,1260),(-315,1440,-2280),(2520,-660,-765)),0,0,98⟩
/-- Rotation entry 1489 in the panel certificates modulo 181. -/
noncomputable def e181x1489 : Entry := ⟨((315,1440,-2280),(-960,2205,1260),(2520,660,765)),0,0,99⟩
/-- Rotation entry 1490 in the panel certificates modulo 181. -/
noncomputable def e181x1490 : Entry :=
  ⟨((-315,-960,-2520),(-2280,-1260,765),(1440,-2205,660)),0,0,100⟩
/-- Rotation entry 1491 in the panel certificates modulo 181. -/
noncomputable def e181x1491 : Entry :=
  ⟨((-315,-2520,960),(1440,660,2205),(2280,-765,-1260)),0,0,101⟩
/-- Rotation entry 1492 in the panel certificates modulo 181. -/
noncomputable def e181x1492 : Entry := ⟨((2520,-765,660),(315,2280,1440),(960,1260,-2205)),0,0,102⟩
/-- Rotation entry 1493 in the panel certificates modulo 181. -/
noncomputable def e181x1493 : Entry := ⟨((2475,900,660),(660,-2475,900),(900,-660,-2475)),0,0,103⟩
/-- Rotation entry 1494 in the panel certificates modulo 181. -/
noncomputable def e181x1494 : Entry := ⟨((2475,-660,900),(-660,900,2475),(900,2475,-660)),0,0,105⟩
/-- Rotation entry 1495 in the panel certificates modulo 181. -/
noncomputable def e181x1495 : Entry :=
  ⟨((2160,1200,-1125),(-675,2340,1200),(-1500,675,-2160)),0,0,107⟩
/-- Rotation entry 1496 in the panel certificates modulo 181. -/
noncomputable def e181x1496 : Entry :=
  ⟨((1200,2160,1125),(675,-1500,2160),(2340,-675,-1200)),0,0,108⟩
/-- Rotation entry 1497 in the panel certificates modulo 181. -/
noncomputable def e181x1497 : Entry :=
  ⟨((2340,1200,-675),(-1200,1125,-2160),(675,-2160,-1500)),0,0,109⟩
/-- Rotation entry 1498 in the panel certificates modulo 181. -/
noncomputable def e181x1498 : Entry :=
  ⟨((-1500,-2160,-675),(-675,1200,-2340),(2160,-1125,-1200)),0,0,110⟩
/-- Rotation entry 1499 in the panel certificates modulo 181. -/
noncomputable def e181x1499 : Entry :=
  ⟨((2160,1125,1200),(1500,-2160,-675),(675,1200,-2340)),0,0,111⟩
/-- Rotation entry 1500 in the panel certificates modulo 181. -/
noncomputable def e181x1500 : Entry :=
  ⟨((1200,1125,-2160),(675,2160,1500),(-2340,1200,-675)),0,0,112⟩
/-- Rotation entry 1501 in the panel certificates modulo 181. -/
noncomputable def e181x1501 : Entry :=
  ⟨((675,1500,-2160),(-1200,2160,1125),(2340,675,1200)),0,0,113⟩
/-- Rotation entry 1502 in the panel certificates modulo 181. -/
noncomputable def e181x1502 : Entry :=
  ⟨((-1200,675,-2340),(-2160,-1500,675),(1125,-2160,-1200)),0,0,115⟩
/-- Rotation entry 1503 in the panel certificates modulo 181. -/
noncomputable def e181x1503 : Entry :=
  ⟨((-1125,1200,-2160),(-1200,-2340,-675),(2160,-675,-1500)),0,0,116⟩
/-- Rotation entry 1504 in the panel certificates modulo 181. -/
noncomputable def e181x1504 : Entry :=
  ⟨((1200,-2340,-675),(2160,675,1500),(1125,1200,-2160)),0,0,117⟩
/-- Rotation entry 1505 in the panel certificates modulo 181. -/
noncomputable def e181x1505 : Entry :=
  ⟨((1200,675,-2340),(-2160,1500,-675),(-1125,-2160,-1200)),0,0,118⟩
/-- Rotation entry 1506 in the panel certificates modulo 181. -/
noncomputable def e181x1506 : Entry := ⟨((2475,660,900),(660,900,-2475),(900,-2475,-660)),0,0,120⟩
/-- Rotation entry 1507 in the panel certificates modulo 181. -/
noncomputable def e181x1507 : Entry := ⟨((2475,900,-660),(-660,2475,900),(900,-660,2475)),0,0,122⟩
/-- Rotation entry 1508 in the panel certificates modulo 181. -/
noncomputable def e181x1508 : Entry :=
  ⟨((1200,-2340,675),(-2160,-675,1500),(-1125,-1200,-2160)),0,0,123⟩
/-- Rotation entry 1509 in the panel certificates modulo 181. -/
noncomputable def e181x1509 : Entry :=
  ⟨((1200,-675,-2340),(1125,-2160,1200),(2160,1500,675)),0,0,125⟩
/-- Rotation entry 1510 in the panel certificates modulo 181. -/
noncomputable def e181x1510 : Entry :=
  ⟨((2160,-675,1500),(-1200,-2340,675),(-1125,1200,2160)),0,0,126⟩
/-- Rotation entry 1511 in the panel certificates modulo 181. -/
noncomputable def e181x1511 : Entry :=
  ⟨((-1500,-675,-2160),(-675,-2340,1200),(2160,-1200,-1125)),0,0,128⟩
/-- Rotation entry 1512 in the panel certificates modulo 181. -/
noncomputable def e181x1512 : Entry :=
  ⟨((2160,-1125,1200),(-675,1200,2340),(-1500,-2160,675)),0,0,132⟩
/-- Rotation entry 1513 in the panel certificates modulo 181. -/
noncomputable def e181x1513 : Entry :=
  ⟨((1500,-675,-2160),(675,-2340,1200),(-2160,-1200,-1125)),0,0,133⟩
/-- Rotation entry 1514 in the panel certificates modulo 181. -/
noncomputable def e181x1514 : Entry :=
  ⟨((2340,-675,1200),(-1200,-2160,1125),(675,-1500,-2160)),0,0,134⟩
/-- Rotation entry 1515 in the panel certificates modulo 181. -/
noncomputable def e181x1515 : Entry :=
  ⟨((-555,-2340,-1260),(1260,-1365,1980),(2340,180,-1365)),0,0,135⟩
/-- Rotation entry 1516 in the panel certificates modulo 181. -/
noncomputable def e181x1516 : Entry :=
  ⟨((2340,-1365,-180),(1260,1980,1365),(555,1260,-2340)),0,0,136⟩
/-- Rotation entry 1517 in the panel certificates modulo 181. -/
noncomputable def e181x1517 : Entry :=
  ⟨((2340,1365,180),(555,-1260,2340),(-1260,1980,1365)),0,0,137⟩
/-- Rotation entry 1518 in the panel certificates modulo 181. -/
noncomputable def e181x1518 : Entry :=
  ⟨((555,-2340,-1260),(-1260,-1365,1980),(-2340,180,-1365)),0,0,138⟩
/-- Rotation entry 1519 in the panel certificates modulo 181. -/
noncomputable def e181x1519 : Entry :=
  ⟨((1980,1260,-1365),(1260,555,2340),(-1365,2340,180)),0,0,139⟩
/-- Rotation entry 1520 in the panel certificates modulo 181. -/
noncomputable def e181x1520 : Entry :=
  ⟨((-180,-2340,-1365),(1365,-1260,1980),(2340,555,-1260)),0,0,140⟩
/-- Rotation entry 1521 in the panel certificates modulo 181. -/
noncomputable def e181x1521 : Entry :=
  ⟨((2340,1260,555),(180,-1365,2340),(1365,-1980,-1260)),0,0,141⟩
/-- Rotation entry 1522 in the panel certificates modulo 181. -/
noncomputable def e181x1522 : Entry :=
  ⟨((1365,-180,2340),(1260,2340,-555),(1980,-1365,-1260)),0,0,142⟩
/-- Rotation entry 1523 in the panel certificates modulo 181. -/
noncomputable def e181x1523 : Entry :=
  ⟨((2340,-1260,-555),(-180,-1365,2340),(-1365,-1980,-1260)),0,0,144⟩
/-- Rotation entry 1524 in the panel certificates modulo 181. -/
noncomputable def e181x1524 : Entry :=
  ⟨((180,-2340,-1365),(-1365,-1260,1980),(-2340,555,-1260)),0,0,145⟩
/-- Rotation entry 1525 in the panel certificates modulo 181. -/
noncomputable def e181x1525 : Entry :=
  ⟨((1980,-1260,1365),(1365,2340,180),(1260,-555,-2340)),0,0,146⟩
/-- Rotation entry 1526 in the panel certificates modulo 181. -/
noncomputable def e181x1526 : Entry :=
  ⟨((2340,-555,-1260),(-180,2340,-1365),(-1365,-1260,-1980)),0,0,147⟩
/-- Rotation entry 1527 in the panel certificates modulo 181. -/
noncomputable def e181x1527 : Entry :=
  ⟨((1365,2340,-180),(1260,-555,2340),(1980,-1260,-1365)),0,0,148⟩
/-- Rotation entry 1528 in the panel certificates modulo 181. -/
noncomputable def e181x1528 : Entry :=
  ⟨((1980,1365,-1260),(1365,180,2340),(1260,-2340,-555)),0,0,149⟩
/-- Rotation entry 1529 in the panel certificates modulo 181. -/
noncomputable def e181x1529 : Entry :=
  ⟨((-180,-1365,-2340),(1365,1980,-1260),(2340,-1260,555)),0,0,150⟩
/-- Rotation entry 1530 in the panel certificates modulo 181. -/
noncomputable def e181x1530 : Entry :=
  ⟨((180,-1365,-2340),(-1365,1980,-1260),(-2340,-1260,555)),0,0,151⟩
/-- Rotation entry 1531 in the panel certificates modulo 181. -/
noncomputable def e181x1531 : Entry :=
  ⟨((1260,2340,555),(1980,-1365,1260),(1365,-180,-2340)),0,0,152⟩
/-- Rotation entry 1532 in the panel certificates modulo 181. -/
noncomputable def e181x1532 : Entry :=
  ⟨((2340,555,1260),(180,2340,-1365),(1365,-1260,-1980)),0,0,154⟩
/-- Rotation entry 1533 in the panel certificates modulo 181. -/
noncomputable def e181x1533 : Entry :=
  ⟨((555,-1260,-2340),(-1260,1980,-1365),(-2340,-1365,180)),0,0,155⟩
/-- Rotation entry 1534 in the panel certificates modulo 181. -/
noncomputable def e181x1534 : Entry :=
  ⟨((2340,-180,-1365),(1260,1365,1980),(555,-2340,1260)),0,0,156⟩
/-- Rotation entry 1535 in the panel certificates modulo 181. -/
noncomputable def e181x1535 : Entry :=
  ⟨((555,2340,-1260),(2340,180,1365),(1260,-1365,-1980)),0,0,157⟩
/-- Rotation entry 1536 in the panel certificates modulo 181. -/
noncomputable def e181x1536 : Entry :=
  ⟨((-555,-1260,-2340),(1260,1980,-1365),(2340,-1365,180)),0,0,158⟩
/-- Rotation entry 1537 in the panel certificates modulo 181. -/
noncomputable def e181x1537 : Entry :=
  ⟨((1620,-765,2040),(-765,-2580,-360),(2040,-360,-1755)),0,0,159⟩
/-- Rotation entry 1538 in the panel certificates modulo 181. -/
noncomputable def e181x1538 : Entry := ⟨((765,1620,-2040),(-2580,765,-360),(360,2040,1755)),0,0,160⟩
/-- Rotation entry 1539 in the panel certificates modulo 181. -/
noncomputable def e181x1539 : Entry :=
  ⟨((2580,-360,-765),(360,-1755,2040),(-765,-2040,-1620)),0,0,161⟩
/-- Rotation entry 1540 in the panel certificates modulo 181. -/
noncomputable def e181x1540 : Entry := ⟨((2040,1755,-360),(765,-360,2580),(-1620,2040,765)),0,0,163⟩
/-- Rotation entry 1541 in the panel certificates modulo 181. -/
noncomputable def e181x1541 : Entry :=
  ⟨((2580,765,-360),(-765,1620,-2040),(-360,2040,1755)),0,0,165⟩
/-- Rotation entry 1542 in the panel certificates modulo 181. -/
noncomputable def e181x1542 : Entry :=
  ⟨((765,-2580,-360),(-1620,-765,2040),(2040,360,1755)),0,0,166⟩
/-- Rotation entry 1543 in the panel certificates modulo 181. -/
noncomputable def e181x1543 : Entry :=
  ⟨((1620,2040,-765),(-765,-360,-2580),(2040,-1755,-360)),0,0,168⟩
/-- Rotation entry 1544 in the panel certificates modulo 181. -/
noncomputable def e181x1544 : Entry :=
  ⟨((765,-360,-2580),(-1620,2040,-765),(2040,1755,360)),0,0,169⟩
/-- Rotation entry 1545 in the panel certificates modulo 181. -/
noncomputable def e181x1545 : Entry :=
  ⟨((765,2580,-360),(2040,-360,1755),(1620,-765,-2040)),0,0,170⟩
/-- Rotation entry 1546 in the panel certificates modulo 181. -/
noncomputable def e181x1546 : Entry :=
  ⟨((-360,-765,-2580),(-1755,2040,-360),(2040,1620,-765)),0,0,171⟩
/-- Rotation entry 1547 in the panel certificates modulo 181. -/
noncomputable def e181x1547 : Entry :=
  ⟨((1755,-360,2040),(360,-2580,-765),(2040,765,-1620)),0,0,172⟩
/-- Rotation entry 1548 in the panel certificates modulo 181. -/
noncomputable def e181x1548 : Entry := ⟨((1755,-2040,-360),(2040,1620,765),(360,765,-2580)),0,0,173⟩
/-- Rotation entry 1549 in the panel certificates modulo 181. -/
noncomputable def e181x1549 : Entry :=
  ⟨((2040,-765,1620),(-360,-2580,-765),(1755,360,-2040)),0,0,177⟩
/-- Rotation entry 1550 in the panel certificates modulo 181. -/
noncomputable def e181x1550 : Entry :=
  ⟨((1755,2040,-360),(360,-765,-2580),(2040,-1620,765)),0,0,178⟩
/-- Rotation entry 1551 in the panel certificates modulo 181. -/
noncomputable def e181x1551 : Entry := ⟨((360,2040,-1755),(765,1620,2040),(2580,-765,-360)),0,0,179⟩
/-- Rotation entry 1552 in the panel certificates modulo 181. -/
noncomputable def e181x1552 : Entry :=
  ⟨((2580,-360,765),(-765,-2040,1620),(-360,1755,2040)),0,0,180⟩
/-- Rotation entry 1553 in the panel certificates modulo 181. -/
noncomputable def e181x1553 : Entry :=
  ⟨((1990,-905,1610),(-1705,-1810,1090),(710,-1810,-1895)),2,0,10⟩
/-- Rotation entry 1554 in the panel certificates modulo 181. -/
noncomputable def e181x1554 : Entry :=
  ⟨((1610,470,-2135),(-2170,665,-1490),(-265,-2590,-770)),2,0,16⟩
/-- Rotation entry 1555 in the panel certificates modulo 181. -/
noncomputable def e181x1555 : Entry := ⟨((1150,2425,410),(215,-550,2650),(2450,-1090,-425)),2,0,21⟩
/-- Rotation entry 1556 in the panel certificates modulo 181. -/
noncomputable def e181x1556 : Entry := ⟨((1865,110,-1970),(-1930,665,-1790),(410,2630,535)),2,0,30⟩
/-- Rotation entry 1557 in the panel certificates modulo 181. -/
noncomputable def e181x1557 : Entry := ⟨((2590,775,-250),(775,-2090,1550),(-250,1550,2215)),2,0,37⟩
/-- Rotation entry 1558 in the panel certificates modulo 181. -/
noncomputable def e181x1558 : Entry :=
  ⟨((-410,1150,-2425),(-2650,215,550),(-425,-2450,-1090)),2,0,39⟩
/-- Rotation entry 1559 in the panel certificates modulo 181. -/
noncomputable def e181x1559 : Entry :=
  ⟨((-935,-2210,-1270),(-2110,1430,-935),(1430,665,-2210)),2,0,66⟩
/-- Rotation entry 1560 in the panel certificates modulo 181. -/
noncomputable def e181x1560 : Entry :=
  ⟨((950,-2215,-1250),(-2375,-1250,410),(-910,950,-2375)),2,0,68⟩
/-- Rotation entry 1561 in the panel certificates modulo 181. -/
noncomputable def e181x1561 : Entry := ⟨((1865,-1930,-410),(1970,1790,535),(-110,-665,2630)),2,0,69⟩
/-- Rotation entry 1562 in the panel certificates modulo 181. -/
noncomputable def e181x1562 : Entry := ⟨((2135,590,1570),(-1510,-430,2215),(730,-2615,-10)),2,0,73⟩
/-- Rotation entry 1563 in the panel certificates modulo 181. -/
noncomputable def e181x1563 : Entry := ⟨((2215,-950,1250),(-1250,-2375,410),(-950,910,2375)),2,0,75⟩
/-- Rotation entry 1564 in the panel certificates modulo 181. -/
noncomputable def e181x1564 : Entry :=
  ⟨((535,-1970,1790),(-410,-1865,-1930),(2630,110,-665)),2,0,81⟩
/-- Rotation entry 1565 in the panel certificates modulo 181. -/
noncomputable def e181x1565 : Entry := ⟨((590,1145,-2390),(1610,1790,1255),(-2105,1690,290)),2,0,88⟩
/-- Rotation entry 1566 in the panel certificates modulo 181. -/
noncomputable def e181x1566 : Entry :=
  ⟨((-455,-1790,-1990),(1510,1495,-1690),(2210,-1390,745)),2,0,96⟩
/-- Rotation entry 1567 in the panel certificates modulo 181. -/
noncomputable def e181x1567 : Entry := ⟨((1790,830,-1865),(215,2390,1270),(2030,-985,1510)),2,0,106⟩
/-- Rotation entry 1568 in the panel certificates modulo 181. -/
noncomputable def e181x1568 : Entry :=
  ⟨((730,2410,-1015),(-2215,1130,1090),(-1390,-535,-2270)),2,0,114⟩
/-- Rotation entry 1569 in the panel certificates modulo 181. -/
noncomputable def e181x1569 : Entry :=
  ⟨((1510,-2030,-985),(-1865,-1790,830),(1270,-215,2390)),2,0,119⟩
/-- Rotation entry 1570 in the panel certificates modulo 181. -/
noncomputable def e181x1570 : Entry := ⟨((1865,-1270,1510),(830,2390,985),(1790,215,-2030)),2,0,124⟩
/-- Rotation entry 1571 in the panel certificates modulo 181. -/
noncomputable def e181x1571 : Entry :=
  ⟨((2585,-490,670),(-710,-170,2615),(-430,-2665,-290)),2,0,127⟩
/-- Rotation entry 1572 in the panel certificates modulo 181. -/
noncomputable def e181x1572 : Entry :=
  ⟨((2410,1015,-730),(-535,2270,1390),(-1130,1090,-2215)),2,0,130⟩
/-- Rotation entry 1573 in the panel certificates modulo 181. -/
noncomputable def e181x1573 : Entry :=
  ⟨((-590,1225,-2350),(-2650,-250,535),(-25,-2410,-1250)),2,0,143⟩
/-- Rotation entry 1574 in the panel certificates modulo 181. -/
noncomputable def e181x1574 : Entry :=
  ⟨((2410,-770,-985),(-935,310,-2530),(-830,-2585,-10)),2,0,153⟩
/-- Rotation entry 1575 in the panel certificates modulo 181. -/
noncomputable def e181x1575 : Entry :=
  ⟨((2215,730,-1390),(1090,1015,2270),(-1130,2410,-535)),2,0,164⟩
/-- Rotation entry 1576 in the panel certificates modulo 181. -/
noncomputable def e181x1576 : Entry :=
  ⟨((-535,-2350,-1250),(-2650,590,25),(250,1225,-2410)),2,0,175⟩
/-- Rotation entry 1577 in the panel certificates modulo 181. -/
noncomputable def e181x1577 : Entry := ⟨((2650,25,590),(250,2410,-1225),(535,-1250,-2350)),2,0,176⟩
/-- Rotation entry 1578 in the panel certificates modulo 181. -/
noncomputable def e181x1578 : Entry :=
  ⟨((1330,2185,-910),(-1610,70,-2185),(1735,-1610,-1330)),2,0,181⟩
/-- Rotation entry 1579 in the panel certificates modulo 181. -/
noncomputable def e181x1579 : Entry := ⟨((1225,2410,-250),(-2350,1250,535),(-590,25,-2650)),2,0,182⟩
/-- Rotation entry 1580 in the panel certificates modulo 181. -/
noncomputable def e181x1580 : Entry :=
  ⟨((-490,1015,-2470),(-1735,-2030,-490),(2030,-1490,-1015)),3,0,4⟩
/-- Rotation entry 1581 in the panel certificates modulo 181. -/
noncomputable def e181x1581 : Entry :=
  ⟨((-1090,1810,-1705),(1895,1810,710),(1610,-905,-1990)),3,0,10⟩
/-- Rotation entry 1582 in the panel certificates modulo 181. -/
noncomputable def e181x1582 : Entry :=
  ⟨((2210,-455,-1510),(-745,1990,-1690),(-1390,-1790,-1495)),3,0,21⟩
/-- Rotation entry 1583 in the panel certificates modulo 181. -/
noncomputable def e181x1583 : Entry := ⟨((775,1550,-2090),(250,-2215,-1550),(2590,-250,775)),3,0,30⟩
/-- Rotation entry 1584 in the panel certificates modulo 181. -/
noncomputable def e181x1584 : Entry := ⟨((1865,-1970,110),(410,535,2630),(-1930,-1790,665)),3,0,37⟩
/-- Rotation entry 1585 in the panel certificates modulo 181. -/
noncomputable def e181x1585 : Entry :=
  ⟨((-470,2135,-1610),(-2590,-770,-265),(665,-1490,-2170)),3,0,39⟩
/-- Rotation entry 1586 in the panel certificates modulo 181. -/
noncomputable def e181x1586 : Entry :=
  ⟨((1610,1255,1790),(590,-2390,1145),(2105,-290,-1690)),3,0,66⟩
/-- Rotation entry 1587 in the panel certificates modulo 181. -/
noncomputable def e181x1587 : Entry := ⟨((2410,830,-935),(-770,2585,310),(985,-10,2530)),3,0,69⟩
/-- Rotation entry 1588 in the panel certificates modulo 181. -/
noncomputable def e181x1588 : Entry :=
  ⟨((1255,1610,-1790),(-290,2105,1690),(-2390,590,-1145)),3,0,73⟩
/-- Rotation entry 1589 in the panel certificates modulo 181. -/
noncomputable def e181x1589 : Entry := ⟨((310,770,-2585),(-2530,985,-10),(-935,-2410,-830)),3,0,75⟩
/-- Rotation entry 1590 in the panel certificates modulo 181. -/
noncomputable def e181x1590 : Entry :=
  ⟨((1690,-1495,1510),(-745,1390,2210),(1990,1790,-455)),3,0,81⟩
/-- Rotation entry 1591 in the panel certificates modulo 181. -/
noncomputable def e181x1591 : Entry :=
  ⟨((410,-1865,-1930),(-535,-1970,1790),(2630,-110,665)),3,0,84⟩
/-- Rotation entry 1592 in the panel certificates modulo 181. -/
noncomputable def e181x1592 : Entry := ⟨((2215,1250,-950),(-1250,410,-2375),(-950,2375,910)),3,0,85⟩
/-- Rotation entry 1593 in the panel certificates modulo 181. -/
noncomputable def e181x1593 : Entry :=
  ⟨((-935,-1270,-2210),(-2110,-935,1430),(1430,-2210,665)),3,0,88⟩
/-- Rotation entry 1594 in the panel certificates modulo 181. -/
noncomputable def e181x1594 : Entry := ⟨((-10,985,-2530),(830,2410,935),(2585,-770,-310)),3,0,96⟩
/-- Rotation entry 1595 in the panel certificates modulo 181. -/
noncomputable def e181x1595 : Entry :=
  ⟨((1510,-985,-2030),(-1865,830,-1790),(1270,2390,-215)),3,0,104⟩
/-- Rotation entry 1596 in the panel certificates modulo 181. -/
noncomputable def e181x1596 : Entry :=
  ⟨((-215,2030,-1790),(-1270,1510,1865),(2390,985,830)),3,0,114⟩
/-- Rotation entry 1597 in the panel certificates modulo 181. -/
noncomputable def e181x1597 : Entry := ⟨((1790,-1865,830),(215,1270,2390),(2030,1510,-985)),3,0,121⟩
/-- Rotation entry 1598 in the panel certificates modulo 181. -/
noncomputable def e181x1598 : Entry :=
  ⟨((265,-2170,-1610),(-2590,-665,470),(-770,1490,-2135)),3,0,124⟩
/-- Rotation entry 1599 in the panel certificates modulo 181. -/
noncomputable def e181x1599 : Entry :=
  ⟨((985,2390,-830),(-2030,215,-1790),(1510,-1270,-1865)),3,0,127⟩
/-- Rotation entry 1600 in the panel certificates modulo 181. -/
noncomputable def e181x1600 : Entry :=
  ⟨((2135,-770,1490),(-1610,-265,2170),(-470,-2590,-665)),3,0,130⟩
/-- Rotation entry 1601 in the panel certificates modulo 181. -/
noncomputable def e181x1601 : Entry :=
  ⟨((1130,1090,-2215),(-2410,1015,-730),(-535,-2270,-1390)),3,0,131⟩
/-- Rotation entry 1602 in the panel certificates modulo 181. -/
noncomputable def e181x1602 : Entry :=
  ⟨((2410,-985,-770),(-935,-2530,310),(-830,-10,-2585)),3,0,143⟩
/-- Rotation entry 1603 in the panel certificates modulo 181. -/
noncomputable def e181x1603 : Entry :=
  ⟨((1330,-1735,-1610),(910,-1330,2185),(2185,1610,70)),3,0,167⟩
/-- Rotation entry 1604 in the panel certificates modulo 181. -/
noncomputable def e181x1604 : Entry := ⟨((2650,590,25),(250,-1225,2410),(535,-2350,-1250)),3,0,174⟩
/-- Rotation entry 1605 in the panel certificates modulo 181. -/
noncomputable def e181x1605 : Entry :=
  ⟨((1610,1735,-1330),(2185,-1330,910),(-70,-1610,-2185)),3,0,175⟩
/-- Rotation entry 1606 in the panel certificates modulo 181. -/
noncomputable def e181x1606 : Entry :=
  ⟨((2215,-1390,730),(1090,2270,1015),(-1130,-535,2410)),3,0,182⟩
/-- Rotation entry 1607 in the panel certificates modulo 181. -/
noncomputable def e181x1607 : Entry := ⟨((360,-2685,-180),(-12,180,-2709),(2691,360,12)),0,3,4⟩
/-- Rotation entry 1608 in the panel certificates modulo 181. -/
noncomputable def e181x1608 : Entry :=
  ⟨((1467,-2280,144),(-2160,-1440,-795),(744,315,-2592)),0,3,16⟩
/-- Rotation entry 1609 in the panel certificates modulo 181. -/
noncomputable def e181x1609 : Entry := ⟨((1620,-285,-2160),(-2172,0,-1629),(-171,-2700,228)),0,3,32⟩
/-- Rotation entry 1610 in the panel certificates modulo 181. -/
noncomputable def e181x1610 : Entry := ⟨((984,-2340,963),(765,1260,2280),(2412,555,-1116)),0,3,68⟩
/-- Rotation entry 1611 in the panel certificates modulo 181. -/
noncomputable def e181x1611 : Entry :=
  ⟨((2205,-660,-1440),(12,2475,-1116),(-1584,-900,-2013)),0,3,84⟩
/-- Rotation entry 1612 in the panel certificates modulo 181. -/
noncomputable def e181x1612 : Entry :=
  ⟨((1524,1620,-1557),(-2205,1440,-660),(-432,-1635,-2124)),0,3,85⟩
/-- Rotation entry 1613 in the panel certificates modulo 181. -/
noncomputable def e181x1613 : Entry := ⟨((1467,2160,744),(144,795,-2592),(2280,-1440,-315)),0,3,89⟩
/-- Rotation entry 1614 in the panel certificates modulo 181. -/
noncomputable def e181x1614 : Entry := ⟨((2475,660,-900),(1068,-765,2376),(324,-2520,-957)),0,3,104⟩
/-- Rotation entry 1615 in the panel certificates modulo 181. -/
noncomputable def e181x1615 : Entry :=
  ⟨((-900,-660,-2475),(-957,2520,-324),(2376,765,-1068)),0,3,106⟩
/-- Rotation entry 1616 in the panel certificates modulo 181. -/
noncomputable def e181x1616 : Entry :=
  ⟨((900,660,-2475),(-2013,-1440,-1116),(1584,-2205,-12)),0,3,119⟩
/-- Rotation entry 1617 in the panel certificates modulo 181. -/
noncomputable def e181x1617 : Entry :=
  ⟨((2475,-660,-900),(-1068,-765,-2376),(-324,-2520,957)),0,3,121⟩
/-- Rotation entry 1618 in the panel certificates modulo 181. -/
noncomputable def e181x1618 : Entry :=
  ⟨((1500,-2160,675),(-1836,-1635,-1152),(1323,180,-2364)),0,3,129⟩
/-- Rotation entry 1619 in the panel certificates modulo 181. -/
noncomputable def e181x1619 : Entry :=
  ⟨((-444,-1620,-2133),(-2592,-285,756),(-675,2160,-1500)),0,3,131⟩
/-- Rotation entry 1620 in the panel certificates modulo 181. -/
noncomputable def e181x1620 : Entry :=
  ⟨((2196,1200,-1053),(828,675,2496),(-1365,2340,-180)),0,3,153⟩
/-- Rotation entry 1621 in the panel certificates modulo 181. -/
noncomputable def e181x1621 : Entry :=
  ⟨((1620,2040,765),(1173,-1620,1836),(1836,-765,-1848)),0,3,162⟩
/-- Rotation entry 1622 in the panel certificates modulo 181. -/
noncomputable def e181x1622 : Entry :=
  ⟨((765,-2040,-1620),(1848,-765,1836),(1836,1620,-1173)),0,3,164⟩
/-- Rotation entry 1623 in the panel certificates modulo 181. -/
noncomputable def e181x1623 : Entry :=
  ⟨((-1620,-765,-2040),(-612,-2280,1341),(2091,-1260,-1188)),0,3,167⟩
/-- Rotation entry 1624 in the panel certificates modulo 181. -/
noncomputable def e181x1624 : Entry :=
  ⟨((1755,2040,360),(-1848,1755,-936),(936,-360,-2523)),0,3,176⟩
/-- Rotation entry 1625 in the panel certificates modulo 181. -/
noncomputable def e181x1625 : Entry := ⟨((0,1629,-2172),(-2715,0,0),(0,2172,1629)),0,6,0⟩
/-- Rotation entry 1626 in the panel certificates modulo 181. -/
noncomputable def e181x1626 : Entry :=
  ⟨((285,-1620,-2160),(1620,-1635,1440),(-2160,-1440,795)),0,0,15⟩
/-- Rotation entry 1627 in the panel certificates modulo 181. -/
noncomputable def e181x1627 : Entry :=
  ⟨((-960,-2205,-1260),(-315,1440,-2280),(2520,-660,-765)),0,0,98⟩
/-- Rotation entry 1628 in the panel certificates modulo 181. -/
noncomputable def e181x1628 : Entry :=
  ⟨((-1200,1125,-2160),(-675,2160,1500),(2340,1200,-675)),0,0,109⟩
/-- Rotation entry 1629 in the panel certificates modulo 181. -/
noncomputable def e181x1629 : Entry := ⟨((-660,900,-2475),(-2475,660,900),(900,2475,660)),0,0,121⟩
/-- Rotation entry 1630 in the panel certificates modulo 181. -/
noncomputable def e181x1630 : Entry :=
  ⟨((2160,-1125,1200),(-675,1200,2340),(1500,2160,-675)),0,0,132⟩
/-- Rotation entry 1631 in the panel certificates modulo 181. -/
noncomputable def e181x1631 : Entry :=
  ⟨((360,-765,-2580),(-2040,1620,-765),(1755,2040,-360)),0,0,178⟩
/-- Rotation entry 1632 in the panel certificates modulo 181. -/
noncomputable def e181x1632 : Entry :=
  ⟨((745,1990,-1690),(-2210,-455,-1510),(-1390,1790,1495)),2,0,28⟩
/-- Rotation entry 1633 in the panel certificates modulo 181. -/
noncomputable def e181x1633 : Entry := ⟨((1970,1790,535),(1865,-1930,-410),(110,665,-2630)),2,0,69⟩
/-- Rotation entry 1634 in the panel certificates modulo 181. -/
noncomputable def e181x1634 : Entry := ⟨((2530,985,-10),(310,-770,2585),(-935,2410,830)),2,0,74⟩
/-- Rotation entry 1635 in the panel certificates modulo 181. -/
noncomputable def e181x1635 : Entry := ⟨((2375,410,-1250),(950,1250,2215),(-910,2375,-950)),2,0,94⟩
/-- Rotation entry 1636 in the panel certificates modulo 181. -/
noncomputable def e181x1636 : Entry := ⟨((2585,770,310),(-10,-985,2530),(830,-2410,-935)),2,0,101⟩
/-- Rotation entry 1637 in the panel certificates modulo 181. -/
noncomputable def e181x1637 : Entry :=
  ⟨((-265,-2170,-1610),(2590,-665,470),(770,1490,-2135)),2,0,125⟩
/-- Rotation entry 1638 in the panel certificates modulo 181. -/
noncomputable def e181x1638 : Entry := ⟨((2615,710,-170),(-670,2585,490),(290,-430,2665)),2,0,126⟩
/-- Rotation entry 1639 in the panel certificates modulo 181. -/
noncomputable def e181x1639 : Entry :=
  ⟨((2135,-1510,730),(-1570,-2215,10),(590,-430,-2615)),2,0,147⟩
/-- Rotation entry 1640 in the panel certificates modulo 181. -/
noncomputable def e181x1640 : Entry :=
  ⟨((1330,-1610,-1735),(2185,70,1610),(910,2185,-1330)),2,0,162⟩
/-- Rotation entry 1641 in the panel certificates modulo 181. -/
noncomputable def e181x1641 : Entry :=
  ⟨((-1390,-1790,-1495),(-745,1990,-1690),(2210,-455,-1510)),3,0,21⟩
/-- Rotation entry 1642 in the panel certificates modulo 181. -/
noncomputable def e181x1642 : Entry := ⟨((2450,1090,425),(-215,-550,2650),(1150,-2425,-410)),3,0,28⟩
/-- Rotation entry 1643 in the panel certificates modulo 181. -/
noncomputable def e181x1643 : Entry :=
  ⟨((-1495,1690,-1510),(1790,1990,455),(1390,-745,-2210)),3,0,68⟩
/-- Rotation entry 1644 in the panel certificates modulo 181. -/
noncomputable def e181x1644 : Entry :=
  ⟨((1250,-2375,410),(-2215,-950,1250),(-950,-910,-2375)),3,0,74⟩
/-- Rotation entry 1645 in the panel certificates modulo 181. -/
noncomputable def e181x1645 : Entry :=
  ⟨((455,-1790,-1990),(-1510,1495,-1690),(-2210,-1390,745)),3,0,101⟩
/-- Rotation entry 1646 in the panel certificates modulo 181. -/
noncomputable def e181x1646 : Entry := ⟨((2665,290,430),(-170,2615,-710),(490,-670,-2585)),3,0,110⟩
/-- Rotation entry 1647 in the panel certificates modulo 181. -/
noncomputable def e181x1647 : Entry := ⟨((2650,-250,535),(-25,2410,1250),(590,1225,-2350)),3,0,142⟩
/-- Rotation entry 1648 in the panel certificates modulo 181. -/
noncomputable def e181x1648 : Entry := ⟨((2410,1250,25),(-250,535,-2650),(1225,-2350,-590)),3,0,147⟩
/-- Rotation entry 1649 in the panel certificates modulo 181. -/
noncomputable def e181x1649 : Entry := ⟨((-660,765,-2520),(171,-2580,-828),(2628,360,-579)),0,3,73⟩
/-- Rotation entry 1650 in the panel certificates modulo 181. -/
noncomputable def e181x1650 : Entry :=
  ⟨((1260,765,-2280),(1188,2040,1341),(-2091,1620,-612)),0,3,81⟩
/-- Rotation entry 1651 in the panel certificates modulo 181. -/
noncomputable def e181x1651 : Entry := ⟨((171,2580,-828),(-660,-765,-2520),(2628,-360,-579)),0,3,82⟩
/-- Rotation entry 1652 in the panel certificates modulo 181. -/
noncomputable def e181x1652 : Entry :=
  ⟨((2124,-1635,-432),(-660,-1440,2205),(-1557,-1620,-1524)),0,3,94⟩
/-- Rotation entry 1653 in the panel certificates modulo 181. -/
noncomputable def e181x1653 : Entry :=
  ⟨((1341,-2040,-1188),(2280,765,1260),(-612,-1620,2091)),0,3,96⟩
/-- Rotation entry 1654 in the panel certificates modulo 181. -/
noncomputable def e181x1654 : Entry :=
  ⟨((1323,-180,-2364),(-1836,1635,-1152),(-1500,-2160,-675)),0,3,110⟩
/-- Rotation entry 1655 in the panel certificates modulo 181. -/
noncomputable def e181x1655 : Entry :=
  ⟨((-12,2205,-1584),(-2475,-660,-900),(1116,-1440,-2013)),0,3,120⟩
/-- Rotation entry 1656 in the panel certificates modulo 181. -/
noncomputable def e181x1656 : Entry := ⟨((2403,1260,96),(-396,555,2628),(1200,-2340,675)),0,3,123⟩
/-- Rotation entry 1657 in the panel certificates modulo 181. -/
noncomputable def e181x1657 : Entry :=
  ⟨((2448,795,-864),(336,1440,2277),(-1125,2160,-1200)),0,3,125⟩
/-- Rotation entry 1658 in the panel certificates modulo 181. -/
noncomputable def e181x1658 : Entry :=
  ⟨((675,2160,-1500),(2364,180,1323),(1152,-1635,-1836)),0,3,130⟩
/-- Rotation entry 1659 in the panel certificates modulo 181. -/
noncomputable def e181x1659 : Entry :=
  ⟨((2403,-1200,396),(-1260,-2340,555),(96,-675,-2628)),0,3,142⟩
/-- Rotation entry 1660 in the panel certificates modulo 181. -/
noncomputable def e181x1660 : Entry := ⟨((2340,-1260,555),(-984,-765,2412),(963,2280,1116)),0,3,150⟩
/-- Rotation entry 1661 in the panel certificates modulo 181. -/
noncomputable def e181x1661 : Entry :=
  ⟨((-1207,-1090,-2174),(1550,-2215,250),(1874,1130,-1607)),2,3,45⟩
/-- Rotation entry 1662 in the panel certificates modulo 181. -/
noncomputable def e181x1662 : Entry := ⟨((2522,665,754),(-950,910,2375),(329,-2470,1078)),2,3,75⟩
/-- Rotation entry 1663 in the panel certificates modulo 181. -/
noncomputable def e181x1663 : Entry := ⟨((782,2105,-1526),(-70,1610,2185),(-2599,590,-518)),2,3,174⟩
/-- Rotation entry 1664 in the panel certificates modulo 181. -/
noncomputable def e181x1664 : Entry :=
  ⟨((583,-1330,-2294),(-1706,1610,-1367),(-2030,-1735,490)),3,3,45⟩
/-- Rotation entry 1665 in the panel certificates modulo 181. -/
noncomputable def e181x1665 : Entry :=
  ⟨((1162,-250,-2441),(1015,-2410,730),(-2234,-1225,-938)),3,3,126⟩
/-- Rotation entry 1666 in the panel certificates modulo 181. -/
noncomputable def e181x1666 : Entry :=
  ⟨((1354,-775,-2222),(1622,-1550,1529),(-1705,-2090,-310)),3,3,181⟩
/-- Rotation entry 1667 in the panel certificates modulo 181. -/
noncomputable def e181x1667 : Entry := ⟨((905,-1810,1810),(-2534,-905,362),(362,-1810,-1991)),2,3,0⟩
/-- Rotation entry 1668 in the panel certificates modulo 181. -/
noncomputable def e181x1668 : Entry :=
  ⟨((2160,-285,1620),(-795,2160,1440),(-1440,-1620,1635)),0,0,21⟩
/-- Rotation entry 1669 in the panel certificates modulo 181. -/
noncomputable def e181x1669 : Entry :=
  ⟨((795,-1440,2160),(2160,1620,285),(1440,-1635,-1620)),0,0,24⟩
/-- Rotation entry 1670 in the panel certificates modulo 181. -/
noncomputable def e181x1670 : Entry :=
  ⟨((1500,-2160,-675),(2160,1125,1200),(-675,-1200,2340)),0,0,111⟩
/-- Rotation entry 1671 in the panel certificates modulo 181. -/
noncomputable def e181x1671 : Entry :=
  ⟨((2160,1500,-675),(-1200,675,-2340),(-1125,2160,1200)),0,0,115⟩
/-- Rotation entry 1672 in the panel certificates modulo 181. -/
noncomputable def e181x1672 : Entry :=
  ⟨((1200,-2160,1125),(-2340,-675,1200),(675,1500,2160)),0,0,127⟩
/-- Rotation entry 1673 in the panel certificates modulo 181. -/
noncomputable def e181x1673 : Entry :=
  ⟨((1200,1125,2160),(675,2160,-1500),(2340,-1200,-675)),0,0,130⟩
/-- Rotation entry 1674 in the panel certificates modulo 181. -/
noncomputable def e181x1674 : Entry := ⟨((360,-1755,2040),(765,2040,1620),(2580,-360,-765)),0,0,161⟩
/-- Rotation entry 1675 in the panel certificates modulo 181. -/
noncomputable def e181x1675 : Entry :=
  ⟨((1610,-2135,470),(-2170,-1490,665),(-265,-770,-2590)),3,0,19⟩
/-- Rotation entry 1676 in the panel certificates modulo 181. -/
noncomputable def e181x1676 : Entry :=
  ⟨((1510,455,-2210),(-1690,1990,-745),(1495,1790,1390)),3,0,31⟩
/-- Rotation entry 1677 in the panel certificates modulo 181. -/
noncomputable def e181x1677 : Entry :=
  ⟨((1810,-1090,1705),(1810,1895,-710),(905,-1610,-1990)),3,0,54⟩
/-- Rotation entry 1678 in the panel certificates modulo 181. -/
noncomputable def e181x1678 : Entry :=
  ⟨((1390,-745,-2210),(1790,1990,455),(-1495,1690,-1510)),3,0,68⟩
/-- Rotation entry 1679 in the panel certificates modulo 181. -/
noncomputable def e181x1679 : Entry := ⟨((1865,-410,-1930),(1970,535,1790),(-110,2630,-665)),3,0,91⟩
/-- Rotation entry 1680 in the panel certificates modulo 181. -/
noncomputable def e181x1680 : Entry :=
  ⟨((444,675,-2592),(-2133,-1500,-756),(-1620,2160,285)),0,3,39⟩
/-- Rotation entry 1681 in the panel certificates modulo 181. -/
noncomputable def e181x1681 : Entry :=
  ⟨((-675,-2340,-1200),(-828,1365,-2196),(2496,-180,-1053)),0,3,114⟩
/-- Rotation entry 1682 in the panel certificates modulo 181. -/
noncomputable def e181x1682 : Entry :=
  ⟨((-1620,-2040,-765),(1173,-1620,1836),(1836,-765,-1848)),0,3,162⟩
/-- Rotation entry 1683 in the panel certificates modulo 181. -/
noncomputable def e181x1683 : Entry :=
  ⟨((-1416,-2160,-837),(1512,-1605,1584),(1755,-360,-2040)),0,3,175⟩
/-- Rotation entry 1684 in the panel certificates modulo 181. -/
noncomputable def e181x1684 : Entry :=
  ⟨((151,-1810,-2018),(-2482,-905,626),(1090,-1810,1705)),3,3,10⟩
/-- Rotation entry 1685 in the panel certificates modulo 181. -/
noncomputable def e181x1685 : Entry :=
  ⟨((2340,-555,1260),(1365,1260,-1980),(180,-2340,-1365)),0,0,145⟩
/-- Rotation entry 1686 in the panel certificates modulo 181. -/
noncomputable def e181x1686 : Entry :=
  ⟨((1755,-360,-2040),(2040,765,1620),(-360,2580,-765)),0,0,175⟩
/-- Rotation entry 1687 in the panel certificates modulo 181. -/
noncomputable def e181x1687 : Entry := ⟨((2160,180,-1635),(-1605,-360,-2160),(360,-2685,180)),0,0,3⟩
/-- Rotation entry 1688 in the panel certificates modulo 181. -/
noncomputable def e181x1688 : Entry := ⟨((285,-2700,0),(-2700,-285,0),(0,0,2715)),0,0,12⟩
/-- Rotation entry 1689 in the panel certificates modulo 181. -/
noncomputable def e181x1689 : Entry :=
  ⟨((2160,-360,-1605),(-1635,-180,-2160),(180,2685,-360)),0,0,38⟩
/-- Rotation entry 1690 in the panel certificates modulo 181. -/
noncomputable def e181x1690 : Entry :=
  ⟨((1620,-2160,285),(-1440,-795,2160),(-1635,-1440,-1620)),0,0,40⟩
/-- Rotation entry 1691 in the panel certificates modulo 181. -/
noncomputable def e181x1691 : Entry := ⟨((0,-2700,-285),(-2715,0,0),(0,-285,2700)),0,0,54⟩
/-- Rotation entry 1692 in the panel certificates modulo 181. -/
noncomputable def e181x1692 : Entry := ⟨((315,-2280,1440),(-960,1260,2205),(2520,765,660)),0,0,61⟩
/-- Rotation entry 1693 in the panel certificates modulo 181. -/
noncomputable def e181x1693 : Entry :=
  ⟨((-660,-2205,1440),(-765,-1260,-2280),(2520,-960,-315)),0,0,68⟩
/-- Rotation entry 1694 in the panel certificates modulo 181. -/
noncomputable def e181x1694 : Entry :=
  ⟨((-1440,-2280,-315),(660,-765,2520),(2205,-1260,-960)),0,0,73⟩
/-- Rotation entry 1695 in the panel certificates modulo 181. -/
noncomputable def e181x1695 : Entry := ⟨((2280,-1440,-315),(1260,2205,-960),(765,660,2520)),0,0,89⟩
/-- Rotation entry 1696 in the panel certificates modulo 181. -/
noncomputable def e181x1696 : Entry :=
  ⟨((1200,-2160,1125),(675,1500,2160),(-2340,-675,1200)),0,0,127⟩
/-- Rotation entry 1697 in the panel certificates modulo 181. -/
noncomputable def e181x1697 : Entry :=
  ⟨((675,-2160,1500),(-1200,1125,2160),(2340,1200,675)),0,0,131⟩
/-- Rotation entry 1698 in the panel certificates modulo 181. -/
noncomputable def e181x1698 : Entry :=
  ⟨((1500,-675,-2160),(2160,1200,1125),(-675,2340,-1200)),0,0,133⟩
/-- Rotation entry 1699 in the panel certificates modulo 181. -/
noncomputable def e181x1699 : Entry :=
  ⟨((1980,-1365,1260),(1260,2340,555),(-1365,180,2340)),0,0,152⟩
/-- Rotation entry 1700 in the panel certificates modulo 181. -/
noncomputable def e181x1700 : Entry :=
  ⟨((765,1620,-2040),(-2580,765,-360),(-360,-2040,-1755)),0,0,160⟩
/-- Rotation entry 1701 in the panel certificates modulo 181. -/
noncomputable def e181x1701 : Entry :=
  ⟨((2040,1755,-360),(765,-360,2580),(1620,-2040,-765)),0,0,163⟩
/-- Rotation entry 1702 in the panel certificates modulo 181. -/
noncomputable def e181x1702 : Entry :=
  ⟨((765,-2040,1620),(-2580,-360,765),(-360,-1755,-2040)),0,0,181⟩
/-- Rotation entry 1703 in the panel certificates modulo 181. -/
noncomputable def e181x1703 : Entry := ⟨((1090,-1810,1705),(-1610,905,1990),(1895,1810,710)),3,0,10⟩
/-- Rotation entry 1704 in the panel certificates modulo 181. -/
noncomputable def e181x1704 : Entry := ⟨((490,-2665,-170),(-2585,-430,-710),(670,290,-2615)),3,0,33⟩
/-- Rotation entry 1705 in the panel certificates modulo 181. -/
noncomputable def e181x1705 : Entry :=
  ⟨((535,1790,-1970),(-410,-1930,-1865),(2630,-665,110)),3,0,78⟩
/-- Rotation entry 1706 in the panel certificates modulo 181. -/
noncomputable def e181x1706 : Entry := ⟨((2585,-830,-10),(310,935,2530),(770,2410,-985)),3,0,137⟩
/-- Rotation entry 1707 in the panel certificates modulo 181. -/
noncomputable def e181x1707 : Entry :=
  ⟨((-960,-315,-2520),(-2331,-960,1008),(1008,-2520,-69)),0,3,71⟩
/-- Rotation entry 1708 in the panel certificates modulo 181. -/
noncomputable def e181x1708 : Entry :=
  ⟨((1125,-2160,1200),(336,1440,2277),(-2448,-795,864)),0,3,125⟩
/-- Rotation entry 1709 in the panel certificates modulo 181. -/
noncomputable def e181x1709 : Entry :=
  ⟨((-1605,-2160,-360),(-360,-180,2685),(2160,-1635,180)),0,0,1⟩
/-- Rotation entry 1710 in the panel certificates modulo 181. -/
noncomputable def e181x1710 : Entry := ⟨((2160,-1635,-180),(1605,2160,-360),(360,180,2685)),0,0,2⟩
/-- Rotation entry 1711 in the panel certificates modulo 181. -/
noncomputable def e181x1711 : Entry := ⟨((2160,180,1635),(-1605,-360,2160),(-360,2685,180)),0,0,4⟩
/-- Rotation entry 1712 in the panel certificates modulo 181. -/
noncomputable def e181x1712 : Entry := ⟨((1605,-360,2160),(-2160,180,1635),(-360,-2685,-180)),0,0,5⟩
/-- Rotation entry 1713 in the panel certificates modulo 181. -/
noncomputable def e181x1713 : Entry := ⟨((0,-2715,0),(285,0,2700),(-2700,0,285)),0,0,10⟩
/-- Rotation entry 1714 in the panel certificates modulo 181. -/
noncomputable def e181x1714 : Entry := ⟨((0,-2715,0),(-285,0,2700),(2700,0,285)),0,0,11⟩
/-- Rotation entry 1715 in the panel certificates modulo 181. -/
noncomputable def e181x1715 : Entry :=
  ⟨((1620,1440,-1635),(285,-2160,-1620),(2160,-795,1440)),0,0,13⟩
/-- Rotation entry 1716 in the panel certificates modulo 181. -/
noncomputable def e181x1716 : Entry :=
  ⟨((1620,-1635,1440),(-2160,-1440,795),(-285,1620,2160)),0,0,15⟩
/-- Rotation entry 1717 in the panel certificates modulo 181. -/
noncomputable def e181x1717 : Entry := ⟨((285,-1620,2160),(-1620,1635,1440),(2160,1440,795)),0,0,16⟩
/-- Rotation entry 1718 in the panel certificates modulo 181. -/
noncomputable def e181x1718 : Entry := ⟨((795,1440,2160),(1440,1635,-1620),(2160,-1620,285)),0,0,26⟩
/-- Rotation entry 1719 in the panel certificates modulo 181. -/
noncomputable def e181x1719 : Entry := ⟨((2160,285,1620),(795,2160,-1440),(-1440,1620,1635)),0,0,27⟩
/-- Rotation entry 1720 in the panel certificates modulo 181. -/
noncomputable def e181x1720 : Entry :=
  ⟨((1440,-1620,1635),(795,2160,1440),(-2160,-285,1620)),0,0,28⟩
/-- Rotation entry 1721 in the panel certificates modulo 181. -/
noncomputable def e181x1721 : Entry :=
  ⟨((1620,-285,2160),(-1635,1620,1440),(1440,2160,-795)),0,0,31⟩
/-- Rotation entry 1722 in the panel certificates modulo 181. -/
noncomputable def e181x1722 : Entry :=
  ⟨((-1620,-2160,285),(1440,-795,2160),(1635,-1440,-1620)),0,0,33⟩
/-- Rotation entry 1723 in the panel certificates modulo 181. -/
noncomputable def e181x1723 : Entry :=
  ⟨((1635,1620,1440),(-1620,-285,2160),(1440,-2160,795)),0,0,42⟩
/-- Rotation entry 1724 in the panel certificates modulo 181. -/
noncomputable def e181x1724 : Entry := ⟨((2715,0,0),(0,-285,-2700),(0,-2700,285)),0,0,53⟩
/-- Rotation entry 1725 in the panel certificates modulo 181. -/
noncomputable def e181x1725 : Entry := ⟨((960,1260,2205),(-315,-2280,1440),(2520,-765,-660)),0,0,56⟩
/-- Rotation entry 1726 in the panel certificates modulo 181. -/
noncomputable def e181x1726 : Entry := ⟨((960,-2205,1260),(-2520,-660,765),(315,1440,2280)),0,0,57⟩
/-- Rotation entry 1727 in the panel certificates modulo 181. -/
noncomputable def e181x1727 : Entry := ⟨((765,-2280,1260),(660,1440,2205),(-2520,-315,960)),0,0,64⟩
/-- Rotation entry 1728 in the panel certificates modulo 181. -/
noncomputable def e181x1728 : Entry :=
  ⟨((-765,-2280,1260),(-2520,315,-960),(660,-1440,-2205)),0,0,69⟩
/-- Rotation entry 1729 in the panel certificates modulo 181. -/
noncomputable def e181x1729 : Entry :=
  ⟨((2205,-960,1260),(-660,-2520,-765),(-1440,-315,2280)),0,0,72⟩
/-- Rotation entry 1730 in the panel certificates modulo 181. -/
noncomputable def e181x1730 : Entry := ⟨((2205,-1260,-960),(-660,765,-2520),(1440,2280,315)),0,0,73⟩
/-- Rotation entry 1731 in the panel certificates modulo 181. -/
noncomputable def e181x1731 : Entry := ⟨((2205,660,1440),(-1260,-765,2280),(-960,2520,315)),0,0,81⟩
/-- Rotation entry 1732 in the panel certificates modulo 181. -/
noncomputable def e181x1732 : Entry :=
  ⟨((-660,-765,-2520),(2205,1260,-960),(1440,-2280,315)),0,0,82⟩
/-- Rotation entry 1733 in the panel certificates modulo 181. -/
noncomputable def e181x1733 : Entry :=
  ⟨((1260,-765,2280),(-2205,660,1440),(-960,-2520,-315)),0,0,84⟩
/-- Rotation entry 1734 in the panel certificates modulo 181. -/
noncomputable def e181x1734 : Entry := ⟨((2520,-960,315),(765,1260,-2280),(660,2205,1440)),0,0,90⟩
/-- Rotation entry 1735 in the panel certificates modulo 181. -/
noncomputable def e181x1735 : Entry :=
  ⟨((315,-2520,960),(-1440,660,2205),(-2280,-765,-1260)),0,0,96⟩
/-- Rotation entry 1736 in the panel certificates modulo 181. -/
noncomputable def e181x1736 : Entry :=
  ⟨((960,-2205,-1260),(315,1440,-2280),(-2520,-660,-765)),0,0,99⟩
/-- Rotation entry 1737 in the panel certificates modulo 181. -/
noncomputable def e181x1737 : Entry :=
  ⟨((1500,-2160,-675),(675,1200,-2340),(-2160,-1125,-1200)),0,0,111⟩
/-- Rotation entry 1738 in the panel certificates modulo 181. -/
noncomputable def e181x1738 : Entry :=
  ⟨((1200,-2340,-675),(1125,1200,-2160),(2160,675,1500)),0,0,117⟩
/-- Rotation entry 1739 in the panel certificates modulo 181. -/
noncomputable def e181x1739 : Entry :=
  ⟨((-1125,-2160,1200),(-1200,-675,-2340),(2160,-1500,-675)),0,0,124⟩
/-- Rotation entry 1740 in the panel certificates modulo 181. -/
noncomputable def e181x1740 : Entry :=
  ⟨((1200,-675,-2340),(2160,1500,675),(1125,-2160,1200)),0,0,125⟩
/-- Rotation entry 1741 in the panel certificates modulo 181. -/
noncomputable def e181x1741 : Entry :=
  ⟨((555,-1260,2340),(2340,1365,180),(1260,-1980,-1365)),0,0,137⟩
/-- Rotation entry 1742 in the panel certificates modulo 181. -/
noncomputable def e181x1742 : Entry :=
  ⟨((1260,555,2340),(1980,1260,-1365),(1365,-2340,-180)),0,0,139⟩
/-- Rotation entry 1743 in the panel certificates modulo 181. -/
noncomputable def e181x1743 : Entry :=
  ⟨((2340,180,1365),(555,2340,-1260),(-1260,1365,1980)),0,0,157⟩
/-- Rotation entry 1744 in the panel certificates modulo 181. -/
noncomputable def e181x1744 : Entry :=
  ⟨((765,-360,2580),(2040,1755,-360),(1620,-2040,-765)),0,0,163⟩
/-- Rotation entry 1745 in the panel certificates modulo 181. -/
noncomputable def e181x1745 : Entry := ⟨((2040,-1755,-360),(1620,2040,-765),(765,360,2580)),0,0,168⟩
/-- Rotation entry 1746 in the panel certificates modulo 181. -/
noncomputable def e181x1746 : Entry :=
  ⟨((2040,-360,1755),(765,2580,-360),(1620,-765,-2040)),0,0,170⟩
/-- Rotation entry 1747 in the panel certificates modulo 181. -/
noncomputable def e181x1747 : Entry :=
  ⟨((2040,1620,-765),(-360,-765,-2580),(1755,-2040,360)),0,0,171⟩
/-- Rotation entry 1748 in the panel certificates modulo 181. -/
noncomputable def e181x1748 : Entry :=
  ⟨((2580,-765,-360),(360,2040,-1755),(-765,-1620,-2040)),0,0,179⟩
/-- Rotation entry 1749 in the panel certificates modulo 181. -/
noncomputable def e181x1749 : Entry := ⟨((765,-2040,1620),(-2580,-360,765),(360,1755,2040)),0,0,181⟩
/-- Rotation entry 1750 in the panel certificates modulo 181. -/
noncomputable def e181x1750 : Entry :=
  ⟨((-490,-2470,1015),(-1735,-490,-2030),(2030,-1015,-1490)),2,0,7⟩
/-- Rotation entry 1751 in the panel certificates modulo 181. -/
noncomputable def e181x1751 : Entry :=
  ⟨((-1090,-1705,1810),(1895,710,1810),(1610,-1990,-905)),2,0,9⟩
/-- Rotation entry 1752 in the panel certificates modulo 181. -/
noncomputable def e181x1752 : Entry :=
  ⟨((-1390,-1495,-1790),(-745,-1690,1990),(2210,-1510,-455)),2,0,23⟩
/-- Rotation entry 1753 in the panel certificates modulo 181. -/
noncomputable def e181x1753 : Entry :=
  ⟨((-470,-1610,2135),(-2590,-265,-770),(665,-2170,-1490)),2,0,32⟩
/-- Rotation entry 1754 in the panel certificates modulo 181. -/
noncomputable def e181x1754 : Entry := ⟨((775,-2090,1550),(250,-1550,-2215),(2590,775,-250)),2,0,37⟩
/-- Rotation entry 1755 in the panel certificates modulo 181. -/
noncomputable def e181x1755 : Entry := ⟨((-10,-2530,985),(830,935,2410),(2585,-310,-770)),2,0,58⟩
/-- Rotation entry 1756 in the panel certificates modulo 181. -/
noncomputable def e181x1756 : Entry :=
  ⟨((410,-1930,-1865),(-535,1790,-1970),(2630,665,-110)),2,0,71⟩
/-- Rotation entry 1757 in the panel certificates modulo 181. -/
noncomputable def e181x1757 : Entry :=
  ⟨((1990,-455,1790),(-745,2210,1390),(1690,1510,-1495)),2,0,78⟩
/-- Rotation entry 1758 in the panel certificates modulo 181. -/
noncomputable def e181x1758 : Entry := ⟨((310,-2585,770),(-2530,-10,985),(-935,-830,-2410)),2,0,85⟩
/-- Rotation entry 1759 in the panel certificates modulo 181. -/
noncomputable def e181x1759 : Entry :=
  ⟨((1255,-1790,1610),(-290,1690,2105),(-2390,-1145,590)),2,0,86⟩
/-- Rotation entry 1760 in the panel certificates modulo 181. -/
noncomputable def e181x1760 : Entry :=
  ⟨((590,1145,-2390),(1610,1790,1255),(2105,-1690,-290)),2,0,88⟩
/-- Rotation entry 1761 in the panel certificates modulo 181. -/
noncomputable def e181x1761 : Entry := ⟨((2410,-935,830),(-770,310,2585),(985,2530,-10)),2,0,91⟩
/-- Rotation entry 1762 in the panel certificates modulo 181. -/
noncomputable def e181x1762 : Entry :=
  ⟨((2030,-985,1510),(1790,830,-1865),(-215,-2390,-1270)),2,0,106⟩
/-- Rotation entry 1763 in the panel certificates modulo 181. -/
noncomputable def e181x1763 : Entry :=
  ⟨((2135,1490,-770),(-1610,2170,-265),(-470,-665,-2590)),2,0,108⟩
/-- Rotation entry 1764 in the panel certificates modulo 181. -/
noncomputable def e181x1764 : Entry :=
  ⟨((985,-830,2390),(-2030,-1790,215),(1510,-1865,-1270)),2,0,112⟩
/-- Rotation entry 1765 in the panel certificates modulo 181. -/
noncomputable def e181x1765 : Entry :=
  ⟨((1130,-2215,1090),(-2410,-730,1015),(-535,-1390,-2270)),2,0,113⟩
/-- Rotation entry 1766 in the panel certificates modulo 181. -/
noncomputable def e181x1766 : Entry :=
  ⟨((265,-1610,-2170),(-2590,470,-665),(-770,-2135,1490)),2,0,116⟩
/-- Rotation entry 1767 in the panel certificates modulo 181. -/
noncomputable def e181x1767 : Entry :=
  ⟨((-215,-1790,2030),(-1270,1865,1510),(2390,830,985)),2,0,129⟩
/-- Rotation entry 1768 in the panel certificates modulo 181. -/
noncomputable def e181x1768 : Entry :=
  ⟨((1330,-1610,-1735),(910,2185,-1330),(2185,70,1610)),2,0,162⟩
/-- Rotation entry 1769 in the panel certificates modulo 181. -/
noncomputable def e181x1769 : Entry :=
  ⟨((1610,-1330,1735),(2185,910,-1330),(-70,-2185,-1610)),2,0,173⟩
/-- Rotation entry 1770 in the panel certificates modulo 181. -/
noncomputable def e181x1770 : Entry :=
  ⟨((1990,1610,-905),(-1705,1090,-1810),(710,-1895,-1810)),3,0,9⟩
/-- Rotation entry 1771 in the panel certificates modulo 181. -/
noncomputable def e181x1771 : Entry := ⟨((1150,410,2425),(215,2650,-550),(2450,-425,-1090)),3,0,23⟩
/-- Rotation entry 1772 in the panel certificates modulo 181. -/
noncomputable def e181x1772 : Entry :=
  ⟨((250,-2215,-1550),(775,1550,-2090),(-2590,250,-775)),3,0,30⟩
/-- Rotation entry 1773 in the panel certificates modulo 181. -/
noncomputable def e181x1773 : Entry :=
  ⟨((-410,-2425,1150),(-2650,550,215),(-425,-1090,-2450)),3,0,32⟩
/-- Rotation entry 1774 in the panel certificates modulo 181. -/
noncomputable def e181x1774 : Entry :=
  ⟨((-455,-1990,-1790),(1510,-1690,1495),(2210,745,-1390)),3,0,58⟩
/-- Rotation entry 1775 in the panel certificates modulo 181. -/
noncomputable def e181x1775 : Entry := ⟨((2135,1570,590),(-1510,2215,-430),(730,-10,-2615)),3,0,86⟩
/-- Rotation entry 1776 in the panel certificates modulo 181. -/
noncomputable def e181x1776 : Entry :=
  ⟨((950,-1250,-2215),(-2375,410,-1250),(-910,-2375,950)),3,0,87⟩
/-- Rotation entry 1777 in the panel certificates modulo 181. -/
noncomputable def e181x1777 : Entry :=
  ⟨((2410,-730,1015),(-535,1390,2270),(-1130,-2215,1090)),3,0,108⟩
/-- Rotation entry 1778 in the panel certificates modulo 181. -/
noncomputable def e181x1778 : Entry :=
  ⟨((2585,670,-490),(-710,2615,-170),(-430,-290,-2665)),3,0,112⟩
/-- Rotation entry 1779 in the panel certificates modulo 181. -/
noncomputable def e181x1779 : Entry := ⟨((1865,1510,-1270),(830,985,2390),(1790,-2030,215)),3,0,116⟩
/-- Rotation entry 1780 in the panel certificates modulo 181. -/
noncomputable def e181x1780 : Entry :=
  ⟨((730,-1015,2410),(-2215,1090,1130),(-1390,-2270,-535)),3,0,129⟩
/-- Rotation entry 1781 in the panel certificates modulo 181. -/
noncomputable def e181x1781 : Entry :=
  ⟨((-590,-2350,1225),(-2650,535,-250),(-25,-1250,-2410)),3,0,153⟩
/-- Rotation entry 1782 in the panel certificates modulo 181. -/
noncomputable def e181x1782 : Entry :=
  ⟨((1330,-910,2185),(-1610,-2185,70),(1735,-1330,-1610)),3,0,160⟩
/-- Rotation entry 1783 in the panel certificates modulo 181. -/
noncomputable def e181x1783 : Entry := ⟨((1225,-250,2410),(-2350,535,1250),(-590,-2650,25)),3,0,164⟩
/-- Rotation entry 1784 in the panel certificates modulo 181. -/
noncomputable def e181x1784 : Entry :=
  ⟨((-535,-1250,-2350),(-2650,25,590),(250,-2410,1225)),3,0,173⟩
/-- Rotation entry 1785 in the panel certificates modulo 181. -/
noncomputable def e181x1785 : Entry := ⟨((360,-180,-2685),(-12,-2709,180),(2691,12,360)),0,4,7⟩
/-- Rotation entry 1786 in the panel certificates modulo 181. -/
noncomputable def e181x1786 : Entry :=
  ⟨((1467,144,-2280),(-2160,-795,-1440),(744,-2592,315)),0,4,19⟩
/-- Rotation entry 1787 in the panel certificates modulo 181. -/
noncomputable def e181x1787 : Entry := ⟨((1620,-2160,-285),(-2172,-1629,0),(-171,228,-2700)),0,4,39⟩
/-- Rotation entry 1788 in the panel certificates modulo 181. -/
noncomputable def e181x1788 : Entry := ⟨((1467,744,2160),(144,-2592,795),(2280,-315,-1440)),0,4,70⟩
/-- Rotation entry 1789 in the panel certificates modulo 181. -/
noncomputable def e181x1789 : Entry :=
  ⟨((2205,-1440,-660),(12,-1116,2475),(-1584,-2013,-900)),0,4,71⟩
/-- Rotation entry 1790 in the panel certificates modulo 181. -/
noncomputable def e181x1790 : Entry :=
  ⟨((1524,-1557,1620),(-2205,-660,1440),(-432,-2124,-1635)),0,4,75⟩
/-- Rotation entry 1791 in the panel certificates modulo 181. -/
noncomputable def e181x1791 : Entry := ⟨((984,963,-2340),(765,2280,1260),(2412,-1116,555)),0,4,87⟩
/-- Rotation entry 1792 in the panel certificates modulo 181. -/
noncomputable def e181x1792 : Entry :=
  ⟨((900,-2475,660),(-2013,-1116,-1440),(1584,-12,-2205)),0,4,104⟩
/-- Rotation entry 1793 in the panel certificates modulo 181. -/
noncomputable def e181x1793 : Entry :=
  ⟨((2475,-900,-660),(-1068,-2376,-765),(-324,957,-2520)),0,4,106⟩
/-- Rotation entry 1794 in the panel certificates modulo 181. -/
noncomputable def e181x1794 : Entry :=
  ⟨((-444,-2133,-1620),(-2592,756,-285),(-675,-1500,2160)),0,4,113⟩
/-- Rotation entry 1795 in the panel certificates modulo 181. -/
noncomputable def e181x1795 : Entry :=
  ⟨((1500,675,-2160),(-1836,-1152,-1635),(1323,-2364,180)),0,4,114⟩
/-- Rotation entry 1796 in the panel certificates modulo 181. -/
noncomputable def e181x1796 : Entry := ⟨((2475,-900,660),(1068,2376,-765),(324,-957,-2520)),0,4,119⟩
/-- Rotation entry 1797 in the panel certificates modulo 181. -/
noncomputable def e181x1797 : Entry :=
  ⟨((-900,-2475,-660),(-957,-324,2520),(2376,-1068,765)),0,4,121⟩
/-- Rotation entry 1798 in the panel certificates modulo 181. -/
noncomputable def e181x1798 : Entry :=
  ⟨((2196,-1053,1200),(828,2496,675),(-1365,-180,2340)),0,4,143⟩
/-- Rotation entry 1799 in the panel certificates modulo 181. -/
noncomputable def e181x1799 : Entry :=
  ⟨((-1620,-2040,-765),(-612,1341,-2280),(2091,-1188,-1260)),0,4,162⟩
/-- Rotation entry 1800 in the panel certificates modulo 181. -/
noncomputable def e181x1800 : Entry :=
  ⟨((1620,765,2040),(1173,1836,-1620),(1836,-1848,-765)),0,4,167⟩
/-- Rotation entry 1801 in the panel certificates modulo 181. -/
noncomputable def e181x1801 : Entry :=
  ⟨((1755,360,2040),(-1848,-936,1755),(936,-2523,-360)),0,4,174⟩
/-- Rotation entry 1802 in the panel certificates modulo 181. -/
noncomputable def e181x1802 : Entry :=
  ⟨((765,-1620,-2040),(-1836,1173,-1620),(-1848,-1836,765)),0,4,182⟩
/-- Rotation entry 1803 in the panel certificates modulo 181. -/
noncomputable def e181x1803 : Entry := ⟨((905,1810,-1810),(-2534,362,-905),(362,-1991,-1810)),3,4,0⟩
/-- Rotation entry 1804 in the panel certificates modulo 181. -/
noncomputable def e181x1804 : Entry := ⟨((2700,0,-285),(-285,0,-2700),(0,-2715,0)),0,0,10⟩
/-- Rotation entry 1805 in the panel certificates modulo 181. -/
noncomputable def e181x1805 : Entry :=
  ⟨((1200,1125,-2160),(-2340,1200,-675),(675,2160,1500)),0,0,112⟩
/-- Rotation entry 1806 in the panel certificates modulo 181. -/
noncomputable def e181x1806 : Entry := ⟨((2450,425,1090),(-215,2650,-550),(1150,-410,-2425)),2,0,26⟩
/-- Rotation entry 1807 in the panel certificates modulo 181. -/
noncomputable def e181x1807 : Entry :=
  ⟨((1510,-2210,455),(-1690,-745,1990),(1495,1390,1790)),2,0,33⟩
/-- Rotation entry 1808 in the panel certificates modulo 181. -/
noncomputable def e181x1808 : Entry := ⟨((775,-2090,1550),(2590,775,-250),(250,-1550,-2215)),2,0,37⟩
/-- Rotation entry 1809 in the panel certificates modulo 181. -/
noncomputable def e181x1809 : Entry :=
  ⟨((1810,1705,-1090),(1810,-710,1895),(905,-1990,-1610)),2,0,53⟩
/-- Rotation entry 1810 in the panel certificates modulo 181. -/
noncomputable def e181x1810 : Entry :=
  ⟨((1865,-1930,-410),(110,665,-2630),(-1970,-1790,-535)),2,0,69⟩
/-- Rotation entry 1811 in the panel certificates modulo 181. -/
noncomputable def e181x1811 : Entry :=
  ⟨((1390,-2210,-745),(1790,455,1990),(-1495,-1510,1690)),2,0,87⟩
/-- Rotation entry 1812 in the panel certificates modulo 181. -/
noncomputable def e181x1812 : Entry :=
  ⟨((1620,-285,-2160),(-2133,-756,-1500),(-444,2592,-675)),0,4,32⟩
/-- Rotation entry 1813 in the panel certificates modulo 181. -/
noncomputable def e181x1813 : Entry :=
  ⟨((2448,-864,795),(336,2277,1440),(-1125,-1200,2160)),0,4,117⟩
/-- Rotation entry 1814 in the panel certificates modulo 181. -/
noncomputable def e181x1814 : Entry :=
  ⟨((-675,-1200,-2340),(-828,-2196,1365),(2496,-1053,-180)),0,4,129⟩
/-- Rotation entry 1815 in the panel certificates modulo 181. -/
noncomputable def e181x1815 : Entry :=
  ⟨((-1620,-765,-2040),(1173,1836,-1620),(1836,-1848,-765)),0,4,167⟩
/-- Rotation entry 1816 in the panel certificates modulo 181. -/
noncomputable def e181x1816 : Entry :=
  ⟨((-1416,-837,-2160),(1512,1584,-1605),(1755,-2040,-360)),0,4,173⟩
/-- Rotation entry 1817 in the panel certificates modulo 181. -/
noncomputable def e181x1817 : Entry :=
  ⟨((151,-2018,-1810),(-2482,626,-905),(1090,1705,-1810)),2,4,9⟩
/-- Rotation entry 1818 in the panel certificates modulo 181. -/
noncomputable def e181x1818 : Entry :=
  ⟨((-1440,-315,-2280),(660,2520,-765),(2205,-960,-1260)),0,0,86⟩
/-- Rotation entry 1819 in the panel certificates modulo 181. -/
noncomputable def e181x1819 : Entry :=
  ⟨((-660,1440,-2205),(-765,-2280,-1260),(2520,-315,-960)),0,0,87⟩
/-- Rotation entry 1820 in the panel certificates modulo 181. -/
noncomputable def e181x1820 : Entry :=
  ⟨((1755,-2040,-360),(2040,1620,765),(-360,-765,2580)),0,0,173⟩
/-- Rotation entry 1821 in the panel certificates modulo 181. -/
noncomputable def e181x1821 : Entry := ⟨((1090,1705,-1810),(-1610,1990,905),(1895,710,1810)),2,0,9⟩
/-- Rotation entry 1822 in the panel certificates modulo 181. -/
noncomputable def e181x1822 : Entry := ⟨((490,-170,-2665),(-2585,-710,-430),(670,-2615,290)),2,0,31⟩
/-- Rotation entry 1823 in the panel certificates modulo 181. -/
noncomputable def e181x1823 : Entry := ⟨((2585,-10,-830),(310,2530,935),(770,-985,2410)),2,0,157⟩
/-- Rotation entry 1824 in the panel certificates modulo 181. -/
noncomputable def e181x1824 : Entry :=
  ⟨((-960,-2520,-315),(-2331,1008,-960),(1008,-69,-2520)),0,4,84⟩
/-- Rotation entry 1825 in the panel certificates modulo 181. -/
noncomputable def e181x1825 : Entry :=
  ⟨((1125,1200,-2160),(336,2277,1440),(-2448,864,-795)),0,4,117⟩
/-- Rotation entry 1826 in the panel certificates modulo 181. -/
noncomputable def e181x1826 : Entry :=
  ⟨((285,-2160,-1620),(1620,1440,-1635),(-2160,795,-1440)),0,0,13⟩
/-- Rotation entry 1827 in the panel certificates modulo 181. -/
noncomputable def e181x1827 : Entry := ⟨((0,-2172,1629),(-2715,0,0),(0,1629,2172)),0,5,0⟩
/-- Rotation entry 1828 in the panel certificates modulo 181. -/
noncomputable def e181x1828 : Entry :=
  ⟨((1440,-1620,-1635),(-795,-2160,1440),(2160,285,1620)),0,0,27⟩
/-- Rotation entry 1829 in the panel certificates modulo 181. -/
noncomputable def e181x1829 : Entry := ⟨((2205,660,1440),(-960,2520,315),(-1260,-765,2280)),0,0,81⟩
/-- Rotation entry 1830 in the panel certificates modulo 181. -/
noncomputable def e181x1830 : Entry := ⟨((-660,-2475,900),(-2475,900,660),(900,660,2475)),0,0,106⟩
/-- Rotation entry 1831 in the panel certificates modulo 181. -/
noncomputable def e181x1831 : Entry :=
  ⟨((2160,1200,-1125),(-675,2340,1200),(1500,-675,2160)),0,0,107⟩
/-- Rotation entry 1832 in the panel certificates modulo 181. -/
noncomputable def e181x1832 : Entry :=
  ⟨((2160,1200,1125),(1500,-675,-2160),(675,-2340,1200)),0,0,133⟩
/-- Rotation entry 1833 in the panel certificates modulo 181. -/
noncomputable def e181x1833 : Entry :=
  ⟨((360,-2580,-765),(-2040,-765,1620),(1755,-360,2040)),0,0,172⟩
/-- Rotation entry 1834 in the panel certificates modulo 181. -/
noncomputable def e181x1834 : Entry := ⟨((1755,-360,-2040),(2040,765,1620),(360,-2580,765)),0,0,175⟩
/-- Rotation entry 1835 in the panel certificates modulo 181. -/
noncomputable def e181x1835 : Entry :=
  ⟨((-360,-2580,-765),(-1755,-360,2040),(2040,-765,1620)),0,0,177⟩
/-- Rotation entry 1836 in the panel certificates modulo 181. -/
noncomputable def e181x1836 : Entry :=
  ⟨((455,-1990,-1790),(-1510,-1690,1495),(-2210,745,-1390)),2,0,59⟩
/-- Rotation entry 1837 in the panel certificates modulo 181. -/
noncomputable def e181x1837 : Entry :=
  ⟨((-950,-2375,-910),(-2215,1250,-950),(1250,410,-2375)),2,0,80⟩
/-- Rotation entry 1838 in the panel certificates modulo 181. -/
noncomputable def e181x1838 : Entry :=
  ⟨((-1495,-1510,1690),(1790,455,1990),(1390,-2210,-745)),2,0,87⟩
/-- Rotation entry 1839 in the panel certificates modulo 181. -/
noncomputable def e181x1839 : Entry := ⟨((2665,430,290),(-170,-710,2615),(490,-2585,-670)),2,0,128⟩
/-- Rotation entry 1840 in the panel certificates modulo 181. -/
noncomputable def e181x1840 : Entry := ⟨((2410,25,1250),(-250,-2650,535),(1225,-590,-2350)),2,0,144⟩
/-- Rotation entry 1841 in the panel certificates modulo 181. -/
noncomputable def e181x1841 : Entry := ⟨((2650,535,-250),(-25,1250,2410),(590,-2350,1225)),2,0,148⟩
/-- Rotation entry 1842 in the panel certificates modulo 181. -/
noncomputable def e181x1842 : Entry := ⟨((-830,-2585,-10),(-2410,770,985),(-935,310,-2530)),2,0,153⟩
/-- Rotation entry 1843 in the panel certificates modulo 181. -/
noncomputable def e181x1843 : Entry :=
  ⟨((745,-1690,1990),(-2210,-1510,-455),(-1390,1495,1790)),3,0,26⟩
/-- Rotation entry 1844 in the panel certificates modulo 181. -/
noncomputable def e181x1844 : Entry := ⟨((2585,310,770),(-10,2530,-985),(830,-935,-2410)),3,0,59⟩
/-- Rotation entry 1845 in the panel certificates modulo 181. -/
noncomputable def e181x1845 : Entry := ⟨((2375,-1250,410),(950,2215,1250),(-910,-950,2375)),3,0,65⟩
/-- Rotation entry 1846 in the panel certificates modulo 181. -/
noncomputable def e181x1846 : Entry := ⟨((590,-2390,1145),(1610,1255,1790),(-2105,290,1690)),3,0,66⟩
/-- Rotation entry 1847 in the panel certificates modulo 181. -/
noncomputable def e181x1847 : Entry := ⟨((2530,-10,985),(310,2585,-770),(-935,830,2410)),3,0,80⟩
/-- Rotation entry 1848 in the panel certificates modulo 181. -/
noncomputable def e181x1848 : Entry := ⟨((1970,535,1790),(1865,-410,-1930),(110,-2630,665)),3,0,91⟩
/-- Rotation entry 1849 in the panel certificates modulo 181. -/
noncomputable def e181x1849 : Entry := ⟨((2615,-170,710),(-670,490,2585),(290,2665,-430)),3,0,115⟩
/-- Rotation entry 1850 in the panel certificates modulo 181. -/
noncomputable def e181x1850 : Entry :=
  ⟨((-265,-1610,-2170),(2590,470,-665),(770,-2135,1490)),3,0,117⟩
/-- Rotation entry 1851 in the panel certificates modulo 181. -/
noncomputable def e181x1851 : Entry :=
  ⟨((2135,730,-1510),(-1570,10,-2215),(590,-2615,-430)),3,0,144⟩
/-- Rotation entry 1852 in the panel certificates modulo 181. -/
noncomputable def e181x1852 : Entry :=
  ⟨((1330,-1735,-1610),(2185,1610,70),(910,-1330,2185)),3,0,167⟩
/-- Rotation entry 1853 in the panel certificates modulo 181. -/
noncomputable def e181x1853 : Entry :=
  ⟨((1341,-1188,-2040),(2280,1260,765),(-612,2091,-1620)),0,4,58⟩
/-- Rotation entry 1854 in the panel certificates modulo 181. -/
noncomputable def e181x1854 : Entry :=
  ⟨((660,-2205,1440),(-1557,-1524,-1620),(2124,-432,-1635)),0,4,65⟩
/-- Rotation entry 1855 in the panel certificates modulo 181. -/
noncomputable def e181x1855 : Entry := ⟨((171,-828,2580),(-660,-2520,-765),(2628,-579,-360)),0,4,72⟩
/-- Rotation entry 1856 in the panel certificates modulo 181. -/
noncomputable def e181x1856 : Entry :=
  ⟨((1260,-2280,765),(1188,1341,2040),(-2091,-612,1620)),0,4,78⟩
/-- Rotation entry 1857 in the panel certificates modulo 181. -/
noncomputable def e181x1857 : Entry := ⟨((2628,-579,360),(660,2520,-765),(171,-828,-2580)),0,4,86⟩
/-- Rotation entry 1858 in the panel certificates modulo 181. -/
noncomputable def e181x1858 : Entry :=
  ⟨((1116,-2013,-1440),(12,1584,-2205),(-2475,-900,-660)),0,4,103⟩
/-- Rotation entry 1859 in the panel certificates modulo 181. -/
noncomputable def e181x1859 : Entry :=
  ⟨((675,-1500,2160),(2364,1323,180),(1152,-1836,-1635)),0,4,108⟩
/-- Rotation entry 1860 in the panel certificates modulo 181. -/
noncomputable def e181x1860 : Entry := ⟨((2403,96,1260),(-1200,-675,2340),(396,-2628,-555)),0,4,118⟩
/-- Rotation entry 1861 in the panel certificates modulo 181. -/
noncomputable def e181x1861 : Entry :=
  ⟨((1323,-2364,-180),(-1836,-1152,1635),(-1500,-675,-2160)),0,4,128⟩
/-- Rotation entry 1862 in the panel certificates modulo 181. -/
noncomputable def e181x1862 : Entry := ⟨((2340,555,-1260),(-984,2412,-765),(963,1116,2280)),0,4,140⟩
/-- Rotation entry 1863 in the panel certificates modulo 181. -/
noncomputable def e181x1863 : Entry :=
  ⟨((2403,396,-1200),(-1260,555,-2340),(96,-2628,-675)),0,4,148⟩
/-- Rotation entry 1864 in the panel certificates modulo 181. -/
noncomputable def e181x1864 : Entry :=
  ⟨((583,-2294,-1330),(-1706,-1367,1610),(-2030,490,-1735)),2,4,47⟩
/-- Rotation entry 1865 in the panel certificates modulo 181. -/
noncomputable def e181x1865 : Entry :=
  ⟨((1162,-2441,-250),(1015,730,-2410),(-2234,-938,-1225)),2,4,115⟩
/-- Rotation entry 1866 in the panel certificates modulo 181. -/
noncomputable def e181x1866 : Entry :=
  ⟨((1354,-2222,-775),(1622,1529,-1550),(-1705,-310,-2090)),2,4,160⟩
/-- Rotation entry 1867 in the panel certificates modulo 181. -/
noncomputable def e181x1867 : Entry :=
  ⟨((-1207,-2174,-1090),(1550,250,-2215),(1874,-1607,1130)),3,4,47⟩
/-- Rotation entry 1868 in the panel certificates modulo 181. -/
noncomputable def e181x1868 : Entry := ⟨((2522,754,665),(-950,2375,910),(329,1078,-2470)),3,4,85⟩
/-- Rotation entry 1869 in the panel certificates modulo 181. -/
noncomputable def e181x1869 : Entry := ⟨((70,-2185,-1610),(782,-1526,2105),(2599,518,-590)),3,4,176⟩
/-- Rotation entry 1870 in the panel certificates modulo 181. -/
noncomputable def e181x1870 : Entry := ⟨((0,2715,0),(0,0,2715),(-2715,0,0)),0,0,0⟩
/-- Rotation entry 1871 in the panel certificates modulo 181. -/
noncomputable def e181x1871 : Entry := ⟨((0,0,2715),(0,2715,0),(-2715,0,0)),0,0,0⟩
/-- Rotation entry 1872 in the panel certificates modulo 181. -/
noncomputable def e181x1872 : Entry :=
  ⟨((-1810,905,-1810),(905,-1810,-1810),(1810,1810,-905)),1,0,0⟩
/-- Rotation entry 1873 in the panel certificates modulo 181. -/
noncomputable def e181x1873 : Entry := ⟨((-1810,905,1810),(1810,1810,905),(905,-1810,1810)),2,0,0⟩
/-- Rotation entry 1874 in the panel certificates modulo 181. -/
noncomputable def e181x1874 : Entry := ⟨((-1810,1810,905),(1810,905,1810),(905,1810,-1810)),3,0,0⟩
/-- Rotation entry 1875 in the panel certificates modulo 181. -/
noncomputable def e181x1875 : Entry := ⟨((-1810,905,1810),(1810,1810,905),(-905,1810,-1810)),2,0,0⟩
/-- Rotation entry 1876 in the panel certificates modulo 181. -/
noncomputable def e181x1876 : Entry := ⟨((-1810,1810,905),(1810,905,1810),(-905,-1810,1810)),3,0,0⟩
/-- Rotation entry 1877 in the panel certificates modulo 181. -/
noncomputable def e181x1877 : Entry := ⟨((-2715,0,0),(0,-2172,1629),(0,-1629,-2172)),0,5,0⟩
/-- Rotation entry 1878 in the panel certificates modulo 181. -/
noncomputable def e181x1878 : Entry := ⟨((-2715,0,0),(0,1629,-2172),(0,-2172,-1629)),0,6,0⟩
/-- Rotation entry 1879 in the panel certificates modulo 181. -/
noncomputable def e181x1879 : Entry :=
  ⟨((905,-1810,-1810),(-1810,-1810,905),(-1810,905,-1810)),1,0,0⟩
/-- Rotation entry 1880 in the panel certificates modulo 181. -/
noncomputable def e181x1880 : Entry :=
  ⟨((-1810,-1810,905),(905,-1810,-1810),(1810,-905,1810)),1,0,0⟩
/-- Rotation entry 1881 in the panel certificates modulo 181. -/
noncomputable def e181x1881 : Entry := ⟨((-1629,-2172,0),(-2172,1629,0),(0,0,2715)),0,1,0⟩
/-- Rotation entry 1882 in the panel certificates modulo 181. -/
noncomputable def e181x1882 : Entry := ⟨((-1629,0,-2172),(-2172,0,1629),(0,2715,0)),0,2,0⟩
/-- Rotation entry 1883 in the panel certificates modulo 181. -/
noncomputable def e181x1883 : Entry := ⟨((-2172,1629,0),(-1629,-2172,0),(0,0,-2715)),0,1,0⟩
/-- Rotation entry 1884 in the panel certificates modulo 181. -/
noncomputable def e181x1884 : Entry :=
  ⟨((-1605,-2160,-360),(2160,-1635,180),(-360,-180,2685)),0,0,1⟩
/-- Rotation entry 1885 in the panel certificates modulo 181. -/
noncomputable def e181x1885 : Entry := ⟨((-2160,1635,180),(1605,2160,-360),(360,180,2685)),0,0,2⟩
/-- Rotation entry 1886 in the panel certificates modulo 181. -/
noncomputable def e181x1886 : Entry :=
  ⟨((-2160,-180,-1635),(-1605,-360,2160),(-360,2685,180)),0,0,4⟩
/-- Rotation entry 1887 in the panel certificates modulo 181. -/
noncomputable def e181x1887 : Entry := ⟨((-1605,2160,-360),(2160,1635,180),(360,-180,-2685)),0,0,7⟩
/-- Rotation entry 1888 in the panel certificates modulo 181. -/
noncomputable def e181x1888 : Entry :=
  ⟨((-2160,-1635,180),(1605,-2160,-360),(-360,180,-2685)),0,0,8⟩
/-- Rotation entry 1889 in the panel certificates modulo 181. -/
noncomputable def e181x1889 : Entry := ⟨((0,0,-2715),(285,2700,0),(-2700,285,0)),0,0,9⟩
/-- Rotation entry 1890 in the panel certificates modulo 181. -/
noncomputable def e181x1890 : Entry := ⟨((-285,0,-2700),(2700,0,-285),(0,2715,0)),0,0,10⟩
/-- Rotation entry 1891 in the panel certificates modulo 181. -/
noncomputable def e181x1891 : Entry := ⟨((-2700,-285,0),(285,-2700,0),(0,0,-2715)),0,0,12⟩
/-- Rotation entry 1892 in the panel certificates modulo 181. -/
noncomputable def e181x1892 : Entry :=
  ⟨((-285,2160,-1620),(1620,1440,1635),(-2160,795,1440)),0,0,14⟩
/-- Rotation entry 1893 in the panel certificates modulo 181. -/
noncomputable def e181x1893 : Entry :=
  ⟨((-1620,1635,1440),(285,-1620,2160),(-2160,-1440,-795)),0,0,16⟩
/-- Rotation entry 1894 in the panel certificates modulo 181. -/
noncomputable def e181x1894 : Entry :=
  ⟨((-1620,-1635,1440),(-285,-1620,-2160),(-2160,1440,-795)),0,0,18⟩
/-- Rotation entry 1895 in the panel certificates modulo 181. -/
noncomputable def e181x1895 : Entry :=
  ⟨((-1620,1440,1635),(285,2160,-1620),(-2160,-795,-1440)),0,0,19⟩
/-- Rotation entry 1896 in the panel certificates modulo 181. -/
noncomputable def e181x1896 : Entry :=
  ⟨((-1620,1440,-1635),(2160,795,-1440),(285,2160,1620)),0,0,20⟩
/-- Rotation entry 1897 in the panel certificates modulo 181. -/
noncomputable def e181x1897 : Entry :=
  ⟨((-795,2160,1440),(-1440,-1620,1635),(-2160,285,-1620)),0,0,21⟩
/-- Rotation entry 1898 in the panel certificates modulo 181. -/
noncomputable def e181x1898 : Entry :=
  ⟨((-795,2160,-1440),(-2160,285,1620),(-1440,-1620,-1635)),0,0,22⟩
/-- Rotation entry 1899 in the panel certificates modulo 181. -/
noncomputable def e181x1899 : Entry :=
  ⟨((-1440,1635,-1620),(-795,1440,2160),(2160,1620,-285)),0,0,23⟩
/-- Rotation entry 1900 in the panel certificates modulo 181. -/
noncomputable def e181x1900 : Entry :=
  ⟨((-795,1440,-2160),(1440,-1635,-1620),(-2160,-1620,-285)),0,0,24⟩
/-- Rotation entry 1901 in the panel certificates modulo 181. -/
noncomputable def e181x1901 : Entry :=
  ⟨((-1440,-1635,-1620),(795,1440,-2160),(-2160,1620,285)),0,0,25⟩
/-- Rotation entry 1902 in the panel certificates modulo 181. -/
noncomputable def e181x1902 : Entry :=
  ⟨((-2160,1620,-285),(795,1440,2160),(1440,1635,-1620)),0,0,26⟩
/-- Rotation entry 1903 in the panel certificates modulo 181. -/
noncomputable def e181x1903 : Entry :=
  ⟨((-795,-2160,1440),(1440,-1620,-1635),(-2160,-285,-1620)),0,0,27⟩
/-- Rotation entry 1904 in the panel certificates modulo 181. -/
noncomputable def e181x1904 : Entry :=
  ⟨((-2160,-1605,-360),(1635,-2160,-180),(-180,-360,2685)),0,0,29⟩
/-- Rotation entry 1905 in the panel certificates modulo 181. -/
noncomputable def e181x1905 : Entry := ⟨((-2160,-1605,360),(180,360,2685),(1635,-2160,180)),0,0,30⟩
/-- Rotation entry 1906 in the panel certificates modulo 181. -/
noncomputable def e181x1906 : Entry :=
  ⟨((-1635,1620,-1440),(-1620,285,2160),(-1440,-2160,-795)),0,0,32⟩
/-- Rotation entry 1907 in the panel certificates modulo 181. -/
noncomputable def e181x1907 : Entry :=
  ⟨((-1635,1440,1620),(1620,2160,-285),(-1440,795,-2160)),0,0,33⟩
/-- Rotation entry 1908 in the panel certificates modulo 181. -/
noncomputable def e181x1908 : Entry :=
  ⟨((-180,2685,-360),(1635,-180,-2160),(-2160,-360,-1605)),0,0,35⟩
/-- Rotation entry 1909 in the panel certificates modulo 181. -/
noncomputable def e181x1909 : Entry := ⟨((-2160,360,-1605),(180,2685,360),(1635,180,-2160)),0,0,37⟩
/-- Rotation entry 1910 in the panel certificates modulo 181. -/
noncomputable def e181x1910 : Entry :=
  ⟨((-1635,-180,-2160),(180,2685,-360),(-2160,360,1605)),0,0,38⟩
/-- Rotation entry 1911 in the panel certificates modulo 181. -/
noncomputable def e181x1911 : Entry :=
  ⟨((-1635,-1440,1620),(-1620,2160,285),(-1440,-795,-2160)),0,0,39⟩
/-- Rotation entry 1912 in the panel certificates modulo 181. -/
noncomputable def e181x1912 : Entry :=
  ⟨((-1620,2160,-285),(1635,1440,1620),(-1440,-795,2160)),0,0,40⟩
/-- Rotation entry 1913 in the panel certificates modulo 181. -/
noncomputable def e181x1913 : Entry :=
  ⟨((-1635,-2160,-180),(2160,-1605,-360),(-180,360,-2685)),0,0,44⟩
/-- Rotation entry 1914 in the panel certificates modulo 181. -/
noncomputable def e181x1914 : Entry :=
  ⟨((-360,-1605,-2160),(2685,-360,-180),(-180,-2160,1635)),0,0,45⟩
/-- Rotation entry 1915 in the panel certificates modulo 181. -/
noncomputable def e181x1915 : Entry :=
  ⟨((-180,-2160,-1635),(2685,-360,180),(-360,-1605,2160)),0,0,46⟩
/-- Rotation entry 1916 in the panel certificates modulo 181. -/
noncomputable def e181x1916 : Entry :=
  ⟨((-360,-2160,-1605),(2685,-180,-360),(-180,1635,-2160)),0,0,47⟩
/-- Rotation entry 1917 in the panel certificates modulo 181. -/
noncomputable def e181x1917 : Entry :=
  ⟨((-2685,180,-360),(-180,1635,2160),(-360,-2160,1605)),0,0,48⟩
/-- Rotation entry 1918 in the panel certificates modulo 181. -/
noncomputable def e181x1918 : Entry :=
  ⟨((-180,-1635,-2160),(2685,180,-360),(-360,2160,-1605)),0,0,49⟩
/-- Rotation entry 1919 in the panel certificates modulo 181. -/
noncomputable def e181x1919 : Entry :=
  ⟨((-2685,-180,-360),(-180,-1635,2160),(360,-2160,-1605)),0,0,50⟩
/-- Rotation entry 1920 in the panel certificates modulo 181. -/
noncomputable def e181x1920 : Entry :=
  ⟨((-2685,-360,180),(-180,2160,1635),(-360,1605,-2160)),0,0,51⟩
/-- Rotation entry 1921 in the panel certificates modulo 181. -/
noncomputable def e181x1921 : Entry :=
  ⟨((-2685,-360,-180),(-180,2160,-1635),(360,-1605,-2160)),0,0,52⟩
/-- Rotation entry 1922 in the panel certificates modulo 181. -/
noncomputable def e181x1922 : Entry := ⟨((0,-285,-2700),(2715,0,0),(0,2700,-285)),0,0,53⟩
/-- Rotation entry 1923 in the panel certificates modulo 181. -/
noncomputable def e181x1923 : Entry := ⟨((-2715,0,0),(0,-2700,-285),(0,285,-2700)),0,0,54⟩
/-- Rotation entry 1924 in the panel certificates modulo 181. -/
noncomputable def e181x1924 : Entry :=
  ⟨((-315,-2520,-960),(2280,-765,1260),(1440,660,-2205)),0,0,55⟩
/-- Rotation entry 1925 in the panel certificates modulo 181. -/
noncomputable def e181x1925 : Entry :=
  ⟨((-2520,-660,765),(960,-2205,1260),(-315,-1440,-2280)),0,0,57⟩
/-- Rotation entry 1926 in the panel certificates modulo 181. -/
noncomputable def e181x1926 : Entry :=
  ⟨((-2520,660,-765),(-315,1440,2280),(-960,-2205,1260)),0,0,60⟩
/-- Rotation entry 1927 in the panel certificates modulo 181. -/
noncomputable def e181x1927 : Entry :=
  ⟨((315,-2520,-960),(2280,765,-1260),(-1440,660,-2205)),0,0,62⟩
/-- Rotation entry 1928 in the panel certificates modulo 181. -/
noncomputable def e181x1928 : Entry :=
  ⟨((-2280,-315,-1440),(-1260,-960,2205),(-765,2520,660)),0,0,63⟩
/-- Rotation entry 1929 in the panel certificates modulo 181. -/
noncomputable def e181x1929 : Entry :=
  ⟨((-765,660,-2520),(-1260,2205,960),(-2280,-1440,315)),0,0,66⟩
/-- Rotation entry 1930 in the panel certificates modulo 181. -/
noncomputable def e181x1930 : Entry :=
  ⟨((-765,-1260,-2280),(-660,-2205,1440),(-2520,960,315)),0,0,68⟩
/-- Rotation entry 1931 in the panel certificates modulo 181. -/
noncomputable def e181x1931 : Entry :=
  ⟨((-2520,315,-960),(-765,-2280,1260),(-660,1440,2205)),0,0,69⟩
/-- Rotation entry 1932 in the panel certificates modulo 181. -/
noncomputable def e181x1932 : Entry := ⟨((-2280,315,1440),(765,2520,660),(-1260,960,-2205)),0,0,70⟩
/-- Rotation entry 1933 in the panel certificates modulo 181. -/
noncomputable def e181x1933 : Entry := ⟨((-2205,1440,660),(960,315,2520),(1260,2280,-765)),0,0,71⟩
/-- Rotation entry 1934 in the panel certificates modulo 181. -/
noncomputable def e181x1934 : Entry :=
  ⟨((-660,765,-2520),(2205,-1260,-960),(-1440,-2280,-315)),0,0,73⟩
/-- Rotation entry 1935 in the panel certificates modulo 181. -/
noncomputable def e181x1935 : Entry :=
  ⟨((-1260,-765,-2280),(-960,2520,-315),(-2205,-660,1440)),0,0,75⟩
/-- Rotation entry 1936 in the panel certificates modulo 181. -/
noncomputable def e181x1936 : Entry := ⟨((-1260,2280,-765),(2205,1440,660),(960,-315,-2520)),0,0,78⟩
/-- Rotation entry 1937 in the panel certificates modulo 181. -/
noncomputable def e181x1937 : Entry :=
  ⟨((-2205,-960,-1260),(660,-2520,765),(-1440,315,2280)),0,0,79⟩
/-- Rotation entry 1938 in the panel certificates modulo 181. -/
noncomputable def e181x1938 : Entry :=
  ⟨((-2205,1260,-960),(660,-765,-2520),(1440,2280,-315)),0,0,83⟩
/-- Rotation entry 1939 in the panel certificates modulo 181. -/
noncomputable def e181x1939 : Entry :=
  ⟨((-1260,-2280,-765),(-960,-315,2520),(-2205,1440,-660)),0,0,85⟩
/-- Rotation entry 1940 in the panel certificates modulo 181. -/
noncomputable def e181x1940 : Entry :=
  ⟨((-765,-2280,-1260),(-660,1440,-2205),(-2520,315,960)),0,0,87⟩
/-- Rotation entry 1941 in the panel certificates modulo 181. -/
noncomputable def e181x1941 : Entry :=
  ⟨((-765,-2520,660),(-1260,960,2205),(-2280,315,-1440)),0,0,88⟩
/-- Rotation entry 1942 in the panel certificates modulo 181. -/
noncomputable def e181x1942 : Entry := ⟨((-2280,1440,315),(765,660,2520),(-1260,-2205,960)),0,0,89⟩
/-- Rotation entry 1943 in the panel certificates modulo 181. -/
noncomputable def e181x1943 : Entry :=
  ⟨((-2520,-315,-960),(-660,-1440,2205),(765,-2280,-1260)),0,0,94⟩
/-- Rotation entry 1944 in the panel certificates modulo 181. -/
noncomputable def e181x1944 : Entry :=
  ⟨((-2520,-765,660),(-315,2280,1440),(-960,1260,-2205)),0,0,95⟩
/-- Rotation entry 1945 in the panel certificates modulo 181. -/
noncomputable def e181x1945 : Entry :=
  ⟨((315,-960,-2520),(2280,-1260,765),(-1440,-2205,660)),0,0,97⟩
/-- Rotation entry 1946 in the panel certificates modulo 181. -/
noncomputable def e181x1946 : Entry := ⟨((-315,1440,-2280),(960,2205,1260),(-2520,660,765)),0,0,98⟩
/-- Rotation entry 1947 in the panel certificates modulo 181. -/
noncomputable def e181x1947 : Entry :=
  ⟨((-960,2205,1260),(315,1440,-2280),(-2520,-660,-765)),0,0,99⟩
/-- Rotation entry 1948 in the panel certificates modulo 181. -/
noncomputable def e181x1948 : Entry :=
  ⟨((-315,-960,-2520),(2280,1260,-765),(1440,-2205,660)),0,0,100⟩
/-- Rotation entry 1949 in the panel certificates modulo 181. -/
noncomputable def e181x1949 : Entry :=
  ⟨((-2520,765,-660),(960,1260,-2205),(-315,-2280,-1440)),0,0,102⟩
/-- Rotation entry 1950 in the panel certificates modulo 181. -/
noncomputable def e181x1950 : Entry := ⟨((-2475,-660,900),(660,900,2475),(-900,2475,-660)),0,0,104⟩
/-- Rotation entry 1951 in the panel certificates modulo 181. -/
noncomputable def e181x1951 : Entry :=
  ⟨((-2475,900,660),(-660,-2475,900),(-900,-660,-2475)),0,0,106⟩
/-- Rotation entry 1952 in the panel certificates modulo 181. -/
noncomputable def e181x1952 : Entry :=
  ⟨((-675,1500,-2160),(1200,2160,1125),(-2340,675,1200)),0,0,108⟩
/-- Rotation entry 1953 in the panel certificates modulo 181. -/
noncomputable def e181x1953 : Entry :=
  ⟨((-2160,1125,1200),(-1500,-2160,-675),(-675,1200,-2340)),0,0,110⟩
/-- Rotation entry 1954 in the panel certificates modulo 181. -/
noncomputable def e181x1954 : Entry :=
  ⟨((-2340,1200,-675),(1200,1125,-2160),(-675,-2160,-1500)),0,0,112⟩
/-- Rotation entry 1955 in the panel certificates modulo 181. -/
noncomputable def e181x1955 : Entry :=
  ⟨((-1200,2160,1125),(675,1500,-2160),(-2340,-675,-1200)),0,0,113⟩
/-- Rotation entry 1956 in the panel certificates modulo 181. -/
noncomputable def e181x1956 : Entry :=
  ⟨((-2160,1200,-1125),(675,2340,1200),(1500,675,-2160)),0,0,114⟩
/-- Rotation entry 1957 in the panel certificates modulo 181. -/
noncomputable def e181x1957 : Entry :=
  ⟨((-1200,675,-2340),(2160,1500,-675),(1125,-2160,-1200)),0,0,115⟩
/-- Rotation entry 1958 in the panel certificates modulo 181. -/
noncomputable def e181x1958 : Entry :=
  ⟨((-1200,-2340,-675),(-2160,675,1500),(-1125,1200,-2160)),0,0,116⟩
/-- Rotation entry 1959 in the panel certificates modulo 181. -/
noncomputable def e181x1959 : Entry :=
  ⟨((1125,1200,-2160),(1200,-2340,-675),(-2160,-675,-1500)),0,0,117⟩
/-- Rotation entry 1960 in the panel certificates modulo 181. -/
noncomputable def e181x1960 : Entry :=
  ⟨((1200,675,-2340),(2160,-1500,675),(-1125,-2160,-1200)),0,0,118⟩
/-- Rotation entry 1961 in the panel certificates modulo 181. -/
noncomputable def e181x1961 : Entry := ⟨((-2475,900,-660),(660,2475,900),(-900,-660,2475)),0,0,119⟩
/-- Rotation entry 1962 in the panel certificates modulo 181. -/
noncomputable def e181x1962 : Entry :=
  ⟨((-2475,660,900),(-660,900,-2475),(-900,-2475,-660)),0,0,121⟩
/-- Rotation entry 1963 in the panel certificates modulo 181. -/
noncomputable def e181x1963 : Entry :=
  ⟨((-2160,-675,1500),(1200,-2340,675),(1125,1200,2160)),0,0,123⟩
/-- Rotation entry 1964 in the panel certificates modulo 181. -/
noncomputable def e181x1964 : Entry :=
  ⟨((-1200,-675,-2340),(-1125,-2160,1200),(-2160,1500,675)),0,0,124⟩
/-- Rotation entry 1965 in the panel certificates modulo 181. -/
noncomputable def e181x1965 : Entry :=
  ⟨((-1200,-2340,675),(2160,-675,1500),(1125,-1200,-2160)),0,0,126⟩
/-- Rotation entry 1966 in the panel certificates modulo 181. -/
noncomputable def e181x1966 : Entry :=
  ⟨((-2340,-675,1200),(1200,-2160,1125),(-675,-1500,-2160)),0,0,127⟩
/-- Rotation entry 1967 in the panel certificates modulo 181. -/
noncomputable def e181x1967 : Entry :=
  ⟨((-2160,-1125,1200),(675,1200,2340),(1500,-2160,675)),0,0,129⟩
/-- Rotation entry 1968 in the panel certificates modulo 181. -/
noncomputable def e181x1968 : Entry :=
  ⟨((-2340,1365,180),(-555,-1260,2340),(1260,1980,1365)),0,0,136⟩
/-- Rotation entry 1969 in the panel certificates modulo 181. -/
noncomputable def e181x1969 : Entry :=
  ⟨((-2340,-1365,-180),(-1260,1980,1365),(-555,1260,-2340)),0,0,137⟩
/-- Rotation entry 1970 in the panel certificates modulo 181. -/
noncomputable def e181x1970 : Entry :=
  ⟨((-1980,-1260,1365),(-1365,2340,180),(-1260,-555,-2340)),0,0,139⟩
/-- Rotation entry 1971 in the panel certificates modulo 181. -/
noncomputable def e181x1971 : Entry :=
  ⟨((-2340,-1260,-555),(180,-1365,2340),(1365,-1980,-1260)),0,0,141⟩
/-- Rotation entry 1972 in the panel certificates modulo 181. -/
noncomputable def e181x1972 : Entry :=
  ⟨((-1365,-180,2340),(-1260,2340,-555),(-1980,-1365,-1260)),0,0,143⟩
/-- Rotation entry 1973 in the panel certificates modulo 181. -/
noncomputable def e181x1973 : Entry :=
  ⟨((-2340,1260,555),(-180,-1365,2340),(-1365,-1980,-1260)),0,0,144⟩
/-- Rotation entry 1974 in the panel certificates modulo 181. -/
noncomputable def e181x1974 : Entry :=
  ⟨((-1980,1260,-1365),(-1260,555,2340),(1365,2340,180)),0,0,146⟩
/-- Rotation entry 1975 in the panel certificates modulo 181. -/
noncomputable def e181x1975 : Entry :=
  ⟨((-2340,555,1260),(-180,2340,-1365),(-1365,-1260,-1980)),0,0,147⟩
/-- Rotation entry 1976 in the panel certificates modulo 181. -/
noncomputable def e181x1976 : Entry :=
  ⟨((-1260,2340,555),(-1980,-1365,1260),(-1365,-180,-2340)),0,0,149⟩
/-- Rotation entry 1977 in the panel certificates modulo 181. -/
noncomputable def e181x1977 : Entry :=
  ⟨((-1980,1365,-1260),(-1365,180,2340),(-1260,-2340,-555)),0,0,152⟩
/-- Rotation entry 1978 in the panel certificates modulo 181. -/
noncomputable def e181x1978 : Entry :=
  ⟨((-1365,2340,-180),(-1260,-555,2340),(-1980,-1260,-1365)),0,0,153⟩
/-- Rotation entry 1979 in the panel certificates modulo 181. -/
noncomputable def e181x1979 : Entry :=
  ⟨((-2340,-555,-1260),(180,2340,-1365),(1365,-1260,-1980)),0,0,154⟩
/-- Rotation entry 1980 in the panel certificates modulo 181. -/
noncomputable def e181x1980 : Entry :=
  ⟨((-555,2340,-1260),(-2340,180,1365),(-1260,-1365,-1980)),0,0,156⟩
/-- Rotation entry 1981 in the panel certificates modulo 181. -/
noncomputable def e181x1981 : Entry :=
  ⟨((-2340,-180,-1365),(-1260,1365,1980),(-555,-2340,1260)),0,0,157⟩
/-- Rotation entry 1982 in the panel certificates modulo 181. -/
noncomputable def e181x1982 : Entry :=
  ⟨((-765,-2580,-360),(1620,-765,2040),(-2040,360,1755)),0,0,159⟩
/-- Rotation entry 1983 in the panel certificates modulo 181. -/
noncomputable def e181x1983 : Entry := ⟨((-2580,765,-360),(765,1620,-2040),(360,2040,1755)),0,0,160⟩
/-- Rotation entry 1984 in the panel certificates modulo 181. -/
noncomputable def e181x1984 : Entry :=
  ⟨((-2040,1755,-360),(-765,-360,2580),(1620,2040,765)),0,0,162⟩
/-- Rotation entry 1985 in the panel certificates modulo 181. -/
noncomputable def e181x1985 : Entry :=
  ⟨((-2580,-360,-765),(-360,-1755,2040),(765,-2040,-1620)),0,0,164⟩
/-- Rotation entry 1986 in the panel certificates modulo 181. -/
noncomputable def e181x1986 : Entry :=
  ⟨((-765,1620,-2040),(2580,765,-360),(-360,2040,1755)),0,0,165⟩
/-- Rotation entry 1987 in the panel certificates modulo 181. -/
noncomputable def e181x1987 : Entry :=
  ⟨((-1620,-765,2040),(765,-2580,-360),(-2040,-360,-1755)),0,0,166⟩
/-- Rotation entry 1988 in the panel certificates modulo 181. -/
noncomputable def e181x1988 : Entry :=
  ⟨((-765,2580,-360),(-2040,-360,1755),(-1620,-765,-2040)),0,0,167⟩
/-- Rotation entry 1989 in the panel certificates modulo 181. -/
noncomputable def e181x1989 : Entry :=
  ⟨((-765,-360,-2580),(1620,2040,-765),(-2040,1755,360)),0,0,168⟩
/-- Rotation entry 1990 in the panel certificates modulo 181. -/
noncomputable def e181x1990 : Entry :=
  ⟨((-1620,2040,-765),(765,-360,-2580),(-2040,-1755,-360)),0,0,169⟩
/-- Rotation entry 1991 in the panel certificates modulo 181. -/
noncomputable def e181x1991 : Entry :=
  ⟨((-1755,2040,-360),(-360,-765,-2580),(-2040,-1620,765)),0,0,171⟩
/-- Rotation entry 1992 in the panel certificates modulo 181. -/
noncomputable def e181x1992 : Entry :=
  ⟨((-2040,-765,1620),(360,-2580,-765),(-1755,360,-2040)),0,0,172⟩
/-- Rotation entry 1993 in the panel certificates modulo 181. -/
noncomputable def e181x1993 : Entry :=
  ⟨((-1755,-2040,-360),(-2040,1620,765),(-360,765,-2580)),0,0,176⟩
/-- Rotation entry 1994 in the panel certificates modulo 181. -/
noncomputable def e181x1994 : Entry :=
  ⟨((-1755,-360,2040),(-360,-2580,-765),(-2040,765,-1620)),0,0,177⟩
/-- Rotation entry 1995 in the panel certificates modulo 181. -/
noncomputable def e181x1995 : Entry :=
  ⟨((360,-765,-2580),(1755,2040,-360),(-2040,1620,-765)),0,0,178⟩
/-- Rotation entry 1996 in the panel certificates modulo 181. -/
noncomputable def e181x1996 : Entry := ⟨((-2580,-360,765),(765,-2040,1620),(360,1755,2040)),0,0,181⟩
/-- Rotation entry 1997 in the panel certificates modulo 181. -/
noncomputable def e181x1997 : Entry :=
  ⟨((-360,2040,-1755),(-765,1620,2040),(-2580,-765,-360)),0,0,182⟩
/-- Rotation entry 1998 in the panel certificates modulo 181. -/
noncomputable def e181x1998 : Entry :=
  ⟨((490,1015,-2470),(1735,-2030,-490),(-2030,-1490,-1015)),2,0,5⟩
/-- Rotation entry 1999 in the panel certificates modulo 181. -/
noncomputable def e181x1999 : Entry :=
  ⟨((1090,1810,-1705),(-1895,1810,710),(-1610,-905,-1990)),2,0,11⟩
/-- Rotation entry 2000 in the panel certificates modulo 181. -/
noncomputable def e181x2000 : Entry :=
  ⟨((-2210,-455,-1510),(745,1990,-1690),(1390,-1790,-1495)),2,0,28⟩
/-- Rotation entry 2001 in the panel certificates modulo 181. -/
noncomputable def e181x2001 : Entry :=
  ⟨((470,2135,-1610),(2590,-770,-265),(-665,-1490,-2170)),2,0,34⟩
/-- Rotation entry 2002 in the panel certificates modulo 181. -/
noncomputable def e181x2002 : Entry := ⟨((-1865,-1970,110),(-410,535,2630),(1930,-1790,665)),2,0,36⟩
/-- Rotation entry 2003 in the panel certificates modulo 181. -/
noncomputable def e181x2003 : Entry :=
  ⟨((-775,1550,-2090),(-250,-2215,-1550),(-2590,-250,775)),2,0,43⟩
/-- Rotation entry 2004 in the panel certificates modulo 181. -/
noncomputable def e181x2004 : Entry := ⟨((-2410,830,-935),(770,2585,310),(-985,-10,2530)),2,0,64⟩
/-- Rotation entry 2005 in the panel certificates modulo 181. -/
noncomputable def e181x2005 : Entry :=
  ⟨((-1610,1255,1790),(-590,-2390,1145),(-2105,-290,-1690)),2,0,67⟩
/-- Rotation entry 2006 in the panel certificates modulo 181. -/
noncomputable def e181x2006 : Entry := ⟨((-310,770,-2585),(2530,985,-10),(935,-2410,-830)),2,0,74⟩
/-- Rotation entry 2007 in the panel certificates modulo 181. -/
noncomputable def e181x2007 : Entry :=
  ⟨((-1255,1610,-1790),(290,2105,1690),(2390,590,-1145)),2,0,76⟩
/-- Rotation entry 2008 in the panel certificates modulo 181. -/
noncomputable def e181x2008 : Entry := ⟨((-2215,1250,-950),(1250,410,-2375),(950,2375,910)),2,0,80⟩
/-- Rotation entry 2009 in the panel certificates modulo 181. -/
noncomputable def e181x2009 : Entry :=
  ⟨((-410,-1865,-1930),(535,-1970,1790),(-2630,-110,665)),2,0,81⟩
/-- Rotation entry 2010 in the panel certificates modulo 181. -/
noncomputable def e181x2010 : Entry :=
  ⟨((-1690,-1495,1510),(745,1390,2210),(-1990,1790,-455)),2,0,84⟩
/-- Rotation entry 2011 in the panel certificates modulo 181. -/
noncomputable def e181x2011 : Entry :=
  ⟨((935,-1270,-2210),(2110,-935,1430),(-1430,-2210,665)),2,0,93⟩
/-- Rotation entry 2012 in the panel certificates modulo 181. -/
noncomputable def e181x2012 : Entry := ⟨((10,985,-2530),(-830,2410,935),(-2585,-770,-310)),2,0,101⟩
/-- Rotation entry 2013 in the panel certificates modulo 181. -/
noncomputable def e181x2013 : Entry :=
  ⟨((-1510,-985,-2030),(1865,830,-1790),(-1270,2390,-215)),2,0,105⟩
/-- Rotation entry 2014 in the panel certificates modulo 181. -/
noncomputable def e181x2014 : Entry := ⟨((215,2030,-1790),(1270,1510,1865),(-2390,985,830)),2,0,107⟩
/-- Rotation entry 2015 in the panel certificates modulo 181. -/
noncomputable def e181x2015 : Entry :=
  ⟨((-1790,-1865,830),(-215,1270,2390),(-2030,1510,-985)),2,0,120⟩
/-- Rotation entry 2016 in the panel certificates modulo 181. -/
noncomputable def e181x2016 : Entry :=
  ⟨((-1130,1090,-2215),(2410,1015,-730),(535,-2270,-1390)),2,0,130⟩
/-- Rotation entry 2017 in the panel certificates modulo 181. -/
noncomputable def e181x2017 : Entry :=
  ⟨((-2135,-770,1490),(1610,-265,2170),(470,-2590,-665)),2,0,131⟩
/-- Rotation entry 2018 in the panel certificates modulo 181. -/
noncomputable def e181x2018 : Entry :=
  ⟨((-985,2390,-830),(2030,215,-1790),(-1510,-1270,-1865)),2,0,134⟩
/-- Rotation entry 2019 in the panel certificates modulo 181. -/
noncomputable def e181x2019 : Entry := ⟨((-2410,-985,-770),(935,-2530,310),(830,-10,-2585)),2,0,142⟩
/-- Rotation entry 2020 in the panel certificates modulo 181. -/
noncomputable def e181x2020 : Entry :=
  ⟨((-1330,-1735,-1610),(-910,-1330,2185),(-2185,1610,70)),2,0,170⟩
/-- Rotation entry 2021 in the panel certificates modulo 181. -/
noncomputable def e181x2021 : Entry :=
  ⟨((-1610,1735,-1330),(-2185,-1330,910),(70,-1610,-2185)),2,0,174⟩
/-- Rotation entry 2022 in the panel certificates modulo 181. -/
noncomputable def e181x2022 : Entry :=
  ⟨((-2650,590,25),(-250,-1225,2410),(-535,-2350,-1250)),2,0,175⟩
/-- Rotation entry 2023 in the panel certificates modulo 181. -/
noncomputable def e181x2023 : Entry :=
  ⟨((-2215,-1390,730),(-1090,2270,1015),(1130,-535,2410)),2,0,179⟩
/-- Rotation entry 2024 in the panel certificates modulo 181. -/
noncomputable def e181x2024 : Entry :=
  ⟨((-1990,-905,1610),(1705,-1810,1090),(-710,-1810,-1895)),3,0,11⟩
/-- Rotation entry 2025 in the panel certificates modulo 181. -/
noncomputable def e181x2025 : Entry :=
  ⟨((-1610,470,-2135),(2170,665,-1490),(265,-2590,-770)),3,0,17⟩
/-- Rotation entry 2026 in the panel certificates modulo 181. -/
noncomputable def e181x2026 : Entry :=
  ⟨((-1150,2425,410),(-215,-550,2650),(-2450,-1090,-425)),3,0,28⟩
/-- Rotation entry 2027 in the panel certificates modulo 181. -/
noncomputable def e181x2027 : Entry := ⟨((410,1150,-2425),(2650,215,550),(425,-2450,-1090)),3,0,34⟩
/-- Rotation entry 2028 in the panel certificates modulo 181. -/
noncomputable def e181x2028 : Entry := ⟨((-2590,775,-250),(-775,-2090,1550),(250,1550,2215)),3,0,36⟩
/-- Rotation entry 2029 in the panel certificates modulo 181. -/
noncomputable def e181x2029 : Entry := ⟨((-1865,110,-1970),(1930,665,-1790),(-410,2630,535)),3,0,43⟩
/-- Rotation entry 2030 in the panel certificates modulo 181. -/
noncomputable def e181x2030 : Entry :=
  ⟨((-1865,-1930,-410),(-1970,1790,535),(110,-665,2630)),3,0,64⟩
/-- Rotation entry 2031 in the panel certificates modulo 181. -/
noncomputable def e181x2031 : Entry :=
  ⟨((-950,-2215,-1250),(2375,-1250,410),(910,950,-2375)),3,0,65⟩
/-- Rotation entry 2032 in the panel certificates modulo 181. -/
noncomputable def e181x2032 : Entry :=
  ⟨((935,-2210,-1270),(2110,1430,-935),(-1430,665,-2210)),3,0,67⟩
/-- Rotation entry 2033 in the panel certificates modulo 181. -/
noncomputable def e181x2033 : Entry := ⟨((-2215,-950,1250),(1250,-2375,410),(950,910,2375)),3,0,74⟩
/-- Rotation entry 2034 in the panel certificates modulo 181. -/
noncomputable def e181x2034 : Entry := ⟨((-2135,590,1570),(1510,-430,2215),(-730,-2615,-10)),3,0,76⟩
/-- Rotation entry 2035 in the panel certificates modulo 181. -/
noncomputable def e181x2035 : Entry :=
  ⟨((-535,-1970,1790),(410,-1865,-1930),(-2630,110,-665)),3,0,84⟩
/-- Rotation entry 2036 in the panel certificates modulo 181. -/
noncomputable def e181x2036 : Entry :=
  ⟨((-590,1145,-2390),(-1610,1790,1255),(-2105,-1690,-290)),3,0,93⟩
/-- Rotation entry 2037 in the panel certificates modulo 181. -/
noncomputable def e181x2037 : Entry :=
  ⟨((-1790,830,-1865),(-215,2390,1270),(-2030,-985,1510)),3,0,103⟩
/-- Rotation entry 2038 in the panel certificates modulo 181. -/
noncomputable def e181x2038 : Entry :=
  ⟨((-730,2410,-1015),(2215,1130,1090),(1390,-535,-2270)),3,0,107⟩
/-- Rotation entry 2039 in the panel certificates modulo 181. -/
noncomputable def e181x2039 : Entry :=
  ⟨((-1510,-2030,-985),(1865,-1790,830),(-1270,-215,2390)),3,0,122⟩
/-- Rotation entry 2040 in the panel certificates modulo 181. -/
noncomputable def e181x2040 : Entry :=
  ⟨((-1865,-1270,1510),(-830,2390,985),(-1790,215,-2030)),3,0,125⟩
/-- Rotation entry 2041 in the panel certificates modulo 181. -/
noncomputable def e181x2041 : Entry :=
  ⟨((-2410,1015,-730),(535,2270,1390),(1130,1090,-2215)),3,0,131⟩
/-- Rotation entry 2042 in the panel certificates modulo 181. -/
noncomputable def e181x2042 : Entry := ⟨((-2585,-490,670),(710,-170,2615),(430,-2665,-290)),3,0,134⟩
/-- Rotation entry 2043 in the panel certificates modulo 181. -/
noncomputable def e181x2043 : Entry := ⟨((590,1225,-2350),(2650,-250,535),(25,-2410,-1250)),3,0,142⟩
/-- Rotation entry 2044 in the panel certificates modulo 181. -/
noncomputable def e181x2044 : Entry := ⟨((-2410,-770,-985),(935,310,-2530),(830,-2585,-10)),3,0,148⟩
/-- Rotation entry 2045 in the panel certificates modulo 181. -/
noncomputable def e181x2045 : Entry :=
  ⟨((-2215,730,-1390),(-1090,1015,2270),(1130,2410,-535)),3,0,161⟩
/-- Rotation entry 2046 in the panel certificates modulo 181. -/
noncomputable def e181x2046 : Entry :=
  ⟨((-2650,25,590),(-250,2410,-1225),(-535,-1250,-2350)),3,0,173⟩
/-- Rotation entry 2047 in the panel certificates modulo 181. -/
noncomputable def e181x2047 : Entry := ⟨((535,-2350,-1250),(2650,590,25),(-250,1225,-2410)),3,0,174⟩
/-- Rotation entry 2048 in the panel certificates modulo 181. -/
noncomputable def e181x2048 : Entry := ⟨((-1225,2410,-250),(2350,1250,535),(590,25,-2650)),3,0,179⟩
/-- Rotation entry 2049 in the panel certificates modulo 181. -/
noncomputable def e181x2049 : Entry :=
  ⟨((-1330,2185,-910),(1610,70,-2185),(-1735,-1610,-1330)),3,0,180⟩
/-- Rotation entry 2050 in the panel certificates modulo 181. -/
noncomputable def e181x2050 : Entry := ⟨((-360,-2685,-180),(12,180,-2709),(-2691,360,12)),0,2,5⟩
/-- Rotation entry 2051 in the panel certificates modulo 181. -/
noncomputable def e181x2051 : Entry :=
  ⟨((-1467,-2280,144),(2160,-1440,-795),(-744,315,-2592)),0,2,17⟩
/-- Rotation entry 2052 in the panel certificates modulo 181. -/
noncomputable def e181x2052 : Entry := ⟨((-1620,-285,-2160),(2172,0,-1629),(171,-2700,228)),0,2,41⟩
/-- Rotation entry 2053 in the panel certificates modulo 181. -/
noncomputable def e181x2053 : Entry :=
  ⟨((-984,-2340,963),(-765,1260,2280),(-2412,555,-1116)),0,2,65⟩
/-- Rotation entry 2054 in the panel certificates modulo 181. -/
noncomputable def e181x2054 : Entry :=
  ⟨((-1524,1620,-1557),(2205,1440,-660),(432,-1635,-2124)),0,2,80⟩
/-- Rotation entry 2055 in the panel certificates modulo 181. -/
noncomputable def e181x2055 : Entry :=
  ⟨((-2205,-660,-1440),(-12,2475,-1116),(1584,-900,-2013)),0,2,81⟩
/-- Rotation entry 2056 in the panel certificates modulo 181. -/
noncomputable def e181x2056 : Entry :=
  ⟨((-1467,2160,744),(-144,795,-2592),(-2280,-1440,-315)),0,2,92⟩
/-- Rotation entry 2057 in the panel certificates modulo 181. -/
noncomputable def e181x2057 : Entry :=
  ⟨((900,-660,-2475),(957,2520,-324),(-2376,765,-1068)),0,2,103⟩
/-- Rotation entry 2058 in the panel certificates modulo 181. -/
noncomputable def e181x2058 : Entry :=
  ⟨((-2475,660,-900),(-1068,-765,2376),(-324,-2520,-957)),0,2,105⟩
/-- Rotation entry 2059 in the panel certificates modulo 181. -/
noncomputable def e181x2059 : Entry :=
  ⟨((-2475,-660,-900),(1068,-765,-2376),(324,-2520,957)),0,2,120⟩
/-- Rotation entry 2060 in the panel certificates modulo 181. -/
noncomputable def e181x2060 : Entry :=
  ⟨((-900,660,-2475),(2013,-1440,-1116),(-1584,-2205,-12)),0,2,122⟩
/-- Rotation entry 2061 in the panel certificates modulo 181. -/
noncomputable def e181x2061 : Entry :=
  ⟨((444,-1620,-2133),(2592,-285,756),(-675,-2160,1500)),0,2,130⟩
/-- Rotation entry 2062 in the panel certificates modulo 181. -/
noncomputable def e181x2062 : Entry :=
  ⟨((-1500,-2160,675),(1836,-1635,-1152),(-1323,180,-2364)),0,2,132⟩
/-- Rotation entry 2063 in the panel certificates modulo 181. -/
noncomputable def e181x2063 : Entry :=
  ⟨((-2196,1200,-1053),(-828,675,2496),(1365,2340,-180)),0,2,148⟩
/-- Rotation entry 2064 in the panel certificates modulo 181. -/
noncomputable def e181x2064 : Entry :=
  ⟨((-765,-2040,-1620),(-1848,-765,1836),(-1836,1620,-1173)),0,2,161⟩
/-- Rotation entry 2065 in the panel certificates modulo 181. -/
noncomputable def e181x2065 : Entry :=
  ⟨((-1620,2040,765),(-1173,-1620,1836),(-1836,-765,-1848)),0,2,163⟩
/-- Rotation entry 2066 in the panel certificates modulo 181. -/
noncomputable def e181x2066 : Entry :=
  ⟨((1620,-765,-2040),(612,-2280,1341),(-2091,-1260,-1188)),0,2,170⟩
/-- Rotation entry 2067 in the panel certificates modulo 181. -/
noncomputable def e181x2067 : Entry :=
  ⟨((-1755,2040,360),(1848,1755,-936),(-936,-360,-2523)),0,2,173⟩
/-- Rotation entry 2068 in the panel certificates modulo 181. -/
noncomputable def e181x2068 : Entry := ⟨((0,1629,-2172),(2715,0,0),(0,2172,1629)),0,6,0⟩
/-- Rotation entry 2069 in the panel certificates modulo 181. -/
noncomputable def e181x2069 : Entry := ⟨((660,900,-2475),(2475,660,900),(-900,2475,660)),0,0,120⟩
/-- Rotation entry 2070 in the panel certificates modulo 181. -/
noncomputable def e181x2070 : Entry :=
  ⟨((-2160,-1125,1200),(675,1200,2340),(-1500,2160,-675)),0,0,129⟩
/-- Rotation entry 2071 in the panel certificates modulo 181. -/
noncomputable def e181x2071 : Entry :=
  ⟨((-360,-765,-2580),(2040,1620,-765),(-1755,2040,-360)),0,0,171⟩
/-- Rotation entry 2072 in the panel certificates modulo 181. -/
noncomputable def e181x2072 : Entry :=
  ⟨((-2450,1090,425),(215,-550,2650),(-1150,-2425,-410)),2,0,21⟩
/-- Rotation entry 2073 in the panel certificates modulo 181. -/
noncomputable def e181x2073 : Entry :=
  ⟨((1390,-1790,-1495),(745,1990,-1690),(-2210,-455,-1510)),2,0,28⟩
/-- Rotation entry 2074 in the panel certificates modulo 181. -/
noncomputable def e181x2074 : Entry :=
  ⟨((1495,1690,-1510),(-1790,1990,455),(-1390,-745,-2210)),2,0,65⟩
/-- Rotation entry 2075 in the panel certificates modulo 181. -/
noncomputable def e181x2075 : Entry :=
  ⟨((-1250,-2375,410),(2215,-950,1250),(950,-910,-2375)),2,0,75⟩
/-- Rotation entry 2076 in the panel certificates modulo 181. -/
noncomputable def e181x2076 : Entry := ⟨((-2665,290,430),(170,2615,-710),(-490,-670,-2585)),2,0,111⟩
/-- Rotation entry 2077 in the panel certificates modulo 181. -/
noncomputable def e181x2077 : Entry := ⟨((-2650,-250,535),(25,2410,1250),(-590,1225,-2350)),2,0,143⟩
/-- Rotation entry 2078 in the panel certificates modulo 181. -/
noncomputable def e181x2078 : Entry :=
  ⟨((-2410,1250,25),(250,535,-2650),(-1225,-2350,-590)),2,0,154⟩
/-- Rotation entry 2079 in the panel certificates modulo 181. -/
noncomputable def e181x2079 : Entry :=
  ⟨((-745,1990,-1690),(2210,-455,-1510),(1390,1790,1495)),3,0,21⟩
/-- Rotation entry 2080 in the panel certificates modulo 181. -/
noncomputable def e181x2080 : Entry :=
  ⟨((-1970,1790,535),(-1865,-1930,-410),(-110,665,-2630)),3,0,64⟩
/-- Rotation entry 2081 in the panel certificates modulo 181. -/
noncomputable def e181x2081 : Entry := ⟨((-2530,985,-10),(-310,-770,2585),(935,2410,830)),3,0,75⟩
/-- Rotation entry 2082 in the panel certificates modulo 181. -/
noncomputable def e181x2082 : Entry := ⟨((-2375,410,-1250),(-950,1250,2215),(910,2375,-950)),3,0,87⟩
/-- Rotation entry 2083 in the panel certificates modulo 181. -/
noncomputable def e181x2083 : Entry := ⟨((-2585,770,310),(10,-985,2530),(-830,-2410,-935)),3,0,96⟩
/-- Rotation entry 2084 in the panel certificates modulo 181. -/
noncomputable def e181x2084 : Entry := ⟨((-2615,710,-170),(670,2585,490),(-290,-430,2665)),3,0,123⟩
/-- Rotation entry 2085 in the panel certificates modulo 181. -/
noncomputable def e181x2085 : Entry :=
  ⟨((-2135,-1510,730),(1570,-2215,10),(-590,-430,-2615)),3,0,154⟩
/-- Rotation entry 2086 in the panel certificates modulo 181. -/
noncomputable def e181x2086 : Entry :=
  ⟨((-1330,-1610,-1735),(-2185,70,1610),(-910,2185,-1330)),3,0,163⟩
/-- Rotation entry 2087 in the panel certificates modulo 181. -/
noncomputable def e181x2087 : Entry := ⟨((660,765,-2520),(-171,-2580,-828),(-2628,360,-579)),0,2,76⟩
/-- Rotation entry 2088 in the panel certificates modulo 181. -/
noncomputable def e181x2088 : Entry :=
  ⟨((-171,2580,-828),(660,-765,-2520),(-2628,-360,-579)),0,2,83⟩
/-- Rotation entry 2089 in the panel certificates modulo 181. -/
noncomputable def e181x2089 : Entry :=
  ⟨((-1260,765,-2280),(-1188,2040,1341),(2091,1620,-612)),0,2,84⟩
/-- Rotation entry 2090 in the panel certificates modulo 181. -/
noncomputable def e181x2090 : Entry :=
  ⟨((-2124,-1635,-432),(660,-1440,2205),(1557,-1620,-1524)),0,2,87⟩
/-- Rotation entry 2091 in the panel certificates modulo 181. -/
noncomputable def e181x2091 : Entry :=
  ⟨((-1341,-2040,-1188),(-2280,765,1260),(612,-1620,2091)),0,2,101⟩
/-- Rotation entry 2092 in the panel certificates modulo 181. -/
noncomputable def e181x2092 : Entry :=
  ⟨((-1323,-180,-2364),(1836,1635,-1152),(1500,-2160,-675)),0,2,111⟩
/-- Rotation entry 2093 in the panel certificates modulo 181. -/
noncomputable def e181x2093 : Entry :=
  ⟨((12,2205,-1584),(2475,-660,-900),(-1116,-1440,-2013)),0,2,121⟩
/-- Rotation entry 2094 in the panel certificates modulo 181. -/
noncomputable def e181x2094 : Entry :=
  ⟨((-2448,795,-864),(-336,1440,2277),(1125,2160,-1200)),0,2,124⟩
/-- Rotation entry 2095 in the panel certificates modulo 181. -/
noncomputable def e181x2095 : Entry := ⟨((-2403,1260,96),(396,555,2628),(-1200,-2340,675)),0,2,126⟩
/-- Rotation entry 2096 in the panel certificates modulo 181. -/
noncomputable def e181x2096 : Entry :=
  ⟨((-675,2160,-1500),(-2364,180,1323),(-1152,-1635,-1836)),0,2,131⟩
/-- Rotation entry 2097 in the panel certificates modulo 181. -/
noncomputable def e181x2097 : Entry :=
  ⟨((-2403,-1200,396),(1260,-2340,555),(-96,-675,-2628)),0,2,143⟩
/-- Rotation entry 2098 in the panel certificates modulo 181. -/
noncomputable def e181x2098 : Entry :=
  ⟨((-2340,-1260,555),(984,-765,2412),(-963,2280,1116)),0,2,151⟩
/-- Rotation entry 2099 in the panel certificates modulo 181. -/
noncomputable def e181x2099 : Entry :=
  ⟨((-583,-1330,-2294),(1706,1610,-1367),(2030,-1735,490)),2,2,52⟩
/-- Rotation entry 2100 in the panel certificates modulo 181. -/
noncomputable def e181x2100 : Entry :=
  ⟨((-1162,-250,-2441),(-1015,-2410,730),(2234,-1225,-938)),2,2,123⟩
/-- Rotation entry 2101 in the panel certificates modulo 181. -/
noncomputable def e181x2101 : Entry :=
  ⟨((-1354,-775,-2222),(-1622,-1550,1529),(1705,-2090,-310)),2,2,180⟩
/-- Rotation entry 2102 in the panel certificates modulo 181. -/
noncomputable def e181x2102 : Entry :=
  ⟨((1207,-1090,-2174),(-1550,-2215,250),(-1874,1130,-1607)),3,2,52⟩
/-- Rotation entry 2103 in the panel certificates modulo 181. -/
noncomputable def e181x2103 : Entry := ⟨((-2522,665,754),(950,910,2375),(-329,-2470,1078)),3,2,74⟩
/-- Rotation entry 2104 in the panel certificates modulo 181. -/
noncomputable def e181x2104 : Entry := ⟨((-782,2105,-1526),(70,1610,2185),(2599,590,-518)),3,2,175⟩
/-- Rotation entry 2105 in the panel certificates modulo 181. -/
noncomputable def e181x2105 : Entry :=
  ⟨((-905,-1810,1810),(2534,-905,362),(-362,-1810,-1991)),3,2,0⟩
/-- Rotation entry 2106 in the panel certificates modulo 181. -/
noncomputable def e181x2106 : Entry :=
  ⟨((-795,-1440,2160),(-2160,1620,285),(-1440,-1635,-1620)),0,0,25⟩
/-- Rotation entry 2107 in the panel certificates modulo 181. -/
noncomputable def e181x2107 : Entry :=
  ⟨((-2160,-285,1620),(795,2160,1440),(1440,-1620,1635)),0,0,28⟩
/-- Rotation entry 2108 in the panel certificates modulo 181. -/
noncomputable def e181x2108 : Entry :=
  ⟨((-1500,-2160,-675),(-2160,1125,1200),(675,-1200,2340)),0,0,110⟩
/-- Rotation entry 2109 in the panel certificates modulo 181. -/
noncomputable def e181x2109 : Entry :=
  ⟨((-2160,1500,-675),(1200,675,-2340),(1125,2160,1200)),0,0,118⟩
/-- Rotation entry 2110 in the panel certificates modulo 181. -/
noncomputable def e181x2110 : Entry :=
  ⟨((-1200,1125,2160),(675,-2160,1500),(-2340,-1200,-675)),0,0,131⟩
/-- Rotation entry 2111 in the panel certificates modulo 181. -/
noncomputable def e181x2111 : Entry :=
  ⟨((-1200,-2160,1125),(2340,-675,1200),(-675,1500,2160)),0,0,134⟩
/-- Rotation entry 2112 in the panel certificates modulo 181. -/
noncomputable def e181x2112 : Entry :=
  ⟨((-360,-1755,2040),(-765,2040,1620),(-2580,-360,-765)),0,0,164⟩
/-- Rotation entry 2113 in the panel certificates modulo 181. -/
noncomputable def e181x2113 : Entry :=
  ⟨((-1610,-2135,470),(2170,-1490,665),(265,-770,-2590)),2,0,14⟩
/-- Rotation entry 2114 in the panel certificates modulo 181. -/
noncomputable def e181x2114 : Entry :=
  ⟨((-1510,455,-2210),(1690,1990,-745),(-1495,1790,1390)),2,0,42⟩
/-- Rotation entry 2115 in the panel certificates modulo 181. -/
noncomputable def e181x2115 : Entry :=
  ⟨((-1810,-1090,1705),(-1810,1895,-710),(-905,-1610,-1990)),2,0,54⟩
/-- Rotation entry 2116 in the panel certificates modulo 181. -/
noncomputable def e181x2116 : Entry :=
  ⟨((-1390,-745,-2210),(-1790,1990,455),(1495,1690,-1510)),2,0,65⟩
/-- Rotation entry 2117 in the panel certificates modulo 181. -/
noncomputable def e181x2117 : Entry :=
  ⟨((-1865,-410,-1930),(-1970,535,1790),(110,2630,-665)),2,0,90⟩
/-- Rotation entry 2118 in the panel certificates modulo 181. -/
noncomputable def e181x2118 : Entry := ⟨((-444,675,-2592),(2133,-1500,-756),(1620,2160,285)),0,2,34⟩
/-- Rotation entry 2119 in the panel certificates modulo 181. -/
noncomputable def e181x2119 : Entry :=
  ⟨((675,-2340,-1200),(828,1365,-2196),(-2496,-180,-1053)),0,2,107⟩
/-- Rotation entry 2120 in the panel certificates modulo 181. -/
noncomputable def e181x2120 : Entry :=
  ⟨((1620,-2040,-765),(-1173,-1620,1836),(-1836,-765,-1848)),0,2,163⟩
/-- Rotation entry 2121 in the panel certificates modulo 181. -/
noncomputable def e181x2121 : Entry :=
  ⟨((1416,-2160,-837),(-1512,-1605,1584),(-1755,-360,-2040)),0,2,174⟩
/-- Rotation entry 2122 in the panel certificates modulo 181. -/
noncomputable def e181x2122 : Entry :=
  ⟨((-151,-1810,-2018),(2482,-905,626),(-1090,-1810,1705)),2,2,11⟩
/-- Rotation entry 2123 in the panel certificates modulo 181. -/
noncomputable def e181x2123 : Entry :=
  ⟨((-1200,1125,2160),(-675,2160,-1500),(-2340,-1200,-675)),0,0,131⟩
/-- Rotation entry 2124 in the panel certificates modulo 181. -/
noncomputable def e181x2124 : Entry :=
  ⟨((-2340,-555,1260),(-1365,1260,-1980),(-180,-2340,-1365)),0,0,140⟩
/-- Rotation entry 2125 in the panel certificates modulo 181. -/
noncomputable def e181x2125 : Entry :=
  ⟨((-1755,-360,-2040),(-2040,765,1620),(360,2580,-765)),0,0,174⟩
/-- Rotation entry 2126 in the panel certificates modulo 181. -/
noncomputable def e181x2126 : Entry :=
  ⟨((-2160,180,-1635),(1605,-360,-2160),(-360,-2685,180)),0,0,6⟩
/-- Rotation entry 2127 in the panel certificates modulo 181. -/
noncomputable def e181x2127 : Entry := ⟨((-285,-2700,0),(2700,-285,0),(0,0,2715)),0,0,9⟩
/-- Rotation entry 2128 in the panel certificates modulo 181. -/
noncomputable def e181x2128 : Entry :=
  ⟨((-2160,-360,-1605),(1635,-180,-2160),(-180,2685,-360)),0,0,35⟩
/-- Rotation entry 2129 in the panel certificates modulo 181. -/
noncomputable def e181x2129 : Entry := ⟨((0,-2700,-285),(2715,0,0),(0,-285,2700)),0,0,54⟩
/-- Rotation entry 2130 in the panel certificates modulo 181. -/
noncomputable def e181x2130 : Entry := ⟨((-315,-2280,1440),(960,1260,2205),(-2520,765,660)),0,0,56⟩
/-- Rotation entry 2131 in the panel certificates modulo 181. -/
noncomputable def e181x2131 : Entry :=
  ⟨((660,-2205,1440),(765,-1260,-2280),(-2520,-960,-315)),0,0,65⟩
/-- Rotation entry 2132 in the panel certificates modulo 181. -/
noncomputable def e181x2132 : Entry :=
  ⟨((1440,-2280,-315),(-660,-765,2520),(-2205,-1260,-960)),0,0,76⟩
/-- Rotation entry 2133 in the panel certificates modulo 181. -/
noncomputable def e181x2133 : Entry :=
  ⟨((-2280,-1440,-315),(-1260,2205,-960),(-765,660,2520)),0,0,92⟩
/-- Rotation entry 2134 in the panel certificates modulo 181. -/
noncomputable def e181x2134 : Entry :=
  ⟨((-1500,-675,-2160),(-2160,1200,1125),(675,2340,-1200)),0,0,128⟩
/-- Rotation entry 2135 in the panel certificates modulo 181. -/
noncomputable def e181x2135 : Entry :=
  ⟨((-675,-2160,1500),(1200,1125,2160),(-2340,1200,675)),0,0,130⟩
/-- Rotation entry 2136 in the panel certificates modulo 181. -/
noncomputable def e181x2136 : Entry :=
  ⟨((-1200,-2160,1125),(-675,1500,2160),(2340,-675,1200)),0,0,134⟩
/-- Rotation entry 2137 in the panel certificates modulo 181. -/
noncomputable def e181x2137 : Entry :=
  ⟨((-1980,-1365,1260),(-1260,2340,555),(1365,180,2340)),0,0,149⟩
/-- Rotation entry 2138 in the panel certificates modulo 181. -/
noncomputable def e181x2138 : Entry :=
  ⟨((-2040,1755,-360),(-765,-360,2580),(-1620,-2040,-765)),0,0,162⟩
/-- Rotation entry 2139 in the panel certificates modulo 181. -/
noncomputable def e181x2139 : Entry :=
  ⟨((-765,1620,-2040),(2580,765,-360),(360,-2040,-1755)),0,0,165⟩
/-- Rotation entry 2140 in the panel certificates modulo 181. -/
noncomputable def e181x2140 : Entry :=
  ⟨((-765,-2040,1620),(2580,-360,765),(360,-1755,-2040)),0,0,180⟩
/-- Rotation entry 2141 in the panel certificates modulo 181. -/
noncomputable def e181x2141 : Entry :=
  ⟨((-1090,-1810,1705),(1610,905,1990),(-1895,1810,710)),2,0,11⟩
/-- Rotation entry 2142 in the panel certificates modulo 181. -/
noncomputable def e181x2142 : Entry :=
  ⟨((-490,-2665,-170),(2585,-430,-710),(-670,290,-2615)),2,0,40⟩
/-- Rotation entry 2143 in the panel certificates modulo 181. -/
noncomputable def e181x2143 : Entry :=
  ⟨((-535,1790,-1970),(410,-1930,-1865),(-2630,-665,110)),2,0,71⟩
/-- Rotation entry 2144 in the panel certificates modulo 181. -/
noncomputable def e181x2144 : Entry := ⟨((-2585,-830,-10),(-310,935,2530),(-770,2410,-985)),2,0,136⟩
/-- Rotation entry 2145 in the panel certificates modulo 181. -/
noncomputable def e181x2145 : Entry :=
  ⟨((960,-315,-2520),(2331,-960,1008),(-1008,-2520,-69)),0,2,78⟩
/-- Rotation entry 2146 in the panel certificates modulo 181. -/
noncomputable def e181x2146 : Entry :=
  ⟨((-1125,-2160,1200),(-336,1440,2277),(2448,-795,864)),0,2,124⟩
/-- Rotation entry 2147 in the panel certificates modulo 181. -/
noncomputable def e181x2147 : Entry := ⟨((-1605,-360,2160),(2160,180,1635),(360,-2685,-180)),0,0,4⟩
/-- Rotation entry 2148 in the panel certificates modulo 181. -/
noncomputable def e181x2148 : Entry := ⟨((-2160,180,1635),(1605,-360,2160),(360,2685,180)),0,0,5⟩
/-- Rotation entry 2149 in the panel certificates modulo 181. -/
noncomputable def e181x2149 : Entry :=
  ⟨((-2160,-1635,-180),(-1605,2160,-360),(-360,180,2685)),0,0,7⟩
/-- Rotation entry 2150 in the panel certificates modulo 181. -/
noncomputable def e181x2150 : Entry := ⟨((1605,-2160,-360),(360,-180,2685),(-2160,-1635,180)),0,0,8⟩
/-- Rotation entry 2151 in the panel certificates modulo 181. -/
noncomputable def e181x2151 : Entry :=
  ⟨((-285,-1620,2160),(1620,1635,1440),(-2160,1440,795)),0,0,17⟩
/-- Rotation entry 2152 in the panel certificates modulo 181. -/
noncomputable def e181x2152 : Entry :=
  ⟨((-1620,-1635,1440),(2160,-1440,795),(285,1620,2160)),0,0,18⟩
/-- Rotation entry 2153 in the panel certificates modulo 181. -/
noncomputable def e181x2153 : Entry :=
  ⟨((-1620,1440,-1635),(-285,-2160,-1620),(-2160,-795,1440)),0,0,20⟩
/-- Rotation entry 2154 in the panel certificates modulo 181. -/
noncomputable def e181x2154 : Entry :=
  ⟨((-1440,-1620,1635),(-795,2160,1440),(2160,-285,1620)),0,0,21⟩
/-- Rotation entry 2155 in the panel certificates modulo 181. -/
noncomputable def e181x2155 : Entry :=
  ⟨((-2160,285,1620),(-795,2160,-1440),(1440,1620,1635)),0,0,22⟩
/-- Rotation entry 2156 in the panel certificates modulo 181. -/
noncomputable def e181x2156 : Entry :=
  ⟨((-795,1440,2160),(-1440,1635,-1620),(-2160,-1620,285)),0,0,23⟩
/-- Rotation entry 2157 in the panel certificates modulo 181. -/
noncomputable def e181x2157 : Entry :=
  ⟨((-1635,1620,1440),(1620,-285,2160),(-1440,-2160,795)),0,0,31⟩
/-- Rotation entry 2158 in the panel certificates modulo 181. -/
noncomputable def e181x2158 : Entry :=
  ⟨((-1620,-285,2160),(1635,1620,1440),(-1440,2160,-795)),0,0,42⟩
/-- Rotation entry 2159 in the panel certificates modulo 181. -/
noncomputable def e181x2159 : Entry := ⟨((-2715,0,0),(0,-285,-2700),(0,-2700,285)),0,0,53⟩
/-- Rotation entry 2160 in the panel certificates modulo 181. -/
noncomputable def e181x2160 : Entry := ⟨((-960,-2205,1260),(2520,-660,765),(-315,1440,2280)),0,0,60⟩
/-- Rotation entry 2161 in the panel certificates modulo 181. -/
noncomputable def e181x2161 : Entry :=
  ⟨((-960,1260,2205),(315,-2280,1440),(-2520,-765,-660)),0,0,61⟩
/-- Rotation entry 2162 in the panel certificates modulo 181. -/
noncomputable def e181x2162 : Entry :=
  ⟨((765,-2280,1260),(2520,315,-960),(-660,-1440,-2205)),0,0,64⟩
/-- Rotation entry 2163 in the panel certificates modulo 181. -/
noncomputable def e181x2163 : Entry := ⟨((-765,-2280,1260),(-660,1440,2205),(2520,-315,960)),0,0,69⟩
/-- Rotation entry 2164 in the panel certificates modulo 181. -/
noncomputable def e181x2164 : Entry :=
  ⟨((-2205,-1260,-960),(660,765,-2520),(-1440,2280,315)),0,0,76⟩
/-- Rotation entry 2165 in the panel certificates modulo 181. -/
noncomputable def e181x2165 : Entry :=
  ⟨((-2205,-960,1260),(660,-2520,-765),(1440,-315,2280)),0,0,77⟩
/-- Rotation entry 2166 in the panel certificates modulo 181. -/
noncomputable def e181x2166 : Entry := ⟨((-1260,-765,2280),(2205,660,1440),(960,-2520,-315)),0,0,81⟩
/-- Rotation entry 2167 in the panel certificates modulo 181. -/
noncomputable def e181x2167 : Entry := ⟨((-2205,660,1440),(1260,-765,2280),(960,2520,315)),0,0,84⟩
/-- Rotation entry 2168 in the panel certificates modulo 181. -/
noncomputable def e181x2168 : Entry :=
  ⟨((-2520,-960,315),(-765,1260,-2280),(-660,2205,1440)),0,0,91⟩
/-- Rotation entry 2169 in the panel certificates modulo 181. -/
noncomputable def e181x2169 : Entry :=
  ⟨((-1200,-2340,-675),(-1125,1200,-2160),(-2160,675,1500)),0,0,116⟩
/-- Rotation entry 2170 in the panel certificates modulo 181. -/
noncomputable def e181x2170 : Entry :=
  ⟨((-1200,-675,-2340),(-2160,1500,675),(-1125,-2160,1200)),0,0,124⟩
/-- Rotation entry 2171 in the panel certificates modulo 181. -/
noncomputable def e181x2171 : Entry :=
  ⟨((1125,-2160,1200),(1200,-675,-2340),(-2160,-1500,-675)),0,0,125⟩
/-- Rotation entry 2172 in the panel certificates modulo 181. -/
noncomputable def e181x2172 : Entry :=
  ⟨((-555,-1260,2340),(-2340,1365,180),(-1260,-1980,-1365)),0,0,136⟩
/-- Rotation entry 2173 in the panel certificates modulo 181. -/
noncomputable def e181x2173 : Entry :=
  ⟨((-1260,555,2340),(-1980,1260,-1365),(-1365,-2340,-180)),0,0,146⟩
/-- Rotation entry 2174 in the panel certificates modulo 181. -/
noncomputable def e181x2174 : Entry :=
  ⟨((-2340,180,1365),(-555,2340,-1260),(1260,1365,1980)),0,0,156⟩
/-- Rotation entry 2175 in the panel certificates modulo 181. -/
noncomputable def e181x2175 : Entry :=
  ⟨((-765,-360,2580),(-2040,1755,-360),(-1620,-2040,-765)),0,0,162⟩
/-- Rotation entry 2176 in the panel certificates modulo 181. -/
noncomputable def e181x2176 : Entry :=
  ⟨((-2040,-360,1755),(-765,2580,-360),(-1620,-765,-2040)),0,0,167⟩
/-- Rotation entry 2177 in the panel certificates modulo 181. -/
noncomputable def e181x2177 : Entry :=
  ⟨((-2040,-1755,-360),(-1620,2040,-765),(-765,360,2580)),0,0,169⟩
/-- Rotation entry 2178 in the panel certificates modulo 181. -/
noncomputable def e181x2178 : Entry :=
  ⟨((-2040,1620,-765),(360,-765,-2580),(-1755,-2040,360)),0,0,178⟩
/-- Rotation entry 2179 in the panel certificates modulo 181. -/
noncomputable def e181x2179 : Entry :=
  ⟨((-765,-2040,1620),(2580,-360,765),(-360,1755,2040)),0,0,180⟩
/-- Rotation entry 2180 in the panel certificates modulo 181. -/
noncomputable def e181x2180 : Entry :=
  ⟨((-2580,-765,-360),(-360,2040,-1755),(765,-1620,-2040)),0,0,182⟩
/-- Rotation entry 2181 in the panel certificates modulo 181. -/
noncomputable def e181x2181 : Entry :=
  ⟨((-1990,1610,-905),(1705,1090,-1810),(-710,-1895,-1810)),2,0,12⟩
/-- Rotation entry 2182 in the panel certificates modulo 181. -/
noncomputable def e181x2182 : Entry :=
  ⟨((-1150,410,2425),(-215,2650,-550),(-2450,-425,-1090)),2,0,26⟩
/-- Rotation entry 2183 in the panel certificates modulo 181. -/
noncomputable def e181x2183 : Entry := ⟨((410,-2425,1150),(2650,550,215),(425,-1090,-2450)),2,0,41⟩
/-- Rotation entry 2184 in the panel certificates modulo 181. -/
noncomputable def e181x2184 : Entry :=
  ⟨((-250,-2215,-1550),(-775,1550,-2090),(2590,250,-775)),2,0,43⟩
/-- Rotation entry 2185 in the panel certificates modulo 181. -/
noncomputable def e181x2185 : Entry := ⟨((-2135,1570,590),(1510,2215,-430),(-730,-10,-2615)),2,0,79⟩
/-- Rotation entry 2186 in the panel certificates modulo 181. -/
noncomputable def e181x2186 : Entry :=
  ⟨((-950,-1250,-2215),(2375,410,-1250),(910,-2375,950)),2,0,94⟩
/-- Rotation entry 2187 in the panel certificates modulo 181. -/
noncomputable def e181x2187 : Entry := ⟨((-2585,670,-490),(710,2615,-170),(430,-290,-2665)),2,0,109⟩
/-- Rotation entry 2188 in the panel certificates modulo 181. -/
noncomputable def e181x2188 : Entry :=
  ⟨((-2410,-730,1015),(535,1390,2270),(1130,-2215,1090)),2,0,113⟩
/-- Rotation entry 2189 in the panel certificates modulo 181. -/
noncomputable def e181x2189 : Entry :=
  ⟨((-1865,1510,-1270),(-830,985,2390),(-1790,-2030,215)),2,0,117⟩
/-- Rotation entry 2190 in the panel certificates modulo 181. -/
noncomputable def e181x2190 : Entry :=
  ⟨((-730,-1015,2410),(2215,1090,1130),(1390,-2270,-535)),2,0,132⟩
/-- Rotation entry 2191 in the panel certificates modulo 181. -/
noncomputable def e181x2191 : Entry := ⟨((590,-2350,1225),(2650,535,-250),(25,-1250,-2410)),2,0,148⟩
/-- Rotation entry 2192 in the panel certificates modulo 181. -/
noncomputable def e181x2192 : Entry := ⟨((-1225,-250,2410),(2350,535,1250),(590,-2650,25)),2,0,161⟩
/-- Rotation entry 2193 in the panel certificates modulo 181. -/
noncomputable def e181x2193 : Entry :=
  ⟨((-1330,-910,2185),(1610,-2185,70),(-1735,-1330,-1610)),2,0,165⟩
/-- Rotation entry 2194 in the panel certificates modulo 181. -/
noncomputable def e181x2194 : Entry := ⟨((535,-1250,-2350),(2650,25,590),(-250,-2410,1225)),2,0,176⟩
/-- Rotation entry 2195 in the panel certificates modulo 181. -/
noncomputable def e181x2195 : Entry :=
  ⟨((490,-2470,1015),(1735,-490,-2030),(-2030,-1015,-1490)),3,0,2⟩
/-- Rotation entry 2196 in the panel certificates modulo 181. -/
noncomputable def e181x2196 : Entry :=
  ⟨((1090,-1705,1810),(-1895,710,1810),(-1610,-1990,-905)),3,0,12⟩
/-- Rotation entry 2197 in the panel certificates modulo 181. -/
noncomputable def e181x2197 : Entry :=
  ⟨((1390,-1495,-1790),(745,-1690,1990),(-2210,-1510,-455)),3,0,26⟩
/-- Rotation entry 2198 in the panel certificates modulo 181. -/
noncomputable def e181x2198 : Entry :=
  ⟨((-775,-2090,1550),(-250,-1550,-2215),(-2590,775,-250)),3,0,36⟩
/-- Rotation entry 2199 in the panel certificates modulo 181. -/
noncomputable def e181x2199 : Entry :=
  ⟨((470,-1610,2135),(2590,-265,-770),(-665,-2170,-1490)),3,0,41⟩
/-- Rotation entry 2200 in the panel certificates modulo 181. -/
noncomputable def e181x2200 : Entry := ⟨((10,-2530,985),(-830,935,2410),(-2585,-310,-770)),3,0,59⟩
/-- Rotation entry 2201 in the panel certificates modulo 181. -/
noncomputable def e181x2201 : Entry :=
  ⟨((-1990,-455,1790),(745,2210,1390),(-1690,1510,-1495)),3,0,71⟩
/-- Rotation entry 2202 in the panel certificates modulo 181. -/
noncomputable def e181x2202 : Entry :=
  ⟨((-410,-1930,-1865),(535,1790,-1970),(-2630,665,-110)),3,0,78⟩
/-- Rotation entry 2203 in the panel certificates modulo 181. -/
noncomputable def e181x2203 : Entry :=
  ⟨((-1255,-1790,1610),(290,1690,2105),(2390,-1145,590)),3,0,79⟩
/-- Rotation entry 2204 in the panel certificates modulo 181. -/
noncomputable def e181x2204 : Entry := ⟨((-310,-2585,770),(2530,-10,985),(935,-830,-2410)),3,0,80⟩
/-- Rotation entry 2205 in the panel certificates modulo 181. -/
noncomputable def e181x2205 : Entry := ⟨((-2410,-935,830),(770,310,2585),(-985,2530,-10)),3,0,90⟩
/-- Rotation entry 2206 in the panel certificates modulo 181. -/
noncomputable def e181x2206 : Entry :=
  ⟨((-2030,-985,1510),(-1790,830,-1865),(215,-2390,-1270)),3,0,103⟩
/-- Rotation entry 2207 in the panel certificates modulo 181. -/
noncomputable def e181x2207 : Entry :=
  ⟨((-1130,-2215,1090),(2410,-730,1015),(535,-1390,-2270)),3,0,108⟩
/-- Rotation entry 2208 in the panel certificates modulo 181. -/
noncomputable def e181x2208 : Entry :=
  ⟨((-985,-830,2390),(2030,-1790,215),(-1510,-1865,-1270)),3,0,109⟩
/-- Rotation entry 2209 in the panel certificates modulo 181. -/
noncomputable def e181x2209 : Entry :=
  ⟨((-2135,1490,-770),(1610,2170,-265),(470,-665,-2590)),3,0,113⟩
/-- Rotation entry 2210 in the panel certificates modulo 181. -/
noncomputable def e181x2210 : Entry := ⟨((215,-1790,2030),(1270,1865,1510),(-2390,830,985)),3,0,132⟩
/-- Rotation entry 2211 in the panel certificates modulo 181. -/
noncomputable def e181x2211 : Entry :=
  ⟨((-1330,-1610,-1735),(-910,2185,-1330),(-2185,70,1610)),3,0,163⟩
/-- Rotation entry 2212 in the panel certificates modulo 181. -/
noncomputable def e181x2212 : Entry :=
  ⟨((-1610,-1330,1735),(-2185,910,-1330),(70,-2185,-1610)),3,0,176⟩
/-- Rotation entry 2213 in the panel certificates modulo 181. -/
noncomputable def e181x2213 : Entry := ⟨((-360,-180,-2685),(12,-2709,180),(-2691,12,360)),0,1,2⟩
/-- Rotation entry 2214 in the panel certificates modulo 181. -/
noncomputable def e181x2214 : Entry :=
  ⟨((-1467,144,-2280),(2160,-795,-1440),(-744,-2592,315)),0,1,14⟩
/-- Rotation entry 2215 in the panel certificates modulo 181. -/
noncomputable def e181x2215 : Entry := ⟨((-1620,-2160,-285),(2172,-1629,0),(171,228,-2700)),0,1,34⟩
/-- Rotation entry 2216 in the panel certificates modulo 181. -/
noncomputable def e181x2216 : Entry :=
  ⟨((-1467,744,2160),(-144,-2592,795),(-2280,-315,-1440)),0,1,63⟩
/-- Rotation entry 2217 in the panel certificates modulo 181. -/
noncomputable def e181x2217 : Entry :=
  ⟨((-1524,-1557,1620),(2205,-660,1440),(432,-2124,-1635)),0,1,74⟩
/-- Rotation entry 2218 in the panel certificates modulo 181. -/
noncomputable def e181x2218 : Entry :=
  ⟨((-2205,-1440,-660),(-12,-1116,2475),(1584,-2013,-900)),0,1,78⟩
/-- Rotation entry 2219 in the panel certificates modulo 181. -/
noncomputable def e181x2219 : Entry :=
  ⟨((-984,963,-2340),(-765,2280,1260),(-2412,-1116,555)),0,1,94⟩
/-- Rotation entry 2220 in the panel certificates modulo 181. -/
noncomputable def e181x2220 : Entry :=
  ⟨((-2475,-900,-660),(1068,-2376,-765),(324,957,-2520)),0,1,103⟩
/-- Rotation entry 2221 in the panel certificates modulo 181. -/
noncomputable def e181x2221 : Entry :=
  ⟨((-900,-2475,660),(2013,-1116,-1440),(-1584,-12,-2205)),0,1,105⟩
/-- Rotation entry 2222 in the panel certificates modulo 181. -/
noncomputable def e181x2222 : Entry :=
  ⟨((-1500,675,-2160),(1836,-1152,-1635),(-1323,-2364,180)),0,1,107⟩
/-- Rotation entry 2223 in the panel certificates modulo 181. -/
noncomputable def e181x2223 : Entry :=
  ⟨((444,-2133,-1620),(2592,756,-285),(-675,1500,-2160)),0,1,108⟩
/-- Rotation entry 2224 in the panel certificates modulo 181. -/
noncomputable def e181x2224 : Entry :=
  ⟨((900,-2475,-660),(957,-324,2520),(-2376,-1068,765)),0,1,120⟩
/-- Rotation entry 2225 in the panel certificates modulo 181. -/
noncomputable def e181x2225 : Entry :=
  ⟨((-2475,-900,660),(-1068,2376,-765),(-324,-957,-2520)),0,1,122⟩
/-- Rotation entry 2226 in the panel certificates modulo 181. -/
noncomputable def e181x2226 : Entry :=
  ⟨((-2196,-1053,1200),(-828,2496,675),(1365,-180,2340)),0,1,142⟩
/-- Rotation entry 2227 in the panel certificates modulo 181. -/
noncomputable def e181x2227 : Entry :=
  ⟨((1620,-2040,-765),(612,1341,-2280),(-2091,-1188,-1260)),0,1,163⟩
/-- Rotation entry 2228 in the panel certificates modulo 181. -/
noncomputable def e181x2228 : Entry :=
  ⟨((-1620,765,2040),(-1173,1836,-1620),(-1836,-1848,-765)),0,1,170⟩
/-- Rotation entry 2229 in the panel certificates modulo 181. -/
noncomputable def e181x2229 : Entry :=
  ⟨((-1755,360,2040),(1848,-936,1755),(-936,-2523,-360)),0,1,175⟩
/-- Rotation entry 2230 in the panel certificates modulo 181. -/
noncomputable def e181x2230 : Entry :=
  ⟨((-765,-1620,-2040),(1836,1173,-1620),(1848,-1836,765)),0,1,179⟩
/-- Rotation entry 2231 in the panel certificates modulo 181. -/
noncomputable def e181x2231 : Entry :=
  ⟨((-905,1810,-1810),(2534,362,-905),(-362,-1991,-1810)),2,1,0⟩
/-- Rotation entry 2232 in the panel certificates modulo 181. -/
noncomputable def e181x2232 : Entry := ⟨((-2700,0,-285),(285,0,-2700),(0,-2715,0)),0,0,11⟩
/-- Rotation entry 2233 in the panel certificates modulo 181. -/
noncomputable def e181x2233 : Entry :=
  ⟨((-1200,1125,-2160),(2340,1200,-675),(-675,2160,1500)),0,0,109⟩
/-- Rotation entry 2234 in the panel certificates modulo 181. -/
noncomputable def e181x2234 : Entry :=
  ⟨((-2450,425,1090),(215,2650,-550),(-1150,-410,-2425)),3,0,23⟩
/-- Rotation entry 2235 in the panel certificates modulo 181. -/
noncomputable def e181x2235 : Entry :=
  ⟨((-775,-2090,1550),(-2590,775,-250),(-250,-1550,-2215)),3,0,36⟩
/-- Rotation entry 2236 in the panel certificates modulo 181. -/
noncomputable def e181x2236 : Entry :=
  ⟨((-1510,-2210,455),(1690,-745,1990),(-1495,1390,1790)),3,0,40⟩
/-- Rotation entry 2237 in the panel certificates modulo 181. -/
noncomputable def e181x2237 : Entry :=
  ⟨((-1810,1705,-1090),(-1810,-710,1895),(-905,-1990,-1610)),3,0,53⟩
/-- Rotation entry 2238 in the panel certificates modulo 181. -/
noncomputable def e181x2238 : Entry :=
  ⟨((-1865,-1930,-410),(-110,665,-2630),(1970,-1790,-535)),3,0,64⟩
/-- Rotation entry 2239 in the panel certificates modulo 181. -/
noncomputable def e181x2239 : Entry :=
  ⟨((-1390,-2210,-745),(-1790,455,1990),(1495,-1510,1690)),3,0,94⟩
/-- Rotation entry 2240 in the panel certificates modulo 181. -/
noncomputable def e181x2240 : Entry :=
  ⟨((-1620,-285,-2160),(2133,-756,-1500),(444,2592,-675)),0,1,41⟩
/-- Rotation entry 2241 in the panel certificates modulo 181. -/
noncomputable def e181x2241 : Entry :=
  ⟨((-2448,-864,795),(-336,2277,1440),(1125,-1200,2160)),0,1,116⟩
/-- Rotation entry 2242 in the panel certificates modulo 181. -/
noncomputable def e181x2242 : Entry :=
  ⟨((675,-1200,-2340),(828,-2196,1365),(-2496,-1053,-180)),0,1,132⟩
/-- Rotation entry 2243 in the panel certificates modulo 181. -/
noncomputable def e181x2243 : Entry :=
  ⟨((1620,-765,-2040),(-1173,1836,-1620),(-1836,-1848,-765)),0,1,170⟩
/-- Rotation entry 2244 in the panel certificates modulo 181. -/
noncomputable def e181x2244 : Entry :=
  ⟨((1416,-837,-2160),(-1512,1584,-1605),(-1755,-2040,-360)),0,1,176⟩
/-- Rotation entry 2245 in the panel certificates modulo 181. -/
noncomputable def e181x2245 : Entry :=
  ⟨((-151,-2018,-1810),(2482,626,-905),(-1090,1705,-1810)),3,1,12⟩
/-- Rotation entry 2246 in the panel certificates modulo 181. -/
noncomputable def e181x2246 : Entry :=
  ⟨((660,1440,-2205),(765,-2280,-1260),(-2520,-315,-960)),0,0,94⟩
/-- Rotation entry 2247 in the panel certificates modulo 181. -/
noncomputable def e181x2247 : Entry :=
  ⟨((-1200,2160,1125),(-675,-1500,2160),(-2340,-675,-1200)),0,0,113⟩
/-- Rotation entry 2248 in the panel certificates modulo 181. -/
noncomputable def e181x2248 : Entry :=
  ⟨((-1755,-2040,-360),(-2040,1620,765),(360,-765,2580)),0,0,176⟩
/-- Rotation entry 2249 in the panel certificates modulo 181. -/
noncomputable def e181x2249 : Entry :=
  ⟨((-1090,1705,-1810),(1610,1990,905),(-1895,710,1810)),3,0,12⟩
/-- Rotation entry 2250 in the panel certificates modulo 181. -/
noncomputable def e181x2250 : Entry :=
  ⟨((-490,-170,-2665),(2585,-710,-430),(-670,-2615,290)),3,0,42⟩
/-- Rotation entry 2251 in the panel certificates modulo 181. -/
noncomputable def e181x2251 : Entry := ⟨((-2585,-10,-830),(-310,2530,935),(-770,-985,2410)),3,0,156⟩
/-- Rotation entry 2252 in the panel certificates modulo 181. -/
noncomputable def e181x2252 : Entry :=
  ⟨((960,-2520,-315),(2331,1008,-960),(-1008,-69,-2520)),0,1,81⟩
/-- Rotation entry 2253 in the panel certificates modulo 181. -/
noncomputable def e181x2253 : Entry :=
  ⟨((-1125,1200,-2160),(-336,2277,1440),(2448,864,-795)),0,1,116⟩
/-- Rotation entry 2254 in the panel certificates modulo 181. -/
noncomputable def e181x2254 : Entry := ⟨((0,-2172,1629),(2715,0,0),(0,1629,2172)),0,5,0⟩
/-- Rotation entry 2255 in the panel certificates modulo 181. -/
noncomputable def e181x2255 : Entry :=
  ⟨((-1440,-1620,-1635),(795,-2160,1440),(-2160,285,1620)),0,0,22⟩
/-- Rotation entry 2256 in the panel certificates modulo 181. -/
noncomputable def e181x2256 : Entry := ⟨((-2205,660,1440),(960,2520,315),(1260,-765,2280)),0,0,84⟩
/-- Rotation entry 2257 in the panel certificates modulo 181. -/
noncomputable def e181x2257 : Entry := ⟨((660,-2475,900),(2475,900,660),(-900,660,2475)),0,0,103⟩
/-- Rotation entry 2258 in the panel certificates modulo 181. -/
noncomputable def e181x2258 : Entry :=
  ⟨((-2160,1200,-1125),(675,2340,1200),(-1500,-675,2160)),0,0,114⟩
/-- Rotation entry 2259 in the panel certificates modulo 181. -/
noncomputable def e181x2259 : Entry :=
  ⟨((-2160,1200,1125),(-1500,-675,-2160),(-675,-2340,1200)),0,0,128⟩
/-- Rotation entry 2260 in the panel certificates modulo 181. -/
noncomputable def e181x2260 : Entry :=
  ⟨((360,-2580,-765),(1755,-360,2040),(-2040,-765,1620)),0,0,172⟩
/-- Rotation entry 2261 in the panel certificates modulo 181. -/
noncomputable def e181x2261 : Entry :=
  ⟨((-1755,-360,-2040),(-2040,765,1620),(-360,-2580,765)),0,0,174⟩
/-- Rotation entry 2262 in the panel certificates modulo 181. -/
noncomputable def e181x2262 : Entry :=
  ⟨((-360,-2580,-765),(2040,-765,1620),(-1755,-360,2040)),0,0,177⟩
/-- Rotation entry 2263 in the panel certificates modulo 181. -/
noncomputable def e181x2263 : Entry :=
  ⟨((-745,-1690,1990),(2210,-1510,-455),(1390,1495,1790)),2,0,23⟩
/-- Rotation entry 2264 in the panel certificates modulo 181. -/
noncomputable def e181x2264 : Entry := ⟨((-2585,310,770),(10,2530,-985),(-830,-935,-2410)),2,0,58⟩
/-- Rotation entry 2265 in the panel certificates modulo 181. -/
noncomputable def e181x2265 : Entry :=
  ⟨((-590,-2390,1145),(-1610,1255,1790),(-2105,-290,-1690)),2,0,67⟩
/-- Rotation entry 2266 in the panel certificates modulo 181. -/
noncomputable def e181x2266 : Entry := ⟨((-2375,-1250,410),(-950,2215,1250),(910,-950,2375)),2,0,68⟩
/-- Rotation entry 2267 in the panel certificates modulo 181. -/
noncomputable def e181x2267 : Entry := ⟨((-2530,-10,985),(-310,2585,-770),(935,830,2410)),2,0,85⟩
/-- Rotation entry 2268 in the panel certificates modulo 181. -/
noncomputable def e181x2268 : Entry :=
  ⟨((-1970,535,1790),(-1865,-410,-1930),(-110,-2630,665)),2,0,90⟩
/-- Rotation entry 2269 in the panel certificates modulo 181. -/
noncomputable def e181x2269 : Entry := ⟨((-2615,-170,710),(670,490,2585),(-290,2665,-430)),2,0,118⟩
/-- Rotation entry 2270 in the panel certificates modulo 181. -/
noncomputable def e181x2270 : Entry :=
  ⟨((-2135,730,-1510),(1570,10,-2215),(-590,-2615,-430)),2,0,141⟩
/-- Rotation entry 2271 in the panel certificates modulo 181. -/
noncomputable def e181x2271 : Entry :=
  ⟨((-1330,-1735,-1610),(-2185,1610,70),(-910,-1330,2185)),2,0,170⟩
/-- Rotation entry 2272 in the panel certificates modulo 181. -/
noncomputable def e181x2272 : Entry :=
  ⟨((950,-2375,-910),(2215,1250,-950),(-1250,410,-2375)),3,0,85⟩
/-- Rotation entry 2273 in the panel certificates modulo 181. -/
noncomputable def e181x2273 : Entry :=
  ⟨((1495,-1510,1690),(-1790,455,1990),(-1390,-2210,-745)),3,0,94⟩
/-- Rotation entry 2274 in the panel certificates modulo 181. -/
noncomputable def e181x2274 : Entry := ⟨((-2665,430,290),(170,-710,2615),(-490,-2585,-670)),3,0,133⟩
/-- Rotation entry 2275 in the panel certificates modulo 181. -/
noncomputable def e181x2275 : Entry :=
  ⟨((-2410,25,1250),(250,-2650,535),(-1225,-590,-2350)),3,0,141⟩
/-- Rotation entry 2276 in the panel certificates modulo 181. -/
noncomputable def e181x2276 : Entry := ⟨((830,-2585,-10),(2410,770,985),(935,310,-2530)),3,0,148⟩
/-- Rotation entry 2277 in the panel certificates modulo 181. -/
noncomputable def e181x2277 : Entry := ⟨((-2650,535,-250),(25,1250,2410),(-590,-2350,1225)),3,0,153⟩
/-- Rotation entry 2278 in the panel certificates modulo 181. -/
noncomputable def e181x2278 : Entry :=
  ⟨((-1341,-1188,-2040),(-2280,1260,765),(612,2091,-1620)),0,1,59⟩
/-- Rotation entry 2279 in the panel certificates modulo 181. -/
noncomputable def e181x2279 : Entry :=
  ⟨((-660,-2205,1440),(1557,-1524,-1620),(-2124,-432,-1635)),0,1,68⟩
/-- Rotation entry 2280 in the panel certificates modulo 181. -/
noncomputable def e181x2280 : Entry :=
  ⟨((-1260,-2280,765),(-1188,1341,2040),(2091,-612,1620)),0,1,71⟩
/-- Rotation entry 2281 in the panel certificates modulo 181. -/
noncomputable def e181x2281 : Entry :=
  ⟨((-171,-828,2580),(660,-2520,-765),(-2628,-579,-360)),0,1,77⟩
/-- Rotation entry 2282 in the panel certificates modulo 181. -/
noncomputable def e181x2282 : Entry :=
  ⟨((-2628,-579,360),(-660,2520,-765),(-171,-828,-2580)),0,1,79⟩
/-- Rotation entry 2283 in the panel certificates modulo 181. -/
noncomputable def e181x2283 : Entry :=
  ⟨((-1116,-2013,-1440),(-12,1584,-2205),(2475,-900,-660)),0,1,106⟩
/-- Rotation entry 2284 in the panel certificates modulo 181. -/
noncomputable def e181x2284 : Entry :=
  ⟨((-675,-1500,2160),(-2364,1323,180),(-1152,-1836,-1635)),0,1,113⟩
/-- Rotation entry 2285 in the panel certificates modulo 181. -/
noncomputable def e181x2285 : Entry :=
  ⟨((-2403,96,1260),(1200,-675,2340),(-396,-2628,-555)),0,1,115⟩
/-- Rotation entry 2286 in the panel certificates modulo 181. -/
noncomputable def e181x2286 : Entry :=
  ⟨((-1323,-2364,-180),(1836,-1152,1635),(1500,-675,-2160)),0,1,133⟩
/-- Rotation entry 2287 in the panel certificates modulo 181. -/
noncomputable def e181x2287 : Entry :=
  ⟨((-2340,555,-1260),(984,2412,-765),(-963,1116,2280)),0,1,145⟩
/-- Rotation entry 2288 in the panel certificates modulo 181. -/
noncomputable def e181x2288 : Entry :=
  ⟨((-2403,396,-1200),(1260,555,-2340),(-96,-2628,-675)),0,1,153⟩
/-- Rotation entry 2289 in the panel certificates modulo 181. -/
noncomputable def e181x2289 : Entry :=
  ⟨((1207,-2174,-1090),(-1550,250,-2215),(-1874,-1607,1130)),2,1,50⟩
/-- Rotation entry 2290 in the panel certificates modulo 181. -/
noncomputable def e181x2290 : Entry := ⟨((-2522,754,665),(950,2375,910),(-329,1078,-2470)),2,1,80⟩
/-- Rotation entry 2291 in the panel certificates modulo 181. -/
noncomputable def e181x2291 : Entry :=
  ⟨((-70,-2185,-1610),(-782,-1526,2105),(-2599,518,-590)),2,1,173⟩
/-- Rotation entry 2292 in the panel certificates modulo 181. -/
noncomputable def e181x2292 : Entry :=
  ⟨((-583,-2294,-1330),(1706,-1367,1610),(2030,490,-1735)),3,1,50⟩
/-- Rotation entry 2293 in the panel certificates modulo 181. -/
noncomputable def e181x2293 : Entry :=
  ⟨((-1162,-2441,-250),(-1015,730,-2410),(2234,-938,-1225)),3,1,118⟩
/-- Rotation entry 2294 in the panel certificates modulo 181. -/
noncomputable def e181x2294 : Entry :=
  ⟨((-1354,-2222,-775),(-1622,1529,-1550),(1705,-310,-2090)),3,1,165⟩
/-- Rotation entry 2295 in the panel certificates modulo 181. -/
noncomputable def e181x2295 : Entry := ⟨((1629,2172,0),(0,0,-2715),(-2172,1629,0)),0,1,0⟩
/-- Rotation entry 2296 in the panel certificates modulo 181. -/
noncomputable def e181x2296 : Entry := ⟨((1629,0,2172),(0,-2715,0),(-2172,0,1629)),0,2,0⟩
/-- Rotation entry 2297 in the panel certificates modulo 181. -/
noncomputable def e181x2297 : Entry := ⟨((2172,0,1629),(1629,0,-2172),(0,-2715,0)),0,3,0⟩
/-- Rotation entry 2298 in the panel certificates modulo 181. -/
noncomputable def e181x2298 : Entry := ⟨((-1629,2172,0),(0,0,-2715),(2172,1629,0)),0,4,0⟩
/-- Rotation entry 2299 in the panel certificates modulo 181. -/
noncomputable def e181x2299 : Entry := ⟨((905,-362,2534),(1810,-1810,-905),(1810,1991,-362)),3,5,0⟩
/-- Rotation entry 2300 in the panel certificates modulo 181. -/
noncomputable def e181x2300 : Entry := ⟨((1810,905,-1810),(1810,362,1991),(-905,2534,362)),4,5,0⟩
/-- Rotation entry 2301 in the panel certificates modulo 181. -/
noncomputable def e181x2301 : Entry :=
  ⟨((-360,2685,-180),(-1605,-360,-2160),(-2160,-180,1635)),0,0,3⟩
/-- Rotation entry 2302 in the panel certificates modulo 181. -/
noncomputable def e181x2302 : Entry := ⟨((360,2685,-180),(1605,-360,-2160),(2160,-180,1635)),0,0,6⟩
/-- Rotation entry 2303 in the panel certificates modulo 181. -/
noncomputable def e181x2303 : Entry := ⟨((360,-180,2685),(1605,-2160,-360),(2160,1635,-180)),0,0,8⟩
/-- Rotation entry 2304 in the panel certificates modulo 181. -/
noncomputable def e181x2304 : Entry := ⟨((285,2700,0),(0,0,-2715),(2700,-285,0)),0,0,9⟩
/-- Rotation entry 2305 in the panel certificates modulo 181. -/
noncomputable def e181x2305 : Entry := ⟨((285,0,2700),(0,-2715,0),(2700,0,-285)),0,0,10⟩
/-- Rotation entry 2306 in the panel certificates modulo 181. -/
noncomputable def e181x2306 : Entry := ⟨((-285,2700,0),(0,0,-2715),(-2700,-285,0)),0,0,12⟩
/-- Rotation entry 2307 in the panel certificates modulo 181. -/
noncomputable def e181x2307 : Entry := ⟨((2160,1620,285),(795,-1440,2160),(-1440,1635,1620)),0,0,24⟩
/-- Rotation entry 2308 in the panel certificates modulo 181. -/
noncomputable def e181x2308 : Entry :=
  ⟨((-2160,1620,285),(-795,-1440,2160),(1440,1635,1620)),0,0,25⟩
/-- Rotation entry 2309 in the panel certificates modulo 181. -/
noncomputable def e181x2309 : Entry :=
  ⟨((795,1440,2160),(-2160,1620,-285),(-1440,-1635,1620)),0,0,26⟩
/-- Rotation entry 2310 in the panel certificates modulo 181. -/
noncomputable def e181x2310 : Entry :=
  ⟨((795,2160,1440),(-2160,-285,1620),(-1440,1620,-1635)),0,0,28⟩
/-- Rotation entry 2311 in the panel certificates modulo 181. -/
noncomputable def e181x2311 : Entry := ⟨((180,360,2685),(-2160,-1605,360),(1635,-2160,180)),0,0,30⟩
/-- Rotation entry 2312 in the panel certificates modulo 181. -/
noncomputable def e181x2312 : Entry :=
  ⟨((-1620,285,2160),(-1635,1620,-1440),(1440,2160,795)),0,0,32⟩
/-- Rotation entry 2313 in the panel certificates modulo 181. -/
noncomputable def e181x2313 : Entry :=
  ⟨((1440,-795,2160),(-1620,-2160,285),(-1635,1440,1620)),0,0,33⟩
/-- Rotation entry 2314 in the panel certificates modulo 181. -/
noncomputable def e181x2314 : Entry :=
  ⟨((1620,2160,285),(1440,-795,-2160),(-1635,1440,-1620)),0,0,34⟩
/-- Rotation entry 2315 in the panel certificates modulo 181. -/
noncomputable def e181x2315 : Entry := ⟨((-180,2685,360),(2160,360,-1605),(1635,-180,2160)),0,0,36⟩
/-- Rotation entry 2316 in the panel certificates modulo 181. -/
noncomputable def e181x2316 : Entry := ⟨((180,2685,360),(-2160,360,-1605),(1635,180,-2160)),0,0,37⟩
/-- Rotation entry 2317 in the panel certificates modulo 181. -/
noncomputable def e181x2317 : Entry :=
  ⟨((-1620,2160,285),(-1635,-1440,1620),(1440,795,2160)),0,0,39⟩
/-- Rotation entry 2318 in the panel certificates modulo 181. -/
noncomputable def e181x2318 : Entry :=
  ⟨((1620,285,2160),(1440,-2160,-795),(-1635,-1620,1440)),0,0,41⟩
/-- Rotation entry 2319 in the panel certificates modulo 181. -/
noncomputable def e181x2319 : Entry := ⟨((-180,360,2685),(2160,-1605,360),(1635,2160,-180)),0,0,43⟩
/-- Rotation entry 2320 in the panel certificates modulo 181. -/
noncomputable def e181x2320 : Entry :=
  ⟨((180,-360,2685),(-1635,-2160,-180),(2160,-1605,-360)),0,0,44⟩
/-- Rotation entry 2321 in the panel certificates modulo 181. -/
noncomputable def e181x2321 : Entry :=
  ⟨((2685,-360,-180),(-360,-1605,-2160),(180,2160,-1635)),0,0,45⟩
/-- Rotation entry 2322 in the panel certificates modulo 181. -/
noncomputable def e181x2322 : Entry :=
  ⟨((2685,-360,180),(-180,-2160,-1635),(360,1605,-2160)),0,0,46⟩
/-- Rotation entry 2323 in the panel certificates modulo 181. -/
noncomputable def e181x2323 : Entry :=
  ⟨((2685,-180,-360),(-360,-2160,-1605),(180,-1635,2160)),0,0,47⟩
/-- Rotation entry 2324 in the panel certificates modulo 181. -/
noncomputable def e181x2324 : Entry := ⟨((-180,1635,2160),(-2685,180,-360),(360,2160,-1605)),0,0,48⟩
/-- Rotation entry 2325 in the panel certificates modulo 181. -/
noncomputable def e181x2325 : Entry :=
  ⟨((2685,180,-360),(-180,-1635,-2160),(360,-2160,1605)),0,0,49⟩
/-- Rotation entry 2326 in the panel certificates modulo 181. -/
noncomputable def e181x2326 : Entry := ⟨((-180,2160,1635),(-2685,-360,180),(360,-1605,2160)),0,0,51⟩
/-- Rotation entry 2327 in the panel certificates modulo 181. -/
noncomputable def e181x2327 : Entry :=
  ⟨((-180,2160,-1635),(-2685,-360,-180),(-360,1605,2160)),0,0,52⟩
/-- Rotation entry 2328 in the panel certificates modulo 181. -/
noncomputable def e181x2328 : Entry :=
  ⟨((2280,-765,1260),(-315,-2520,-960),(-1440,-660,2205)),0,0,55⟩
/-- Rotation entry 2329 in the panel certificates modulo 181. -/
noncomputable def e181x2329 : Entry := ⟨((-1440,2205,660),(315,960,-2520),(2280,1260,765)),0,0,58⟩
/-- Rotation entry 2330 in the panel certificates modulo 181. -/
noncomputable def e181x2330 : Entry := ⟨((1440,2205,660),(-315,960,-2520),(-2280,1260,765)),0,0,59⟩
/-- Rotation entry 2331 in the panel certificates modulo 181. -/
noncomputable def e181x2331 : Entry := ⟨((-315,1440,2280),(-2520,660,-765),(960,2205,-1260)),0,0,60⟩
/-- Rotation entry 2332 in the panel certificates modulo 181. -/
noncomputable def e181x2332 : Entry := ⟨((2280,765,-1260),(315,-2520,-960),(1440,-660,2205)),0,0,62⟩
/-- Rotation entry 2333 in the panel certificates modulo 181. -/
noncomputable def e181x2333 : Entry :=
  ⟨((-660,2205,-1440),(-2520,-960,-315),(-765,1260,2280)),0,0,65⟩
/-- Rotation entry 2334 in the panel certificates modulo 181. -/
noncomputable def e181x2334 : Entry := ⟨((-1260,2205,960),(-765,660,-2520),(2280,1440,-315)),0,0,66⟩
/-- Rotation entry 2335 in the panel certificates modulo 181. -/
noncomputable def e181x2335 : Entry := ⟨((765,660,-2520),(2280,-1440,315),(1260,2205,960)),0,0,67⟩
/-- Rotation entry 2336 in the panel certificates modulo 181. -/
noncomputable def e181x2336 : Entry := ⟨((660,2205,-1440),(2520,-960,-315),(765,1260,2280)),0,0,68⟩
/-- Rotation entry 2337 in the panel certificates modulo 181. -/
noncomputable def e181x2337 : Entry :=
  ⟨((-660,1440,2205),(-765,-2280,1260),(-2520,315,-960)),0,0,69⟩
/-- Rotation entry 2338 in the panel certificates modulo 181. -/
noncomputable def e181x2338 : Entry := ⟨((765,2520,660),(-2280,315,1440),(1260,-960,2205)),0,0,70⟩
/-- Rotation entry 2339 in the panel certificates modulo 181. -/
noncomputable def e181x2339 : Entry := ⟨((960,315,2520),(-2205,1440,660),(-1260,-2280,765)),0,0,71⟩
/-- Rotation entry 2340 in the panel certificates modulo 181. -/
noncomputable def e181x2340 : Entry := ⟨((2205,-960,1260),(1440,315,-2280),(660,2520,765)),0,0,72⟩
/-- Rotation entry 2341 in the panel certificates modulo 181. -/
noncomputable def e181x2341 : Entry :=
  ⟨((660,-765,2520),(-1440,-2280,-315),(-2205,1260,960)),0,0,73⟩
/-- Rotation entry 2342 in the panel certificates modulo 181. -/
noncomputable def e181x2342 : Entry :=
  ⟨((960,2520,-315),(1260,-765,-2280),(-2205,660,-1440)),0,0,74⟩
/-- Rotation entry 2343 in the panel certificates modulo 181. -/
noncomputable def e181x2343 : Entry :=
  ⟨((-960,2520,-315),(-1260,-765,-2280),(2205,660,-1440)),0,0,75⟩
/-- Rotation entry 2344 in the panel certificates modulo 181. -/
noncomputable def e181x2344 : Entry := ⟨((-660,-765,2520),(1440,-2280,-315),(2205,1260,960)),0,0,76⟩
/-- Rotation entry 2345 in the panel certificates modulo 181. -/
noncomputable def e181x2345 : Entry := ⟨((-660,2520,-765),(1440,-315,-2280),(2205,960,1260)),0,0,79⟩
/-- Rotation entry 2346 in the panel certificates modulo 181. -/
noncomputable def e181x2346 : Entry :=
  ⟨((960,-315,2520),(1260,-2280,-765),(-2205,-1440,660)),0,0,80⟩
/-- Rotation entry 2347 in the panel certificates modulo 181. -/
noncomputable def e181x2347 : Entry :=
  ⟨((660,2520,-765),(-1440,-315,-2280),(-2205,960,1260)),0,0,86⟩
/-- Rotation entry 2348 in the panel certificates modulo 181. -/
noncomputable def e181x2348 : Entry := ⟨((660,-1440,2205),(2520,-315,-960),(765,2280,1260)),0,0,87⟩
/-- Rotation entry 2349 in the panel certificates modulo 181. -/
noncomputable def e181x2349 : Entry := ⟨((-1260,960,2205),(-765,-2520,660),(2280,-315,1440)),0,0,88⟩
/-- Rotation entry 2350 in the panel certificates modulo 181. -/
noncomputable def e181x2350 : Entry := ⟨((765,660,2520),(-2280,1440,315),(1260,2205,-960)),0,0,89⟩
/-- Rotation entry 2351 in the panel certificates modulo 181. -/
noncomputable def e181x2351 : Entry :=
  ⟨((-660,2205,1440),(-765,1260,-2280),(-2520,-960,315)),0,0,91⟩
/-- Rotation entry 2352 in the panel certificates modulo 181. -/
noncomputable def e181x2352 : Entry := ⟨((1260,960,2205),(765,-2520,660),(-2280,-315,1440)),0,0,93⟩
/-- Rotation entry 2353 in the panel certificates modulo 181. -/
noncomputable def e181x2353 : Entry := ⟨((-315,2280,1440),(-2520,-765,660),(960,-1260,2205)),0,0,95⟩
/-- Rotation entry 2354 in the panel certificates modulo 181. -/
noncomputable def e181x2354 : Entry := ⟨((2280,765,1260),(1440,-660,-2205),(315,-2520,960)),0,0,96⟩
/-- Rotation entry 2355 in the panel certificates modulo 181. -/
noncomputable def e181x2355 : Entry := ⟨((2280,-1260,765),(315,-960,-2520),(1440,2205,-660)),0,0,97⟩
/-- Rotation entry 2356 in the panel certificates modulo 181. -/
noncomputable def e181x2356 : Entry :=
  ⟨((2280,1260,-765),(-315,-960,-2520),(-1440,2205,-660)),0,0,100⟩
/-- Rotation entry 2357 in the panel certificates modulo 181. -/
noncomputable def e181x2357 : Entry := ⟨((1440,660,2205),(-315,-2520,960),(-2280,765,1260)),0,0,101⟩
/-- Rotation entry 2358 in the panel certificates modulo 181. -/
noncomputable def e181x2358 : Entry := ⟨((960,1260,-2205),(-2520,765,-660),(315,2280,1440)),0,0,102⟩
/-- Rotation entry 2359 in the panel certificates modulo 181. -/
noncomputable def e181x2359 : Entry := ⟨((2475,900,660),(660,-2475,900),(-900,660,2475)),0,0,103⟩
/-- Rotation entry 2360 in the panel certificates modulo 181. -/
noncomputable def e181x2360 : Entry := ⟨((660,900,2475),(-2475,-660,900),(-900,2475,-660)),0,0,104⟩
/-- Rotation entry 2361 in the panel certificates modulo 181. -/
noncomputable def e181x2361 : Entry :=
  ⟨((-675,2160,1500),(-1200,1125,-2160),(-2340,-1200,675)),0,0,109⟩
/-- Rotation entry 2362 in the panel certificates modulo 181. -/
noncomputable def e181x2362 : Entry :=
  ⟨((675,1200,-2340),(1500,-2160,-675),(2160,1125,1200)),0,0,111⟩
/-- Rotation entry 2363 in the panel certificates modulo 181. -/
noncomputable def e181x2363 : Entry :=
  ⟨((675,2340,1200),(-2160,1200,-1125),(1500,675,-2160)),0,0,114⟩
/-- Rotation entry 2364 in the panel certificates modulo 181. -/
noncomputable def e181x2364 : Entry :=
  ⟨((2160,675,1500),(1200,-2340,-675),(-1125,-1200,2160)),0,0,117⟩
/-- Rotation entry 2365 in the panel certificates modulo 181. -/
noncomputable def e181x2365 : Entry :=
  ⟨((2160,-1500,675),(1200,675,-2340),(1125,2160,1200)),0,0,118⟩
/-- Rotation entry 2366 in the panel certificates modulo 181. -/
noncomputable def e181x2366 : Entry := ⟨((660,2475,900),(-2475,900,-660),(-900,-660,2475)),0,0,119⟩
/-- Rotation entry 2367 in the panel certificates modulo 181. -/
noncomputable def e181x2367 : Entry := ⟨((2475,660,900),(660,900,-2475),(-900,2475,660)),0,0,120⟩
/-- Rotation entry 2368 in the panel certificates modulo 181. -/
noncomputable def e181x2368 : Entry :=
  ⟨((2160,675,-1500),(1200,-2340,675),(1125,1200,2160)),0,0,123⟩
/-- Rotation entry 2369 in the panel certificates modulo 181. -/
noncomputable def e181x2369 : Entry :=
  ⟨((-2160,1500,675),(-1200,-675,-2340),(1125,2160,-1200)),0,0,124⟩
/-- Rotation entry 2370 in the panel certificates modulo 181. -/
noncomputable def e181x2370 : Entry :=
  ⟨((2160,1500,675),(1200,-675,-2340),(-1125,2160,-1200)),0,0,125⟩
/-- Rotation entry 2371 in the panel certificates modulo 181. -/
noncomputable def e181x2371 : Entry :=
  ⟨((675,1500,2160),(1200,-2160,1125),(2340,675,-1200)),0,0,127⟩
/-- Rotation entry 2372 in the panel certificates modulo 181. -/
noncomputable def e181x2372 : Entry :=
  ⟨((675,1200,2340),(-2160,-1125,1200),(1500,-2160,675)),0,0,129⟩
/-- Rotation entry 2373 in the panel certificates modulo 181. -/
noncomputable def e181x2373 : Entry :=
  ⟨((1200,1125,2160),(-675,-2160,1500),(2340,-1200,-675)),0,0,130⟩
/-- Rotation entry 2374 in the panel certificates modulo 181. -/
noncomputable def e181x2374 : Entry :=
  ⟨((-675,2160,-1500),(-1200,1125,2160),(2340,1200,675)),0,0,131⟩
/-- Rotation entry 2375 in the panel certificates modulo 181. -/
noncomputable def e181x2375 : Entry :=
  ⟨((-675,1200,2340),(2160,-1125,1200),(1500,2160,-675)),0,0,132⟩
/-- Rotation entry 2376 in the panel certificates modulo 181. -/
noncomputable def e181x2376 : Entry :=
  ⟨((-675,1500,2160),(-1200,-2160,1125),(-2340,675,-1200)),0,0,134⟩
/-- Rotation entry 2377 in the panel certificates modulo 181. -/
noncomputable def e181x2377 : Entry :=
  ⟨((2340,-180,1365),(-1260,-1365,1980),(-555,2340,1260)),0,0,138⟩
/-- Rotation entry 2378 in the panel certificates modulo 181. -/
noncomputable def e181x2378 : Entry :=
  ⟨((-1365,2340,180),(-1980,-1260,1365),(1260,555,2340)),0,0,139⟩
/-- Rotation entry 2379 in the panel certificates modulo 181. -/
noncomputable def e181x2379 : Entry :=
  ⟨((1260,2340,-555),(1980,-1365,-1260),(-1365,180,-2340)),0,0,142⟩
/-- Rotation entry 2380 in the panel certificates modulo 181. -/
noncomputable def e181x2380 : Entry :=
  ⟨((-1260,2340,-555),(-1365,-180,2340),(1980,1365,1260)),0,0,143⟩
/-- Rotation entry 2381 in the panel certificates modulo 181. -/
noncomputable def e181x2381 : Entry :=
  ⟨((-180,-1365,2340),(2340,-1260,-555),(1365,1980,1260)),0,0,144⟩
/-- Rotation entry 2382 in the panel certificates modulo 181. -/
noncomputable def e181x2382 : Entry :=
  ⟨((1365,1260,-1980),(2340,-555,1260),(-180,2340,1365)),0,0,145⟩
/-- Rotation entry 2383 in the panel certificates modulo 181. -/
noncomputable def e181x2383 : Entry :=
  ⟨((-180,2340,-1365),(2340,-555,-1260),(1365,1260,1980)),0,0,147⟩
/-- Rotation entry 2384 in the panel certificates modulo 181. -/
noncomputable def e181x2384 : Entry :=
  ⟨((1365,1980,-1260),(-180,-1365,-2340),(-2340,1260,-555)),0,0,150⟩
/-- Rotation entry 2385 in the panel certificates modulo 181. -/
noncomputable def e181x2385 : Entry :=
  ⟨((2340,1260,-555),(1365,-1980,1260),(180,-1365,-2340)),0,0,151⟩
/-- Rotation entry 2386 in the panel certificates modulo 181. -/
noncomputable def e181x2386 : Entry :=
  ⟨((-1365,180,2340),(-1980,1365,-1260),(1260,2340,555)),0,0,152⟩
/-- Rotation entry 2387 in the panel certificates modulo 181. -/
noncomputable def e181x2387 : Entry :=
  ⟨((-1260,-555,2340),(-1365,2340,-180),(1980,1260,1365)),0,0,153⟩
/-- Rotation entry 2388 in the panel certificates modulo 181. -/
noncomputable def e181x2388 : Entry :=
  ⟨((180,2340,-1365),(-2340,-555,-1260),(-1365,1260,1980)),0,0,154⟩
/-- Rotation entry 2389 in the panel certificates modulo 181. -/
noncomputable def e181x2389 : Entry :=
  ⟨((2340,1365,-180),(-1260,1980,-1365),(-555,1260,2340)),0,0,155⟩
/-- Rotation entry 2390 in the panel certificates modulo 181. -/
noncomputable def e181x2390 : Entry :=
  ⟨((-1260,1365,1980),(-2340,-180,-1365),(555,2340,-1260)),0,0,157⟩
/-- Rotation entry 2391 in the panel certificates modulo 181. -/
noncomputable def e181x2391 : Entry :=
  ⟨((1260,1980,-1365),(-555,-1260,-2340),(-2340,1365,-180)),0,0,158⟩
/-- Rotation entry 2392 in the panel certificates modulo 181. -/
noncomputable def e181x2392 : Entry := ⟨((765,2040,1620),(360,-1755,2040),(-2580,360,765)),0,0,161⟩
/-- Rotation entry 2393 in the panel certificates modulo 181. -/
noncomputable def e181x2393 : Entry :=
  ⟨((-765,-360,2580),(-2040,1755,-360),(1620,2040,765)),0,0,162⟩
/-- Rotation entry 2394 in the panel certificates modulo 181. -/
noncomputable def e181x2394 : Entry := ⟨((-765,2040,1620),(-360,-1755,2040),(2580,360,765)),0,0,164⟩
/-- Rotation entry 2395 in the panel certificates modulo 181. -/
noncomputable def e181x2395 : Entry := ⟨((2040,1620,765),(1755,-2040,-360),(360,765,-2580)),0,0,173⟩
/-- Rotation entry 2396 in the panel certificates modulo 181. -/
noncomputable def e181x2396 : Entry :=
  ⟨((2040,765,1620),(1755,-360,-2040),(-360,2580,-765)),0,0,175⟩
/-- Rotation entry 2397 in the panel certificates modulo 181. -/
noncomputable def e181x2397 : Entry := ⟨((360,2040,-1755),(2580,-765,-360),(765,1620,2040)),0,0,179⟩
/-- Rotation entry 2398 in the panel certificates modulo 181. -/
noncomputable def e181x2398 : Entry := ⟨((-765,1620,2040),(-360,2040,-1755),(2580,765,360)),0,0,182⟩
/-- Rotation entry 2399 in the panel certificates modulo 181. -/
noncomputable def e181x2399 : Entry := ⟨((590,1610,2105),(-1145,-1790,1690),(2390,-1255,290)),1,0,5⟩
/-- Rotation entry 2400 in the panel certificates modulo 181. -/
noncomputable def e181x2400 : Entry :=
  ⟨((-710,1810,-1895),(1990,-905,-1610),(1705,1810,1090)),1,0,11⟩
/-- Rotation entry 2401 in the panel certificates modulo 181. -/
noncomputable def e181x2401 : Entry := ⟨((550,-215,2650),(2425,1150,-410),(-1090,2450,425)),1,0,14⟩
/-- Rotation entry 2402 in the panel certificates modulo 181. -/
noncomputable def e181x2402 : Entry :=
  ⟨((-455,1510,-2210),(-1790,1495,1390),(1990,1690,745)),1,0,18⟩
/-- Rotation entry 2403 in the panel certificates modulo 181. -/
noncomputable def e181x2403 : Entry := ⟨((1865,110,1970),(-410,-2630,535),(-1930,665,1790)),1,0,29⟩
/-- Rotation entry 2404 in the panel certificates modulo 181. -/
noncomputable def e181x2404 : Entry :=
  ⟨((425,2450,-1090),(410,-1150,-2425),(-2650,215,-550)),1,0,40⟩
/-- Rotation entry 2405 in the panel certificates modulo 181. -/
noncomputable def e181x2405 : Entry := ⟨((2210,665,1430),(935,1430,-2110),(1270,-2210,-935)),1,0,57⟩
/-- Rotation entry 2406 in the panel certificates modulo 181. -/
noncomputable def e181x2406 : Entry := ⟨((1510,2215,430),(730,10,-2615),(-2135,1570,-590)),1,0,77⟩
/-- Rotation entry 2407 in the panel certificates modulo 181. -/
noncomputable def e181x2407 : Entry := ⟨((1510,430,2215),(730,-2615,10),(-2135,-590,1570)),1,0,83⟩
/-- Rotation entry 2408 in the panel certificates modulo 181. -/
noncomputable def e181x2408 : Entry := ⟨((2630,665,110),(535,-1790,-1970),(410,-1930,1865)),1,0,85⟩
/-- Rotation entry 2409 in the panel certificates modulo 181. -/
noncomputable def e181x2409 : Entry :=
  ⟨((-2110,1430,935),(-1430,-665,-2210),(935,2210,-1270)),1,0,92⟩
/-- Rotation entry 2410 in the panel certificates modulo 181. -/
noncomputable def e181x2410 : Entry :=
  ⟨((2215,1090,-1130),(1390,-2270,535),(730,1015,2410)),1,0,110⟩
/-- Rotation entry 2411 in the panel certificates modulo 181. -/
noncomputable def e181x2411 : Entry := ⟨((2615,710,170),(290,-430,-2665),(-670,2585,-490)),1,0,116⟩
/-- Rotation entry 2412 in the panel certificates modulo 181. -/
noncomputable def e181x2412 : Entry :=
  ⟨((-1270,2390,215),(-1865,-830,-1790),(-1510,-985,2030)),1,0,121⟩
/-- Rotation entry 2413 in the panel certificates modulo 181. -/
noncomputable def e181x2413 : Entry :=
  ⟨((2215,-1130,1090),(1390,535,-2270),(730,2410,1015)),1,0,128⟩
/-- Rotation entry 2414 in the panel certificates modulo 181. -/
noncomputable def e181x2414 : Entry := ⟨((-770,985,2410),(310,2530,-935),(2585,-10,830)),1,0,135⟩
/-- Rotation entry 2415 in the panel certificates modulo 181. -/
noncomputable def e181x2415 : Entry :=
  ⟨((1225,2350,-590),(2410,-1250,25),(-250,-535,-2650)),1,0,140⟩
/-- Rotation entry 2416 in the panel certificates modulo 181. -/
noncomputable def e181x2416 : Entry :=
  ⟨((-590,2350,1225),(-2650,-535,-250),(25,-1250,2410)),1,0,146⟩
/-- Rotation entry 2417 in the panel certificates modulo 181. -/
noncomputable def e181x2417 : Entry :=
  ⟨((-905,1810,1810),(-1990,710,-1705),(1610,1895,-1090)),1,0,156⟩
/-- Rotation entry 2418 in the panel certificates modulo 181. -/
noncomputable def e181x2418 : Entry :=
  ⟨((535,2410,-1130),(-1390,-730,-2215),(-2270,1015,1090)),1,0,169⟩
/-- Rotation entry 2419 in the panel certificates modulo 181. -/
noncomputable def e181x2419 : Entry :=
  ⟨((2410,-1130,535),(1015,1090,-2270),(730,2215,1390)),1,0,174⟩
/-- Rotation entry 2420 in the panel certificates modulo 181. -/
noncomputable def e181x2420 : Entry :=
  ⟨((2410,535,-1130),(1015,-2270,1090),(730,1390,2215)),1,0,176⟩
/-- Rotation entry 2421 in the panel certificates modulo 181. -/
noncomputable def e181x2421 : Entry :=
  ⟨((2215,730,1390),(1090,1015,-2270),(1130,-2410,-535)),1,0,181⟩
/-- Rotation entry 2422 in the panel certificates modulo 181. -/
noncomputable def e181x2422 : Entry := ⟨((590,2105,-1610),(1145,-1690,-1790),(2390,290,1255)),2,0,1⟩
/-- Rotation entry 2423 in the panel certificates modulo 181. -/
noncomputable def e181x2423 : Entry :=
  ⟨((2030,1490,1015),(1735,-2030,-490),(-490,-1015,2470)),2,0,5⟩
/-- Rotation entry 2424 in the panel certificates modulo 181. -/
noncomputable def e181x2424 : Entry := ⟨((-1895,1810,710),(1090,1810,-1705),(1610,905,1990)),2,0,11⟩
/-- Rotation entry 2425 in the panel certificates modulo 181. -/
noncomputable def e181x2425 : Entry :=
  ⟨((1090,-425,2450),(-550,-2650,-215),(2425,-410,-1150)),2,0,18⟩
/-- Rotation entry 2426 in the panel certificates modulo 181. -/
noncomputable def e181x2426 : Entry := ⟨((-170,2665,-490),(710,-430,-2585),(2615,290,670)),2,0,20⟩
/-- Rotation entry 2427 in the panel certificates modulo 181. -/
noncomputable def e181x2427 : Entry := ⟨((290,2615,670),(-2665,170,490),(-430,710,-2585)),2,0,27⟩
/-- Rotation entry 2428 in the panel certificates modulo 181. -/
noncomputable def e181x2428 : Entry := ⟨((2585,-430,-710),(-490,-2665,-170),(670,-290,2615)),2,0,40⟩
/-- Rotation entry 2429 in the panel certificates modulo 181. -/
noncomputable def e181x2429 : Entry :=
  ⟨((1145,2390,-590),(-1690,290,-2105),(1790,-1255,-1610)),2,0,57⟩
/-- Rotation entry 2430 in the panel certificates modulo 181. -/
noncomputable def e181x2430 : Entry := ⟨((2650,-410,425),(-215,1150,2450),(550,2425,-1090)),2,0,77⟩
/-- Rotation entry 2431 in the panel certificates modulo 181. -/
noncomputable def e181x2431 : Entry := ⟨((2210,935,1270),(1430,-2110,-935),(665,1430,-2210)),2,0,83⟩
/-- Rotation entry 2432 in the panel certificates modulo 181. -/
noncomputable def e181x2432 : Entry := ⟨((-310,2585,-770),(-2530,-10,985),(-935,-830,-2410)),2,0,85⟩
/-- Rotation entry 2433 in the panel certificates modulo 181. -/
noncomputable def e181x2433 : Entry := ⟨((2615,-730,10),(-430,-1510,2215),(590,2135,1570)),2,0,92⟩
/-- Rotation entry 2434 in the panel certificates modulo 181. -/
noncomputable def e181x2434 : Entry :=
  ⟨((2375,410,-1250),(-950,-1250,-2215),(-910,2375,-950)),2,0,94⟩
/-- Rotation entry 2435 in the panel certificates modulo 181. -/
noncomputable def e181x2435 : Entry :=
  ⟨((215,2390,1270),(1790,830,-1865),(-2030,985,-1510)),2,0,106⟩
/-- Rotation entry 2436 in the panel certificates modulo 181. -/
noncomputable def e181x2436 : Entry :=
  ⟨((-665,2470,-910),(-2470,-910,-665),(910,-665,-2470)),2,0,121⟩
/-- Rotation entry 2437 in the panel certificates modulo 181. -/
noncomputable def e181x2437 : Entry := ⟨((-170,-710,2615),(2665,430,290),(-490,2585,670)),2,0,128⟩
/-- Rotation entry 2438 in the panel certificates modulo 181. -/
noncomputable def e181x2438 : Entry := ⟨((-1250,2410,-25),(535,250,-2650),(2350,1225,590)),2,0,135⟩
/-- Rotation entry 2439 in the panel certificates modulo 181. -/
noncomputable def e181x2439 : Entry := ⟨((-985,770,2410),(-10,2585,-830),(2530,310,935)),2,0,140⟩
/-- Rotation entry 2440 in the panel certificates modulo 181. -/
noncomputable def e181x2440 : Entry := ⟨((730,1510,2135),(2615,-430,-590),(-10,-2215,1570)),2,0,146⟩
/-- Rotation entry 2441 in the panel certificates modulo 181. -/
noncomputable def e181x2441 : Entry := ⟨((2650,535,-250),(590,-2350,1225),(-25,1250,2410)),2,0,148⟩
/-- Rotation entry 2442 in the panel certificates modulo 181. -/
noncomputable def e181x2442 : Entry := ⟨((-1510,2135,730),(-2215,-1570,10),(430,-590,2615)),2,0,156⟩
/-- Rotation entry 2443 in the panel certificates modulo 181. -/
noncomputable def e181x2443 : Entry :=
  ⟨((2695,-110,-310),(-110,2110,-1705),(310,1705,2090)),2,0,166⟩
/-- Rotation entry 2444 in the panel certificates modulo 181. -/
noncomputable def e181x2444 : Entry := ⟨((2650,25,590),(535,-1250,-2350),(250,2410,-1225)),2,0,176⟩
/-- Rotation entry 2445 in the panel certificates modulo 181. -/
noncomputable def e181x2445 : Entry :=
  ⟨((1330,2185,-910),(1735,-1610,-1330),(-1610,70,-2185)),2,0,181⟩
/-- Rotation entry 2446 in the panel certificates modulo 181. -/
noncomputable def e181x2446 : Entry := ⟨((2580,747,396),(765,-2604,-72),(-360,-180,2685)),0,5,1⟩
/-- Rotation entry 2447 in the panel certificates modulo 181. -/
noncomputable def e181x2447 : Entry := ⟨((0,1629,2172),(-285,2160,-1620),(-2700,-228,171)),0,5,14⟩
/-- Rotation entry 2448 in the panel certificates modulo 181. -/
noncomputable def e181x2448 : Entry :=
  ⟨((-1125,2448,-336),(-2160,-795,1440),(-1200,-864,-2277)),0,5,20⟩
/-- Rotation entry 2449 in the panel certificates modulo 181. -/
noncomputable def e181x2449 : Entry :=
  ⟨((660,-1557,2124),(1440,-1620,-1635),(2205,1524,432)),0,5,27⟩
/-- Rotation entry 2450 in the panel certificates modulo 181. -/
noncomputable def e181x2450 : Entry :=
  ⟨((1620,1068,1899),(-1440,-1251,1932),(1635,-2160,-180)),0,5,29⟩
/-- Rotation entry 2451 in the panel certificates modulo 181. -/
noncomputable def e181x2451 : Entry := ⟨((2580,828,-171),(765,-2520,-660),(360,-579,2628)),0,5,63⟩
/-- Rotation entry 2452 in the panel certificates modulo 181. -/
noncomputable def e181x2452 : Entry := ⟨((315,2688,-216),(-2520,216,-987),(960,-315,-2520)),0,5,78⟩
/-- Rotation entry 2453 in the panel certificates modulo 181. -/
noncomputable def e181x2453 : Entry := ⟨((660,2475,-900),(-1440,1116,2013),(2205,-12,1584)),0,5,106⟩
/-- Rotation entry 2454 in the panel certificates modulo 181. -/
noncomputable def e181x2454 : Entry :=
  ⟨((360,1467,2256),(-2160,-1200,1125),(-1605,1944,-1008)),0,5,107⟩
/-- Rotation entry 2455 in the panel certificates modulo 181. -/
noncomputable def e181x2455 : Entry :=
  ⟨((1605,1008,1944),(-360,-2256,1467),(-2160,1125,1200)),0,5,110⟩
/-- Rotation entry 2456 in the panel certificates modulo 181. -/
noncomputable def e181x2456 : Entry := ⟨((2520,324,957),(660,-2475,-900),(765,1068,-2376)),0,5,122⟩
/-- Rotation entry 2457 in the panel certificates modulo 181. -/
noncomputable def e181x2457 : Entry :=
  ⟨((-180,312,2691),(-1365,-2340,180),(2340,-1341,312)),0,5,148⟩
/-- Rotation entry 2458 in the panel certificates modulo 181. -/
noncomputable def e181x2458 : Entry :=
  ⟨((-360,936,2523),(-2040,-1755,360),(1755,-1848,936)),0,5,163⟩
/-- Rotation entry 2459 in the panel certificates modulo 181. -/
noncomputable def e181x2459 : Entry := ⟨((660,171,2628),(-765,-2580,360),(2520,-828,-579)),0,5,170⟩
/-- Rotation entry 2460 in the panel certificates modulo 181. -/
noncomputable def e181x2460 : Entry := ⟨((-2185,1526,518),(-70,782,-2599),(1610,2105,590)),1,5,50⟩
/-- Rotation entry 2461 in the panel certificates modulo 181. -/
noncomputable def e181x2461 : Entry := ⟨((985,10,2530),(2390,887,-934),(-830,2566,313)),1,5,94⟩
/-- Rotation entry 2462 in the panel certificates modulo 181. -/
noncomputable def e181x2462 : Entry :=
  ⟨((2090,-775,-1550),(-310,2222,-1529),(1705,1354,1622)),2,5,50⟩
/-- Rotation entry 2463 in the panel certificates modulo 181. -/
noncomputable def e181x2463 : Entry :=
  ⟨((2590,-470,665),(-250,-2569,-842),(-775,-742,2494)),2,5,116⟩
/-- Rotation entry 2464 in the panel certificates modulo 181. -/
noncomputable def e181x2464 : Entry := ⟨((985,-2018,1526),(2410,250,-1225),(770,1799,1882)),2,5,169⟩
/-- Rotation entry 2465 in the panel certificates modulo 181. -/
noncomputable def e181x2465 : Entry := ⟨((-1629,0,2172),(0,-2715,0),(2172,0,1629)),0,3,0⟩
/-- Rotation entry 2466 in the panel certificates modulo 181. -/
noncomputable def e181x2466 : Entry :=
  ⟨((-905,-362,2534),(-1810,-1810,-905),(-1810,1991,-362)),2,5,0⟩
/-- Rotation entry 2467 in the panel certificates modulo 181. -/
noncomputable def e181x2467 : Entry := ⟨((1810,362,1991),(905,-2534,-362),(1810,905,-1810)),4,5,0⟩
/-- Rotation entry 2468 in the panel certificates modulo 181. -/
noncomputable def e181x2468 : Entry :=
  ⟨((-360,-180,2685),(-1605,-2160,-360),(-2160,1635,-180)),0,0,1⟩
/-- Rotation entry 2469 in the panel certificates modulo 181. -/
noncomputable def e181x2469 : Entry := ⟨((-285,0,2700),(0,-2715,0),(-2700,0,-285)),0,0,11⟩
/-- Rotation entry 2470 in the panel certificates modulo 181. -/
noncomputable def e181x2470 : Entry :=
  ⟨((-180,-360,2685),(1635,-2160,-180),(-2160,-1605,-360)),0,0,29⟩
/-- Rotation entry 2471 in the panel certificates modulo 181. -/
noncomputable def e181x2471 : Entry := ⟨((1620,2160,285),(1635,-1440,1620),(-1440,795,2160)),0,0,34⟩
/-- Rotation entry 2472 in the panel certificates modulo 181. -/
noncomputable def e181x2472 : Entry := ⟨((1620,285,2160),(1635,1620,-1440),(-1440,2160,795)),0,0,41⟩
/-- Rotation entry 2473 in the panel certificates modulo 181. -/
noncomputable def e181x2473 : Entry :=
  ⟨((-180,-1635,2160),(-2685,-180,-360),(-360,2160,1605)),0,0,50⟩
/-- Rotation entry 2474 in the panel certificates modulo 181. -/
noncomputable def e181x2474 : Entry := ⟨((1260,2205,960),(765,660,-2520),(-2280,1440,-315)),0,0,67⟩
/-- Rotation entry 2475 in the panel certificates modulo 181. -/
noncomputable def e181x2475 : Entry := ⟨((-2205,1440,660),(1260,2280,-765),(960,315,2520)),0,0,71⟩
/-- Rotation entry 2476 in the panel certificates modulo 181. -/
noncomputable def e181x2476 : Entry := ⟨((2205,1440,660),(-1260,2280,-765),(-960,315,2520)),0,0,78⟩
/-- Rotation entry 2477 in the panel certificates modulo 181. -/
noncomputable def e181x2477 : Entry :=
  ⟨((-960,-315,2520),(-1260,-2280,-765),(2205,-1440,660)),0,0,85⟩
/-- Rotation entry 2478 in the panel certificates modulo 181. -/
noncomputable def e181x2478 : Entry := ⟨((660,2205,1440),(765,1260,-2280),(2520,-960,315)),0,0,90⟩
/-- Rotation entry 2479 in the panel certificates modulo 181. -/
noncomputable def e181x2479 : Entry :=
  ⟨((-660,-1440,2205),(-2520,-315,-960),(-765,2280,1260)),0,0,94⟩
/-- Rotation entry 2480 in the panel certificates modulo 181. -/
noncomputable def e181x2480 : Entry := ⟨((-2475,900,660),(-660,-2475,900),(900,660,2475)),0,0,106⟩
/-- Rotation entry 2481 in the panel certificates modulo 181. -/
noncomputable def e181x2481 : Entry :=
  ⟨((-675,2340,1200),(2160,1200,-1125),(-1500,675,-2160)),0,0,107⟩
/-- Rotation entry 2482 in the panel certificates modulo 181. -/
noncomputable def e181x2482 : Entry :=
  ⟨((1200,2160,1125),(-675,1500,-2160),(2340,-675,-1200)),0,0,108⟩
/-- Rotation entry 2483 in the panel certificates modulo 181. -/
noncomputable def e181x2483 : Entry :=
  ⟨((675,2160,1500),(1200,1125,-2160),(2340,-1200,675)),0,0,112⟩
/-- Rotation entry 2484 in the panel certificates modulo 181. -/
noncomputable def e181x2484 : Entry := ⟨((-2475,660,900),(-660,900,-2475),(900,2475,660)),0,0,121⟩
/-- Rotation entry 2485 in the panel certificates modulo 181. -/
noncomputable def e181x2485 : Entry :=
  ⟨((-675,1200,2340),(2160,-1125,1200),(-1500,-2160,675)),0,0,132⟩
/-- Rotation entry 2486 in the panel certificates modulo 181. -/
noncomputable def e181x2486 : Entry :=
  ⟨((1260,-1365,1980),(-555,-2340,-1260),(-2340,-180,1365)),0,0,135⟩
/-- Rotation entry 2487 in the panel certificates modulo 181. -/
noncomputable def e181x2487 : Entry :=
  ⟨((1365,-1260,1980),(-180,-2340,-1365),(-2340,-555,1260)),0,0,140⟩
/-- Rotation entry 2488 in the panel certificates modulo 181. -/
noncomputable def e181x2488 : Entry :=
  ⟨((180,-1365,2340),(-2340,-1260,-555),(-1365,1980,1260)),0,0,141⟩
/-- Rotation entry 2489 in the panel certificates modulo 181. -/
noncomputable def e181x2489 : Entry :=
  ⟨((1365,2340,180),(1980,-1260,1365),(-1260,555,2340)),0,0,146⟩
/-- Rotation entry 2490 in the panel certificates modulo 181. -/
noncomputable def e181x2490 : Entry :=
  ⟨((1260,-555,2340),(1980,-1260,-1365),(-1365,-2340,180)),0,0,148⟩
/-- Rotation entry 2491 in the panel certificates modulo 181. -/
noncomputable def e181x2491 : Entry :=
  ⟨((1365,180,2340),(1980,1365,-1260),(-1260,2340,555)),0,0,149⟩
/-- Rotation entry 2492 in the panel certificates modulo 181. -/
noncomputable def e181x2492 : Entry :=
  ⟨((1365,-1980,1260),(2340,1260,-555),(-180,1365,2340)),0,0,151⟩
/-- Rotation entry 2493 in the panel certificates modulo 181. -/
noncomputable def e181x2493 : Entry :=
  ⟨((1260,1365,1980),(2340,-180,-1365),(-555,2340,-1260)),0,0,156⟩
/-- Rotation entry 2494 in the panel certificates modulo 181. -/
noncomputable def e181x2494 : Entry :=
  ⟨((-2340,1365,-180),(1260,1980,-1365),(555,1260,2340)),0,0,158⟩
/-- Rotation entry 2495 in the panel certificates modulo 181. -/
noncomputable def e181x2495 : Entry :=
  ⟨((-765,2580,-360),(-2040,-360,1755),(1620,765,2040)),0,0,167⟩
/-- Rotation entry 2496 in the panel certificates modulo 181. -/
noncomputable def e181x2496 : Entry :=
  ⟨((-2040,765,1620),(-1755,-360,-2040),(360,2580,-765)),0,0,174⟩
/-- Rotation entry 2497 in the panel certificates modulo 181. -/
noncomputable def e181x2497 : Entry :=
  ⟨((-2040,1620,765),(-1755,-2040,-360),(360,-765,2580)),0,0,176⟩
/-- Rotation entry 2498 in the panel certificates modulo 181. -/
noncomputable def e181x2498 : Entry := ⟨((765,1620,2040),(360,2040,-1755),(-2580,765,360)),0,0,179⟩
/-- Rotation entry 2499 in the panel certificates modulo 181. -/
noncomputable def e181x2499 : Entry :=
  ⟨((-2110,935,1430),(-1430,-2210,-665),(935,-1270,2210)),1,0,63⟩

end Sun273568.Panels
