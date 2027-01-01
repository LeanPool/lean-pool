/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p0
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p1
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p2
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p3
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p4
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p5
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p6
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p7
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p8
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p9
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p10
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p11
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p12
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p13
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p14
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p15
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p16
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p17
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p18
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p19
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p20
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p21
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p22
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p23
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p24
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p25
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p26
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p27
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p28
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p29
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p30
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p31
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p32
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p33
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p34
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p35
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p36
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p37
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p38
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p39
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p40
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p41
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p42
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p43
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p44
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p45
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p46
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p47
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p48
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p49
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p50
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p51
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p52
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p53
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p54
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p55
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p56
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p57
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p58
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p59
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p60
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p61
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p62
public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1p63

/-! # Quad Geo Pool1 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field

/-- Indexed geometric entry pool `pool` for the quad geo pool1 case. -/
noncomputable abbrev gPool1_poolPart0000 : BasePool := (.node pool0 pool1)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0001 : BasePool := (.node pool2 pool3)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0002 : BasePool := (.node gPool1_poolPart0000
    gPool1_poolPart0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0003 : BasePool := (.node pool4 pool5)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0004 : BasePool := (.node pool6 pool7)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0005 : BasePool := (.node gPool1_poolPart0003
    gPool1_poolPart0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0006 : BasePool := (.node gPool1_poolPart0002
    gPool1_poolPart0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0007 : BasePool := (.node pool8 pool9)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0008 : BasePool := (.node pool10 pool11)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0009 : BasePool := (.node gPool1_poolPart0007
    gPool1_poolPart0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0010 : BasePool := (.node pool12 pool13)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0011 : BasePool := (.node pool14 pool15)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0012 : BasePool := (.node gPool1_poolPart0010
    gPool1_poolPart0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0013 : BasePool := (.node gPool1_poolPart0009
    gPool1_poolPart0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0014 : BasePool := (.node gPool1_poolPart0006
    gPool1_poolPart0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0015 : BasePool := (.node pool16 pool17)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0016 : BasePool := (.node pool18 pool19)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0017 : BasePool := (.node gPool1_poolPart0015
    gPool1_poolPart0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0018 : BasePool := (.node pool20 pool21)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0019 : BasePool := (.node pool22 pool23)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0020 : BasePool := (.node gPool1_poolPart0018
    gPool1_poolPart0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0021 : BasePool := (.node gPool1_poolPart0017
    gPool1_poolPart0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0022 : BasePool := (.node pool24 pool25)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0023 : BasePool := (.node pool26 pool27)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0024 : BasePool := (.node gPool1_poolPart0022
    gPool1_poolPart0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0025 : BasePool := (.node pool28 pool29)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0026 : BasePool := (.node pool30 pool31)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0027 : BasePool := (.node gPool1_poolPart0025
    gPool1_poolPart0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0028 : BasePool := (.node gPool1_poolPart0024
    gPool1_poolPart0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0029 : BasePool := (.node gPool1_poolPart0021
    gPool1_poolPart0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0030 : BasePool := (.node gPool1_poolPart0014
    gPool1_poolPart0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0031 : BasePool := (.node pool32 pool33)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0032 : BasePool := (.node pool34 pool35)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0033 : BasePool := (.node gPool1_poolPart0031
    gPool1_poolPart0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0034 : BasePool := (.node pool36 pool37)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0035 : BasePool := (.node pool38 pool39)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0036 : BasePool := (.node gPool1_poolPart0034
    gPool1_poolPart0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0037 : BasePool := (.node gPool1_poolPart0033
    gPool1_poolPart0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0038 : BasePool := (.node pool40 pool41)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0039 : BasePool := (.node pool42 pool43)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0040 : BasePool := (.node gPool1_poolPart0038
    gPool1_poolPart0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0041 : BasePool := (.node pool44 pool45)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0042 : BasePool := (.node pool46 pool47)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0043 : BasePool := (.node gPool1_poolPart0041
    gPool1_poolPart0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0044 : BasePool := (.node gPool1_poolPart0040
    gPool1_poolPart0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0045 : BasePool := (.node gPool1_poolPart0037
    gPool1_poolPart0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0046 : BasePool := (.node pool48 pool49)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0047 : BasePool := (.node pool50 pool51)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0048 : BasePool := (.node gPool1_poolPart0046
    gPool1_poolPart0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0049 : BasePool := (.node pool52 pool53)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0050 : BasePool := (.node pool54 pool55)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0051 : BasePool := (.node gPool1_poolPart0049
    gPool1_poolPart0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0052 : BasePool := (.node gPool1_poolPart0048
    gPool1_poolPart0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0053 : BasePool := (.node pool56 pool57)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0054 : BasePool := (.node pool58 pool59)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0055 : BasePool := (.node gPool1_poolPart0053
    gPool1_poolPart0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0056 : BasePool := (.node pool60 pool61)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0057 : BasePool := (.node pool62 pool63)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0058 : BasePool := (.node gPool1_poolPart0056
    gPool1_poolPart0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0059 : BasePool := (.node gPool1_poolPart0055
    gPool1_poolPart0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0060 : BasePool := (.node gPool1_poolPart0052
    gPool1_poolPart0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0061 : BasePool := (.node gPool1_poolPart0045
    gPool1_poolPart0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1_poolPart0062 : BasePool := (.node gPool1_poolPart0030
    gPool1_poolPart0061)

noncomputable def pool : BasePool := gPool1_poolPart0062

theorem pool_ok : poolValid 17 19 dirs17 dirs19 pool = true := by
  simp only [pool, poolValid, pool0_ok, pool1_ok, pool2_ok, pool3_ok, pool4_ok, pool5_ok,
    pool6_ok, pool7_ok, pool8_ok, pool9_ok, pool10_ok, pool11_ok, pool12_ok, pool13_ok, pool14_ok,
    pool15_ok, pool16_ok, pool17_ok, pool18_ok, pool19_ok, pool20_ok, pool21_ok, pool22_ok,
    pool23_ok, pool24_ok, pool25_ok, pool26_ok, pool27_ok, pool28_ok, pool29_ok, pool30_ok,
    pool31_ok, pool32_ok, pool33_ok, pool34_ok, pool35_ok, pool36_ok, pool37_ok, pool38_ok,
    pool39_ok, pool40_ok, pool41_ok, pool42_ok, pool43_ok, pool44_ok, pool45_ok, pool46_ok,
    pool47_ok, pool48_ok, pool49_ok, pool50_ok, pool51_ok, pool52_ok, pool53_ok, pool54_ok,
    pool55_ok, pool56_ok, pool57_ok, pool58_ok, pool59_ok, pool60_ok, pool61_ok, pool62_ok,
    pool63_ok, Bool.and_self]

end Sun273568.Quad.Geo1
