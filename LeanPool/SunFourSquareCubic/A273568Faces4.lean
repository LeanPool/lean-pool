/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Moves

/-! # Faces4 -/

@[expose] public section

namespace Sun273568.Geo


/-- Subdivision tree `t24` for the faces4 case. -/
def t24 : Tree := (.branch (.branch (.leaf [a212])
 (.leaf [a873,a886,a213,a874,a875,a877,a887,a217,a207,a219,a220,a885])
 (.leaf [a888])
 (.leaf [a873,a886,a889,a890,a891,a343,a892,a217,a207,a893]))
 (.leaf [a888])
 (.leaf [a212])
 (.branch (.leaf [a889,a890,a894,a895,a897,a877,a892,a217,a207,a219,a220,a884])
 (.leaf [a889,a874,a894,a895,a898,a892,a899,a207,a896,a219,a900,a901])
 (.branch (.leaf [a873,a886,a889,a874,a895,a877,a892,a217,a207,a219,a220,a884])
 (.leaf [a888])
 (.leaf [a888])
 (.leaf [a886,a889,a890,a895,a877,a892,a217,a207,a896,a219,a220,a884]))
 (.branch (.leaf [a280])
 (.leaf [a260,a890,a894,a300,a895,a898,a892,a217,a207,a263])
 (.leaf [a260,a890,a894,a895,a877,a898,a892,a217,a207,a896])
 (.leaf [a902]))))
theorem check24 : ok (3,3,5) (1,0,0) (0,1,1) t24 = true := by decide +kernel

/-- Subdivision tree `t25` for the faces4 case. -/
def t25 : Tree := (.branch (.branch (.leaf [a902])
 (.branch (.leaf [a280])
 (.leaf [a280])
 (.leaf [a911,a354,a912,a903,a277,a915,a307,a913,a909])
 (.leaf [a280]))
 (.leaf [a354,a912,a903,a916,a343,a266,a285,a913,a909,a914])
 (.leaf [a902]))
 (.branch (.leaf [a911,a917,a918,a903,a277,a919,a307,a286,a302,a472,a924,a290,a909,a263])
 (.leaf [a246,a248,a925,a912,a919,a898,a401,a266,a286,a926,a924,a290,a909,a263])
 (.leaf [a911,a248,a925,a912,a277,a919,a307,a286,a927,a290,a928,a920,a263])
 (.branch (.leaf [a930,a248,a931,a912,a315,a474,a924,a290,a909])
 (.leaf [a385,a248,a931,a912,a903,a300,a929,a472,a924,a290,a909])
 (.leaf [a248,a912,a903,a300,a277,a919,a898,a401,a266,a286,a932,a472,a924,a290,a909,a263])
 (.leaf [a385,a248,a319,a912,a315,a474,a924,a290,a909])))
 (.branch (.leaf [a911,a925,a912,a916,a906,a307,a913,a909,a298,a933,a910])
 (.leaf [a911,a925,a912,a934,a277,a307,a913,a269,a922,a298,a933,a935])
 (.leaf [a911,a311,a925,a912,a936,a913,a909])
 (.leaf [a911,a912,a903,a277,a906,a307,a913,a909,a922,a298,a933,a910]))
 (.leaf [a280]))
theorem check25 : ok (3,3,5) (-1,0,0) (0,1,1) t25 = true := by decide +kernel

/-- Subdivision tree `t26` for the faces4 case. -/
def t26 : Tree := (.branch (.branch (.leaf [a888])
 (.leaf [a888])
 (.leaf [a944,a254,a255,a216,a322,a347,a325,a945,a946,a947,a337,a943])
 (.leaf [a341,a354,a254,a255,a904,a343,a892,a945,a345,a941,a335,a948,a943]))
 (.leaf [a888])
 (.leaf [a212])
 (.branch (.leaf [a341,a354,a359,a916,a343,a325,a949,a945,a332,a362,a946,a947,a336,a943])
 (.branch (.leaf [a341,a254,a255,a216,a916,a343,a325,a945,a946,a947,a336,a943])
 (.leaf [a212])
 (.leaf [a212])
 (.leaf [a341,a354,a255,a916,a343,a325,a945,a362,a946,a947,a336,a943]))
 (.leaf [a341,a359,a216,a916,a343,a266,a913,a362,a946,a947,a372,a943])
 (.branch (.leaf [a902])
 (.leaf [a341,a354,a359,a916,a343,a325,a266,a945,a332,a362,a946,a947,a336,a943])
 (.leaf [a341,a354,a359,a903,a916,a343,a266,a945,a909,a943])
 (.leaf [a902]))))
theorem check26 : ok (3,3,5) (0,1,0) (1,0,1) t26 = true := by decide +kernel

/-- Subdivision tree `t27` for the faces4 case. -/
def t27 : Tree := (.branch (.branch (.leaf [a902])
 (.leaf [a248,a890,a300,a895,a957,a898,a892,a899,a380,a381,a958,a959,a235,a263])
 (.branch (.leaf [a902])
 (.leaf [a248,a260,a890,a300,a960,a961,a962,a899,a381,a963,a964,a235])
 (.leaf [a902])
 (.leaf [a902]))
 (.leaf [a902]))
 (.branch (.leaf [a246,a248,a260,a895,a961,a951,a899,a963,a964,a235,a263])
 (.leaf [a246,a248,a260,a213,a313,a899,a963,a964,a235])
 (.leaf [a246,a248,a260,a458,a960,a961,a899,a463,a397,a963,a964,a966,a965])
 (.leaf [a248,a260,a300,a960,a961,a951,a899,a397,a963,a964,a235,a263]))
 (.branch (.leaf [a260,a276,a399,a300,a960,a961,a401,a954,a970,a929,a924,a290,a909,a263])
 (.leaf [a246,a248,a260,a912,a960,a961,a401,a954,a924,a971,a909,a972,a405])
 (.leaf [a246,a248,a925,a912,a919,a898,a401,a266,a954,a973,a924,a290,a909,a263])
 (.branch (.leaf [a385,a248,a319,a912,a974,a955,a924,a290,a909])
 (.leaf [a248,a912,a903,a300,a960,a919,a898,a401,a266,a378,a954,a929,a924,a290,a909,a263])
 (.leaf [a385,a248,a319,a912,a903,a300,a929,a472,a924,a290,a909])
 (.leaf [a385,a248,a319,a912,a974,a955,a924,a290,a909])))
 (.leaf [a902]))
theorem check27 : ok (3,3,5) (0,-1,0) (1,0,1) t27 = true := by decide +kernel

/-- Subdivision tree `t28` for the faces4 case. -/
def t28 : Tree := (.branch (.branch (.branch (.leaf [a888])
 (.leaf [a873,a354,a889,a890,a891,a343,a892,a327,a880,a977,a379,a207,a893])
 (.leaf [a341,a354,a254,a890,a904,a343,a892,a327,a880,a940,a978,a345,a381,a943])
 (.leaf [a341,a354,a889,a890,a904,a891,a343,a892,a327,a880,a328,a881,a329,a979,a345,a381]))
 (.leaf [a354,a889,a890,a975,a891,a343,a892,a217,a381,a435,a980,a948,a893])
 (.leaf [a341,a354,a890,a418,a904,a343,a892,a945,a345,a981,a381,a914])
 (.leaf [a930,a354,a319,a890,a418,a975,a422,a976,a981,a948,a982]))
 (.leaf [a280])
 (.leaf [a902])
 (.branch (.leaf [a902])
 (.leaf [a902])
 (.leaf [a902])
 (.leaf [a902])))
theorem check28 : ok (3,3,5) (0,0,1) (1,1,0) t28 = true := by decide +kernel

/-- Subdivision tree `t29` for the faces4 case. -/
def t29 : Tree := (.branch (.branch (.leaf [a888])
 (.leaf [a888])
 (.leaf [a212])
 (.leaf [a873,a311,a886,a254,a989,a255]))
 (.branch (.leaf [a888])
 (.leaf [a888])
 (.branch (.leaf [a873,a311,a886,a254,a213,a255])
 (.leaf [a246,a311,a248,a925,a213,a313,a228,a924,a996,a997])
 (.leaf [a873,a311,a886,a925,a213,a313,a228,a924,a290,a463])
 (.leaf [a246,a311,a248,a925,a213,a313,a228,a924,a290,a463]))
 (.leaf [a246,a311,a248,a925,a213,a936,a955,a924,a990,a463]))
 (.branch (.leaf [a212])
 (.branch (.leaf [a873,a311,a886,a254,a989,a255])
 (.leaf [a246,a311,a254,a989,a255,a313,a1004,a924,a290,a293,a992,a999])
 (.leaf [a246,a311,a925,a989,a912,a313,a1004,a1006,a290,a269])
 (.leaf [a246,a311,a925,a989,a912,a313,a1004,a924,a290,a293,a999,a1000]))
 (.leaf [a212])
 (.leaf [a246,a944,a925,a989,a912,a313,a474,a470,a290,a293,a999,a1000]))
 (.branch (.branch (.leaf [a246,a311,a925,a989,a313,a228,a924,a290,a463,a293,a294,a1000])
 (.leaf [a246,a311,a248,a925,a989,a912])
 (.leaf [a246,a311,a248,a925,a989,a912])
 (.leaf [a246,a311,a248,a925,a989,a912]))
 (.leaf [a246,a311,a248,a925,a989,a912])
 (.leaf [a246,a311,a248,a925,a989,a912])
 (.leaf [a246,a311,a248,a925,a989,a912])))
theorem check29 : ok (3,3,5) (0,0,-1) (1,1,0) t29 = true := by decide +kernel
end Sun273568.Geo
