/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Moves

/-! # Faces1 -/

@[expose] public section

namespace Sun273568.Geo


/-- Subdivision tree `t6` for the faces1 case. -/
def t6 : Tree := (.branch (.branch (.leaf [a212])
 (.leaf [a213,a214,a215,a216,a204,a205,a217,a218,a219,a220,a221])
 (.leaf [a212])
 (.leaf [a222]))
 (.branch (.leaf [a237, a238, a226, a239, a227, a228, a240, a230, a241, a242, a231, a232, a233,
   a243, a235, a244, a245])
 (.leaf [a246,a247,a248,a249,a213,a214])
 (.branch (.leaf [a246,a247,a249,a213,a237,a226,a228,a230,a233,a251,a243,a235,a252])
 (.leaf [a246,a247,a253,a254,a213,a214])
 (.leaf [a246,a247,a254,a213,a255,a237,a228,a230,a233,a243,a235,a256])
 (.leaf [a246,a247,a249,a213,a214,a237,a228,a257,a230,a233,a243,a235]))
 (.branch (.leaf [a246,a247,a248,a214,a237,a228,a258,a240,a230,a231,a233,a235,a259])
 (.leaf [a246,a247,a248,a260,a213,a214])
 (.leaf [a246,a247,a248,a213,a214,a237,a228,a240,a230,a233,a261,a235])
 (.leaf [a246,a247,a248,a262,a214,a237,a228,a240,a230,a233,a235,a263])))
 (.leaf [a212])
 (.leaf [a222]))
theorem check6 : ok (0,4,4) (1,0,0) (0,1,1) t6 = true := by decide +kernel

/-- Subdivision tree `t7` for the faces1 case. -/
def t7 : Tree := (.branch (.branch (.leaf [a274])
 (.leaf [a275,a276,a277,a278,a279,a268,a269])
 (.leaf [a274])
 (.leaf [a280]))
 (.branch (.leaf [a299, a300, a277, a278, a279, a286, a301, a302, a287, a288, a303, a290, a304,
   a291, a305, a292, a293, a306, a295, a263])
 (.leaf [a246,a247,a248,a249,a275,a276])
 (.branch (.leaf [a246,a248,a249,a275,a308,a288,a309,a303,a290,a291,a293,a295,a263])
 (.leaf [a310,a311,a248,a249,a275,a276])
 (.leaf [a310,a248,a249,a275,a312,a313,a288,a303,a290,a293,a295,a263])
 (.leaf [a246,a248,a249,a275,a276,a299,a288,a303,a290,a293,a314,a295]))
 (.branch (.leaf [a247,a248,a249,a276,a315,a286,a288,a290,a293,a316,a306,a295,a263])
 (.leaf [a317,a247,a248,a249,a275,a276])
 (.leaf [a247,a248,a249,a275,a276,a300,a288,a318,a290,a293,a306,a295])
 (.leaf [a247,a248,a249,a319,a276,a237,a288,a290,a293,a306,a295,a263])))
 (.leaf [a274])
 (.leaf [a280]))
theorem check7 : ok (0,4,4) (-1,0,0) (0,1,1) t7 = true := by decide +kernel

/-- Subdivision tree `t8` for the faces1 case. -/
def t8 : Tree :=
  (.branch (.branch (.leaf [a341, a342, a320, a321, a323, a343, a325, a344, a328, a329, a331,
    a332, a345, a346, a338, a209, a339, a340])
 (.leaf [a212])
 (.branch (.branch (.leaf [a341, a342, a320, a312, a321, a323, a343, a264, a352, a349, a328,
   a329, a353, a331, a345])
 (.leaf [a274])
 (.leaf [a274])
 (.branch (.leaf [a341,a342,a354,a320,a312,a323,a343,a264,a352,a328,a329,a345])
 (.leaf [a341,a342,a320,a312,a321,a323,a343,a264,a352,a349,a328,a329,a353,a331,a345])
 (.leaf [a341,a342,a320,a312,a321,a323,a347,a264,a352,a349,a328,a329,a331,a345,a252])
 (.leaf [a341,a342,a354,a320,a312,a323,a343,a264,a355,a345])))
 (.leaf [a274])
 (.leaf [a274])
 (.branch (.leaf [a341,a342,a354,a320,a312,a323,a347,a264,a355,a345])
 (.leaf [a341,a342,a320,a312,a357,a321,a348,a349,a328,a329,a331,a345,a252])
 (.branch (.leaf [a341,a342,a320,a312,a357,a321,a355,a348,a349,a331,a345,a252])
 (.leaf [a341,a342,a320,a312,a357,a321,a355,a348,a349,a269,a252])
 (.leaf [a341,a320,a312,a308,a355,a356,a348,a349,a331,a345,a335,a336,a252])
 (.leaf [a341,a342,a354,a320,a312,a357,a355,a345]))
 (.leaf [a341,a342,a354,a320,a312,a358,a355,a345])))
 (.leaf [a341,a342,a354,a320,a255,a323,a343,a264,a328,a329,a345,a346]))
 (.leaf [a274])
 (.leaf [a212])
 (.branch (.leaf [a341,a342,a354,a320,a312,a358,a355,a333,a364,a211,a339,a340])
 (.branch (.branch (.leaf [a341,a342,a354,a320,a312,a358,a355,a345])
 (.branch (.leaf [a341,a342,a354,a320,a312,a357,a355,a345])
 (.leaf [a341,a320,a312,a308,a355,a356,a348,a349,a331,a345,a335,a336,a252])
 (.leaf [a341,a354,a320,a312,a308,a206,a345,a335,a336,a351])
 (.leaf [a341,a354,a320,a312,a308,a355,a356,a345,a335,a336,a351]))
 (.leaf [a341,a354,a320,a312,a308,a355,a356,a333,a364,a335,a336,a351,a371])
 (.leaf [a341,a342,a354,a320,a312,a358,a355,a345]))
 (.leaf [a212])
 (.leaf [a212])
 (.branch (.branch (.leaf [a341,a342,a354,a320,a312,a357,a355,a345])
 (.leaf [a341,a354,a320,a312,a308,a355,a356,a333,a364,a335,a372,a351])
 (.leaf [a341,a354,a320,a312,a308,a355,a356,a373,a333,a364,a335,a372])
 (.leaf [a341,a342,a354,a320,a312,a308,a355,a333,a364,a372]))
 (.leaf [a212])
 (.leaf [a212])
 (.leaf [a341,a354,a320,a312,a308,a355,a356,a373,a333,a364,a335,a372])))
 (.leaf [a274])
 (.leaf [a341, a354, a320, a359, a358, a323, a343, a266, a355, a344, a356, a332, a333, a364,
   a351, a367, a339, a340])))
theorem check8 : ok (0,4,4) (0,1,0) (1,0,1) t8 = true := by decide +kernel

/-- Subdivision tree `t9` for the faces1 case. -/
def t9 : Tree := (.branch (.branch (.leaf [a280])
 (.leaf [a248,a262,a214,a237,a378,a228,a375,a379,a380,a381,a233,a235,a263])
 (.branch (.leaf [a222])
 (.leaf [a317,a248,a260,a262,a214,a237,a228,a382,a384,a381])
 (.leaf [a317,a385,a248,a260,a319,a237,a228,a383,a241,a263])
 (.leaf [a222]))
 (.leaf [a280]))
 (.branch (.leaf [a246,a247,a248,a260,a214,a237,a389,a233,a396,a235])
 (.leaf [a246,a247,a248,a260,a213,a214])
 (.leaf [a317,a247,a248,a260,a214,a386,a389,a397])
 (.leaf [a317,a248,a260,a214,a237,a389,a398,a397,a233,a392,a235]))
 (.branch (.leaf [a317,a247,a260,a276,a237,a389,a288,a402,a290,a408,a397])
 (.leaf [a317,a247,a248,a260,a276,a386,a389,a397])
 (.leaf [a317,a247,a248,a249,a275,a276])
 (.leaf [a317,a247,a248,a249,a276,a237,a288,a409,a290,a397]))
 (.branch (.leaf [a280])
 (.branch (.leaf [a280])
 (.leaf [a317,a247,a374,a260,a319,a237,a302,a377,a295,a263])
 (.leaf [a317,a247,a260,a319,a276,a237,a412,a413,a414,a295])
 (.leaf [a280]))
 (.leaf [a247,a319,a276,a237,a415,a412,a288,a290,a416,a417,a410,a295,a263])
 (.leaf [a280])))
theorem check9 : ok (0,4,4) (0,-1,0) (1,0,1) t9 = true := by decide +kernel

/-- Subdivision tree `t10` for the faces1 case. -/
def t10 : Tree :=
  (.branch (.branch (.leaf [a341, a342, a354, a418, a323, a343, a421, a355, a422, a344, a345,
    a428, a429, a346, a338, a208, a339, a340])
 (.leaf [a222])
 (.leaf [a341,a342,a354,a320,a262,a323,a343,a265,a344,a428,a429,a338])
 (.branch (.branch (.leaf [a341, a342, a354, a319, a418, a323, a343, a265, a422, a344, a435,
   a432, a428, a429, a436])
 (.leaf [a280])
 (.branch (.leaf [a341,a342,a354,a320,a319,a323,a343,a265,a344,a435,a428,a429])
 (.leaf [a341,a342,a354,a319,a418,a323,a343,a265,a422,a344,a435,a432,a428,a429,a436])
 (.leaf [a341,a342,a354,a320,a319,a323,a343,a265,a344,a332])
 (.leaf [a341,a342,a354,a319,a418,a430,a343,a265,a422,a344,a435,a432,a428,a429,a259]))
 (.leaf [a280]))
 (.leaf [a280])
 (.branch (.leaf [a341,a342,a354,a320,a319,a430,a343,a265,a344,a332])
 (.leaf [a341,a342,a354,a319,a438,a418,a422,a344,a431,a432,a428,a429,a259])
 (.leaf [a341,a342,a354,a320,a319,a359,a344,a332])
 (.branch (.leaf [a341,a342,a354,a319,a359,a418,a422,a344,a332,a431,a432,a259])
 (.leaf [a341,a342,a354,a319,a359,a418,a268,a332,a431,a432,a259])
 (.leaf [a341,a342,a354,a320,a319,a359,a344,a332])
 (.leaf [a342,a354,a319,a315,a422,a344,a425,a426,a332,a437,a431,a432,a259])))
 (.leaf [a280])))
 (.leaf [a280])
 (.branch (.leaf [a341,a342,a354,a320,a319,a359,a424,a439,a332,a210,a339,a340])
 (.branch (.branch (.leaf [a341,a342,a354,a320,a319,a359,a344,a332])
 (.branch (.leaf [a341,a342,a354,a320,a319,a359,a344,a332])
 (.leaf [a342,a354,a319,a315,a422,a344,a425,a426,a332,a437,a431,a432,a259])
 (.leaf [a342,a354,a320,a319,a315,a344,a425,a426,a332,a437,a434])
 (.leaf [a342,a354,a320,a319,a315,a344,a425,a426,a207,a434]))
 (.leaf [a341,a342,a354,a320,a319,a359,a344,a332])
 (.leaf [a342,a354,a320,a319,a315,a424,a439,a425,a426,a332,a437,a434,a447]))
 (.leaf [a222])
 (.branch (.branch (.leaf [a341,a342,a354,a320,a319,a359,a344,a332])
 (.leaf [a342,a354,a320,a319,a315,a424,a439,a425,a448,a332,a437,a434])
 (.leaf [a341,a342,a354,a320,a319,a315,a424,a439,a448,a332])
 (.leaf [a342,a354,a320,a319,a315,a449,a424,a439,a425,a448,a332,a437]))
 (.leaf [a222])
 (.leaf [a342,a354,a320,a319,a315,a449,a424,a439,a425,a448,a332,a437])
 (.leaf [a222]))
 (.leaf [a222]))
 (.leaf [a342, a354, a320, a359, a358, a323, a343, a267, a355, a424, a439, a332, a437, a345,
   a434, a443, a339, a340])
 (.leaf [a280]))
 (.leaf [a222]))
theorem check10 : ok (0,4,4) (0,0,1) (1,1,0) t10 = true := by decide +kernel

/-- Subdivision tree `t11` for the faces1 case. -/
def t11 : Tree := (.branch (.branch (.leaf [a274])
 (.leaf [a254,a213,a255,a313,a326,a453,a228,a230,a408,a233,a451,a454,a256])
 (.leaf [a274])
 (.branch (.leaf [a212])
 (.leaf [a311,a253,a254,a213,a255,a313,a326,a293,a455,a456])
 (.leaf [a212])
 (.leaf [a310,a311,a253,a254,a312,a313,a238,a293,a457,a256])))
 (.branch (.leaf [a246,a247,a253,a249,a213,a313,a228,a468,a230,a463])
 (.leaf [a246,a247,a253,a249,a213,a214])
 (.leaf [a311,a253,a249,a213,a313,a469,a228,a462,a230,a463,a416])
 (.leaf [a246,a311,a253,a249,a213,a458,a469,a463]))
 (.branch (.leaf [a274])
 (.branch (.leaf [a274])
 (.leaf [a310,a311,a253,a254,a312,a313,a450,a230,a305,a256])
 (.leaf [a274])
 (.leaf [a310,a311,a253,a275,a312,a313,a472,a473,a230,a362]))
 (.leaf [a274])
 (.leaf [a310,a275,a312,a313,a398,a474,a470,a290,a362,a475,a293,a295,a256]))
 (.branch (.leaf [a246,a311,a253,a275,a313,a378,a469,a463,a293,a480,a295])
 (.leaf [a246,a311,a253,a249,a275,a458,a469,a463])
 (.leaf [a246,a311,a248,a249,a275,a313,a469,a293,a485,a295])
 (.leaf [a246,a311,a248,a249,a275,a276])))
theorem check11 : ok (0,4,4) (0,0,-1) (1,1,0) t11 = true := by decide +kernel
end Sun273568.Geo
