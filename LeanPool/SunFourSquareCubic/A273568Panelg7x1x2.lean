/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x1x2 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x1x2f0` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f0 : Tree := (.split (.leaf [e7x391])
 (.split (.leaf [e7x392,e7x393,e7x394,e7x395,e7x396,e7x397])
 (.leaf [e7x408])
 (.leaf [e7x392,e7x393,e7x394,e7x396,e7x397,e7x409])
 (.leaf [e7x391]))
 (.split (.leaf [e7x480,e7x424,e7x425,e7x395,e7x420,e7x410])
 (.leaf [e7x392, e7x424, e7x420, e7x410, e7x411, e7x412, e7x400, e7x426, e7x401, e7x567, e7x427,
   e7x415, e7x428, e7x568, e7x429])
 (.leaf [e7x392, e7x424, e7x425, e7x420, e7x410, e7x411, e7x412, e7x400, e7x426, e7x401, e7x427,
   e7x415, e7x429])
 (.leaf [e7x392, e7x424, e7x394, e7x395, e7x420, e7x398, e7x399, e7x400, e7x426, e7x401, e7x427,
   e7x428, e7x429]))
 (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x391])))
theorem okg7x1x2f0 : certify 7 ds7 9 true (1, 2, 4) (1, 0, 0) (0, 1, 1) g7x1x2f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f1` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f1 : Tree := (.split (.split (.leaf [e7x434])
 (.leaf [e7x434])
 (.leaf [e7x434])
 (.leaf [e7x434]))
 (.split (.leaf [e7x436, e7x438, e7x439, e7x440, e7x441, e7x444, e7x445, e7x446, e7x461, e7x455,
   e7x453, e7x463, e7x472, e7x565, e7x578, e7x579])
 (.leaf [e7x449])
 (.leaf [e7x449])
 (.leaf [e7x436, e7x438, e7x440, e7x459, e7x442, e7x443, e7x445, e7x446, e7x580, e7x455, e7x453,
   e7x581, e7x463, e7x464, e7x472, e7x539, e7x454, e7x582, e7x583]))
 (.leaf [e7x434])
 (.split (.leaf [e7x434])
 (.leaf [e7x436,e7x450,e7x451,e7x438,e7x448,e7x439,e7x440])
 (.leaf [e7x436, e7x448, e7x439, e7x440, e7x441, e7x465, e7x444, e7x445, e7x446, e7x473, e7x471,
   e7x463, e7x584, e7x539, e7x585, e7x586, e7x587, e7x588])
 (.leaf [e7x436,e7x450,e7x451,e7x438,e7x448,e7x474,e7x440])))
theorem okg7x1x2f1 : certify 7 ds7 9 true (1, 2, 4) (-1, 0, 0) (0, 1, 1) g7x1x2f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f2` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f2 : Tree :=
  (.split (.split (.leaf [e7x478, e7x479, e7x480, e7x481, e7x425, e7x482, e7x410, e7x483, e7x484,
    e7x485, e7x486, e7x487, e7x488, e7x489])
 (.leaf [e7x478, e7x480, e7x481, e7x425, e7x491, e7x410, e7x484, e7x485, e7x486, e7x401, e7x488,
   e7x492, e7x489])
 (.leaf [e7x478, e7x479, e7x480, e7x481, e7x491, e7x497, e7x465, e7x486, e7x488, e7x498, e7x489,
   e7x499, e7x500, e7x433])
 (.leaf [e7x478, e7x479, e7x480, e7x481, e7x425, e7x484, e7x485, e7x486, e7x487, e7x488, e7x489,
   e7x494, e7x503, e7x504]))
 (.split (.leaf [e7x478, e7x480, e7x425, e7x491, e7x410, e7x496, e7x412, e7x400, e7x486, e7x401,
   e7x488, e7x492, e7x493, e7x506, e7x489])
 (.leaf [e7x449])
 (.leaf [e7x449])
 (.leaf [e7x478, e7x479, e7x480, e7x505, e7x491, e7x411, e7x412, e7x486, e7x488, e7x489, e7x494,
   e7x589, e7x499, e7x590, e7x591]))
 (.leaf [e7x449])
 (.split (.split (.leaf [e7x436, e7x450, e7x451, e7x448, e7x439, e7x440, e7x497, e7x484, e7x485,
   e7x486, e7x488, e7x508, e7x509, e7x592, e7x593])
 (.leaf [e7x436,e7x451,e7x448,e7x439,e7x491,e7x440])
 (.leaf [e7x434])
 (.leaf [e7x434]))
 (.split (.leaf [e7x478,e7x436,e7x480,e7x481,e7x448,e7x439,e7x491,e7x440])
 (.leaf [e7x478,e7x436,e7x480,e7x437])
 (.leaf [e7x434])
 (.leaf [e7x434]))
 (.leaf [e7x434])
 (.leaf [e7x434])))
theorem okg7x1x2f2 : certify 7 ds7 9 true (1, 2, 4) (0, 1, 0) (1, 0, 1) g7x1x2f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f3` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f3 : Tree := (.split (.leaf [e7x391])
 (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x408])
 (.leaf [e7x408]))
 (.split (.leaf [e7x435, e7x458, e7x393, e7x397, e7x441, e7x443, e7x413, e7x511, e7x512, e7x513,
   e7x514, e7x515, e7x516, e7x517, e7x518, e7x519, e7x520])
 (.leaf [e7x408])
 (.leaf [e7x435, e7x458, e7x474, e7x397, e7x523, e7x442, e7x443, e7x445, e7x446, e7x402, e7x594,
   e7x564, e7x595, e7x525, e7x596, e7x597])
 (.leaf [e7x435, e7x458, e7x393, e7x438, e7x397, e7x523, e7x459, e7x442, e7x443, e7x445, e7x446,
   e7x512, e7x464]))
 (.split (.leaf [e7x470, e7x451, e7x536, e7x523, e7x441, e7x442, e7x446, e7x511, e7x527, e7x598,
   e7x530, e7x457, e7x476, e7x532, e7x599, e7x513, e7x540, e7x534])
 (.leaf [e7x450, e7x393, e7x523, e7x441, e7x442, e7x443, e7x413, e7x511, e7x527, e7x512, e7x529,
   e7x530, e7x531, e7x457, e7x532, e7x513, e7x516, e7x533, e7x520])
 (.leaf [e7x450, e7x451, e7x438, e7x440, e7x441, e7x442, e7x443, e7x466, e7x446, e7x455, e7x512,
   e7x457, e7x476, e7x539, e7x600, e7x454, e7x520, e7x601])
 (.leaf [e7x450, e7x451, e7x438, e7x536, e7x440, e7x441, e7x442, e7x443, e7x466, e7x446, e7x457,
   e7x476, e7x539, e7x540, e7x520])))
theorem okg7x1x2f3 : certify 7 ds7 9 true (1, 2, 4) (0, -1, 0) (1, 0, 1) g7x1x2f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f4` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f4 : Tree := (.split (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x479, e7x450, e7x451, e7x425, e7x483, e7x484, e7x485, e7x486, e7x487, e7x548, e7x602,
   e7x549, e7x471, e7x547, e7x603, e7x504])
 (.leaf [e7x479, e7x450, e7x451, e7x482, e7x497, e7x483, e7x484, e7x486, e7x487, e7x548, e7x549,
   e7x550, e7x604, e7x477, e7x546, e7x417, e7x501]))
 (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x551, e7x470, e7x394, e7x396, e7x482, e7x483, e7x545, e7x486, e7x487, e7x511, e7x553,
   e7x476, e7x555, e7x556, e7x605])
 (.leaf [e7x551, e7x470, e7x394, e7x536, e7x396, e7x399, e7x485, e7x487, e7x511, e7x553, e7x476,
   e7x558, e7x555, e7x559, e7x556, e7x560]))
 (.leaf [e7x434])
 (.split (.leaf [e7x551, e7x470, e7x481, e7x536, e7x482, e7x459, e7x483, e7x487, e7x511, e7x606,
   e7x607, e7x476, e7x558, e7x555, e7x559, e7x608, e7x609])
 (.leaf [e7x551, e7x470, e7x451, e7x438, e7x536, e7x446, e7x487, e7x511, e7x561, e7x553, e7x475,
   e7x476, e7x555, e7x599, e7x610, e7x519, e7x609])
 (.leaf [e7x434])
 (.leaf [e7x434])))
theorem okg7x1x2f4 : certify 7 ds7 9 true (1, 2, 4) (0, 0, 1) (1, 1, 0) g7x1x2f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f5` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f5 : Tree :=
  (.split (.split (.leaf [e7x392, e7x425, e7x420, e7x570, e7x410, e7x411, e7x412, e7x611, e7x447,
    e7x574, e7x415, e7x564])
 (.leaf [e7x392,e7x424,e7x419,e7x420,e7x570,e7x410])
 (.leaf [e7x449])
 (.split (.leaf [e7x392, e7x419, e7x420, e7x570, e7x410, e7x411, e7x412, e7x400, e7x447, e7x573,
   e7x574, e7x564, e7x565, e7x406])
 (.leaf [e7x392, e7x418, e7x575, e7x419, e7x420, e7x570, e7x410, e7x411, e7x398, e7x400, e7x413,
   e7x573, e7x565, e7x576])
 (.leaf [e7x435,e7x480,e7x575,e7x419,e7x570,e7x410,e7x411,e7x400,e7x447,e7x573,e7x574,e7x567])
 (.leaf [e7x435,e7x418,e7x469,e7x575])))
 (.leaf [e7x408])
 (.split (.leaf [e7x449])
 (.leaf [e7x449])
 (.leaf [e7x449])
 (.leaf [e7x449]))
 (.leaf [e7x449]))
theorem okg7x1x2f5 : certify 7 ds7 9 true (1, 2, 4) (0, 0, -1) (1, 1, 0) g7x1x2f5 = true := by
  decide +kernel
end Sun273568.Panels
