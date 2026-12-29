/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x1x3 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x1x3f0` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f0 : Tree := (.split (.leaf [e7x612])
 (.split (.split (.leaf [e7x613, e7x544, e7x614, e7x615, e7x394, e7x616, e7x396, e7x617, e7x618,
   e7x399, e7x545, e7x426, e7x619, e7x705])
 (.leaf [e7x615, e7x394, e7x616, e7x396, e7x617, e7x618, e7x399, e7x545, e7x426, e7x619, e7x427,
   e7x428, e7x620, e7x624])
 (.leaf [e7x613, e7x625, e7x614, e7x615, e7x394, e7x616, e7x396, e7x411, e7x618, e7x399, e7x611,
   e7x626, e7x426, e7x619])
 (.leaf [e7x478, e7x544, e7x458, e7x615, e7x394, e7x616, e7x396, e7x617, e7x398, e7x399, e7x545,
   e7x627, e7x628, e7x619]))
 (.split (.split (.split (.leaf [e7x544,e7x614,e7x615,e7x394,e7x616,e7x396,e7x629])
 (.leaf [e7x612])
 (.leaf [e7x612])
 (.leaf [e7x391]))
 (.leaf [e7x612])
 (.leaf [e7x612])
 (.leaf [e7x391]))
 (.leaf [e7x612])
 (.leaf [e7x612])
 (.leaf [e7x391]))
 (.leaf [e7x612])
 (.leaf [e7x391]))
 (.split (.leaf [e7x612])
 (.leaf [e7x612])
 (.leaf [e7x612])
 (.leaf [e7x612]))
 (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x391])))
theorem okg7x1x3f0 : certify 7 ds7 9 true (2, 5, 5) (1, 0, 0) (0, 1, 1) g7x1x3f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f1` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f1 : Tree :=
  (.split (.split (.leaf [e7x436, e7x630, e7x631, e7x505, e7x632, e7x440, e7x633, e7x465, e7x484,
    e7x634, e7x635, e7x636, e7x637, e7x638])
 (.split (.leaf [e7x436,e7x630,e7x631,e7x505,e7x639,e7x474,e7x632])
 (.leaf [e7x436,e7x630,e7x631,e7x505,e7x639,e7x474,e7x632])
 (.leaf [e7x436,e7x630,e7x631,e7x505,e7x639,e7x474,e7x632])
 (.leaf [e7x436,e7x630,e7x631,e7x505,e7x639,e7x474,e7x440]))
 (.leaf [e7x436,e7x631,e7x505,e7x639,e7x632,e7x440])
 (.leaf [e7x630,e7x631,e7x505,e7x474,e7x632,e7x440]))
 (.split (.leaf [e7x436, e7x630, e7x639, e7x474, e7x632, e7x440, e7x441, e7x633, e7x445, e7x641,
   e7x463, e7x649, e7x706, e7x539])
 (.leaf [e7x650])
 (.leaf [e7x449])
 (.leaf [e7x650]))
 (.split (.leaf [e7x436,e7x505,e7x639,e7x632,e7x652,e7x633,e7x640,e7x653,e7x445,e7x641,e7x636])
 (.leaf [e7x449])
 (.leaf [e7x449])
 (.leaf [e7x436,e7x630,e7x639,e7x474,e7x632,e7x652,e7x633,e7x465,e7x445,e7x641,e7x447,e7x636]))
 (.split (.leaf [e7x630,e7x631,e7x474,e7x440,e7x441,e7x633,e7x642,e7x445,e7x446,e7x487,e7x511])
 (.leaf [e7x650])
 (.leaf [e7x436,e7x630,e7x639,e7x474,e7x440,e7x441,e7x633,e7x465,e7x647,e7x445,e7x446,e7x636])
 (.leaf [e7x650])))
theorem okg7x1x3f1 : certify 7 ds7 9 true (2, 5, 5) (-1, 0, 0) (0, 1, 1) g7x1x3f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f2` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f2 : Tree := (.split (.split (.leaf [e7x612])
 (.leaf [e7x612])
 (.split (.leaf [e7x613, e7x614, e7x654, e7x655, e7x656, e7x618, e7x465, e7x484, e7x634, e7x487,
   e7x657, e7x658, e7x659, e7x660, e7x661, e7x662])
 (.leaf [e7x478, e7x614, e7x654, e7x615, e7x655, e7x616, e7x656, e7x618, e7x465, e7x484, e7x634,
   e7x635, e7x495, e7x660])
 (.leaf [e7x478, e7x480, e7x654, e7x615, e7x655, e7x616, e7x656, e7x618, e7x640, e7x653, e7x634,
   e7x635, e7x665, e7x660])
 (.split (.leaf [e7x478, e7x614, e7x654, e7x655, e7x656, e7x618, e7x465, e7x484, e7x634, e7x487,
   e7x666, e7x665])
 (.leaf [e7x478, e7x614, e7x654, e7x615, e7x655, e7x656, e7x618, e7x465, e7x484, e7x634, e7x487,
   e7x665, e7x659, e7x660])
 (.leaf [e7x478, e7x614, e7x654, e7x615, e7x655, e7x656, e7x618, e7x640, e7x484, e7x634, e7x487,
   e7x667, e7x577])
 (.leaf [e7x478,e7x436,e7x614,e7x654])))
 (.leaf [e7x478, e7x480, e7x654, e7x655, e7x484, e7x487, e7x668, e7x666, e7x669, e7x670, e7x671,
   e7x658, e7x672, e7x673, e7x674, e7x660, e7x661]))
 (.split (.leaf [e7x612])
 (.leaf [e7x612])
 (.leaf [e7x449])
 (.leaf [e7x478, e7x480, e7x654, e7x615, e7x505, e7x616, e7x656, e7x411, e7x618, e7x640, e7x653,
   e7x665, e7x499, e7x660]))
 (.leaf [e7x449])
 (.split (.leaf [e7x436, e7x630, e7x654, e7x451, e7x655, e7x632, e7x440, e7x497, e7x484, e7x634,
   e7x635, e7x678])
 (.leaf [e7x436, e7x654, e7x655, e7x656, e7x497, e7x640, e7x653, e7x634, e7x635, e7x679, e7x415,
   e7x707, e7x708, e7x682, e7x709, e7x691, e7x710])
 (.leaf [e7x436, e7x505, e7x632, e7x440, e7x633, e7x640, e7x484, e7x634, e7x635, e7x636, e7x679,
   e7x643, e7x415, e7x644, e7x463, e7x683])
 (.leaf [e7x436, e7x630, e7x654, e7x631, e7x505, e7x632, e7x440, e7x633, e7x484, e7x634, e7x635,
   e7x680, e7x649, e7x681])))
theorem okg7x1x3f2 : certify 7 ds7 9 true (2, 5, 5) (0, 1, 0) (1, 0, 1) g7x1x3f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f3` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f3 : Tree := (.split (.leaf [e7x391])
 (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x435, e7x625, e7x458, e7x424, e7x629, e7x628, e7x711, e7x712, e7x713, e7x714, e7x715,
   e7x716, e7x520, e7x717])
 (.leaf [e7x435, e7x458, e7x536, e7x718, e7x629, e7x441, e7x398, e7x642, e7x627, e7x628, e7x719,
   e7x720, e7x721, e7x722, e7x723, e7x724]))
 (.leaf [e7x650])
 (.split (.leaf [e7x650])
 (.leaf [e7x650])
 (.leaf [e7x650])
 (.leaf [e7x650])))
theorem okg7x1x3f3 : certify 7 ds7 9 true (2, 5, 5) (0, -1, 0) (1, 0, 1) g7x1x3f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f4` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f4 : Tree := (.split (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x613, e7x684, e7x450, e7x451, e7x484, e7x487, e7x471, e7x685, e7x566, e7x686, e7x687,
   e7x688, e7x689, e7x690, e7x490, e7x691, e7x692])
 (.split (.leaf [e7x613, e7x544, e7x450, e7x451, e7x482, e7x497, e7x484, e7x545, e7x487, e7x636,
   e7x686, e7x697, e7x690, e7x698, e7x692, e7x699])
 (.leaf [e7x613, e7x544, e7x450, e7x451, e7x394, e7x396, e7x482, e7x497, e7x484, e7x545, e7x487,
   e7x636, e7x690, e7x725])
 (.split (.leaf [e7x613, e7x544, e7x450, e7x451, e7x482, e7x497, e7x484, e7x545, e7x487, e7x636,
   e7x509, e7x566])
 (.leaf [e7x613, e7x544, e7x450, e7x451, e7x394, e7x482, e7x497, e7x484, e7x545, e7x487, e7x636,
   e7x509, e7x690, e7x698])
 (.leaf [e7x613,e7x544,e7x630,e7x450])
 (.leaf [e7x613, e7x544, e7x450, e7x451, e7x394, e7x482, e7x497, e7x484, e7x545, e7x487, e7x511,
   e7x726, e7x581]))
 (.leaf [e7x613, e7x684, e7x450, e7x451, e7x394, e7x396, e7x482, e7x497, e7x484, e7x545, e7x487,
   e7x511, e7x509, e7x690])))
 (.split (.leaf [e7x391])
 (.leaf [e7x391])
 (.leaf [e7x613, e7x684, e7x450, e7x631, e7x394, e7x396, e7x482, e7x545, e7x627, e7x487, e7x511,
   e7x509, e7x727, e7x690])
 (.leaf [e7x650]))
 (.split (.leaf [e7x436, e7x630, e7x450, e7x451, e7x655, e7x632, e7x440, e7x497, e7x484, e7x634,
   e7x635, e7x678])
 (.leaf [e7x630, e7x450, e7x451, e7x482, e7x497, e7x484, e7x634, e7x487, e7x511, e7x606, e7x700,
   e7x553, e7x728, e7x701, e7x559, e7x672, e7x692])
 (.leaf [e7x436, e7x630, e7x450, e7x631, e7x505, e7x632, e7x440, e7x497, e7x484, e7x634, e7x635,
   e7x680, e7x649, e7x681])
 (.leaf [e7x630, e7x631, e7x632, e7x440, e7x497, e7x465, e7x484, e7x634, e7x487, e7x511, e7x606,
   e7x645, e7x646, e7x700, e7x648, e7x702]))
 (.leaf [e7x650]))
theorem okg7x1x3f4 : certify 7 ds7 9 true (2, 5, 5) (0, 0, 1) (1, 1, 0) g7x1x3f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f5` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f5 : Tree := (.split (.leaf [e7x612])
 (.split (.leaf [e7x612])
 (.leaf [e7x612])
 (.leaf [e7x729, e7x625, e7x419, e7x651, e7x409, e7x411, e7x611, e7x626, e7x641, e7x573, e7x530,
   e7x705, e7x730, e7x571, e7x731, e7x732])
 (.leaf [e7x729, e7x625, e7x458, e7x733, e7x409, e7x611, e7x506, e7x734, e7x713, e7x714, e7x715,
   e7x716, e7x735, e7x736]))
 (.split (.leaf [e7x449])
 (.leaf [e7x449])
 (.leaf [e7x449])
 (.leaf [e7x449]))
 (.leaf [e7x449]))
theorem okg7x1x3f5 : certify 7 ds7 9 true (2, 5, 5) (0, 0, -1) (1, 1, 0) g7x1x3f5 = true := by
  decide +kernel
end Sun273568.Panels
