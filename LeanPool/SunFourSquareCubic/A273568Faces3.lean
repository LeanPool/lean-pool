/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Moves

/-! # Faces3 -/

@[expose] public section

namespace Sun273568.Geo


/-- Subdivision tree `t18` for the faces3 case. -/
def t18 : Tree := (.branch (.leaf [a723])
 (.branch (.leaf [a738, a499, a724, a488, a727, a728, a729, a730, a522, a492, a739, a731, a740,
   a733, a741, a734, a737, a496])
 (.branch (.branch (.branch (.leaf [a738,a499,a724,a488,a747,a507])
 (.leaf [a723])
 (.leaf [a723])
 (.leaf [a486]))
 (.leaf [a723])
 (.leaf [a723])
 (.leaf [a486]))
 (.leaf [a723])
 (.leaf [a723])
 (.leaf [a486]))
 (.leaf [a723])
 (.leaf [a486]))
 (.branch (.leaf [a723])
 (.leaf [a723])
 (.leaf [a723])
 (.leaf [a723]))
 (.branch (.leaf [a486])
 (.leaf [a486])
 (.leaf [a486])
 (.leaf [a486])))
theorem check18 : ok (2,5,5) (1,0,0) (0,1,1) t18 = true := by decide +kernel

/-- Subdivision tree `t19` for the faces3 case. -/
def t19 : Tree := (.branch (.branch (.leaf [a758,a545,a772,a573,a759,a760,a561,a773])
 (.leaf [a758,a545,a774,a583,a559,a775,a561,a773,a767,a554])
 (.leaf [a758,a545,a774,a772,a573,a759,a561,a765])
 (.leaf [a758,a545,a583,a772,a573,a760,a764,a773]))
 (.branch (.leaf [a774,a583,a772,a573,a559,a775,a597,a776,a561,a773])
 (.leaf [a778])
 (.leaf [a539])
 (.leaf [a778]))
 (.branch (.branch (.leaf [a545,a774,a791,a772,a786,a559,a787,a619,a561,a788,a766,a789,a614])
 (.leaf [a539])
 (.leaf [a539])
 (.branch (.leaf [a758,a545,a774,a583,a772,a627,a561,a773])
 (.leaf [a539])
 (.leaf [a539])
 (.leaf [a758,a545,a774,a583,a772,a627,a561,a773])))
 (.leaf [a539])
 (.leaf [a539])
 (.branch (.branch (.leaf [a758,a545,a774,a583,a772,a627,a561,a773])
 (.leaf [a545,a774,a583,a772,a786,a559,a775,a561,a773,a554])
 (.branch (.leaf [a758,a545,a774,a583,a772,a559,a775,a619,a561,a773])
 (.leaf [a539])
 (.leaf [a539])
 (.leaf [a545,a774,a583,a772,a786,a559,a775,a619,a561,a773]))
 (.leaf [a758,a545,a774,a583,a772,a627,a561,a773]))
 (.leaf [a539])
 (.leaf [a539])
 (.leaf [a774,a583,a772,a559,a775,a597,a776,a561,a773,a554])))
 (.branch (.branch (.leaf [a758,a654,a583,a573,a688,a796,a775,a798,a797,a548,a637,a799,a773])
 (.leaf [a778])
 (.branch (.leaf [a758,a545,a654,a583,a573,a800,a561,a773])
 (.leaf [a778])
 (.leaf [a758,a545,a774,a583,a573,a800,a561,a773])
 (.leaf [a778]))
 (.leaf [a778]))
 (.leaf [a778])
 (.branch (.branch (.leaf [a758,a545,a774,a583,a573,a800,a561,a773])
 (.leaf [a758,a774,a583,a573,a688,a559,a775,a561,a773,a767])
 (.leaf [a758,a545,a774,a583,a573,a800,a561,a773])
 (.branch (.leaf [a758,a545,a654,a583,a573,a559,a775,a798,a561,a773])
 (.leaf [a778])
 (.leaf [a758,a654,a583,a573,a688,a559,a775,a798,a561,a773])
 (.leaf [a778])))
 (.leaf [a778])
 (.leaf [a774,a583,a573,a559,a775,a597,a776,a561,a773,a767])
 (.leaf [a778]))
 (.leaf [a778])))
theorem check19 : ok (2,5,5) (-1,0,0) (0,1,1) t19 = true := by decide +kernel

/-- Subdivision tree `t20` for the faces3 case. -/
def t20 : Tree := (.branch (.leaf [a502,a801,a802,a603,a604,a529,a803])
 (.branch (.leaf [a723])
 (.leaf [a723])
 (.leaf [a539])
 (.leaf [a738,a545,a724,a806,a502,a802,a744,a529,a803]))
 (.leaf [a539])
 (.branch (.leaf [a596,a807,a772,a573,a678,a667,a619,a561,a515,a620,a812,a803])
 (.leaf [a807,a806,a786,a626,a813,a619,a561,a515,a814,a620,a812,a803])
 (.leaf [a545,a772,a573,a759,a786,a667,a619,a561,a515,a765,a620,a567,a815])
 (.leaf [a758,a545,a772,a573,a667,a813,a619,a561,a773,a803])))
theorem check20 : ok (2,5,5) (0,1,0) (1,0,1) t20 = true := by decide +kernel

/-- Subdivision tree `t21` for the faces3 case. -/
def t21 : Tree := (.branch (.leaf [a486])
 (.branch (.leaf [a486])
 (.leaf [a486])
 (.leaf [a517,a747,a632,a822,a639])
 (.leaf [a654,a823,a747,a632,a824,a825,a637,a638,a639,a826]))
 (.leaf [a778])
 (.branch (.leaf [a778])
 (.leaf [a778])
 (.leaf [a778])
 (.leaf [a778])))
theorem check21 : ok (2,5,5) (0,-1,0) (1,0,1) t21 = true := by decide +kernel

/-- Subdivision tree `t22` for the faces3 case. -/
def t22 : Tree := (.branch (.leaf [a835,a836,a837,a838,a839,a840,a600])
 (.branch (.leaf [a486])
 (.leaf [a486])
 (.leaf [a758,a499,a488,a607,a835,a836,a838,a745,a600])
 (.leaf [a778]))
 (.branch (.leaf [a596,a807,a772,a573,a753,a813,a619,a847,a603,a673,a773,a600])
 (.leaf [a596,a607,a688,a667,a854,a619,a847,a670,a848,a673,a773,a600])
 (.leaf [a758,a545,a772,a573,a667,a813,a619,a561,a773,a600])
 (.leaf [a758,a772,a573,a760,a688,a813,a798,a847,a764,a848,a773,a855,a856]))
 (.leaf [a778]))
theorem check22 : ok (2,5,5) (0,0,1) (1,1,0) t22 = true := by decide +kernel

/-- Subdivision tree `t23` for the faces3 case. -/
def t23 : Tree := (.branch (.leaf [a723])
 (.branch (.leaf [a723])
 (.leaf [a723])
 (.leaf [a714,a791,a507,a857,a822,a634,a564,a789,a865,a737])
 (.leaf [a742,a507,a857,a822,a639]))
 (.branch (.leaf [a539])
 (.leaf [a539])
 (.leaf [a539])
 (.leaf [a539]))
 (.leaf [a539]))
theorem check23 : ok (2,5,5) (0,0,-1) (1,1,0) t23 = true := by decide +kernel
end Sun273568.Geo
