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
noncomputable def g7x1x3f0 : Tree := (.split (.leaf [e7_612])
 (.split (.split (.leaf [e7_613, e7_544, e7_614, e7_615, e7_394, e7_616, e7_396, e7_617, e7_618,
   e7_399, e7_545, e7_426, e7_619, e7_705])
 (.leaf [e7_615, e7_394, e7_616, e7_396, e7_617, e7_618, e7_399, e7_545, e7_426, e7_619, e7_427,
   e7_428, e7_620, e7_624])
 (.leaf [e7_613, e7_625, e7_614, e7_615, e7_394, e7_616, e7_396, e7_411, e7_618, e7_399, e7_611,
   e7_626, e7_426, e7_619])
 (.leaf [e7_478, e7_544, e7_458, e7_615, e7_394, e7_616, e7_396, e7_617, e7_398, e7_399, e7_545,
   e7_627, e7_628, e7_619]))
 (.split (.split (.split (.leaf [e7_544,e7_614,e7_615,e7_394,e7_616,e7_396,e7_629])
 (.leaf [e7_612])
 (.leaf [e7_612])
 (.leaf [e7_391]))
 (.leaf [e7_612])
 (.leaf [e7_612])
 (.leaf [e7_391]))
 (.leaf [e7_612])
 (.leaf [e7_612])
 (.leaf [e7_391]))
 (.leaf [e7_612])
 (.leaf [e7_391]))
 (.split (.leaf [e7_612])
 (.leaf [e7_612])
 (.leaf [e7_612])
 (.leaf [e7_612]))
 (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_391])))
theorem okg7x1x3f0 : certify 7 ds7 9 true (2, 5, 5) (1, 0, 0) (0, 1, 1) g7x1x3f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f1` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f1 : Tree :=
  (.split (.split (.leaf [e7_436, e7_630, e7_631, e7_505, e7_632, e7_440, e7_633, e7_465, e7_484,
    e7_634, e7_635, e7_636, e7_637, e7_638])
 (.split (.leaf [e7_436,e7_630,e7_631,e7_505,e7_639,e7_474,e7_632])
 (.leaf [e7_436,e7_630,e7_631,e7_505,e7_639,e7_474,e7_632])
 (.leaf [e7_436,e7_630,e7_631,e7_505,e7_639,e7_474,e7_632])
 (.leaf [e7_436,e7_630,e7_631,e7_505,e7_639,e7_474,e7_440]))
 (.leaf [e7_436,e7_631,e7_505,e7_639,e7_632,e7_440])
 (.leaf [e7_630,e7_631,e7_505,e7_474,e7_632,e7_440]))
 (.split (.leaf [e7_436, e7_630, e7_639, e7_474, e7_632, e7_440, e7_441, e7_633, e7_445, e7_641,
   e7_463, e7_649, e7_706, e7_539])
 (.leaf [e7_650])
 (.leaf [e7_449])
 (.leaf [e7_650]))
 (.split (.leaf [e7_436,e7_505,e7_639,e7_632,e7_652,e7_633,e7_640,e7_653,e7_445,e7_641,e7_636])
 (.leaf [e7_449])
 (.leaf [e7_449])
 (.leaf [e7_436,e7_630,e7_639,e7_474,e7_632,e7_652,e7_633,e7_465,e7_445,e7_641,e7_447,e7_636]))
 (.split (.leaf [e7_630,e7_631,e7_474,e7_440,e7_441,e7_633,e7_642,e7_445,e7_446,e7_487,e7_511])
 (.leaf [e7_650])
 (.leaf [e7_436,e7_630,e7_639,e7_474,e7_440,e7_441,e7_633,e7_465,e7_647,e7_445,e7_446,e7_636])
 (.leaf [e7_650])))
theorem okg7x1x3f1 : certify 7 ds7 9 true (2, 5, 5) (-1, 0, 0) (0, 1, 1) g7x1x3f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f2` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f2 : Tree := (.split (.split (.leaf [e7_612])
 (.leaf [e7_612])
 (.split (.leaf [e7_613, e7_614, e7_654, e7_655, e7_656, e7_618, e7_465, e7_484, e7_634, e7_487,
   e7_657, e7_658, e7_659, e7_660, e7_661, e7_662])
 (.leaf [e7_478, e7_614, e7_654, e7_615, e7_655, e7_616, e7_656, e7_618, e7_465, e7_484, e7_634,
   e7_635, e7_495, e7_660])
 (.leaf [e7_478, e7_480, e7_654, e7_615, e7_655, e7_616, e7_656, e7_618, e7_640, e7_653, e7_634,
   e7_635, e7_665, e7_660])
 (.split (.leaf [e7_478, e7_614, e7_654, e7_655, e7_656, e7_618, e7_465, e7_484, e7_634, e7_487,
   e7_666, e7_665])
 (.leaf [e7_478, e7_614, e7_654, e7_615, e7_655, e7_656, e7_618, e7_465, e7_484, e7_634, e7_487,
   e7_665, e7_659, e7_660])
 (.leaf [e7_478, e7_614, e7_654, e7_615, e7_655, e7_656, e7_618, e7_640, e7_484, e7_634, e7_487,
   e7_667, e7_577])
 (.leaf [e7_478,e7_436,e7_614,e7_654])))
 (.leaf [e7_478, e7_480, e7_654, e7_655, e7_484, e7_487, e7_668, e7_666, e7_669, e7_670, e7_671,
   e7_658, e7_672, e7_673, e7_674, e7_660, e7_661]))
 (.split (.leaf [e7_612])
 (.leaf [e7_612])
 (.leaf [e7_449])
 (.leaf [e7_478, e7_480, e7_654, e7_615, e7_505, e7_616, e7_656, e7_411, e7_618, e7_640, e7_653,
   e7_665, e7_499, e7_660]))
 (.leaf [e7_449])
 (.split (.leaf [e7_436, e7_630, e7_654, e7_451, e7_655, e7_632, e7_440, e7_497, e7_484, e7_634,
   e7_635, e7_678])
 (.leaf [e7_436, e7_654, e7_655, e7_656, e7_497, e7_640, e7_653, e7_634, e7_635, e7_679, e7_415,
   e7_707, e7_708, e7_682, e7_709, e7_691, e7_710])
 (.leaf [e7_436, e7_505, e7_632, e7_440, e7_633, e7_640, e7_484, e7_634, e7_635, e7_636, e7_679,
   e7_643, e7_415, e7_644, e7_463, e7_683])
 (.leaf [e7_436, e7_630, e7_654, e7_631, e7_505, e7_632, e7_440, e7_633, e7_484, e7_634, e7_635,
   e7_680, e7_649, e7_681])))
theorem okg7x1x3f2 : certify 7 ds7 9 true (2, 5, 5) (0, 1, 0) (1, 0, 1) g7x1x3f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f3` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f3 : Tree := (.split (.leaf [e7_391])
 (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_435, e7_625, e7_458, e7_424, e7_629, e7_628, e7_711, e7_712, e7_713, e7_714, e7_715,
   e7_716, e7_520, e7_717])
 (.leaf [e7_435, e7_458, e7_536, e7_718, e7_629, e7_441, e7_398, e7_642, e7_627, e7_628, e7_719,
   e7_720, e7_721, e7_722, e7_723, e7_724]))
 (.leaf [e7_650])
 (.split (.leaf [e7_650])
 (.leaf [e7_650])
 (.leaf [e7_650])
 (.leaf [e7_650])))
theorem okg7x1x3f3 : certify 7 ds7 9 true (2, 5, 5) (0, -1, 0) (1, 0, 1) g7x1x3f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f4` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f4 : Tree := (.split (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_613, e7_684, e7_450, e7_451, e7_484, e7_487, e7_471, e7_685, e7_566, e7_686, e7_687,
   e7_688, e7_689, e7_690, e7_490, e7_691, e7_692])
 (.split (.leaf [e7_613, e7_544, e7_450, e7_451, e7_482, e7_497, e7_484, e7_545, e7_487, e7_636,
   e7_686, e7_697, e7_690, e7_698, e7_692, e7_699])
 (.leaf [e7_613, e7_544, e7_450, e7_451, e7_394, e7_396, e7_482, e7_497, e7_484, e7_545, e7_487,
   e7_636, e7_690, e7_725])
 (.split (.leaf [e7_613, e7_544, e7_450, e7_451, e7_482, e7_497, e7_484, e7_545, e7_487, e7_636,
   e7_509, e7_566])
 (.leaf [e7_613, e7_544, e7_450, e7_451, e7_394, e7_482, e7_497, e7_484, e7_545, e7_487, e7_636,
   e7_509, e7_690, e7_698])
 (.leaf [e7_613,e7_544,e7_630,e7_450])
 (.leaf [e7_613, e7_544, e7_450, e7_451, e7_394, e7_482, e7_497, e7_484, e7_545, e7_487, e7_511,
   e7_726, e7_581]))
 (.leaf [e7_613, e7_684, e7_450, e7_451, e7_394, e7_396, e7_482, e7_497, e7_484, e7_545, e7_487,
   e7_511, e7_509, e7_690])))
 (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_613, e7_684, e7_450, e7_631, e7_394, e7_396, e7_482, e7_545, e7_627, e7_487, e7_511,
   e7_509, e7_727, e7_690])
 (.leaf [e7_650]))
 (.split (.leaf [e7_436, e7_630, e7_450, e7_451, e7_655, e7_632, e7_440, e7_497, e7_484, e7_634,
   e7_635, e7_678])
 (.leaf [e7_630, e7_450, e7_451, e7_482, e7_497, e7_484, e7_634, e7_487, e7_511, e7_606, e7_700,
   e7_553, e7_728, e7_701, e7_559, e7_672, e7_692])
 (.leaf [e7_436, e7_630, e7_450, e7_631, e7_505, e7_632, e7_440, e7_497, e7_484, e7_634, e7_635,
   e7_680, e7_649, e7_681])
 (.leaf [e7_630, e7_631, e7_632, e7_440, e7_497, e7_465, e7_484, e7_634, e7_487, e7_511, e7_606,
   e7_645, e7_646, e7_700, e7_648, e7_702]))
 (.leaf [e7_650]))
theorem okg7x1x3f4 : certify 7 ds7 9 true (2, 5, 5) (0, 0, 1) (1, 1, 0) g7x1x3f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x3f5` for the panelg7x1x3 case. -/
noncomputable def g7x1x3f5 : Tree := (.split (.leaf [e7_612])
 (.split (.leaf [e7_612])
 (.leaf [e7_612])
 (.leaf [e7_729, e7_625, e7_419, e7_651, e7_409, e7_411, e7_611, e7_626, e7_641, e7_573, e7_530,
   e7_705, e7_730, e7_571, e7_731, e7_732])
 (.leaf [e7_729, e7_625, e7_458, e7_733, e7_409, e7_611, e7_506, e7_734, e7_713, e7_714, e7_715,
   e7_716, e7_735, e7_736]))
 (.split (.leaf [e7_449])
 (.leaf [e7_449])
 (.leaf [e7_449])
 (.leaf [e7_449]))
 (.leaf [e7_449]))
theorem okg7x1x3f5 : certify 7 ds7 9 true (2, 5, 5) (0, 0, -1) (1, 1, 0) g7x1x3f5 = true := by
  decide +kernel
end Sun273568.Panels
