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
noncomputable def g7x1x2f0 : Tree := (.split (.leaf [e7_391])
 (.split (.leaf [e7_392,e7_393,e7_394,e7_395,e7_396,e7_397])
 (.leaf [e7_408])
 (.leaf [e7_392,e7_393,e7_394,e7_396,e7_397,e7_409])
 (.leaf [e7_391]))
 (.split (.leaf [e7_480,e7_424,e7_425,e7_395,e7_420,e7_410])
 (.leaf [e7_392, e7_424, e7_420, e7_410, e7_411, e7_412, e7_400, e7_426, e7_401, e7_567, e7_427,
   e7_415, e7_428, e7_568, e7_429])
 (.leaf [e7_392, e7_424, e7_425, e7_420, e7_410, e7_411, e7_412, e7_400, e7_426, e7_401, e7_427,
   e7_415, e7_429])
 (.leaf [e7_392, e7_424, e7_394, e7_395, e7_420, e7_398, e7_399, e7_400, e7_426, e7_401, e7_427,
   e7_428, e7_429]))
 (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_391])))
theorem okg7x1x2f0 : certify 7 ds7 9 true (1, 2, 4) (1, 0, 0) (0, 1, 1) g7x1x2f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f1` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f1 : Tree := (.split (.split (.leaf [e7_434])
 (.leaf [e7_434])
 (.leaf [e7_434])
 (.leaf [e7_434]))
 (.split (.leaf [e7_436, e7_438, e7_439, e7_440, e7_441, e7_444, e7_445, e7_446, e7_461, e7_455,
   e7_453, e7_463, e7_472, e7_565, e7_578, e7_579])
 (.leaf [e7_449])
 (.leaf [e7_449])
 (.leaf [e7_436, e7_438, e7_440, e7_459, e7_442, e7_443, e7_445, e7_446, e7_580, e7_455, e7_453,
   e7_581, e7_463, e7_464, e7_472, e7_539, e7_454, e7_582, e7_583]))
 (.leaf [e7_434])
 (.split (.leaf [e7_434])
 (.leaf [e7_436,e7_450,e7_451,e7_438,e7_448,e7_439,e7_440])
 (.leaf [e7_436, e7_448, e7_439, e7_440, e7_441, e7_465, e7_444, e7_445, e7_446, e7_473, e7_471,
   e7_463, e7_584, e7_539, e7_585, e7_586, e7_587, e7_588])
 (.leaf [e7_436,e7_450,e7_451,e7_438,e7_448,e7_474,e7_440])))
theorem okg7x1x2f1 : certify 7 ds7 9 true (1, 2, 4) (-1, 0, 0) (0, 1, 1) g7x1x2f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f2` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f2 : Tree :=
  (.split (.split (.leaf [e7_478, e7_479, e7_480, e7_481, e7_425, e7_482, e7_410, e7_483, e7_484,
    e7_485, e7_486, e7_487, e7_488, e7_489])
 (.leaf [e7_478, e7_480, e7_481, e7_425, e7_491, e7_410, e7_484, e7_485, e7_486, e7_401, e7_488,
   e7_492, e7_489])
 (.leaf [e7_478, e7_479, e7_480, e7_481, e7_491, e7_497, e7_465, e7_486, e7_488, e7_498, e7_489,
   e7_499, e7_500, e7_433])
 (.leaf [e7_478, e7_479, e7_480, e7_481, e7_425, e7_484, e7_485, e7_486, e7_487, e7_488, e7_489,
   e7_494, e7_503, e7_504]))
 (.split (.leaf [e7_478, e7_480, e7_425, e7_491, e7_410, e7_496, e7_412, e7_400, e7_486, e7_401,
   e7_488, e7_492, e7_493, e7_506, e7_489])
 (.leaf [e7_449])
 (.leaf [e7_449])
 (.leaf [e7_478, e7_479, e7_480, e7_505, e7_491, e7_411, e7_412, e7_486, e7_488, e7_489, e7_494,
   e7_589, e7_499, e7_590, e7_591]))
 (.leaf [e7_449])
 (.split (.split (.leaf [e7_436, e7_450, e7_451, e7_448, e7_439, e7_440, e7_497, e7_484, e7_485,
   e7_486, e7_488, e7_508, e7_509, e7_592, e7_593])
 (.leaf [e7_436,e7_451,e7_448,e7_439,e7_491,e7_440])
 (.leaf [e7_434])
 (.leaf [e7_434]))
 (.split (.leaf [e7_478,e7_436,e7_480,e7_481,e7_448,e7_439,e7_491,e7_440])
 (.leaf [e7_478,e7_436,e7_480,e7_437])
 (.leaf [e7_434])
 (.leaf [e7_434]))
 (.leaf [e7_434])
 (.leaf [e7_434])))
theorem okg7x1x2f2 : certify 7 ds7 9 true (1, 2, 4) (0, 1, 0) (1, 0, 1) g7x1x2f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f3` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f3 : Tree := (.split (.leaf [e7_391])
 (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_408])
 (.leaf [e7_408]))
 (.split (.leaf [e7_435, e7_458, e7_393, e7_397, e7_441, e7_443, e7_413, e7_511, e7_512, e7_513,
   e7_514, e7_515, e7_516, e7_517, e7_518, e7_519, e7_520])
 (.leaf [e7_408])
 (.leaf [e7_435, e7_458, e7_474, e7_397, e7_523, e7_442, e7_443, e7_445, e7_446, e7_402, e7_594,
   e7_564, e7_595, e7_525, e7_596, e7_597])
 (.leaf [e7_435, e7_458, e7_393, e7_438, e7_397, e7_523, e7_459, e7_442, e7_443, e7_445, e7_446,
   e7_512, e7_464]))
 (.split (.leaf [e7_470, e7_451, e7_536, e7_523, e7_441, e7_442, e7_446, e7_511, e7_527, e7_598,
   e7_530, e7_457, e7_476, e7_532, e7_599, e7_513, e7_540, e7_534])
 (.leaf [e7_450, e7_393, e7_523, e7_441, e7_442, e7_443, e7_413, e7_511, e7_527, e7_512, e7_529,
   e7_530, e7_531, e7_457, e7_532, e7_513, e7_516, e7_533, e7_520])
 (.leaf [e7_450, e7_451, e7_438, e7_440, e7_441, e7_442, e7_443, e7_466, e7_446, e7_455, e7_512,
   e7_457, e7_476, e7_539, e7_600, e7_454, e7_520, e7_601])
 (.leaf [e7_450, e7_451, e7_438, e7_536, e7_440, e7_441, e7_442, e7_443, e7_466, e7_446, e7_457,
   e7_476, e7_539, e7_540, e7_520])))
theorem okg7x1x2f3 : certify 7 ds7 9 true (1, 2, 4) (0, -1, 0) (1, 0, 1) g7x1x2f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f4` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f4 : Tree := (.split (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_479, e7_450, e7_451, e7_425, e7_483, e7_484, e7_485, e7_486, e7_487, e7_548, e7_602,
   e7_549, e7_471, e7_547, e7_603, e7_504])
 (.leaf [e7_479, e7_450, e7_451, e7_482, e7_497, e7_483, e7_484, e7_486, e7_487, e7_548, e7_549,
   e7_550, e7_604, e7_477, e7_546, e7_417, e7_501]))
 (.split (.leaf [e7_391])
 (.leaf [e7_391])
 (.leaf [e7_551, e7_470, e7_394, e7_396, e7_482, e7_483, e7_545, e7_486, e7_487, e7_511, e7_553,
   e7_476, e7_555, e7_556, e7_605])
 (.leaf [e7_551, e7_470, e7_394, e7_536, e7_396, e7_399, e7_485, e7_487, e7_511, e7_553, e7_476,
   e7_558, e7_555, e7_559, e7_556, e7_560]))
 (.leaf [e7_434])
 (.split (.leaf [e7_551, e7_470, e7_481, e7_536, e7_482, e7_459, e7_483, e7_487, e7_511, e7_606,
   e7_607, e7_476, e7_558, e7_555, e7_559, e7_608, e7_609])
 (.leaf [e7_551, e7_470, e7_451, e7_438, e7_536, e7_446, e7_487, e7_511, e7_561, e7_553, e7_475,
   e7_476, e7_555, e7_599, e7_610, e7_519, e7_609])
 (.leaf [e7_434])
 (.leaf [e7_434])))
theorem okg7x1x2f4 : certify 7 ds7 9 true (1, 2, 4) (0, 0, 1) (1, 1, 0) g7x1x2f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x2f5` for the panelg7x1x2 case. -/
noncomputable def g7x1x2f5 : Tree :=
  (.split (.split (.leaf [e7_392, e7_425, e7_420, e7_570, e7_410, e7_411, e7_412, e7_611, e7_447,
    e7_574, e7_415, e7_564])
 (.leaf [e7_392,e7_424,e7_419,e7_420,e7_570,e7_410])
 (.leaf [e7_449])
 (.split (.leaf [e7_392, e7_419, e7_420, e7_570, e7_410, e7_411, e7_412, e7_400, e7_447, e7_573,
   e7_574, e7_564, e7_565, e7_406])
 (.leaf [e7_392, e7_418, e7_575, e7_419, e7_420, e7_570, e7_410, e7_411, e7_398, e7_400, e7_413,
   e7_573, e7_565, e7_576])
 (.leaf [e7_435,e7_480,e7_575,e7_419,e7_570,e7_410,e7_411,e7_400,e7_447,e7_573,e7_574,e7_567])
 (.leaf [e7_435,e7_418,e7_469,e7_575])))
 (.leaf [e7_408])
 (.split (.leaf [e7_449])
 (.leaf [e7_449])
 (.leaf [e7_449])
 (.leaf [e7_449]))
 (.leaf [e7_449]))
theorem okg7x1x2f5 : certify 7 ds7 9 true (1, 2, 4) (0, 0, -1) (1, 1, 0) g7x1x2f5 = true := by
  decide +kernel
end Sun273568.Panels
