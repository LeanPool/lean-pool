/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32MetricCert

/-! Distinct five-step endpoints, witness rows 340 through 424. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric

theorem part340_357 : Segment 3924 4090 2635 := by
  let entries : List ℕ := [
    8680651937022337,
    8700512955269285,
    8713667302430753,
    8722434363137057,
    8737914603220001,
    8755550687377729,
    8757744426018881,
    8819298878357985,
    8830327256799265,
    8858913367739457,
    8927055294629921,
    8957834127675425,
    8960012721070113,
    8979827551114273,
    8984221255750721,
    8986361195274273,
    8992986134730785]
  exact (certified entries 3924 4090 2635 (by unfold entries; decide +kernel)).1

theorem part357_374 : Segment 4090 5466 2387 := by
  let entries : List ℕ := [
    8997332770040865,
    11410761741804481,
    11422833979590689,
    11493260634619937,
    11501992328342625,
    11584614552369635,
    11645038284500033,
    11667075880572961,
    11669272668147745,
    11722009549414433,
    11739512627528417,
    11748336511321153,
    11820923653523489,
    11924344284381249,
    11955005057575969,
    11985822566842465,
    12018806739967009]
  exact (certified entries 4090 5466 2387 (by unfold entries; decide +kernel)).1

theorem part374_391 : Segment 5466 6124 2635 := by
  let entries : List ℕ := [
    12027653379850319,
    12056156922560577,
    12080366467782689,
    12100295161420865,
    12126572869503009,
    12172743804421217,
    12234422704783393,
    12269535081005155,
    12850123459920929,
    13118336651625505,
    13157988919031905,
    13254658907343905,
    13298659730020385,
    13369119793480133,
    13404158093165601,
    13457084021747745,
    13465793047891041]
  exact (certified entries 5466 6124 2635 (by unfold entries; decide +kernel)).1

theorem part391_408 : Segment 6124 7584 2635 := by
  let entries : List ℕ := [
    13483459320218305,
    13498828839623777,
    13505358233509921,
    15864958527244321,
    15875967634019361,
    15893593167564833,
    16005633870531617,
    16087021329745953,
    16100247674949665,
    16113363455511617,
    16148607927061537,
    16172762748748833,
    16181669470866465,
    16183804066042977,
    16458671253362721,
    16654371452698689,
    16676419686508609]
  exact (certified entries 6124 7584 2635 (by unfold entries; decide +kernel)).1

theorem part408_425 : Segment 7584 32000 2139 := by
  let entries : List ℕ := [
    16746744365059105,
    16848939817981985,
    17019475803070497,
    17028173111198753,
    17802267992885281,
    17991374381712417,
    18004621175102497,
    18008929954699297,
    18011191328967713,
    18013459040372769,
    26877704714042401,
    27020557457723425,
    34232347544852641,
    34685250867438625,
    69874056307575873,
    70227039304270913,
    70367738100292641]
  exact (certified entries 7584 32000 2139 (by unfold entries; decide +kernel)).1

theorem part340_374 : Segment 3924 5466 5022 :=
  glue part340_357 part357_374 (by decide +kernel) (by decide +kernel)

theorem part340_391 : Segment 3924 6124 7657 :=
  glue part340_374 part374_391 (by decide +kernel) (by decide +kernel)

theorem part340_408 : Segment 3924 7584 10292 :=
  glue part340_391 part391_408 (by decide +kernel) (by decide +kernel)

theorem part340_425 : Segment 3924 32000 12431 :=
  glue part340_408 part408_425 (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Metric
