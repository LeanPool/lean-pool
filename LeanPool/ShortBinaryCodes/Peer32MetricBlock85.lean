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

/-! Distinct five-step endpoints, witness rows 85 through 169. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric

theorem part85_102 : Segment 1216 1293 2511 := by
  let entries : List ℕ := [
    2688356519660577,
    2694933084570657,
    2697121351932993,
    2719233067713411,
    2721397717392417,
    2723560211025953,
    2732309004979233,
    2736761896732705,
    2747694696104065,
    2749950603396193,
    2753241703050305,
    2771983760124961,
    2793970866323727,
    2800514121073519,
    2820335407410209,
    2829060691624993,
    2842292324708417]
  exact (certified entries 1216 1293 2511 (by unfold entries; decide +kernel)).1

theorem part102_119 : Segment 1293 1387 2511 := by
  let entries : List ℕ := [
    2844460369710113,
    2910408359647265,
    2912609573393441,
    2917152580213793,
    2934598762208289,
    2945760263309345,
    2947938971190337,
    2958921204499375,
    2961136240363553,
    2963198924296225,
    2978591018655777,
    2996197229604929,
    3005105940137025,
    3020381099096129,
    3030355088410977,
    3033663214191137,
    3049104752904225]
  exact (certified entries 1293 1387 2511 (by unfold entries; decide +kernel)).1

theorem part119_136 : Segment 1387 1434 2635 := by
  let entries : List ℕ := [
    3051188898861121,
    3053496361229377,
    3055689991805985,
    3066538046173217,
    3068863794218017,
    3075461809356865,
    3086405506272289,
    3090843224521761,
    3108393535113249,
    3110639822806049,
    3119447750385697,
    3121633820356641,
    3125951434098753,
    3130454622148641,
    3143617639371809,
    3150149174073377,
    3152383677578273]
  exact (certified entries 1387 1434 2635 (by unfold entries; decide +kernel)).1

theorem part136_153 : Segment 1434 1530 2635 := by
  let entries : List ℕ := [
    3178820340091969,
    3207323781255233,
    3216130586611745,
    3218336105709601,
    3222787924755521,
    3231504412182561,
    3233820488306721,
    3244702951003169,
    3251280693175361,
    3262276811525153,
    3290909205547041,
    3295322376116289,
    3319455696438337,
    3321683730497985,
    3332731573211169,
    3359045712806945,
    3363412546226241]
  exact (certified entries 1434 1530 2635 (by unfold entries; decide +kernel)).1

theorem part153_170 : Segment 1530 1600 2635 := by
  let entries : List ℕ := [
    3365732876043297,
    3376746348557345,
    3385546737564705,
    3389923204108321,
    3394350340940865,
    3403026185946145,
    3409728494966817,
    3422819443879969,
    3438201893173281,
    3477812335112257,
    3479976973032481,
    3482181263470689,
    3497583053636641,
    3508584661210177,
    3510782527413281,
    3515204252910625,
    3517377446216737]
  exact (certified entries 1530 1600 2635 (by unfold entries; decide +kernel)).1

theorem part85_119 : Segment 1216 1387 5022 :=
  glue part85_102 part102_119 (by decide +kernel) (by decide +kernel)

theorem part85_136 : Segment 1216 1434 7657 :=
  glue part85_119 part119_136 (by decide +kernel) (by decide +kernel)

theorem part85_153 : Segment 1216 1530 10292 :=
  glue part85_136 part136_153 (by decide +kernel) (by decide +kernel)

theorem part85_170 : Segment 1216 1600 12927 :=
  glue part85_153 part153_170 (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Metric
