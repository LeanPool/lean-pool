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

/-! Distinct five-step endpoints, witness rows 255 through 339. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric

theorem part255_272 : Segment 2044 3155 2511 := by
  let entries : List ℕ := [
    4498187980866593,
    6769706096657281,
    6780711879049667,
    6789635813742625,
    6802733285409889,
    6824761075337249,
    6842260927807809,
    6849015786402849,
    6859938967622689,
    6875269846532643,
    6879738905836577,
    6884183001740321,
    6908241342483489,
    6909465360370049,
    6925890355856481,
    6934650019802145,
    6936933765580833]
  exact (certified entries 2044 3155 2511 (by unfold entries; decide +kernel)).1

theorem part272_289 : Segment 3155 3253 2635 := by
  let entries : List ℕ := [
    6958895082725409,
    6989650235077665,
    7007297175814305,
    7018350346503009,
    7020489147648193,
    7029197286132769,
    7033726324053025,
    7044583963169825,
    7049115218391073,
    7079918661698593,
    7101819702476995,
    7103945809854851,
    7106281181226017,
    7139242912043073,
    7148019652756099,
    7150173556483105,
    7152446733814817]
  exact (certified entries 3155 3253 2635 (by unfold entries; decide +kernel)).1

theorem part289_306 : Segment 3253 3544 2635 := by
  let entries : List ℕ := [
    7159044784824417,
    7174319886112801,
    7202900771816481,
    7233747158559777,
    7238182839420993,
    7242603447714309,
    7260163349290049,
    7313009789195297,
    7339326107354145,
    7345987525313569,
    7350248133361807,
    7356984791705633,
    7378968661144609,
    7612012571769953,
    7631879889127617,
    7765970978750497,
    7792288372383777]
  exact (certified entries 3253 3544 2635 (by unfold entries; decide +kernel)).1

theorem part306_323 : Segment 3544 3733 2635 := by
  let entries : List ℕ := [
    7809939599067169,
    7893467102479393,
    7897835043894305,
    7950695342750753,
    8034257213588417,
    8054052690340961,
    8080352920505377,
    8091470353142817,
    8117766353328321,
    8124332312100995,
    8133158542246383,
    8150788259587105,
    8153002326921249,
    8159548920561989,
    8185953214863457,
    8205707957341249,
    8207945647495201]
  exact (certified entries 3544 3733 2635 (by unfold entries; decide +kernel)).1

theorem part323_340 : Segment 3733 3924 2635 := by
  let entries : List ℕ := [
    8278224184941601,
    8320048555757601,
    8328954140658721,
    8344222883392545,
    8348648810217731,
    8363991450805281,
    8423418767808545,
    8432219222773793,
    8441003409546273,
    8443245425145889,
    8469617600431201,
    8473989921148961,
    8484986081579073,
    8496017705284769,
    8504745082845217,
    8513687189823521,
    8627960137980961]
  exact (certified entries 3733 3924 2635 (by unfold entries; decide +kernel)).1

theorem part255_289 : Segment 2044 3253 5146 :=
  glue part255_272 part272_289 (by decide +kernel) (by decide +kernel)

theorem part255_306 : Segment 2044 3544 7781 :=
  glue part255_289 part289_306 (by decide +kernel) (by decide +kernel)

theorem part255_323 : Segment 2044 3733 10416 :=
  glue part255_306 part306_323 (by decide +kernel) (by decide +kernel)

theorem part255_340 : Segment 2044 3924 13051 :=
  glue part255_323 part323_340 (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Metric
