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

/-! Distinct five-step endpoints, witness rows 170 through 254. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric

theorem part170_187 : Segment 1600 1696 2511 := by
  let entries : List ℕ := [
    3543823819646049,
    3550391772652577,
    3561456677680161,
    3581236236779683,
    3585545127298081,
    3587758140492833,
    3591106016568353,
    3603147938333601,
    3627410297488417,
    3671315532368929,
    3680126786990145,
    3688934691015713,
    3697679110156321,
    3708721547217953,
    3721963956601251,
    3724047071454241,
    3728490216361057]
  exact (certified entries 1600 1696 2511 (by unfold entries; decide +kernel)).1

theorem part187_204 : Segment 1696 1759 2635 := by
  let entries : List ℕ := [
    3741761613594977,
    3746070589519905,
    3754976198936609,
    3759307657937953,
    3763792625802305,
    3774695521197089,
    3781368816116769,
    3794522024743969,
    3798877132383265,
    3812098091756577,
    3816570322556961,
    3838523951982625,
    3842800683914337,
    3849490123757601,
    3853827000519713,
    3860460498584193,
    3867052351684897]
  exact (certified entries 1696 1759 2635 (by unfold entries; decide +kernel)).1

theorem part204_221 : Segment 1759 1877 2635 := by
  let entries : List ℕ := [
    3878147312387105,
    3895613830862881,
    3897800996836385,
    3911132596182049,
    3915366370640357,
    3933050905959457,
    3939626452517827,
    3957220803644513,
    3961600664040545,
    3983530782469153,
    3985788830787617,
    4005576726056993,
    4010022106992737,
    4034273555187745,
    4064908539369601,
    4111180418158625,
    4126624066986049]
  exact (certified entries 1759 1877 2635 (by unfold entries; decide +kernel)).1

theorem part221_238 : Segment 1877 1951 2635 := by
  let entries : List ℕ := [
    4150690869744673,
    4159480528896355,
    4166182702158881,
    4172707954013217,
    4174972371741793,
    4183794329272353,
    4201280145429537,
    4205766264589473,
    4210048283345953,
    4236567611638849,
    4247576712461345,
    4254122184640577,
    4256252546354209,
    4260701020689441,
    4265094832916513,
    4282679403101217,
    4289214250774561]
  exact (certified entries 1877 1951 2635 (by unfold entries; decide +kernel)).1

theorem part238_255 : Segment 1951 2044 2635 := by
  let entries : List ℕ := [
    4306938553759777,
    4319989926007841,
    4331062214460513,
    4355286929651809,
    4359664683218977,
    4394831772716065,
    4403628948041761,
    4405758189949985,
    4412490543924257,
    4414619842393121,
    4440929770081313,
    4445476927570479,
    4460743440473121,
    4463026248917025,
    4476207501703201,
    4478361464875041,
    4493808268379169]
  exact (certified entries 1951 2044 2635 (by unfold entries; decide +kernel)).1

theorem part170_204 : Segment 1600 1759 5146 :=
  glue part170_187 part187_204 (by decide +kernel) (by decide +kernel)

theorem part170_221 : Segment 1600 1877 7781 :=
  glue part170_204 part204_221 (by decide +kernel) (by decide +kernel)

theorem part170_238 : Segment 1600 1951 10416 :=
  glue part170_221 part221_238 (by decide +kernel) (by decide +kernel)

theorem part170_255 : Segment 1600 2044 13051 :=
  glue part170_238 part238_255 (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Metric
