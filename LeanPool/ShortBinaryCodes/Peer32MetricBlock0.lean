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

/-! Distinct five-step endpoints, witness rows 0 through 84. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric

theorem part0_17 : Segment 0 117 2635 := by
  let entries : List ℕ := [
    7766414954529,
    12234359250977,
    34253487506529,
    73776966054945,
    75981288375329,
    78085872326689,
    84722545009729,
    97900599453761,
    115508899678273,
    117735812510753,
    124324272931233,
    139682149897377,
    214512291254305,
    229868953404001,
    232036724846625,
    247546928057377,
    256213052853281]
  exact (certified entries 0 117 2635 (by unfold entries; decide +kernel)).1

theorem part17_34 : Segment 117 239 2635 := by
  let entries : List ℕ := [
    260624092895329,
    278288271216673,
    368354788449313,
    372769970565153,
    383751123644481,
    386085371026497,
    388168487404577,
    390417915290689,
    401413022583841,
    407980135161889,
    410281059066913,
    504751059996705,
    509076184964161,
    513606261851169,
    515725852945505,
    517960241250497,
    524571300677697]
  exact (certified entries 117 239 2635 (by unfold entries; decide +kernel)).1

theorem part34_51 : Segment 239 1000 2635 := by
  let entries : List ℕ := [
    561920374472929,
    781797874847841,
    784072101728289,
    786189525850145,
    795037243214881,
    799492139468833,
    805955027599875,
    808219441727553,
    823610518565953,
    832340001045537,
    1063254724225057,
    1105094119075873,
    1107229727559713,
    1116149410532385,
    1120515147100193,
    2184768262572097,
    2197966796358115]
  exact (certified entries 239 1000 2635 (by unfold entries; decide +kernel)).1

theorem part51_68 : Segment 1000 1092 2511 := by
  let entries : List ℕ := [
    2249635150168064,
    2255262695031361,
    2261815792763713,
    2264009383626785,
    2270512037300257,
    2277144434363425,
    2281500730659873,
    2288101038003233,
    2296907848980513,
    2314632067726369,
    2329972606546977,
    2345418340634657,
    2354179097730081,
    2365150499156001,
    2367296960914465,
    2373910033877025,
    2400372461871201]
  exact (certified entries 1000 1092 2511 (by unfold entries; decide +kernel)).1

theorem part68_85 : Segment 1092 1216 2635 := by
  let entries : List ℕ := [
    2426721078160417,
    2433375026712609,
    2437636705672225,
    2453173780349285,
    2459758909531169,
    2540997235117121,
    2558711887237153,
    2560779855391777,
    2574050224648225,
    2580656947466273,
    2582830201111585,
    2602601054779425,
    2611369158718497,
    2617971643497505,
    2622440564502593,
    2661977918310433,
    2672936426743841]
  exact (certified entries 1092 1216 2635 (by unfold entries; decide +kernel)).1

theorem part0_34 : Segment 0 239 5270 :=
  glue part0_17 part17_34 (by decide +kernel) (by decide +kernel)

theorem part0_51 : Segment 0 1000 7905 :=
  glue part0_34 part34_51 (by decide +kernel) (by decide +kernel)

theorem part0_68 : Segment 0 1092 10416 :=
  glue part0_51 part51_68 (by decide +kernel) (by decide +kernel)

theorem part0_85 : Segment 0 1216 13051 :=
  glue part0_68 part68_85 (by decide +kernel) (by decide +kernel)

end LeanPool.ShortBinaryCodes.General.Peer32.Metric
