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

public import LeanPool.ShortBinaryCodes.Peer32NearSmall
public import LeanPool.ShortBinaryCodes.Peer32NearA3R0
public import LeanPool.ShortBinaryCodes.Peer32NearT3R0
public import LeanPool.ShortBinaryCodes.Peer32NearT3R9
public import LeanPool.ShortBinaryCodes.Peer32NearT3R18
public import LeanPool.ShortBinaryCodes.Peer32NearT3R27
public import LeanPool.ShortBinaryCodes.Peer32NearT3R36
public import LeanPool.ShortBinaryCodes.Peer32NearT3R45
public import LeanPool.ShortBinaryCodes.Peer32NearA4R0
public import LeanPool.ShortBinaryCodes.Peer32NearA4R76
public import LeanPool.ShortBinaryCodes.Peer32NearA4R152
public import LeanPool.ShortBinaryCodes.Peer32NearA4R228

/-! Exact reachability for the first four steps. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem done3_0_18 : Done 3 stage3 stage4 304 0 18 :=
  done3_0_9.join done3_9_18

theorem done3_0_27 : Done 3 stage3 stage4 304 0 27 :=
  done3_0_18.join done3_18_27

theorem done3_0_36 : Done 3 stage3 stage4 304 0 36 :=
  done3_0_27.join done3_27_36

theorem done3_0_45 : Done 3 stage3 stage4 304 0 45 :=
  done3_0_36.join done3_36_45

theorem done3_0_54 : Done 3 stage3 stage4 304 0 54 :=
  done3_0_45.join done3_45_54

theorem area4_0_152 : Area 4 stage4 0 152 0 1812 23560 :=
  area4_0_76.join area4_76_152
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_0_228 : Area 4 stage4 0 228 0 3680 35216 :=
  area4_0_152.join area4_152_228
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_0_304 : Area 4 stage4 0 304 0 32769 46842 :=
  area4_0_228.join area4_228_304
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exact0 : Exact 0 stage0 1 :=
  begin_at _ (area0_0_1.1 0 le_rfl (by decide +kernel)).1 (by decide +kernel)

theorem exact1 : Exact 1 stage1 1 :=
  exact0.succ area0_0_1 area1_0_1 done0_0_1

theorem exact2 : Exact 2 stage2 5 :=
  exact1.succ area1_0_1 area2_0_5 done1_0_1

theorem exact3 : Exact 3 stage3 54 :=
  exact2.succ area2_0_5 area3_0_54 done2_0_5

theorem exact4 : Exact 4 stage4 304 :=
  exact3.succ area3_0_54 area4_0_304 done3_0_54

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
