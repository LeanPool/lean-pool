/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/

module

public import LeanPool.Gieseking.Algebraicity
public import LeanPool.Gieseking.CharacterSeries
public import LeanPool.Gieseking.Clausen
public import LeanPool.Gieseking.Dilogarithm
public import LeanPool.Gieseking.FastSeries
public import LeanPool.Gieseking.Extremum
public import LeanPool.Gieseking.LogSineIntegral
public import LeanPool.Gieseking.LobachevskyMaximum
public import LeanPool.Gieseking.MahlerMeasure
public import LeanPool.Gieseking.TorusMahlerMeasure

/-!
# Clausen, dilogarithm and Mahler measure identities for Gieseking's constant

Source: doi:10.1017/S0004972700006894, url:https://github.com/Guilhermefds/gieseking-lean/tree/8ff2144a595f66473f6fc57fd717cc89739a4016
Authors: Guilherme Ferreira da Silva, Claude (AI)
Status: verified
Main declarations: `BibliotecaDoG.G_e_Clausen`, `LiDoisFora.F_e_Li2_no_disco_fechado`,
  `IntegralDaCorda.Clausen_integral`, `MahlerNoToro.smyth_no_toro`
Tags: special-functions, dilogarithm, mahler-measure
MSC: 33E20, 11R06
-/

/-!
# License notice

MIT License

Copyright (c) 2026 Guilherme Ferreira da Silva

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
