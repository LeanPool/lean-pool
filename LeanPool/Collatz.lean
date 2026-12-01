/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/

module

public import LeanPool.Collatz.ApplegateLagariasSemigroup
public import LeanPool.Collatz.AutoconjugacyOmega
public import LeanPool.Collatz.Bernoulli
public import LeanPool.Collatz.BernsteinFormula
public import LeanPool.Collatz.CLT
public import LeanPool.Collatz.Certificate.MCycle
public import LeanPool.Collatz.ConjugacyOrder
public import LeanPool.Collatz.Crandall
public import LeanPool.Collatz.Equidist
public import LeanPool.Collatz.Haar
public import LeanPool.Collatz.Korec
public import LeanPool.Collatz.KrasikovGen
public import LeanPool.Collatz.LLN
public import LeanPool.Collatz.Mixing
public import LeanPool.Collatz.MonksArithProg
public import LeanPool.Collatz.OptimalCycleMin
public import LeanPool.Collatz.RozierTerracolParadox
public import LeanPool.Collatz.TaoSyracuseValuation
public import LeanPool.Collatz.TerrasD

/-!
# Collatz dynamics, stopping times, and cycle bounds

Source: url:https://github.com/visvirial/collatz-conjecture-lean/tree/3c1111c48a069f8b1278d4834d6a1bde261660b1
Authors: Vis Virial
Status: verified
Main declarations: `CollatzBig.Ext.reachesOne_below`, `CollatzBig.Ext.cycle_length_ge`,
  `CollatzBig.Ext.stopsBy_iff_goodSet`, `CollatzBig.Circuit.no_circuit`,
  `CollatzBig.MCycle.reachesOne_of_blocks_le_68`, `Collatz.TwoAdic.Qequiv_conj`, `Collatz.korec`
Tags: collatz-conjecture, stopping-time, padic-dynamics, proof-certificates
MSC: 11B37, 37P20, 68V20
-/

/-
MIT License

Copyright (c) 2026 Vis Virial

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
