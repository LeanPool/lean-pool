/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B035.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B035.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B035.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B035

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨103611774096, 105777451753, 102995571559, 105225362567⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨410745336787, 419450895587, 408429003912, 417394119733⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨903658348649, 923390296495, 898980857614, 919308127492⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1554545996380, 1589927216330, 1547480057101, 1583946605610⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2327874995097, 2383623445491, 2319144325082, 2376639621806⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3183235786740, 3264050574822, 3174324380959, 3257737528499⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨4078386266511, 4188767182317, 4071441864149, 4185479800038⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4972194978349, 5116212743345, 4969843371285, 5118797057652⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5827213987010, 6008255546521, 5832310764661, 6019793805799⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6611692685302, 6832208141763, 6627043480745,
    6855730179320⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7300988559068, 7562264226768, 7329068159026,
    7600456160316⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7878256549847, 8180233314077, 7920952578200,
    8235170114763⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨8334587283862, 8675736489386, 8392987201336,
    8748658035999⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨8668729735186, 9045991642732, 8742962214294,
    9137134123915⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨8853875486677, 9258317380736, 8941005756993,
    9364477458529⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨8931373817979, 9355047283790, 9028405198389,
    9473013644024⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨8931373817979, 9355047283790, 9028405198389,
    9473013644024⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨8931373817979, 9355047283790, 9028405198389,
    9473013644024⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨8931373817979, 9355047283790, 9028405198389, 9473013644024⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B035
