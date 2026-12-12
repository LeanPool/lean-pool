/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B039.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B039.Rows06
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B039.Rows12

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B039

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨92647142120, 95725714730, 92365667642, 95503988650⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨368192247303, 380575200194, 367175001430, 379801624964⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨815328412361, 843432694688, 813434338801, 842104281529⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1416026381622, 1466540241074, 1413595819836, 1465158058001⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2146640606363, 2226540176587, 2144608122802, 2226230092636⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2979307589444, 3095797751824, 2979247677942, 3098362682405⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3883504669798, 4043882381474, 3887606650200, 4051781779888⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4827677065233, 5039125251997, 4838653419374, 5055385513951⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5780814691805, 6050142830291, 5801753662805, 6078208980301⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6713830949217, 7047183671085, 6748008762315,
    7090727442518⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7600709278861, 8003266383505, 7651379527673,
    8065968262642⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨8419365306060, 8895055683180, 8489543004994,
    8980378732741⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨9152228500115, 9703477256872, 9244484452671,
    9814448938900⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨9786521914769, 10414045299745, 9902799973256,
    10553060628965⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨10314286234121, 11016943601150, 10455752343186,
    11185599371937⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨10732265708771, 11506972502184, 10899193874342,
    11705938583760⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨11014545962910, 11850961624261, 11204318930220,
    12077558251320⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨11178334750098, 12064986490424, 11387559453543,
    12315670083701⟩ := addRow (f := row) pref17 row17
theorem pref19 : sumRange 19 row = some ⟨11238287780659, 12160487500542, 11461963850209,
    12429761103364⟩ := addRow (f := row) pref18 row18
theorem pref20 : sumRange 20 row = some ⟨11238287780659, 12160487500542, 11461963850209,
    12429761103364⟩ := addRow (f := row) pref19 row19

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨11238287780659, 12160487500542, 11461963850209, 12429761103364⟩

theorem checked : check 52 20 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref20⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B039
