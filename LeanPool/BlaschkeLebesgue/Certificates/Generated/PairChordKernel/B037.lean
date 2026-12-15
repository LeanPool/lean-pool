/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B037.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B037.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B037.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B037

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨107946576492, 110013971650, 107453458368, 109574772472⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨428085625486, 436401787560, 426267957112, 434803120437⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨942907926019, 961778640703, 939375554738, 958751248021⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1624893125992, 1658783452304, 1619918258352, 1654735822093⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2438715033777, 2492221863735, 2433356734385, 2488369090894⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3343950905778, 3421705530511, 3340067474435, 3420084216206⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨4297993921344, 4404499242828, 4298144485423, 4407869288646⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨5258896080542, 5398313635873, 5266147615658, 5409962831267⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨6187893501311, 6363802412156, 6205560007555, 6387280481100⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨7051419991118, 7266572580012, 7082765625958,
    7305386723571⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7822554985495, 8078652388719, 7870492776880,
    8135956463791⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨8481860110077, 8779366763103, 8548673568297,
    8857672143094⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨9017561122394, 9355570827467, 9104669221525,
    9456500248045⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨9425476124137, 9801635826912, 9533254333322,
    9925733721510⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨9695022243778, 10104011377140, 9821825984032,
    10249645403901⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨9833037077836, 10267104756377, 9975374785904,
    10430628911976⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨9846466945780, 10284329727532, 9991217907025,
    10450699277981⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨9846466945780, 10284329727532, 9991217907025,
    10450699277981⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨9846466945780, 10284329727532, 9991217907025, 10450699277981⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B037
