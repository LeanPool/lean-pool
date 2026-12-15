/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Rows05
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Rows10
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Rows15
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B024.Rows20

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B024

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨62549004104, 64727602939, 62307882605, 64551472646⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨249002285630, 257745856816, 248093125337, 257099049996⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨553609217231, 573386434643, 551766305120, 572142680445⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨967096205738, 1002496070242, 964307067778, 1000793801742⟩ :=
    addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨1477096143201, 1532842710064, 1473672024559, 1531159445052⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2068707232116, 2149645362189, 2065326377836, 2148844176141⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨2725137797632, 2836187296612, 2722858395297, 2837532032530⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨3428403381408, 3574482063397, 3428645670511, 3579620581318⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨4160050442948, 4345969584158, 4164549980241, 4356886874406⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨4901844087406, 5132182118361, 4912580238127,
    5151127242243⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨5636393668507, 5915355587144, 5655498904085,
    5944747996762⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨6347692487518, 6678963277824, 6377348934605,
    6721285018356⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7021557740307, 7408158078800, 7063887653850,
    7465838692104⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨7645959226405, 8090111067171, 7702915729503,
    8165411763347⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨8211241189171, 8714249608664, 8284504859110,
    8809152568487⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨8710231298302, 9272387449171, 8801117126762,
    9388495105045⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨9138244972190, 9758753330538, 9247623032143,
    9897201288959⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨9493051486226, 10169982942703, 9621283425114,
    10331368985073⟩ := addRow (f := row) pref17 row17
theorem pref19 : sumRange 19 row = some ⟨9765265636447, 10493782164350, 9911539111514,
    10677350741267⟩ := addRow (f := row) pref18 row18
theorem pref20 : sumRange 20 row = some ⟨9952484936237, 10725175788212, 10114873219487,
    10928864027296⟩ := addRow (f := row) pref19 row19
theorem pref21 : sumRange 21 row = some ⟨10059145354365, 10866384624784, 10234688846093,
    11086881497309⟩ := addRow (f := row) pref20 row20
theorem pref22 : sumRange 22 row = some ⟨10102389826742, 10934433964538, 10287815969088,
    11168039357915⟩ := addRow (f := row) pref21 row21
theorem pref23 : sumRange 23 row = some ⟨10102389826742, 10934433964538, 10287815969088,
    11168039357915⟩ := addRow (f := row) pref22 row22
theorem pref24 : sumRange 24 row = some ⟨10102389826742, 10934433964538, 10287815969088,
    11168039357915⟩ := addRow (f := row) pref23 row23

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨10102389826742, 10934433964538, 10287815969088, 11168039357915⟩

theorem checked : check 52 24 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref24⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B024
