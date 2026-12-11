/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B022.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B022.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B022.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B022

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨106314739042, 108360139025, 105752865454, 107869114291⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨421467795540, 429690679043, 419386565643, 427896337918⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨927355491478, 945996378048, 923270525296, 942569647885⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1595601778035, 1629033699442, 1589736161546, 1624368625701⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2389933407496, 2442623946505, 2383345481447, 2437969234329⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3269080856476, 3345485272092, 3263669141389, 3342950567963⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨4189877285182, 4294268507542, 4188265279359, 4296707714185⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨5110258425694, 5246510288429, 5115578516797, 5257300970566⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5991871196889, 6163217966878, 6007478255443, 6185967556691⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6802125776731, 7010923169869, 6831276036474,
    7049138048387⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7515633249523, 7763144094761, 7561163188898,
    7819897010006⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨8114918238548, 8401140918174, 8178952772094,
    8478766965335⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨8590555198046, 8914106395930, 8674266450180,
    9013949790066⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨8940907328390, 9298963816742, 9044336429232,
    9421188774788⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨9149018139798, 9534597324432, 9269330934966,
    9676199008599⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨9233280588521, 9637468704782, 9365924640911,
    9793534613986⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨9233280588521, 9637468704782, 9365924640911,
    9793534613986⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨9233280588521, 9637468704782, 9365924640911,
    9793534613986⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨9233280588521, 9637468704782, 9365924640911, 9793534613986⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B022
