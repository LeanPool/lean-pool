/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B032.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B032.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B032.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B032

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨96730115982, 99047701532, 95889763335, 98287466753⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨383238201986, 392544796693, 380016869785, 389646562761⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨841482820612, 862540894398, 834738797469, 856533244341⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1443328046705, 1480996654269, 1432517351869, 1471516830892⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2153082240792, 2212252362003, 2138369541004, 2199658631474⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2930574140011, 3016027457415, 2912842980848, 3001408196345⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3734396915228, 3850596667378, 3715162404658, 3835679053575⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4524998406868, 4675833114670, 4506239034565, 4662808184692⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5267304511415, 5455812548534, 5251238757077, 5447102697780⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨5932735510745, 6160840032813, 5921572474701,
    6158838904748⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6500490307210, 6768770670989, 6496182254589,
    6775584228117⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨6957997996026, 7265517055310, 6962017767566,
    7282729744806⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7286987491787, 7629513442092, 7299694053762,
    7657444483943⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨7487426537292, 7857885653098, 7507998875424,
    7895518968144⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨7576142591662, 7965308771254, 7602651797444,
    8010364661755⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨7576142591662, 7965308771254, 7602651797444,
    8010364661755⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨7576142591662, 7965308771254, 7602651797444,
    8010364661755⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨7576142591662, 7965308771254, 7602651797444,
    8010364661755⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨7576142591662, 7965308771254, 7602651797444, 8010364661755⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B032
