/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B038.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B038.Rows05
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B038.Rows10
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B038.Rows15

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B038

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨74041010711, 76711370747, 73745520401, 76478090011⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨294518002919, 305243966306, 293407348756, 304385246883⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨653545567694, 677837016717, 651306898473, 676176697490⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1138475167705, 1182021100145, 1135117492384, 1179719775798⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨1732571525594, 1801255455762, 1728509224827, 1798899079175⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2415882070376, 2515749787455, 2411979316189, 2514398241733⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3166222426241, 3303399260406, 3163795067955, 3304591132011⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨3960223146496, 4140783633337, 3960998815637, 4146497627819⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨4774388344525, 5004186186912, 4780429272846, 5016763429897⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨5586065759760, 5870535702673, 5599661695730,
    5892570162599⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6374287529993, 6718232884965, 6397827955307,
    6752439105253⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7120460212539, 7527840257644, 7156295756271,
    7576908430601⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7808880168560, 8282610694808, 7859182800536,
    8349058934797⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨8427079269391, 8968857484571, 8493709739880,
    9054890158981⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨8965985941979, 9576148188619, 9050375288590,
    9683527595049⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨9419930198992, 10097347901032, 9522980232865,
    10227284701469⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨9786579361790, 10528595634747, 9908585110304,
    10681661509598⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨10045147130324, 10843184284123, 10184405264764,
    11017591104371⟩ := addRow (f := row) pref17 row17
theorem pref19 : sumRange 19 row = some ⟨10207969182144, 11052546145032, 10362232449831,
    11245897886110⟩ := addRow (f := row) pref18 row18
theorem pref20 : sumRange 20 row = some ⟨10284002509827, 11162960592077, 10449891353204,
    11371474284418⟩ := addRow (f := row) pref19 row19
theorem pref21 : sumRange 21 row = some ⟨10288845435813, 11171440854647, 10455979816798,
    11381644940722⟩ := addRow (f := row) pref20 row20
theorem pref22 : sumRange 22 row = some ⟨10288845435813, 11171440854647, 10455979816798,
    11381644940722⟩ := addRow (f := row) pref21 row21

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨10288845435813, 11171440854647, 10455979816798, 11381644940722⟩

theorem checked : check 52 22 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref22⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B038
