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

public import LeanPool.ShortBinaryCodes.Peer32MetricH

/-! Lookup tables for the verified coordinate permutations used by the finite certificate. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- Packed five-bit images of all positions under each rotation. -/
def rtab : X → ℕ :=
  ![1459980823972598128486511383358617792788444579872,
   1270247116831191694668962325033756405463758606400,
   901840882717103797286641569659623217999133417600,
   153600845313304262738586986925188719596906758400,
   305591854047330131509803211141377768857419814400,
   561181219181989834137210766790718176033851812000,
   1122361224062365625813757667974934598534232494400,
   961625548726680416864776534388985826105830979200,
   688904803028601410443484641242608123792139741600,
   1376566161204423006835625971442361738917615880000,
   1154576098007143785967878481682593956166256762400,
   1074447611738949204504080063011603147800789170400,
   510589096823319984625537031521012771298509156800,
   1019577947758553903218901263102442372136032073600,
   440589658907326193454429866251014989677864255392,
   841081053445347487428135088366504386917823573984,
   83595859050509827739897477080014589241410735968,
   115676958793429156904730428535202232817397796448,
   192769399328219994050259429364345916085518899296,
   385538798655271564272028898532119803711864516800,
   771076372459007604301858505339591891441266876800,
   270475049531163534617125927010073695929624876800,
   501210121988824886027769926806313092951625776800,
   952427764719368283345536932369346537532130130400,
   621759852171452981416568087605777177136216664000,
   1192360270356547282813852998663993159809207066400,
   786164316312477451983231483764415634915088805600,
   337625537164966859874787776282907172958285781344,
   673998050012948342319307345791300850660315997888,
   1309421602650965097001006521809624418717160818976,
   1347164298333064956606672732612158148501196867136]

/-- Packed images for the five powers of Frobenius. -/
def ftab : Y → ℕ :=
  ![1459980823972598128486511383358617792788444579872,
   850225758731225616148925150155573904376942727200,
   423613987327826877397451739352247528551039418400,
   516941751587093843421328203127675969731051271200,
   705982243263720410628782754300069809019673209888]

/-- Packed table of the permutation matching the two parents. -/
def mtab := 97050955611698262882273751268061494405883655200
/-- Packed table of the inverse matching permutation. -/
def ntab := 1364542851698749112842496087899307885962910989344

/-- Read the image at position `x` from a packed permutation table. -/
def get (n : ℕ) (x : I) : I :=
  ⟨((n >>> (5*x.val)) &&& 31) % 32,Nat.mod_lt _ (by decide)⟩

/-- Table evaluation of the rotation and Frobenius action. -/
def fast (a : X) (i : Y) (x : I) : I := get (rtab a) (get (ftab i) x)

theorem fast_correct (a : X) (i : Y) (x : I) : fast a i x = h a i x := by
  have r : ∀ j : X, ∀ y : I, get (rtab j) y = (R ^ j.val) y := by decide +kernel
  have f : ∀ j : Y, ∀ y : I, get (ftab j) y = (frobenius ^ j.val) y := by decide +kernel
  rw [fast,r,f]
  rfl

theorem forward_correct (x : I) : get mtab x = matchPerm x := by
  revert x
  decide +kernel

theorem backward_correct (x : I) : get ntab x = matchPerm⁻¹ x := by
  revert x
  decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
