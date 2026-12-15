/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data

/-!
Kernel-evaluable comparison of figure-eight shooting boxes with the demo Fourier curve
    `Figure8.demoCurve`, and the cursor data for it.
-/

@[expose] public section

/-! Kernel-evaluable comparison of the shooting boxes with the demo Fourier curve. -/

namespace Fig8C

/-- An enclosure of a point `(cos θ, sin θ)` on the unit circle. -/
structure CS where
  /-- Enclosure of the cosine. -/
  c : IV
  /-- Enclosure of the sine. -/
  s : IV
deriving Repr, DecidableEq

/-- Enclosure of the rotation by a second angle. -/
def CS.rot (a b : CS) : CS := ⟨(a.c.mul b.c).sub (a.s.mul b.s), (a.s.mul b.c).add (a.c.mul b.s)⟩
/-- Enclosure of the conjugate angle. -/
def CS.cj (a : CS) : CS := ⟨a.c, a.s.neg⟩

/-- enclosure of `(cos (π/4800), sin (π/4800))` -/
def baseA : CS := ⟨⟨1208925560681800731519540, 1208925560682042516683464⟩,
  ⟨791240042062990217476, 791240042304775381400⟩⟩
/-- The angle `0`. -/
def oneCS : CS := ⟨⟨S, S⟩, ⟨0, 0⟩⟩
/-- Rotate `n` times by the angle `b`. -/
def rotN (b : CS) : Nat → CS → CS
  | 0, x => x
  | n + 1, x => rotN b n (x.rot b)
/-- Twice the base angle. -/
def base2 : CS := baseA.rot baseA

/-- `(sin (m a), sin ((m+1) a))` from `(cos a, sin a)` by the Chebyshev recurrence -/
def chebP (x : CS) : Nat → IV × IV
  | 0 => (⟨0, 0⟩, x.s)
  | m + 1 =>
    let (previous, current) := chebP x m
    let product := x.c.mul current
    (current, (product.add product).sub previous)
/-- Enclosure of `sin (m θ)`. -/
def sinN (x : CS) (m : Nat) : IV := (chebP x m).1

/-- Enclosure of the demo Fourier coefficient of `sin (1 θ)` in the horizontal coordinate. -/
def cX1 : IV := ⟨1324835095708613546943512, 1324835095708613546943513⟩
/-- Enclosure of the demo Fourier coefficient of `sin (5 θ)` in the horizontal coordinate. -/
def cX5 : IV := ⟨-30558416355992093846239, -30558416355992093846238⟩
/-- Enclosure of the demo Fourier coefficient of `sin (7 θ)` in the horizontal coordinate. -/
def cX7 : IV := ⟨-7071542617453467621308, -7071542617453467621307⟩
/-- Enclosure of the demo Fourier coefficient of `sin (11 θ)` in the horizontal coordinate. -/
def cX11 : IV := ⟨508956457164318781064, 508956457164318781065⟩
/-- Enclosure of the demo Fourier coefficient of `sin (13 θ)` in the horizontal coordinate. -/
def cX13 : IV := ⟨147779899268569445042, 147779899268569445043⟩
/-- Enclosure of the demo Fourier coefficient of `sin (2 θ)` in the vertical coordinate. -/
def cY2 : IV := ⟨407750141482405643385047, 407750141482405643385048⟩
/-- Enclosure of the demo Fourier coefficient of `sin (4 θ)` in the vertical coordinate. -/
def cY4 : IV := ⟨67351542570672259679532, 67351542570672259679533⟩
/-- Enclosure of the demo Fourier coefficient of `sin (8 θ)` in the vertical coordinate. -/
def cY8 : IV := ⟨-3615850064194124083648, -3615850064194124083647⟩
/-- Enclosure of the demo Fourier coefficient of `sin (10 θ)` in the vertical coordinate. -/
def cY10 : IV := ⟨-970072068932296613428, -970072068932296613427⟩
/-- Enclosure of the demo Fourier coefficient of `sin (14 θ)` in the vertical coordinate. -/
def cY14 : IV := ⟨81910234139652893201, 81910234139652893202⟩
/-- Enclosure of the demo Fourier coefficient of `sin (16 θ)` in the vertical coordinate. -/
def cY16 : IV := ⟨25026006020750309944, 25026006020750309945⟩

/-- Enclosure of the horizontal coordinate of the demo curve. -/
def DXI (x : CS) : IV :=
  ((((cX1.mul (sinN x 1)).add (cX5.mul (sinN x 5))).add (cX7.mul (sinN x 7))).add
    (cX11.mul (sinN x 11))).add (cX13.mul (sinN x 13))
/-- Enclosure of the vertical coordinate of the demo curve. -/
def DYI (x : CS) : IV :=
  (((((cY2.mul (sinN x 2)).add (cY4.mul (sinN x 4))).add (cY8.mul (sinN x 8))).add
    (cY10.mul (sinN x 10))).add (cY14.mul (sinN x 14))).add (cY16.mul (sinN x 16))

/-- Lipschitz slacks `L · π/4800` -/
def slX : Int := 1004425136894438118143
/-- Bound on the slope of the vertical coordinate of the demo curve. -/
def slY : Int := 736367216213706346480
/-- `10⁻⁴` (scaled, rounded down) -/
def bnd : Int := 120892581961462917470

/-- Enclosure of the squared distance from a box to the demo curve at an angle. -/
def dist2 (P : P2) (x : CS) : IV :=
  ((P.x.sub (DXI x)).infl slX).sq.add ((P.y.sub (DYI x)).infl slY).sq
/-- The squared distance from the box to the demo curve is below the bound. -/
def chkPt (P : P2) (x : CS) : Bool := decide ((dist2 P x).hi < bnd)

/-- The three bodies are close to the demo curve at their cursor angles. -/
def chkD (Bx : St) (A B C : CS) : Bool :=
  chkPt Bx.q0 A && chkPt ⟨Bx.q1.x, Bx.q1.y.neg⟩ B && chkPt ⟨Bx.q2.x.neg, Bx.q2.y⟩ C

/-- Run `n` validated steps, comparing each a priori box with the demo curve. -/
def runD (d : HD) : Nat → St → CS → CS → CS → Option (St × CS × CS × CS)
  | 0, x, A, B, C => some (x, A, B, C)
  | k + 1, x, A, B, C => match step d (fun _ => true) x with
    | none => none
    | some (Bx, y) => if chkD Bx A B C then runD d k y (A.rot base2) (B.rot base2.cj) (C.rot base2)
        else none

/-- Initial cursor of body 0. -/
def A0 : CS := rotN baseA 1 oneCS
/-- Initial cursor of body 1. -/
def B0 : CS := rotN baseA 1599 oneCS
/-- Initial cursor of body 2. -/
def C0 : CS := rotN baseA 1601 oneCS

end Fig8C


namespace Fig8C

/-- Cursor of body 0 at the end of demo chunk 0. -/
def DA1 : CS :=
  ⟨⟨1207227359902165097082748, 1207227359922783615755830⟩, ⟨64060430909721410251822,
  64060430930339928924902⟩⟩
/-- Cursor of body 1 at the end of demo chunk 0. -/
def DB1 : CS :=
  ⟨⟨659091640040259503708053, 659091640980464250987526⟩, ⟨1013459345897704737409124,
  1013459346837909484688582⟩⟩
/-- Cursor of body 2 at the end of demo chunk 0. -/
def DC1 : CS :=
  ⟨⟨548135718931253037375362, 548135719872971920716283⟩, ⟨1077519776816978338972530,
  1077519777758697222313436⟩⟩

/-- Cursor of body 0 at the end of demo chunk 1. -/
def DA2 : CS :=
  ⟨⟨1202220232841315396400746, 1202220232884388446779136⟩, ⟨127154036587975084716270,
  127154036631048135094656⟩⟩
/-- Cursor of body 1 at the end of demo chunk 1. -/
def DB2 : CS :=
  ⟨⟨711228741819856712544009, 711228742838142381073776⟩, ⟨977576243788974552537722,
  977576244807260221067480⟩⟩
/-- Cursor of body 2 at the end of demo chunk 1. -/
def DC2 : CS :=
  ⟨⟨490991490024480381475651, 490991491043224368049827⟩, ⟨1104730280398257003433171,
  1104730281417000990007337⟩⟩

/-- Cursor of body 0 at the end of demo chunk 2. -/
def DA3 : CS :=
  ⟨⟨1193917903686426995979088, 1193917903754085405669426⟩, ⟨189899121889185391445169,
  189899121956843801135501⟩⟩
/-- Cursor of body 1 at the end of demo chunk 2. -/
def DB3 : CS :=
  ⟨⟨761416415051422917110453, 761416416152211405643407⟩, ⟨939013673142903877963657,
  939013674243692366496595⟩⟩
/-- Cursor of body 2 at the end of demo chunk 2. -/
def DC3 : CS :=
  ⟨⟨432501487568750292152915, 432501488668127786720422⟩, ⟨1128912795066623971256169,
  1128912796166001465823663⟩⟩

/-- Cursor of body 0 at the end of demo chunk 3. -/
def DA4 : CS :=
  ⟨⟨1182343128544565257817412, 1182343128638993194125016⟩, ⟨252123706895838754393624,
  252123706990266690701211⟩⟩
/-- Cursor of body 1 at the end of demo chunk 3. -/
def DB4 : CS :=
  ⟨⟨809517098810939182770544, 809517099998813466424277⟩, ⟨897877331284988567412282,
  897877332472862851066005⟩⟩
/-- Cursor of body 2 at the end of demo chunk 3. -/
def DC4 : CS :=
  ⟨⟨372826028595031899275445, 372826029778773903466697⟩, ⟨1150001038230107429718530,
  1150001039413849433909765⟩⟩

/-- Cursor of body 0 at the end of demo chunk 4. -/
def DA5 : CS :=
  ⟨⟨1167527633069777665766104, 1167527633193213129971253⟩, ⟨313657238345546205759091,
  313657238468981669964220⟩⟩
/-- Cursor of body 1 at the end of demo chunk 4. -/
def DB5 : CS :=
  ⟨⟨855398952467454210939831, 855398953747166566120011⟩, ⟨854279970068705104053833,
  854279971348417459234006⟩⟩
/-- Cursor of body 2 at the end of demo chunk 4. -/
def DC5 : CS :=
  ⟨⟨312128679388200843492845, 312128680660169175195603⟩, ⟨1167937208479841053690801,
  1167937209751809385393549⟩⟩

/-- Cursor of body 0 at the end of demo chunk 5. -/
def DA6 : CS :=
  ⟨⟨1149512025505281130590680, 1149512025660016652583645⟩, ⟨374331057105680408270955,
  374331057260415930263906⟩⟩
/-- Cursor of body 1 at the end of demo chunk 5. -/
def DB6 : CS :=
  ⟨⟨898936217049089088760563, 898936218425569969919617⟩, ⟨808341086830516948765946,
  808341088206997829924985⟩⟩
/-- Cursor of body 2 at the end of demo chunk 5. -/
def DC6 : CS :=
  ⟨⟨250575807163221290056310, 250575808527417434465668⟩, ⟨1182672144019707486454751,
  1182672145383903630864103⟩⟩

/-- Cursor of body 0 at the end of demo chunk 6. -/
def DA7 : CS :=
  ⟨⟨1128345685379089793501476, 1128345685567473343549291⟩, ⟨433978860456334650857794,
  433978860644718200905594⟩⟩
/-- Cursor of body 1 at the end of demo chunk 6. -/
def DB7 : CS :=
  ⟨⟨940009559939637222354052, 940009561418004826157985⟩, ⟨760186596855980863912180,
  760186598334348467716097⟩⟩
/-- Cursor of body 2 at the end of demo chunk 6. -/
def DC7 : CS :=
  ⟨⟨188336124064173233677471, 188336125524747854906503⟩, ⟨1194165457415403781138721,
  1194165458875978402367746⟩⟩

/-- Cursor of body 0 at the end of demo chunk 7. -/
def DA8 : CS :=
  ⟨⟨1104086628158160875165765, 1104086628382597009991283⟩, ⟨492437157914518359478321,
  492437158138954494303825⟩⟩
/-- Cursor of body 1 at the end of demo chunk 7. -/
def DB8 : CS :=
  ⟨⟨978506401960970031192941, 978506403546540585000804⟩, ⟨709948488254700846993338,
  709948489840271400801187⟩⟩
/-- Cursor of body 2 at the end of demo chunk 7. -/
def DC8 : CS :=
  ⟨⟨125580224735992062917328, 125580226297255206109110⟩, ⟨1202385646293590979261684,
  1202385647854854122453470⟩⟩

/-- Cursor of body 0 at the end of demo chunk 8. -/
def DA9 : CS :=
  ⟨⟨1076801346232032148127034, 1076801346494983408894980⟩, ⟨549545719350206686644072,
  549545719613157947412003⟩⟩
/-- Cursor of body 1 at the end of demo chunk 8. -/
def DB9 : CS :=
  ⟨⟨1014321225944738263110344, 1014321227643037076073918⟩, ⟨657764460190093434397411,
  657764461888392247360975⟩⟩
/-- Cursor of body 2 at the end of demo chunk 8. -/
def DC9 : CS :=
  ⟨⟨62480118736404101461550, 62480120402836116457694⟩, ⟨1207310179687709150491242,
  1207310181354141165487388⟩⟩

/-- Cursor of body 0 at the end of demo chunk 9. -/
def DA10 : CS :=
  ⟨⟨1046564626661803828671010, 1046564626965792408898489⟩, ⟨605148014165989235316965,
  605148014469977815544435⟩⟩
/-- Cursor of body 1 at the end of demo chunk 9. -/
def DB10 : CS :=
  ⟨⟨1047355865947595343412093, 1047355867764368659983369⟩, ⟨603777545455551440424740,
  603777547272324756996015⟩⟩
/-- Cursor of body 2 at the end of demo chunk 9. -/
def DC10 : CS :=
  ⟨⟨-791240930315492268384, -791239154052273457279⟩, ⟨1208925559793790014831481,
  1208925561570053233642578⟩⟩

/-- Cursor of body 0 at the start of demo chunk `k`. -/
def DAS : Nat → CS
  | 0 => A0 | 1 => DA1 | 2 => DA2 | 3 => DA3 | 4 => DA4 | 5 => DA5 | 6 => DA6 | 7 => DA7 | 8 => DA8
      | 9 => DA9 | _ => DA10
/-- Cursor of body 1 at the start of demo chunk `k`. -/
def DBS : Nat → CS
  | 0 => B0 | 1 => DB1 | 2 => DB2 | 3 => DB3 | 4 => DB4 | 5 => DB5 | 6 => DB6 | 7 => DB7 | 8 => DB8
      | 9 => DB9 | _ => DB10
/-- Cursor of body 2 at the start of demo chunk `k`. -/
def DCS : Nat → CS
  | 0 => C0 | 1 => DC1 | 2 => DC2 | 3 => DC3 | 4 => DC4 | 5 => DC5 | 6 => DC6 | 7 => DC7 | 8 => DC8
      | 9 => DC9 | _ => DC10

end Fig8C
