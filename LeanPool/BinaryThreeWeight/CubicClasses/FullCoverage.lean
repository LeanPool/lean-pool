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

public import LeanPool.BinaryThreeWeight.CubicClasses.GlueChart

/-! General affine coverage, with no lift, spectrum or choice of sign at zero.
Every such cubic sign is covered by one of the four indicated representatives.
Pairwise inequivalence is a separate question. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight Twist

open scoped Classical in
/-- The derivative and sum conditions suffice without an extra spectral bound. -/
theorem four_covered (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (sum : ∑ v, g v = -184) : FourCovered g := by
  obtain ⟨u,nu,hu,ru⟩ := rank_two_exists g s q sum
  obtain ⟨w,x,y,z,a,b,l,e,p,lu,hx,hy,hz,pr⟩ :=
    profiles_at s q sum (u:=u) ⟨nu,hu,ru⟩
  let f := fun v => g (w+v)
  have sf : IsSign f := fun _ => s _
  have qf (v : V) : IsQuad (diff f v) := by
    have d : diff f v = fun t => diff g v (w+t) := by
      funext t; simp only [diff,f,add_assoc]
    rw [d]
    exact Flats.shift_quad (q v) w
  let L := (Twist.flat a b l).subtype.comp e.toLinearMap
  let T := a.prod b
  have ux : T x=(1,0) := Prod.ext hx.1 hx.2
  have uy : T y=(0,1) := Prod.ext hy.1 hy.2
  have uz : T z=(1,1) := Prod.ext hz.1 hz.2
  have tags : tagged T x y z := by unfold tagged; rw [ux,uy,uz]; decide
  have tu : T u=0 := Prod.ext p.2.1 p.2.2.1
  have h (v : V) : diff f u v= -1 ↔ T v=0 := by
    rw [p.2.2.2]
    exact ⟨fun d => Prod.ext d.1 d.2,fun d => ⟨congrArg Prod.fst d,congrArg Prod.snd d⟩⟩
  have tl (i : Six) : T (L i)=0 :=
    Prod.ext (e i).property.1.1 (e i).property.1.2
  have ll (i : Six) : l (L i)=0 := (e i).property.2
  obtain ⟨X,Y,Z,tag,hX,hYZ⟩ := reorder T (weightSum f L) x y z tags pr
  obtain ⟨E,i,j,k,n,eq⟩ := positive_triple sf qf hX hYZ
  let P := L.comp E.toLinearMap
  have trans (v : Four.Plane) (r : B) (d : P v+r • u=0) : v=0 ∧ r=0 := by
    change L (E v) + r • u=0 at d
    have r0 : r=0 := by simpa [ll,lu] using congrArg l d
    rw [r0,zero_smul,add_zero] at d
    refine ⟨E.injective (e.injective ?_),r0⟩
    rw [map_zero,map_zero]
    exact Subtype.ext d
  have vals (v : Four.Plane) : f (X+L i+P v)=ref v.1 v.2 ∧
      f (Y+L j+P v)=middle n v ∧ f (Z+L k+P v)=lastSlice n v := by
    have ev := eq v
    simp only [cut,map_add,← add_assoc] at ev
    exact ev
  obtain ⟨A,c,W⟩ := glue sf qf h (tag.move tl i j k) tu (fun v => tl (E v)) trans vals
  refine four_of_chart (n:=n) A (w+c) (fun v => ?_)
  rw [add_left_comm]
  exact W v

/-- The four representatives also witness coverage by the original list of eight. -/
theorem coverage : Coverage :=
  fun g s q sum => covered_of_four (four_covered g s q sum)

end LeanPool.BinaryThreeWeight.Unrestricted.Four
