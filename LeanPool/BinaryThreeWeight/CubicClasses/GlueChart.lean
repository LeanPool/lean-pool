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

public import LeanPool.BinaryThreeWeight.CubicClasses.TagChart
import Mathlib.Tactic.Abel

/-! Complete the fourth section and realize the signed template on an affine chart. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

theorem embed_value (L : Plane →ₗ[B] V) (x y z u : V) (l : Plane →ₗ[B] B)
    (d : B) (p : Plane) (i j r : B) :
    embed L x y z u l (p,i,j,r) + (x+y+z+d • u) =
      x+y+z+i • (y+z)+j • (x+z) + L p + (r+(l p+d)) • u := by
  change L p + i • (y+z) + j • (x+z) + (r+l p) • u + (x+y+z+d • u) = _
  simp only [add_smul]
  abel

theorem glue {g : V → ℤ} {T : Tag} {L : Plane →ₗ[B] V} {x y z u : V} {n : Template}
    (s : IsSign g) (q : ∀ w, IsQuad (diff g w))
    (h : ∀ v, diff g u v = -1 ↔ T v = 0)
    (ht : tagged T x y z) (tu : T u = 0) (flat : ∀ p, T (L p) = 0)
    (trans : ∀ p (b : B), L p + b • u = 0 → p = 0 ∧ b = 0)
    (pos : ∀ p, g (x + L p) = ref p.1 p.2 ∧
        g (y + L p) = middle n p ∧ g (z + L p) = lastSlice n p) :
    ∃ (A : Chart ≃ₗ[B] V) (a : V), ∀ v, g (A v+a)=entry n v := by
  have neg (p : Plane) : g (x+y+z+L p+u) = -g (x+y+z+L p) := by
    rw [parity_tag s h]
    simp [flat,ht.2.2.2,twice]
  have same {v : V} (hv : T v ≠ 0) (p : Plane) (b : B) :
      g (v+L p+b • u)=g (v+L p) := by
    rcases bits b with rfl|rfl
    · simp
    rw [one_smul,parity_tag s h]
    simp [flat,hv]
  obtain ⟨l,d,e⟩ := fourth s q x y z u L neg
  refine ⟨LinearEquiv.ofBijective _ (embed_bijective ht tu flat trans l),x+y+z+d • u,?_⟩
  rintro ⟨p,i,j,r⟩
  change g (embed L x y z u l (p,i,j,r) + (x+y+z+d • u)) = _
  rw [embed_value]
  have xx : x+y+z+(y+z)=x := by rw [add_assoc x y,add_assoc,twice,add_zero]
  have yy : x+y+z+(x+z)=y := by rw [add_comm x y,add_assoc y x,add_assoc,twice,add_zero]
  have zz : x+(x+z)=z := by rw [← add_assoc,twice,zero_add]
  obtain ⟨a,b,c⟩ := pos p
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl
  · rw [zero_smul,zero_smul,add_zero,add_zero,e,a,b,c]
    simp [entry]
  · rw [zero_smul,one_smul,add_zero,yy,same ht.2.1,b]
    simp [entry]
  · rw [one_smul,zero_smul,add_zero,xx,same ht.1,a]
    simp [entry]
  · rw [one_smul,one_smul,xx,zz,same ht.2.2.1,c]
    simp [entry]

end LeanPool.BinaryThreeWeight.Unrestricted.Four
