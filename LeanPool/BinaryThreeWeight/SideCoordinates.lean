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

public import LeanPool.BinaryThreeWeight.BiSign
public import LeanPool.BinaryThreeWeight.SliceRoute

/-! Put the three nonexceptional cosets over the same pair of groups. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias Slice
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
variable {g : V → ℤ} {u x : V} {a b l : Frequency}

open scoped Classical in
/-- The negative product of the pole signs on the two coordinates. -/
noncomputable def first (z : X) (w : Y) := -pole z * pole w

/-- The pair of values of frequencies `a` and `b` at `v`. -/
def tag (a b : Frequency) (v : V) : Slice.Bit × Slice.Bit := (a v,b v)
theorem tag_add (a b : Frequency) (v w : V) :
    tag a b (v+w) = tag a b v + tag a b w := by simp [tag,map_add,Prod.mk_add_mk]

open scoped Classical in
/-- The additive map into the ambient space through the chosen subgroup coordinates. -/
def embed (e : X × Y ≃+ subgroup a b l) : X × Y →+ V :=
  (subgroup a b l).subtype.comp e.toAddMonoidHom

omit [Fintype X] [Fintype Y] in
theorem embed_tag (e : X × Y ≃+ subgroup a b l) (z : X × Y) :
    tag a b (embed e z) = 0 := Prod.ext ((mem_group _ _ _ _).mp (e z).property).1.1
      ((mem_group _ _ _ _).mp (e z).property).1.2

theorem dbl (v : V) : v+v = 0 := by
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) _

open scoped Classical in
theorem base_coord (d : SliceData g u a b l x) :
    ∃ (U W : AddSubgroup (subgroup a b l)),
      Fintype.card U = 8 ∧ Fintype.card W = 8 ∧
      ∃ (e : U × W ≃+ subgroup a b l) (p : V), tag a b p = tag a b x ∧
        ∀ z w, g (p + embed e (z,w)) = first z w := by
  obtain ⟨U,W,n,m,h,z₀,w₀,values⟩ := d.2.2.1.shape (SmallCubic.sep_subgroup _)
  let e : U × W ≃+ subgroup a b l :=
    { Equiv.ofBijective _ h with
      map_add' := by intro y z; dsimp; exact add_add_add_comm .. }
  let t := embed e
  refine ⟨U,W,n,m,e,x+t (z₀,w₀),?_,?_⟩
  · rw [tag_add,embed_tag,add_zero]
  intro z w
  rw [add_assoc,show t (z₀,w₀) + embed e (z,w) = t (z₀+z,w₀+w) from
    (map_add t (z₀,w₀) (z,w)).symm]
  change sub a b l x g ((z₀+z).val + (w₀+w).val) = _
  rw [values]
  by_cases hz : z = 0 <;> by_cases hw : w = 0 <;> simp [first,pole,hz,hw]

open scoped Classical in
theorem side_coord (s : Spectrum g) (d : SliceData g u a b l x)
    (n : Fintype.card X = 8) (m : Fintype.card Y = 8)
    (e : X × Y ≃+ subgroup a b l) {p y : V}
    (base : ∀ z w, g (p + embed e (z, w)) = first z w)
    (ny : tag a b y ≠ 0) (xy : tag a b y ≠ tag a b x) :
    ∃ (r : V) (i : X → ℤ) (j : Y → ℤ), tag a b r = tag a b y ∧
      NontrivialSign i ∧ NontrivialSign j ∧
      ∀ z w, g (r+embed e (z,w)) = mixed i j z w := by
  let q := fun v => diff g (p+y) (p+embed e v)
  have quad : IsQuad q := compose_quad (s.cubic _) _ _
  have qpm : IsSign q := fun _ => s.pm.diff_sign _ _
  have eq (z : X) (w : Y) : twist q z w = g (y+embed e (z,w)) := by
    have k : p + embed e (z,w) + (p+y) = y + embed e (z,w) := by
      rw [add_add_add_comm,dbl,zero_add,add_comm]
    change first z w * (g (p+embed e (z,w)) * g (p+embed e (z,w)+(p+y))) = _
    rw [k,← base,← mul_assoc]
    rcases s.pm (p+embed e (z,w)) with f|f <;> rw [f] <;> ring
  have total : (∑ z, ∑ w, twist q z w) = -28 := by
    have h := d.2.2.2.2.2.2 y (fun k => ny (Prod.ext k.1 k.2)) (fun k => xy (Prod.ext k.1 k.2))
    have pm : IsSign (sub a b l y g) := fun _ => s.pm _
    have t := pm.total
    rw [h,d.2.2.1.size] at t
    have v := e.toEquiv.sum_comp (sub a b l y g)
    rw [Fintype.sum_prod_type,t] at v
    simp only [eq]
    exact v.trans (by decide)
  obtain ⟨i,j,f,k,hf,hk,vals⟩ := (from_quad quad qpm n m total).normal
  refine ⟨y+embed e (i,j),f,k,by rw [tag_add,embed_tag,add_zero],hf,hk,?_⟩
  intro z w
  rw [add_assoc,← map_add,Prod.mk_add_mk,← eq,vals]

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
