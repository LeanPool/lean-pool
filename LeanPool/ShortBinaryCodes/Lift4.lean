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

public import LeanPool.ShortBinaryCodes.Lift31
public import LeanPool.ShortBinaryCodes.Short13
public import LeanPool.ShortBinaryCodes.ParentBound32

/-! The weight-four word in the length-thirteen residual already
follows from the existing obstruction for even codes of length thirteen. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31
open Finset
noncomputable section
variable {C : Space 31}

open scoped Classical in
/-- The linear functional summing all binary coordinates. -/
def parity {n : ℕ} : Bits n →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

open scoped Classical in
theorem parity_wt {n : ℕ} (x : Bits n) : parity x = (wt x : ZMod 2) := by
  change ∑ i, x i = _
  rw [wt,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact (by decide : ∀ b : ZMod 2, b = if b ≠ 0 then 1 else 0) (x i)

theorem parity_even {n : ℕ} (x : Bits n) : parity x = 0 ↔ 2 ∣ wt x := by
  rw [parity_wt, ZMod.natCast_eq_zero_iff]

open scoped Classical in
theorem four13 (R : Space 13) (hr : Module.finrank (ZMod 2) R = 9)
    (hd : ∀ x : R, x ≠ 0 → 3 ≤ wt x.val) : ∃ z : R, wt z.val = 4 := by
  let f := parity.comp R.subtype
  have t := f.finrank_range_add_finrank_ker
  have bound := f.range.finrank_le
  rw [Module.finrank_self] at bound
  let E : Space 13 := f.ker.map R.subtype
  have eq : Module.finrank (ZMod 2) E = Module.finrank (ZMod 2) f.ker :=
    (Submodule.equivMapOfInjective R.subtype R.subtype_injective f.ker).finrank_eq.symm
  obtain ⟨A,hA,ha⟩ := Parent32.restrict (k := 5) E (by omega)
  have sub (x : A) : x.val ∈ R ∧ 2 ∣ wt x.val := by
    obtain ⟨y,hy,e⟩ := Submodule.mem_map.mp (hA x.property)
    rw [← e]
    exact ⟨y.property,(parity_even y.val).mp hy⟩
  by_contra h
  refine Shorten.no_even_13 A (fun x => (sub x).2) ?_ ha
  intro x hx
  let y : R := ⟨x.val,(sub x).1⟩
  have h1 : 3 ≤ wt x.val := hd y (fun e => hx (Subtype.ext (congrArg (fun u : R => u.val) e)))
  have h2 : wt x.val ≠ 4 := fun e => h ⟨y,e⟩
  have h3 := (sub x).2
  omega

open scoped Classical in
theorem no18 (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (he : ∀ x : C, 2 ∣ wt x.val) (hk : Module.finrank (ZMod 2) C = 10)
    (no14 : ∀ x : C, wt x.val ≠ 14) (x : C) : wt x.val ≠ 18 := by
  intro h
  obtain ⟨f,r,d,l⟩ := residual_map C (k := 9) (m := 13) hd hk x
      (by omega) (by omega) (by omega)
  rw [h] at d l
  obtain ⟨z,hz⟩ := four13 _ r d
  obtain ⟨y,hy,hxy,_,_,e⟩ := l z (by rintro rfl; simp [wt] at hz)
  have a := hd _ hy
  have b := hd _ hxy
  have c := no14 y
  have p := no14 (y+x)
  have t := he y
  omega

end
end LeanPool.ShortBinaryCodes.General.Base31
