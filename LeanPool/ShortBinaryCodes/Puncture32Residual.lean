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

public import LeanPool.ShortBinaryCodes.Universal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic

/-! Residual codes over the binary field. Keep the coordinates outside a
support. The two lifts in the parent supply both a minimum-distance bound
and an exact sum of weights. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Parent32
open Finset
noncomputable section

open scoped Classical in
/-- Take a binary linear code of dimension k+1, distance at least d, and
a positive-weight word of weight below 2d. Restrict to its zero positions.
Each nonzero residual word has two nonzero lifts differing by x. -/
theorem puncture_residual {n k d m : ℕ} (D : Space n)
    (hd : ∀ y : D, y ≠ 0 → d ≤ wt y.val)
    (hk : Module.finrank (ZMod 2) D = k + 1)
    (x : D) (hx : 0 < wt x.val) (hsmall : wt x.val < 2 * d)
    (hm : wt x.val + m = n) :
    ∃ R : Space m, Module.finrank (ZMod 2) R = k ∧
      (∀ z : R, z ≠ 0 → d - wt x.val / 2 ≤ wt z.val) ∧
      ∀ z : R, z ≠ 0 →
        ∃ y : D, y ≠ 0 ∧ y + x ≠ 0 ∧
          wt y.val + wt (y+x).val = wt x.val + 2 * wt z.val := by
  let S := univ.filter fun i => x.val i = 0
  have hS : S.card = m := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => x.val i = 0)
    rw [card_univ,Fintype.card_fin] at h
    change S.card + wt x.val = n at h
    omega
  let e : Fin m ≃ S := (equivFinOfCardEq hS).symm
  let f : D →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun y i => y.val (e i).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have fx : f x = 0 := by
    funext i
    exact (mem_filter.mp (e i).property).2
  have total (y : D) :
      wt y.val + wt (y+x).val = wt x.val + 2 * wt (f y) := by
    have equiv : wt (f y) = ∑ i ∈ S, if y.val i ≠ 0 then 1 else 0 := by
      rw [wt,card_filter]
      exact (Fintype.sum_equiv e _ (fun i => if y.val i.val ≠ 0 then 1 else 0)
        (fun _ => rfl)).trans (sum_attach S (fun i => if y.val i ≠ 0 then 1 else 0))
    rw [equiv]
    simp only [S,wt,card_filter,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ a b : ZMod 2, (if a ≠ 0 then 1 else 0) +
      (if a + b ≠ 0 then 1 else 0) = (if b ≠ 0 then 1 else 0) +
      2 * (if b = 0 then (if a ≠ 0 then 1 else 0) else 0)) _ _
  have nonzero : x ≠ 0 := by
    rintro rfl
    simp [wt] at hx
  have ker : f.ker = Submodule.span (ZMod 2) {x} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr fx)
    intro y hy
    by_cases h0 : y = 0
    · exact h0 ▸ Submodule.zero_mem _
    by_cases h1 : y + x = 0
    · have he : y = x := by
        apply Subtype.ext
        funext i
        have bit : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact bit _ _ (congrFun (congrArg Subtype.val h1) i)
      rw [he]
      exact Submodule.subset_span (Set.mem_singleton _)
    have h := total y
    rw [LinearMap.mem_ker.mp hy,show wt (0 : Fin m → ZMod 2) = 0 by simp [wt]] at h
    have ha := hd y h0
    have hb := hd (y+x) h1
    omega
  have size := f.finrank_range_add_finrank_ker
  rw [ker,finrank_span_singleton nonzero,hk] at size
  have lifts (z : f.range) (hz : z ≠ 0) :
      ∃ y : D, y ≠ 0 ∧ y + x ≠ 0 ∧
        wt y.val + wt (y+x).val = wt x.val + 2 * wt z.val := by
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp z.property
    refine ⟨y,?_,?_,by rw [← hy]; exact total y⟩
    · rintro rfl
      exact hz (Subtype.ext (hy.symm.trans (map_zero _)))
    · intro h
      apply hz
      apply Subtype.ext
      have hh := congrArg f h
      rw [map_add,fx,add_zero,hy,map_zero] at hh
      exact hh
  refine ⟨f.range,Nat.add_right_cancel size,?_,lifts⟩
  intro z hz
  obtain ⟨y,hy,hxy,ht⟩ := lifts z hz
  have h₁ := hd y hy
  have h₂ := hd (y+x) hxy
  omega

end
end LeanPool.ShortBinaryCodes.General.Parent32
