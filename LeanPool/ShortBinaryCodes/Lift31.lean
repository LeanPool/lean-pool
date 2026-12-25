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

public import LeanPool.ShortBinaryCodes.Words31
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic

/-! A refinement of the residual argument of Puncture32Residual.
Keep the restriction map, so lifts of distinct words remain distinct. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31
open Finset
noncomputable section

open scoped Classical in
/-- Take a binary linear code of dimension k+1, distance at least d, and
a positive-weight word of weight below 2d. Restrict to its zero positions.
Each nonzero residual word has two nonzero lifts differing by x. -/
theorem residual_map {n k d m : ℕ} (D : Space n)
    (hd : ∀ y : D, y ≠ 0 → d ≤ wt y.val)
    (hk : Module.finrank (ZMod 2) D = k + 1)
    (x : D) (hx : 0 < wt x.val) (hsmall : wt x.val < 2 * d)
    (hm : wt x.val + m = n) :
    ∃ f : D →ₗ[ZMod 2] Bits m, Module.finrank (ZMod 2) f.range = k ∧
      (∀ z : f.range, z ≠ 0 → d - wt x.val / 2 ≤ wt z.val) ∧
      ∀ z : f.range, z ≠ 0 →
        ∃ y : D, y ≠ 0 ∧ y + x ≠ 0 ∧ f y = z.val ∧ f (y+x) = z.val ∧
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
    rw [equiv,paired]
    simp only [missed,S,card_filter]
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
      ∃ y : D, y ≠ 0 ∧ y + x ≠ 0 ∧ f y = z.val ∧ f (y+x) = z.val ∧
        wt y.val + wt (y+x).val = wt x.val + 2 * wt z.val := by
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp z.property
    refine ⟨y,?_,?_,hy,by rw [map_add,fx,add_zero,hy],by rw [← hy]; exact total y⟩
    · rintro rfl
      exact hz (Subtype.ext (hy.symm.trans (map_zero _)))
    · intro h
      apply hz
      apply Subtype.ext
      have hh := congrArg f h
      rw [map_add,fx,add_zero,hy,map_zero] at hh
      exact hh
  refine ⟨f,Nat.add_right_cancel size,?_,lifts⟩
  intro z hz
  obtain ⟨y,hy,hxy,_,_,ht⟩ := lifts z hz
  have h₁ := hd y hy
  have h₂ := hd (y+x) hxy
  omega

open scoped Classical in
/--
The length-17 distance-five and dimension-nine hypothesis gives an all-ones word and at least 68
words of weight six.
-/
def seventeen := ∀ R : Space 17, (∀ x : R, x ≠ 0 → 5 ≤ wt x.val) →
    Module.finrank (ZMod 2) R = 9 → ∀ [Fintype R],
      (∃ u : R, wt u.val = 17) ∧ 68 ≤ (univ.filter fun u : R => wt u.val = 6).card

open scoped Classical in
/--
A weight-fourteen word admits the weight-sum decomposition and forces at least 68 words of
weight fourteen.
-/
def canLift14 (C : Space 31) [Fintype C] :=
  ∀ x : C, wt x.val = 14 →
    (∃ y : C, wt y.val + wt (y+x).val = 48) ∧
    68 ≤ (univ.filter fun u : C => wt u.val = 14).card

open scoped Classical in
theorem lift14 (small : seventeen)
    (C : Space 31) [Fintype C] (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (he : ∀ x : C, 2 ∣ wt x.val) (hk : Module.finrank (ZMod 2) C = 10) : canLift14 C := by
  intro x hx
  obtain ⟨f,fr,fd,lifts⟩ := residual_map (k := 9) (m := 17) C hd hk x
      (by omega) (by omega) (by omega)
  rw [hx] at fd lifts
  let _ : Fintype f.range := Fintype.ofFinite _
  obtain ⟨⟨u,hu⟩,count⟩ := small f.range fd fr
  constructor
  · have hn : u ≠ 0 := by rintro rfl; simp [wt] at hu
    obtain ⟨y,_,_,_,_,hy⟩ := lifts u hn
    exact ⟨y,by omega⟩
  let L := univ.filter fun z : f.range => wt z.val = 6
  let M := univ.filter fun y : C => wt y.val = 14
  have total (z : L) : ∃ y : M, f y.val = z.val.val := by
    have hz : wt z.val.val = 6 := (mem_filter.mp z.property).2
    have hn : z.val ≠ 0 := by
      intro h
      rw [h] at hz
      simp [wt] at hz
    obtain ⟨y,hy,hy',fy,fy',e⟩ := lifts z.val hn
    have a := hd _ hy
    have b := hd _ hy'
    have c := he y
    by_cases p : wt y.val = 14
    · exact ⟨⟨y,mem_filter.mpr ⟨mem_univ _,p⟩⟩,fy⟩
    · exact ⟨⟨y+x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,fy'⟩
  choose g hg using total
  have inj : Function.Injective g := by
    intro z w h
    apply Subtype.ext
    apply Subtype.ext
    rw [← hg z, ← hg w, h]
  have t := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_coe] at t
  exact count.trans t

end
end LeanPool.ShortBinaryCodes.General.Base31
