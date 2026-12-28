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

public import LeanPool.ShortBinaryCodes.Sieve32Weight

/-! A short odd residual cannot define a second deep layer. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open Class32 (supp)

open scoped Classical in
theorem relation (u y : W) : wt (u + y) + wt y =
    wt u + 2 * ∑ i ∈ supp y, tally u i := by
  have eq : ∀ x z : ZMod 2,
      (if x+z ≠ 0 then 1 else 0 : ℕ) + (if z ≠ 0 then 1 else 0) =
      (if x ≠ 0 then 1 else 0) + 2 * (if z ≠ 0 then (if x = 0 then 1 else 0) else 0) := by
    decide
  simp only [wt,Pi.add_apply,card_filter,supp,tally,sum_filter,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => eq (u i) (y i))

open scoped Classical in
/-- A weight-twenty witness raises any allowed short odd residual to weight at least 23. -/
def Probes (C : Space 32) (i : I) : Prop :=
  ∀ y : W, y i = 0 → (wt y = 3 ∨ wt y = 5 ∨ wt y = 7) →
    ∃ u ∈ C, wt u = 20 ∧ 23 ≤ wt (u+y)

open scoped Classical in
private theorem transport {D E : Space 32} {p : P}
    (f : ∀ x, x ∈ D ↔ pull p x ∈ E)
    (y : W) (ok : ∃ u ∈ E, wt u = 20 ∧ 23 ≤ wt (u + pull p y)) :
    ∃ u ∈ D, wt u = 20 ∧ 23 ≤ wt (u + y) := by
  obtain ⟨u,hu,w,t⟩ := ok
  let z := (pull p).symm u
  have e : pull p z = u := (pull p).apply_symm_apply _
  exact ⟨z,(f z).mpr (e.symm ▸ hu),by rwa [← pull_weight p z,e],
    by rwa [← pull_weight p (z+y),map_add,e]⟩

open scoped Classical in
theorem probes_of_checked (e : Bool) {a : ℕ} (data : Accurate (Mark32.base e) a)
    (ok : pass a) : Probes (Mark32.base e) 0 := by
  intro y hy h
  have p : 0 < (supp y).card := by change 0 < wt y; omega
  obtain ⟨j,hj⟩ := card_pos.mp p
  have ne := (mem_filter.mp hj).2
  have jn : j ≠ 0 := by rintro rfl; contradiction
  have orbit : ∀ z : I, z ≠ 0 → ∃ a : A, move (a,0) 1 = z := by decide +kernel
  obtain ⟨k,hk⟩ := orbit j jn
  let g := move (k,0)
  have gz : g 0 = 0 := (by decide +kernel : ∀ b : A, move (b,0) 0 = 0) k
  apply transport (p := g) (E := Mark32.base e) (move_mem e (k,0)) y
  have nz : 0 ∉ supp (pull g y) :=
    fun q => (mem_filter.mp q).2 (show y (g 0) = 0 from by rwa [gz])
  have pos : 1 ∈ supp (pull g y) := mem_filter.mpr ⟨mem_univ _,show y (g 1) ≠ 0 from hk.symm ▸ ne⟩
  have card : (supp (pull g y)).card = wt y := pull_weight _ _
  obtain ⟨u,m,w,t⟩ := witnesses _ data ok _ nz pos (by omega)
  refine ⟨u,m,w,?_⟩
  have r := relation u (pull g y)
  have m' := (Nat.add_le_add_left t (wt u)).trans_eq r.symm
  rw [card,w,pull_weight] at m'
  omega

theorem descend {D E : Space 32} {i j : I} (g : aligned D E i j) (ok : Probes E j) :
    Probes D i := by
  obtain ⟨p,hp,m⟩ := g
  intro y hy h
  exact transport m y (ok (pull p y) (show y (p j) = 0 from by rwa [hp]) (by rwa [pull_weight]))

end
end LeanPool.ShortBinaryCodes.General.Sieve32
