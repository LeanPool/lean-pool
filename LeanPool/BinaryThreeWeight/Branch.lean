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

public import LeanPool.BinaryThreeWeight.Dispatch

/-! A generator witnessing the pinned rows can be chosen at minimum origin
rank. The rank depends on the size of the origin layer. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Finset Anchor Grid

/-- No candidate prefix with sign `s` admits a generator satisfying every pinned row. -/
def Impossible (s : ℤ) :=
  ∀ (P : Prefix) (D : Generator), Candidate s P → (∀ z, pinned s P z (rows D 0 z)) → False

open scoped Classical in
theorem minimize (s : ℤ) (f : Prefix → ℕ)
    (h : ∀ (P : Prefix) (D : Generator), Candidate s P → (∀ z, pinned s P z (rows D 0 z)) →
      (∀ (g : Sym) (a : Point), a ∈ P 0 → f P ≤ f (g.act a P)) → False) :
    Impossible s := by
  intro P D c m
  let goal (n : ℕ) := ∃ (Q : Prefix) (U : Generator), f Q = n ∧ Candidate s Q ∧
    ∀ z, pinned s Q z (rows U 0 z)
  have ex : ∃ n, goal n := ⟨_,P,D,rfl,c,m⟩
  obtain ⟨Q,U,e,d,w⟩ := Nat.find_spec ex
  apply h Q U d w
  intro g a ha
  rw [e]
  exact Nat.find_min' ex ⟨_,_,rfl,g.preserve a d w ha,g.transport a w⟩

theorem from_branches (two : Impossible (-1)) (four : Impossible 1) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨s,P,D,hs,c,m⟩ := get_prefix h
  rcases hs with rfl|rfl
  · exact four P D c m
  · exact two P D c m

open scoped Classical in
theorem chart_two
    (six : ∀ l ∈ sixCharts, chartScope (-1) [0, 6] l)
    (long : ∀ l ∈ longCharts, chartScope (-1) [0, 23] l) :
    Impossible (-1) := by
  apply minimize _ Anchor.rank
  intro P D c m mn
  rcases two_shapes c mn with h|h
  · obtain ⟨l,mem,r⟩ := project_six c h
    exact six l mem _ _ c m (by simp [h,value_zero,value_pt]) r
  obtain ⟨l,mem,r⟩ := project_long c h
  exact long l mem _ _ c m (by simp [h,value_zero,value_pt]) r

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
