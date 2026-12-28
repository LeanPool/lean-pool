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

public import LeanPool.ShortBinaryCodes.Rebuild32Split

/-! If both lifts have the same coordinate type, the swap either fixes
the missing position or identifies two copies of the parity column. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}

theorem same_repeated (c : Family C) (e : Family E) (a : uncovered C i)
    (b : uncovered E i) (s : Equivalent (lift C i) (lift E i))
    (r : Repeated C) (t : Repeated E) : Equivalent C E := by
  obtain ⟨x,hx⟩ := Mark32.covers _ c
  obtain ⟨y,hy⟩ := Mark32.covers _ e
  have s₁ := lift_side c a x hx
  have s₂ := lift_side e b y hy
  have first := sides _ _ (s₁.symm.trans (s.trans s₂))
  have second := ((kind x C hx).2.1.mp r).trans ((kind y E hy).2.1.mp t).symm
  have bxy : x = y := Prod.ext first second
  rw [bxy] at hx
  exact hx.trans hy.symm

open scoped Classical in
theorem repeat_at (c : Family C) (a : uncovered C i) (b : uncovered C j) (d : j ≠ i) :
    Repeated C :=
  ⟨i,j,d.symm,same_column ((uncovered_iff _ c.1 c.2.1 i).mp a)
    ((uncovered_iff _ c.1 c.2.1 j).mp b)⟩

open scoped Classical in
theorem equivalent_when_same (c : Family C) (e : Family E)
    (h : low C = low E) (a : uncovered C i)
    (s : Equivalent (lift C i) (lift E i)) : Equivalent C E := by
  by_cases eq : E = C
  · exact eq ▸ (Equivalent.refl C)
  have b := gap_low a h
  obtain ⟨d,m⟩ := split c e h a eq
  obtain ⟨x,y,_,p⟩ := (swap_criterion d.1).mp ⟨d,s⟩
  let t := Equiv.swap x y
  have fixes (w : W) (hw : w ∈ closure C) : pull t w = w := by
    have r := swap_common d.1 x y p w (by rw [m]; exact hw)
    ext l
    change w (Equiv.swap x y l) = w l
    by_cases u : l = x
    · rw [u,Equiv.swap_apply_left,r]
    by_cases v : l = y
    · rw [v,Equiv.swap_apply_right,r]
    rw [Equiv.swap_apply_of_ne_of_ne u v]
  by_cases k : t i = i
  · have f : Carries (closure C) (closure E) t := by
      rw [← closure_eq h]
      intro w
      change w ∈ closure C ↔ pull t w ∈ closure C
      constructor
      · exact fun hw => (fixes w hw).symm ▸ hw
      · intro hw
        have g := fixes _ hw
        rwa [((pull t).injective g)] at hw
    exact ⟨t,recover c a e b p f k⟩
  have z : uncovered C (t i) := by
    intro w hw w12
    have f : w ∈ closure C := le_extension _ (Submodule.subset_span (show w ∈ low C from ⟨hw,w12⟩))
    exact (congrFun (fixes w f) i).trans (a w hw w12)
  exact same_repeated c e a b s (repeat_at c a z k) (repeat_at e b (gap_low z h) k)

open scoped Classical in
theorem compare_split (c : Family C) (e : Family E) (u : Family U) (v : Family V)
    (h : low C = low E) (k : low U = low V) (a : uncovered C i) (b : uncovered U j)
    (x : ¬ Equivalent (lift C i) (lift E i)) (y : ¬ Equivalent (lift U j) (lift V j))
    (s : Equivalent (lift C i) (lift U j)) :
    Equivalent C U ∧ Equivalent E V := by
  have ne : E ≠ C := by rintro rfl; exact x (Equivalent.refl _)
  have nv : V ≠ U := by rintro rfl; exact y (Equivalent.refl _)
  have g := split c e h a ne
  have l := split u v k b nv
  obtain ⟨p,f,t,d⟩ := cross_flags g.1 l.1 x y s i j
  have m := meet_move f t
  rw [g.2,l.2] at m
  refine ⟨⟨p,recover c a u b f m d⟩,p,?_⟩
  rw [closure_eq h,closure_eq k] at m
  exact recover e (gap_low a h) v (gap_low b k) t m d

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
