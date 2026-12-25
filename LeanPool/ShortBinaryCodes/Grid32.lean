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

public import LeanPool.ShortBinaryCodes.Frame32
import Mathlib.Tactic.FinCases

/-! Parametrize the two even six-bit rows and lift their coordinate generators. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

open scoped Classical in
/-- The standard basis vector at one of five positions. -/
def unit (i : Fin 5) : Vec := fun k => if k = i then 1 else 0

theorem even_first (u : Vec) (i : Fin 5) : evenRow u i.castSucc = u i := by
  simp [evenRow]

open scoped Classical in
theorem even_last (u : Vec) : evenRow u 5 = ∑ i, u i := by
  simp [evenRow]

open scoped Classical in
theorem half_ext {x : Half} (hx : ∑ i, x i = 0) :
    x = evenRow (fun i : Fin 5 => x i.castSucc) := by
  funext i
  refine Fin.lastCases ?_ (fun j => (even_first (fun i : Fin 5 => x i.castSucc) j).symm) i
  rw [Fin.sum_univ_castSucc,sumzero] at hx
  exact hx.symm.trans (even_last _).symm

theorem even_zero : evenRow 0 = 0 := by
  funext i
  exact Fin.lastCases (by simpa using even_last 0) (fun j => even_first _ j) i

theorem even_add (u v : Vec) : evenRow (u+v) = evenRow u + evenRow v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change evenRow (u+v) 5 = evenRow u 5 + evenRow v 5
    simp only [even_last,Pi.add_apply,sum_add_distrib]
  · simp only [Pi.add_apply,even_first]

theorem dot_zero (y : Vec) : dot 0 y = 0 := by simp [dot]
theorem dot_unit (i : Fin 5) (y : Vec) : dot (unit i) y = y i := by simp [dot,unit]
theorem dot_add (u v y : Vec) : dot (u+v) y = dot u y + dot v y := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

variable {D : Space 32} {e : Frame}

/-- Read five entries of each head block and the last tail coordinate. -/
def headsMap (e : Frame) (w : Word) : Vec × Vec × Bit :=
  ((fun i => w (left e i.castSucc)), (fun i => w (right e i.castSucc)), w (back e 19))

theorem heads {x : D} (hb : Blocks D e) :
    x.val ∘ left e = evenRow (headsMap e x.val).1 ∧
    x.val ∘ right e = evenRow (headsMap e x.val).2.1 :=
  ⟨half_ext (hb.1 x), half_ext (hb.2.1 x)⟩

open scoped Classical in
theorem heads_bijective (hd : Good D) (hb : Blocks D e) :
    Function.Bijective (fun x : D => headsMap e x.val) := by
  let : Fintype D := Fintype.ofFinite D
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y heq
    have hl : ∀ i, x.val (left e i) = y.val (left e i) := by
      intro i
      exact congrFun ((heads (x:=x) hb).1.trans ((congrArg (fun t : Vec × Vec × Bit =>
        evenRow t.1) heq).trans (heads (x:=y) hb).1.symm)) i
    have hr : ∀ i, x.val (right e i) = y.val (right e i) := by
      intro i
      exact congrFun ((heads (x:=x) hb).2.trans ((congrArg (fun t : Vec × Vec × Bit =>
        evenRow t.2.1) heq).trans (heads (x:=y) hb).2.symm)) i
    let v : Tail := fun j => x.val (back e j) + y.val (back e j)
    have h : Row D e 0 0 v := ⟨x+y,fun i => (sumzero _ _).mpr (hl i),
      fun i => (sumzero _ _).mpr (hr i),fun _ => rfl⟩
    rcases residual hd hb.2.2 h with hz|hz
    · exact Subtype.ext (join_eq hl hr (fun j => (sumzero _ _).mp (congrFun hz j)))
    · have he : v 19 = 0 := (sumzero _ _).mpr (congrArg (fun t : Vec × Vec × Bit => t.2.2) heq)
      exact (zero_ne_one (α := Bit) (he.symm.trans (congrFun hz 19))).elim
  · rw [Module.card_eq_pow_finrank (K := Bit),hd.2.1]
    simp [Vec,Bit,ZMod.card]

theorem lift (hd : Good D) (hb : Blocks D e) (u v : Vec) :
    ∃ w : Tail, w 19 = 0 ∧ Row D e (evenRow u) (evenRow v) w := by
  obtain ⟨x,hx⟩ := (heads_bijective hd hb).2 (u,v,0)
  obtain ⟨hl,hr⟩ := heads (x:=x) hb
  change headsMap e x.val = _ at hx
  rw [hx] at hl hr
  exact ⟨x.val ∘ back e,congrArg (fun t : Vec × Vec × Bit => t.2.2) hx,
    x,congrFun hl,congrFun hr,fun _ => rfl⟩

/-- One group of five rows with a common distinguished coordinate. -/
def First (D : Space 32) (e : Frame) (p : Fin 20 → Vec) : Prop :=
  ∀ i, Row D e (evenRow (unit i)) 0 (fun j => p j i)
/--
Rows with zero first block and prescribed second block realize the five columns of the tail
data.
-/
def Second (D : Space 32) (e : Frame) (q : Fin 20 → Vec) : Prop :=
  ∀ i, Row D e 0 (evenRow (unit i)) (fun j => q j i)

theorem stars (hd : Good D) (hb : Blocks D e) :
    (∃ p, First D e p) ∧ (∃ q, Second D e q ∧ q 19 = 0) := by
  constructor
  · choose w _ hw using fun i => lift hd hb (unit i) 0
    exact ⟨fun j i => w i j,fun i => by simpa only [even_zero] using hw i⟩
  · choose w h hw using fun i => lift hd hb 0 (unit i)
    exact ⟨fun j i => w i j,fun i => by simpa only [even_zero] using hw i,funext h⟩

open scoped Classical in
theorem combine {α : Type} [Fintype α] (x y : α → Half) (w : α → Tail)
    (h : ∀ i, Row D e (x i) (y i) (w i)) (coeff : α → Bit) :
    Row D e (fun k => ∑ i, coeff i * x i k)
      (fun k => ∑ i, coeff i * y i k) (fun k => ∑ i, coeff i * w i k) := by
  choose a ha hb hc using h
  refine ⟨∑ i, coeff i • a i,?_,?_,?_⟩
  · intro k
    change coordinate D (left e k) _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    exact congrArg (coeff i * ·) (ha i k)
  · intro k
    change coordinate D (right e k) _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    exact congrArg (coeff i * ·) (hb i k)
  · intro k
    change coordinate D (back e k) _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    exact congrArg (coeff i * ·) (hc i k)

open scoped Classical in
theorem combine_half (u : Vec) :
    (fun k => ∑ i, u i * evenRow (unit i) k) = evenRow u := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · change (∑ i, u i * evenRow (unit i) 5) = evenRow u 5
    simp [even_last,unit]
  · simp [even_first,unit]

variable {p q : Fin 20 → Vec}

theorem First.row (hp : First D e p) (u : Vec) :
    Row D e (evenRow u) 0 (fun j => dot u (p j)) := by
  simpa only [combine_half,Pi.zero_apply,mul_zero,sum_const_zero,dot,Pi.zero_def] using
    combine (fun i => evenRow (unit i)) (fun _ => 0) (fun i j => p j i) hp u

theorem Second.row (hq : Second D e q) (u : Vec) :
    Row D e 0 (evenRow u) (fun j => dot u (q j)) := by
  simpa only [combine_half,Pi.zero_apply,mul_zero,sum_const_zero,dot,Pi.zero_def] using
    combine (fun _ => 0) (fun i => evenRow (unit i)) (fun i j => q j i) hq u

end
end LeanPool.ShortBinaryCodes.General.Class32
