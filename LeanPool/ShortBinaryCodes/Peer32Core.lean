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

public import LeanPool.ShortBinaryCodes.Peer32CoreBits
public import LeanPool.ShortBinaryCodes.Peer32CoreTrans

/-! Recovering the affine function space and its full stabilizer from either parent. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32
noncomputable section

open scoped Classical in
private theorem flat_three {w : W} (hw : w ∈ flat) (x y z : I) :
    w ((x ^^^ y) ^^^ z) = w x + w y + w z := by
  rw [hw _ _,hw _ _,add_right_comm (w x + w y),add_assoc,Class32.cancel,add_zero]

open scoped Classical in
private theorem compose {w : W} {p : P} (hp : p ∈ affine) (hw : w ∈ flat) :
    (fun i => w (p i)) ∈ flat := by
  intro x y
  change w (p (x ^^^ y)) = _
  rw [hp x y,flat_three hw]

open scoped Classical in
theorem flat_perm (p : P) :
    (∀ w : W, w ∈ flat ↔ (fun i => w (p i)) ∈ flat) ↔ p ∈ affine := by
  constructor
  · intro h x y
    apply CodeFrame.separates
    intro w hw
    rw [flat_three hw]
    exact (h w).mp hw x y
  · intro hp w
    refine ⟨compose hp,fun hw => ?_⟩
    have h : (fun i => w (p (p.symm i))) ∈ flat := compose (affine.inv_mem hp) hw
    simpa only [Equiv.apply_symm_apply] using h

theorem core_subset_flat {D E : Space 32} (h : D = D3 ∨ D = D5)
    (g : isometries D ≤ isometries E) : Core E ⊆ flat := by
  intro w hw x y
  have hs := (Slides.involutions h (Slides.slide y)).mpr ⟨y,rfl⟩
  have v := hw.2 _ (g hs.1) hs.2
  have hz : Slides.slide y 0 = y := (by decide +kernel : ∀ i : I, Slides.slide i 0 = i) y
  rcases v with u|u
  · have u0 : w (Slides.slide y 0) = w 0 := congrFun u 0
    rw [hz] at u0
    rw [u0,add_assoc,Class32.cancel,add_zero]
    exact congrFun u x
  · have u0 : w (Slides.slide y 0) = w 0 + 1 := congrFun u 0
    rw [hz] at u0
    rw [u0,add_assoc,add_right_comm (w 0),Class32.cancel,zero_add]
    exact congrFun u x

theorem core_base {D : Space 32} (h : D = D3 ∨ D = D5) : Core D = flat := by
  ext w
  constructor
  · exact fun hw => core_subset_flat h le_rfl hw
  · intro hw
    refine ⟨CodeFrame.contained h w hw,?_⟩
    intro p hp h2
    obtain ⟨a,rfl⟩ := (Slides.involutions h p).mp ⟨hp,h2⟩
    rcases Class32.bit (w a + w 0) with e|e
    · left
      funext i
      change w (i ^^^ a) = w i
      rw [hw _ _,add_assoc,e,add_zero]
    · right
      funext i
      change w (i ^^^ a) = w i + 1
      rw [hw _ _,add_assoc,e]

open scoped Classical in
theorem core_chart {D : Space 32} (h : Optimal D) :
    ∃ p : P, ∀ w : W, w ∈ Core D ↔ (fun i => w (p i)) ∈ flat := by
  rcases h.cases with ⟨p,hp⟩|⟨p,hp⟩
  · exact ⟨p,fun w => (core_move (D := D) (E := D3) (p := p) hp w).trans
      (by rw [core_base (D := D3) (.inl rfl)])⟩
  · exact ⟨p,fun w => (core_move (D := D) (E := D5) (p := p) hp w).trans
      (by rw [core_base (D := D5) (.inr rfl)])⟩

open scoped Classical in
theorem core_size {D : Space 32} (h : Optimal D) : Nat.card (Core D) = 64 := by
  obtain ⟨p,hp⟩ := core_chart h
  rw [← flat_size]
  exact Nat.card_congr (Equiv.subtypeEquiv (pull p).toEquiv hp)

open scoped Classical in
private theorem balanced {w : W} (hw : w ∈ flat) (hz : w ≠ 0) (ho : w ≠ ones) :
    wt w = 16 := by
  have ex : ∃ i, w i + w 0 = 1 := by
    by_contra falseAll
    have const (i : I) : w i = w 0 := by
      suffices w i + w 0 = w 0 + w 0 from add_right_cancel this
      rw [Class32.cancel]
      exact (Class32.bit (w i + w 0)).resolve_right (fun e => falseAll ⟨i,e⟩)
    rcases Class32.bit (w 0) with e|e
    · exact hz (funext fun i => (const i).trans e)
    · exact ho (funext fun i => (const i).trans e)
  obtain ⟨a,ha⟩ := ex
  have eq : pull (Slides.slide a) w = w + ones := by
    funext i
    change w (i ^^^ a) = w i + 1
    rw [hw i a,add_assoc,ha]
  have same := pull_weight (Slides.slide a) w
  rw [eq] at same
  have := wt_flip w
  omega

open scoped Classical in
theorem core_weight {D : Space 32} (h : Optimal D) {w : W} (hw : w ∈ Core D)
    (hz : w ≠ 0) (ho : w ≠ ones) : wt w = 16 := by
  obtain ⟨p,hp⟩ := core_chart h
  rw [← pull_weight p]
  exact balanced ((hp w).mp hw) ((pull p).injective.ne hz) ((pull p).injective.ne ho)

end
end LeanPool.ShortBinaryCodes.General.Peer32
