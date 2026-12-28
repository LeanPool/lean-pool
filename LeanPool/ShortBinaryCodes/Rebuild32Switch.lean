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

public import LeanPool.ShortBinaryCodes.Rebuild32Fibre
public import LeanPool.ShortBinaryCodes.Mark32Incident

/-! The switches of coordinates that cannot be seen on the minimum layer
are explained exactly by dual words of weight two or three. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}

open scoped Classical in
theorem equal_on_closed {j k : Fin 32}
    (eq : ∀ w ∈ EvenPart C, w j = w k) : ∀ w ∈ closure C, w j = w k := by
  intro w hw
  obtain ⟨x,r,rfl⟩ := (mem_extension_iff _ _).mp hw
  change x.val j + r * 1 = x.val k + r * 1
  rw [eq _ x.property]

open scoped Classical in
theorem triple_of_pair (c : Family C) (a : uncovered C i) {j k : Fin 32}
    (ne : j ≠ k) (s : ∀ w ∈ closure C, w j = w k) (nr : ¬ Repeated C) :
    Bisect32.Triple C := by
  have q : ∀ w ∈ C, w i = 0 → w j = w k :=
    fun w h z => s w ((in_closure c a z).mpr h)
  obtain ⟨x,hx,neq⟩ : ∃ x ∈ C, x j ≠ x k := by
    by_contra! r
    exact nr ⟨j,k,ne,r⟩
  have xi : x i = 1 := (Class32.bit _).resolve_left (fun z => neq (q x hx z))
  have f : ∀ w ∈ C, w i = w j + w k := by
    intro w h
    rcases Class32.bit (w i) with u|u
    · rw [u,q w h u]
      exact (by decide : ∀ b : B, 0 = b + b) _
    have t := q (w+x) (C.add_mem h hx) (by rw [Pi.add_apply,u,xi];decide)
    rw [u]
    exact (by decide +kernel : ∀ b d e g : B, e ≠ g → b + e = d + g → 1 = b + d)
      _ _ _ _ neq t
  have nz : ¬ ZeroCol C := by
    intro z
    apply neq
    exact s x (le_extension _ (by rw [EvenPart,span_low_zero C c z]; exact hx))
  have distinct : ∀ u v : Fin 32, (∀ w ∈ C, w i = w u + w v) → i ≠ u := by
    rintro u v e rfl
    apply nz
    refine ⟨v,fun w hw => ?_⟩
    exact (by decide : ∀ b d : B, b = b + d → d = 0) _ _ (e w hw)
  exact ⟨i,j,k,distinct _ _ f,distinct k j (by intro w hw;rw [add_comm];exact f w hw),ne,f⟩

theorem repeated_closed (c : Family C) :
    Repeated (closure C) ↔ Repeated C ∨ Bisect32.Triple C := by
  obtain ⟨i,a⟩ := c.2.2
  constructor
  · rintro ⟨j,k,d,s⟩
    exact or_iff_not_imp_left.mpr (triple_of_pair c a d s)
  rintro (⟨j,k,d,f⟩|ht)
  · exact ⟨j,k,d,equal_on_closed (fun w h => f w ((span_low_at C c i a w).mp h).1)⟩
  obtain ⟨p,hp,_⟩ := (pair_test c a).mp ht
  refine ⟨p.1,p.2,hp.1.ne,equal_on_closed ?_⟩
  intro w hw
  obtain ⟨h,r⟩ := (span_low_at C c i a w).mp hw
  exact (by decide : ∀ b d : B, 0 = b + d → b = d) _ _
    (r.symm.trans (hp.2.2.2 w h))

open scoped Classical in
theorem switched (c : Family C) (a : uncovered C i) (r : Repeated (closure C)) :
    ∃ E : Space 32, Family E ∧ low C = low E ∧ E ≠ C := by
  obtain ⟨j,k,ne,s⟩ := r
  let p : P := Equiv.swap j k
  have adj := any_swap (opt c a) ne
  have l : closure C ≤ acted (lift C i) p := by
    intro w hw
    have fixed : pull p w = w := by
      ext t
      change w (Equiv.swap j k t) = w t
      by_cases uj : t = j
      · rw [uj,Equiv.swap_apply_left,s w hw]
      by_cases uk : t = k
      · rw [uk,Equiv.swap_apply_right,s w hw]
      rw [Equiv.swap_apply_of_ne_of_ne uj uk]
    exact ⟨w,closure_le c a hw,fixed⟩
  obtain ⟨E,e,h,t⟩ := realize c a adj.2.1 l
  exact ⟨E,e,h,by rintro rfl;exact adj.2.2.1 t.symm⟩

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
