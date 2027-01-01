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

public import LeanPool.ShortBinaryCodes.Rebuild32FlagsMove

/-! Transport of ordered adjacent parents of different types together
with one arbitrary coordinate, in the pullback convention. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32 Peer32
noncomputable section

variable {D E U V : Space 32}

private theorem ordered_flags (a : Adj D E) (b : Adj U V)
    (d : Equivalent D D3) (e : Equivalent E D5)
    (u : Equivalent U D3) (v : Equivalent V D5) (i j : Fin 32) :
    ∃ p : P, Carries D U p ∧ Carries E V p ∧ p j = i := by
  obtain ⟨p,hp,ep⟩ := shared_parent a d e
  obtain ⟨q,hq,eq⟩ := shared_parent b u v
  let t := Odd32.join (p i) (q j)
  have first := hp.symm.trans ((addPoint_parent D3 (.inl rfl) t).trans hq)
  have step : Carries D5 V (matchPerm * (addPoint t * q)) := by
    rw [← mul_assoc,match_add,mul_assoc]
    exact (addPoint_parent D5 (.inr rfl) (matchPerm t)).trans eq
  have second := ep.symm.trans step
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at second
  refine ⟨_,first,second,?_⟩
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,show addPoint t (q j) = p i from addPoint_hit _ _]
  exact p.symm_apply_apply i

/-- Two ordered cross-type edges with equivalent first parents have one
simultaneous equivalence taking any prescribed target label to its source. -/
theorem cross_flags (a : Adj D E) (b : Adj U V) (m : ¬ Equivalent D E)
    (n : ¬ Equivalent U V) (s : Equivalent D U) (i j : Fin 32) :
    ∃ p : P, Carries D U p ∧ Carries E V p ∧ p j = i := by
  rcases a.1.cases with d|d
  · have u := s.symm.trans d
    have e := a.2.1.cases.resolve_left (fun h => m (d.trans h.symm))
    have v := b.2.1.cases.resolve_left (fun h => n (u.trans h.symm))
    exact ordered_flags a b d e u v i j
  · have u := s.symm.trans d
    have e := a.2.1.cases.resolve_right (fun h => m (d.trans h.symm))
    have v := b.2.1.cases.resolve_right (fun h => n (u.trans h.symm))
    obtain ⟨p,f,g,c⟩ := ordered_flags a.flip b.flip e d v u i j
    exact ⟨p,g,f,c⟩

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
