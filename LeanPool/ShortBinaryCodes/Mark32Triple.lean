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

public import LeanPool.ShortBinaryCodes.Mark32Table

/-! Dual triples of marked codes. The uncovered position is forced to
lie on each triple, and the other two positions are determined. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open scoped Classical in
/-- Three distinct coordinate functionals sum to zero. -/
def Triple (C : Space 32) : Prop :=
  ∃ a b c : Fin 32, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w ∈ C, w a = w b + w c

open scoped Classical in
/-- A pair in increasing order, avoiding the marked position, sums to its functional. -/
def PairAt (C : Space 32) (i : Fin 32) (p : Pair) :=
  p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i ∧ ∀ w ∈ C, w i = w p.1 + w p.2

variable {C E : Space 32} {i : Fin 32}

open scoped Classical in
private theorem distinct_sums (P : PairSumsDistinct C) {a b c d : Fin 32}
    (ab : a < b) (cd : c ≠ d) (eq : ∀ x : C, x.val a + x.val b = x.val c + x.val d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases lt_or_gt_of_ne cd with e|e
  · exact .inl (P a b c d ab e eq)
  · exact .inr (P a b d c ab e (fun x => (eq x).trans (add_comm _ _)))

open scoped Classical in
theorem must_meet (h : Family C) (hi : uncovered C i) {a b c : Fin 32}
    (bc : b ≠ c) (u : ∀ w ∈ C, w a = w b + w c) :
    a = i ∨ b = i ∨ c = i := by
  by_contra! hn
  let D := C.map (clear i)
  have sep : PairSumsDistinct D :=
    (length32_pair_criterion D (allowed_clear C h.1 h.2.1 i hi)).mp
      ((rank_clear C h.1 i).trans h.2.1)
  have eq (x : D) : x.val b + x.val c = x.val a + x.val i := by
    obtain ⟨w,hw,e⟩ := x.property
    rw [← e,clear_self,clear_other hn.1,clear_other hn.2.1,clear_other hn.2.2,u w hw,add_zero]
  rcases lt_or_gt_of_ne bc with l|l
  · rcases distinct_sums sep l hn.1 eq with s|s
    · exact hn.2.2 s.2
    · exact hn.2.1 s.1
  · rcases distinct_sums sep l hn.1 (fun x => (add_comm _ _).trans (eq x)) with s|s
    · exact hn.2.1 s.2
    · exact hn.2.2 s.1

open scoped Classical in
private theorem make_pair {a b : Fin 32} (ab : a ≠ b) (ai : a ≠ i) (bi : b ≠ i)
    (u : ∀ w ∈ C, w i = w a + w b) : ∃ p, PairAt C i p := by
  rcases lt_or_gt_of_ne ab with r|r
  · exact ⟨(a,b),r,ai,bi,u⟩
  · exact ⟨(b,a),r,bi,ai,fun w hw => (u w hw).trans (add_comm _ _)⟩

theorem pair_unique_at (h : Family C) (hi : uncovered C i) (p q : Pair)
    (hp : PairAt C i p) (hq : PairAt C i q) : p = q := by
  let D := C.map (clear i)
  have sep : PairSumsDistinct D :=
    (length32_pair_criterion D (allowed_clear C h.1 h.2.1 i hi)).mp
      ((rank_clear C h.1 i).trans h.2.1)
  have eq (x : D) : x.val p.1 + x.val p.2 = x.val q.1 + x.val q.2 := by
    obtain ⟨w,hw,e⟩ := x.property
    rw [← e,clear_other hp.2.1,clear_other hp.2.2.1,clear_other hq.2.1,
      clear_other hq.2.2.1,← hp.2.2.2 w hw,← hq.2.2.2 w hw]
  have z := sep _ _ _ _ hp.1 hq.1 eq
  exact Prod.ext z.1 z.2

theorem pair_test (h : Family C) (hi : uncovered C i) :
    Triple C ↔ ∃! p, PairAt C i p := by
  have bit : ∀ x y z : B, x = y + z → y = x + z := by decide +kernel
  constructor
  · rintro ⟨a,b,c,ab,ac,bc,e⟩
    have m : ∃ p, PairAt C i p := by
      rcases must_meet h hi bc e with rfl|rfl|rfl
      · exact make_pair bc ab.symm ac.symm e
      · exact make_pair ac ab bc.symm (fun w hw => bit _ _ _ (e w hw))
      · exact make_pair ab ac bc (fun w hw => bit _ _ _ ((e w hw).trans (add_comm _ _)))
    obtain ⟨p,hp⟩ := m
    exact ⟨p,hp,fun q hq => pair_unique_at h hi q p hq hp⟩
  · rintro ⟨p,u,_⟩
    exact ⟨i,p.1,p.2,u.2.1.symm,u.2.2.1.symm,u.1.ne,u.2.2.2⟩

theorem triple_pull (g : Equivalent C E) (u : Triple E) : Triple C := by
  obtain ⟨p,hp⟩ := g
  obtain ⟨a,b,c,ab,ac,bc,f⟩ := u
  exact ⟨p a,p b,p c,p.injective.ne ab,p.injective.ne ac,p.injective.ne bc,
    fun w hw => f _ ((hp w).mp hw)⟩

end
end LeanPool.ShortBinaryCodes.General.Bisect32
