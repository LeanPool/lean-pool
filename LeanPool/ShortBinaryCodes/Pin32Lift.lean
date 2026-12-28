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

public import LeanPool.ShortBinaryCodes.Pin32LiftAut

/-! Exhaustion of codes having an uncovered position by the two families
of marked generator matrices.  Repeated and zero columns remain allowed. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Sharp32 Sharp32.Orbit32 Sep32
noncomputable section

open scoped Classical in
theorem far_transport {C E : Space 32} (e : Equivalent C E)
    (h : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) :
    ∀ x : E, x ≠ 0 → 12 ≤ wt x.val := by
  obtain ⟨p,hp⟩ := e.symm
  intro x hx
  let y : C := ⟨pull p x.val,(hp _).mp x.property⟩
  have hy : y ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    apply (pull p).injective
    change pull p x.val = pull p 0
    rw [map_zero]
    exact congrArg (fun z : C => z.val) he
  have eq : wt y.val = wt x.val := pull_weight p x.val
  exact (h y hy).trans_eq eq

open scoped Classical in
theorem marked_of_aligned {C : Space 32} (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    {r : Rows} {i : Fin 32} (e : aligned (C.map (clear i)) (shifted r 0) i 0) :
    ∃ c : Point, aligned C (marked r c) i 0 := by
  obtain ⟨E,t,h⟩ := align_map e
  obtain ⟨f,eq⟩ := extended_exists E _ (far_transport t.equivalent hd) h
  exact ⟨bits r f,by rw [← extended_bits,eq]; exact t⟩

theorem parity_of_aligned {C E : Space 32} {i j : Fin 32}
    (e : aligned C E i j) (h : parityAt E j) : parityAt C i := by
  obtain ⟨p,a,b⟩ := e
  rw [← a]
  exact parity_pull h b

open scoped Classical in
theorem marked_exhaustion (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank B C = 10) (i : Fin 32) :
    uncovered C i ↔
      (∃ c : Point, aligned C (marked rows3 c) i 0) ∨
      (∃ c : Point, aligned C (marked rows5 c) i 0) := by
  constructor
  · intro h
    rcases classify C hd hk i h with a|b
    · exact .inl (marked_of_aligned hd a)
    · exact .inr (marked_of_aligned hd b)
  · rintro (⟨c,a⟩|⟨c,a⟩)
    · obtain ⟨h,k⟩ := shifted_spec rows3 good3 0
      exact uncovered_of_parity (parity_of_aligned a (marked_parity _ h k zero3 c))
    · obtain ⟨h,k⟩ := shifted_spec rows5 good5 0
      exact uncovered_of_parity (parity_of_aligned a (marked_parity _ h k zero5 c))

theorem marked_separate (a b : Point) : ¬ Equivalent (marked rows3 a) (marked rows5 b) := by
  obtain ⟨h3,k3⟩ := shifted_spec rows3 good3 0
  obtain ⟨h5,k5⟩ := shifted_spec rows5 good5 0
  rw [← extended_form rows3 k3,← extended_form rows5 k5]
  exact fun e => separate (extended_descends h3 zero3 h5 zero5 e).equivalent

open scoped Classical in
theorem marked_zero_iff (r : Rows) (hk : Module.finrank B (shifted r 0) = 10) (c : Point) :
    (∀ w ∈ marked r c, w 0 = 0) ↔ c = 0 := by
  rw [← extended_form r hk]
  constructor
  · intro h
    funext i
    have a := h _ (attach_mem _ (form r hk c) (gen r i))
    rw [attach_zero,form_gen] at a
    exact a
  · rintro rfl
    have eq : form r hk 0 = 0 := bits_injective r (by rw [bits_form]; rfl)
    rintro _ ⟨x,rfl⟩
    rw [attach_zero,eq]
    rfl

open scoped Classical in
theorem marked_repeat_iff (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (c : Point) {j : Fin 32} (hj : j ≠ 0) :
    (∀ w ∈ marked r c, w 0 = w j) ↔ c = column r j := by
  rw [← extended_form r hk]
  constructor
  · intro h
    have e : form r hk c = coordinate (shifted r 0) j := by
      apply LinearMap.ext
      intro x
      have t := h _ (attach_mem _ (form r hk c) x)
      rw [attach_zero,attach_other _ _ hj] at t
      exact t
    rw [← bits_form r hk c,e,bits_coordinate]
  · rintro rfl
    have e : form r hk (column r j) = coordinate (shifted r 0) j := by
      rw [← bits_coordinate,form_bits]
    rintro _ ⟨x,rfl⟩
    rw [attach_zero,attach_other _ _ hj,e]
    rfl

open scoped Classical in
theorem marked_uncovered_iff (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (c : Point) (j : Fin 32) :
    uncovered (marked r c) j ↔ j = 0 ∨ c = column r j := by
  have h := marked_over r hw hk hz c
  have a := uncovered_of_parity (marked_parity r hw hk hz c)
  by_cases b : j = 0
  · subst j
    exact iff_of_true a (.inl rfl)
  rw [or_iff_right b,uncovered_iff_same _ h.1 h.2.1 a,← marked_repeat_iff r hk c b]
  exact ⟨fun t w hu => (t w hu).symm,fun t w hu => (t w hu).symm⟩

open scoped Classical in
theorem marked_projective_iff (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (c : Point) :
    Projective (marked r c) ↔ c ≠ 0 ∧ ∀ j : Fin 32, j ≠ 0 → c ≠ column r j := by
  have h := marked_over r hw hk hz c
  have a := uncovered_of_parity (marked_parity r hw hk hz c)
  constructor
  · intro hp
    constructor
    · intro e
      obtain ⟨x,hx⟩ := hp.1 0
      exact hx ((marked_zero_iff r hk c).mpr e x.val x.property)
    · intro j hj e
      obtain ⟨x,hx⟩ := hp.2 0 j hj.symm
      exact hx ((marked_repeat_iff r hk c hj).mpr e x.val x.property)
  · rintro ⟨nz,ne⟩
    constructor
    · intro j
      by_cases e : j = 0
      · subst j
        by_contra! all
        exact nz ((marked_zero_iff r hk c).mp (fun w hw => all ⟨w,hw⟩))
      · exact nonzero_off _ h.1 h.2.1 a e
    · intro i j neq
      by_contra! all
      by_cases u : i = 0
      · subst i
        exact ne j neq.symm ((marked_repeat_iff r hk c neq.symm).mp
          (fun w hw => all ⟨w,hw⟩))
      by_cases v : j = 0
      · subst j
        exact ne i neq ((marked_repeat_iff r hk c neq).mp
          (fun w hw => (all ⟨w,hw⟩).symm))
      exact neq (distinct_off _ h.1 h.2.1 a u v (fun w hw => all ⟨w,hw⟩))

open scoped Classical in
theorem marked_parity_count (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (c : Point) :
    Nat.card {i : Fin 32 // parityAt (marked r c) i} =
      if ∃ j : Fin 32, j ≠ 0 ∧ c = column r j then 2 else 1 := by
  have h := marked_over r hw hk hz c
  have e : (∃ j : Fin 32, j ≠ 0 ∧ parityAt (marked r c) j) ↔
      ∃ j : Fin 32, j ≠ 0 ∧ c = column r j := by
    constructor
    · rintro ⟨j,ne,t⟩
      have a := (marked_uncovered_iff r hw hk hz c j).mp (uncovered_of_parity t)
      exact ⟨j,ne,a.resolve_left ne⟩
    · rintro ⟨j,ne,t⟩
      exact ⟨j,ne,(uncovered_iff _ h.1 h.2.1 j).mp
        ((marked_uncovered_iff r hw hk hz c j).mpr (.inr t))⟩
  rw [parity_count _ h.1 h.2.1 (marked_parity r hw hk hz c)]
  simp only [e]

open scoped Classical in
/-- In the repeated case the stabilizer of the column counts precisely
half of the coordinate permutations preserving the resulting code. -/
theorem marked_aut_count (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (c : Point) :
    Nat.card (isometries (marked r c)) =
      Nat.card {p : isometries (shifted r 0) // c = columnAction r hk p.val p.property c} *
      (if ∃ j : Fin 32, j ≠ 0 ∧ c = column r j then 2 else 1) := by
  rw [marked_fixed_count r hw hk hz,marked_parity_count r hw hk hz]

end
end LeanPool.ShortBinaryCodes.General.Pin32
