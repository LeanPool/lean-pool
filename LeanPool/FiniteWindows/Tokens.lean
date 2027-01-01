/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Borders
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# One descriptor for a fixed family of tables

A table contributes one of two flags or a pair of labels and two bits.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u v w

variable {α : Type u} {M : Type v} {J : Type w}

/-- Two flags and the codes for isolated shifts, as alternatives. -/
abbrev Mark (M : Type v) := Bool ⊕ (M × M × Bool × Bool)

/-- A mark describes whether the interior has zero, several or one matching offset. -/
def classified (W : M → Int → α) (Q : Int) (r : Record M) : Mark M → Prop
  | .inl false => ∀ d, ¬middle W Q r d
  | .inl true => twoHits Q (r.1 - 1) (X W Q r) (Y W Q r)
  | .inr c => ∃ d, (∀ j, middle W Q r j ↔ j = d) ∧ codes W Q d c

theorem classify {W : M → Int → α} {Q : Int} (pos : 0 < Q)
    {r : Record M} (big : 6 ≤ r.1) : ∃ c, classified W Q r c := by
  by_cases h : ∃ j, middle W Q r j
  · by_cases dbl : twoHits Q (r.1 - 1) (X W Q r) (Y W Q r)
    · exact ⟨.inl true, dbl⟩
    obtain ⟨d, hd⟩ := h
    have one (j : Int) : middle W Q r j ↔ j = d := by
      refine ⟨fun ok => ?_, fun eq => eq.symm ▸ hd⟩
      have l : ¬j < d := fun t => dbl ⟨j, d, ok, hd, t⟩
      have u : ¬d < j := fun t => dbl ⟨d, j, hd, ok, t⟩
      omega
    obtain ⟨c, hc⟩ := code_of (located pos big one)
    exact ⟨.inr c, d, one, hc⟩
  · exact ⟨.inl false, fun j v => h ⟨j, v⟩⟩

theorem follow {W : M → Int → α} {Q d : Int} {a b : Record M} {c : Mark M}
    (h : classified W Q a c) (g : classified W Q b c)
    (ok : middle W Q a d) :
    middle W Q b d ∨ twoHits Q (b.1 - 1) (X W Q b) (Y W Q b) := by
  rcases c with (_ | _)|k
  · exact (h d ok).elim
  · exact Or.inr g
  · obtain ⟨v, f, hv⟩ := h
    obtain ⟨w, p, hw⟩ := g
    exact Or.inl ((p d).mpr (((f d).mp ok).trans (code_inj hv hw)))

/-- Short records save labels directly. Long records save boundaries and table marks. -/
abbrev Descriptor (M : Type v) (J : Type w) :=
  (Fin 6 × (Fin 7 → M) × (Fin 7 → M)) ⊕
    (((Fin 7 → M) × (Fin 7 → M) × (Fin 7 → M) × (Fin 7 → M)) × (J → Mark M))

/-- The data in the descriptor are realized by this record across the given tables. -/
def keyed (W : J → M → Int → α) (Q : J → Int) (r : Record M) : Descriptor M J → Prop
  | .inl k => r.1 = k.1.val ∧ blockOf r.2.1 0 = k.2.1 ∧ blockOf r.2.2 0 = k.2.2
  | .inr k => 6 ≤ r.1 ∧ boundary r = k.1 ∧ ∀ j, classified (W j) (Q j) r (k.2 j)

theorem exists_key (W : J → M → Int → α) (Q : J → Int) (pos : ∀ j, 0 < Q j)
    (r : Record M) : ∃ k, keyed W Q r k := by
  by_cases small : r.1 < 6
  · exact ⟨.inl (⟨r.1, small⟩, blockOf r.2.1 0, blockOf r.2.2 0), rfl, rfl, rfl⟩
  have big : 6 ≤ r.1 := by omega
  choose g hg using fun j => classify (W := W j) (pos j) big
  exact ⟨.inr (boundary r, g), big, rfl, hg⟩

theorem transfer {W : J → M → Int → α} {Q : J → Int} (pos : ∀ j, 0 < Q j)
    {a b : Record M} {k : Descriptor M J} (u : keyed W Q a k) (v : keyed W Q b k)
    (j : J) (x y z : Int) (xl : 0 ≤ x) (xu : x < Q j) (yl : 0 ≤ y) (yu : y < Q j)
    (zl : 0 ≤ z) (zu : z < Q j) (ok : answer (W j) (Q j) a x y z) :
    answer (W j) (Q j) b x y z := by
  rcases k with s | l
  · obtain ⟨len, lt, rt⟩ := u
    obtain ⟨len', lt', rt'⟩ := v
    exact short_pass (pos j) (by rw [len]; exact s.1.isLt) (len.trans len'.symm)
      (lt.trans lt'.symm) (rt.trans rt'.symm) xl xu yl yu zu ok
  · obtain ⟨al, ha, g⟩ := u
    obtain ⟨bl, hb, h⟩ := v
    exact pass_over (pos j) al bl (ha.trans hb.symm) xl xu yl yu zl zu ok
      (follow (g j) (h j) (middle_of (pos j) al xl xu yl yu zl ok))

end DiscreteTheory.Rows
