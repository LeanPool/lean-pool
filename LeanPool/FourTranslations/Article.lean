/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Classification
public import LeanPool.FourTranslations.Hull
public import LeanPool.FourTranslations.Area

/-! # A second statement in the language of the article

The definitions before the equivalence proof only use the complex plane,
convex hull, Lebesgue measure, closed triangles and ordinary set operations.
In particular the side count, area, coverage of boundary points, and the
number of different vectors are all explicit.
-/

@[expose] public section

namespace FourTranslations.Article
open MeasureTheory Set
open scoped ComplexConjugate Real
noncomputable section

/-- The convex hull of equally spaced vertices with center `o` and complex radius `r`. -/
def polygon (n : ℕ) (o r : ℂ) : Set ℂ :=
  convexHull ℝ (Set.range fun i : Fin n =>
    o + r * Complex.exp (↑(2 / (n : ℝ) * π) * Complex.I) ^ (i : ℕ))

/-- A nonempty finite union of counterclockwise, nondegenerate closed triangles. -/
def piece (U : Set ℂ) :=
  ∃ l : List (ℂ × ℂ × ℂ), l ≠ [] ∧
    (∀ p ∈ l, 0 < (conj (p.2.1 - p.1) * (p.2.2 - p.1)).im) ∧
    U = ⋃ p ∈ {p | p ∈ l}, convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)

/-- A labeled cover in which distinct pieces have disjoint interiors. -/
def tiles {q : ℕ} (U : Fin q → Set ℂ) (P : Set ℂ) :=
  (⋃ i, U i) = P ∧ Pairwise (fun i j => Disjoint (interior (U i)) (interior (U j)))

/-- An equal-area dissection with at most `k` distinct translations and independent placements. -/
def possible (m n : ℕ) (A : ℝ) (k : ℕ) :=
  ∃ (o r p s : ℂ) (q : ℕ) (t : Fin q → ℂ) (U : Fin q → Set ℂ),
    r ≠ 0 ∧ s ≠ 0 ∧ volume.real (polygon m o r) = A ∧ volume.real (polygon n p s) = A ∧
    0 < q ∧ q ≤ k ∧ Function.Injective t ∧ (∀ i, piece (U i)) ∧
    tiles U (polygon m o r) ∧
    tiles (fun i => (fun z => z + t i) '' U i) (polygon n p s)

variable {m n q k : ℕ} {o r : ℂ} {P : Set ℂ} {A : ℝ}

theorem polygon_eq (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    polygon n o r = regular n o r := by
  rw [regular_eq_convexHull hn hr, polygon]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  rintro ⟨i, h, rfl⟩
  exact ⟨⟨i, h⟩, rfl⟩

theorem polygon_area (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    volume.real (polygon n o r) = area n r := by
  rw [measureReal_def, polygon_eq hn hr, regular_volume hn hr, ENNReal.toReal_ofReal]
  have h := radial_pos hn hr 0
  rw [radial_zero] at h
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) h.le) (by norm_num)

theorem piece_iff : piece P ↔ Polygonal P := by
  constructor
  · rintro ⟨l, h, v, rfl⟩
    let f (p : {p // p ∈ l}) : Face := ⟨p.val.1, p.val.2.1, p.val.2.2, v _ p.property⟩
    refine ⟨l.attach.map f, by simp [h], ?_⟩
    ext z
    constructor
    · intro e
      obtain ⟨p, g⟩ := mem_iUnion.mp e
      obtain ⟨hp, b⟩ := mem_iUnion.mp g
      let a : {p // p ∈ l} := ⟨p, hp⟩
      refine ⟨f a, List.mem_map.mpr ⟨a, List.mem_attach _ _, rfl⟩, ?_⟩
      rw [Face.closed, triangle_eq_convexHull (f a).pos]; exact b
    rintro ⟨a, ha, b⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    rw [Face.closed, triangle_eq_convexHull (f p).pos] at b
    exact mem_iUnion.mpr ⟨p.val, mem_iUnion.mpr ⟨p.property, b⟩⟩
  rintro ⟨l, h, rfl⟩
  let g := fun f : Face => (f.a, f.b, f.c)
  refine ⟨l.map g, by simp [h], ?_, ?_⟩
  · intro p hp
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
    exact f.pos
  ext x
  constructor
  · rintro ⟨f, hf, v⟩
    rw [Face.closed, triangle_eq_convexHull f.pos] at v
    exact mem_iUnion.mpr ⟨g f, mem_iUnion.mpr ⟨List.mem_map.mpr ⟨f, hf, rfl⟩, v⟩⟩
  intro e
  obtain ⟨p, k⟩ := mem_iUnion.mp e
  obtain ⟨hp, b⟩ := mem_iUnion.mp k
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
  refine ⟨f, hf, ?_⟩
  rwa [Face.closed, triangle_eq_convexHull f.pos]

theorem tiles_iff {U : Fin q → Set ℂ} : tiles U P ↔ Tiles P U := by
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨fun _ => mem_iUnion, fun _ _ _ p s => Classical.byContradiction
      fun ne => Set.disjoint_left.mp (h ne) p s⟩
  intro h
  exact ⟨Set.ext fun x => mem_iUnion.trans (h.covers x).symm, fun i j ne =>
    Set.disjoint_left.mpr fun _ a b => ne (h.separate i j _ a b)⟩

theorem shifted (v : ℂ) (U : Set ℂ) : (fun z => z + v) '' U = shift v U := by
  ext z
  exact ⟨fun ⟨x, hx, e⟩ => show z - v ∈ U by rw [← e, add_sub_cancel_right]; exact hx,
    fun e => ⟨z - v, e, sub_add_cancel _ _⟩⟩

private theorem reindex {ι : Type} {U : ι → Set ℂ} (e : Fin q ≃ ι) (t : Tiles P U) :
    Tiles P (fun i => U (e i)) := by
  constructor
  · intro x
    rw [t.covers]
    exact e.surjective.exists
  exact fun i j x a b => e.injective (t.separate _ _ x a b)

/-- Exact agreement, for every translation budget. -/
theorem possible_iff (hm : 3 ≤ m) (hn : 3 ≤ n) :
    possible m n A k ↔ Admits m n A k := by
  constructor
  · rintro ⟨a, b, c, d, q, t, U, hb, hd, x, y, hq, le, inj, p, r, s⟩
    rw [polygon_area hm hb] at x
    rw [polygon_area hn hd] at y
    rw [polygon_eq hm hb, tiles_iff] at r
    simp only [polygon_eq hn hd, shifted, tiles_iff] at s
    exact ⟨a, b, c, d, hb, hd, x, y, Fin q, inferInstance, t, U, ⟨⟨0, hq⟩⟩, by simpa using le, inj,
      fun i => piece_iff.mp (p i), r, s⟩
  rintro ⟨a, b, c, d, hb, hd, x, y, ι, I, t, U, ne, le, inj, p, r, s⟩
  let e := (Fintype.equivFin ι).symm
  refine ⟨a, b, c, d, Fintype.card ι, t ∘ e, U ∘ e, hb, hd, ?_, ?_, Fintype.card_pos, le,
    inj.comp e.injective, fun i => piece_iff.mpr (p (e i)), ?_, ?_⟩
  · rwa [polygon_area hm hb]
  · rwa [polygon_area hn hd]
  · rw [polygon_eq hm hb, tiles_iff]; exact reindex e r
  simp only [polygon_eq hn hd, shifted, tiles_iff]
  exact reindex e s

/-- Main theorem, with a variable upper bound on the number of vectors. -/
theorem classification (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (ha : 0 < A) (hk : k ≤ 4) :
    possible m n A k ↔ ((m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4)) ∧ k = 4 :=
  (possible_iff hm hn).trans (FourTranslations.classification hm hn ne ha hk)

/-- Exact minimum in either order, without an upper bound on the competing budget. -/
theorem minimum (ha : 0 < A) (pair : (m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4)) :
    IsLeast {k : ℕ | possible m n A k} 4 := by
  obtain ⟨hm, hn, ne⟩ : 3 ≤ m ∧ 3 ≤ n ∧ m ≠ n := by
    rcases pair with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> decide
  refine ⟨(classification hm hn ne ha le_rfl).mpr ⟨pair, rfl⟩, ?_⟩
  exact fun _ h => at_least_four hm hn ne ((possible_iff hm hn).mp h)

end
end FourTranslations.Article
