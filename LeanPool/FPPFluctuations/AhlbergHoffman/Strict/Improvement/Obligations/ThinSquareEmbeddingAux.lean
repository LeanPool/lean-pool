/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Helper lemmas for `thin_square_embedding`

The rectangle `idx = (i, j)` is assigned the square of target sites with lower corner `4b (i + j, i
+ 2j)` and side `b`.
Inside the square, the sites of the group of `idx` are placed by an injection into `Fin b × Fin b`.
The statements
here are purely combinatorial.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.ThinSquareEmbeddingAux

/-- A finite set of at most `b ^ 2` sites injects into the `b`-by-`b` grid of offsets. -/
theorem exists_offset_injOn (b : ℕ) (s : Set (ℤ × ℤ)) (hs : s.Finite) (hcard : s.ncard ≤ b ^ 2) :
    ∃ g : ℤ × ℤ → ℕ × ℕ, Set.InjOn g s ∧ ∀ k ∈ s, (g k).1 < b ∧ (g k).2 < b := by
  classical
  have hle : Fintype.card hs.toFinset ≤ Fintype.card (Fin b × Fin b) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card s hs]
    simpa [pow_two] using hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun k => if h : k ∈ s then
    (((emb ⟨k, hs.mem_toFinset.2 h⟩).1 : ℕ), ((emb ⟨k, hs.mem_toFinset.2 h⟩).2 : ℕ)) else (0, 0),
      ?_, ?_⟩
  · intro k hk k' hk' hkk'
    simp only [hk, hk', dite_true, Prod.mk.injEq] at hkk'
    have h1 : emb ⟨k, hs.mem_toFinset.2 hk⟩ = emb ⟨k', hs.mem_toFinset.2 hk'⟩ :=
      Prod.ext (Fin.ext hkk'.1) (Fin.ext hkk'.2)
    exact congrArg Subtype.val (emb.injective h1)
  · intro k hk
    simp only [hk, dite_true]
    exact ⟨(emb _).1.isLt, (emb _).2.isLt⟩

/-- Two sites in squares with corners `4 b s` and `4 b s'` and offsets in `[0, b)` can coincide only
if `s = s'`.
-/
theorem eq_of_corner_add_eq {b s s' u u' : ℤ} (hb : 1 ≤ b) (hu : 0 ≤ u) (hub : u < b) (hu' : 0 ≤ u')
    (hub' : u' < b) (h : 4 * b * s + u = 4 * b * s' + u') : s = s' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : 4 * b * (s + 1) ≤ 4 * b * s' :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  · have h1 : 4 * b * (s' + 1) ≤ 4 * b * s :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith

/-- A strictly larger corner index puts the second square at least `3 b + 1` ahead. -/
theorem le_sub_of_corner_lt {b s s' u u' : ℤ} (hb : 1 ≤ b) (hub : u < b) (hu' : 0 ≤ u')
    (hs : s + 1 ≤ s') : 2 ≤ (4 * b * s' + u') - (4 * b * s + u) := by
  have h1 : 4 * b * (s + 1) ≤ 4 * b * s' :=
    mul_le_mul_of_nonneg_left hs (by omega)
  nlinarith

/-- The bounding box estimate for one coordinate. -/
theorem abs_corner_add_le {b s u M : ℤ} (hb : 1 ≤ b) (hu : 0 ≤ u) (hub : u < b) (hs : |s| ≤ M) :
    |4 * b * s + u| ≤ b * (4 * M + 1) := by
  rw [abs_le] at hs ⊢
  have h1 : 4 * b * s ≤ 4 * b * M := mul_le_mul_of_nonneg_left hs.2 (by omega)
  have h2 : 4 * b * (-M) ≤ 4 * b * s := mul_le_mul_of_nonneg_left hs.1 (by omega)
  constructor <;> nlinarith

/-- Injection of the groups into their assigned squares with the chain property (Part V, Section
6.2).
-/
theorem embedding (b : ℕ) (hb : 1 ≤ b) (G : ℤ × ℤ → Set (ℤ × ℤ))
    (hG : Pairwise fun idx idx' => Disjoint (G idx) (G idx'))
    (hfin : ∀ idx, (G idx).Finite ∧ (G idx).ncard ≤ b ^ 2) :
    ∃ e : ℤ × ℤ → ℤ × ℤ,
      Set.InjOn e (⋃ idx, G idx) ∧
      (∀ idx, ∀ k ∈ G idx,
        4 * (b : ℤ) * (idx.1 + idx.2) ≤ (e k).1 ∧ (e k).1 < 4 * (b : ℤ) * (idx.1 + idx.2) + b ∧
        4 * (b : ℤ) * (idx.1 + 2 * idx.2) ≤ (e k).2 ∧ (e k).2 < 4 * (b : ℤ) * (idx.1 + 2 * idx.2) +
          b) ∧
      (∀ idx idx', idx ≠ idx' → idx.1 ≤ idx'.1 → idx.2 ≤ idx'.2 →
        ∀ k ∈ G idx, ∀ k' ∈ G idx', 2 ≤ (e k').1 - (e k).1 ∧ 2 ≤ (e k').2 - (e k).2) ∧
      (∀ I J : ℕ, ∀ idx, |idx.1| ≤ (I : ℤ) → |idx.2| ≤ (J : ℤ) → ∀ k ∈ G idx,
        |(e k).1| ≤ (b : ℤ) * (4 * ((I : ℤ) + 2 * J) + 1) ∧
          |(e k).2| ≤ (b : ℤ) * (4 * ((I : ℤ) + 2 * J) + 1)) := by
  classical
  choose g hginj hglt using fun idx => exists_offset_injOn b (G idx) (hfin idx).1 (hfin idx).2
  let own : ℤ × ℤ → ℤ × ℤ := fun k => if h : ∃ idx, k ∈ G idx then h.choose else 0
  have hown : ∀ idx, ∀ k ∈ G idx, own k = idx := by
    intro idx k hk
    have h : ∃ idx, k ∈ G idx := ⟨idx, hk⟩
    have hmem : k ∈ G h.choose := h.choose_spec
    simp only [own, h, dite_true]
    by_contra hne
    exact (Set.disjoint_left.1 (hG hne) hmem) hk
  let e : ℤ × ℤ → ℤ × ℤ := fun k =>
    (4 * (b : ℤ) * ((own k).1 + (own k).2) + ((g (own k) k).1 : ℤ),
      4 * (b : ℤ) * ((own k).1 + 2 * (own k).2) + ((g (own k) k).2 : ℤ))
  have he : ∀ idx, ∀ k ∈ G idx, e k =
      (4 * (b : ℤ) * (idx.1 + idx.2) + ((g idx k).1 : ℤ),
        4 * (b : ℤ) * (idx.1 + 2 * idx.2) + ((g idx k).2 : ℤ)) := by
    intro idx k hk
    simp only [e, hown idx k hk]
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro k hk k' hk' hkk'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hk
    obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 hk'
    rw [he i k hi, he i' k' hi', Prod.mk.injEq] at hkk'
    obtain ⟨hlt1, hlt2⟩ := hglt i k hi
    obtain ⟨hlt1', hlt2'⟩ := hglt i' k' hi'
    have h1 := eq_of_corner_add_eq (b := (b : ℤ)) (u := ((g i k).1 : ℤ)) (u' := ((g i' k').1 : ℤ))
      hb'
      (by positivity) (by exact_mod_cast hlt1) (by positivity) (by exact_mod_cast hlt1') hkk'.1
    have h2 := eq_of_corner_add_eq (b := (b : ℤ)) (u := ((g i k).2 : ℤ)) (u' := ((g i' k').2 : ℤ))
      hb'
      (by positivity) (by exact_mod_cast hlt2) (by positivity) (by exact_mod_cast hlt2') hkk'.2
    have hii : i = i' := Prod.ext (by omega) (by omega)
    subst hii
    have hgg : g i k = g i k' := by
      refine Prod.ext ?_ ?_
      · have := hkk'.1; omega
      · have := hkk'.2; omega
    exact hginj i hi hi' hgg
  · intro idx k hk
    obtain ⟨hlt1, hlt2⟩ := hglt idx k hk
    rw [he idx k hk]
    have : (0 : ℤ) ≤ ((g idx k).1 : ℤ) := by positivity
    have : (0 : ℤ) ≤ ((g idx k).2 : ℤ) := by positivity
    have : ((g idx k).1 : ℤ) < b := by exact_mod_cast hlt1
    have : ((g idx k).2 : ℤ) < b := by exact_mod_cast hlt2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · intro idx idx' hne h1 h2 k hk k' hk'
    obtain ⟨hlt1, hlt2⟩ := hglt idx k hk
    obtain ⟨hlt1', hlt2'⟩ := hglt idx' k' hk'
    rw [he idx k hk, he idx' k' hk']
    have e1 : ((g idx k).1 : ℤ) < b := by exact_mod_cast hlt1
    have e2 : ((g idx k).2 : ℤ) < b := by exact_mod_cast hlt2
    have e1' : ((g idx' k').1 : ℤ) < b := by exact_mod_cast hlt1'
    have e2' : ((g idx' k').2 : ℤ) < b := by exact_mod_cast hlt2'
    have hne' : idx.1 ≠ idx'.1 ∨ idx.2 ≠ idx'.2 := by
      rcases eq_or_ne idx.1 idx'.1 with h | h
      · exact Or.inr fun h' => hne (Prod.ext h h')
      · exact Or.inl h
    refine ⟨?_, ?_⟩
    · exact le_sub_of_corner_lt hb' e1 (by positivity) (by omega)
    · exact le_sub_of_corner_lt hb' e2 (by positivity) (by omega)
  · intro I J idx hi hj k hk
    obtain ⟨hlt1, hlt2⟩ := hglt idx k hk
    rw [he idx k hk]
    have e1 : ((g idx k).1 : ℤ) < b := by exact_mod_cast hlt1
    have e2 : ((g idx k).2 : ℤ) < b := by exact_mod_cast hlt2
    have hI : (0 : ℤ) ≤ I := by positivity
    have hJ : (0 : ℤ) ≤ J := by positivity
    rw [abs_le] at hi hj
    refine ⟨abs_corner_add_le hb' (by positivity) e1 ?_, abs_corner_add_le hb' (by positivity) e2
      ?_⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega

end AhlbergHoffman.Strict.Improvement.ThinSquareEmbeddingAux
