/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Lattice
import Mathlib.Tactic.Ring

/-!
# The two sides of a line

For a two-sided infinite lattice path `ℓ : ℤ → ℤ × ℤ`:

* `IsLeftNeighbor ℓ n y` / `IsRightNeighbor ℓ n y`: `y` is a neighbour of `ℓ n`, off `ℓ`, strictly
  to the left (right) of `ℓ` at `ℓ n`;
* `IsLeftOf ℓ z` / `IsRightOf ℓ z`: a walk avoiding `ℓ` joins `z` to a left (right) neighbour of
  `ℓ`.

This file proves the facts that follow from the definitions alone: invariance along walks
avoiding the line, every vertex off a line is on some side (`isLeftOf_or_isRightOf`), and the
behaviour under reversal, translation, quarter turns and reflection. That no vertex is on both
sides is the Jordan theorem `not_isLeftOf_and_isRightOf` (`Planar/LineWinding`).
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

/-- Each vertical line `s = M` meets `ℓ` at finitely many indices. -/
def ColumnFinite (ℓ : ℤ → ℤ × ℤ) : Prop := ∀ M : ℤ, {n : ℤ | (ℓ n).1 = M}.Finite

/-- `y` is a neighbour of `ℓ n`, off `ℓ`, strictly to the left of `ℓ` at `ℓ n`. -/
def IsLeftNeighbor (ℓ : ℤ → ℤ × ℤ) (n : ℤ) (y : ℤ × ℤ) : Prop :=
  squareLattice.Adj (ℓ n) y ∧ y ∉ Set.range ℓ ∧
    CcwSBtw (ℓ (n + 1) - ℓ n) (y - ℓ n) (ℓ (n - 1) - ℓ n)

/-- `y` is a neighbour of `ℓ n`, off `ℓ`, strictly to the right of `ℓ` at `ℓ n`. -/
def IsRightNeighbor (ℓ : ℤ → ℤ × ℤ) (n : ℤ) (y : ℤ × ℤ) : Prop :=
  squareLattice.Adj (ℓ n) y ∧ y ∉ Set.range ℓ ∧
    CcwSBtw (ℓ (n - 1) - ℓ n) (y - ℓ n) (ℓ (n + 1) - ℓ n)

/-- `z` lies to the left of `ℓ`: a walk avoiding `ℓ` joins it to a left neighbour of `ℓ`. -/
def IsLeftOf (ℓ : ℤ → ℤ × ℤ) (z : ℤ × ℤ) : Prop :=
  ∃ n y, IsLeftNeighbor ℓ n y ∧ ∃ p : squareLattice.Walk z y, ∀ v ∈ p.support, v ∉ Set.range ℓ

/-- `z` lies to the right of `ℓ`: a walk avoiding `ℓ` joins it to a right neighbour of `ℓ`. -/
def IsRightOf (ℓ : ℤ → ℤ × ℤ) (z : ℤ × ℤ) : Prop :=
  ∃ n y, IsRightNeighbor ℓ n y ∧ ∃ p : squareLattice.Walk z y, ∀ v ∈ p.support, v ∉ Set.range ℓ

variable {ℓ : ℤ → ℤ × ℤ}

theorem IsLeftOf.notMem_range {z : ℤ × ℤ} (h : IsLeftOf ℓ z) : z ∉ Set.range ℓ := by
  obtain ⟨_, _, _, ⟨p, hp⟩⟩ := h
  exact hp z (Walk.start_mem_support p)

theorem IsRightOf.notMem_range {z : ℤ × ℤ} (h : IsRightOf ℓ z) : z ∉ Set.range ℓ := by
  obtain ⟨_, _, _, ⟨p, hp⟩⟩ := h
  exact hp z (Walk.start_mem_support p)

theorem forall_support_reverse_append {S : Set (ℤ × ℤ)} {z z' y : ℤ × ℤ}
    (p : squareLattice.Walk z z') (q : squareLattice.Walk z y) (hp : ∀ v ∈ p.support, v ∉ S)
    (hq : ∀ v ∈ q.support, v ∉ S) : ∀ v ∈ (p.reverse.append q).support, v ∉ S := by
  intro v hv
  rcases (Walk.mem_support_append_iff _ _).1 hv with h | h
  · rw [Walk.support_reverse, List.mem_reverse] at h; exact hp v h
  · exact hq v h

theorem IsLeftOf.of_walk {z z' : ℤ × ℤ} (h : IsLeftOf ℓ z)
    (p : squareLattice.Walk z z') (hp : ∀ v ∈ p.support, v ∉ Set.range ℓ) : IsLeftOf ℓ z' := by
  obtain ⟨n, y, hy, q, hq⟩ := h
  exact ⟨n, y, hy, p.reverse.append q, forall_support_reverse_append p q hp hq⟩

theorem IsRightOf.of_walk {z z' : ℤ × ℤ} (h : IsRightOf ℓ z)
    (p : squareLattice.Walk z z') (hp : ∀ v ∈ p.support, v ∉ Set.range ℓ) : IsRightOf ℓ z' := by
  obtain ⟨n, y, hy, q, hq⟩ := h
  exact ⟨n, y, hy, p.reverse.append q, forall_support_reverse_append p q hp hq⟩

theorem IsLeftNeighbor.isLeftOf {n : ℤ} {y : ℤ × ℤ} (h : IsLeftNeighbor ℓ n y) :
    IsLeftOf ℓ y :=
  ⟨n, y, h, Walk.nil, fun v hv => by
    simp only [Walk.support_nil, List.mem_singleton] at hv; subst hv; exact h.2.1⟩

theorem IsRightNeighbor.isRightOf {n : ℤ} {y : ℤ × ℤ} (h : IsRightNeighbor ℓ n y) :
    IsRightOf ℓ y :=
  ⟨n, y, h, Walk.nil, fun v hv => by
    simp only [Walk.support_nil, List.mem_singleton] at hv; subst hv; exact h.2.1⟩

/-- A neighbour of a vertex of a line, off the line, is on its left or on its right there. -/
theorem isLeftNeighbor_or_isRightNeighbor (hℓ : IsLine squareLattice ℓ) {n : ℤ} {y : ℤ × ℤ}
    (hy : squareLattice.Adj (ℓ n) y) (hyℓ : y ∉ Set.range ℓ) :
    IsLeftNeighbor ℓ n y ∨ IsRightNeighbor ℓ n y := by
  have h1 : squareLattice.Adj (ℓ n) (ℓ (n + 1)) := hℓ.adj n
  have h2 : squareLattice.Adj (ℓ n) (ℓ (n - 1)) := by
    have := hℓ.adj (n - 1); rw [sub_add_cancel] at this; exact this.symm
  have d1 : dirIndex (ℓ (n + 1) - ℓ n) ≠ dirIndex (y - ℓ n) := fun h =>
    hyℓ ⟨n + 1, eq_of_dirIndex_sub_eq h1 hy h⟩
  have d2 : dirIndex (y - ℓ n) ≠ dirIndex (ℓ (n - 1) - ℓ n) := fun h =>
    hyℓ ⟨n - 1, (eq_of_dirIndex_sub_eq h2 hy h.symm)⟩
  have d3 : dirIndex (ℓ (n + 1) - ℓ n) ≠ dirIndex (ℓ (n - 1) - ℓ n) := fun h => by
    have := hℓ.injective (eq_of_dirIndex_sub_eq h1 h2 h); omega
  rcases sbtw_or_sbtw_fin4 d1 d2 d3 with h | h
  · exact Or.inl ⟨hy, hyℓ, h⟩
  · exact Or.inr ⟨hy, hyℓ, h⟩

/-- Every vertex off a line is on its left or on its right. -/
theorem isLeftOf_or_isRightOf (hℓ : IsLine squareLattice ℓ) {z : ℤ × ℤ}
    (hz : z ∉ Set.range ℓ) : IsLeftOf ℓ z ∨ IsRightOf ℓ z := by
  obtain ⟨p⟩ := squareLattice_connected.preconnected z (ℓ 0)
  obtain ⟨y, b, hy, ⟨n, rfl⟩, hyb, q, hq⟩ :=
    exists_adj_mem_of_walk (S := Set.range ℓ) p hz ⟨0, rfl⟩
  rcases isLeftNeighbor_or_isRightNeighbor hℓ hyb.symm hy with h | h
  · exact Or.inl ⟨n, y, h, q, hq⟩
  · exact Or.inr ⟨n, y, h, q, hq⟩

/-- A walk eventually off a line has its tail on one side. -/
theorem eventually_isLeftOf_or_eventually_isRightOf (hℓ : IsLine squareLattice ℓ)
    {h : ℕ → ℤ × ℤ} (hh : ∀ n, squareLattice.Adj (h n) (h (n + 1)))
    (hdisj : ∀ᶠ n in atTop, h n ∉ Set.range ℓ) :
    (∀ᶠ n in atTop, IsLeftOf ℓ (h n)) ∨ (∀ᶠ n in atTop, IsRightOf ℓ (h n)) := by
  obtain ⟨n₀, hn₀⟩ := hdisj.exists_forall_of_atTop
  have hwalk : ∀ n ≥ n₀, ∃ p : squareLattice.Walk (h n₀) (h n),
      ∀ v ∈ p.support, v ∉ Set.range ℓ := by
    intro n hn
    refine ⟨(seqWalk h hh n₀ (n - n₀)).copy rfl (by rw [Nat.add_sub_cancel' hn]), ?_⟩
    intro v hv
    rw [Walk.support_copy, mem_support_seqWalk_iff] at hv
    obtain ⟨j, -, rfl⟩ := hv
    exact hn₀ _ (by omega)
  rcases isLeftOf_or_isRightOf hℓ (hn₀ n₀ le_rfl) with h0 | h0
  · left
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨p, hp⟩ := hwalk n hn
    exact h0.of_walk p hp
  · right
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨p, hp⟩ := hwalk n hn
    exact h0.of_walk p hp

/-! ### Reversal, translation, quarter turns and reflection -/

theorem range_comp_neg (ℓ : ℤ → ℤ × ℤ) : Set.range (fun n => ℓ (-n)) = Set.range ℓ := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨-n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨-n, by simp⟩

theorem isLeftNeighbor_neg_iff {n : ℤ} {y : ℤ × ℤ} :
    IsLeftNeighbor (fun n => ℓ (-n)) n y ↔ IsRightNeighbor ℓ (-n) y := by
  unfold IsLeftNeighbor IsRightNeighbor
  rw [range_comp_neg]
  have e1 : -(n + 1) = -n - 1 := by ring
  have e2 : -(n - 1) = -n + 1 := by ring
  simp only
  rw [e1, e2]

theorem isRightNeighbor_neg_iff {n : ℤ} {y : ℤ × ℤ} :
    IsRightNeighbor (fun n => ℓ (-n)) n y ↔ IsLeftNeighbor ℓ (-n) y := by
  unfold IsLeftNeighbor IsRightNeighbor
  rw [range_comp_neg]
  have e1 : -(n + 1) = -n - 1 := by ring
  have e2 : -(n - 1) = -n + 1 := by ring
  simp only
  rw [e1, e2]

theorem isLeftOf_neg_iff {z : ℤ × ℤ} : IsLeftOf (fun n => ℓ (-n)) z ↔ IsRightOf ℓ z := by
  unfold IsLeftOf IsRightOf
  rw [range_comp_neg]
  constructor
  · rintro ⟨n, y, hy, hp⟩; exact ⟨-n, y, isLeftNeighbor_neg_iff.1 hy, hp⟩
  · rintro ⟨n, y, hy, hp⟩
    exact ⟨-n, y, isLeftNeighbor_neg_iff.2 (by rwa [neg_neg]), hp⟩

theorem isRightOf_neg_iff {z : ℤ × ℤ} : IsRightOf (fun n => ℓ (-n)) z ↔ IsLeftOf ℓ z := by
  unfold IsLeftOf IsRightOf
  rw [range_comp_neg]
  constructor
  · rintro ⟨n, y, hy, hp⟩; exact ⟨-n, y, isRightNeighbor_neg_iff.1 hy, hp⟩
  · rintro ⟨n, y, hy, hp⟩
    exact ⟨-n, y, isRightNeighbor_neg_iff.2 (by rwa [neg_neg]), hp⟩

/-- Transport of a walk avoiding a line along an injective lattice homomorphism. -/
theorem exists_walk_map_avoid {f : ℤ × ℤ → ℤ × ℤ} (F : squareLattice →g squareLattice)
    (hF : ⇑F = f) (hf : Function.Injective f) {ℓ ℓ' : ℤ → ℤ × ℤ} (hℓ' : ℓ' = f ∘ ℓ)
    {z y : ℤ × ℤ} (p : squareLattice.Walk z y) (hp : ∀ v ∈ p.support, v ∉ Set.range ℓ) :
    ∃ q : squareLattice.Walk (f z) (f y), ∀ v ∈ q.support, v ∉ Set.range ℓ' := by
  refine ⟨(p.map F).copy (by rw [hF]) (by rw [hF]), ?_⟩
  intro v hv
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rintro ⟨m, hm⟩
  rw [hℓ', Function.comp_apply, hF] at hm
  exact hp w hw ⟨m, hf hm⟩

theorem notMem_range_map {f : ℤ × ℤ → ℤ × ℤ} (hf : Function.Injective f) {ℓ : ℤ → ℤ × ℤ}
    {y : ℤ × ℤ} (hy : y ∉ Set.range ℓ) : f y ∉ Set.range (f ∘ ℓ) := by
  rintro ⟨m, hm⟩; exact hy ⟨m, hf hm⟩

theorem adj_pred_of_adj {ℓ : ℤ → ℤ × ℤ} (hℓ : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    (n : ℤ) : squareLattice.Adj (ℓ n) (ℓ (n - 1)) := by
  have := hℓ (n - 1); rw [sub_add_cancel] at this; exact this.symm

theorem isLeftOf_add_of {ℓ : ℤ → ℤ × ℤ} {z v : ℤ × ℤ} (h : IsLeftOf ℓ z) :
    IsLeftOf (fun n => ℓ n + v) (z + v) := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  obtain ⟨q, hq⟩ := exists_walk_map_avoid (f := fun x => x + v) (translateHom v) rfl
    (add_left_injective v) (ℓ' := fun n => ℓ n + v) rfl p hp
  refine ⟨n, y + v, ⟨squareLattice_adj_add_iff.2 h1, ?_, ?_⟩, q, hq⟩
  · exact notMem_range_map (f := fun x => x + v) (add_left_injective v) h2
  · simpa only [add_sub_add_right_eq_sub] using h3

theorem isLeftOf_add_iff {ℓ : ℤ → ℤ × ℤ} {z v : ℤ × ℤ} :
    IsLeftOf (fun n => ℓ n + v) (z + v) ↔ IsLeftOf ℓ z := by
  refine ⟨fun h => ?_, isLeftOf_add_of⟩
  have := isLeftOf_add_of (v := -v) h
  simpa only [add_neg_cancel_right] using this

theorem rot90_rot90_rot90_rot90 (x : ℤ × ℤ) : rot90 (rot90 (rot90 (rot90 x))) = x := by
  simp

theorem reflect_reflect (x : ℤ × ℤ) : reflect (reflect x) = x := by
  simp

theorem rot90_injective : Function.Injective rot90 := rot90.injective

theorem reflect_injective : Function.Injective reflect := reflect.injective

theorem isLeftOf_rot90_of {ℓ : ℤ → ℤ × ℤ} (hℓ : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    {z : ℤ × ℤ} (h : IsLeftOf ℓ z) : IsLeftOf (rot90 ∘ ℓ) (rot90 z) := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  obtain ⟨q, hq⟩ := exists_walk_map_avoid rot90Hom rfl rot90_injective rfl p hp
  refine ⟨n, rot90 y, ⟨rot90_adj_iff.2 h1, notMem_range_map rot90_injective h2, ?_⟩, q, hq⟩
  simp only [Function.comp_apply]
  exact (ccwSBtw_rot90_iff (hℓ n) h1 (adj_pred_of_adj hℓ n)).2 h3

theorem isLeftOf_rot90_iff {ℓ : ℤ → ℤ × ℤ} (hℓ : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    {z : ℤ × ℤ} : IsLeftOf (rot90 ∘ ℓ) (rot90 z) ↔ IsLeftOf ℓ z := by
  refine ⟨fun h => ?_, isLeftOf_rot90_of hℓ⟩
  have h1 : ∀ n, squareLattice.Adj ((rot90 ∘ ℓ) n) ((rot90 ∘ ℓ) (n + 1)) := fun n =>
    rot90_adj_iff.2 (hℓ n)
  have h2 : ∀ n, squareLattice.Adj ((rot90 ∘ rot90 ∘ ℓ) n) ((rot90 ∘ rot90 ∘ ℓ) (n + 1)) :=
    fun n => rot90_adj_iff.2 (h1 n)
  have h3 : ∀ n, squareLattice.Adj ((rot90 ∘ rot90 ∘ rot90 ∘ ℓ) n)
      ((rot90 ∘ rot90 ∘ rot90 ∘ ℓ) (n + 1)) := fun n => rot90_adj_iff.2 (h2 n)
  have := isLeftOf_rot90_of h3 (isLeftOf_rot90_of h2 (isLeftOf_rot90_of h1 h))
  have e : (rot90 ∘ rot90 ∘ rot90 ∘ rot90 ∘ ℓ) = ℓ := by
    funext n; simp only [Function.comp_apply, rot90_rot90_rot90_rot90]
  rw [e, rot90_rot90_rot90_rot90] at this
  exact this

theorem isRightOf_reflect_of {ℓ : ℤ → ℤ × ℤ} (hℓ : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    {z : ℤ × ℤ} (h : IsLeftOf ℓ z) : IsRightOf (reflect ∘ ℓ) (reflect z) := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  obtain ⟨q, hq⟩ := exists_walk_map_avoid reflectHom rfl reflect_injective rfl p hp
  refine ⟨n, reflect y, ⟨reflect_adj_iff.2 h1, notMem_range_map reflect_injective h2, ?_⟩, q, hq⟩
  simp only [Function.comp_apply]
  exact (ccwSBtw_reflect_iff (adj_pred_of_adj hℓ n) h1 (hℓ n)).2 h3

theorem isLeftOf_reflect_of {ℓ : ℤ → ℤ × ℤ} (hℓ : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    {z : ℤ × ℤ} (h : IsRightOf ℓ z) : IsLeftOf (reflect ∘ ℓ) (reflect z) := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  obtain ⟨q, hq⟩ := exists_walk_map_avoid reflectHom rfl reflect_injective rfl p hp
  refine ⟨n, reflect y, ⟨reflect_adj_iff.2 h1, notMem_range_map reflect_injective h2, ?_⟩, q, hq⟩
  simp only [Function.comp_apply]
  exact (ccwSBtw_reflect_iff (hℓ n) h1 (adj_pred_of_adj hℓ n)).2 h3

theorem isLeftOf_reflect_iff {ℓ : ℤ → ℤ × ℤ} (hℓ : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    {z : ℤ × ℤ} : IsLeftOf (reflect ∘ ℓ) (reflect z) ↔ IsRightOf ℓ z := by
  refine ⟨fun h => ?_, isLeftOf_reflect_of hℓ⟩
  have h1 : ∀ n, squareLattice.Adj ((reflect ∘ ℓ) n) ((reflect ∘ ℓ) (n + 1)) := fun n =>
    reflect_adj_iff.2 (hℓ n)
  have := isRightOf_reflect_of h1 h
  have e : (reflect ∘ reflect ∘ ℓ) = ℓ := by
    funext n; simp only [Function.comp_apply, reflect_reflect]
  rw [e, reflect_reflect] at this
  exact this

end AhlbergHoffman.Planar
