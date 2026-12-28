/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Boundary
public import LeanPool.FourTranslations.Transport

/-! # Reassembling closed polygons from a chain certificate

A positive triangle list has nonnegative multiplicity. Equality
of its oriented boundary with the rim implies exact coverage and
interior separation, including at all the points avoided by the rays.
-/
@[expose] public section

namespace FourTranslations
open Filter Topology Set
noncomputable section

variable {P Q : Set ℂ} {x : ℂ} {ι : Type} [Fintype ι]

theorem Polygonal.of_interior (hp : Polygonal P) (hq : IsClosed Q)
    (h : interior P ⊆ Q) : P ⊆ Q := by
  classical
  obtain ⟨l, _, rfl⟩ := hp
  rintro x ⟨f, v, m⟩
  rw [Face.closed,← closure_core f.pos] at m
  refine closure_minimal ?_ hq m
  intro y hy
  have sub : f.closed ⊆ region l := fun _ a => ⟨f, v, a⟩
  exact h (interior_mono sub (triangle_interior hy))

theorem mem_of_hit (cl : IsClosed P) (h : hit P x 1 1 1 ≠ 0) : x ∈ P := by
  classical
  have o : occupied P x 1 1 1 := Classical.byContradiction fun e => h (ite_eq_right e)
  exact cl.mem_of_tendsto (probe_lim _ _ _ _) o

theorem interior_hit (h : x ∈ interior P) : hit P x 1 1 1 = 1 :=
  ite_eq_left ((probe_lim _ _ _ _).eventually (mem_interior_iff_mem_nhds.mp h))

/-- The number of triangles containing the stabilized probe at `x`. -/
def count (l : List Face) (x : ℂ) := (l.map fun f => hit f.closed x 1 1 1).sum

theorem hit_nonneg (P : Set ℂ) (x : ℂ) : 0 ≤ hit P x 1 1 1 := by
  classical
  unfold hit; split <;> decide

theorem count_nonneg (l : List Face) (x : ℂ) : 0 ≤ count l x := by
  classical
  apply List.sum_nonneg
  intro a ha
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp ha
  exact hit_nonneg _ _

theorem count_pos (l : List Face) (x : ℂ) :
    0 < count l x ↔ hit (region l) x 1 1 1 = 1 := by
  classical
  have h := region_stable l (one_ne_zero : (1 : ℂ) ≠ 0) one_ne_zero one_ne_zero x
  have occ := occupied_iff (h.mono fun _ e => e.1)
  have hit_iff : hit (region l) x 1 1 1 = 1 ↔
      ∃ f ∈ l, triangleHit f.a f.b f.c x 1 1 1 := by
    unfold hit
    by_cases observed : occupied (region l) x 1 1 1
    · rw [ite_eq_left observed]
      exact ⟨fun _ => occ.mp observed, fun _ => rfl⟩
    · rw [ite_eq_right observed]
      exact ⟨fun impossible => (zero_ne_one impossible).elim,
        fun present => (observed (occ.mpr present)).elim⟩
  rw [hit_iff]
  constructor
  · intro hc
    by_contra! z
    have s : count l x = 0 := by
      unfold count
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨f, v, rfl⟩ := List.mem_map.mp ha
      rw [triangle_hit_eq f one_ne_zero one_ne_zero one_ne_zero, ite_eq_right (z f v)]
    exact hc.ne' s
  rintro ⟨f, v, e⟩
  have one : hit f.closed x 1 1 1 = 1 := by
    rw [triangle_hit_eq f one_ne_zero one_ne_zero one_ne_zero, ite_eq_left e]
  refine lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (List.single_le_sum ?_ 1 ?_)
  · intro a ha
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    exact hit_nonneg _ _
  exact List.mem_map.mpr ⟨f, v, one⟩

private theorem count_tiles (hp : Polygonal P) (l : ι → List Face) (ne : ∀ i, l i ≠ [])
    (h : ∀ x, ∑ i, count (l i) x = hit P x 1 1 1) : Tiles P (fun i => region (l i)) := by
  classical
  have pos (i : ι) (x : ℂ) (v : x ∈ interior (region (l i))) : 1 ≤ count (l i) x := by
    have q := (count_pos (l i) x).mpr (interior_hit v)
    omega
  have subset (i : ι) : region (l i) ⊆ P := by
    apply Polygonal.of_interior ⟨l i, ne i, rfl⟩ hp.isClosed
    intro x hx
    have e := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => count (l j) x) (fun j _ => count_nonneg _ _) (Finset.mem_univ i)
    rw [h] at e
    exact mem_of_hit hp.isClosed (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℤ)<1) ((pos i x
      hx).trans e)))
  have cover : P ⊆ ⋃ i, region (l i) := by
    apply hp.of_interior (isClosed_iUnion_of_finite fun i => closed_region _)
    intro x hx
    have e := h x
    rw [interior_hit hx] at e
    by_contra no
    have z : ∑ i, count (l i) x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply le_antisymm _ (count_nonneg _ _)
      exact le_of_not_gt fun v => no (mem_iUnion.mpr ⟨i, mem_of_hit (closed_region _)
        (by rw [(count_pos (l i) x).mp v]; decide)⟩)
    omega
  refine ⟨fun x => ⟨fun a => mem_iUnion.mp (cover a), fun ⟨i, e⟩ => subset i e⟩, ?_⟩
  intro i j x a b
  by_contra v
  have e := h x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
  have g := Finset.single_le_sum (f := fun k => count (l k) x)
    (s := Finset.univ.erase i) (fun k _ => count_nonneg _ _)
    (Finset.mem_erase.mpr ⟨Ne.symm v, Finset.mem_univ j⟩)
  have hi := pos i x a
  have hj := pos j x b
  unfold hit at e; split at e <;> omega

/-- Sum the chain test on a finite list of oriented faces. -/
def ChainTest.total (w : ChainTest) (l : List Face) := (l.map w.face).sum

theorem tiles_of_boundary {n : ℕ} {r o : ℂ} (hn : 3 ≤ n) (hr : r ≠ 0)
    (l : ι → List Face) (ne : ∀ i, l i ≠ [])
    (h : ∀ w : ChainTest, ∑ i, w.total (l i) = w.rim n o r) :
    Tiles (regular n o r) (fun i => region (l i)) := by
  classical
  apply count_tiles (regular_polygonal hn hr _) l ne
  intro x
  rw [regular_boundary hn hr one_ne_zero one_ne_zero one_ne_zero,← h]
  simp only [count, hit_boundary one_ne_zero one_ne_zero one_ne_zero, ChainTest.total]

theorem moves_of_boundary {m n : ℕ} {r o t c : ℂ} (hm : 3 ≤ m) (hr : r ≠ 0)
    (hn : 3 ≤ n) (ht : t ≠ 0) [Nonempty ι] (v : ι → ℂ) (inj : Function.Injective v)
    (l : ι → List Face) (ne : ∀ i, l i ≠ [])
    (p : ∀ w : ChainTest, ∑ i, w.total (l i) = w.rim m c r)
    (q : ∀ w : ChainTest, ∑ i, w.total ((l i).map (Face.move (v i))) = w.rim n o t) :
    Moves (regular m c r) (regular n o t) (Fintype.card ι) := by
  classical
  refine ⟨ι, _, v, fun i => region (l i), inferInstance, le_rfl, inj, fun i => ⟨_, ne i, rfl⟩,
    tiles_of_boundary hm hr _ ne p, ?_⟩
  simpa only [region_move] using tiles_of_boundary hn ht
    (fun i => (l i).map (Face.move (v i))) (by simp [ne]) q

end
end FourTranslations
