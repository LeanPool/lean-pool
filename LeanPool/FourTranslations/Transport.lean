/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Balance
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Transport of endpoint tests by actual tilings -/

@[expose] public section

namespace FourTranslations
open Filter Topology Set
noncomputable section

variable {P Q : Set ℂ} {d x : ℂ} {s u : ℝ}
  {ι : Type} [Fintype ι] {U : ι → Set ℂ} {E : Type} [AddCommGroup E]

/-- Translate all vertices of a face by the same vector. -/
def Face.move (v : ℂ) (f : Face) : Face :=
  ⟨f.a + v, f.b + v, f.c + v, by rw [turn_shift]; exact f.pos⟩

theorem region_move (v : ℂ) (l : List Face) :
    region (l.map (Face.move v)) = shift v (region l) := by
  classical
  ext x
  obtain ⟨x, rfl⟩ := (Equiv.addRight v).surjective x
  simp [region, shift, Face.closed, Face.move, triangle, turn_shift]

theorem Polygonal.shift (hp : Polygonal P) (v : ℂ) : Polygonal (shift v P) := by
  classical
  obtain ⟨l, h, rfl⟩ := hp
  exact ⟨_, by simp [h], (region_move v l).symm⟩

theorem hit_shift (v : ℂ) : hit (shift v P) (x + v) d s u = hit P x d s u := by
  classical
  unfold hit
  apply ite_cond_congr
  simp [occupied, probe_translate, shift]

theorem corner_shift (v : ℂ) : corner (shift v P) d (x + v) = corner P d x := by
  classical
  simp only [corner, jump, hit_shift]

theorem Tiles.hit_sum (tile : Tiles P U) (poly : ∀ i, Polygonal (U i)) (hd : d ≠ 0)
    (hs : s ≠ 0) (hu : u ≠ 0) (x : ℂ) :
    hit P x d s u = ∑ i, hit (U i) x d s u := by
  classical
  have ev := eventually_all.mpr fun i => (poly i).stable hd hs hu x
  have occ : occupied P x d s u ↔ ∃ i, occupied (U i) x d s u := by
    apply occupied_iff
    filter_upwards [ev] with t ht
    rw [tile.covers]
    exact exists_congr fun i => (ht i).1
  by_cases h : occupied P x d s u
  · obtain ⟨i, e⟩ := occ.mp h
    rw [Finset.sum_eq_single i]
    · simp [hit, h, e]
    · intro j _ ne
      have no : ¬occupied (U j) x d s u := by
        intro o
        obtain ⟨t, v⟩ := ev.exists
        exact ne (tile.separate j i _ ((v j).2 ((v j).1.mpr o)) ((v i).2 ((v i).1.mpr e)))
      simp [hit, no]
    simp
  rw [hit, ite_eq_right h]
  exact (Finset.sum_eq_zero fun i _ => ite_eq_right (fun g => h (occ.mpr ⟨i, g⟩))).symm

theorem Tiles.corner_sum (tile : Tiles P U) (poly : ∀ i, Polygonal (U i)) (hd : d ≠ 0) (x : ℂ) :
    corner P d x = ∑ i, corner (U i) d x := by
  classical
  have g := fun {s u : ℝ} (hs : s ≠ 0) (hu : u ≠ 0) => tile.hit_sum poly hd hs hu x
  have h : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [corner, jump, g one_ne_zero one_ne_zero, g one_ne_zero h, g h one_ne_zero, g h h,
    Finset.sum_sub_distrib]

open Classical in
/-- The sum of the directional corner coefficients weighted by `f`. -/
def weight (P : Set ℂ) (d : ℂ) (f : ℂ → E) : E :=
  ∑ᶠ x, (corner P d x) • f x

theorem weight_shift (v : ℂ) (f : ℂ → E) :
    weight (shift v P) d f = weight P d (fun x => f (x + v)) := by
  classical
  unfold weight
  rw [← finsum_comp (Equiv.addRight v) (Equiv.addRight v).bijective]
  simp only [Equiv.coe_addRight, corner_shift]

theorem Tiles.weight_sum (tile : Tiles P U) (poly : ∀ i, Polygonal (U i)) (hd : d ≠ 0)
    (f : ℂ → E) : weight P d f = ∑ i, weight (U i) d f := by
  classical
  simp only [weight, tile.corner_sum poly hd, Finset.sum_smul]
  apply finsum_sum_comm
  intro i _
  apply (Polygonal.finite_corner (poly i) hd).subset
  intro x hx e
  exact hx (by simp only [e, zero_smul])

theorem weight_add_const (hp : Polygonal P) (hd : d ≠ 0) (f : ℂ → E) (v : E) :
    weight P d (fun x => f x + v) = weight P d f := by
  classical
  let S := (hp.finite_corner hd).toFinset
  have hS (x) (h : corner P d x ≠ 0) : x ∈ S := ((hp.finite_corner hd).mem_toFinset).mpr h
  have eq (g : ℂ → E) : weight P d g = ∑ x ∈ S, corner P d x • g x :=
    finsum_eq_sum_of_support_subset _ fun x h => hS x fun e => h (by simp only [e, zero_smul])
  simp only [eq, smul_add, Finset.sum_add_distrib,← Finset.sum_smul, sum_corner hp hd S hS,
    zero_smul, add_zero]

omit [Fintype ι] in
theorem linear_transport [Finite ι] {v : ι → ℂ} (poly : ∀ i, Polygonal (U i))
    (p : Tiles P U) (q : Tiles Q (fun i => shift (v i) (U i))) (hd : d ≠ 0) :
    weight P d id = weight Q d id := by
  classical
  let _ := Fintype.ofFinite ι
  rw [p.weight_sum poly hd, q.weight_sum (fun i => (poly i).shift _) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight_shift]
  exact (weight_add_const (poly i) hd id (v i)).symm

omit [Fintype ι] in
theorem product_transport [Finite ι] {v : ι → ℂ} (poly : ∀ i, Polygonal (U i))
    (p : Tiles P U) (q : Tiles Q (fun i => shift (v i) (U i))) (hd : d ≠ 0)
    (j : ι) (F G : Form) (hf : Kills (differences v j) F) (hg : Kills (differences v j) G) :
    weight P d (test F G) = weight Q d (fun x => test F G (x - v j)) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [p.weight_sum poly hd, q.weight_sum (fun i => (poly i).shift _) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight_shift]
  simp only [test, add_sub_assoc, map_add, hf _ (difference_mem v i j), hg _ (difference_mem v i j),
    add_zero]
  rfl

end
end FourTranslations
