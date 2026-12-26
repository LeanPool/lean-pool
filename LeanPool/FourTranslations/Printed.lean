/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Article
public import LeanPool.FourTranslations.Example
public import LeanPool.FourTranslations.Lines

/-! # Reading the construction directly from the two tables

The points can be any solution of the printed incidence equations.
Only the source triples and the four printed translation vectors
are needed to specify the two tilings.
-/

@[expose] public section

namespace FourTranslations.Cert.Example
open Set
noncomputable section

/-- The square center expressed in the coordinates of the printed construction. -/
def origin : ℂ := ⟨τ / 4, τ * S * W / 12⟩

theorem center_eq : center = origin := by
  apply Complex.ext <;> norm_num [origin, tau_eq, center, Point.loc, Scalar.val]
  · ring
  linear_combination (78 * S + 13 * S ^ 2) / 264 * W_sq + (117 - 39 * W + 26 * S) / 264 * S_sq

/-- The four translation vectors as expressed in the printed construction. -/
def vectors : Fin 4 → ℂ := ![⟨-3 / 4, S * (10 * W - 6) / 12⟩, ⟨0, S * (7 * W - 6) / 12⟩,
  ⟨0, S * (13 * W - 12) / 12⟩, ⟨3 / 4, S * (16 * W - 6) / 12⟩]

theorem motion_eq : motion = vectors := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [motion, group, vectors, batchA, batchB, batchC, batchD, Point.loc, Scalar.val] <;>
      ring

/-- The ordered vertex triples listed for the given piece. -/
def triples (i : Fin 4) := (group i).pairs.map Match.src

/-- The closed region defined by the printed triples at an assigned point table. -/
def pieces (z : ℕ → ℂ) (i : Fin 4) : Set ℂ :=
  ⋃ t ∈ {t | t ∈ triples i}, convexHull ℝ ({z t.i, z t.j, z t.k} : Set ℂ)

private theorem indices (i : Fin 4) :
    ((triples i).all fun t => decide (t.i < 46 ∧ t.j < 46 ∧ t.k < 46)) = true := by
  fin_cases i <;> decide +kernel

theorem recorded {z : ℕ → ℂ} (h : ∀ i < 46, described i (z i)) (i : Fin 4) :
    pieces z i = region (lists i) := by
  have e (t : Tri) (ht : t ∈ triples i) :
      convexHull ℝ ({z t.i, z t.j, z t.k} : Set ℂ) =
      convexHull ℝ ({square.loc t.i, square.loc t.j, square.loc t.k} : Set ℂ) := by
    obtain ⟨a, b, c⟩ := of_decide_eq_true (List.all_eq_true.mp (indices i) t ht)
    rw [(table_unique a _).mp (h _ a), (table_unique b _).mp (h _ b),
      (table_unique c _).mp (h _ c)]
  have hull (f : Face) : f.closed = convexHull ℝ ({f.a, f.b, f.c} : Set ℂ) :=
    triangle_eq_convexHull f.pos
  ext x
  constructor
  · intro p
    obtain ⟨t, q⟩ := mem_iUnion.mp p
    obtain ⟨ht, g⟩ := mem_iUnion.mp q
    rw [e t ht] at g
    obtain ⟨m, a, rfl⟩ := List.mem_map.mp ht
    let u : {m // m ∈ (group i).pairs} := ⟨m, a⟩
    unfold lists Batch.faces
    refine ⟨_, List.mem_map.mpr ⟨u, List.mem_attach _ _, rfl⟩, ?_⟩
    rw [hull]
    exact g
  rintro ⟨f, a, b⟩
  unfold lists Batch.faces at a
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp a
  have u : m.val.src ∈ triples i := List.mem_map.mpr ⟨m.val, m.property, rfl⟩
  refine mem_iUnion.mpr ⟨m.val.src, mem_iUnion.mpr ⟨u, ?_⟩⟩
  rw [e _ u]
  rw [hull] at b
  exact b

theorem printed {z : ℕ → ℂ} (h : ∀ i < 46, described i (z i)) :
    Function.Injective vectors ∧ (∀ i, Article.piece (pieces z i)) ∧
    Article.tiles (pieces z) (Article.polygon 4 origin radius) ∧
    Article.tiles (fun i => (fun p => p + vectors i) '' pieces z i) (Article.polygon 6 0 1) := by
  have eq : pieces z = fun i => region (lists i) := funext (recorded h)
  rw [eq,← motion_eq,← center_eq, Article.polygon_eq (by decide : 3 ≤ 4) nonzero,
    Article.polygon_eq (by decide : 3 ≤ 6) one_ne_zero, Article.tiles_iff, Article.tiles_iff]
  refine ⟨injective_motion, fun i => Article.piece_iff.mpr ⟨_, lists_ne i, rfl⟩,
    tiles_of_boundary (by decide) nonzero _ lists_ne source, ?_⟩
  simpa only [Article.shifted, region_move] using tiles_of_boundary (by decide : 3 ≤ 6) one_ne_zero
    (fun i => (lists i).map (Face.move (motion i))) (by simp [lists_ne]) target

end
end FourTranslations.Cert.Example
