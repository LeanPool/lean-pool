/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Plan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GlueIntervals

/-!
# Attaching loops in a polygonal plan

A lifted word follows its oriented graph edges in reverse list order.
The joining law gives both continuity at each subdivision point and
closure at the seam of the loop, including for a one-letter word.
-/

@[expose] public section

open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Plan
universe u

variable {V E L J R K : Type} (W : Plan V E L J R K) (G : GraphSpace.{u} V E W.vertex)

theorem walk_zero (a : E × Bool) : W.walk G a 0 = G.point (W.vertex a) := by
  rcases a with ⟨e, _|_⟩ <;> simp [walk, G.zero, G.one]

theorem walk_one (a : E × Bool) : W.walk G a 1 = G.point (W.vertex (reverseEnd a)) := by
  rcases a with ⟨e, _|_⟩ <;> simp [walk, reverseEnd, G.zero, G.one]

theorem walk_join (p : R) (n : ℕ) (hn : n < W.k (W.owner p)) :
    W.walk G (W.ends p n) 1 = W.walk G (W.ends (W.cycle.next p) n) 0 := by
  rw [W.walk_one, W.walk_zero, W.joins p n hn]

theorem positions_ne (j : J) : W.w j ≠ [] := by
  obtain ⟨p, hp⟩ := W.cycle.nonempty j
  exact List.ne_nil_of_mem ((W.cycle.mem j p).mpr hp)

private theorem liftLoop (j : J) (k : Fin (W.k j)) :
    ∃ h : C(I × I, G.space), (∀ t, h (t, 1) = h (t, 0)) ∧
      ∀ p u v, W.w j = u ++ p :: v → ∀ t s : I,
        (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
        h (1, s) = W.walk G (W.ends p k.val) t := by
  let d (a : E × Bool) : C(I × I, G.space) :=
    ⟨fun z => W.walk G a z.2, by
      rcases a with ⟨e, _|_⟩
      · exact (G.path e).continuous.comp (unitInterval.continuous_symm.comp continuous_snd)
      · exact (G.path e).continuous.comp continuous_snd⟩
  let f (p : R) := d (W.ends p k.val)
  have join (u : List R) (p q : R) (v : List R) (word : W.w j = u ++ q :: p :: v) (t : I) :
      f p (t, 1) = f q (t, 0) := by
    have eq := W.cycle.order j p (u ++ [q]) v (by rw [word, List.append_assoc]; rfl)
    rw [← List.append_assoc, List.getLast?_concat] at eq
    have own := (W.cycle.mem j p).mp (by simp [word])
    rw [← show W.cycle.next p = q from eq]
    exact W.walk_join G p k.val (by rw [own]; exact k.isLt)
  obtain ⟨h, val⟩ := glueIntervals (W.w j) (W.positions_ne j) f join
  refine ⟨h, ?_, fun p u v w t s => val u p v w 1 s t⟩
  intro t
  obtain ⟨a, v, w⟩ := List.exists_cons_of_ne_nil (W.positions_ne j)
  obtain ⟨x, hx⟩ := ((W.cycle.adjacent j a [] v w).resolve_left (by simp)).2
  have own := (W.cycle.mem j a).mp (by simp [w])
  rw [val [] a v w t 1 1 (by simp [w]), val x _ [] (w.trans hx) t 0 0 (by simp)]
  exact W.walk_join G a k.val (by rw [own]; exact k.isLt)

/-- Read each lift of each word as a closed graph loop indexed by its disk. -/
theorem loops :
    ∃ f : K → C(I × I, G.space), (∀ i t, f i (t, 1) = f i (t, 0)) ∧
      ∀ j (k : Fin (W.k j)) p u v, W.w j = u ++ p :: v → ∀ t s : I,
        (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
        f (W.face ⟨j, k⟩) (1, s) = W.walk G (W.ends p k.val) t := by
  choose h closed val using fun q : Σ j, Fin (W.k j) => W.liftLoop G q.1 q.2
  refine ⟨fun i => h (W.face.symm i), fun i => closed _, ?_⟩
  intro j k p u v word t s time
  change h (W.face.symm (W.face ⟨j, k⟩)) (1, s) = _
  rw [W.face.symm_apply_apply]
  exact val ⟨j, k⟩ p u v word t s time

end WhiteheadDirect.Plan
