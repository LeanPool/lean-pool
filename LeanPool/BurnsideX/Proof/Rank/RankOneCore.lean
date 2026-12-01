/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneClosure
public import LeanPool.BurnsideX.Proof.Rank.RankOneGluing
public import LeanPool.BurnsideX.Proof.Relators.SmallCancellation
public import LeanPool.BurnsideX.Proof.Relators.Stability
public import LeanPool.BurnsideX.Proof.Rank.RankOnePowerShape

/-!
# Assembly of the rank-one Core from its product triangles

Every other field is supplied by an independently proved rank-one theorem.
This conditional assembly does not assert existence of the missing triangles.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The selected product triangles are the only remaining input to the
rank-one Core assembly. No rank-one power theorem is used here. -/
theorem rankCoreHypotheses_one_of_triangle (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n) (hbound : 491 ≤ n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hzero : RankCoreHypotheses m n 0 triangles)
    (htriangle : ∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
      let (p, q, X, d₁, d₂, d₃) := triangles 1 A B
      TriangleRealizes n 1 A B p q X d₁ d₂ d₃ ∧
        (let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles 0 A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))) :
    RankCoreHypotheses m n 1 triangles := by
  have hprev : ∀ j, j ≤ 1 - 1 → RankCoreHypotheses m n j triangles := by
    intro j hj
    have hjzero : j = 0 := by omega
    subst j
    exact hzero
  refine {
    image := rankOne_image m n hn
    nested := ?_
    rel_inv := relators_inv_of_core n 1 (by omega) (by omega) hprev
    rel_rotate := relators_rotate_of_core m n hm hn hbound 1 (by omega) hprev
    rel_disjoint := ?_
    rel_zero := ?_
    rel_power := ?_
    immediate := ?_
    boundary_immediate := fun _ x _ =>
      rankOne_mem_canonicalWords_of_boundary_bounds hn
        ((Nat.le_add_right 360 123).trans ((Nat.le_add_right 483 8).trans hbound)) x
    smallCancellation := relators_smallCancellation_of_core m n hm hn hbound 1 hprev
    fixed := rankOne_fixed n hn
    inv := rankOne_inv n hn
    classify := rankOne_classify n hn
    subword_ne_one := rankOne_subword_ne_one n hn
    triangle := ?_
    triangle_zero := ?_
    extend := rankOne_extend n hn
    prefix_triangle := rankOne_prefix_triangle n hn }
  · intro _ x _
    rw [canonicalWords_zero]
    exact Set.mem_univ x
  · intro i hi
    exact relators_disjoint_of_lt n (by omega) i 1 hi
  · intro hzeroone
    omega
  · intro _ x hx
    exact relator_exists_primitive_root n 1 (by omega) (by omega) x hx
  · intro _ x _ hsmall
    exact rankOne_immediate n hn x hsmall
  · intro A hA B hB
    exact ⟨(htriangle A hA B hB).1, fun _ => (htriangle A hA B hB).2⟩
  · intro hzeroone
    omega

/-- The rank-one power theorem is added after Core construction, keeping the
simultaneous induction free of a same-rank IH 13 dependency. -/
theorem rankHypotheses_one_of_core (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hzero : RankCoreHypotheses m n 0 triangles)
    (hone : RankCoreHypotheses m n 1 triangles) : RankHypotheses m n 1 triangles := by
  refine ⟨hone, rankOne_powers_of_core m n hm hn hbound (triangles := triangles) ?_⟩
  intro j hj
  by_cases hjzero : j = 0
  · subst j
    exact hzero
  · have hjone : j = 1 := by omega
    subst j
    exact hone

end BurnsideX.Proof
