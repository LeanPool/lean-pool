/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicBlockRegrouping

/-! # Continuum dyadic pair regrouping -/

@[expose] public section

namespace PathLaws.DL

/-- Restriction of the augmented fine path to even sites, for the finite path
sum in DOV `L:landscape-S`. -/
theorem continuumFinitePath_even_sites {m : ℕ} (x y : ℝ)
    (z : Fin (2 * m + 1) → ℝ) (i : Fin (m + 2)) :
    (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ)
        ⟨2 * i.val, by omega⟩ =
      (Fin.cons x (Fin.snoc (fun j : Fin m => z ⟨2 * j.val + 1, by omega⟩) y) : Fin (m + 2) → ℝ) i
        := by
  -- Separate the initial endpoint, the final endpoint, and interior sites.
  apply Fin.cases (motive := fun i =>
    (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ)
        ⟨2 * i.val, by omega⟩ =
      (Fin.cons x (Fin.snoc (fun j : Fin m => z ⟨2 * j.val + 1, by omega⟩) y) : Fin (m + 2) → ℝ) i)
  · simp
  intro k
  apply Fin.lastCases (motive := fun k =>
    (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ)
        ⟨2 * (Fin.succ k).val, by omega⟩ =
      (Fin.cons x (Fin.snoc (fun j : Fin m => z ⟨2 * j.val + 1, by omega⟩) y) : Fin (m + 2)
        → ℝ) (Fin.succ k))
  · have h : (⟨2 * (Fin.succ (Fin.last m)).val, by omega⟩ : Fin (2 * m + 3)) =
        Fin.succ (Fin.last (2 * m + 1)) := by ext; simp; omega
    rw [h, Fin.cons_succ, Fin.snoc_last, Fin.cons_succ, Fin.snoc_last]
  · intro j
    have h : (⟨2 * (Fin.succ j.castSucc).val, by omega⟩ : Fin (2 * m + 3)) =
        (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m + 1)).castSucc.succ := by
      ext; simp; omega
    rw [h, Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]

/-- Even and odd seam coordinates can be interleaved for the finite path sum
in DOV `L:landscape-S`. -/
theorem continuumFinitePath_interleave {m : ℕ} (u : Fin m → ℝ) (v : Fin (m + 1) → ℝ) :
    ∃ z : Fin (2 * m + 1) → ℝ,
      (∀ j : Fin m, z ⟨2 * j.val + 1, by omega⟩ = u j) ∧
      (∀ j : Fin (m + 1), z ⟨2 * j.val, by omega⟩ = v j) := by
  -- Even seam indices use v, and odd seam indices use u.
  let z : Fin (2 * m + 1) → ℝ := fun j =>
    if h : j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩
    else u ⟨j.val / 2, by omega⟩
  refine ⟨z, ?_, ?_⟩
  · intro j
    have h : (2 * j.val + 1) % 2 ≠ 0 := by omega
    simp only [z, h, ↓reduceDIte]
    apply congrArg; apply Fin.ext; simp; omega
  · intro j
    have h : (2 * j.val) % 2 = 0 := by omega
    simp only [z, h, ↓reduceDIte]
    apply congrArg; apply Fin.ext; simp

/-- Splitting a finite sum into adjacent pairs, used for the finite path sum
in DOV `L:landscape-S`. -/
theorem continuumFinite_sum_pairs {n : ℕ} (f : Fin (n * 2) → ℝ) :
    (∑ j, f j) = ∑ i : Fin n,
      (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  -- Reindex by a coarse edge and one of its two fine edges.
  rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [finProdFinEquiv]
  all_goals omega

/-- Pairing the adjacent fine edges in the finite path sum of DOV
`L:landscape-S`. -/
theorem continuumFinitePathSum_pairs {m : ℕ} (x y : ℝ)
    (f : Fin (2 * m + 2) → C(ℝ × ℝ, ℝ)) (z : Fin (2 * m + 1) → ℝ) :
    continuumFinitePathSum x y f z =
      ∑ i : Fin (m + 1),
        (f ⟨2 * i.val, by omega⟩
            ((Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ) ⟨2 * i.val, by omega⟩,
              z ⟨2 * i.val, by omega⟩) +
         f ⟨2 * i.val + 1, by omega⟩
            (z ⟨2 * i.val, by omega⟩,
              (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ) ⟨2 * (i.val + 1), by omega⟩)) := by
  -- Reindex the sum and identify the shared midpoint of each pair.
  let p : Fin (2 * m + 3) → ℝ := Fin.cons x (Fin.snoc z y)
  let F : Fin ((m + 1) * 2) → ℝ := fun i =>
    f ⟨i.val, by omega⟩ (p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩)
  have hsum : continuumFinitePathSum x y f z = ∑ i, F i := by
    unfold continuumFinitePathSum
    rw [← (finCongr (show (m + 1) * 2 = (2 * m + 1) + 1 by omega)).sum_comp]
    rfl
  rw [hsum, continuumFinite_sum_pairs]
  apply Finset.sum_congr rfl
  intro i _
  have hmid : p ⟨2 * i.val + 1, by omega⟩ = z ⟨2 * i.val, by omega⟩ := by
    have h : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 3)) =
        (⟨2 * i.val, by omega⟩ : Fin (2 * m + 1)).castSucc.succ := by ext; simp
    rw [h]
    simp only [p, Fin.cons_succ, Fin.snoc_castSucc]
  dsimp only [F]
  rw [hmid]
  congr 2

/-- The restriction-and-interleaving argument omitted in DOV
`L:landscape-S` combines the real-seam maximum displayed there with the
attained pair compositions from `P:geod-eqn`. -/
theorem continuumFinitePathSum_pair_regroup_of_max {m : ℕ} (x y : ℝ)
    (f : Fin (2 * m + 2) → C(ℝ × ℝ, ℝ))
    (g : Fin (m + 1) → C(ℝ × ℝ, ℝ)) (M : ℝ)
    (hpair : ∀ (i : Fin (m + 1)) (a b : ℝ),
      (∀ s, f ⟨2 * i.val, by omega⟩ (a, s) +
        f ⟨2 * i.val + 1, by omega⟩ (s, b) ≤ g i (a, b)) ∧
      ∃ s, f ⟨2 * i.val, by omega⟩ (a, s) +
        f ⟨2 * i.val + 1, by omega⟩ (s, b) = g i (a, b))
    (hmax : (∀ u : Fin m → ℝ, continuumFinitePathSum x y g u ≤ M) ∧
      ∃ u : Fin m → ℝ, continuumFinitePathSum x y g u = M) :
    ∃ z : Fin (2 * m + 1) → ℝ, continuumFinitePathSum x y f z = M ∧
      ∀ w, continuumFinitePathSum x y f w ≤ M := by
  classical
  let q (u : Fin m → ℝ) : Fin (m + 2) → ℝ := Fin.cons x (Fin.snoc u y)
  -- Restrict arbitrary fine seams and bound each pair by its coarse edge.
  have hbound (z : Fin (2 * m + 1) → ℝ) : continuumFinitePathSum x y f z ≤ M := by
    let u : Fin m → ℝ := fun j => z ⟨2 * j.val + 1, by omega⟩
    rw [continuumFinitePathSum_pairs]
    calc
      _ ≤ ∑ i : Fin (m + 1), g i (q u i.castSucc, q u i.succ) := by
        apply Finset.sum_le_sum
        intro i _
        have hl := continuumFinitePath_even_sites x y z i.castSucc
        have hr := continuumFinitePath_even_sites x y z i.succ
        change (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ) ⟨2 * i.val, by omega⟩ = q u
          i.castSucc at hl
        change (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ) ⟨2 * (i.val + 1), by omega⟩ = q u
          i.succ at hr
        rw [hl, hr]
        exact (hpair i _ _).1 _
      _ = continuumFinitePathSum x y g u := rfl
      _ ≤ M := hmax.1 u
  -- Select the maximizing coarse tuple and the attaining seams in each pair.
  obtain ⟨u, hu⟩ := hmax.2
  let v : Fin (m + 1) → ℝ := fun i => Classical.choose (hpair i (q u i.castSucc) (q u i.succ)).2
  have hv (i : Fin (m + 1)) :
      f ⟨2 * i.val, by omega⟩ (q u i.castSucc, v i) +
        f ⟨2 * i.val + 1, by omega⟩ (v i, q u i.succ) = g i (q u i.castSucc, q u i.succ) :=
    Classical.choose_spec (hpair i (q u i.castSucc) (q u i.succ)).2
  -- Interleave those seams and compare both augmented paths at even sites.
  obtain ⟨z, hzu, hzv⟩ := continuumFinitePath_interleave u v
  have hq (i : Fin (m + 2)) :
      (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ) ⟨2 * i.val, by omega⟩ = q u i := by
    rw [continuumFinitePath_even_sites]
    congr 2
    funext j
    exact hzu j
  refine ⟨z, ?_, hbound⟩
  rw [continuumFinitePathSum_pairs]
  calc
    _ = ∑ i : Fin (m + 1), g i (q u i.castSucc, q u i.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hl := hq i.castSucc
      have hr := hq i.succ
      change (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ) ⟨2 * i.val, by omega⟩ = q u
        i.castSucc at hl
      change (Fin.cons x (Fin.snoc z y) : Fin (2 * m + 3) → ℝ) ⟨2 * (i.val + 1), by omega⟩ = q u
        i.succ at hr
      rw [hl, hr, hzv i]
      exact hv i
    _ = continuumFinitePathSum x y g u := rfl
    _ = M := hu

/-- The attained real maxima agree by pair regrouping. The Lean argument
then uses continuity and density through
`continuumFiniteReconstruction_eq_of_max` to identify the rational-seam
reconstructions in the formalization of DOV `L:landscape-S`. -/
theorem continuumFiniteReconstruction_pair_regroup_of_max {m : ℕ} (x y : ℝ)
    (f : Fin (2 * m + 2) → C(ℝ × ℝ, ℝ))
    (g : Fin (m + 1) → C(ℝ × ℝ, ℝ)) (M : ℝ)
    (hpair : ∀ (i : Fin (m + 1)) (a b : ℝ),
      (∀ s, f ⟨2 * i.val, by omega⟩ (a, s) +
        f ⟨2 * i.val + 1, by omega⟩ (s, b) ≤ g i (a, b)) ∧
      ∃ s, f ⟨2 * i.val, by omega⟩ (a, s) +
        f ⟨2 * i.val + 1, by omega⟩ (s, b) = g i (a, b))
    (hmax : (∀ u : Fin m → ℝ, continuumFinitePathSum x y g u ≤ M) ∧
      ∃ u : Fin m → ℝ, continuumFinitePathSum x y g u = M) :
    continuumFiniteReconstruction x y f = continuumFiniteReconstruction x y g := by
  -- Apply the attained-maximum reconstruction identity to both path sums.
  obtain ⟨z, hz, hb⟩ := continuumFinitePathSum_pair_regroup_of_max x y f g M hpair hmax
  -- Use the original coarse maximizer for the second reconstruction.
  obtain ⟨u, hu⟩ := hmax.2
  have hf : ∀ w, continuumFinitePathSum x y f w ≤ continuumFinitePathSum x y f z := by
    intro w
    rw [hz]
    exact hb w
  have hg : ∀ w, continuumFinitePathSum x y g w ≤ continuumFinitePathSum x y g u := by
    intro w
    rw [hu]
    exact hmax.1 w
  rw [continuumFiniteReconstruction_eq_of_max x y f z hf,
    continuumFiniteReconstruction_eq_of_max x y g u hg, hz, hu]

end PathLaws.DL
