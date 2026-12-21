/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumFiniteMetricReconstruction

/-! # Continuum dyadic block regrouping -/

@[expose] public section

namespace PathLaws.DL

/-- The seam and the two child tuples can be joined into a fine tuple, as in
DOV `L:landscape-S`. -/
theorem continuumFinitePathSum_join_seams {a b : ℕ} (s : ℝ)
    (l : Fin a → ℝ) (r : Fin b → ℝ) :
    ∃ z : Fin (a + b + 1) → ℝ,
      z = Fin.append l (Fin.cons s r) ∧
      z ⟨a, by omega⟩ = s ∧
      (∀ i : Fin a, z ⟨i.val, by omega⟩ = l i) ∧
      (∀ i : Fin b, z ⟨a + 1 + i.val, by omega⟩ = r i) := by
  -- Insert the shared seam between the two child tuples.
  let z : Fin (a + b + 1) → ℝ :=
    fun i => Fin.append l (Fin.cons s r) ⟨i.val, by omega⟩
  refine ⟨z, rfl, ?_, ?_, ?_⟩
  · change Fin.append l (Fin.cons s r) (Fin.natAdd a 0) = s
    simp only [Fin.append_right, Fin.cons_zero]
  · intro i
    exact Fin.append_left l (Fin.cons s r) i
  · intro i
    have hi : (⟨a + 1 + i.val, by omega⟩ : Fin (a + (b + 1))) =
        Fin.natAdd a i.succ := by ext; simp only [Fin.val_natAdd, Fin.val_succ]; omega
    change Fin.append l (Fin.cons s r) ⟨a + 1 + i.val, by omega⟩ = r i
    rw [hi, Fin.append_right, Fin.cons_succ]

/-- Splitting the finite path sum at an arbitrary interior seam, as in DOV
`L:landscape-S`. -/
theorem continuumFinitePathSum_split {a b : ℕ} (x y s : ℝ)
    (f : Fin ((a + (b + 1)) + 1) → C(ℝ × ℝ, ℝ))
    (l : Fin a → ℝ) (r : Fin b → ℝ) :
    continuumFinitePathSum x y f
        (Fin.append l (Fin.cons s r)) =
      continuumFinitePathSum x s
        (fun i => f (Fin.cast (by omega) (i.castAdd (b + 1)))) l +
      continuumFinitePathSum s y
        (fun i => f (Fin.cast (by omega) (Fin.natAdd (a + 1) i))) r := by
  -- The full augmented path agrees with each child path on its block.
  let p : Fin ((a + (b + 1)) + 2) → ℝ :=
    Fin.cons x (Fin.snoc (Fin.append l (Fin.cons s r)) y)
  let pL : Fin (a + 2) → ℝ := Fin.cons x (Fin.snoc l s)
  let pR : Fin (b + 2) → ℝ := Fin.cons s (Fin.snoc r y)
  have hleft (i : Fin (a + 2)) : p (Fin.cast (by omega) (i.castAdd (b + 1))) = pL i := by
    apply Fin.cases (motive := fun i => p (Fin.cast (by omega) (i.castAdd (b + 1))) = pL i)
    · have hi : (Fin.cast (by omega) (Fin.castAdd (b + 1) (0 : Fin (a + 2))) :
          Fin ((a + (b + 1)) + 2)) = 0 := by ext; simp
      simp [hi, p, pL]
    intro i
    apply Fin.lastCases (motive := fun i => p (Fin.cast (by omega) ((Fin.succ i).castAdd (b + 1))) =
      pL (Fin.succ i))
    · have hi : (Fin.cast (by omega) ((Fin.last (a + 1)).castAdd (b + 1)) :
          Fin ((a + (b + 1)) + 2)) =
          (Fin.natAdd a 0 : Fin (a + (b + 1))).castSucc.succ := by
        ext; simp
      change p _ = (Fin.cons x (Fin.snoc l s) : Fin (a + 2) → ℝ) (Fin.succ (Fin.last a))
      rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last]
      rw [hi]
      simp only [p, Fin.cons_succ, Fin.snoc_castSucc, Fin.append_right, Fin.cons_zero]
    intro i
    have hi : (Fin.cast (by omega) (i.castSucc.succ.castAdd (b + 1)) :
        Fin ((a + (b + 1)) + 2)) = (i.castAdd (b + 1)).castSucc.succ := by
      ext; simp
    simp [hi, p, pL, Fin.append_left]
  have hright (i : Fin (b + 2)) : p (Fin.cast (by omega) (Fin.natAdd (a + 1) i)) = pR i := by
    apply Fin.cases (motive := fun i => p (Fin.cast (by omega) (Fin.natAdd (a + 1) i)) = pR i)
    · have hi : (Fin.cast (by omega) (Fin.natAdd (a + 1) (0 : Fin (b + 2))) :
          Fin ((a + (b + 1)) + 2)) =
          (Fin.natAdd a 0 : Fin (a + (b + 1))).castSucc.succ := by
        ext; simp
      change p _ = s
      rw [hi]
      simp only [p, Fin.cons_succ, Fin.snoc_castSucc, Fin.append_right, Fin.cons_zero]
    intro i
    apply Fin.lastCases (motive := fun i =>
      p (Fin.cast (by omega) (Fin.natAdd (a + 1) (Fin.succ i))) = pR (Fin.succ i))
    · have hi : (Fin.cast (by omega) (Fin.natAdd (a + 1) (Fin.last (b + 1))) :
          Fin ((a + (b + 1)) + 2)) = Fin.last ((a + (b + 1)) + 1) := by
        ext; simp; omega
      change p _ = (Fin.cons s (Fin.snoc r y) : Fin (b + 2) → ℝ) (Fin.succ (Fin.last b))
      rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last]
      rw [hi]
      change (Fin.cons x (Fin.snoc (Fin.append l (Fin.cons s r)) y) :
        Fin ((a + (b + 1)) + 2) → ℝ)
        (Fin.succ (Fin.last (a + (b + 1)))) = y
      rw [Fin.cons_succ, Fin.snoc_last]
    intro i
    have hi : (Fin.cast (by omega) (Fin.natAdd (a + 1) i.castSucc.succ) :
        Fin ((a + (b + 1)) + 2)) = (Fin.natAdd a i.succ).castSucc.succ := by
      ext; simp; omega
    simp only [pR, Fin.cons_succ, Fin.snoc_castSucc]
    rw [hi]
    simp only [p, Fin.cons_succ, Fin.snoc_castSucc, Fin.append_right, Fin.cons_succ]
  -- Split the edge index sum and rewrite both restricted coordinate pairs.
  let hcount : (a + 1) + (b + 1) = (a + (b + 1)) + 1 := by omega
  let F : Fin ((a + (b + 1)) + 1) → ℝ :=
    fun i => f i (p i.castSucc, p i.succ)
  change (∑ i, F i) = _
  rw [← (finCongr hcount).sum_comp F, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change f _ (p _ , p _) = f _ (pL i.castSucc, pL i.succ)
    rw [← hleft i.castSucc, ← hleft i.succ]
    congr 2
  · apply Finset.sum_congr rfl
    intro i _
    change f _ (p _, p _) = f _ (pR i.castSucc, pR i.succ)
    rw [← hright i.castSucc, ← hright i.succ]
    congr 2

/-- The attained real-seam maximum displayed in DOV `L:landscape-S` regroups
over an arbitrary interior split. The passage displays the maximum principle;
this theorem supplies its omitted deterministic binary argument by gluing the
attaining child tuples and bounding every full tuple. -/
theorem continuumFinitePathSum_regroup_of_max {a b : ℕ} (x y : ℝ)
    (f : Fin ((a + (b + 1)) + 1) → C(ℝ × ℝ, ℝ))
    (L R : ℝ → ℝ) (M : ℝ)
    (hL : ∀ s, (∀ l : Fin a → ℝ,
      continuumFinitePathSum x s (fun i => f (Fin.cast (by omega) (i.castAdd (b + 1)))) l ≤ L s) ∧
      ∃ l : Fin a → ℝ,
        continuumFinitePathSum x s (fun i => f (Fin.cast (by omega) (i.castAdd (b + 1)))) l = L s)
    (hR : ∀ s, (∀ r : Fin b → ℝ,
      continuumFinitePathSum s y (fun i => f (Fin.cast (by omega) (Fin.natAdd (a + 1) i))) r ≤ R s)
        ∧
      ∃ r : Fin b → ℝ,
        continuumFinitePathSum s y (fun i => f (Fin.cast (by omega) (Fin.natAdd (a + 1) i))) r
          = R s)
    (hM : (∀ s, L s + R s ≤ M) ∧ ∃ s, L s + R s = M) :
    ∃ z : Fin (a + (b + 1)) → ℝ,
      continuumFinitePathSum x y f z = M ∧
      ∀ w, continuumFinitePathSum x y f w ≤ M := by
  -- Choose a maximizing seam and maximizing tuples for the two blocks.
  obtain ⟨s, hs⟩ := hM.2
  obtain ⟨l, hl⟩ := (hL s).2
  obtain ⟨r, hr⟩ := (hR s).2
  obtain ⟨z, htuple, hzseam, hzl, hzr⟩ := continuumFinitePathSum_join_seams s l r
  have hz : continuumFinitePathSum x y f z = M := by
    rw [htuple, continuumFinitePathSum_split, hl, hr, hs]
  -- Every full tuple decomposes into a seam and two child tuples.
  have hbound (w : Fin (a + (b + 1)) → ℝ) : continuumFinitePathSum x y f w ≤ M := by
    let wl : Fin a → ℝ := fun i => w (i.castAdd (b + 1))
    let wr : Fin (b + 1) → ℝ := fun i => w (Fin.natAdd a i)
    have hw : Fin.append wl (Fin.cons (wr 0) (Fin.tail wr)) = w := by
      rw [Fin.cons_self_tail]
      exact Fin.append_castAdd_natAdd
    rw [← hw, continuumFinitePathSum_split]
    exact le_trans (add_le_add ((hL (wr 0)).1 wl) ((hR (wr 0)).1 (Fin.tail wr))) (hM.1 _)
  exact ⟨z, hz, hbound⟩

/-- The real-seam maximum and its arbitrary binary regrouping are the argument
behind the displayed finite maximum in DOV `L:landscape-S`. Its identification
with the rational-seam reconstruction here is a Lean continuity-and-density
derivation via `continuumFiniteReconstruction_eq_of_max`. -/
theorem continuumFiniteReconstruction_regroup_of_max {a b : ℕ} (x y : ℝ)
    (f : Fin ((a + (b + 1)) + 1) → C(ℝ × ℝ, ℝ))
    (L R : ℝ → ℝ) (M : ℝ)
    (hL : ∀ s, (∀ l : Fin a → ℝ,
      continuumFinitePathSum x s (fun i => f (Fin.cast (by omega) (i.castAdd (b + 1)))) l ≤ L s) ∧
      ∃ l : Fin a → ℝ,
        continuumFinitePathSum x s (fun i => f (Fin.cast (by omega) (i.castAdd (b + 1)))) l = L s)
    (hR : ∀ s, (∀ r : Fin b → ℝ,
      continuumFinitePathSum s y (fun i => f (Fin.cast (by omega) (Fin.natAdd (a + 1) i))) r ≤ R s)
        ∧
      ∃ r : Fin b → ℝ,
        continuumFinitePathSum s y (fun i => f (Fin.cast (by omega) (Fin.natAdd (a + 1) i))) r
          = R s)
    (hM : (∀ s, L s + R s ≤ M) ∧ ∃ s, L s + R s = M) :
    continuumFiniteReconstruction x y f = M := by
  obtain ⟨z, hz, hbound⟩ := continuumFinitePathSum_regroup_of_max x y f L R M hL hR hM
  have hmax : ∀ w, continuumFinitePathSum x y f w ≤ continuumFinitePathSum x y f z := by
    intro w
    rw [hz]
    exact hbound w
  rw [continuumFiniteReconstruction_eq_of_max x y f z hmax, hz]


end PathLaws.DL
