/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-! # Finite extremal geodesics -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- Coordinatewise minima belong to the earlier simplex (DOV L:mono-path). -/
theorem min_mem {k : ℕ} (a b : TimeInterval)
    (ha : a.val.1 ≤ b.val.1) (u : jumpSimplex k a) (v : jumpSimplex k b) :
    (fun i => min (u.val i) (v.val i)) ∈ jumpSimplex k a := by
  -- Endpoint order bounds the minimum; weak monotonicity is preserved.
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    exact le_min (u.property.1.1 i) (ha.trans (v.property.1.1 i))
  · intro i
    exact (min_le_left _ _).trans (u.property.1.2 i)
  · intro i j hij
    exact min_le_min (u.property.2 hij) (v.property.2 hij)

/-- Coordinatewise maxima belong to the later simplex (DOV L:mono-path). -/
theorem max_mem {k : ℕ} (a b : TimeInterval)
    (hb : a.val.2 ≤ b.val.2) (u : jumpSimplex k a) (v : jumpSimplex k b) :
    (fun i => max (u.val i) (v.val i)) ∈ jumpSimplex k b := by
  -- Endpoint order bounds the maximum; weak monotonicity is preserved.
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    exact (v.property.1.1 i).trans (le_max_right _ _)
  · intro i
    exact max_le ((u.property.1.2 i).trans hb) (v.property.1.2 i)
  · intro i j hij
    exact max_le_max (u.property.2 hij) (v.property.2 hij)

/-- Sorting the jump times of two optimizers preserves optimality in their respective
ordered intervals (DOV Lemma 3.5, L:mono-path). -/
theorem sorted_optimizers {k : ℕ} (f : RowProfiles k) (a b : TimeInterval)
    (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2)
    (u : jumpSimplex k a) (v : jumpSimplex k b)
    (hu : pathLength f a u = lastPassage f a)
    (hv : pathLength f b v = lastPassage f b) :
    pathLength f a ⟨fun i => min (u.val i) (v.val i), min_mem a b ha u v⟩ =
        lastPassage f a ∧
      pathLength f b ⟨fun i => max (u.val i) (v.val i), max_mem a b hb u v⟩ =
        lastPassage f b := by
  let m : jumpSimplex k a := ⟨_, min_mem a b ha u v⟩
  let M : jumpSimplex k b := ⟨_, max_mem a b hb u v⟩
  -- Sorting each pair merely permutes the two gap summands.
  have hg : gapSum f m + gapSum f M = gapSum f u + gapSum f v := by
    unfold gapSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [m, M]
    rcases le_total (u.val i) (v.val i) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm]
  -- Endpoint constants are unchanged in aggregate, so the lengths sum equally.
  have he : pathLength f a m + pathLength f b M =
      pathLength f a u + pathLength f b v := by
    rw [pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux,
      pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux]
    linarith
  -- Both sorted lengths are bounded by their attained maxima.
  obtain ⟨x, hx, hmaxa⟩ := lastPassage_attained_ordinary f a
  obtain ⟨y, hy, hmaxb⟩ := lastPassage_attained_ordinary f b
  have hm := hmaxa m
  have hM := hmaxb M
  rw [hx] at hm
  rw [hy] at hM
  constructor <;> dsimp only [m, M] at * <;> linarith

/-- The maximizing jump tuples have simultaneous least and greatest members
(DOV Lemma 3.5, L:mono-path). -/
theorem exists_extremal_optimizers {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    ∃ l r : jumpSimplex k xy,
      pathLength f xy l = lastPassage f xy ∧
      pathLength f xy r = lastPassage f xy ∧
      ∀ t : jumpSimplex k xy, pathLength f xy t = lastPassage f xy →
        (∀ i, l.val i ≤ t.val i) ∧ (∀ i, t.val i ≤ r.val i) := by
  -- The optimizing fiber is a nonempty closed subset of the compact simplex.
  let : CompactSpace (jumpSimplex k xy) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary k xy)
  let S : Set (jumpSimplex k xy) := {t | pathLength f xy t = lastPassage f xy}
  have hc : IsCompact S :=
    (isClosed_eq (continuous_pathLength_ordinary f xy) continuous_const).isCompact
  obtain ⟨t, ht, _⟩ := lastPassage_attained_ordinary f xy
  have hn : S.Nonempty := ⟨t, ht⟩
  let F : jumpSimplex k xy → ℝ := fun t => ∑ i, t.val i
  have hF : Continuous F := continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp continuous_subtype_val)
  -- Minimize and maximize the sum of jump coordinates on this fiber.
  obtain ⟨l, hl, hmin⟩ := hc.exists_isMinOn hn hF.continuousOn
  obtain ⟨r, hr, hmax⟩ := hc.exists_isMaxOn hn hF.continuousOn
  refine ⟨l, r, hl, hr, ?_⟩
  intro u hu
  constructor
  -- A strict coordinate improvement would strictly improve the chosen sum.
  · intro i
    by_contra h
    have hlt : u.val i < l.val i := lt_of_not_ge h
    let m : jumpSimplex k xy := ⟨_, min_mem xy xy le_rfl l u⟩
    have hm : m ∈ S := (sorted_optimizers f xy xy le_rfl le_rfl l u hl hu).1
    have hs : F m < F l := by
      apply Finset.sum_lt_sum
      · intro j _
        exact min_le_left _ _
      · exact ⟨i, Finset.mem_univ _, by simpa [m, min_eq_right (le_of_lt hlt)] using hlt⟩
    exact (not_lt_of_ge (hmin hm)) hs
  · intro i
    by_contra h
    have hlt : r.val i < u.val i := lt_of_not_ge h
    let m : jumpSimplex k xy := ⟨_, max_mem xy xy le_rfl r u⟩
    have hm : m ∈ S := (sorted_optimizers f xy xy le_rfl le_rfl r u hr hu).2
    have hs : F r < F m := by
      apply Finset.sum_lt_sum
      · intro j _
        exact le_max_left _ _
      · exact ⟨i, Finset.mem_univ _, by simpa [m, max_eq_right (le_of_lt hlt)] using hlt⟩
    exact (not_lt_of_ge (hmax hm)) hs

/-- Least and greatest maximizing jump tuples are ordered as both endpoints
increase (DOV Lemma 3.5, L:mono-path). -/
theorem extremal_optimizers_mono {k : ℕ} (f : RowProfiles k) (a b : TimeInterval)
    (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2)
    (la ra : jumpSimplex k a) (lb rb : jumpSimplex k b)
    (hla : pathLength f a la = lastPassage f a)
    (hra : pathLength f a ra = lastPassage f a)
    (hlb : pathLength f b lb = lastPassage f b)
    (hrb : pathLength f b rb = lastPassage f b)
    (least_a : ∀ t : jumpSimplex k a, pathLength f a t = lastPassage f a →
      ∀ i, la.val i ≤ t.val i)
    (greatest_b : ∀ t : jumpSimplex k b, pathLength f b t = lastPassage f b →
      ∀ i, t.val i ≤ rb.val i) :
    (∀ i, la.val i ≤ lb.val i) ∧ (∀ i, ra.val i ≤ rb.val i) := by
  -- The earlier minimum is optimal, so it lies above the least earlier tuple.
  have hl := (sorted_optimizers f a b ha hb la lb hla hlb).1
  have hle := least_a ⟨_, min_mem a b ha la lb⟩ hl
  -- The later maximum is optimal, so it lies below the greatest later tuple.
  have hr := (sorted_optimizers f a b ha hb ra rb hra hrb).2
  have hge := greatest_b ⟨_, max_mem a b hb ra rb⟩ hr
  constructor
  · intro i
    exact (hle i).trans (min_le_right _ _)
  · intro i
    exact (le_max_left _ _).trans (hge i)

end PathLaws.DL

end
