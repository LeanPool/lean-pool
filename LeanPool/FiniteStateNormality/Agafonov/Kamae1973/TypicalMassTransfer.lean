/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.TypicalWordMass
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy

/-!
# Transferring first-coordinate mass to typical words

Bad first-coordinate mass is removed separately in every second-coordinate
fiber and placed on one designated good first-coordinate word.  The operation
preserves the second marginal, is supported on good first coordinates, and
changes the joint law in finite `L¹` distance by exactly twice the removed
mass.  This is the mass-transfer step in Kamae (1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Total first-coordinate mass carried by words outside the good set.  This is
the bad typical-word mass in the finite transfer step of Kamae (1973),
Theorem 3, p. 139. -/
noncomputable def badFirstMass {U V : Type*}
    [Fintype U] [Fintype V]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good] : ℝ :=
  ∑ u ∈ (Finset.univ.filter fun u => ¬ good u),
    finiteFstMarginal p u

/-- Move every bad first-coordinate mass in each second-coordinate fiber to one
designated good coordinate.  This is the finite mass-transfer construction in
Kamae (1973), Theorem 3, p. 139. -/
noncomputable def moveMassToGood {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) : U × V → ℝ :=
  fun z =>
    if z.1 = uZero then
      p z + ∑ u ∈ (Finset.univ.filter fun u => ¬ good u), p (u, z.2)
    else if good z.1 then p z else 0

/-- Bad mass in one fixed second-coordinate fiber.  This is the fiberwise
quantity whose sum is `badFirstMass` in Kamae (1973), Theorem 3, p. 139. -/
private noncomputable def badFiberMass {U V : Type*}
    [Fintype U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (v : V) : ℝ :=
  ∑ u : U, if ¬ good u then p (u, v) else 0

/-- The filtered bad-fiber sum is the indicator form of `badFiberMass`. -/
private theorem filtered_bad_sum_eq_badFiberMass {U V : Type*}
    [Fintype U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (v : V) :
    (∑ u ∈ (Finset.univ.filter fun u => ¬ good u), p (u, v)) =
      badFiberMass p good v := by
  unfold badFiberMass
  simpa only using
    (Finset.sum_filter
      (s := (Finset.univ : Finset U))
      (p := fun u => ¬ good u)
      (f := fun u => p (u, v)))

/-- A nonnegative joint array has nonnegative bad mass in every fiber. -/
private theorem badFiberMass_nonneg {U V : Type*}
    [Fintype U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (hp0 : ∀ z, 0 ≤ p z) (v : V) :
    0 ≤ badFiberMass p good v := by
  unfold badFiberMass
  apply Finset.sum_nonneg
  intro u _
  by_cases hu : good u
  · simp [hu]
  · simpa [hu] using hp0 (u, v)

/-- Splitting a finite sum into good and bad coordinates recovers the full
sum.  This is the elementary partition identity behind the transfer. -/
private theorem sum_good_bad_split {U : Type*} [Fintype U]
    (good : U → Prop) [DecidablePred good] (f : U → ℝ) :
    (∑ u : U, if good u then f u else 0) +
        (∑ u : U, if ¬ good u then f u else 0) =
      ∑ u : U, f u := by
  calc
    (∑ u : U, if good u then f u else 0) +
        (∑ u : U, if ¬ good u then f u else 0) =
      ∑ u : U,
        ((if good u then f u else 0) +
          if ¬ good u then f u else 0) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ u : U, f u := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : good u <;> simp [hu]

/-- Total bad first-coordinate mass is the sum of the bad masses of the second
coordinate fibers. -/
private theorem badFirstMass_eq_sum_badFiberMass {U V : Type*}
    [Fintype U] [Fintype V]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good] :
    badFirstMass p good = ∑ v : V, badFiberMass p good v := by
  calc
    badFirstMass p good =
        ∑ u : U,
          if ¬ good u then finiteFstMarginal p u else 0 := by
      unfold badFirstMass
      simpa only using
        (Finset.sum_filter
          (s := (Finset.univ : Finset U))
          (p := fun u => ¬ good u)
          (f := fun u => finiteFstMarginal p u))
    _ = ∑ u : U, ∑ v : V,
          if ¬ good u then p (u, v) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      unfold finiteFstMarginal
      by_cases hu : good u <;> simp [hu]
    _ = ∑ v : V, ∑ u : U,
          if ¬ good u then p (u, v) else 0 := Finset.sum_comm
    _ = ∑ v : V, badFiberMass p good v := by
      apply Finset.sum_congr rfl
      intro v _
      rfl

/-- Pointwise, the transferred array is the original good part plus the bad
fiber mass at the designated coordinate. -/
private theorem moveMassToGood_eq_good_add_designated {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) (u : U) (v : V) :
    moveMassToGood p good uZero (u, v) =
      (if good u then p (u, v) else 0) +
        if u = uZero then badFiberMass p good v else 0 := by
  by_cases hu : u = uZero
  · subst u
    simp [moveMassToGood, huZero,
      filtered_bad_sum_eq_badFiberMass]
  · by_cases hgood : good u
    · simp [moveMassToGood, hu, hgood]
    · simp [moveMassToGood, hu, hgood]

/-- In every second-coordinate fiber, moving bad mass preserves the total
fiber mass. -/
private theorem moveMassToGood_fiber_sum {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) (v : V) :
    (∑ u : U, moveMassToGood p good uZero (u, v)) =
      ∑ u : U, p (u, v) := by
  calc
    (∑ u : U, moveMassToGood p good uZero (u, v)) =
        ∑ u : U,
          ((if good u then p (u, v) else 0) +
            if u = uZero then badFiberMass p good v else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      exact moveMassToGood_eq_good_add_designated
        p good uZero huZero u v
    _ = (∑ u : U, if good u then p (u, v) else 0) +
        badFiberMass p good v := by
      rw [Finset.sum_add_distrib]
      simp
    _ = (∑ u : U, if good u then p (u, v) else 0) +
        (∑ u : U, if ¬ good u then p (u, v) else 0) := by
      rfl
    _ = ∑ u : U, p (u, v) :=
      sum_good_bad_split good (fun u => p (u, v))

/-- Moving mass to a designated good coordinate preserves nonnegativity.  This
is the positivity part of the mass-transfer step in Kamae (1973), Theorem 3,
p. 139. -/
theorem moveMassToGood_nonneg {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (hp0 : ∀ z, 0 ≤ p z) :
    ∀ z, 0 ≤ moveMassToGood p good uZero z := by
  intro z
  unfold moveMassToGood
  by_cases hz : z.1 = uZero
  · rw [ite_eq_left hz]
    exact add_nonneg (hp0 z)
      (Finset.sum_nonneg fun u _ => hp0 (u, z.2))
  · rw [ite_eq_right hz]
    by_cases hgood : good z.1
    · rw [ite_eq_left hgood]
      exact hp0 z
    · rw [ite_eq_right hgood]

/-- Moving bad first-coordinate mass fiberwise preserves total mass.  This is
the normalization identity in Kamae (1973), Theorem 3, p. 139. -/
theorem moveMassToGood_sum {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) :
    ∑ z, moveMassToGood p good uZero z = ∑ z, p z := by
  calc
    (∑ z : U × V, moveMassToGood p good uZero z) =
        ∑ u : U, ∑ v : V, moveMassToGood p good uZero (u, v) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ v : V, ∑ u : U,
        moveMassToGood p good uZero (u, v) := Finset.sum_comm
    _ = ∑ v : V, ∑ u : U, p (u, v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact moveMassToGood_fiber_sum p good uZero huZero v
    _ = ∑ u : U, ∑ v : V, p (u, v) := Finset.sum_comm
    _ = ∑ z : U × V, p z := by
      rw [Fintype.sum_prod_type]

/-- Moving mass only inside second-coordinate fibers preserves the second
marginal.  This is the marginal identity in Kamae (1973), Theorem 3, p. 139. -/
theorem moveMassToGood_snd {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) :
    finiteSndMarginal (moveMassToGood p good uZero) =
      finiteSndMarginal p := by
  funext v
  change (∑ u : U, moveMassToGood p good uZero (u, v)) =
    ∑ u : U, p (u, v)
  exact moveMassToGood_fiber_sum p good uZero huZero v

/-- The transferred array is supported only on good first coordinates.  This
is the support conclusion in Kamae (1973), Theorem 3, p. 139. -/
theorem moveMassToGood_support {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) (u : U) (v : V) :
    moveMassToGood p good uZero (u, v) ≠ 0 → good u := by
  intro hnonzero
  by_cases hu : u = uZero
  · subst u
    exact huZero
  · by_cases hgood : good u
    · exact hgood
    · exfalso
      apply hnonzero
      simp [moveMassToGood, hu, hgood]

/-- The absolute pointwise change is the added bad fiber mass at the designated
coordinate, zero at other good coordinates, and the removed original mass at
bad coordinates. -/
private theorem abs_moveMassToGood_sub_eq {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (hp0 : ∀ z, 0 ≤ p z) (u : U) (v : V) :
    |moveMassToGood p good uZero (u, v) - p (u, v)| =
      if u = uZero then badFiberMass p good v
      else if good u then 0 else p (u, v) := by
  by_cases hu : u = uZero
  · subst u
    have hbadNonneg := badFiberMass_nonneg p good hp0 v
    have hdifference :
        moveMassToGood p good uZero (uZero, v) - p (uZero, v) =
          badFiberMass p good v := by
      simp [moveMassToGood, filtered_bad_sum_eq_badFiberMass]
    rw [hdifference, abs_of_nonneg hbadNonneg]
    simp
  · by_cases hgood : good u
    · simp [moveMassToGood, hu, hgood]
    · have hpNonneg : 0 ≤ p (u, v) := hp0 (u, v)
      simp [moveMassToGood, hu, hgood, abs_of_nonneg hpNonneg]

/-- In one second-coordinate fiber, the total absolute change is twice its bad
mass. -/
private theorem abs_difference_fiber_sum {U V : Type*}
    [Fintype U] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) (hp0 : ∀ z, 0 ≤ p z)
    (v : V) :
    (∑ u : U,
      |moveMassToGood p good uZero (u, v) - p (u, v)|) =
      2 * badFiberMass p good v := by
  have hpoint (u : U) :
      |moveMassToGood p good uZero (u, v) - p (u, v)| =
        (if u = uZero then badFiberMass p good v else 0) +
          if ¬ good u then p (u, v) else 0 := by
    rw [abs_moveMassToGood_sub_eq p good uZero hp0 u v]
    by_cases hu : u = uZero
    · subst u
      simp [huZero]
    · by_cases hgood : good u
      · simp [hu, hgood]
      · simp [hu, hgood]
  calc
    (∑ u : U,
        |moveMassToGood p good uZero (u, v) - p (u, v)|) =
      ∑ u : U,
        ((if u = uZero then badFiberMass p good v else 0) +
          if ¬ good u then p (u, v) else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      exact hpoint u
    _ = badFiberMass p good v +
        (∑ u : U, if ¬ good u then p (u, v) else 0) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = badFiberMass p good v + badFiberMass p good v := by
      rfl
    _ = 2 * badFiberMass p good v := by
      rw [two_mul]

/-- The exact finite `L¹` change is twice the bad first-coordinate mass.  This
is the quantitative mass-transfer identity in Kamae (1973), Theorem 3,
p. 139. -/
theorem moveMassToGood_lOne_eq {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) (hp0 : ∀ z, 0 ≤ p z) :
    finiteLOne (moveMassToGood p good uZero) p =
      2 * badFirstMass p good := by
  unfold finiteLOne
  calc
    (∑ z : U × V,
        |moveMassToGood p good uZero z - p z|) =
      ∑ u : U, ∑ v : V,
        |moveMassToGood p good uZero (u, v) - p (u, v)| := by
      rw [Fintype.sum_prod_type]
    _ = ∑ v : V, ∑ u : U,
        |moveMassToGood p good uZero (u, v) - p (u, v)| :=
      Finset.sum_comm
    _ = ∑ v : V, 2 * badFiberMass p good v := by
      apply Finset.sum_congr rfl
      intro v _
      exact abs_difference_fiber_sum p good uZero huZero hp0 v
    _ = 2 * ∑ v : V, badFiberMass p good v := by
      rw [Finset.mul_sum]
    _ = 2 * badFirstMass p good := by
      rw [badFirstMass_eq_sum_badFiberMass]

/-- If the bad first-coordinate mass is at most `β`, the transfer changes the
joint array by at most `2β` in finite `L¹`.  This is the estimate used after
the typical-word bound in Kamae (1973), Theorem 3, p. 139. -/
theorem moveMassToGood_lOne_le {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U]
    (p : U × V → ℝ) (good : U → Prop) [DecidablePred good]
    (uZero : U) (huZero : good uZero) (hp0 : ∀ z, 0 ≤ p z)
    {β : ℝ} (hbad : badFirstMass p good ≤ β) :
    finiteLOne (moveMassToGood p good uZero) p ≤ 2 * β := by
  rw [moveMassToGood_lOne_eq p good uZero huZero hp0]
  exact mul_le_mul_of_nonneg_left hbad (by linarith)

end

end Agafonov.Kamae1973
