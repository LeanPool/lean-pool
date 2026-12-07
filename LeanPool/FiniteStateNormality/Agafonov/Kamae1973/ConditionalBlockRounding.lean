/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SupportPreservingRounding
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import Mathlib.Tactic.FieldSimp

/-!
# Conditional laws and rounded joint tables

Conditional fibers of a finite joint law are rounded to integer tables while
preserving the observed second-coordinate counts and the designated support.
This is the conditional rounding step in the finite block-painting proof of
Kamae (1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- The conditional first-coordinate law over a fixed second coordinate, with a
point mass at the correction coordinate when the second marginal vanishes. -/
noncomputable def conditionalFirstLaw {U V : Type*}
 [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (v : V) (u : U) : ℝ :=
  if second v = 0 then
    if u = uZero then 1 else 0
  else
    π (u, v) / second v

/-- The support-preserving rounded count in one observed second-coordinate
fiber. -/
noncomputable def conditionalRoundedCount {U V : Type*}
    [Fintype U] [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (observedCount : V → ℕ) (u : U) (v : V) : ℕ :=
  roundedCount uZero (observedCount v)
    (conditionalFirstLaw π second uZero v) u

/-- The joint law obtained by normalizing the conditional rounded table by its
total number of observed blocks. -/
noncomputable def conditionalRoundedLaw {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (observedCount : V → ℕ) (total : ℕ) : U × V → ℝ :=
  fun z => (conditionalRoundedCount π second uZero observedCount z.1 z.2 : ℝ) /
    (total : ℝ)

private theorem sum_first_eq_second {U V : Type*}
    [Fintype U]
    (π : U × V → ℝ) (second : V → ℝ)
    (hsnd : finiteSndMarginal π = second) (v : V) :
    (∑ u : U, π (u, v)) = second v := by
  change finiteSndMarginal π v = second v
  exact congrFun hsnd v

private theorem joint_eq_zero_of_second_eq_zero {U V : Type*}
    [Fintype U]
    (π : U × V → ℝ) (second : V → ℝ)
    (hπ0 : ∀ z, 0 ≤ π z)
    (hsnd : finiteSndMarginal π = second)
    (v : V) (hv : second v = 0) (u : U) :
    π (u, v) = 0 := by
  classical
  apply le_antisymm
  · calc
      π (u, v) ≤ ∑ a : U, π (a, v) :=
        Finset.single_le_sum
          (f := fun a : U => π (a, v))
          (fun a _ => hπ0 (a, v)) (Finset.mem_univ u)
      _ = second v := sum_first_eq_second π second hsnd v
      _ = 0 := hv
  · exact hπ0 (u, v)

/-- Each conditional fiber has total mass one, including zero-marginal fibers.
This is the conditional normalization used in the repaired rounding step of
Kamae (1973), Theorem 3, p. 139. -/
theorem conditionalFirstLaw_sum_eq_one {U V : Type*}
    [Fintype U] [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (_hπ0 : ∀ z, 0 ≤ π z)
    (hsnd : finiteSndMarginal π = second) (v : V) :
    ∑ u, conditionalFirstLaw π second uZero v u = 1 := by
  classical
  by_cases hv : second v = 0
  · simp [conditionalFirstLaw, hv]
  · have hsum : (∑ u : U, π (u, v)) = second v :=
      sum_first_eq_second π second hsnd v
    calc
      (∑ u, conditionalFirstLaw π second uZero v u) =
          ∑ u : U, π (u, v) / second v := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [conditionalFirstLaw, ite_eq_right hv]
      _ = (∑ u : U, π (u, v)) * (second v)⁻¹ := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      _ = second v * (second v)⁻¹ := by rw [hsum]
      _ = 1 := mul_inv_cancel₀ hv

/-- Conditional fibers are nonnegative, including the zero-marginal point-mass
case in the block-painting construction of Kamae (1973), Theorem 3, p. 139. -/
theorem conditionalFirstLaw_nonneg {U V : Type*}
    [Fintype U] [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (hπ0 : ∀ z, 0 ≤ π z)
    (hsnd : finiteSndMarginal π = second) :
    ∀ v u, 0 ≤ conditionalFirstLaw π second uZero v u := by
  classical
  intro v u
  by_cases hv : second v = 0
  · simp only [conditionalFirstLaw, hv, ite_true]
    split_ifs <;> norm_num
  · have hsecond : 0 ≤ second v := by
      rw [← sum_first_eq_second π second hsnd v]
      exact Finset.sum_nonneg fun a _ => hπ0 (a, v)
    simp only [conditionalFirstLaw, ite_eq_right hv]
    exact div_nonneg (hπ0 (u, v)) hsecond

/-- If the original joint law is supported on good first-coordinate words, every
conditional fiber vanishes outside that support; the zero-marginal fallback is
kept inside the support by the designated correction word. -/
theorem conditionalFirstLaw_support {U V : Type*}
 [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (good : U → Prop) (huZero : good uZero)
    (hsupport : ∀ u v, π (u, v) ≠ 0 → good u) :
    ∀ v u, ¬ good u → conditionalFirstLaw π second uZero v u = 0 := by
  classical
  intro v u hu
  by_cases hv : second v = 0
  · have hne : u ≠ uZero := by
      intro h
      subst u
      exact hu huZero
    simp [conditionalFirstLaw, hv, hne]
  · have hπ : π (u, v) = 0 := by
      by_contra hne
      exact hu (hsupport u v hne)
    simp [conditionalFirstLaw, hv, hπ]

/-- Rounding each conditional probability vector preserves the exact observed
count of its second-coordinate fiber. -/
theorem conditionalRoundedCount_sum {U V : Type*}
    [Fintype U] [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (observedCount : V → ℕ)
    (hπ0 : ∀ z, 0 ≤ π z)
    (hsnd : finiteSndMarginal π = second) (v : V) :
    ∑ u, conditionalRoundedCount π second uZero observedCount u v =
      observedCount v := by
  simpa only [conditionalRoundedCount] using
    roundedCount_sum uZero (observedCount v)
      (conditionalFirstLaw π second uZero v)
      (conditionalFirstLaw_nonneg π second uZero hπ0 hsnd v)
      (conditionalFirstLaw_sum_eq_one π second uZero hπ0 hsnd v)

private theorem second_mul_conditionalFirstLaw {U V : Type*}
    [Fintype U] [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (hπ0 : ∀ z, 0 ≤ π z)
    (hsnd : finiteSndMarginal π = second) (v : V) (u : U) :
    second v * conditionalFirstLaw π second uZero v u = π (u, v) := by
  by_cases hv : second v = 0
  · have hπ := joint_eq_zero_of_second_eq_zero π second hπ0 hsnd v hv u
    simp [conditionalFirstLaw, hv, hπ]
  · rw [conditionalFirstLaw, ite_eq_right hv, div_eq_mul_inv]
    calc
      second v * (π (u, v) * (second v)⁻¹) =
          π (u, v) * (second v * (second v)⁻¹) := by
        exact mul_left_comm _ _ _
      _ = π (u, v) := by rw [mul_inv_cancel₀ hv, mul_one]

private theorem scaled_lOne_sum {U : Type*} [Fintype U]
    (count : U → ℕ) (mass total : ℕ) (κ : U → ℝ)
    (htotal : 0 < total) :
    (∑ u : U,
      |(count u : ℝ) / (total : ℝ) -
        (mass : ℝ) / (total : ℝ) * κ u|) =
      (∑ u : U, |(count u : ℝ) - (mass : ℝ) * κ u|) /
        (total : ℝ) := by
  classical
  have htotalReal : 0 < (total : ℝ) := Nat.cast_pos.mpr htotal
  calc
    (∑ u : U,
        |(count u : ℝ) / (total : ℝ) -
          (mass : ℝ) / (total : ℝ) * κ u|) =
        ∑ u : U,
          |(count u : ℝ) - (mass : ℝ) * κ u| / (total : ℝ) := by
      apply Finset.sum_congr rfl
      intro u _
      have hmul :
          (mass : ℝ) / (total : ℝ) * κ u =
            ((mass : ℝ) * κ u) / (total : ℝ) := by
        simp only [div_eq_mul_inv]
        calc
          ((mass : ℝ) * (total : ℝ)⁻¹) * κ u =
              (mass : ℝ) * ((total : ℝ)⁻¹ * κ u) :=
            mul_assoc _ _ _
          _ = (mass : ℝ) * (κ u * (total : ℝ)⁻¹) := by
            rw [mul_comm ((total : ℝ)⁻¹) (κ u)]
          _ = ((mass : ℝ) * κ u) * (total : ℝ)⁻¹ :=
            (mul_assoc _ _ _).symm
      have hratio :
          (count u : ℝ) / (total : ℝ) -
              (mass : ℝ) / (total : ℝ) * κ u =
            ((count u : ℝ) - (mass : ℝ) * κ u) / (total : ℝ) := by
        rw [hmul]
        exact (sub_div _ _ _).symm
      rw [hratio, abs_div, abs_of_pos htotalReal]
    _ = (∑ u : U, |(count u : ℝ) - (mass : ℝ) * κ u|) /
        (total : ℝ) := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]

private theorem sum_abs_scaled_difference {U : Type*} [Fintype U]
    (κ : U → ℝ) (hκ0 : ∀ u, 0 ≤ κ u) (hκ1 : ∑ u, κ u = 1)
    (a b : ℝ) :
    (∑ u : U, |a * κ u - b * κ u|) = |a - b| := by
  classical
  calc
    (∑ u : U, |a * κ u - b * κ u|) =
        ∑ u : U, κ u * |a - b| := by
      apply Finset.sum_congr rfl
      intro u _
      have hfactor : a * κ u - b * κ u = κ u * (a - b) := by
        calc
          a * κ u - b * κ u = (a - b) * κ u :=
            (sub_mul a b (κ u)).symm
          _ = κ u * (a - b) := mul_comm _ _
      rw [hfactor, abs_mul, abs_of_nonneg (hκ0 u)]
    _ = (∑ u : U, κ u) * |a - b| := by
      rw [Finset.sum_mul]
    _ = |a - b| := by rw [hκ1, one_mul]

/-- The normalized rounded joint table is within the aggregate conditional
rounding error from the observed conditional mixture.  This is the quantitative
conditional-rounding estimate in Kamae (1973), Theorem 3, p. 139. -/
theorem conditionalRoundedLaw_lOne {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U]
    (π : U × V → ℝ) (second : V → ℝ) (uZero : U)
    (observedCount : V → ℕ) {total : ℕ} (htotal : 0 < total)
    (hcount : ∑ v, observedCount v = total)
    (hπ0 : ∀ z, 0 ≤ π z)
    (hsnd : finiteSndMarginal π = second) :
    finiteLOne (conditionalRoundedLaw π second uZero observedCount total)
        (fun z =>
          (observedCount z.2 : ℝ) / (total : ℝ) *
            conditionalFirstLaw π second uZero z.2 z.1) <
      2 * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) /
        (total : ℝ) := by
  classical
  have hVnonempty : (Finset.univ : Finset V).Nonempty := by
    by_contra hV
    have huniv : (Finset.univ : Finset V) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hV
    have hsumzero : (∑ v : V, observedCount v) = 0 := by
      rw [huniv]
      simp
    have htotalzero : total = 0 := by
      rw [← hcount, hsumzero]
    exact (Nat.ne_of_gt htotal) htotalzero
  have hraw (v : V) :
      (∑ u : U,
        |(conditionalRoundedCount π second uZero observedCount u v : ℝ) -
          (observedCount v : ℝ) *
            conditionalFirstLaw π second uZero v u|) <
        2 * (Fintype.card U : ℝ) := by
    simpa only [conditionalRoundedCount] using
      roundedCount_lOne_error uZero (observedCount v)
        (conditionalFirstLaw π second uZero v)
        (conditionalFirstLaw_nonneg π second uZero hπ0 hsnd v)
        (conditionalFirstLaw_sum_eq_one π second uZero hπ0 hsnd v)
  have hsumraw :
      (∑ v : V, ∑ u : U,
        |(conditionalRoundedCount π second uZero observedCount u v : ℝ) -
          (observedCount v : ℝ) *
            conditionalFirstLaw π second uZero v u|) <
        ∑ _v : V, 2 * (Fintype.card U : ℝ) := by
    exact Finset.sum_lt_sum_of_nonempty hVnonempty (fun v _ => hraw v)
  have hconst :
      (∑ _v : V, 2 * (Fintype.card U : ℝ)) =
        2 * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) := by
    simp [mul_left_comm, mul_comm]
  have hrawbound :
      (∑ v : V, ∑ u : U,
        |(conditionalRoundedCount π second uZero observedCount u v : ℝ) -
          (observedCount v : ℝ) *
            conditionalFirstLaw π second uZero v u|) <
        2 * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) := by
    calc
      (∑ v : V, ∑ u : U,
          |(conditionalRoundedCount π second uZero observedCount u v : ℝ) -
            (observedCount v : ℝ) *
              conditionalFirstLaw π second uZero v u|) <
          ∑ _v : V, 2 * (Fintype.card U : ℝ) := hsumraw
      _ = 2 * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) := hconst
  have hlhs :
      finiteLOne (conditionalRoundedLaw π second uZero observedCount total)
          (fun z =>
            (observedCount z.2 : ℝ) / (total : ℝ) *
              conditionalFirstLaw π second uZero z.2 z.1) =
        (∑ v : V, ∑ u : U,
          |(conditionalRoundedCount π second uZero observedCount u v : ℝ) -
            (observedCount v : ℝ) *
              conditionalFirstLaw π second uZero v u|) /
          (total : ℝ) := by
    unfold finiteLOne conditionalRoundedLaw
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      (∑ v : V, ∑ u : U,
          |(conditionalRoundedCount π second uZero observedCount u v : ℝ) /
                (total : ℝ) -
            (observedCount v : ℝ) / (total : ℝ) *
              conditionalFirstLaw π second uZero v u|) =
          ∑ v : V,
            (∑ u : U,
              |(conditionalRoundedCount π second uZero observedCount u v : ℝ) -
                (observedCount v : ℝ) *
                  conditionalFirstLaw π second uZero v u|) /
              (total : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        exact scaled_lOne_sum
          (fun u => conditionalRoundedCount π second uZero observedCount u v)
          (observedCount v) total
          (conditionalFirstLaw π second uZero v) htotal
      _ = (∑ v : V, ∑ u : U,
            |(conditionalRoundedCount π second uZero observedCount u v : ℝ) -
              (observedCount v : ℝ) *
                conditionalFirstLaw π second uZero v u|) /
            (total : ℝ) := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
  rw [hlhs]
  exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr htotal)).2 hrawbound

/-- Replacing the second marginal by a nonnegative array changes the associated
conditional mixture by exactly the second-coordinate finite `L¹` distance. -/
theorem conditionalMixture_lOne_eq {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U]
    (π : U × V → ℝ) (second ρ : V → ℝ) (uZero : U)
    (hπ0 : ∀ z, 0 ≤ π z) (_hρ0 : ∀ v, 0 ≤ ρ v)
    (hsnd : finiteSndMarginal π = second) :
    finiteLOne
        (fun z => ρ z.2 * conditionalFirstLaw π second uZero z.2 z.1)
        π =
      finiteLOne ρ second := by
  classical
  unfold finiteLOne
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hκ0 : ∀ u, 0 ≤ conditionalFirstLaw π second uZero v u :=
    conditionalFirstLaw_nonneg π second uZero hπ0 hsnd v
  have hκ1 : ∑ u, conditionalFirstLaw π second uZero v u = 1 :=
    conditionalFirstLaw_sum_eq_one π second uZero hπ0 hsnd v
  calc
    (∑ u : U,
        |ρ v * conditionalFirstLaw π second uZero v u - π (u, v)|) =
        ∑ u : U,
          |ρ v * conditionalFirstLaw π second uZero v u -
            second v * conditionalFirstLaw π second uZero v u| := by
      apply Finset.sum_congr rfl
      intro u _
      rw [second_mul_conditionalFirstLaw π second uZero hπ0 hsnd v u]
    _ = |ρ v - second v| :=
      sum_abs_scaled_difference
        (conditionalFirstLaw π second uZero v) hκ0 hκ1 (ρ v) (second v)

end

end Agafonov.Kamae1973
