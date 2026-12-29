/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.SectorReadout.CoupledReadout

/-!
# Uniform fixed-mean stability of open quadratic chains

In the declared quadratic model, the constant profile minimizes energy
among profiles of the same length and mean at every finite length precisely
when both `a` and `a + 4 * kappa` are nonnegative. The two tests arise from
long two-block and alternating profiles. The result transports to heavy-mass
coordinates. A threshold for a single prescribed length can be less restrictive.

PreparedStability's `sumDiffSq_le_four_sumSq` supplies the antecedent for the
four-times interface bound. Long chains of the two explicit forms give the
converse in the mean-constrained energy model.
-/

namespace LeanPool.SectorReadout

public section

private theorem profileLocal_append (f : Rat → Rat) (xs ys : List Rat) :
    profileLocal f (xs ++ ys) = profileLocal f xs + profileLocal f ys := by
  induction xs with
  | nil => simp [profileLocal, Rat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, profileLocal_cons, ih]
    grind

private theorem profileCoupling_cons_bound (m x : Rat) (ys : List Rat) :
    profileCoupling (x :: ys) ≤ 2 * (x - m) ^ 2 + 4 * profileFluctSq m ys := by
  match ys with
  | [] =>
    have := sq_nonneg_rat (x - m)
    rw [profileCoupling_singleton, profileFluctSq_nil]
    grind
  | y :: ys =>
    have tail := profileCoupling_cons_bound m y ys
    have sumSq := sq_nonneg_rat (x + y - 2 * m)
    rw [profileCoupling_cons_cons, profileFluctSq_cons]
    grind

/-- The open-chain interface sum is at most four times the sum of squared fluctuations. -/
theorem profileCoupling_le_four_fluctuations (m : Rat) (ys : List Rat) :
    profileCoupling ys ≤ 4 * profileFluctSq m ys := by
  cases ys with
  | nil => rw [profileCoupling_nil, profileFluctSq_nil]; grind
  | cons x xs =>
    have bound := profileCoupling_cons_bound m x xs
    have square := sq_nonneg_rat (x - m)
    rw [profileFluctSq_cons]
    grind

private theorem profileCoupling_replicate_prefix (a b : Rat) (n : Nat) (ys : List Rat) :
    profileCoupling (List.replicate (n + 1) a ++ b :: ys) =
      (b - a) ^ 2 + profileCoupling (b :: ys) := by
  induction n with
  | zero => simp [List.replicate, profileCoupling_cons_cons]
  | succ n ih =>
    have expanded :
        List.replicate (n + 2) a ++ b :: ys =
          a :: a :: (List.replicate n a ++ b :: ys) := by
      simp only [List.replicate_succ, List.cons_append]
    rw [expanded, profileCoupling_cons_cons]
    rw [List.replicate_succ, List.cons_append] at ih
    rw [ih]
    grind

private def twoBlocks (n : Nat) : List Rat :=
  List.replicate (n + 1) 1 ++ List.replicate (n + 1) (-1)

private theorem twoBlocks_sums (n : Nat) :
    profileTotal (twoBlocks n) = 0 ∧
      profileSq (twoBlocks n) = 2 * ((n : Rat) + 1) ∧
      profileCoupling (twoBlocks n) = 4 := by
  have couple : profileCoupling (twoBlocks n) =
      ((-1 : Rat) - 1) ^ 2 + profileCoupling (List.replicate (n + 1) (-1)) := by
    have hb : List.replicate (n + 1) (-1 : Rat) = -1 :: List.replicate n (-1) :=
      List.replicate_succ
    unfold twoBlocks
    rw [hb]
    exact profileCoupling_replicate_prefix 1 (-1) n _
  rw [profileCoupling_replicate] at couple
  refine ⟨?_, ?_, by grind⟩
  · simp only [twoBlocks, profileTotal, profileLocal_append, profileLocal_replicate, id_eq]
    grind
  · simp only [twoBlocks, profileSq, profileLocal_append, profileLocal_replicate]
    grind

private def alternating : Nat → List Rat
  | 0 => []
  | n + 1 => 1 :: -1 :: alternating n

private theorem alternating_sums (n : Nat) :
    profileTotal (alternating n) = 0 ∧ profileSq (alternating n) = 2 * (n : Rat) := by
  induction n with
  | zero => simp [alternating, profileTotal, profileSq, profileLocal]
  | succ n ih =>
    simp only [alternating, profileTotal_cons, profileSq_cons, ih.1, ih.2]
    grind

private theorem alternating_interfaces (n : Nat) :
    profileCoupling (alternating (n + 1)) = 8 * (n : Rat) + 4 := by
  induction n with
  | zero => simp [alternating, profileCoupling_cons_cons, profileCoupling_singleton] <;> grind
  | succ n ih =>
    rw [show alternating (n + 2) = 1 :: -1 :: 1 :: -1 :: alternating n from rfl]
    rw [profileCoupling_cons_cons, profileCoupling_cons_cons]
    change ((-1 : Rat) - 1) ^ 2 + (((1 : Rat) - -1) ^ 2 +
      profileCoupling (alternating (n + 1))) = _
    rw [ih]
    grind

private theorem coeff_nonneg_of_nat_tests {a b : Rat}
    (h : ∀ n : Nat, 0 ≤ a * (n : Rat) + b) : 0 ≤ a := by
  apply Classical.byContradiction
  intro hn
  let target := b / (-a)
  let n := target.ceil.toNat + 1
  have ceiling : target ≤ (target.ceil : Rat) := Rat.le_ceil
  have hcast : (target.ceil : Rat) ≤ (target.ceil.toNat : Rat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    exact Int.self_le_toNat _
  have hlt : b / (-a) < (n : Rat) := by
    unfold n
    grind
  have strict := (Rat.div_lt_iff (by grind : 0 < -a)).mp hlt
  have nonnegative := h n
  grind

private theorem profileTotal_shift (m : Rat) (ys : List Rat) :
    profileTotal (ys.map (fun x => x + m)) = profileTotal ys + (ys.length : Rat) * m := by
  induction ys with
  | nil => simp [profileTotal_nil] <;> grind
  | cons y ys ih =>
    simp only [List.map_cons, profileTotal_cons, ih, List.length_cons, Rat.natCast_add]
    grind

private theorem shifted_sub (m x y : Rat) :
    (x + m) - (y + m) = 1 * (x - y) := by
  grind

private theorem profileFluctSq_shift (m t : Rat) (ys : List Rat) :
    profileFluctSq (m + t) (ys.map (· + t)) = profileFluctSq m ys := by
  have h := profileFluctSq_map_of_sub (shifted_sub t) m ys
  have unit : (1 : Rat) ^ (2 : Nat) = 1 := by grind
  simpa only [unit, Rat.one_mul] using h

private theorem profileCoupling_shift (t : Rat) (ys : List Rat) :
    profileCoupling (ys.map (· + t)) = profileCoupling ys := by
  have h := profileCoupling_map_of_sub (shifted_sub t) ys
  have unit : (1 : Rat) ^ (2 : Nat) = 1 := by grind
  simpa only [unit, Rat.one_mul] using h

private theorem profileFluctSq_zero (ys : List Rat) : profileFluctSq 0 ys = profileSq ys := by
  have h : (fun y : Rat => (y - 0) ^ 2) = fun y => y ^ 2 := by
    funext y
    grind
  rw [profileFluctSq, profileSq, h]

private theorem stable_zero_mean_iff {a kappa : Rat} :
    (∀ ys : List Rat, profileTotal ys = 0 →
      0 ≤ (a / 2) * profileSq ys + (kappa / 2) * profileCoupling ys) ↔
      0 ≤ a ∧ 0 ≤ a + 4 * kappa := by
  constructor
  · intro stable
    constructor
    · apply coeff_nonneg_of_nat_tests (b := a + 2 * kappa)
      intro n
      obtain ⟨total, square, edge⟩ := twoBlocks_sums n
      have nonnegative := stable _ total
      rw [square, edge] at nonnegative
      grind
    · apply coeff_nonneg_of_nat_tests (b := a + 2 * kappa)
      intro n
      obtain ⟨total, square⟩ := alternating_sums (n + 1)
      have nonnegative := stable _ total
      rw [square, alternating_interfaces] at nonnegative
      grind
  · rintro ⟨ha, hfour⟩ ys _
    have hs : 0 ≤ profileSq ys := by
      rw [← profileFluctSq_zero]
      exact profileFluctSq_nonneg 0 ys
    by_cases hk : 0 ≤ kappa
    · have first := Rat.mul_nonneg (by grind : 0 ≤ a / 2) hs
      have second := Rat.mul_nonneg (by grind : 0 ≤ kappa / 2) (profileCoupling_nonneg ys)
      grind
    · have hbound := profileCoupling_le_four_fluctuations 0 ys
      rw [profileFluctSq_zero] at hbound
      have hedge := Rat.mul_le_mul_of_nonneg_left hbound (by grind : 0 ≤ -(kappa / 2))
      have hbalance := Rat.mul_nonneg (by grind : 0 ≤ (a + 4 * kappa) / 2) hs
      grind

/-- At each mean, constant heavy readouts minimize the quadratic energy uniformly
over all finite chain lengths exactly when both coefficient bounds hold. -/
theorem constant_readout_minimizes_all_lengths_iff (a b c kappa m : Rat) :
    (∀ ys : List Rat, profileTotal ys = (ys.length : Rat) * m →
      profileEnergy (wellA a b c) (kappaA kappa) (List.replicate ys.length (sectorA m))
        ≤ profileEnergy (wellA a b c) (kappaA kappa) (ys.map sectorA)) ↔
      0 ≤ a ∧ 0 ≤ a + 4 * kappa := by
  rw [← stable_zero_mean_iff]
  constructor
  · intro stable xs hx
    let ys := xs.map (fun x => x + m)
    have total : profileTotal ys = (ys.length : Rat) * m := by
      simp [ys, profileTotal_shift, hx] <;> grind
    have difference := readout_energy_difference (a := a) (b := b) (c := c) (kappa := kappa) rfl total
    have square : profileFluctSq m ys = profileSq xs := by
      simpa only [ys, Rat.zero_add, profileFluctSq_zero] using profileFluctSq_shift 0 m xs
    have interface : profileCoupling ys = profileCoupling xs := profileCoupling_shift m xs
    rw [square, interface] at difference
    have nonnegative := stable ys total
    grind
  · intro stable ys total
    let xs := ys.map (fun x => x + (-m))
    have hx : profileTotal xs = 0 := by
      simp [xs, profileTotal_shift, total]
      grind
    have square : profileSq xs = profileFluctSq m ys := by
      simpa only [xs, Rat.add_neg_cancel, profileFluctSq_zero] using profileFluctSq_shift m (-m) ys
    have nonnegative := stable xs hx
    have interface : profileCoupling xs = profileCoupling ys := profileCoupling_shift (-m) ys
    rw [square, interface] at nonnegative
    have difference := readout_energy_difference (a := a) (b := b) (c := c) (kappa := kappa) rfl total
    grind

end

end LeanPool.SectorReadout
