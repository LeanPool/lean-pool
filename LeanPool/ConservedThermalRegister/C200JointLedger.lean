/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GridCoupling
public import LeanPool.ConservedThermalRegister.U3.OptimalInput

/-! # The direct-law table in the constructive decoder is the Shannon ledger's experiment -/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Patch.Array
open Finset U3 C200.Coding Jump

/-- The row at command zero, in raw report coordinates. The common unknown blank
is summed once. Each of the K endpoint noises is independently summed exactly once. -/
theorem grid_given {d k : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (y : Fin (k + 1) → G d) :
    (directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T) (shared 0 Fin.succ) y).toReal =
      givenWrite (chargeMass (thermalSite u T) d) 0 y :=
  by
  classical
  let w := thermalSite u T
  let p := integerCharge w d
  let V (z : Fin (k + 2) → G d) : ℝ≥0∞ :=
    if (fun i : Fin (k + 1) => z 0 - z i.succ) = y then 1 else 0
  have br (x : Fin d → Fin (k + 2) → ℤ) (i : Fin (k + 1)) :
    Q (shared 0 Fin.succ i ∘ x) = Q (fun j => x j 0) - Q (fun j => x j i.succ) :=
    by
    apply eq_sub_iff_add_eq.mpr
    rw [← Q_add]; congr 1; funext j
    change x j 0 - x j i.succ + x j i.succ = x j 0
    abel
  have table :
    directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T) (shared 0 Fin.succ) y =
      ∑ z : Fin (k + 2) → G d, (∏ i, p (z i)) * V z :=
    by
    rw [← column_charge_eval d (k + 2) w V]
    unfold directLaw epush; apply tsum_congr; intro x
    simp only [V, mul_ite, mul_one, mul_zero, br]
    rfl
  have law (a : G d) (z : Fin (k + 1) → G d) :
    (fun i => a - z i) = y ↔ z = (fun i => a - y i) :=
    by
    constructor
    · intro h; funext i; have t := congrFun h i
      change a - z i = y i at t
      exact eq_sub_of_add_eq (by rw [← t]; abel)
    · intro h; subst z; funext i; exact sub_sub_cancel a (y i)
  have red (a : G d) :
    (∑ z : Fin (k + 1) → G d,
        (∏ i, p (Fin.cons (α := fun _ : Fin (k + 2) => G d) a z i)) * V (Fin.cons a z)) =
      p a * ∏ i, p (a - y i) :=
    by
    simp only [V, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, law, mul_ite, mul_one,
      mul_zero]
    simp
  have PF (a : G d) : p a ≠ ⊤ :=
    finite_atom p (integerCharge_norm w (thermalSite_norm u hT) d) a
  rw [table, ←
    (Fin.consEquiv (fun _ : Fin (k + 2) => G d)).sum_comp (fun z => (∏ i, p (z i)) * V z),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  rw [show
      (∑ a : G d,
          ∑ z : Fin (k + 1) → G d,
            (∏ i, p (Fin.cons (α := fun _ : Fin (k + 2) => G d) a z i)) * V (Fin.cons a z)) =
        ∑ a : G d, p a * ∏ i, p (a - y i)
      by simp_rw [red]]
  rw [ENNReal.toReal_sum
      (fun a _ => ENNReal.mul_ne_top (PF _) (ENNReal.prod_ne_top (fun _ _ => PF _)))]
  simp [givenWrite, like, chargeMass, p, ENNReal.toReal_mul, ENNReal.toReal_prod, w]

/-- Shannon in the constructive ledger uses nats; the native mutual-information
ledger uses bits. The units are related by exactly ln(2). -/
theorem entropy_units {X : Type*} [Fintype X] (P : X → ℝ≥0∞) :
    Hfin (fun x => (P x).toReal) = shannon P / Real.log 2 :=
  by
  rw [shannon, tsum_fintype]
  simp only [Hfin, bitTerm, Real.negMulLog, ← sum_div]
  congr 1
  apply sum_congr rfl; intro x _; ring

/-- Identify the finite-depth fair-input information ledger with the actual
two signed entropy tables whose limits define the constructive-code threshold. -/
theorem original_site_rate {d : ℕ} (hd : 0 < d) (k : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    siteRate (chargeMass (thermalSite u T) d) (k + 1) =
      1 -
        ((shannon
                (directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T) (shared 0 Fin.succ)) /
              d) -
            (shannon
                (directLaw (k + 2) k d (fun _ => u) (fun _ => T) (sideProfile Fin.succ)) /
              d)) /
          Real.log 2 :=
  by
  let p := chargeMass (thermalSite u T) d
  let J := directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T) (shared 0 Fin.succ)
  let S := directLaw (k + 2) k d (fun _ => u) (fun _ => T) (sideProfile Fin.succ)
  have atom (s : Side d k) (a : G d) : (J (packReports s a)).toReal = jointNoise p s a :=
    grid_given u hT (packReports s a)
  have HJ : (∑ s : Side d k, Hfin (jointNoise p s)) = shannon J / Real.log 2 := by
    rw [← entropy_units, Hfin, report_test_coords]; simp only [atom, Hfin]
  have HS (s : Side d k) : (S s).toReal = sideNoise p s :=
    by
    rw [←
      joint_side_real d (fun _ : Fin (k + 2) => u) (fun _ => T) (fun _ => hT) 0 Fin.succ s]
    exact sum_congr rfl (fun a _ => atom s a)
  have Hs : Hfin (sideNoise p : Side d k → ℝ) = shannon S / Real.log 2 := by
    rw [← entropy_units]; congr 1; funext s; exact (HS s).symm
  have pn : ∑ z, p z = 1 := toReal_norm _ (integerCharge_norm _ (thermalSite_norm u hT) _)
  change payloadI p (k + 1) / d = 1 - (shannon J / d - shannon S / d) / Real.log 2
  rw [optimal_input_value p pn k, HJ, Hs]
  field_simp [ne_of_gt (Nat.cast_pos.mpr hd : 0 < (d : ℝ)),
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

end C200.Physical.Patch.Array
