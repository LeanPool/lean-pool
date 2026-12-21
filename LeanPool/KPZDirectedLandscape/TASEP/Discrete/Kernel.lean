/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Transfer
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients
import LeanPool.KPZDirectedLandscape.TASEP.QPower.Convolution
import Mathlib.Data.Int.Interval

/-! The finite MQR kernel and the free mode propagated through positive geometric powers. -/

@[expose] public section

open Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- MQR (2.32) in the geometric gauge, with the finite range of intermediate sites. -/
noncomputable def hittingKernel {N : ℕ} (t : ℝ) (y : Config N)
    (a b : Fin N × ℤ) : ℝ :=
  -(if a.1 < b.1 then qPower (b.1.val - a.1.val) a.2 b.2 else 0) +
    ∑ w ∈ Finset.Ioc (y.val b.1) (a.2 + a.1.val + 1),
      discreteS t ⟨a.1.val + 1, Nat.succ_pos _⟩ w a.2 *
      strictHitSum (y.val b.1) (fun n z => discreteSBar t n z b.2) (particlePrefix y b.1) w

open Classical in
private theorem discrete_qPower_succ_eq_zero (m : ℕ) {w y : ℤ} (h : w ≤ y) :
    qPower (m + 1) w y = 0 := by
  rw [qPower, ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (by omega)]

open Classical in
private theorem discrete_sum_psi_qPower_one (t : ℝ) (k x v L U : ℤ)
    (hv : L ≤ v) (hU : x + k ≤ U) :
    (∑ w ∈ Finset.Ioc L U, psiMode t k w x * qPower 1 w v) = psiMode t (k - 1) v x := by
  -- In the one-step propagation theorem the summation site is the output of the free mode.
  -- Translation invariance exchanges that output with the initial coordinate.
  have translate (w : ℤ) : psiMode t k v w = psiMode t k (x + v - w) x := by
    unfold psiMode
    rw [show v - w = x + v - w - x by omega,
      show w + k - v = x + k - (x + v - w) by omega]
  let reflect : ℤ ≃ ℤ :=
    ⟨fun w => x + v - w, fun w => x + v - w, fun w => by dsimp; omega, fun w => by dsimp; omega⟩
  have hr := reflect.hasSum_iff.mpr
    (hasSum_qPower_one_mul_psiMode t (k - 1) v x)
  have he : HasSum (fun w : ℤ => psiMode t k w x * qPower 1 w v)
      (psiMode t (k - 1) v x) := by
    refine hr.congr_fun fun w => ?_
    change psiMode t k w x * qPower 1 w v =
      qPower 1 x (x + v - w) * psiMode t (k - 1 + 1) v (x + v - w)
    rw [sub_add_cancel, translate, show x + v - (x + v - w) = w by omega, mul_comm]
    simp only [qPower_one, show x + v - w < x ↔ v < w by omega,
      show x + v - w - x = v - w by omega]
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.Ioc L U) ?_).unique he
  intro w hw
  rw [Finset.mem_Ioc] at hw
  rcases not_and_or.mp hw with hl | hu
  · rw [qPower_one, ite_eq_right (by omega), mul_zero]
  · rw [psiMode_eq_zero_of_lt t k w x (by omega), zero_mul]

open Classical in
/-- Propagate the free mode in its initial coordinate over a finite interval
containing every contributing site. -/
theorem discrete_sum_psi_qPower_succ (m : ℕ) (t : ℝ) (k x y L U : ℤ)
    (hL : L ≤ y) (hU : x + k ≤ U) :
    (∑ w ∈ Finset.Ioc L U, psiMode t k w x * qPower (m + 1) w y) =
      psiMode t (k - (m + 1 : ℕ)) y x := by
  induction m generalizing k with
  | zero =>
    simpa only [Nat.zero_add, Nat.cast_one] using discrete_sum_psi_qPower_one t k x y L U hL hU
  | succ m ih =>
    let s := Finset.Ioc L U
    have hc (w : ℤ) (hw : w ∈ s) :
        qPower (m + 1 + 1) w y = ∑ v ∈ s, qPower 1 w v * qPower (m + 1) v y := by
      have hwU := (Finset.mem_Ioc.mp hw).2
      have hs : HasSum (fun v : ℤ => qPower 1 w v * qPower (m + 1) v y)
          (∑ v ∈ s, qPower 1 w v * qPower (m + 1) v y) := by
        refine hasSum_sum_of_ne_finset_zero fun v hv => ?_
        change v ∉ Finset.Ioc L U at hv
        rw [Finset.mem_Ioc] at hv
        rcases not_and_or.mp hv with hl | hu
        · rw [discrete_qPower_succ_eq_zero m (by omega : v ≤ y), mul_zero]
        · rw [qPower_one, ite_eq_right (by omega), zero_mul]
      simpa only [Nat.add_comm 1 (m + 1)] using (qPower_convolution 1 (m + 1) w y).unique hs
    calc
      _ = ∑ w ∈ s, ∑ v ∈ s, (psiMode t k w x * qPower 1 w v) * qPower (m + 1) v y := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hc w hw, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = ∑ v ∈ s, psiMode t (k - 1) v x * qPower (m + 1) v y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.sum_mul, discrete_sum_psi_qPower_one t k x v L U
          (Finset.mem_Ioc.mp hv).1.le hU]
      _ = _ := by
        rw [ih (k - 1) (by omega), show k - 1 - ((m + 1 : ℕ) : ℤ) =
          k - ((m + 1 + 1 : ℕ) : ℤ) by omega]

end KPZDirectedLandscape.TASEP
