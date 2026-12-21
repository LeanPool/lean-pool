/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.NewtonConvolution
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.NewtonConvolution2
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.PairingZero2
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Signed-time cancellation and biorthogonality of the MQR dual modes. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Polynomial

open Classical in
private theorem phi_psiMode_zero_mode (t : ℝ) (a z : ℤ) :
    psiMode t 0 a z = (2 : ℝ) ^ (a - z) * poissonCoeff t (z - a) := by
  simp only [psiMode, add_zero]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [polyChoose]
  · intro j _ hj
    rw [show polyChoose 0 j = (0 : ℕ).choose j by
      exact polyChoose_natCast 0 j,
      Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj), Nat.cast_zero, mul_zero, zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

open Classical in
private theorem phi_hasSum_psiMode_zero_mode (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d)
    (t : ℝ) (a : ℤ) :
    HasSum (fun z : ℤ => psiMode t 0 a z * ((2 : ℝ) ^ z *
        newtonPoisson d (-t) (fun w : ℤ => p.eval (w : ℝ)) z))
      ((2 : ℝ) ^ a * p.eval (a : ℝ)) := by
  have hs := phi_hasSum_poisson_newton p d hp t (-t) a
  rw [neg_add_cancel, phi_newtonPoisson_zero] at hs
  have hu : HasSum (fun z : ℤ => poissonCoeff t (z - a) *
      newtonPoisson d (-t) (fun w : ℤ => p.eval (w : ℝ)) z) (p.eval (a : ℝ)) := by
    refine phi_hasSum_of_nat_offset a (fun z hz => ?_) (hs.congr_fun fun m => ?_)
    · rw [poissonCoeff, ite_eq_right (by omega), zero_mul]
    · rw [add_sub_cancel_left]
  refine (hu.mul_left ((2 : ℝ) ^ a)).congr_fun fun z => ?_
  rw [phi_psiMode_zero_mode, ← mul_assoc, mul_right_comm _ (poissonCoeff t (z - a)),
    ← zpow_add₀ two_ne_zero, sub_add_cancel, mul_assoc]

open Classical in
private theorem phi_backwardDifference_polynomial (p : Polynomial ℝ) (d : ℕ)
    (hp : p.natDegree ≤ d) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ z : ℤ,
      phiBackwardDifference (fun w : ℤ => p.eval (w : ℝ)) z = q.eval (z : ℝ) := by
  refine ⟨p.comp (X - C 1) - p, ?_, ?_⟩
  · have hc : (p.comp (X - C 1)).natDegree ≤ d := by
      refine natDegree_comp_le.trans ?_
      rwa [natDegree_X_sub_C, mul_one]
    exact (natDegree_sub_le _ _).trans (max_le hc hp)
  · intro z
    simp only [phiBackwardDifference, eval_sub, eval_comp, eval_X, eval_C,
      Int.cast_sub, Int.cast_one]

open Classical in
private theorem phi_newtonPoisson_backwardDifference (d : ℕ) (t : ℝ) (f : ℤ → ℝ) (z : ℤ) :
    newtonPoisson d t (phiBackwardDifference f) z =
      phiBackwardDifference (newtonPoisson d t f) z := by
  simp only [newtonPoisson, phiBackwardDifference, mul_sub, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show z + (i : ℤ) - 1 = z - 1 + i by omega]

open Classical in
/-- Summing the raising relation for Ψ moves one backward difference onto the
conjugated second factor. Both sums used in the subtraction are convergent. -/
private theorem phi_hasSum_raise_mode (t : ℝ) (m a : ℤ) (g : ℤ → ℝ) (A B : ℝ)
    (h : HasSum (fun z : ℤ => psiMode t m a z * ((2 : ℝ) ^ z * g z)) A)
    (hd : HasSum (fun z : ℤ => psiMode t m a z * ((2 : ℝ) ^ z *
      phiBackwardDifference g z)) B) :
    HasSum (fun z : ℤ => psiMode t (m + 1) a z * ((2 : ℝ) ^ z * g z)) B := by
  have hs := (hd.add h).congr_fun (g := fun z : ℤ =>
    psiMode t m a z * ((2 : ℝ) ^ z * g (z - 1))) (fun z => by
      unfold phiBackwardDifference
      ring)
  have he := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hs
  have ht := he.congr_fun (g := fun z : ℤ =>
    (2 * psiMode t m a (z + 1)) * ((2 : ℝ) ^ z * g z)) (fun z => by
      change _ = psiMode t m a (z + 1) * ((2 : ℝ) ^ (z + 1) * g (z + 1 - 1))
      rw [add_sub_cancel_right, zpow_add₀ two_ne_zero, zpow_one]
      ring)
  have hu := ht.sub h
  rw [add_sub_cancel_right] at hu
  exact hu.congr_fun fun z => by rw [psiMode_succ, sub_mul]

open Classical in
private theorem phi_hasSum_psiMode_newton (t : ℝ) (m d : ℕ) (a : ℤ) (f : ℤ → ℝ)
    (hf : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ z : ℤ, f z = p.eval (z : ℝ)) :
    HasSum (fun z : ℤ => psiMode t (m : ℤ) a z * ((2 : ℝ) ^ z * newtonPoisson d (-t) f z))
      ((2 : ℝ) ^ a * (phiBackwardDifference^[m] f) a) := by
  induction m generalizing f with
  | zero =>
      obtain ⟨p, hp, heval⟩ := hf
      rw [funext heval]
      exact phi_hasSum_psiMode_zero_mode p d hp t a
  | succ m ih =>
      have hd : ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ z : ℤ,
          phiBackwardDifference f z = q.eval (z : ℝ) := by
        obtain ⟨p, hp, heval⟩ := hf
        rw [funext heval]
        exact phi_backwardDifference_polynomial p d hp
      rw [Nat.cast_succ, Function.iterate_succ_apply]
      apply phi_hasSum_raise_mode t (m : ℤ) a (newtonPoisson d (-t) f) _ _
        (ih f hf)
      have hs := ih (phiBackwardDifference f) hd
      simp only [phi_newtonPoisson_backwardDifference] at hs
      exact hs

open Classical in
/-- The dual modes are polynomial after conjugation, biorthogonal to Ψ, and
realized by the convergent signed-time kernel convolution of MQR (2.15). -/
theorem phi_biorthogonal {N : ℕ} (t : ℝ) (y : Config N) (n j k : Fin N)
    (hj : j ≤ n) (hk : k ≤ n) :
    (∃ p : Polynomial ℝ, p.natDegree ≤ n.val - j.val ∧
      ∀ z : ℤ, phiMode t y n j hj z = (2 : ℝ) ^ z * p.eval (z : ℝ)) ∧
    HasSum (fun z : ℤ => psiMode t ((n.val : ℤ) - k.val) (y.val k) z *
      phiMode t y n j hj z) (if k = j then 1 else 0) ∧
    (∀ z : ℤ, HasSum (fun w : ℤ => rKernel (-t) w z * (2 : ℝ) ^ w *
      boundaryPolynomial ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j) w)
      (phiMode t y n j hj z)) := by
  refine ⟨phi_mode_polynomial t y n j hj, ?_, phi_mode_hasSum_rKernel t y n j hj⟩
  rw [← phi_backwardDifference_particle_pairing y n j k hj hk]
  rw [← Nat.cast_sub (show k.val ≤ n.val from hk)]
  exact phi_hasSum_psiMode_newton t (n.val - k.val) (n.val - j.val) (y.val k) _
    (phi_boundary_polynomial_degree y n j)

end KPZDirectedLandscape.TASEP
