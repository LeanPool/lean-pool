/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.ExpWalkLaw
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.Recurrence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability of the hitting kernel of NQR (2.2)
-/

public section

open Filter MeasureTheory Set

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

private theorem measurable_klWalk (n j : ℕ) :
    Measurable fun p : ℝ × (Fin n → ℝ) => rbmWalk p.1 p.2 j := by
  unfold rbmWalk
  refine measurable_fst.sub (Finset.measurable_sum _ fun i _ => ?_)
  split_ifs
  · exact (measurable_pi_apply (X := fun _ : Fin n => ℝ) i).comp measurable_snd
  · exact measurable_const

private theorem kl_expect_integrand (X0 : ℕ → ℝ) (T : ℝ) (n : ℕ) (η z : ℝ) (ω : Fin n → ℝ) :
    (if rbmHitTime X0 η ω < n then Real.exp (η - rbmWalk η ω (rbmHitTime X0 η ω)) *
        rbmHermitePsiBar T (n - rbmHitTime X0 η ω - 1) (rbmWalk η ω (rbmHitTime X0 η ω) - z)
      else 0) =
      ∑ j ∈ Finset.range n, rbmHitPayoff X0 (fun i _ => if i = j then (1 : ℝ) else 0) η ω *
        (Real.exp (η - rbmWalk η ω j) * rbmHermitePsiBar T (n - j - 1) (rbmWalk η ω j - z)) := by
  unfold rbmHitPayoff
  split_ifs with h
  · rw [Finset.sum_eq_single (rbmHitTime X0 η ω)]
    · beta_reduce
      rw [ite_eq_left rfl, one_mul]
    · intro j _ hj
      beta_reduce
      rw [ite_eq_right (Ne.symm hj), zero_mul]
    · intro hn
      exact absurd (Finset.mem_range.mpr h) hn
  · simp only [zero_mul, Finset.sum_const_zero]

theorem measurable_rbmHitExpect (X0 : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    Measurable fun p : ℝ × ℝ => rbmHitExpect X0 T n p.1 p.2 := by
  unfold rbmHitExpect
  simp_rw [kl_expect_integrand]
  have hm : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) => ∑ j ∈ Finset.range n,
      rbmHitPayoff X0 (fun i _ => if i = j then (1 : ℝ) else 0) q.1.1 q.2 *
        (Real.exp (q.1.1 - rbmWalk q.1.1 q.2 j) *
          rbmHermitePsiBar T (n - j - 1) (rbmWalk q.1.1 q.2 j - q.1.2)) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hp : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) => (q.1.1, q.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hx : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) => q.1.1 :=
      measurable_fst.comp measurable_fst
    have hz : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) => q.1.2 :=
      measurable_snd.comp measurable_fst
    have hw : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) => rbmWalk q.1.1 q.2 j :=
      (measurable_klWalk n j).comp hp
    have h1 : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) =>
        rbmHitPayoff X0 (fun i _ => if i = j then (1 : ℝ) else 0) q.1.1 q.2 :=
      (measurable_rbmHitPayoff n X0 (fun i _ => if i = j then (1 : ℝ) else 0)
        fun _ => measurable_const).comp hp
    have h2 : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) =>
        Real.exp (q.1.1 - rbmWalk q.1.1 q.2 j) := (hx.sub hw).exp
    have h3 : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) =>
        rbmHermitePsiBar T (n - j - 1) (rbmWalk q.1.1 q.2 j - q.1.2) :=
      (continuous_rbmHermitePsiBar T (n - j - 1)).measurable.comp (hw.sub hz)
    exact h1.mul (h2.mul h3)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := rbmExpSteps n)).measurable

/-- The hitting kernel of NQR (2.2) is jointly measurable in the space variables. -/
theorem measurable_rbmHitKernelAt (X0 : ℕ → ℝ) (T : ℝ) (n n' : ℕ) :
    Measurable fun p : ℝ × ℝ => rbmHitKernelAt X0 T (n, p.1) (n', p.2) := by
  unfold rbmHitKernelAt
  refine Measurable.add ?_ ?_
  · unfold rbmVolterra
    refine Measurable.neg ?_
    by_cases h : n < n'
    · simp only [h, ite_true, rbmInvDeriv]
      exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
        measurable_const
    · simp only [h, ite_false]
      exact measurable_const
  · have hm : Measurable fun q : (ℝ × ℝ) × ℝ =>
        rbmHermitePsi T n (q.2 - q.1.1) * rbmHitExpect X0 T n' q.2 q.1.2 :=
      ((continuous_rbmHermitePsi T n).measurable.comp
        (measurable_snd.sub (measurable_fst.comp measurable_fst))).mul
        ((measurable_rbmHitExpect X0 T n').comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end KPZIdentification.RBM.KernelLimit

end
