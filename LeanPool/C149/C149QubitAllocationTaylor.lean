/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitAllocationSmoothness
public import Mathlib.Analysis.Calculus.Taylor

/-! A cubic Taylor bound for the actual allocation relaxation, obtained from
the proved smoothness of literal H. Constants here are for each fixed xi. -/

@[expose] public section


noncomputable section
namespace C149.QubitAllocationTaylor
open C149.QubitContinuousAllocationContact C149.QubitAllocationSmoothness
open C149.QubitUniqueContact
open Filter
open scoped Topology

/-- A stationary C³ real function has an actual local cubic remainder. -/
theorem local_cubic_of_contDiffAt {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ 3 f a) (hzero : deriv f a = 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ u : ℝ, |u-a| ≤ δ →
      |f u-f a-(deriv (deriv f) a/2)*(u-a)^2| ≤ C*|u-a|^3 := by
  obtain ⟨s,hs,hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨l,r,ha,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  let t := Set.Ioo l r
  have hat : a ∈ t := ha
  have ht : t ∈ 𝓝 a := Ioo_mem_nhds ha.1 ha.2
  have hft : ContDiffOn ℝ 3 f t := hfs.mono hsub
  have hsmall := taylor_isLittleO (convex_Ioo l r) hat hft
  rw [nhdsWithin_eq_nhds.mpr ht] at hsmall
  have hrem := hsmall.def (show (0:ℝ)<1 by norm_num)
  have h1 : iteratedDerivWithin 1 f t a = deriv f a := by
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hf.of_le (by norm_num)) hat,iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 f t a = deriv (deriv f) a := by
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hf.of_le (by norm_num)) hat,show 2=1+1 from rfl,iteratedDeriv_succ,
      iteratedDeriv_one]
  have h3 : iteratedDerivWithin 3 f t a = iteratedDeriv 3 f a :=
    iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hf hat
  have htaylor (u : ℝ) : taylorWithinEval f 3 t a u =
      f a+(deriv (deriv f) a/2)*(u-a)^2+(iteratedDeriv 3 f a/6)*(u-a)^3 := by
    norm_num [show 3=2+1 from rfl,taylorWithinEval_succ,h1,h2,h3,hzero,
      show 2=1+1 from rfl,show 1=0+1 from rfl]
    ring
  have hbound : ∀ᶠ u in 𝓝 a,
      |f u-f a-(deriv (deriv f) a/2)*(u-a)^2| ≤
        (1+|iteratedDeriv 3 f a/6|)*|u-a|^3 := by
    filter_upwards [hrem] with u hu
    rw [htaylor] at hu
    simp only [Real.norm_eq_abs,one_mul,abs_pow] at hu
    calc
      |f u-f a-(deriv (deriv f) a/2)*(u-a)^2| =
          |(f u-(f a+(deriv (deriv f) a/2)*(u-a)^2+
            (iteratedDeriv 3 f a/6)*(u-a)^3))+
            (iteratedDeriv 3 f a/6)*(u-a)^3| := by congr 1; ring
      _ ≤ |f u-(f a+(deriv (deriv f) a/2)*(u-a)^2+
            (iteratedDeriv 3 f a/6)*(u-a)^3)|+
            |(iteratedDeriv 3 f a/6)*(u-a)^3| := abs_add_le _ _
      _ ≤ |u-a|^3+|iteratedDeriv 3 f a/6| *|u-a|^3 := by
        rw [abs_mul,abs_pow]
        linarith
      _ = (1+|iteratedDeriv 3 f a/6|)*|u-a|^3 := by ring
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp hbound
  refine ⟨ε/2,by positivity,1+|iteratedDeriv 3 f a/6|,by positivity,?_⟩
  intro u hu
  apply hεbound
  rw [Real.dist_eq]
  linarith

/-- Appendix C's cubic estimate for the actual fixed-control profile, with
no supplied differentiability or remainder assumption. This statement is
pointwise in xi and does not assert uniformity on compact xi intervals. -/
theorem allocationValue_local_cubic (xi : ℝ) (hxi : xidagger < xi) (hxi2 : xi < 2) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ u : ℝ, |u-theta xi| ≤ δ →
      |allocationValue xi u-allocationValue xi (theta xi)-
        (deriv (deriv (allocationValue xi)) (theta xi)/2)*(u-theta xi)^2| ≤
          C*|u-theta xi|^3 := by
  exact local_cubic_of_contDiffAt
    (contDiffAt_allocationValue_theta 3 xi hxi hxi2)
    (deriv_allocationValue_theta xi hxi hxi2)

end C149.QubitAllocationTaylor
