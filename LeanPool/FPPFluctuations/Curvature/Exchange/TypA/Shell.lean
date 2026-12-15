/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry

/-! The empty and singleton arrangements in the exchange shell test (pl:5048). -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- On the exchange shell event, the original and swapped samples satisfy the y:Z bounds,
including the central-layer modifications. -/
theorem typA_shellTestOn_of_mem_shellTest
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (o ō : Site) (r : ℕ) (hr : r ∈ markRadii h₀ k) (z : PairSample)
    (hz : z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r) (e f : Bool) :
    ShellTestOn μ t (k ^ 19) (respShift μ k t) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
      c₁ uStar ε Cε lam Z r (fun _ => True) (pairSite o ō e)
      (assignment (swapRegion μ t k D o r) (siteShift (k ^ 19) (respShift μ k t) o ō) e f z) := by
  classical
  let S := swapRegion μ t k D o
  let a := siteShift (k ^ 19) (respShift μ k t) o ō
  let z' := if e = f then z else regionSwap (S r) a z
  have hstat (I : ℤ × ℤ) (hI : I ∈ centerShells k) :
      shellStat μ t k c₁ uStar ε Cε o ō I e z' ≤
        ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)) r ^ lam) := by
    have H := hz I hI
    by_cases h : e = f
    · simpa only [z', ite_eq_left h, arrangement_empty] using H ∅ (Finset.empty_subset _) e
    · have hsub : {r} ⊆ (markRadii h₀ k).filter (· ≤ r) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hr, le_rfl⟩)
      have heq : arrangement S a {r} z = regionSwap (S r) a z := by
        have h := arrangement_insert S a (A := ∅) (l := r) (Finset.notMem_empty r) z
        simpa only [Finset.insert_empty, arrangement_empty] using h
      simpa only [z', ite_eq_right h, ← heq] using H {r} hsub e
  constructor
  · intro I hI _
    exact (le_sup_left (b := _)).trans (hstat I hI)
  · intro _ κ hκ
    have hI : ((0, 1) : ℤ × ℤ) ∈ centerShells k := by
      simp only [centerShells, shellIntervals, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, true_or]
    have H := hstat (0, 1) hI
    unfold shellStat at H
    refine le_trans ?_ (le_sup_right.trans (by simpa only [Int.sub_zero, Int.cast_one, one_mul]
    using H))
    exact le_iSup_of_le κ (le_iSup_of_le (show True ∧
      κ.IsAdmissible (siteCell (respShift μ k t) (pairSite o ō e).2) from ⟨True.intro, hκ⟩) le_rfl)

/-- The ordinary component of y:Z implies the corresponding bound on the shell supremum. -/
theorem typA_shellZ_of_shellTestOn (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (N c₁ uStar ε Cε lam Z r : ℝ)
    (o : Site) (ω : RSample) (hL : 0 < L) (hN : (L : ℝ) ≤ N) (hr : 0 < r) (hZ : 0 ≤ Z)
    (h : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o ω) :
    shellZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)) L N c₁ uStar ε Cε lam o.1
      r (primaryField ω) ≤ ENNReal.ofReal Z := by
  apply Finset.sup_le
  intro I hI
  have hlen := (freq_shellIntervals_length hN hI).1
  have hχ : 0 < chiRatio (((I.2 - I.1 : ℤ) : ℝ) * L) r :=
    lt_of_lt_of_le (div_pos (mul_pos (by exact_mod_cast sub_pos.mpr hlen) (by exact_mod_cast hL))
    hr)
      (le_max_left ..)
  calc
    _ ≤ ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * L) r ^ lam) *
          ENNReal.ofReal (chiRatio (((I.2 - I.1 : ℤ) : ℝ) * L) r ^ (-lam)) := by
      rw [← Int.cast_sub]
      exact mul_le_mul_left (h.1 I hI trivial) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hZ (Real.rpow_nonneg hχ.le _)), mul_assoc,
        ← Real.rpow_add hχ, add_neg_cancel, Real.rpow_zero, mul_one]

end FPPCurvature
