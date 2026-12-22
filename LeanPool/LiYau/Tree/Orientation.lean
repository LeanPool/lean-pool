/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Gradient

/-! # Orienting any arc by the derivative of its coordinate -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable (T : Atlas X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {f g : X → ℝ} {K L : ℝ≥0}

theorem grad_add (m : μ = μH[1]) (l : LipschitzWith K f) (j : LipschitzWith L g) :
    T.grad (f + g) =ᵐ[μ] T.grad f + T.grad g := by
  filter_upwards [T.grad_ae m l,T.grad_ae m j] with x a b
  rw [Pi.add_apply]
  by_cases h : x ∈ skeleton X
  · rw [T.grad_of_mem h]; exact ((a h).add (b h)).deriv
  simp [T.grad_of_notMem h]

theorem grad_smul (m : μ = μH[1]) (l : LipschitzWith K f) (r : ℝ) :
    T.grad (r • f) =ᵐ[μ] r • T.grad f := by
  filter_upwards [T.grad_ae m l] with x a
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases h : x ∈ skeleton X
  · rw [T.grad_of_mem h]; exact ((a h).const_mul r).deriv
  simp [T.grad_of_notMem h]

omit [MeasurableSpace X] [BorelSpace X] in
theorem grad_bound (l : LipschitzWith K f) (x : X) : |T.grad f x| ≤ K := by
  by_cases h : x ∈ skeleton X
  · rw [T.grad_of_mem h,Segment.tangent]
    simpa using norm_deriv_le_of_lipschitz (x₀ := (T.seg (T.index x)).param x)
      (l.comp (T.seg (T.index x)).lip)
  simp [T.grad_of_notMem h]

variable [SecondCountableTopology X]

theorem oriented (m : μ = μH[1]) (l : LipschitzWith K f) (A : Segment X) :
    ∀ᵐ x ∂μ.restrict A.carrier,
      |T.grad A.param x| = 1 ∧ A.tangent f x = T.grad A.param x * T.grad f x := by
  filter_upwards [T.grad_abs m l A,T.grad_abs m A.param_lip A,
    T.grad_abs m (l.add A.param_lip) A,ae_restrict_of_ae (T.grad_add m l A.param_lip),
    A.tangent_ae m l,A.ae_inside m] with x a b c e j i
  have t : A.param x ∈ Ioo 0 A.len := by
    obtain ⟨r,h,rfl⟩ := i
    rw [A.coord (Ioo_subset_Icc_self h)]
    exact h
  have d : HasDerivAt (A.param ∘ A.γ) 1 (A.param x) := by
    refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds t] with r hr
    exact A.coord (Ioo_subset_Icc_self hr)
  rw [Segment.tangent,d.deriv,abs_one] at b
  change |T.grad (f + A.param) x| = |A.tangent (f + A.param) x| at c
  rw [e,Pi.add_apply,show A.tangent (f + A.param) x = A.tangent f x + 1 from
    (j.add d).deriv] at c
  refine ⟨b,?_⟩
  have p := congrArg (· ^ 2) a
  have q := congrArg (· ^ 2) b
  have w := congrArg (· ^ 2) c
  simp only [sq_abs] at p q w
  linarith


theorem abs_independent (U : Atlas X) (m : μ = μH[1]) (l : LipschitzWith K f) :
    ∀ᵐ x ∂μ, |T.grad f x| = |U.grad f x| := by
  filter_upwards [ae_all_iff.mpr fun n => (ae_restrict_iff' (T.seg n).compact.measurableSet).mp
    (U.grad_abs m l (T.seg n))] with x h
  by_cases i : x ∈ skeleton X
  · rw [T.grad_of_mem i]
    exact (h _ (image_mono Ioo_subset_Icc_self (T.index_mem i))).symm
  simp [T.grad_of_notMem i,U.grad_of_notMem i]

end Atlas
end Tree
end
end LiYau
