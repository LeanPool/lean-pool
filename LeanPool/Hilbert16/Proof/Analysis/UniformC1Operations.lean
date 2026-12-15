/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Finite operations on uniform C¹ limits
These elementary compact-uniform calculus rules implement the finite-sum step of
the source §3.3, lines 336–348, without imposing signs on the coefficients.
-/

@[expose] public section

namespace Hilbert16
open Set Filter
open scoped Topology

/-- Uniform convergence of values and ambient derivatives, with the regularity needed
for the chain rule. The approximants need only eventually be differentiable. -/
structure UniformC1On {ι : Type*} (F : ι → ℝ → ℝ) (f : ℝ → ℝ)
    (l : Filter ι) (K : Set ℝ) : Prop where
  differentiable : ∀ x ∈ K, DifferentiableAt ℝ f x
  continuous_deriv : ContinuousOn (deriv f) K
  eventually_differentiable : ∀ᶠ i in l, ∀ x ∈ K, DifferentiableAt ℝ (F i) x
  value : TendstoUniformlyOn F f l K
  derivative : TendstoUniformlyOn (fun i ↦ deriv (F i)) (deriv f) l K

namespace UniformC1On
variable {ι : Type*} {F G : ι → ℝ → ℝ} {f g : ℝ → ℝ} {l : Filter ι} {K : Set ℝ}

/-- Compactness converts locally uniform multiplication to uniform multiplication. -/
theorem uniform_mul (hK : IsCompact K) (hF : TendstoUniformlyOn F f l K)
    (hG : TendstoUniformlyOn G g l K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    TendstoUniformlyOn (fun i x ↦ F i x * G i x) (fun x ↦ f x * g x) l K := by
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hF.tendstoLocallyUniformlyOn.mul₀ hG.tendstoLocallyUniformlyOn hf hg)

/-- Exponentiation preserves uniform limits with a continuous limit on a compact set. -/
theorem uniform_exp (hK : IsCompact K) (hF : TendstoUniformlyOn F f l K)
    (hf : ContinuousOn f K) :
    TendstoUniformlyOn (fun i x ↦ Real.exp (F i x)) (fun x ↦ Real.exp (f x)) l K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  have hb (x : ℝ) (hx : x ∈ K) : |f x| ≤ B := by simpa using hB x hx
  have hclose := Metric.tendstoUniformlyOn_iff.mp hF 1 zero_lt_one
  apply UniformContinuousOn.comp_tendstoUniformlyOn_eventually (s := Icc (-B-1) (B+1))
  · filter_upwards [hclose] with i hi x hx
    have he : |f x - F i x| < 1 := by simpa [Real.dist_eq] using hi x hx
    have hh := abs_le.mp (hb x hx)
    have he' := abs_lt.mp he
    constructor <;> linarith
  · intro x hx
    have hh := abs_le.mp (hb x hx)
    constructor <;> linarith
  · exact isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  · exact hF

/-- A constant family has a uniform C¹ limit. -/
theorem const (c : ℝ) : UniformC1On (fun (_ : ι) (_ : ℝ) ↦ c) (fun _ ↦ c) l K := by
  refine ⟨fun _ _ ↦ differentiableAt_const _, ?_,
    Eventually.of_forall (fun _ _ _ ↦ differentiableAt_const _),
    tendsto_const_nhds.tendstoUniformlyOn_const K, ?_⟩
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) K)
  · simpa using (tendsto_const_nhds.tendstoUniformlyOn_const K :
      TendstoUniformlyOn (fun (_ : ι) (_ : ℝ) ↦ (0 : ℝ)) (fun _ ↦ 0) l K)

/-- Addition preserves uniform C¹ limits. -/
theorem add (hF : UniformC1On F f l K) (hG : UniformC1On G g l K) :
    UniformC1On (fun i x ↦ F i x + G i x) (fun x ↦ f x + g x) l K := by
  have hd : EqOn (fun x ↦ deriv f x + deriv g x) (deriv (fun x ↦ f x + g x)) K :=
    fun x hx ↦ (deriv_add (hF.differentiable x hx) (hG.differentiable x hx)).symm
  refine ⟨fun x hx ↦ (hF.differentiable x hx).add (hG.differentiable x hx),
    (hF.continuous_deriv.add hG.continuous_deriv).congr hd.symm, ?_,
    hF.value.add hG.value, ?_⟩
  · filter_upwards [hF.eventually_differentiable, hG.eventually_differentiable] with i hi hj x hx
    exact (hi x hx).add (hj x hx)
  · apply ((hF.derivative.add hG.derivative).congr_right hd).congr
    filter_upwards [hF.eventually_differentiable, hG.eventually_differentiable] with i hi hj x hx
    exact (deriv_add (hi x hx) (hj x hx)).symm

/-- Multiplication by any fixed real coefficient preserves uniform C¹ limits. -/
theorem const_mul (hF : UniformC1On F f l K) (c : ℝ) :
    UniformC1On (fun i x ↦ c * F i x) (fun x ↦ c * f x) l K := by
  have hd : EqOn (fun x ↦ c * deriv f x) (deriv (fun x ↦ c * f x)) K :=
    fun x hx ↦ (deriv_const_mul c (hF.differentiable x hx)).symm
  refine ⟨fun x hx ↦ (hF.differentiable x hx).const_mul c,
    (continuousOn_const.mul hF.continuous_deriv).congr hd.symm, ?_,
    Real.uniformContinuous_const_mul.comp_tendstoUniformlyOn hF.value, ?_⟩
  · filter_upwards [hF.eventually_differentiable] with i hi x hx
    exact (hi x hx).const_mul c
  · have hh := (@Real.uniformContinuous_const_mul c).comp_tendstoUniformlyOn hF.derivative
    apply (hh.congr_right hd).congr
    filter_upwards [hF.eventually_differentiable] with i hi x hx
    exact (deriv_const_mul c (hi x hx)).symm

/-- The chain rule and compact-uniform multiplication give the exponential C¹ limit. -/
theorem exp (hK : IsCompact K) (hF : UniformC1On F f l K) :
    UniformC1On (fun i x ↦ Real.exp (F i x)) (fun x ↦ Real.exp (f x)) l K := by
  have hf : ContinuousOn f K := fun x hx ↦ (hF.differentiable x hx).continuousAt.continuousWithinAt
  have hv := uniform_exp hK hF.value hf
  have hd : EqOn (fun x ↦ Real.exp (f x) * deriv f x)
      (deriv (fun x ↦ Real.exp (f x))) K :=
    fun x hx ↦ (hF.differentiable x hx).hasDerivAt.exp.deriv.symm
  refine ⟨fun x hx ↦ (hF.differentiable x hx).exp,
    ((Real.continuous_exp.comp_continuousOn hf).mul hF.continuous_deriv).congr hd.symm, ?_, hv, ?_⟩
  · filter_upwards [hF.eventually_differentiable] with i hi x hx
    exact (hi x hx).exp
  · have hh := uniform_mul hK hv hF.derivative
      (Real.continuous_exp.comp_continuousOn hf) hF.continuous_deriv
    apply (hh.congr_right hd).congr
    filter_upwards [hF.eventually_differentiable] with i hi x hx
    exact (hi x hx).hasDerivAt.exp.deriv.symm

/-- Finite sums preserve uniform C¹ limits, with no sign restrictions. -/
theorem sum {κ : Type*} (s : Finset κ) (F : κ → ι → ℝ → ℝ) (f : κ → ℝ → ℝ)
    (h : ∀ j ∈ s, UniformC1On (F j) (f j) l K) :
    UniformC1On (fun i x ↦ ∑ j ∈ s, F j i x) (fun x ↦ ∑ j ∈ s, f j x) l K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (ι := ι) (l := l) (K := K) 0)
  | @insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using
      (h j (Finset.mem_insert_self j s)).add
        (ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk)))

/-- List sums preserve uniform C¹ limits, including repeated entries. -/
theorem list_sum {κ : Type*} (s : List κ) (F : κ → ι → ℝ → ℝ) (f : κ → ℝ → ℝ)
    (h : ∀ j ∈ s, UniformC1On (F j) (f j) l K) :
    UniformC1On (fun i x ↦ (s.map (fun j ↦ F j i x)).sum)
      (fun x ↦ (s.map (fun j ↦ f j x)).sum) l K := by
  induction s with
  | nil => simpa using (const (ι := ι) (l := l) (K := K) 0)
  | cons j s ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h j (by simp)).add (ih (fun k hk ↦ h k (by simp [hk])))

end UniformC1On
end Hilbert16
