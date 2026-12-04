/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.DirichletGraphClosure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Interior distributional derivative of the unchanged literal C1 graph closure.
Tests are actual complex C1 functions compactly supported strictly inside (0,∞).
Both products are integrable by their actual L2 membership, and the identity is
proved first by classical integration by parts and then by continuity on L2.
No zero-trace, Sobolev-domain equality, maximal-domain, or Fourier assertion is made. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace CXS6105f.DirichletCore

lemma memLp_conjugate {f : ℝ → ℂ} (hf : MemLp f 2 HalflineGround.halfline) :
    MemLp (fun x => conj (f x)) 2 HalflineGround.halfline := by
  convert hf.star using 1
  ext x
  rfl

/-- The bilinear test pairing is the L2 inner product against the conjugated test.
The test is in the first (conjugate-linear) slot, so the resulting product is F*φ. -/
lemma l2_inner_conjugate_test (F : HL2) (φ : ℝ → ℂ)
    (hφ : MemLp φ 2 HalflineGround.halfline) :
    inner ℂ ((memLp_conjugate hφ).toLp (fun x => conj (φ x))) F =
      ∫ x, F x * φ x ∂HalflineGround.halfline := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_conjugate hφ)] with x hx
  rw [hx]
  simp

lemma l2_integrable_mul_test (F : HL2) (φ : ℝ → ℂ)
    (hφ : MemLp φ 2 HalflineGround.halfline) :
    Integrable (fun x => F x * φ x) HalflineGround.halfline := by
  apply (L2.integrable_inner (𝕜 := ℂ)
    ((memLp_conjugate hφ).toLp (fun x => conj (φ x))) F).congr
  filter_upwards [MemLp.coeFn_toLp (memLp_conjugate hφ)] with x hx
  rw [hx]
  simp

lemma halfline_integral_eq_interval_complex {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : ∀ x, x ∉ Icc a b → f x = 0) :
    (∫ x : ℝ in Ioi 0, f x) = ∫ x in a..b, f x := by
  have hi := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) measurableSet_Ioi
    (show Icc a b ⊆ Ioi 0 from fun x hx => ha.trans_le hx.1)
    (fun x hx => hf x hx.2)
  rw [integral_Icc_eq_integral_Ioc] at hi
  simpa only [intervalIntegral.integral_of_le hab] using hi

/-- Actual classical C1 integration by parts over the positive half-line.
Only the test needs positive compact support. -/
theorem compact_test_integration_by_parts (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (f φ : ℝ → ℂ)
    (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hzφ : ∀ x, x ∉ Ioo a b → φ x = 0) :
    (∫ x, deriv f x * φ x ∂HalflineGround.halfline) =
      -(∫ x, f x * deriv φ x ∂HalflineGround.halfline) := by
  have hdzφ := derivative_zero_outside_interval (fun x => (hφ x).hasDerivAt) hzφ
  rw [HalflineGround.halfline,
    halfline_integral_eq_interval_complex ha hab _
      (fun x hx => by rw [hzφ x (fun hi => hx ⟨hi.1.le, hi.2.le⟩), mul_zero]),
    halfline_integral_eq_interval_complex ha hab _
      (fun x hx => by rw [hdzφ x hx, mul_zero])]
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hφ x).hasDerivAt) (fun x _ => (hf x).hasDerivAt)
    (hdφ.intervalIntegrable a b) (hdf.intervalIntegrable a b)
  simpa only [hzφ a (by simp), hzφ b (by simp), zero_mul, mul_zero, sub_self,
    zero_sub, mul_comm] using hip

lemma core_weak_derivative_test {g : GraphPoint} (hg : g ∈ smoothCoreGraph)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (φ : ℝ → ℂ)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hzφ : ∀ x, x ∉ Ioo a b → φ x = 0) :
    (∫ x, g.2.2 x * φ x ∂HalflineGround.halfline) =
      -(∫ x, g.1 x * deriv φ x ∂HalflineGround.halfline) := by
  obtain ⟨c,d,hc,hcd,f,hf,hdf,hzf,h0,h1,h2⟩ := hg
  have he0 := integral_congr_ae
    (h0.mono (fun x hx => congrArg (fun z : ℂ => z * deriv φ x) hx))
  have he2 := integral_congr_ae
    (h2.mono (fun x hx => congrArg (fun z : ℂ => z * φ x) hx))
  rw [he0, he2]
  exact compact_test_integration_by_parts a b ha hab f φ hf hdf hφ hdφ hzφ

/-- Every point of the unchanged weighted L2 graph closure satisfies the genuine
interior distributional identity with its literal state and derivative components.
Integrability is derived from L2 and the actual C1 compact test, never assumed. -/
theorem graph_weak_derivative_test {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (φ : ℝ → ℂ)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hzφ : ∀ x, x ∉ Ioo a b → φ x = 0) :
    Integrable (fun x => g.2.2 x * φ x) HalflineGround.halfline ∧
    Integrable (fun x => g.1 x * deriv φ x) HalflineGround.halfline ∧
    (∫ x, g.2.2 x * φ x ∂HalflineGround.halfline) =
      -(∫ x, g.1 x * deriv φ x ∂HalflineGround.halfline) := by
  obtain ⟨ht,hw,hdt⟩ := smooth_core_memLp a b ha hab φ hφ hdφ hzφ
  refine ⟨l2_integrable_mul_test g.2.2 φ ht,
    l2_integrable_mul_test g.1 (deriv φ) hdt, ?_⟩
  let t : HL2 := (memLp_conjugate ht).toLp (fun x => conj (φ x))
  let dt : HL2 := (memLp_conjugate hdt).toLp (fun x => conj (deriv φ x))
  have hclosed : IsClosed {p : GraphPoint |
      inner ℂ t p.2.2 = -(inner ℂ dt p.1)} :=
    isClosed_eq (continuous_const.inner (continuous_snd.snd))
      ((continuous_const.inner continuous_fst).neg)
  have hcore : smoothCoreGraph ⊆ {p : GraphPoint |
      inner ℂ t p.2.2 = -(inner ℂ dt p.1)} := by
    intro p hp
    change inner ℂ t p.2.2 = -(inner ℂ dt p.1)
    rw [l2_inner_conjugate_test p.2.2 φ ht,
      l2_inner_conjugate_test p.1 (deriv φ) hdt]
    exact core_weak_derivative_test hp a b ha hab φ hφ hdφ hzφ
  have h := closure_minimal hcore hclosed hg
  change inner ℂ t g.2.2 = -(inner ℂ dt g.1) at h
  rw [l2_inner_conjugate_test g.2.2 φ ht,
    l2_inner_conjugate_test g.1 (deriv φ) hdt] at h
  exact h

end CXS6105f.DirichletCore
