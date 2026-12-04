/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.DirichletGraphWeakDerivative

/-! Full-line weak derivative of the literal zero extension of the unchanged
weighted Dirichlet graph closure. The test may be nonzero at the origin.
The boundary cancellation is derived from the actual compact positive core,
then passed through the closed L2 pairing. No trace or Sobolev-domain equality,
converse approximation theorem, Fourier transform or physical Q identity is assumed. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace CXS6105f.DirichletCore

/-- Classical half-line IBP with compact support imposed on the actual core state.
The C1 test has no boundary or support restriction in this lemma. -/
theorem compact_state_integration_by_parts (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (f φ : ℝ → ℂ)
    (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hzf : ∀ x, x ∉ Ioo a b → f x = 0)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ)) :
    (∫ x, deriv f x * φ x ∂HalflineGround.halfline) =
      -(∫ x, f x * deriv φ x ∂HalflineGround.halfline) := by
  have hdzf := derivative_zero_outside_interval (fun x => (hf x).hasDerivAt) hzf
  rw [HalflineGround.halfline,
    halfline_integral_eq_interval_complex ha hab _
      (fun x hx => by rw [hdzf x hx, zero_mul]),
    halfline_integral_eq_interval_complex ha hab _
      (fun x hx => by rw [hzf x (fun hi => hx ⟨hi.1.le, hi.2.le⟩), zero_mul])]
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hφ x).hasDerivAt) (fun x _ => (hf x).hasDerivAt)
    (hdφ.intervalIntegrable a b) (hdf.intervalIntegrable a b)
  simpa only [hzf a (by simp), hzf b (by simp), zero_mul, mul_zero, sub_self,
    zero_sub, mul_comm] using hip

lemma core_weak_derivative_arbitrary_test {g : GraphPoint} (hg : g ∈ smoothCoreGraph)
    (φ : ℝ → ℂ) (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ)) :
    (∫ x, g.2.2 x * φ x ∂HalflineGround.halfline) =
      -(∫ x, g.1 x * deriv φ x ∂HalflineGround.halfline) := by
  obtain ⟨a,b,ha,hab,f,hf,hdf,hzf,h0,h1,h2⟩ := hg
  have he0 := integral_congr_ae
    (h0.mono (fun x hx => congrArg (fun z : ℂ => z * deriv φ x) hx))
  have he2 := integral_congr_ae
    (h2.mono (fun x hx => congrArg (fun z : ℂ => z * φ x) hx))
  rw [he0, he2]
  exact compact_state_integration_by_parts a b ha hab f φ hf hdf hzf hφ hdφ

/-- Every actual compact C1 complex test and its derivative are L2 on the half-line.
No positive-support or zero-origin condition is required. -/
lemma compact_c1_test_memLp (φ : ℝ → ℂ)
    (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hcφ : HasCompactSupport φ) :
    MemLp φ 2 HalflineGround.halfline ∧
    MemLp (deriv φ) 2 HalflineGround.halfline := by
  let : IsFiniteMeasureOnCompacts HalflineGround.halfline := by
    unfold HalflineGround.halfline
    infer_instance
  exact ⟨hφ.continuous.memLp_of_hasCompactSupport hcφ,
    hdφ.memLp_of_hasCompactSupport hcφ.deriv⟩

/-- Boundary-sensitive half-line weak identity on the unchanged graph closure,
for arbitrary compact C1 complex tests, including tests nonzero at the origin. -/
theorem graph_weak_derivative_compact_test {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (φ : ℝ → ℂ) (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hcφ : HasCompactSupport φ) :
    Integrable (fun x => g.2.2 x * φ x) HalflineGround.halfline ∧
    Integrable (fun x => g.1 x * deriv φ x) HalflineGround.halfline ∧
    (∫ x, g.2.2 x * φ x ∂HalflineGround.halfline) =
      -(∫ x, g.1 x * deriv φ x ∂HalflineGround.halfline) := by
  obtain ⟨ht,hdt⟩ := compact_c1_test_memLp φ hφ hdφ hcφ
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
    exact core_weak_derivative_arbitrary_test hp φ hφ hdφ
  have h := closure_minimal hcore hclosed hg
  change inner ℂ t g.2.2 = -(inner ℂ dt g.1) at h
  rw [l2_inner_conjugate_test g.2.2 φ ht,
    l2_inner_conjugate_test g.1 (deriv φ) hdt] at h
  exact h

/-- Literal full-line zero extension of the actual half-line L2 representative. -/
def zeroExtend (F : HL2) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun x => F x)

lemma zeroExtend_memLp (F : HL2) : MemLp (zeroExtend F) 2 volume := by
  apply (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
  exact Lp.memLp F

/-- The full-line L2 element is built from the literal indicator function. -/
def zeroExtendLp (F : HL2) : Lp ℂ 2 (volume : Measure ℝ) := (zeroExtend_memLp F).toLp (zeroExtend F)

lemma zeroExtendLp_coeFn (F : HL2) :
    (fun x => zeroExtendLp F x) =ᵐ[volume] zeroExtend F :=
  MemLp.coeFn_toLp (zeroExtend_memLp F)

lemma zeroExtendLp_norm (F : HL2) : ‖zeroExtendLp F‖ = ‖F‖ := by
  rw [zeroExtendLp, Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet

/-- The actual derivative second moment is unchanged by literal zero extension. -/
lemma zeroExtend_integral_squared_norm (F : HL2) :
    (∫ x, ‖zeroExtend F x‖ ^ 2) =
      ∫ x, ‖F x‖ ^ 2 ∂HalflineGround.halfline := by
  have he : (fun x => ‖zeroExtend F x‖ ^ 2) =
      (Ioi (0 : ℝ)).indicator (fun x => ‖F x‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [zeroExtend, hx]
  rw [he, integral_indicator measurableSet_Ioi]
  rfl

lemma zeroExtend_integrable_squared_norm (F : HL2) :
    Integrable (fun x => ‖zeroExtend F x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (zeroExtend_memLp F).aestronglyMeasurable).mp
    (zeroExtend_memLp F)

lemma zeroExtend_mul_test (F : HL2) (φ : ℝ → ℂ) :
    (fun x => zeroExtend F x * φ x) =
      (Ioi (0 : ℝ)).indicator (fun x => F x * φ x) := by
  funext x
  by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [zeroExtend, hx]

lemma zeroExtend_integrable_mul_test (F : HL2) (φ : ℝ → ℂ)
    (hφ : MemLp φ 2 HalflineGround.halfline) :
    Integrable (fun x => zeroExtend F x * φ x) volume := by
  rw [zeroExtend_mul_test]
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  exact l2_integrable_mul_test F φ hφ

lemma zeroExtend_integral_mul_test (F : HL2) (φ : ℝ → ℂ) :
    (∫ x, zeroExtend F x * φ x) =
      ∫ x, F x * φ x ∂HalflineGround.halfline := by
  rw [zeroExtend_mul_test, integral_indicator measurableSet_Ioi]
  rfl

/-- No boundary distribution occurs: the literal zero-extended graph derivative
is the full-line weak derivative of the literal zero-extended graph state.
Tests are arbitrary compact C1 complex functions; they may be nonzero at zero. -/
theorem graph_zeroExtend_weak_derivative {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (φ : ℝ → ℂ) (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (hcφ : HasCompactSupport φ) :
    MemLp (zeroExtend g.1) 2 volume ∧
    MemLp (zeroExtend g.2.2) 2 volume ∧
    Integrable (fun x => zeroExtend g.2.2 x * φ x) volume ∧
    Integrable (fun x => zeroExtend g.1 x * deriv φ x) volume ∧
    (∫ x, zeroExtend g.2.2 x * φ x) =
      -(∫ x, zeroExtend g.1 x * deriv φ x) := by
  obtain ⟨ht,hdt⟩ := compact_c1_test_memLp φ hφ hdφ hcφ
  refine ⟨zeroExtend_memLp g.1, zeroExtend_memLp g.2.2,
    zeroExtend_integrable_mul_test g.2.2 φ ht,
    zeroExtend_integrable_mul_test g.1 (deriv φ) hdt, ?_⟩
  rw [zeroExtend_integral_mul_test, zeroExtend_integral_mul_test]
  exact (graph_weak_derivative_compact_test hg φ hφ hdφ hcφ).2.2

end CXS6105f.DirichletCore
