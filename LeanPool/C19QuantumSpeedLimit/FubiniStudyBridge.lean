/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumSpeedLimit.Fidelity
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.RealDeriv

/-! # The native phase generator in the independent Fubini–Study metric

Tau Ceti's homogeneous metric contains a factor `1/π`. We retain that normalization explicitly.
The exact centered native phase generator determines the tangent and its projective norm; no
continuum Hamiltonian or external state dynamics is assumed. The native packet overlap supplies
the angle bound and the actual four-update equality case.
-/

@[expose] public section

namespace C19SpeedLimit

open Complex LeanDirac Finset
open scoped InnerProductSpace
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The normalized native modal coefficients viewed in a Euclidean complex Hilbert space. -/
def modalHilbertState (a : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 a

/-- The tangent supplied by the positive native phase generator. -/
def modalPhaseTangent (a : ι → ℂ) (ω : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun j => (ω j : ℂ) * I * a j)

/-- Continuous phase interpolation whose integer samples are exactly the committed native modes. -/
def modalPhaseInterpolation (a : ι → ℂ) (ω : ι → ℝ) (t : ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun j => Complex.exp (((t * ω j : ℝ) : ℂ) * I) * a j)

omit [Fintype ι] in
/-- The independent-metric tangent is the actual derivative of this interpolation at zero. -/
theorem modal_interpolation_tangent (a : ι → ℂ) (ω : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => modalPhaseInterpolation a ω t j) (modalPhaseTangent a ω j) 0 := by
  have hlin : HasDerivAt (fun z : ℂ => z * (ω j : ℂ) * I) ((ω j : ℂ) * I) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (ω j : ℂ)).mul_const I
  have h := ((Complex.hasDerivAt_exp ((0 : ℂ) * (ω j : ℂ) * I)).comp (0 : ℂ) hlin).mul_const (a j)
  simpa [modalPhaseInterpolation, modalPhaseTangent, PiLp.toLp_apply, Complex.ofReal_mul,
    Function.comp_def] using h.comp_ofReal (z := (0 : ℝ))

omit [Fintype ι] in
/-- No new evolution is assumed: on committed native ticks the interpolation agrees exactly
with the unchanged centered recurrence root. -/
theorem modal_interpolation_native_tick (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ) (j : ι)
    (hh : 0 < h) (hK : 0 ≤ K j) (hs : h ^ 2 * K j ≤ 4) :
    modalPhaseInterpolation a (fun k => frequency h (K k)) ((n : ℝ) * h) j = modeAt h K a n j := by
  unfold modalPhaseInterpolation modeAt
  rw [PiLp.toLp_apply, core_root_eq_exp hh.le hK hs, ← Complex.exp_natCast_mul]
  have hphase : (n : ℝ) * h * frequency h (K j) = n * tickAngle h (K j) := by
    unfold frequency
    field_simp
  rw [hphase]
  push_cast
  simp only [mul_assoc]

/-- Subtract only the common mean phase, which is a radial gauge direction in projective space. -/
def modalCenteredTangent (a : ι → ℂ) (ω : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun j => ((ω j - mean (fun k => normSq (a k)) ω : ℝ) : ℂ) * I * a j)

private theorem modal_state_norm_sq (a : ι → ℂ) (hn : ∑ j, normSq (a j) = 1) :
    ‖modalHilbertState a‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [modalHilbertState, PiLp.toLp_apply, Complex.sq_norm] using hn

private theorem centered_tangent_norm_sq (a : ι → ℂ) (ω : ι → ℝ) :
    ‖modalCenteredTangent a ω‖ ^ 2 = variance (fun j => normSq (a j)) ω := by
  rw [EuclideanSpace.norm_sq_eq, variance]
  apply Finset.sum_congr rfl
  intro j _
  simp only [modalCenteredTangent, PiLp.toLp_apply, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, mul_pow, Real.norm_eq_abs, sq_abs, Complex.sq_norm]
  ring

/-- The native modal generator's longitudinal coefficient is its weighted mean frequency. -/
private theorem modal_phase_inner_mean (a : ι → ℂ) (ω : ι → ℝ) :
    ⟪modalHilbertState a, modalPhaseTangent a ω⟫_ℂ =
      (mean (fun j => normSq (a j)) ω : ℂ) * I := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', modalHilbertState, modalPhaseTangent]
  change (∑ j, star (a j) * ((ω j : ℂ) * I * a j)) = _
  calc
    _ = ∑ j, ((normSq (a j) * ω j : ℝ) : ℂ) * I := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show star (a j) * ((ω j : ℂ) * I * a j) =
        (star (a j) * a j) * (ω j : ℂ) * I by ring,
        Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul]
    _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, mean]

/-- On a normalized state, Mathlib's orthogonal complement projection is exactly
the native mean-centered phase tangent. There is no additional evolution. -/
theorem modal_phase_projection (a : ι → ℂ) (ω : ι → ℝ)
    (hn : ∑ j, normSq (a j) = 1) :
    (ℂ ∙ modalHilbertState a)ᗮ.starProjection (modalPhaseTangent a ω) =
      modalCenteredTangent a ω := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    modal_state_norm_sq a hn, RCLike.ofReal_one, div_one, modal_phase_inner_mean]
  apply PiLp.ext
  intro j
  simp only [modalPhaseTangent, modalCenteredTangent, modalHilbertState, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub]
  ring

/-- The actual native phase generator has Fubini–Study squared speed equal to the native
frequency variance divided by the independent library's factor π. -/
theorem native_phase_fubiniStudy_variance (a : ι → ℂ) (ω : ι → ℝ)
    (hn : ∑ j, normSq (a j) = 1) :
    Real.pi * (TauCeti.fubiniStudyHermitian ℂ (modalHilbertState a)
      (modalPhaseTangent a ω) (modalPhaseTangent a ω)).re = variance (fun j => normSq (a j)) ω := by
  rw [TauCeti.fubiniStudyHermitian_apply_self, modal_phase_projection a ω hn,
    centered_tangent_norm_sq, modal_state_norm_sq a hn]
  change Real.pi * (variance (fun j => normSq (a j)) ω / (Real.pi * 1)) = _
  rw [mul_one]
  field_simp [Real.pi_ne_zero]

/-- The existing exact tick overlap obeys a projective speed bound expressed with the imported
Fubini–Study metric of the native generator, not a separate tight-binding model. -/
theorem native_packet_fubiniStudy_angle (L : ℕ) [NeZero L] {h : ℝ}
    (hs : StableBand h) (a : PacketMode L → ℂ) (hn : ∑ k, normSq (a k) = 1) (n : ℕ) :
    Real.arccos ‖nativeOverlap L (packet L h a 0) (packet L h a n)‖ ≤
      ((n : ℝ) * h) * Real.sqrt (Real.pi * (TauCeti.fubiniStudyHermitian ℂ (modalHilbertState a)
        (modalPhaseTangent a (fun k => frequency h (packetRates L k)))
        (modalPhaseTangent a (fun k => frequency h (packetRates L k)))).re) := by
  rw [native_phase_fubiniStudy_variance a _ hn]
  exact native_packet_angle L hs a hn n

/-- Nontrivial equality on the actual native period-four extremal packet. Tick four reaches an
orthogonal state and saturates the imported metric speed bound, while ticks below four do not. -/
theorem four_tick_fubiniStudy_witness :
    ∃ h, StableBand h ∧
      nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket 4) = 0 ∧
      (4 : ℝ) * h * Real.sqrt (Real.pi * (TauCeti.fubiniStudyHermitian ℂ
        (modalHilbertState edgePacket)
        (modalPhaseTangent edgePacket (fun k => frequency h (packetRates 4 k)))
        (modalPhaseTangent edgePacket (fun k => frequency h (packetRates 4 k)))).re) = Real.pi / 2 ∧
      ∀ n : ℕ, n < 4 → nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket n) ≠ 0 := by
  obtain ⟨h, hs, hz, he, hlt⟩ := four_tick_native_witness
  refine ⟨h, hs, hz, ?_, hlt⟩
  rw [native_phase_fubiniStudy_variance edgePacket _ edgePacket_normalized]
  exact he

end
end C19SpeedLimit
