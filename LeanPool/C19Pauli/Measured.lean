/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Action

/-! Directional bounds with the normalized V3.7 phase charge and sharp witnesses. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

variable {L : ℕ} [NeZero L] (q : PeriodicCubicMomentum L → UniformCell2)

/-- Half the difference of the two action-normalized spin fractions. -/
def reading (u : Direction) := (share q u 1 - share q u (-1)) / 2

/-- The three coordinate means read from the same periodic packet. -/
def polarization : Direction :=
  ⟨reading q (axisDir 0), reading q (axisDir 1), reading q (axisDir 2)⟩

theorem reading_eq (hq : ∃ k, q k ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    reading q u = mean Finset.univ (modes q) u := by
  rw [reading, share_eq, share_eq]
  exact (spin_weights Finset.univ (modes q) (by rw [native_power]; exact charge_pos q hq) u hu).2.1

theorem polarization_eq (hq : ∃ k, q k ≠ 0) :
    polarization q = meanVector Finset.univ (modes q) := by
  unfold polarization
  rw [reading_eq q hq _ (axis_unit 0), reading_eq q hq _ (axis_unit 1),
    reading_eq q hq _ (axis_unit 2)]
  rfl

/-- The cross product need not be a unit direction. Its expectation is
reconstructed from three unit readings with the identical denominator. -/
theorem action_uncertainty (hq : ∃ k, q k ≠ 0) (u v : Direction)
    (hu : u.dot u = 1) (hv : v.dot v = 1) :
    |(u.cross v).dot (polarization q)| / 2 ≤
      Real.sqrt (measuredVariance q u) * Real.sqrt (measuredVariance q v) := by
  rw [polarization_eq q hq, ← mean_dot, measured_eq q hq u hu, measured_eq q hq v hv]
  exact directional_product _ _ (by rw [native_power]; exact charge_pos q hq) u v

theorem action_gap (hq : ∃ k, q k ≠ 0) (u v : Direction)
    (hu : u.dot u = 1) (hv : v.dot v = 1) :
    measuredVariance q u * measuredVariance q v -
      (u.dot v / 4 - reading q u * reading q v)^2 - ((u.cross v).dot (polarization q) / 2)^2 =
      (u.cross v).dot (u.cross v) * (1 - 4 * (polarization q).dot (polarization q)) / 16 := by
  have hp : 0 < power Finset.univ (modes q) := by rw [native_power]; exact charge_pos q hq
  rw [polarization_eq q hq, ← mean_dot, measured_eq q hq u hu, measured_eq q hq v hv,
    reading_eq q hq u hu, reading_eq q hq v hv, ← cov_formula _ _ hp]
  exact covariance_gap _ _ hp u v

/-- A basis polarization at zero momentum with all other modes empty. -/
def prepared (L : ℕ) (i : Fin 2) (k : PeriodicCubicMomentum L) : UniformCell2 :=
  if k = 0 then basis i else 0

theorem prepared_live (L : ℕ) (i : Fin 2) : ∃ k, prepared L i k ≠ 0 := by
  refine ⟨0, ?_⟩
  intro h
  simpa [prepared, basis] using congrFun h i

theorem prepared_eigen (L : ℕ) (i : Fin 2) (k : PeriodicCubicMomentum L) :
    along (axisDir 0) (modes (prepared L i) k) =
      fun j => ((if i = 0 then -1/2 else 1/2 : ℝ) : ℂ) * modes (prepared L i) k j := by
  rw [along_axis]
  by_cases hk : k = 0
  · subst k
    have hz : periodicQuantizedMomentum L 0 = 0 := by
      funext j
      simp [periodicQuantizedMomentum]
    simp only [modes, hz, prepared, ↓reduceIte, spinor, canonicalSpectralMomentumReadout]
    rw [canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos 0).ne']
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [standardCubicalSpin, standardCubicalPlaneBivector, standardCubicalGamma,
        cubicalStandardAlphaX, cubicalStandardAlphaY, normalizedPositiveFrequencyEmbedding,
        positivePauliSpatial, basis] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp only [modes, prepared, ite_eq_right hk, spinor, canonicalSpectralMomentumReadout]
    rw [canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos _).ne']
    funext j
    fin_cases j <;> simp [standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaX, cubicalStandardAlphaY,
      normalizedPositiveFrequencyEmbedding, positivePauliSpatial]

theorem prepared_mean (L : ℕ) [NeZero L] (i : Fin 2) :
    mean Finset.univ (modes (prepared L i)) (axisDir 0) =
      (if i = 0 then -1/2 else 1/2 : ℝ) := by
  let F := modes (prepared L i)
  let r : ℝ := if i = 0 then -1/2 else 1/2
  have hp : 0 < power Finset.univ F := by
    rw [native_power]
    exact charge_pos _ (prepared_live L i)
  have he (k : PeriodicCubicMomentum L) : entry (axisDir 0) (F k) =
      r * cubicalCell4Density (F k) := by
    unfold entry F
    rw [prepared_eigen]
    have h (z : CubicalCell4) : cubicalCell4Inner z (fun j => (r : ℂ)*z j) =
        r * cubicalCell4Inner z z := by
      simp only [cubicalCell4Inner, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [h, inner_self, Complex.re_ofReal_mul, Complex.ofReal_re]
  change (∑ k, entry (axisDir 0) (F k)) / power Finset.univ F = r
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_div_cancel_right₀ r hp.ne'

/-- Both signs saturate the sum bound on every nonempty torus. -/
theorem action_sharp (L : ℕ) [NeZero L] (i : Fin 2) :
    let a := prepared L i
    reading a (axisDir 0) = (if i = 0 then -1/2 else 1/2 : ℝ) ∧
    measuredVariance a (axisDir 0) + measuredVariance a (axisDir 1) +
      measuredVariance a (axisDir 2) = 1/2 := by
  dsimp only
  have hq := prepared_live L i
  have hp : 0 < power Finset.univ (modes (prepared L i)) := by
    rw [native_power]
    exact charge_pos _ hq
  rw [reading_eq _ hq _ (axis_unit 0), prepared_mean,
    measured_eq _ hq _ (axis_unit 0), measured_eq _ hq _ (axis_unit 1),
    measured_eq _ hq _ (axis_unit 2)]
  refine ⟨rfl, (total_equality _ _ hp).2 ?_⟩
  apply le_antisymm (polarization_bound _ _ hp)
  unfold Direction.dot meanVector
  simp only [prepared_mean]
  split <;> nlinarith [sq_nonneg (mean Finset.univ (modes (prepared L i)) (axisDir 1)),
    sq_nonneg (mean Finset.univ (modes (prepared L i)) (axisDir 2))]

/-- The projected norm measured in the original eight coordinates, in each
sector separately. Sum over the same periodic Fourier modes as the charge. -/
def cornerShare (b : Bool) (u : Direction) (r : ℝ) : ℝ :=
  let a := fun k => embed b (modes q k)
  let f := fun k => project8 u r (a k)
  (∑ k, inner8 (f k) (f k)).re / (∑ k, inner8 (a k) (a k)).re

theorem corner_share_eq (b : Bool) (u : Direction) (r : ℝ) :
    cornerShare q b u r = share q u r := by
  rw [share_eq]
  simp only [cornerShare, embed_project, embed_pair, inner_self, ← Finset.mul_sum,
    ← Complex.ofReal_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, zero_mul, sub_zero, fraction, power]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Either eight-corner sector gives the same action-normalized pair. -/
theorem corner_action (hq : ∃ k, q k ≠ 0) (b : Bool) (u : Direction) (hu : u.dot u = 1) :
    (∀ r : ℝ, r ^ 2 = 1 →
      cornerShare q b u r = raw q u r / actionCharge q ∧
      0 ≤ cornerShare q b u r ∧ cornerShare q b u r ≤ 1) ∧
    cornerShare q b u 1 + cornerShare q b u (-1) = 1 ∧
    cornerShare q b u 1 * cornerShare q b u (-1) = measuredVariance q u := by
  have hp : 0 < power Finset.univ (modes q) := by rw [native_power]; exact charge_pos q hq
  have hs (r : ℝ) (hr : r ^ 2 = 1) :
      cornerShare q b u r = 1/2 + r * mean Finset.univ (modes q) u := by
    rw [corner_share_eq, share_eq, spin_fraction _ _ hp u hu r hr]
  have hpos (r : ℝ) : 0 ≤ cornerShare q b u r := by
    rw [corner_share_eq, share_eq]
    exact fraction_nonneg _ _ hp _ _
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, hpos r, ?_⟩
    · rw [corner_share_eq, share, measured_weight]
    · have h := hpos (-r)
      rw [hs (-r) (by rwa [neg_sq])] at h
      rw [hs r hr]
      linarith
  · rw [hs 1 (by norm_num), hs (-1) (by norm_num)]
    ring
  · rw [corner_share_eq, corner_share_eq, measuredVariance]

theorem corner_sum (hq : ∃ k, q k ≠ 0) (b : Bool) :
    let term := fun a => cornerShare q b (axisDir a) 1 * cornerShare q b (axisDir a) (-1)
    1/2 ≤ term 0 + term 1 + term 2 := by
  dsimp only
  rw [(corner_action q hq b _ (axis_unit 0)).2.2,
    (corner_action q hq b _ (axis_unit 1)).2.2,
    (corner_action q hq b _ (axis_unit 2)).2.2]
  exact action_sum q hq

end C19Pauli
