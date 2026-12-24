/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.SlowEnvelope

/-! LeanPool C19Core coarse-graining module. -/


@[expose] public section
namespace C19Core.CoarseGraining
open LeanDirac Complex
noncomputable section

variable {Site : Type}

/-- The third component of χ is the counterpropagating reference.
Both χ components are part of the same evolving vector. -/
def twoChiLayer (u : Site → ℂ) (a b c : ℂ) : VectorLayer Site :=
  fun i => (![a*u i, 0, 0], ![0, b*u i, c*star (u i)])

/-- Exported C19Core declaration: twoChiPsiRate. -/
def twoChiPsiRate (p s B D : ℝ) : ℝ := p+s+B*D/19^2

/-- Exported C19Core declaration: twoChiReferenceRate. -/
def twoChiReferenceRate (p s L : ℝ) : ℝ := p+calibrationWell s+L

/-- Exported C19Core declaration: twoChiProbeRate. -/
def twoChiProbeRate (p s L D : ℝ) : ℝ := twoChiReferenceRate p s L+p*D/19^2

/-- Exported C19Core declaration: stencil_twoChi. -/
private theorem stencil_twoChi (g : C19Lattice Site) (u : Site → ℂ) (L D : ℝ)
    (hu : ∀ i, normSq (u i) = 1)
    (h₁ : ∀ i, spectralRulerForce g u i = -(L : ℂ) * u i)
    (h₂ : ∀ i, spectralRulerForce g (fun i => u i ^ 2) i = -(D : ℂ) * u i ^ 2)
    (a b c : ℂ) (i : Site) :
    vectorStencil g (channels ∘ twoChiLayer u a b c) i =
      (![D * b * a * u i ^ 2, 0, 0],
        ![0, -(L : ℂ) * b * u i, -(L : ℂ) * c * star (u i)]) := by
  have hu' (j : Site) : u j * star (u j) = 1 := by simpa [hu j] using Complex.mul_conj (u j)
  have hc (j : Site) : u j * star (u j) * (c*a) = c*a := by rw [hu' j, one_mul]
  have hstar : spectralRulerForce g (fun i => star (u i)) i =
      -(L : ℂ) * star (u i) := by
    have hs := congrArg (star : ℂ → ℂ) (h₁ i)
    simpa [spectralRulerForce, star_sum, star_sub, Complex.real_smul, star_mul,
      mul_comm, mul_left_comm, mul_assoc] using hs
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ twoChiLayer u a b c) i) = _
    fin_cases j
    · have h0 :
          (∑ x, (-(2 * (c19Weight x : ℂ) *
            (b * u (g.neighbor i x) * (a * u (g.neighbor i x)))) +
              2 * (c19Weight x : ℂ) * (b * u i * (a * u i)))) =
            (D : ℂ) * b * a * u i ^ 2 := by
        calc
          _ = -(b * a) * spectralRulerForce g (fun i => u i ^ 2) i := by
            simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by push_cast; ring
          _ = _ := by rw [h₂]; ring
      simpa [vectorStencil, map_sum, map_smul, map_sub, eval, channels, twoChiLayer,
        wedge, Complex.real_smul] using h0
    · have h1 :
          (∑ x, (-(2 * (c19Weight x : ℂ) *
            (c * star (u (g.neighbor i x)) * (a * u (g.neighbor i x)))) +
              2 * (c19Weight x : ℂ) * (c * star (u i) * (a * u i)))) = 0 := by
        have hm (j : Site) : c * star (u j) * (a * u j) = c * a := by
          linear_combination hc j
        apply Finset.sum_eq_zero
        intro n _
        rw [hm, hm]
        ring
      simpa [vectorStencil, map_sum, map_smul, map_sub, eval, channels, twoChiLayer,
        wedge, Complex.real_smul] using h1
    · simp [vectorStencil, map_sum, map_smul, map_sub, eval, channels, twoChiLayer,
        wedge, Complex.real_smul]
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ twoChiLayer u a b c) i) = _
    have hB :
        (∑ x, 2 * (c19Weight x : ℂ) *
          (b * u (g.neighbor i x) - b * u i)) =
          -(L : ℂ) * b * u i := by
      calc
        _ = b * spectralRulerForce g u i := by
          simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by push_cast; ring
        _ = _ := by rw [h₁ i]; ring
    have hC :
        (∑ x, 2 * (c19Weight x : ℂ) *
          (c * star (u (g.neighbor i x)) - c * star (u i))) =
          -(L : ℂ) * c * star (u i) := by
      calc
        _ = c * spectralRulerForce g (fun i => star (u i)) i := by
          simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by push_cast; ring
        _ = _ := by rw [hstar]; ring
    fin_cases j
    · simp [vectorStencil, map_sum, eval, channels, twoChiLayer,
        Complex.real_smul]
    · simpa [vectorStencil, map_sum, eval, channels, twoChiLayer,
        Complex.real_smul, h₁ i] using hB
    · simpa [vectorStencil, map_sum, eval, channels, twoChiLayer,
        Complex.real_smul, hstar] using hC

/-- Exported C19Core declaration: twoChi_vector_force. -/
theorem twoChi_vector_force (g : C19Lattice Site) (u : Site → ℂ) (L D : ℝ)
    (hu : ∀ i, normSq (u i) = 1)
    (h₁ : ∀ i, spectralRulerForce g u i = -(L : ℂ) * u i)
    (h₂ : ∀ i, spectralRulerForce g (fun i => u i ^ 2) i = -(D : ℂ) * u i ^ 2)
    (a b c : ℂ) :
    let p := normSq a
    let B := normSq b
    let s := B+normSq c
    vectorForce g (twoChiLayer u a b c) =
      twoChiLayer u (-(twoChiPsiRate p s B D : ℝ) • a)
        (-(twoChiProbeRate p s L D : ℝ) • b)
        (-(twoChiReferenceRate p s L : ℝ) • c) := by
  have hin (z : ℂ) : star z*z = normSq z := by
    simpa [mul_comm] using Complex.mul_conj z
  funext i
  unfold vectorForce
  simp only [stencil_twoChi g u L D hu h₁ h₂]
  have hp : density ![a*u i, 0, 0] = normSq a := by
    simp [density, Fin.sum_univ_three, normSq_mul, hu]
  have hs : density ![0, b*u i, c*star (u i)] = normSq b + normSq c := by
    simp [density, Fin.sum_univ_three, normSq_mul, hu]
  have hi : star (u i)*u i = 1 := by rw [hin, hu]; norm_num
  have hx (z : ℂ) : star z * star (u i) * u i ^ 2 = (star z) * u i := by
    linear_combination (star z*u i)*hi
  have ha (x : ℂ) :
      star x * star (u i) * ((D : ℂ) * b * a * u i ^ 2) =
        (D : ℂ) * b * a * (star x * u i) := by
    linear_combination ((D : ℂ) * b * a) * hx x
  have hF0 :
      -(((normSq b : ℂ) + (normSq c : ℂ) + (normSq a : ℂ)) * (a * u i)) +
        -((19 ^ 2 : ℂ)⁻¹ *
          (star b * star (u i) * ((D : ℂ) * b * a * u i ^ 2))) =
         ((-(normSq b * D / 19 ^ 2) + (-normSq c + -normSq b + -normSq a) : ℝ) : ℂ) *
          a * u i := by
    rw [ha b, show (D : ℂ) * b * a * (star b * u i) =
      (D : ℂ) * a * u i * (star b * b) by ring, hin]
    push_cast
    ring
  have hF1 :
      -(((normSq a : ℂ) +
          (3 * ((normSq b : ℂ) + (normSq c : ℂ) - 19 ^ 2) ^ 5 / 19 ^ 8)) *
          (b * u i)) +
        (-(19 ^ 2 : ℂ)⁻¹ *
          (star a * star (u i) * ((D : ℂ) * b * a * u i ^ 2)) +
          -(L : ℂ) * b * u i) =
          ((-(normSq a * D / 19 ^ 2) +
            (-L + (-(3 * ((normSq b : ℝ) + normSq c - 19 ^ 2) ^ 5 / 19 ^ 8) +
              -normSq a)) : ℝ) : ℂ) * b * u i := by
    rw [ha a, show (D : ℂ) * b * a * (star a * u i) =
      (D : ℂ) * b * u i * (star a * a) by ring, hin]
    push_cast
    ring
  have hG0 :
      -(((normSq a : ℂ) +
          (3 * ((normSq b : ℂ) + (normSq c : ℂ) - 19 ^ 2) ^ 5 / 19 ^ 8)) *
          (c * star (u i))) + -(L : ℂ) * c * star (u i) =
        ((-L + (-(3 * ((normSq b : ℝ) + normSq c - 19 ^ 2) ^ 5 / 19 ^ 8) +
          -normSq a) : ℝ) : ℂ) * c * star (u i) := by
    push_cast
    ring
  have hG1 :
      -(((normSq a : ℂ) +
          (3 * ((normSq b : ℂ) + (normSq c : ℂ) - 19 ^ 2) ^ 5 / 19 ^ 8)) *
          (b * u i)) +
        (-(19 ^ 2 : ℂ)⁻¹ *
          (star a * star (u i) * ((D : ℂ) * b * a * u i ^ 2)) +
          -(L : ℂ) * b * u i) =
        ((-(normSq a * D / 19 ^ 2) +
            (-L + (-(3 * ((normSq b : ℝ) + normSq c - 19 ^ 2) ^ 5 / 19 ^ 8) +
              -normSq a)) : ℝ) : ℂ) * b * u i := hF1
  have hG2 :
      -(((normSq a : ℂ) +
          (3 * ((normSq b : ℂ) + (normSq c : ℂ) - 19 ^ 2) ^ 5 / 19 ^ 8)) *
          (c * star (u i))) + -(L : ℂ) * c * star (u i) =
        ((-L + (-(3 * ((normSq b : ℝ) + normSq c - 19 ^ 2) ^ 5 / 19 ^ 8) +
          -normSq a) : ℝ) : ℂ) * c * star (u i) := by
    push_cast
    ring
  apply Prod.ext <;> funext j <;> fin_cases j
  · simpa [localForce, onsiteGradient, stateOfLayer, hp, hs, transportResponse,
      twoChiLayer, wedgeAdjoint, c3ScaleReal, Complex.real_smul, twoChiPsiRate,
      twoChiProbeRate, twoChiReferenceRate, calibrationWell, Matrix.vecHead,
      Matrix.vecTail, density, Fin.sum_univ_three, normSq_mul, hu] using hF0
  · simp [localForce, onsiteGradient, stateOfLayer, transportResponse,
      twoChiLayer, wedgeAdjoint, c3ScaleReal, Complex.real_smul, twoChiPsiRate,
      twoChiProbeRate, twoChiReferenceRate, calibrationWell, Matrix.vecHead,
      Matrix.vecTail, density, Fin.sum_univ_three, normSq_mul, hu]
  · simp [localForce, onsiteGradient, stateOfLayer, transportResponse,
      twoChiLayer, wedgeAdjoint, c3ScaleReal, Complex.real_smul, twoChiPsiRate,
      twoChiProbeRate, twoChiReferenceRate, calibrationWell, Matrix.vecHead,
      Matrix.vecTail, density, Fin.sum_univ_three, normSq_mul, hu]
  · simp [localForce, onsiteGradient, stateOfLayer, transportResponse,
      twoChiLayer, wedgeAdjoint, c3ScaleReal, Complex.real_smul, twoChiPsiRate,
      twoChiProbeRate, twoChiReferenceRate, calibrationWell, Matrix.vecHead,
      Matrix.vecTail, density, Fin.sum_univ_three, normSq_mul, hu]
  · simpa [localForce, onsiteGradient, stateOfLayer, hp, hs, transportResponse,
      twoChiLayer, wedgeAdjoint, c3ScaleReal, Complex.real_smul, twoChiPsiRate,
      twoChiProbeRate, twoChiReferenceRate, calibrationWell, Matrix.vecHead,
      Matrix.vecTail, density, Fin.sum_univ_three, normSq_mul, hu] using hG1
  · simpa [localForce, onsiteGradient, stateOfLayer, hp, hs, transportResponse,
      twoChiLayer, wedgeAdjoint, c3ScaleReal, Complex.real_smul, twoChiPsiRate,
      twoChiProbeRate, twoChiReferenceRate, calibrationWell, Matrix.vecHead,
      Matrix.vecTail, density, Fin.sum_univ_three, normSq_mul, hu] using hG2

/-- Exported C19Core declaration: twoChiHistory. -/
def twoChiHistory (u : Site → ℂ) (p b c L D h : ℝ) (n : ℕ) : State Site :=
  let s := b + c
  stateOfLayer (twoChiLayer u (clockAmplitude p h (twoChiPsiRate p s b D) n)
    (clockAmplitude b h (twoChiProbeRate p s L D) n)
    (clockAmplitude c h (twoChiReferenceRate p s L) n))

/-- Exported C19Core declaration: twoChi_exact. -/
theorem twoChi_exact [Fintype Site] (g : C19Lattice Site) (u : Site → ℂ)
    (p b c L D h : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : ∀ i, normSq (u i) = 1)
    (h₁ : ∀ i, spectralRulerForce g u i = -(L : ℂ) * u i)
    (h₂ : ∀ i, spectralRulerForce g (fun i => u i ^ 2) i = -(D : ℂ) * u i ^ 2)
    (ht₁ : 0 ≤ centeredPhaseRateSq h (twoChiPsiRate p (b + c) b D))
    (ht₂ : 0 ≤ centeredPhaseRateSq h (twoChiProbeRate p (b + c) L D))
    (ht₃ : 0 ≤ centeredPhaseRateSq h (twoChiReferenceRate p (b + c) L)) (n : ℕ) :
    LeanGauge.advance h (c19Bond g) (twoChiHistory u p b c L D h n)
      (twoChiHistory u p b c L D h (n + 1)) = twoChiHistory u p b c L D h (n + 2) := by
  have hstep := native_vector_step g h (twoChiHistory u p b c L D h n)
    (twoChiHistory u p b c L D h (n + 1))
  rw [← stateOfLayer_vectorLayer (LeanGauge.advance _ (c19Bond g) _ _), hstep]
  congr 1
  simp only [twoChiHistory, vectorLayer_stateOfLayer, twoChi_vector_force g u L D hu h₁ h₂,
    clock_norm _ _ _ _ ht₁, clock_norm _ _ _ _ ht₂, clock_norm _ _ _ _ ht₃,
    normSq_ofReal, ← sq, Real.sq_sqrt hp, Real.sq_sqrt hb, Real.sq_sqrt hc]
  funext i
  simp only [two_nsmul]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [twoChiLayer, Complex.real_smul, clock_recurrence _ _ _ _ ht₁,
      clock_recurrence _ _ _ _ ht₂, clock_recurrence _ _ _ _ ht₃] <;> ring

/-- Exported C19Core declaration: periodicTwoChi. -/
def periodicTwoChi (N : ℕ) [NeZero N] (p b c h : ℝ) : ℕ → State (PeriodicCubicSite N) :=
  twoChiHistory (axisWave N) p b c (axisStencilRate (axisAngle N))
    (axisStencilRate (2 * axisAngle N)) h

/-- Exported C19Core declaration: periodic_twoChi_exact. -/
theorem periodic_twoChi_exact (N : ℕ) [NeZero N] (p b c h : ℝ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht₁ : 0 ≤ centeredPhaseRateSq h
      (twoChiPsiRate p (b + c) b (axisStencilRate (2 * axisAngle N))))
    (ht₂ : 0 ≤ centeredPhaseRateSq h
      (twoChiProbeRate p (b + c) (axisStencilRate (axisAngle N))
        (axisStencilRate (2 * axisAngle N))))
    (ht₃ : 0 ≤ centeredPhaseRateSq h
      (twoChiReferenceRate p (b + c) (axisStencilRate (axisAngle N)))) (n : ℕ) :
    LeanGauge.advance h (c19Bond (periodicC19Geometry N)) (periodicTwoChi N p b c h n)
      (periodicTwoChi N p b c h (n + 1)) = periodicTwoChi N p b c h (n + 2) := by
  apply twoChi_exact _ _ _ _ _ _ _ _ hp hb hc (axisWave_norm N) _ _ ht₁ ht₂ ht₃ n
  · simpa [Complex.real_smul] using axisWave_stencil N
  · simpa [Complex.real_smul] using axisWave_square_stencil N

/-- Exported C19Core declaration: chiWaveBeat. -/
def chiWaveBeat (q : State Site) (i : Site) : ℂ := q.chi i 1 * star (q.chi i 2)

/-- Exported C19Core declaration: twoChi_measured_beat. -/
theorem twoChi_measured_beat (u : Site → ℂ) (p b c L D h : ℝ) (n : ℕ) (i : Site) :
    chiWaveBeat (twoChiHistory u p b c L D h n) i =
      relativePhaseStep h (twoChiReferenceRate p (b + c) L)
          (twoChiProbeRate p (b + c) L D) ^ n *
        chiWaveBeat (twoChiHistory u p b c L D h 0) i := by
  simp [chiWaveBeat, relativePhaseStep, twoChiHistory, stateOfLayer, twoChiLayer,
    clockAmplitude, star_mul, mul_pow, star_pow]
  ring

/-- Exported C19Core declaration: twoChi_measured_psi_shift. -/
theorem twoChi_measured_psi_shift (u : Site → ℂ) (p b c b' c' L D h : ℝ)
    (hp : 0 ≤ p) (hs : b + c = b' + c') (n : ℕ) (i : Site) :
    (twoChiHistory u p b' c' L D h n).psi i 0 * star ((twoChiHistory u p b c L D h n).psi i 0) =
      (p : ℂ) * relativePhaseStep h (twoChiPsiRate p (b + c) b D)
        (twoChiPsiRate p (b + c) b' D) ^ n *
        (normSq (u i) : ℂ) := by
  simp only [twoChiHistory, stateOfLayer, twoChiLayer, Matrix.cons_val_zero, clockAmplitude]
  rw [← hs]
  simp only [relativePhaseStep, mul_pow, star_mul, star_pow]
  have hup : u i * star (u i) = normSq (u i) := Complex.mul_conj _
  have hsq : ((Real.sqrt p : ℝ) : ℂ)^2 = (p:ℂ) := by exact_mod_cast Real.sq_sqrt hp
  have hstar : star (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ) := Complex.conj_ofReal _
  rw [hstar]
  calc
    _ = ((Real.sqrt p : ℝ) : ℂ)^2 *
        (harmonicPhaseStep h (twoChiPsiRate p (b + c) b' D) ^ n *
          (star (harmonicPhaseStep h (twoChiPsiRate p (b + c) b D))) ^ n) *
        (u i * star (u i)) := by ring
    _ = _ := by rw [hsq, hup]

end
end C19Core.CoarseGraining
