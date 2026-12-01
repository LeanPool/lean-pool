/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitPhysicalProfileLower

/-! C149/C003-B DRE44: product-endpoint physical lower family.
Sources: DRE39 (39.1), (39.14), section 5; DRE41 sections 2.4--2.5;
DRE44 Proposition 44.2's degree-zero construction. For every fixed faithful
trace-one finite helper, C0=tau, full U0, empty U1 and RAW rate g0=xi
give input coefficient xi and output coefficient (1-c^2) min(xi,beta).
The SAME exact-input calibrated h(T) realizes both coefficients. The actual
coherent supported exact/budget profile inherits the lower bound.
No finite-time Bernoulli tensor identity, xi=0 endpoint, upper bound,
full H equality, or repeated-helper profile equality is asserted. -/

@[expose] public section



noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.ProductPhysicalLower
open C149.DRE44.OnePlaneNativeY C149.DRE44.QubitPhysicalProfileLower
open C149.DRE41.ExactInputCalibration C149.DRE41.ExactInputOutput
open C149.DRE41.PhysicalWitness C149.DRE41.InputUmegaki
open C149.DRE41.FixedOutputUmegaki C149.DRE41.NoisyOutputOrder
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE43Completion C149.DRE43ThresholdSupport
open C003B.QuantumEntropy C003B.PositiveTrace C003B.BlockGap

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [DecidableEq H] [Nonempty H] in
lemma emptyFrame_isometry :
    (0 : Matrix H (Fin 0) ℂ)ᴴ*(0 : Matrix H (Fin 0) ℂ)=1 := by
  ext i
  exact Fin.elim0 i

omit [Nonempty H] in
/-- Full/empty inverse-dual mass with the unchanged physical comparison. -/
lemma full_empty_frameMass (tau : Matrix H H ℂ) (ht : trace tau = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    frameMass tau 0 c (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)=1-c^2 := by
  rw [frameMass,physical_mass_eq _ _ c hc hc1 _ _ (by simp) emptyFrame_isometry,
    comparisonMass_empty_right _ _ c hc hc1]
  simp [mass_eq_compressed_trace,C003B.BlockGap.rTr,ht]

omit [Nonempty H] in
/-- The raw coefficient remains xi even when xi exceeds the output cap beta. -/
lemma product_rawInputCoefficient (tau : Matrix H H ℂ) (ht : trace tau = 1)
    (xi alpha : ℝ) :
    rawInputCoefficient tau tau (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
      (fun _ => xi) (fun _ => alpha)=xi := by
  rw [rawInputCoefficient,C149.DRE44.QubitFaithfulExactLower.inputCoefficient_const,
    C149.DRE44.QubitFaithfulExactLower.inputCoefficient_const]
  simp [mass_eq_compressed_trace,C003B.BlockGap.rTr,ht]

omit [Nonempty H] in
/-- Evaluate nativeY itself by its accepted constant-rate threshold theorem.
The empty label has no physical rate direction; its dummy rate is alpha. -/
theorem product_nativeY (tau : Matrix H H ℂ) (ht : trace tau = 1)
    (c xi alpha beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hxi : 0 < xi) (ha : 0 < alpha) (hab : alpha ≤ beta) :
    nativeY tau tau c (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
      (fun _ => xi) (fun _ => alpha) alpha beta=(1-c^2)*min xi beta := by
  rw [nativeY_constant_rates tau tau c hc hc1 _ _ (by simp) emptyFrame_isometry
    xi alpha alpha beta hxi ha ha hab]
  simp only [sub_self,full_empty_frameMass tau ht c hc hc1,frameMass_empty,
    mul_zero,add_zero]
  ring

/-- The literal DRE41 full/empty reference along the calibrated scale. -/
def productReference (tau : Matrix H H ℂ) (xi alpha : ℝ) (h T : ℝ) :=
  physicalState (CFC.sqrt tau) tau (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
    (scaledRates h (fun _ => xi)) (scaledRates h (fun _ => alpha)) T

/-- The noisy product reference with rate `h * xi` in the identity frame and an empty second
frame. -/
def productNoisyReference (tau : Matrix H H ℂ) (xi alpha : ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (h T : ℝ) :=
  physicalOutput (CFC.sqrt tau) tau (1 : Matrix H H ℂ) (0 : Matrix H (Fin 0) ℂ)
    (scaledRates h (fun _ => xi)) (scaledRates h (fun _ => alpha)) sigma0 sigma1 T

/-- One faithful exact-helper physical path realizes every requested real-time
input x(T)/T->xi>0 and has actual noisy output coefficient a min(xi,beta).
No smoothness of the requested path or source noise is added. -/
theorem exists_product_faithful_exact
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ h : ℝ → ℝ, Tendsto h atTop (𝓝 1) ∧
      (∀ᶠ T : ℝ in atTop,
        h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧
        FaithfulWithMarginal (comparisonState tau tau T) tau ∧
        FaithfulWithMarginal (productReference tau xi alpha (h T) T) tau ∧
        quantumRelEntropy (comparisonState tau tau T)
          (productReference tau xi alpha (h T) T)=x T ∧
        (comparisonOutput tau tau sigma0 sigma1 T).PosDef ∧
        trace (comparisonOutput tau tau sigma0 sigma1 T)=1 ∧
        (productNoisyReference tau xi alpha sigma0 sigma1 (h T) T).PosDef ∧
        trace (productNoisyReference tau xi alpha sigma0 sigma1 (h T) T)=1) ∧
      Tendsto (fun T => quantumRelEntropy (comparisonOutput tau tau sigma0 sigma1 T)
        (productNoisyReference tau xi alpha sigma0 sigma1 (h T) T)/T)
        atTop (𝓝 ((1-c^2)*min xi beta)) := by
  have hin := product_rawInputCoefficient tau ht xi alpha
  have hraw : 0<rawInputCoefficient tau tau (1 : Matrix H H ℂ)
      (0 : Matrix H (Fin 0) ℂ) (fun _ => xi) (fun _ => alpha) := by
    rw [hin]
    exact hxi
  have hlim : Tendsto (fun T : ℝ => x T/T) atTop
      (𝓝 (rawInputCoefficient tau tau (1 : Matrix H H ℂ)
        (0 : Matrix H (Fin 0) ℂ) (fun _ => xi) (fun _ => alpha))) := by
    rw [hin]
    exact hx
  obtain ⟨h,hh,hev,hout⟩ := source_physical_exact_input_output
    (fun _ : H => xi) (fun _ : Fin 0 => alpha)
    (fun _ => hxi) (fun _ => ha) c hc hc1 sigma0 sigma1 ha hab hkappa hK
    htau ht (by simp) emptyFrame_isometry (by simp) htau.posSemidef le_rfl
    hnoise x hraw hlim
  refine ⟨h,hh,hev,?_⟩
  simpa only [productNoisyReference,product_nativeY tau ht c xi alpha beta
    hc.le hc1 hxi ha hab] using hout

/-- Both exact and budget domains inherit the actual physical lower family;
source floors derive finite output boundedness on the same relevant tail. -/
theorem product_physical_profile_lower
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)).Nonempty ∧
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)) ∧
      (1-c^2)*min xi beta-eps≤
        noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T := by
  obtain ⟨h,hh,hev,houtlim⟩ := exists_product_faithful_exact tau htau ht
    c alpha beta xi hc hc1 ha hab hxi sigma0 sigma1 hkappa hK hnoise x hx
  intro eps heps
  have hlower := (tendsto_order.mp houtlim).1
    ((1-c^2)*min xi beta-eps) (sub_lt_self _ heps)
  filter_upwards [hev,hnoise,hlower,eventually_gt_atTop (0:ℝ)] with T hevT hnT hlT hT
  obtain ⟨P,hP,hPA,hPB⟩ := faithful_exact_admissible tau mode _ _
    hevT.2.1 hevT.2.2.1 (x T) hevT.2.2.2.1
  have hb := noisyOutputValues_bddAbove tau htau ht mode (x T)
    (sigma0 T) (sigma1 T) hnT.1 hnT.2.1 hnT.2.2.1 hnT.2.2.2.1
    (kappa*Real.exp (-T*alpha)) (kappa*Real.exp (-T*beta))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hnT.2.2.2.2.1 hnT.2.2.2.2.2.1
  have hvalue : noisyOutputValue (sigma0 T) (sigma1 T) P =
      quantumRelEntropy (comparisonOutput tau tau sigma0 sigma1 T)
        (productNoisyReference tau xi alpha sigma0 sigma1 (h T) T) := by
    rw [noisyOutputValue,hPA,hPB]
    rfl
  have hy : noisyOutputValue (sigma0 T) (sigma1 T) P ∈
      noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T) := ⟨P,hP,rfl⟩
  refine ⟨⟨_,hy⟩,hb,?_⟩
  have hsup := div_le_div_of_nonneg_right (le_csSup hb hy) hT.le
  rw [hvalue] at hsup
  exact hlT.le.trans hsup

/-- Actual full coherent supported physical profile liminf lower bound. -/
theorem product_physical_profile_liminf
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    ((1-c^2)*min xi beta:EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop := by
  apply ereal_le_liminf_of_eventual_eps_lower
  intro eps heps
  filter_upwards [product_physical_profile_lower tau htau ht c alpha beta xi
    hc hc1 ha hab hxi sigma0 sigma1 hkappa hK hnoise x hx mode eps heps] with T hT
  exact hT.2.2

end C149.DRE44.ProductPhysicalLower
