/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralPhysicalProfileLimit
public import LeanPool.C149.C149RepeatedAllocationPaths
public import LeanPool.C149.C149QubitFaithfulHPath
public import LeanPool.C149.C149GeneralAllocationScalar

/-! General equal-weight physical lower construction. Each block uses the
accepted actual exactly calibrated faithful profile path. The source noise is
shared, N is fixed before the noise limit, and zero-input blocks are included.
No classical-allocation upper bound or literal qubit formula is assumed. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.GeneralRepeatedAllocationLower
open C149.GeneralRateProfile C149.GeneralPhysicalProfileLimit
open C149.DRE44.PhysicalProfileSupremum C149.DRE41.FixedOutputUmegaki
open C149.DRE41.PhysicalWitness C149.DRE41.InputUmegaki
open C149.DRE41.NoisyOutputOrder C149.DRE41.ExactInputCalibration
open C149.DRE44.QubitFaithfulHPath C149.DRE44.QubitFaithfulExactLower
open C149.RepeatedAllocationPaths C149.RepeatedDirectSum C149.RepeatedPhysicalAllocation
open C149.TwoEigenvalueGeometricWrapper C003B.QuantumEntropy

theorem exists_faithful_profile_path {J : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J]
    (tau : Matrix J J ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ P : ℝ → PSDPair J,
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs tau .exact (x T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (profile tau c alpha beta xi)) := by
  obtain ⟨S0,S1,C0,U0,U1,gamma0,gamma1,h,hdata,hpaths,hlower⟩ :=
    C149.GeneralExactProfileLower.positive_profile_path_and_liminf tau htau ht
      alpha beta ha hab c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx
  rcases hpaths with ⟨hh,hev,hlim⟩
  let A (T : ℝ) := comparisonState tau C0 T
  let B (T : ℝ) := physicalState (CFC.sqrt tau) tau U0 U1
    (scaledRates (h T) gamma0) (scaledRates (h T) gamma1) T
  have hAB : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) tau ∧
      FaithfulWithMarginal (B T) tau ∧ quantumRelEntropy (A T) (B T)=x T := by
    filter_upwards [hev] with T hT
    exact ⟨hT.2.1,hT.2.2.1,hT.2.2.2⟩
  obtain ⟨P,hP⟩ := exists_profile_path tau A B x hAB
  refine ⟨P,?_,?_⟩
  · filter_upwards [hP] with T hT
    exact ⟨hT.1,hT.2.1,hT.2.2.1⟩
  · apply Tendsto.congr' (f₁ := fun T => quantumRelEntropy
      (comparisonOutput tau C0 sigma0 sigma1 T)
      (physicalOutput (CFC.sqrt tau) tau U0 U1
        (scaledRates (h T) gamma0) (scaledRates (h T) gamma1) sigma0 sigma1 T)/T) _ hlim
    filter_upwards [hP] with T hT
    rw [noisyOutputValue,hT.2.2.2.1,hT.2.2.2.2]
    rfl

theorem exists_faithful_zero_profile_path {J : Type*} [Fintype J] [DecidableEq J]
    (tau : Matrix J J ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ P : ℝ → PSDPair J,
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs tau .exact 0) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (0:ℝ)) := by
  let A (T : ℝ) := comparisonState tau tau T
  have hfaith : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) tau :=
    comparisonState_faithful_eventually htau ht htau.posSemidef le_rfl
  have hAB : ∀ᶠ T : ℝ in atTop, FaithfulWithMarginal (A T) tau ∧
      FaithfulWithMarginal (A T) tau ∧ quantumRelEntropy (A T) (A T)=0 := by
    filter_upwards [hfaith] with T hT
    exact ⟨hT,hT,by simp [quantumRelEntropy,C003B.PositiveTrace.rTr]⟩
  obtain ⟨P,hP⟩ := exists_profile_path tau A A (fun _ => 0) hAB
  refine ⟨P,?_,?_⟩
  · filter_upwards [hP] with T hT
    exact ⟨hT.1,hT.2.1,hT.2.2.1⟩
  · apply Tendsto.congr' (f₁ := fun _ : ℝ => (0:ℝ)) _ tendsto_const_nhds
    filter_upwards [hP] with T hT
    rw [noisyOutputValue,hT.2.2.2.1,hT.2.2.2.2]
    simp [quantumRelEntropy,C003B.PositiveTrace.rTr]

theorem exists_faithful_proportional_profile_path {J : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J]
    (tau : Matrix J J ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (s : ℝ → ℝ) (hs : Tendsto (fun T : ℝ => s T/T) atTop (𝓝 (1:ℝ))) :
    ∃ P : ℝ → PSDPair J,
      (∀ᶠ T : ℝ in atTop, (P T).comparison.PosDef ∧ (P T).reference.PosDef ∧
        P T ∈ admissiblePairs tau .exact (xi*s T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T)
        atTop (𝓝 (profile tau c alpha beta xi)) := by
  rcases hxi.eq_or_lt with hz | hp
  · have hxi0 : xi=0 := hz.symm
    subst xi
    rw [profile_zero tau c alpha beta htau.posSemidef hc.le hc1 ha.le
      (ha.le.trans hab) hab]
    simpa only [zero_mul] using exists_faithful_zero_profile_path tau htau ht sigma0 sigma1
  · apply exists_faithful_profile_path tau htau ht c alpha beta xi hc hc1 ha hab hp
      sigma0 sigma1 hkappa hK hnoise
    simpa only [mul_div_assoc,mul_one] using hs.const_mul xi

/-- A full finite nonnegative list is physically realized at the prescribed
repeated spectrum. Its mean is exactly the requested path at each sufficiently
late noise value; the output coefficient is the mean of actual qubit profiles. -/
theorem exists_allocation_path {N : ℕ} (hN : 0 < N)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 < xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i = xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ Q : ℝ → PSDPair (Fin N ⊕ Fin N),
      (∀ᶠ T : ℝ in atTop,
        Q T ∈ admissiblePairs (repeatedHelper N p q) .exact (x T)) ∧
      Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (Q T)/T)
        atTop (𝓝 ((N:ℝ)⁻¹ * ∑ i, profile (C149.DRE44OnePlane.tau p q) c alpha beta (v i))) := by
  classical
  let s (T : ℝ) := x T/xi
  have hs : Tendsto (fun T : ℝ => s T/T) atTop (𝓝 (1:ℝ)) := by
    have hs' : Tendsto (fun T : ℝ => (x T/T)/xi) atTop (𝓝 (1:ℝ)) := by
      simpa only [div_self hxi.ne'] using hx.div_const xi
    apply hs'.congr'
    filter_upwards [] with T
    dsimp [s]
    ring
  obtain ⟨htau,ht⟩ := tau_faithful p q hp hq hpq
  have hex (i : Fin N) := exists_faithful_proportional_profile_path
    (C149.DRE44OnePlane.tau p q) htau ht c alpha beta (v i) hc hc1 ha hab (hv i)
    sigma0 sigma1 hkappa hK hnoise s hs
  choose P hP hy using hex
  obtain ⟨hqP,hl⟩ := repeatedPair_path hN p q hp hq hpq P
    (fun i T => v i*s T)
    (fun i => profile (C149.DRE44OnePlane.tau p q) c alpha beta (v i)) hP
    sigma0 sigma1 c alpha beta kappa K hkappa hnoise hy
  refine ⟨fun T => repeatedPair N (fun i => P i T),?_,hl⟩
  filter_upwards [hqP] with T hT
  have he : (N:ℝ)⁻¹ * ∑ i, v i*s T=x T := by
    rw [← Finset.sum_mul,← mul_assoc,hmean]
    dsimp [s]
    exact mul_div_cancel₀ (x T) hxi.ne'
  rwa [he] at hT

theorem repeatedHelper_trace_one {N : ℕ} (hN : 0 < N) (p q : ℝ) (hpq : p + q = 1) :
    trace (repeatedHelper N p q)=1 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [repeatedHelper,Matrix.trace,Matrix.diag,Fintype.sum_sum_type]
  have hpqC : (p:ℂ)+(q:ℂ)=1 := by exact_mod_cast hpq
  have hnC : (N:ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp [hnC]
  exact hpqC

/-- Each finite average is below the actual repeated-helper rate profile.
This follows from actual physical paths and their independently accepted
physical limit; no direct-sum optimality or allocation equality is assumed. -/
theorem allocation_le_with_noise {N : ℕ} (hN : 0 < N)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (xi : ℝ) (hxi : 0 < xi)
    (hmean : (N : ℝ)⁻¹ * ∑ i, v i = xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1) :
    (N:ℝ)⁻¹ * ∑ i, profile (C149.DRE44OnePlane.tau p q) c alpha beta (v i) ≤
      profile (repeatedHelper N p q) c alpha beta xi := by
  let : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0,hN⟩⟩
  let x (T : ℝ) := xi*T
  have hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with T hT
    dsimp [x]
    exact (mul_div_cancel_right₀ xi hT).symm
  have hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    exact mul_nonneg hxi.le hT
  obtain ⟨Q,hQ,hlim⟩ := exists_allocation_path hN p q hp hq hpq c alpha beta hc hc1 ha hab
    v hv xi hxi hmean sigma0 sigma1 hkappa hK hnoise x hx
  have htau := repeatedHelper_posDef N hN p q hp hq
  have ht := repeatedHelper_trace_one hN p q hpq
  have hproflim := (four_physical_profiles_tendsto (repeatedHelper N p q) htau ht
    alpha beta ha hab c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise
    x xi hxi.le hx0 hx .exact).1
  apply le_of_tendsto_of_tendsto hlim hproflim
  filter_upwards [hQ,hnoise,eventually_gt_atTop (0:ℝ)] with T hQT hn hT
  have hb := C149.DRE44.QubitPhysicalProfileLower.noisyOutputValues_bddAbove
    (repeatedHelper N p q) htau ht .exact (x T) (sigma0 T) (sigma1 T)
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*alpha)) (kappa*Real.exp (-T*beta))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  apply div_le_div_of_nonneg_right ?_ hT.le
  exact le_csSup hb ⟨Q T,hQT,rfl⟩

end C149.GeneralRepeatedAllocationLower
