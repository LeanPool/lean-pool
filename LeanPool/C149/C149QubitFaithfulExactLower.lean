/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149OnePlaneNativeY
public import LeanPool.C149.C149DRE41ExactInputOutput

/-! C149/C003-B DRE44: fixed-z faithful exact-input lower construction.
DRE39 (39.16)--(39.19), DRE41 §§2.4--2.5, DRE44 Prop.44.2.
The raw label-zero rate is allowed to exceed beta. This module constructs one
fixed physical witness for each z and positive xi. It asserts no profile
supremum, compact maximization, scalar contact identity, or upper bound. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.QubitFaithfulExactLower
open C149.OnePlaneScalar C149.DRE44OnePlane C149.DRE44.OnePlaneNativeY
open C149.DRE41.ExactInputCalibration C149.DRE41.ExactInputOutput
open C149.DRE41.InputLog C149.DRE41.InputSandwich C149.DRE41.PhysicalWitness
open C149.DRE41.FixedOutputUmegaki C149.DRE41.NoisyOutputOrder
open C149.DRE41.InputUmegaki C003B.QuantumEntropy C003B.PositiveTrace
open C003B.BlockGap C149.DRE43Completion

/-- Literal fixed-z function G_z(xi) of DRE39 (39.1)/(39.17). -/
def fixedZValue (p q c alpha beta z xi : ℝ) : ℝ :=
  C149.DRE43LocalPhysicalObjective.bValue c z * min xi (alpha*z) +
    (1-c^2)*min (max (xi-alpha*z) 0) ((beta-alpha)*mPlus p q z)

/-- Equal positive raw rates below the first cap; label-zero padding above it. -/
def rawRate0 (p q alpha z xi : ℝ) : ℝ :=
  if xi≤alpha*z then xi/z else alpha+(xi-alpha*z)/mPlus p q z
/-- The label-one raw rate, equal to `xi / z` up to input `alpha * z` and to `alpha` above that
threshold. -/
def rawRate1 (alpha z xi : ℝ) : ℝ :=
  if xi≤alpha*z then xi/z else alpha

theorem mPlus_pos (p q z : ℝ) (hz : 0 < z) : 0 < mPlus p q z := by
  dsimp [mPlus]
  linarith [Real.sqrt_nonneg (z*(z-4*p*q))]

/-- Raw-rate positivity and their literal weighted input sum, with no cap on g0. -/
theorem raw_rates (p q alpha z xi : ℝ) (hz : 0 < z) (ha : 0 < alpha) (hx : 0 < xi) :
    0<rawRate0 p q alpha z xi ∧ 0<rawRate1 alpha z xi ∧
    rawRate1 alpha z xi≤rawRate0 p q alpha z xi ∧
    mPlus p q z*rawRate0 p q alpha z xi+
      (z-mPlus p q z)*rawRate1 alpha z xi=xi := by
  have hm := mPlus_pos p q z hz
  by_cases h : xi≤alpha*z
  · simp only [rawRate0,rawRate1,ite_eq_left h]
    refine ⟨div_pos hx hz,div_pos hx hz,le_rfl,?_⟩
    field_simp [hm.ne',hz.ne']
    ring
  · have hd : 0<xi-alpha*z := sub_pos.mpr (lt_of_not_ge h)
    simp only [rawRate0,rawRate1,ite_eq_right h]
    refine ⟨add_pos ha (div_pos hd hm),ha,?_,?_⟩
    · linarith [div_pos hd hm]
    · field_simp [hm.ne',hz.ne']
      ring

/-- The two-cut native scalar with the explicit raw rates is exactly G_z(xi).
This remains true past saturation because only the output rate is capped. -/
theorem raw_rates_twoCutScalar (p q c alpha beta z xi : ℝ)
    (hz : 0 < z) (_ha : 0 < alpha) (hab : alpha ≤ beta) :
    twoCutScalar p q c z (rawRate0 p q alpha z xi) (rawRate1 alpha z xi) alpha beta=
      fixedZValue p q c alpha beta z xi := by
  have hm := mPlus_pos p q z hz
  have hcap : 0≤(beta-alpha)*mPlus p q z := mul_nonneg (sub_nonneg.mpr hab) hm.le
  by_cases h : xi≤alpha*z
  · have hga : xi/z≤alpha := (div_le_iff₀ hz).mpr h
    simp only [rawRate0,rawRate1,ite_eq_left h]
    rw [twoCutScalar_equal _ _ _ _ _ _ _ hga hab]
    unfold fixedZValue
    rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),min_eq_left hcap]
    field_simp [hm.ne',hz.ne']
    ring
  · have hd : 0<xi-alpha*z := sub_pos.mpr (lt_of_not_ge h)
    have hga : alpha≤alpha+(xi-alpha*z)/mPlus p q z := by
      linarith [div_pos hd hm]
    simp only [rawRate0,rawRate1,ite_eq_right h]
    rw [twoCutScalar_padded _ _ _ _ _ _ _ hga hab]
    have hinc : mPlus p q z*(min (alpha+(xi-alpha*z)/mPlus p q z) beta-alpha)=
        min (xi-alpha*z) ((beta-alpha)*mPlus p q z) := by
      by_cases hg : alpha+(xi-alpha*z)/mPlus p q z≤beta
      · rw [min_eq_left hg]
        have hh : xi-alpha*z≤(beta-alpha)*mPlus p q z := by
          apply (div_le_iff₀ hm).mp
          linarith
        rw [min_eq_left hh]
        field_simp [hm.ne',hz.ne']
        ring
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hg))]
        have hh : (beta-alpha)*mPlus p q z≤xi-alpha*z := by
          apply (le_div_iff₀ hm).mp
          linarith
        rw [min_eq_right hh]
        ring
    unfold fixedZValue
    rw [min_eq_right (le_of_lt (lt_of_not_ge h)),max_eq_left hd.le]
    rw [← hinc]
    ring

/-- Raw input pairing with a constant frame rate. -/
theorem inputCoefficient_const {H J : Type*} [Fintype H]
    [Fintype J] [DecidableEq J] (B : Matrix H H ℂ) (U : Matrix H J ℂ) (g : ℝ) :
    C149.DRE41.InputLog.inputCoefficient B U (fun _ => g)=g*mass B U := by
  classical
  rw [C149.DRE41.InputLog.inputCoefficient_eq_sum,mass_eq_compressed_trace]
  change (∑ j, g * ((Uᴴ*B*U) j j).re) = g * (∑ j, (Uᴴ*B*U) j j).re
  rw [Complex.re_sum,Finset.mul_sum]

/-- The accepted opposite comparison saturates both actual physical masses. -/
theorem one_plane_rawInputCoefficient (p q t g0 g1 : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rawInputCoefficient (tau p q) (C0 p q t) (F p q t) (W p q t)
      (fun _ => g0) (fun _ => g1)=g0*kMass p q t+g1*lMass p q t := by
  have hs := (comparison_split p q t hp hq ht0 ht1).2.2
  have hs' : tau p q-C0 p q t=C1 p q t := by rw [← hs]; abel
  obtain ⟨hc0,hc1⟩ := comparison_saturates p q t hp hq ht0 ht1
  obtain ⟨hm0,hm1⟩ := frame_masses p q t hp hq hqp ht0 ht1
  have hmc0 : mass (C0 p q t) (F p q t)=kMass p q t := by
    rw [mass_eq_compressed_trace,hc0,← mass_eq_compressed_trace,hm0]
  have hmc1 : mass (C1 p q t) (W p q t)=lMass p q t := by
    rw [mass_eq_compressed_trace,hc1,← mass_eq_compressed_trace,hm1]
  unfold rawInputCoefficient
  rw [hs',inputCoefficient_const,inputCoefficient_const,hmc0,hmc1]

/-- The explicit qubit helper is faithful and exactly trace one. -/
theorem tau_faithful (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    (tau p q).PosDef ∧ trace (tau p q)=1 := by
  have hd : tau p q=Matrix.diagonal (fun i : Fin 2 => if i=0 then (p:ℂ) else (q:ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tau,liftR,C149.DRE43LocalCandidate.dMat,Matrix.diagonal]
  rw [hd]
  constructor
  · apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · simpa using (show (0:ℂ)<(p:ℂ) from by exact_mod_cast hp)
    · simpa using (show (0:ℂ)<(q:ℂ) from by exact_mod_cast hq)
  · simp only [Matrix.trace_diagonal,Fin.sum_univ_two]
    norm_num
    exact_mod_cast hpq

/-- Every fixed source z and positive requested ratio has actual faithful
exact-helper states on ONE calibrated path. The ordinary input Umegaki is
exactly x(T) eventually and the actual noisy output Umegaki/T tends to the
literal G_z(xi). No regularity of the requested path or noise shapes is added.
The raw label-zero rate can exceed beta. -/
theorem exists_fixedZ_faithful_exact
    (p q c alpha beta z xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∃ t : ℝ, 0≤t ∧ t≤1/2 ∧ zAngle p q t=z ∧ kMass p q t=mPlus p q z ∧
      rawInputCoefficient (tau p q) (C0 p q t) (F p q t) (W p q t)
        (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi)=xi ∧
      nativeY (tau p q) (C0 p q t) c (F p q t) (W p q t)
        (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi) alpha beta=
        fixedZValue p q c alpha beta z xi ∧
      ∃ h : ℝ → ℝ, Tendsto h atTop (𝓝 1) ∧
        (∀ᶠ T : ℝ in atTop,
          h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧
          FaithfulWithMarginal (comparisonState (tau p q) (C0 p q t) T) (tau p q) ∧
          FaithfulWithMarginal (physicalState (CFC.sqrt (tau p q)) (tau p q) (F p q t) (W p q t)
            (scaledRates (h T) (fun _ => rawRate0 p q alpha z xi))
            (scaledRates (h T) (fun _ => rawRate1 alpha z xi)) T) (tau p q) ∧
          quantumRelEntropy (comparisonState (tau p q) (C0 p q t) T)
            (physicalState (CFC.sqrt (tau p q)) (tau p q) (F p q t) (W p q t)
              (scaledRates (h T) (fun _ => rawRate0 p q alpha z xi))
              (scaledRates (h T) (fun _ => rawRate1 alpha z xi)) T)=x T ∧
          (comparisonOutput (tau p q) (C0 p q t) sigma0 sigma1 T).PosDef ∧
          trace (comparisonOutput (tau p q) (C0 p q t) sigma0 sigma1 T)=1 ∧
          (physicalOutput (CFC.sqrt (tau p q)) (tau p q) (F p q t) (W p q t)
            (scaledRates (h T) (fun _ => rawRate0 p q alpha z xi))
            (scaledRates (h T) (fun _ => rawRate1 alpha z xi)) sigma0 sigma1 T).PosDef ∧
          trace (physicalOutput (CFC.sqrt (tau p q)) (tau p q) (F p q t) (W p q t)
            (scaledRates (h T) (fun _ => rawRate0 p q alpha z xi))
            (scaledRates (h T) (fun _ => rawRate1 alpha z xi)) sigma0 sigma1 T)=1) ∧
        Tendsto (fun T => quantumRelEntropy
          (comparisonOutput (tau p q) (C0 p q t) sigma0 sigma1 T)
          (physicalOutput (CFC.sqrt (tau p q)) (tau p q) (F p q t) (W p q t)
            (scaledRates (h T) (fun _ => rawRate0 p q alpha z xi))
            (scaledRates (h T) (fun _ => rawRate1 alpha z xi)) sigma0 sigma1 T)/T)
          atTop (𝓝 (fixedZValue p q c alpha beta z xi)) := by
  have hz : 0<z := lt_of_lt_of_le (by positivity : 0<4*p*q) hzlo
  obtain ⟨t,ht0,htHalf,htz,htm,hy⟩ := exists_oriented_nativeY p q c alpha beta z
    hp hq hqp hpq hc.le hc1 ha hab.le hzlo hzhi
  have ht1 : t≤1 := by linarith
  obtain ⟨hg0,hg1,horder,hrate⟩ := raw_rates p q alpha z xi hz ha hxi
  have hin : rawInputCoefficient (tau p q) (C0 p q t) (F p q t) (W p q t)
      (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi)=xi := by
    rw [one_plane_rawInputCoefficient p q t _ _ hp hq hqp ht0 ht1,htm]
    have hl : lMass p q t=z-mPlus p q z := by
      change kMass p q t+lMass p q t=z at htz
      linarith
    rw [hl]
    nlinarith [hrate]
  have hout : nativeY (tau p q) (C0 p q t) c (F p q t) (W p q t)
      (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi) alpha beta=
      fixedZValue p q c alpha beta z xi := by
    rw [hy _ _ hg0 hg1,raw_rates_twoCutScalar p q c alpha beta z xi hz ha hab.le]
  obtain ⟨htau,htrace⟩ := tau_faithful p q hp hq hpq
  obtain ⟨hF,hW⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  have hcompat := (opposite_annihilation p q t hp hq).2.2
  obtain ⟨hC0,hC1,hsplit⟩ := comparison_split p q t hp hq ht0 ht1
  have hCle : C0 p q t≤tau p q := by
    rw [← hsplit]
    exact le_add_of_nonneg_right hC1.nonneg
  have hrawpos : 0<rawInputCoefficient (tau p q) (C0 p q t) (F p q t) (W p q t)
      (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi) := by
    rw [hin]
    exact hxi
  have hrawlim : Tendsto (fun T : ℝ => x T/T) atTop
      (𝓝 (rawInputCoefficient (tau p q) (C0 p q t) (F p q t) (W p q t)
        (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi))) := by
    rw [hin]
    exact hx
  obtain ⟨h,hh,hev,houtlim⟩ := source_physical_exact_input_output
    (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi)
    (fun _ => hg0) (fun _ => hg1) c hc hc1 sigma0 sigma1 ha hab.le hkappa hK
    htau htrace hF hW hcompat hC0 hCle hnoise x hrawpos hrawlim
  refine ⟨t,ht0,htHalf,htz,htm,hin,hout,h,hh,?_,?_⟩
  · exact hev
  · rwa [hout] at houtlim

end C149.DRE44.QubitFaithfulExactLower
