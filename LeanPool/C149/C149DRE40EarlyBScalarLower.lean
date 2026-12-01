/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FixedAnchorSupport
public import LeanPool.C149.C149LiteralHPhysicalLower
public import LeanPool.C149.C149ExactDomainProduct

/-! C149/C003-B native DRE39 (39.1), (39.4), section 5, and DRE40 (40.1):
literal initial scalar branch and actual physical lower bounds at the fixed
controls p=4/5,q=1/5,c=1/2,alpha=1,beta=2. The zero endpoint uses nonnegative
ordinary output Umegaki, genuine source domain nonemptiness and noise floors.
No profile upper, general-xi equality or all-input manuscript theorem is used. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE40EarlyB.ScalarLower
open C149.DRE44.FixedAnchorSupport
open C149.DRE44.QubitFaithfulExactLower C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.ExactDomainProduct
open C149.DRE41.FixedOutputUmegaki C003B.QuantumEntropy

/-- On the initial interval each fixed-angle term contains only its early piece. -/
theorem fixedZ_initial (z xi : ℝ) (hz : (16 / 25 : ℝ) ≤ z)
    (hxi : xi ≤ (16 / 25 : ℝ)) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z xi=(3/(3+z))*xi := by
  have hm : 0≤C149.OnePlaneScalar.mPlus (4/5) (1/5) z := by
    dsimp [C149.OnePlaneScalar.mPlus]
    linarith [Real.sqrt_nonneg (z*(z-4*(4/5:ℝ)*(1/5)))]
  have hxx : xi≤1*z := by linarith
  unfold fixedZValue
  rw [min_eq_left hxx,max_eq_right (sub_nonpos.mpr hxx),min_eq_left (by simpa using hm)]
  have hd : 3+z≠0 := by linarith
  dsimp [C149.DRE43LocalPhysicalObjective.bValue]
  field_simp
  ring

/-- All scalar angles obey the fixed early slope b=75/91. -/
theorem fixedZ_initial_le (z xi : ℝ) (hz : (16 / 25 : ℝ) ≤ z)
    (hxi0 : 0 ≤ xi) (hxi : xi ≤ (16 / 25 : ℝ)) :
    fixedZValue (4/5) (1/5) (1/2) 1 2 z xi≤(75/91:ℝ)*xi := by
  rw [fixedZ_initial z xi hz hxi]
  apply mul_le_mul_of_nonneg_right _ hxi0
  apply (div_le_iff₀ (by linarith : 0<3+z)).mpr
  nlinarith

/-- Literal native H (the existing compact-angle sSup, with product branch)
attains exactly b xi on the complete closed initial interval, including zero. -/
theorem literalH_initial (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi : xi ≤ (16 / 25 : ℝ)) :
    H xi=(75/91:ℝ)*xi := by
  have hang : angleMaximum (4/5) (1/5) (1/2) 1 2 xi=(75/91:ℝ)*xi := by
    have hb : BddAbove ((fun z => fixedZValue (4/5) (1/5) (1/2) 1 2 z xi) ''
        Set.Icc (4*(4/5:ℝ)*(1/5)) 1) := by
      refine ⟨(75/91:ℝ)*xi,?_⟩
      rintro y ⟨z,hz,rfl⟩
      norm_num at hz
      exact fixedZ_initial_le z xi hz.1 hxi0 hxi
    apply le_antisymm
    · obtain ⟨z,hz,hmax⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 xi
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at hz
      rw [←hmax]
      exact fixedZ_initial_le z xi hz.1 hxi0 hxi
    · have hm : fixedZValue (4/5) (1/5) (1/2) 1 2 (16/25) xi ∈
          ((fun z => fixedZValue (4/5) (1/5) (1/2) 1 2 z xi) ''
            Set.Icc (4*(4/5:ℝ)*(1/5)) 1) := ⟨16/25,by norm_num,rfl⟩
      have hl := le_csSup hb hm
      rw [fixedZ_initial _ xi (by norm_num) hxi] at hl
      norm_num at hl
      exact hl
  unfold H
  rw [hang,min_eq_left (by linarith : xi≤(2:ℝ)),max_eq_right]
  nlinarith

/-- Nonnegative ordinary noisy output Umegaki for every physical supported pair.
The actual source floors prove faithful trace-one outputs, including singular inputs. -/
theorem noisyOutputValue_nonneg {H : Type*} [Fintype H] [DecidableEq H]
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (ht : trace tau = 1)
    (mode : InputMode) (x : ℝ) (P : PSDPair H) (hP : P ∈ admissiblePairs tau mode x)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ) (ht0 : trace sigma0 = 1) (ht1 : trace sigma1 = 1)
    (delta0 delta1 : ℝ) (hd0 : 0 < delta0) (hd1 : 0 < delta1)
    (hf0 : delta0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0)
    (hf1 : delta1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1) :
    0≤noisyOutputValue sigma0 sigma1 P := by
  have ho := admissible_noisy_outputs_faithful tau htau ht mode x P hP
    sigma0 sigma1 ht0 ht1 delta0 delta1 hd0 hd1 hf0 hf1
  exact C149.UnflaggedMixture.quantumRelEntropy_nonneg _ _ ⟨ho.1,ho.2.1⟩ ⟨ho.2.2.1,ho.2.2.2⟩

/-- Both actual Fin2 physical domains are nonempty at every nonnegative finite input. -/
theorem qubit_nonempty (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    (admissiblePairs (C149.DRE44OnePlane.tau p q) mode x).Nonempty := by
  let w : Fin 2 → ℝ := fun i => if i=0 then p else q
  have hw (i : Fin 2) : 0<w i := by fin_cases i <;> simp [w,hp,hq]
  have hsum : ∑ i, w i=1 := by simpa [w,Fin.sum_univ_two] using hpq
  have he : C003B.QuantumEntropy.realDiagonal w=C149.DRE44OnePlane.tau p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C003B.QuantumEntropy.realDiagonal,w,C149.DRE44OnePlane.tau,
        C149.DRE44OnePlane.liftR,C149.DRE43LocalCandidate.dMat]
  rw [←he]
  cases mode with
  | exact => exact diagonal_exact_nonempty w hw hsum x hx
  | budget => exact diagonal_budget_nonempty w hw hsum x hx

/-- Actual physical profile/T is nonnegative on the source-noise and nonnegative
input tail. This covers xi=0 without a positive-input calibration theorem. -/
theorem physical_profile_nonneg
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : ∀ᶠ T : ℝ in atTop, 0 ≤ x T) :
    ∀ᶠ T : ℝ in atTop,
      (noisyOutputValues (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau (4/5) (1/5))
        mode (x T)).Nonempty ∧
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau (4/5) (1/5))
        mode (x T)) ∧
      0≤noisyProfile (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T := by
  obtain ⟨htau,ht⟩ := tau_faithful (4/5:ℝ) (1/5) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hnoise,hx,eventually_gt_atTop (0:ℝ)] with T hn hxT hT
  obtain ⟨P,hP⟩ := qubit_nonempty (4/5:ℝ) (1/5) (by norm_num) (by norm_num)
    (by norm_num) mode (x T) hxT
  have hb := noisyOutputValues_bddAbove _ htau ht mode (x T) (sigma0 T) (sigma1 T)
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hnval := noisyOutputValue_nonneg _ htau ht mode (x T) P hP
    (sigma0 T) (sigma1 T) hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*1)) (kappa*Real.exp (-T*2))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  have hm : noisyOutputValue (sigma0 T) (sigma1 T) P∈
      noisyOutputValues (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T) :=
    ⟨P,hP,rfl⟩
  exact ⟨⟨_,hm⟩,hb,div_nonneg (hnval.trans (le_csSup hb hm)) hT.le⟩

/-- Zero-input-rate lower endpoint, derived for actual exact/budget suprema.
Nonnegative source input is explicit; the limit-to-zero premise is unnecessary
for this stronger one-sided bound. -/
theorem physical_profile_zero_liminf
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : ∀ᶠ T : ℝ in atTop, 0 ≤ x T) :
    (0:EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
  apply ereal_le_liminf_of_eventual_eps_lower
  intro eps heps
  filter_upwards [physical_profile_nonneg mode sigma0 sigma1 hkappa hnoise x hx] with T hT
  exact (sub_nonpos.mpr heps.le).trans hT.2.2

/-- Actual physical liminf is at least the exact initial literal H=b xi,
including xi=0. Upper and all-input equalities remain separate objectives. -/
theorem physical_profile_initial_liminf
    (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi : xi ≤ (16 / 25 : ℝ))
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    (((75/91:ℝ)*xi):EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
  by_cases hz : xi=0
  · subst xi
    simpa using physical_profile_zero_liminf mode sigma0 sigma1 hkappa hnoise x hx0
  · have h := C149.DRE44.LiteralHPhysicalLower.literalH_physical_profile_liminf
      (4/5) (1/5) (1/2) 1 2 xi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_le_of_ne hxi0 (Ne.symm hz)) sigma0 sigma1 hkappa hK hnoise x hx mode
    have he : max ((1-(1/2:ℝ)^2)*min xi 2)
        (angleMaximum (4/5) (1/5) (1/2) 1 2 xi)=(75/91:ℝ)*xi := by
      convert literalH_initial xi hxi0 hxi using 1; norm_num [H]
    rwa [he] at h

end C149.DRE40EarlyB.ScalarLower
