/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Ehrenfest.Native
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Normalizable Fourier packets and the native centered recurrence -/

@[expose] public section

namespace Ehrenfest

noncomputable section

open LeanEinstein.V37Substrate Stage1Native.SharedAction UnitAddTorus MeasureTheory
open ComplexConjugate

/-- The normalized Haar convention used by the multivariate Fourier basis. -/
scoped instance frequencyCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

scoped instance frequencyCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

scoped instance frequencyCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Three-dimensional Brillouin torus, using one turn per periodic coordinate. -/
abbrev Torus := UnitAddTorus (Fin 3)

/-- A continuous spectral amplitude on the compact Brillouin torus. -/
abbrev Spectrum := C(Torus, ℂ)

/-- C19 offset as a point of the lattice group. -/
def offset (d : C19Neighbor) : CubicSite := fun a => c19Coord a d

/-- The bond phase under the inverse Fourier convention. -/
def bond (d : C19Neighbor) : Spectrum := mFourier (offset d)

/-- Real lifts are in turns, so multiplication by one full turn gives radians. -/
def radians (u : Fin 3 → ℝ) : LeanDirac.LatticeMomentum :=
  fun a => 2 * Real.pi * u a

/-- Real coordinates mapped to the Brillouin torus. -/
def toTorus (u : Fin 3 → ℝ) : Torus := fun a => (u a : UnitAddCircle)

theorem monomial_on_lift (s : CubicSite) (u : Fin 3 → ℝ) :
    mFourier s (toTorus u) =
      Complex.exp (Complex.I * (LeanDirac.latticePhase (radians u) s : ℂ)) := by
  unfold mFourier toTorus LeanDirac.latticePhase radians
  change (∏ a : Fin 3, fourier (s a) (u a : UnitAddCircle)) = _
  simp only [fourier_coe_apply]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro a _
  congr 1
  ring

theorem bond_on_lift (d : C19Neighbor) (u : Fin 3 → ℝ) :
    bond d (toTorus u) = LeanDirac.c19Character (radians u) d :=
  monomial_on_lift (offset d) u

theorem torus_lift_surjective : Function.Surjective toTorus := by
  intro x
  have h (a : Fin 3) : ∃ u : ℝ, (u : UnitAddCircle) = x a :=
    Quotient.exists_rep (x a)
  choose u hu using h
  exact ⟨u, funext hu⟩

theorem monomial_norm (x : Torus) (s : CubicSite) : ‖mFourier s x‖ = 1 := by
  obtain ⟨u, rfl⟩ := torus_lift_surjective x
  rw [monomial_on_lift]
  simp [mul_comm Complex.I]

theorem bond_reverse (d : C19Neighbor) (x : Torus) :
    bond (c19Reverse d) x = conj (bond d x) := by
  have h : offset (c19Reverse d) = -offset d := by
    funext a
    exact c19_reverse_coord a d
  exact (congrArg (fun o => mFourier o x) h).trans mFourier_neg

/-- The exact C19 spatial stiffness on the torus. -/
def spatial (x : Torus) : ℝ :=
  ∑ d, c19Weight d * (2 * (1 - (bond d x).re))

/-- The squared branch frequency before time discretization. -/
def energySq (x : Torus) : ℝ := chi0 ^ 2 + spatial x

theorem spatial_on_lift (u : Fin 3 → ℝ) :
    spatial (toTorus u) = LeanDirac.c19TransportSymbol (radians u) := by
  unfold spatial LeanDirac.c19TransportSymbol
  apply Finset.sum_congr rfl
  intro d _
  rw [bond_on_lift, LeanDirac.c19Character, LeanDirac.normSq_one_sub_exp_I,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rfl

theorem spatial_nonneg (x : Torus) : 0 ≤ spatial x := by
  obtain ⟨u, rfl⟩ := torus_lift_surjective x
  rw [spatial_on_lift]
  exact LeanDirac.c19_transport_symbol_nonnegative _

theorem energySq_pos (x : Torus) : 0 < energySq x := by
  unfold energySq
  have hs := spatial_nonneg x
  norm_num [chi0]
  linarith

theorem weight_sum : ∑ d : C19Neighbor, c19Weight d = 24 := by
  have h : (∑ d : C19Neighbor, LeanDirac.c19IntegerWeight d) = 24 := by decide
  change (∑ d : C19Neighbor, LeanDirac.c19Weight d) = 24
  simp only [LeanDirac.c19_weight_is_integer_weight, ← Int.cast_sum]
  exact_mod_cast h

theorem energySq_le (x : Torus) : energySq x ≤ 457 := by
  have hs : spatial x ≤ 4 * 24 := by
    unfold spatial
    rw [← weight_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    have h := Complex.abs_re_le_norm (bond d x)
    rw [show ‖bond d x‖ = 1 from monomial_norm x _] at h
    rw [mul_comm (4 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (LeanDirac.c19_weight_positive d))
    have hh := (abs_le.mp h).1
    linarith
  unfold energySq
  norm_num [chi0]
  linarith

theorem continuous_energySq : Continuous energySq := by
  have hb (d : C19Neighbor) :
      Continuous (fun x : Torus => c19Weight d * (2 * (1 - (bond d x).re))) :=
    continuous_const.mul (continuous_const.mul
      (continuous_const.sub (Complex.continuous_re.comp (bond d).continuous)))
  exact continuous_const.add (continuous_finsetSum Finset.univ fun d _ => hb d)

/-- The complex symbol needed by the real-space difference is real because
every offset occurs with its reverse and the same weight. -/
theorem complex_spatial (x : Torus) :
    (spatial x : ℂ) = 2 * ∑ d, (c19Weight d : ℂ) * (1 - bond d x) := by
  have hs : (∑ d, c19Weight d * (bond d x).im) = 0 := by
    let r : C19Neighbor ≃ C19Neighbor :=
      ⟨c19Reverse, c19Reverse, LeanDirac.c19_reverse_involutive,
        LeanDirac.c19_reverse_involutive⟩
    have he : (∑ d, c19Weight d * (bond d x).im) =
        ∑ d, -(c19Weight d * (bond d x).im) := by
      apply Fintype.sum_equiv r
      intro d
      have hd : r d = c19Reverse d := rfl
      have hw : c19Weight (c19Reverse d) = c19Weight d := LeanDirac.c19_reverse_weight d
      rw [hd, bond_reverse, Complex.conj_im, hw, mul_neg, neg_neg]
    rw [Finset.sum_neg_distrib] at he
    linarith
  apply Complex.ext
  · have htwo : (2 : ℂ) = (2 : ℝ) := by norm_num
    rw [htwo]
    simp only [spatial, Complex.ofReal_re, Complex.mul_re, Complex.re_sum, Complex.sub_re,
      Complex.one_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  · have htwo : (2 : ℂ) = (2 : ℝ) := by norm_num
    rw [htwo]
    simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.im_sum,
      Complex.sub_im, Complex.one_im, zero_sub, zero_mul, add_zero, mul_neg,
      Finset.sum_neg_distrib]
    rw [hs]
    ring

/-- The literal lattice field is the inverse Fourier series coefficient. -/
def synthesis (F : Spectrum) (s : CubicSite) : ℂ :=
  ∫ x, mFourier s x * F x

theorem synthesis_integral (F : Spectrum) (s : CubicSite) :
    synthesis F s = ∫ x, mFourier s x * F x := rfl

theorem synthesis_coeff (F : Spectrum) (s : CubicSite) :
    synthesis F s = mFourierCoeff F (-s) := by
  rw [synthesis_integral, mFourierCoeff, neg_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x : Torus =>
    (smul_eq_mul (mFourier s x) (F x)).symm)

theorem continuous_integrable {E : Type*} [NormedAddCommGroup E] {F : Torus → E}
    (h : Continuous F) : Integrable F volume :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

theorem synthesis_neighbor (F : Spectrum) (s : CubicSite) (d : C19Neighbor) :
    synthesis F (LeanDirac.infiniteC19Neighbor s d) = synthesis (bond d * F) s := by
  rw [synthesis_integral, synthesis_integral]
  congr 1
  funext x
  change mFourier (s + offset d) x * F x = mFourier s x * (bond d x * F x)
  rw [mFourier_add, ← mul_assoc]
  rfl

theorem synthesis_add (F G : Spectrum) (s : CubicSite) :
    synthesis (F + G) s = synthesis F s + synthesis G s := by
  simp only [synthesis_integral, ContinuousMap.add_apply, mul_add]
  exact integral_add
    (continuous_integrable (F := fun x => mFourier s x * F x)
      ((mFourier s).continuous.mul F.continuous))
    (continuous_integrable (F := fun x => mFourier s x * G x)
      ((mFourier s).continuous.mul G.continuous))

theorem synthesis_sub (F G : Spectrum) (s : CubicSite) :
    synthesis (F - G) s = synthesis F s - synthesis G s := by
  simp only [synthesis_integral, ContinuousMap.sub_apply, mul_sub]
  exact integral_sub
    (continuous_integrable (F := fun x => mFourier s x * F x)
      ((mFourier s).continuous.mul F.continuous))
    (continuous_integrable (F := fun x => mFourier s x * G x)
      ((mFourier s).continuous.mul G.continuous))

theorem synthesis_scale (c : ℂ) (F : Spectrum) (s : CubicSite) :
    synthesis (c • F) s = c * synthesis F s := by
  simp only [synthesis_integral, ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _

theorem synthesis_sum {ι : Type*} (S : Finset ι) (F : ι → Spectrum) (s : CubicSite) :
    synthesis (∑ i ∈ S, F i) s = ∑ i ∈ S, synthesis (F i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [synthesis_integral]
  | @insert i S hi ih => simp [Finset.sum_insert hi, synthesis_add, ih]

/-- The continuous complex version of the exact squared-frequency symbol. -/
def energySymbol : Spectrum :=
  ⟨fun x => energySq x, Complex.continuous_ofReal.comp continuous_energySq⟩

/-- Fourier synthesis intertwines the actual action-derived spatial operator
with its exact local C19 symbol. -/
theorem synthesis_stiffness (F : Spectrum) (s : CubicSite) :
    stiffness (synthesis F) s = synthesis (energySymbol * F) s := by
  have hop : energySymbol * F =
      (chi0 : ℂ) ^ 2 • F +
        (2 : ℂ) • ∑ d : C19Neighbor, (c19Weight d : ℂ) • (F - bond d * F) := by
    apply ContinuousMap.ext
    intro x
    change (energySq x : ℂ) * F x = _
    simp only [energySq, Complex.ofReal_add, Complex.ofReal_pow, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sum_apply,
      ContinuousMap.sub_apply, ContinuousMap.mul_apply]
    rw [complex_spatial]
    rw [add_mul, mul_assoc, Finset.sum_mul]
    apply congrArg (((chi0 : ℂ) ^ 2 * F x) + ·)
    apply congrArg ((2 : ℂ) * ·)
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hop, synthesis_add, synthesis_scale, synthesis_scale, synthesis_sum]
  simp only [synthesis_scale, synthesis_sub, ← synthesis_neighbor]
  change (chi0 : ℂ) ^ 2 * synthesis F s + 2 *
    (∑ d : C19Neighbor, (c19Weight d : ℂ) *
      (synthesis F s - synthesis F (LeanDirac.infiniteC19Neighbor s d))) = _
  rfl

/-- Positive-frequency root of the exact centered update. The minus sign
corresponds to the convention exp(-i omega t). -/
def timeRoot (dt k : ℝ) : ℂ := conj (Stage1Native.V2.harmonicPhaseStep dt k)

/-- A strict centered-step margin on the full band. -/
def StableStep (dt : ℝ) : Prop := 0 < dt ∧ ∀ x : Torus, dt ^ 2 * energySq x < 4

theorem step_stable_small (dt : ℝ) (hp : 0 < dt) (hb : dt ≤ 1 / 25) :
    StableStep dt := by
  refine ⟨hp, fun x => ?_⟩
  have hdt : dt ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1 / 25 + dt by positivity)]
  calc
    dt ^ 2 * energySq x ≤ (1 / 25 : ℝ) ^ 2 * 457 :=
      mul_le_mul hdt (energySq_le x) (energySq_pos x).le (by positivity)
    _ < 4 := by norm_num

theorem timeRoot_laws (dt k : ℝ) (h : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt k) :
    Complex.normSq (timeRoot dt k) = 1 ∧
      timeRoot dt k ^ 2 = ((2 - dt ^ 2 * k : ℝ) : ℂ) * timeRoot dt k - 1 := by
  obtain ⟨hn, hp⟩ := Stage1Native.V2.harmonic_phase_step_laws dt k h
  refine ⟨by simpa [timeRoot] using hn, ?_⟩
  simpa only [timeRoot, map_pow, map_sub, map_mul, Complex.conj_ofReal, map_one]
    using congrArg (conj : ℂ →+* ℂ) hp

theorem rate_nonneg (dt : ℝ) (hs : StableStep dt) (x : Torus) :
    0 ≤ Stage1Native.V2.centeredPhaseRateSq dt (energySq x) := by
  unfold Stage1Native.V2.centeredPhaseRateSq
  exact mul_nonneg (energySq_pos x).le (by linarith [hs.2 x])

theorem timeRoot_continuous (dt : ℝ) :
    Continuous (fun x : Torus => timeRoot dt (energySq x)) := by
  have h1 : Continuous (fun x => 1 - dt ^ 2 * energySq x / 2) :=
    continuous_const.sub ((continuous_const.mul continuous_energySq).div_const 2)
  have h2 : Continuous (fun x => dt * Real.sqrt
      (Stage1Native.V2.centeredPhaseRateSq dt (energySq x))) := by
    unfold Stage1Native.V2.centeredPhaseRateSq
    exact continuous_const.mul ((continuous_energySq.mul (continuous_const.sub
      ((continuous_const.mul continuous_energySq).div_const 4))).sqrt)
  have he (x : Torus) : timeRoot dt (energySq x) =
      ((1 - dt ^ 2 * energySq x / 2 : ℝ) : ℂ) - Complex.I *
      ((dt * Real.sqrt (Stage1Native.V2.centeredPhaseRateSq dt (energySq x)) : ℝ) : ℂ) := by
    unfold timeRoot Stage1Native.V2.harmonicPhaseStep
    apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub,
      zero_add]
  simp_rw [he]
  exact (Complex.continuous_ofReal.comp h1).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp h2))

/-- Entire evolving packet spectrum on an integer time layer. -/
def spectrumAt (dt : ℝ) (F : Spectrum) (n : ℕ) : Spectrum :=
  ⟨fun x => timeRoot dt (energySq x) ^ n * F x,
    ((timeRoot_continuous dt).pow n).mul F.continuous⟩

/-- Position-space representative of the positive-frequency packet. -/
def packetAt (dt : ℝ) (F : Spectrum) (n : ℕ) : ScalarField :=
  synthesis (spectrumAt dt F n)

theorem spectrum_recurrence (dt : ℝ) (F : Spectrum) (hs : StableStep dt) (n : ℕ) :
    spectrumAt dt F (n + 2) =
      (2 : ℂ) • spectrumAt dt F (n + 1) - spectrumAt dt F n -
        (dt : ℂ) ^ 2 • (energySymbol * spectrumAt dt F (n + 1)) := by
  ext x
  have he := (timeRoot_laws dt (energySq x) (rate_nonneg dt hs x)).2
  change timeRoot dt (energySq x) ^ (n + 2) * F x = _
  rw [pow_add _ n 2, he]
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.mul_apply, energySymbol, spectrumAt, ContinuousMap.coe_mk, pow_succ]
  push_cast
  ring

/-- Every synthesized packet evolves by the same step differentiated in
`action_transverse_step`. -/
theorem packet_recurrence (dt : ℝ) (F : Spectrum) (hs : StableStep dt) (n : ℕ)
    (s : CubicSite) :
    packetAt dt F (n + 2) s =
      transverseStep dt (packetAt dt F n) (packetAt dt F (n + 1)) s := by
  unfold packetAt transverseStep
  rw [spectrum_recurrence dt F hs, synthesis_sub, synthesis_sub, synthesis_scale,
    synthesis_scale, synthesis_stiffness]

theorem spectrum_mass_fixed (dt : ℝ) (F : Spectrum) (hs : StableStep dt) (n : ℕ)
    (x : Torus) : Complex.normSq (spectrumAt dt F n x) = Complex.normSq (F x) := by
  change Complex.normSq (timeRoot dt (energySq x) ^ n * F x) = _
  rw [map_mul, map_pow, (timeRoot_laws dt (energySq x) (rate_nonneg dt hs x)).1,
    one_pow, one_mul]

end

end Ehrenfest
