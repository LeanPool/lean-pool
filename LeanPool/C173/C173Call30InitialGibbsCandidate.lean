/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173GibbsTail
public import LeanPool.C173.C173PhysicalObservation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Native time-zero Gibbs law for the moving quadratic half-box -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace C173.Call30

variable {ι : Type*} [Fintype ι]

/-- Matrix in the density-square Boltzmann weight. -/
def doubledK (K₀ K : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j ↦ 2*K i j - K₀ i j

/-- The exact real initial likelihood; W is the difference of the two
native potentials and the normalizer is the true partition-function ratio. -/
def initialRatio (K₀ K : ι → ι → ℝ) (u T : ℝ) (x : ι → ℝ) : ℝ :=
  (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp (-(quarticPotential (fun _ ↦ u) 0 K x - quarticPotential 0 0 K₀ x) / T)

theorem measurable_initialRatio (K₀ K : ι → ι → ℝ) (u T : ℝ) :
    Measurable (initialRatio K₀ K u T) := by
  unfold initialRatio quarticPotential
  fun_prop

/-- Twice the target energy minus the baseline energy has the actual
native doubled potential parameters, not the doubled target matrix. -/
theorem doubled_potential (K₀ K : ι → ι → ℝ) (u : ℝ) (x : ι → ℝ) :
    quarticPotential (fun _ ↦ 2*u) 0 (doubledK K₀ K) x =
      2*quarticPotential (fun _ ↦ u) 0 K x - quarticPotential 0 0 K₀ x := by
  have hK : (∑ i, ∑ j, doubledK K₀ K i j * x i * x j) =
      2*(∑ i, ∑ j, K i j*x i*x j) - ∑ i, ∑ j, K₀ i j*x i*x j := by
    have he (i j : ι) : doubledK K₀ K i j * x i * x j =
        2*(K i j*x i*x j) - K₀ i j*x i*x j := by unfold doubledK; ring
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hu : (∑ i, (2*u)*x i^4) = 2*(∑ i, u*x i^4) := by
    simp only [mul_assoc, Finset.mul_sum]
  simp only [quarticPotential, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, hK, hu]
  ring

/-- Gaussian domination also covers quartic coefficient zero, unlike a
strictly-positive-onsite tail lemma. -/
private theorem weight_integrable_of_quadratic_margin {g : ι → ℝ}
    {K : ι → ι → ℝ} {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hl : ∀ x, m * radiusSq x ≤ quarticPotential g 0 K x) :
    Integrable (gibbsWeight g 0 K T) := by
  have hG : Integrable (fun x : ι → ℝ ↦ Real.exp (-(m/T) * radiusSq x)) := by
    rw [volume_pi]
    simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
      (Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ))
        (fun _ ↦ integrable_exp_neg_mul_sq (div_pos hm hT)))
  refine hG.mono' (continuous_gibbsWeight g 0 K T).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [gibbsWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h := neg_le_neg (div_le_div_of_nonneg_right (hl x) hT.le)
  convert h using 1 <;> ring

private theorem gibbs_measure_mass {g : ι → ℝ} {K : ι → ι → ℝ} {T : ℝ}
    (hi : Integrable (gibbsWeight g 0 K T)) : gibbsMeasure g 0 K T univ = 1 := by
  have hpos : 0 < gibbsNormalizer g 0 K T := integral_exp_pos hi
  rw [gibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Filter.Eventually.of_forall fun x ↦ div_nonneg (Real.exp_pos _).le hpos.le),
    integral_div, ← gibbsNormalizer, div_self hpos.ne', ENNReal.ofReal_one]

private theorem weight_first_eq (V₀ V₁ T : ℝ) :
    Real.exp (-V₀/T) * Real.exp (-(V₁-V₀)/T) = Real.exp (-V₁/T) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem weight_second_eq (V₀ V₁ T : ℝ) :
    Real.exp (-V₀/T) * Real.exp (-(V₁-V₀)/T)^2 = Real.exp (-(2*V₁-V₀)/T) := by
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Measure equality and the actual finite second moment under the baseline.
The shift lower bound is one-sided and follows from the existing small box;
there is no hypothesis of a bounded initial ratio or positive quartic u. -/
theorem initial_moving_gibbs (K₀ K : ι → ι → ℝ) {u T m η : ℝ} (hT : 0 < T)
    (hm : 0 < m) (hη : 0 ≤ η) (hmargin : 2 * η < m)
    (h₀ : ∀ x, m * radiusSq x ≤ quarticPotential 0 0 K₀ x)
    (hshift : ∀ x, -(η * radiusSq x) ≤
       quarticPotential (fun _ ↦ u) 0 K x - quarticPotential 0 0 K₀ x) :
    let μ₀ := gibbsMeasure 0 0 K₀ T
    let μ₁ := gibbsMeasure (fun _ ↦ u) 0 K T
    let Z₀ := gibbsNormalizer 0 0 K₀ T
    let Z₁ := gibbsNormalizer (fun _ ↦ u) 0 K T
    let Z₂ := gibbsNormalizer (fun _ ↦ 2*u) 0 (doubledK K₀ K) T
    μ₁ = μ₀.withDensity (fun x ↦ ENNReal.ofReal (initialRatio K₀ K u T x)) ∧
    μ₁ univ = 1 ∧ MemLp (initialRatio K₀ K u T) 2 μ₀ ∧
    (∫ x, (initialRatio K₀ K u T x)^2 ∂μ₀) = (Z₀ / Z₁^2)*Z₂ ∧
    0 < (Z₀ / Z₁^2)*Z₂ := by
  let Z₀ := gibbsNormalizer 0 0 K₀ T
  let Z₁ := gibbsNormalizer (fun _ ↦ u) 0 K T
  let Z₂ := gibbsNormalizer (fun _ ↦ 2*u) 0 (doubledK K₀ K) T
  have hm₁ : 0 < m-η := by linarith only [hη, hmargin]
  have hm₂ : 0 < m-2*η := by linarith
  have hl₁ (x : ι → ℝ) : (m-η)*radiusSq x ≤ quarticPotential (fun _ ↦ u) 0 K x := by
    linarith only [h₀ x, hshift x]
  have hl₂ (x : ι → ℝ) :
      (m-2*η)*radiusSq x ≤ quarticPotential (fun _ ↦ 2*u) 0 (doubledK K₀ K) x := by
    rw [doubled_potential]
    linarith only [h₀ x, hshift x]
  have hi₀ := weight_integrable_of_quadratic_margin hT hm h₀
  have hi₁ := weight_integrable_of_quadratic_margin hT hm₁ hl₁
  have hi₂ := weight_integrable_of_quadratic_margin hT hm₂ hl₂
  have hZ₀ : 0 < Z₀ := integral_exp_pos hi₀
  have hZ₁ : 0 < Z₁ := integral_exp_pos hi₁
  have hZ₂ : 0 < Z₂ := integral_exp_pos hi₂
  have hZ₀' : gibbsNormalizer 0 0 K₀ T ≠ 0 := hZ₀.ne'
  have hZ₁' : gibbsNormalizer (fun _ ↦ u) 0 K T ≠ 0 := hZ₁.ne'
  let base (x : ι → ℝ) := gibbsWeight 0 0 K₀ T x / Z₀
  have hbase : Measurable base := ((continuous_gibbsWeight 0 0 K₀ T).div_const _).measurable
  have hb (x : ι → ℝ) : 0 ≤ base x := div_nonneg (Real.exp_pos _).le hZ₀.le
  have hb₁ (x : ι → ℝ) :
      base x * initialRatio K₀ K u T x = gibbsWeight (fun _ ↦ u) 0 K T x / Z₁ := by
    have h := weight_first_eq (quarticPotential 0 0 K₀ x)
      (quarticPotential (fun _ ↦ u) 0 K x) T
    change _ = Real.exp (-quarticPotential (fun _ ↦ u) 0 K x / T) / Z₁
    rw [← h]
    dsimp only [base, gibbsWeight, initialRatio]
    field_simp [hZ₀.ne', hZ₁.ne', hZ₀', hZ₁']
    ring
  have hb₂ (x : ι → ℝ) :
      base x * (initialRatio K₀ K u T x)^2 =
        (Z₀/Z₁^2)*gibbsWeight (fun _ ↦ 2*u) 0 (doubledK K₀ K) T x := by
    unfold gibbsWeight
    rw [doubled_potential, ← weight_second_eq]
    dsimp only [base, gibbsWeight, initialRatio]
    field_simp [hZ₀.ne', hZ₁.ne', hZ₀', hZ₁']
    ring
  have hratio := measurable_initialRatio K₀ K u T
  refine ⟨?_, gibbs_measure_mass hi₁, ?_, ?_, mul_pos (div_pos hZ₀ (sq_pos_of_pos hZ₁)) hZ₂⟩
  · unfold gibbsMeasure
    rw [← withDensity_mul _ hbase.ennreal_ofReal hratio.ennreal_ofReal]
    congr 1
    funext x
    change ENNReal.ofReal (gibbsWeight (fun _ ↦ u) 0 K T x / Z₁) =
      ENNReal.ofReal (base x) * ENNReal.ofReal (initialRatio K₀ K u T x)
    rw [← ENNReal.ofReal_mul (hb x), hb₁]
  · apply (memLp_two_iff_integrable_sq hratio.aestronglyMeasurable).2
    unfold gibbsMeasure
    rw [integrable_withDensity_iff_integrable_smul₀' hbase.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hb _), smul_eq_mul, hb₂]
    exact hi₂.const_mul (Z₀/Z₁^2)
  · unfold gibbsMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hbase.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hb _), smul_eq_mul, hb₂]
    exact integral_const_mul (Z₀/Z₁^2) _

/-- Squaring the real initial ratio only changes the initial probability to
the doubled Gibbs start after dividing by the exact computed second moment.
This supplies an initial multiplier for the existing doubled-height grid. -/
theorem square_initialRatio_eq_doubled (K₀ K : ι → ι → ℝ) (u T : ℝ)
    (hZ₀ : 0 < gibbsNormalizer 0 0 K₀ T)
    (hZ₁ : 0 < gibbsNormalizer (fun _ ↦ u) 0 K T)
    (hZ₂ : 0 < gibbsNormalizer (fun _ ↦ 2 * u) 0 (doubledK K₀ K) T)
    (x : ι → ℝ) :
    (initialRatio K₀ K u T x)^2 =
      ((gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T ^ 2) *
        gibbsNormalizer (fun _ ↦ 2*u) 0 (doubledK K₀ K) T) *
      initialRatio K₀ (doubledK K₀ K) (2*u) T x := by
  have he : (Real.exp (-(quarticPotential (fun _ ↦ u) 0 K x -
       quarticPotential 0 0 K₀ x) / T))^2 =
    Real.exp (-(quarticPotential (fun _ ↦ 2*u) 0 (doubledK K₀ K) x -
       quarticPotential 0 0 K₀ x) / T) := by
    rw [doubled_potential, pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold initialRatio
  rw [mul_pow, he]
  field_simp [hZ₀.ne', hZ₁.ne', hZ₂.ne']

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- Initial multiplier on the actual native sample space, with
no change to the driving increments and no different realization. -/
def nativeInitialWeight {K₀ : ι → ι → ℝ} {T : ℝ}
    (P : GibbsQuarticPath Q K₀ 0 0 T) (K : ι → ι → ℝ) (u : ℝ) : Ω → ℝ≥0∞ :=
  fun ω ↦ ENNReal.ofReal (initialRatio K₀ K u T (P.state 0 ω))

theorem nativeInitialWeight_measurable {K₀ : ι → ι → ℝ} {T : ℝ}
    (P : GibbsQuarticPath Q K₀ 0 0 T) (K : ι → ι → ℝ) (u : ℝ) :
    Measurable[P.past 0] (nativeInitialWeight P K u) :=
  (measurable_initialRatio K₀ K u T).ennreal_ofReal.comp (P.adapted 0 le_rfl)

/-- Push the actual baseline sample space through its time-zero state.
The previously computed Gibbs identity and mass are now conclusions about
the exact initial input to the grid theorem. -/
theorem nativeInitialWeight_map {K₀ : ι → ι → ℝ} {T : ℝ}
    (P : GibbsQuarticPath Q K₀ 0 0 T) (K : ι → ι → ℝ) (u : ℝ)
    (hLaw : gibbsMeasure (fun _ ↦ u) 0 K T =
      (gibbsMeasure 0 0 K₀ T).withDensity (fun x ↦ ENNReal.ofReal (initialRatio K₀ K u T x)))
    (hMass : gibbsMeasure (fun _ ↦ u) 0 K T univ = 1) :
    (Q.withDensity (nativeInitialWeight P K u)).map (P.state 0) =
        gibbsMeasure (fun _ ↦ u) 0 K T ∧
      Q.withDensity (nativeInitialWeight P K u) univ = 1 := by
  have hX := P.state_measurable 0 le_rfl
  let r (x : ι → ℝ) := ENNReal.ofReal (initialRatio K₀ K u T x)
  have hr : Measurable r := (measurable_initialRatio K₀ K u T).ennreal_ofReal
  have hm : (Q.withDensity (nativeInitialWeight P K u)).map (P.state 0) =
      (Q.map (P.state 0)).withDensity r := by
    ext s hs
    change (Q.withDensity (r ∘ P.state 0)).map (P.state 0) s =
      (Q.map (P.state 0)).withDensity r s
    rw [Measure.map_apply hX hs, withDensity_apply _ (hX hs),
      withDensity_apply _ hs, ← lintegral_indicator (hX hs), ← lintegral_indicator hs,
      lintegral_map (hr.indicator hs) hX]
    apply lintegral_congr
    intro ω
    by_cases hw : P.state 0 ω ∈ s <;> simp [hw]
  rw [P.state_initial.map_eq, ← hLaw] at hm
  have hm' := congrArg (fun μ : Measure (ι → ℝ) ↦ μ univ) hm
  rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, hMass] at hm'
  exact ⟨hm, hm'⟩

end C173.Call30
