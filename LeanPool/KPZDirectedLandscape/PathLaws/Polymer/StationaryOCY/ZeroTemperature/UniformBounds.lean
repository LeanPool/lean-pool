/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Moments

/-! # Uniform bounds -/

@[expose] public section

/-!
# Temperature-uniform free-energy bounds

R, `FE_blpp`, the domination following `as_zero`. The lower temperature
cutoff is fixed before the environment and its polynomial envelope.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY.BF

private theorem partition_volume_formula (n : ℕ+) (α : ℝ)
    (M : R.Model α n.val) (β : PositiveReal) (u : ℝ) :
    IntegrableOn (fun γ : JumpTimes n.val =>
      Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val))))
      (simplex n.val) ∧
    R.Z M β u = ∫ γ in simplex n.val,
      Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val))) := by
  let ρ := fun γ : JumpTimes n.val =>
    ENNReal.ofReal (β.val ^ n.val * Real.exp (-β.val * jump γ (Fin.last n.val)))
  have hρ : Measurable ρ := by unfold ρ jump; split <;> fun_prop
  have hd (γ : JumpTimes n.val) :
      (ρ γ).toReal * Real.exp (β.val * R.H α M.val u γ) =
        β.val ^ n.val *
          Real.exp (β.val * (R.H α M.val u γ - jump γ (Fin.last n.val))) := by
    dsimp only [ρ]
    rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg β.property.le _) (Real.exp_nonneg _))]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi : Integrable (fun γ : JumpTimes n.val => Real.exp (β.val * R.H α M.val u γ))
      (reference β n.val) := (M.property.1 β u 0).1
  rw [reference_density_provider β n.val n.pos] at hi
  change Integrable (fun γ : JumpTimes n.val => Real.exp (β.val * R.H α M.val u γ))
    ((volume.restrict (simplex n.val)).withDensity ρ) at hi
  have hiρ := (integrable_withDensity_iff_integrable_smul' (g := fun γ : JumpTimes n.val =>
    Real.exp (β.val * R.H α M.val u γ)) hρ
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
  have hi' : IntegrableOn (fun γ : JumpTimes n.val =>
      β.val ^ n.val * Real.exp (β.val *
        (R.H α M.val u γ - jump γ (Fin.last n.val)))) (simplex n.val) := by
    simpa only [smul_eq_mul, hd, IntegrableOn] using hiρ
  refine ⟨?_, ?_⟩
  · have hh := hi'.const_mul (β.val ^ n.val)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n.val β.property.ne'), one_mul,
      IntegrableOn] using hh
  · change normalization β n.val * ∫ γ : JumpTimes n.val,
      Real.exp (β.val * R.H α M.val u γ) ∂reference β n.val = _
    rw [reference_density_provider β n.val n.pos]
    have he := integral_withDensity_eq_integral_toReal_smul (μ := volume.restrict (simplex n.val))
      hρ (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (fun γ : JumpTimes n.val => Real.exp (β.val * R.H α M.val u γ))
    rw [he]
    simp only [smul_eq_mul, hd, integral_const_mul, normalization]
    exact inv_mul_cancel_left₀ (pow_ne_zero _ β.property.ne') _

private theorem subunit_volume (n : ℕ+) :
    let U : Set (JumpTimes n.val) := {γ | jump γ (Fin.last n.val) < 1}
    MeasurableSet U ∧ 0 < (volume.restrict (simplex n.val)) U ∧
      (volume.restrict (simplex n.val)) U < ∞ := by
  dsimp only
  let U : Set (JumpTimes n.val) := {γ | jump γ (Fin.last n.val) < 1}
  have hU : MeasurableSet U := by
    unfold U jump
    split <;> exact measurableSet_lt (by fun_prop) measurable_const
  refine ⟨hU, ?_, ?_⟩
  · have hp := reference_subunit_pos (⟨1, zero_lt_one⟩ : PositiveReal) n.val
    rw [reference_density_provider _ n.val n.pos] at hp
    by_contra h
    have hz : (volume.restrict (simplex n.val)) U = 0 := le_antisymm (not_lt.mp h) bot_le
    exact hp.ne' (withDensity_absolutelyContinuous _ _ hz)
  · rw [Measure.restrict_apply hU]
    have hs : U ∩ simplex n.val ⊆ Set.pi univ (fun _ : Fin n.val => Icc (0 : ℝ) 1) := by
      intro γ hγ i _
      have hj := jump_bounds hγ.2.monotone i.succ
      rw [jump_succ] at hj
      exact ⟨hj.1, hj.2.trans hγ.1.le⟩
    exact (measure_mono hs).trans_lt ((isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top)

private theorem terminal_bound (n : ℕ+) (α : ℝ) (M : R.Model α n.val)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) :
    ∀ i t, |R.terminalEnvironment α M.val i t| ≤
      ((|α| + 1) * A) * (1 + |t| ^ (3 / 4 : ℝ)) := by
  intro i t
  unfold R.terminalEnvironment
  split
  · change |α * M.val i t| ≤ _
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left (hb i t) (abs_nonneg α)
    have hp : 0 ≤ A * (1 + |t| ^ (3 / 4 : ℝ)) := by positivity
    nlinarith only [hh, hp]
  · have hp : 0 ≤ |α| * (A * (1 + |t| ^ (3 / 4 : ℝ))) := by positivity
    nlinarith only [hb i t, hp]

/-- A fixed positive lower temperature cutoff gives a deterministic polynomial
bound for both free energy and last passage, uniformly on a compact set;
R, `FE_blpp`, domination following `as_zero`. -/
theorem temperature_uniform_bound
    (n : ℕ+) (α : ℝ) (J : Set ℝ) (hJ : IsCompact J)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : R.Model α n.val) (A : ℝ), 1 ≤ A →
        (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
        ∀ β : PositiveReal, b ≤ β.val →
          ∀ u ∈ J,
            |R.F M β u| + |R.L M u| ≤ C * (1 + A ^ 4) := by
  -- Enclose the spatial compact set in a deterministic bounded interval.
  obtain ⟨K₀, hK₀⟩ := hJ.isBounded.subset_closedBall (0 : ℝ)
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hJK (u : ℝ) (hu : u ∈ J) : |u| ≤ K := by
    have hh := hK₀ hu
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
    exact hh.trans (le_max_left _ _)
  obtain ⟨C₀, hC₀, hH⟩ := H_polynomial_bound (0 : Fin (n.val + 1)) K hK
  let d := C₀ * (|α| + 1)
  have hd : 0 < d := mul_pos hC₀ (by positivity)
  let μ : Measure (JumpTimes n.val) := volume.restrict (simplex n.val)
  let U : Set (JumpTimes n.val) := {γ | jump γ (Fin.last n.val) < 1}
  obtain ⟨hU, hUpos, hUfin⟩ := subunit_volume n
  have hUreal : 0 < μ.real U := ENNReal.toReal_pos hUpos.ne' hUfin.ne
  have htail := integrableOn_simplex_exp n.val n.pos (b / 2) (half_pos hb)
  let I := ∫ γ : JumpTimes n.val, Real.exp (-(b / 2) * jump γ (Fin.last n.val)) ∂μ
  have hI : 0 < I := by
    apply (integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun γ => (Real.exp_pos _).le) htail).2
    have hs : Function.support (fun γ : JumpTimes n.val =>
        Real.exp (-(b / 2) * jump γ (Fin.last n.val))) = univ := by
      ext γ
      simp only [Function.mem_support, mem_univ, iff_true]
      exact Real.exp_ne_zero _
    rw [hs]
    exact hUpos.trans_le (measure_mono (subset_univ U))
  let c := 2 * (d + 8 * d ^ 4) + 2 * (2 * d + 1) +
    (|Real.log I| + |Real.log (μ.real U)|) / b
  refine ⟨c, by dsimp only [c]; positivity, fun M A hA hbM β hβ u hu => ?_⟩
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA4 : A ≤ A ^ 4 := by
    nlinarith only [hA, sq_nonneg (A - 1), sq_nonneg (A ^ 2 - 1)]
  have hp (γ : JumpTimes n.val) (hγ : γ ∈ closedSimplex n.val) :
      |R.H α M.val u γ| ≤ d * A *
        (1 + jump γ (Fin.last n.val) ^ (3 / 4 : ℝ)) := by
    have hh := hH (R.terminalEnvironment α M.val) ((|α| + 1) * A)
      (by positivity) (terminal_bound n α M A hA0 hbM) u (hJK u hu) γ hγ
    simpa only [R.H, Fin.val_zero, Nat.sub_zero, mul_assoc, mul_left_comm, d] using hh
  let Y := d * A + 8 * d ^ 4 * A ^ 4
  let D := 2 * d * A + 1
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  -- Young absorption leaves half of the negative terminal jump.
  have hcoer (γ : JumpTimes n.val) (hγ : γ ∈ closedSimplex n.val) :
      R.H α M.val u γ - jump γ (Fin.last n.val) ≤
        Y - jump γ (Fin.last n.val) / 2 := by
    have hy := PathLaws.mul_rpow_three_quarters_le (d * A) (1 / 2)
      (jump γ (Fin.last n.val)) (mul_nonneg hd.le hA0) (by norm_num)
      (jump_bounds hγ _).1
    rw [mul_pow] at hy
    norm_num only [one_div, inv_pow, inv_div, one_pow, div_one] at hy
    have hh := (le_abs_self _).trans (hp γ hγ)
    dsimp only [Y]
    nlinarith only [hy, hh]
  -- On the fixed short-tail region the energy is bounded below linearly in A.
  have hshort (γ : JumpTimes n.val) (hγ : γ ∈ closedSimplex n.val)
      (hγU : γ ∈ U) : -D ≤ R.H α M.val u γ - jump γ (Fin.last n.val) := by
    change jump γ (Fin.last n.val) < 1 at hγU
    have hT := (jump_bounds hγ (Fin.last n.val)).1
    have hpow := Real.rpow_le_one hT hγU.le (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    have hh := neg_le_of_abs_le (hp γ hγ)
    have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg hd.le hA0)
    dsimp only [D]
    linarith only [hh, hm, hγU]
  obtain ⟨hi, hZ⟩ := partition_volume_formula n α M β u
  have hz : 0 < R.Z M β u := (M.property.1 β u 0).2
  -- Integrate the residual tail at the lower cutoff b.
  have hupperZ : R.Z M β u ≤ Real.exp (β.val * Y) * I := by
    rw [hZ, ← integral_const_mul]
    apply integral_mono_ae hi (htail.const_mul _)
    filter_upwards [ae_restrict_mem (isOpen_simplex n.val).measurableSet] with γ hγ
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hcoer γ hγ.monotone) β.property.le
    have ht := mul_le_mul_of_nonneg_right hβ (jump_bounds hγ.monotone (Fin.last n.val)).1
    linarith only [hh, ht]
  -- Restrict to the deterministic positive-volume set before taking logarithms.
  have hlowerZ : μ.real U * Real.exp (-(β.val * D)) ≤ R.Z M β u := by
    rw [hZ]
    have : IsFiniteMeasure (μ.restrict U) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hUfin⟩
    calc
      _ = ∫ _γ in U, Real.exp (-(β.val * D)) ∂μ := by
        simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
      _ ≤ ∫ γ in U, Real.exp (β.val *
          (R.H α M.val u γ - jump γ (Fin.last n.val))) ∂μ := by
        apply integral_mono_ae (integrable_const _) hi.integrableOn
        filter_upwards [ae_restrict_mem hU,
          (ae_restrict_mem (isOpen_simplex n.val).measurableSet).filter_mono
            (ae_mono Measure.restrict_le_self)] with γ hγU hγ
        apply Real.exp_le_exp.mpr
        simpa only [mul_neg] using
          mul_le_mul_of_nonneg_left (hshort γ hγ.monotone hγU) β.property.le
      _ ≤ _ := setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun γ => (Real.exp_pos _).le)
  have hupperF : R.F M β u ≤ Y + |Real.log I| / b := by
    have hh := Real.log_le_log hz hupperZ
    rw [Real.log_mul (Real.exp_pos _).ne' hI.ne', Real.log_exp] at hh
    have hmul := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr β.property.le)
    have hlog : β.val⁻¹ * Real.log I ≤ |Real.log I| / b := by
      calc
        _ ≤ β.val⁻¹ * |Real.log I| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr
          β.property.le)
        _ ≤ b⁻¹ * |Real.log I| := mul_le_mul_of_nonneg_right (inv_le_inv₀ β.property hb |>.2 hβ)
          (abs_nonneg _)
        _ = _ := by ring
    change β.val⁻¹ * Real.log (R.Z M β u) ≤ _
    rw [mul_add, inv_mul_cancel_left₀ β.property.ne'] at hmul
    linarith only [hmul, hlog]
  have hlowerF : -(D + |Real.log (μ.real U)| / b) ≤ R.F M β u := by
    have hh := Real.log_le_log (mul_pos hUreal (Real.exp_pos _)) hlowerZ
    rw [Real.log_mul hUreal.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    have hmul := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr β.property.le)
    have hlog : -( |Real.log (μ.real U)| / b) ≤ β.val⁻¹ * Real.log (μ.real U) := by
      have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (μ.real U))) (inv_nonneg.mpr
        β.property.le)
      have h2 := mul_le_mul_of_nonneg_right (inv_le_inv₀ β.property hb |>.2 hβ) (abs_nonneg
        (Real.log (μ.real U)))
      rw [div_eq_inv_mul]
      linarith only [h1, h2]
    change _ ≤ β.val⁻¹ * Real.log (R.Z M β u)
    rw [mul_add, mul_neg, inv_mul_cancel_left₀ β.property.ne'] at hmul
    linarith only [hmul, hlog]
  -- The same two energy estimates bound the variational supremum.
  have hLupper : R.L M u ≤ Y := by
    apply csSup_le
    · rw [Measure.restrict_apply hU] at hUpos
      obtain ⟨γ, hγ⟩ := nonempty_of_measure_ne_zero hUpos.ne'
      exact ⟨_, ⟨⟨γ, hγ.2.monotone⟩, rfl⟩⟩
    · rintro _ ⟨γ, rfl⟩
      exact (hcoer γ.val γ.property).trans
        (sub_le_self _ (div_nonneg (jump_bounds γ.property _).1 (by norm_num)))
  have hLlower : -D ≤ R.L M u := by
    have hmass := hUpos
    rw [Measure.restrict_apply hU] at hmass
    obtain ⟨γ, hγ⟩ := nonempty_of_measure_ne_zero hmass.ne'
    have hl := le_csSup (M.property.2 u 0)
      (mem_range_self (f := lastPassageEnergy (R.terminalEnvironment α M.val) u 0)
        ⟨γ, hγ.2.monotone⟩)
    exact (hshort γ hγ.2.monotone hγ.1).trans hl
  have hFabs : |R.F M β u| ≤ Y + D +
      (|Real.log I| + |Real.log (μ.real U)|) / b := by
    rw [add_div]
    apply abs_le.mpr
    constructor <;> linarith only [hupperF, hlowerF, hY, hD,
      div_nonneg (abs_nonneg (Real.log I)) hb.le,
      div_nonneg (abs_nonneg (Real.log (μ.real U))) hb.le]
  have hLabs : |R.L M u| ≤ Y + D := by
    exact abs_le.mpr ⟨by linarith only [hLlower, hY], by linarith only [hLupper, hD]⟩
  have hYA : Y ≤ (d + 8 * d ^ 4) * (1 + A ^ 4) := by
    dsimp only [Y]
    nlinarith only [hA4, hd.le, pow_nonneg hd.le 4]
  have hDA : D ≤ (2 * d + 1) * (1 + A ^ 4) := by
    dsimp only [D]
    nlinarith only [hA4, hd.le, pow_nonneg hA0 4]
  have hlognonneg : 0 ≤ (|Real.log I| + |Real.log (μ.real U)|) / b := by positivity
  dsimp only [c]
  nlinarith only [hFabs, hLabs, hYA, hDA, hlognonneg, pow_nonneg hA0 4]

end PathLaws.StationaryOCY.BF
