/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Tails
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.Localization
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # Mollifier limits aux -/

@[expose] public section

/-!
# Compact profiles and normalization estimates

R: `int_uc`, `conv_Z`, `Z_low`, `Q_uc`. Polynomial envelopes supply the
Bochner integrability of compact profiles. All logarithms and denominators
below are on the existing positive partition-function domain.
-/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY

/-- Exponential Hamiltonians are integrable in the compact continuous-function
norm under a polynomial envelope; R, `int_uc`. -/
theorem integrable_expHOn (β : PositiveReal) {n : ℕ} (B : Environment n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (expHOn K q B k) (reference β (n - k.val)) := by
  -- The source's integrable tail majorant also bounds the spatial supremum.
  obtain ⟨R, hR, hKR⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  obtain ⟨g, hg, hbound⟩ := uniform_integrable_exp_H_bound β k A R q hA hR.le hq
  have hc : Continuous (expHOn K q B k) :=
    (continuous_expHOn K q k).comp (continuous_const.prodMk continuous_id)
  apply hg.abs.mono' hc.aestronglyMeasurable
  filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).2
  intro x
  change |Real.exp (q * H B x.val k γ)| ≤ |g γ|
  rw [abs_of_pos (Real.exp_pos _)]
  exact (hbound B hb x.val (by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKR x.property) γ hγ).trans
    (le_abs_self _)

/-- The positive partition profile on a compact set; R, `conv_Z`.
The polynomial bound is used only to establish continuity. -/
noncomputable def ZOn {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) : C(K, ℝ) :=
  ⟨fun x => Z M x.val k, (continuous_Z_of_polynomial M A hA hb k).comp continuous_subtype_val⟩

/-- Integrating the compact Hamiltonian profile gives exactly the normalized
partition function, with its Bochner integrability; R, `conv_Z`. -/
theorem ZOn_integral {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    Integrable (expHOn K β.val M.val k) (reference β (n - k.val)) ∧
      ZOn M A hA hb K k = normalization β (n - k.val) •
        ∫ γ, expHOn K β.val M.val k γ ∂reference β (n - k.val) := by
  have hi := integrable_expHOn β M.val A hA hb K k β.val β.property.le
  refine ⟨hi, ?_⟩
  ext x
  rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply hi]
  rfl

/-- One positive lower bound works for bounded starts and all environments
with a fixed polynomial envelope; R, `Z_low`. -/
theorem uniform_Z_lower_bound (β : PositiveReal) {n : ℕ} (k : Fin (n + 1))
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : Model β n,
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x, |x| ≤ R → c ≤ Z M x k := by
  -- The previously proved logarithmic envelope bounds the partition away from zero.
  obtain ⟨D, _, hD⟩ := uniform_log_Z_bound β k R hR
  refine ⟨Real.exp (-(D * (1 + A ^ 4))), Real.exp_pos _, fun M hb x hx => ?_⟩
  have hlo := (abs_le.mp (hD M A hA hb x hx)).1
  calc
    _ ≤ Real.exp (Real.log (Z M x k)) := Real.exp_le_exp.mpr hlo
    _ = _ := Real.exp_log (M.property x k).2

/-- The reciprocal partition profile on its positive domain; R, `Z_low`. -/
noncomputable def invZOn {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) : C(K, ℝ) :=
  ⟨fun x => (Z M x.val k)⁻¹, (ZOn M A hA hb K k).continuous.inv₀
    (fun x => (M.property x.val k).2.ne')⟩

/-- The free-energy profile on its positive domain; R, `LPcvg_eps`, `conv_Z`. -/
noncomputable def FOn {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) : C(K, ℝ) :=
  ⟨fun x => F M x.val k, ((ZOn M A hA hb K k).continuous.log
    (fun x => (M.property x.val k).2.ne')).const_mul β.val⁻¹⟩

/-- The reference density of the quenched measure as a compact profile;
R, `Q_uc`. Its denominator is the existing strictly positive partition. -/
noncomputable def densityOn {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : C(K, ℝ) :=
  normalization β (n - k.val) • (expHOn K β.val M.val k γ * invZOn M A hA hb K k)

/-- Every compact density profile is Bochner integrable; R, `Q_uc`. -/
theorem integrable_densityOn {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    Integrable (densityOn M A hA hb K k) (reference β (n - k.val)) := by
  exact ((integrable_expHOn β M.val A hA hb K k β.val β.property.le).mul_const
    (invZOn M A hA hb K k)).smul (normalization β (n - k.val))

/-- Logarithms are Lipschitz on a half-line bounded away from zero;
R, the normalization step following `Z_low`. -/
theorem abs_log_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ c⁻¹ * |a - b| := by
  have ha0 := hc.trans_le ha
  have hb0 := hc.trans_le hb
  have hstep {u v : ℝ} (hu : c ≤ u) (hv : c ≤ v) (hvu : v ≤ u) :
      Real.log u - Real.log v ≤ c⁻¹ * (u - v) := by
    have hv0 := hc.trans_le hv
    have hu0 := hc.trans_le hu
    have hh := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [Real.log_div hu0.ne' hv0.ne'] at hh
    have hd : u / v - 1 = (u - v) / v := by
      rw [sub_div, div_self hv0.ne']
    rw [hd, div_eq_mul_inv] at hh
    exact hh.trans (by
      rw [mul_comm c⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hv) (sub_nonneg.mpr hvu))
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb0 hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep ha hb hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha0 hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    exact hstep hb ha hab

/-- A bounded measurable test changes by at most its bound times the L1
change of probability densities; R, `Q_uc`. Integrability is explicit. -/
theorem bounded_density_test_difference {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (p q g : E → ℝ)
    (hp : StationaryOneLevel.is_probability_density μ p)
    (hq : StationaryOneLevel.is_probability_density μ q)
    (hg : Measurable g) (C : ℝ) (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z => g z * p z) μ ∧ Integrable (fun z => g z * q z) μ ∧
      Integrable (fun z => |p z - q z|) μ ∧
      |(∫ z, g z * p z ∂μ) - ∫ z, g z * q z ∂μ| ≤ C * ∫ z, |p z - q z| ∂μ := by
  have hi := hp.2.1.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hj := hq.2.1.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hd := (hp.2.1.sub hq.2.1).abs
  refine ⟨hi, hj, hd, ?_⟩
  rw [← integral_sub hi hj, ← integral_const_mul]
  calc
    _ ≤ ∫ z, |g z * p z - g z * q z| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono (hi.sub hj).abs (hd.const_mul C) (fun z => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _))

/-- The actual all-level reference density is a probability density;
Z, `eq:Q`, R, `Q_uc`. -/
theorem Q_is_probability_density {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) :
    StationaryOneLevel.is_probability_density (reference β (n - k.val))
      (fun γ => normalization β (n - k.val) * weight β M.val x k γ / Z M x k) := by
  refine ⟨fun γ => div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
    (Real.exp_nonneg _)) (M.property x k).2.le, (Q_probability M x k).1, ?_⟩
  rw [integral_div, integral_const_mul]
  exact div_self (show Z M x k ≠ 0 from (M.property x k).2.ne')

/-- Bounded compact test profiles pass through the uniform truncation
principle; R, `int_uc`, `poly_unif`. Pointwise convergence in the compact
profile norm suffices, in particular the printed convergence on every truncation. -/
theorem compact_uniform_weighted_test_convergence (β : PositiveReal) {n : ℕ}
    (B : ℕ → Environment n) (B₀ : Environment n)
    (hconv : Tendsto B atTop (𝓝 B₀)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ r i t, |B r i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |B₀ i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) (q : ℝ) (hq : 0 ≤ q)
    (h : ℕ → JumpTimes (n - k.val) → C(K, ℝ)) (h₀ : JumpTimes (n - k.val) → C(K, ℝ))
    (hm : ∀ r, AEStronglyMeasurable (h r) (reference β (n - k.val)))
    (hm₀ : AEStronglyMeasurable h₀ (reference β (n - k.val)))
    (C : ℝ) (hh : ∀ r γ, ‖h r γ‖ ≤ C) (hh₀ : ∀ γ, ‖h₀ γ‖ ≤ C)
    (ht : ∀ γ, Tendsto (fun r => h r γ) atTop (𝓝 (h₀ γ))) :
    (∀ r, Integrable (fun γ => expHOn K q (B r) k γ * h r γ) (reference β (n - k.val))) ∧
      Integrable (fun γ => expHOn K q B₀ k γ * h₀ γ) (reference β (n - k.val)) ∧
      Tendsto (fun r => ∫ γ, expHOn K q (B r) k γ * h r γ ∂reference β (n - k.val)) atTop
        (𝓝 (∫ γ, expHOn K q B₀ k γ * h₀ γ ∂reference β (n - k.val))) := by
  let μ := reference β (n - k.val)
  have hc (W : Environment n) : Continuous (expHOn K q W k) :=
    (continuous_expHOn K q k).comp (continuous_const.prodMk continuous_id)
  have hi r := (integrable_expHOn β (B r) A hA (hb r) K k q hq).mul_bdd
    (hm r) (Eventually.of_forall (hh r))
  have hi₀ := (integrable_expHOn β B₀ A hA hb₀ K k q hq).mul_bdd
    hm₀ (Eventually.of_forall hh₀)
  obtain ⟨R, hR, hKR⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  obtain ⟨g, hg, hbound⟩ := uniform_integrable_exp_H_bound β k A R q hA hR.le hq
  refine ⟨hi, hi₀, ?_⟩
  -- On bounded tails the profiles converge; the common exponential tail bounds the rest.
  apply tendsto_integral_of_dominated_convergence (fun γ => |g γ| * C)
    (fun r => (hc (B r)).aestronglyMeasurable.mul (hm r)) (hg.abs.mul_const C)
  · intro r
    filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
    apply (norm_mul_le _ _).trans
    apply mul_le_mul _ (hh r γ) (norm_nonneg _) (abs_nonneg _)
    apply (ContinuousMap.norm_le _ (abs_nonneg _)).2
    intro x
    change |Real.exp (q * H (B r) x.val k γ)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    exact (hbound (B r) (hb r) x.val (by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKR x.property) γ hγ).trans
      (le_abs_self _)
  · exact Eventually.of_forall fun γ =>
      (((continuous_expHOn K q k).comp (continuous_id.prodMk continuous_const)).tendsto B₀ |>.comp
        hconv).mul (ht γ)

/-- The compact partition profile with a terminal cutoff; R, `LPcvg_ZR`.
Polynomial growth guarantees integrability of the compact profile on every cutoff. -/
noncomputable def ZCutoffOn {β : PositiveReal} {n : ℕ} (B : Environment n)
    (K : Compacts ℝ) (k : Fin (n + 1)) (R : ℕ)
    (hi : Integrable (expHOn K β.val B k) (reference β (n - k.val))) : C(K, ℝ) :=
  ⟨fun x => normalization β (n - k.val) *
      ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)}, weight β B x.val k γ
        ∂reference β (n - k.val), by
    have he : (fun x : K => normalization β (n - k.val) *
        ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)}, weight β B x.val k γ
          ∂reference β (n - k.val)) =
        normalization β (n - k.val) • ⇑(∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)},
          expHOn K β.val B k γ ∂reference β (n - k.val)) := by
      funext x
      rw [Pi.smul_apply, ContinuousMap.integral_apply hi.integrableOn]
      rfl
    rw [he]
    exact (ContinuousMap.continuous _).const_smul _⟩

/-- Removing the cutoff converges in the compact profile norm, with explicit
Bochner integrability; R, `int_uc`, `LPcvg_ZR`. -/
theorem compact_uniform_Z_cutoff_convergence {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    let hi := integrable_expHOn β M.val A hA hb K k β.val β.property.le
    (∀ R : ℕ, IntegrableOn (expHOn K β.val M.val k)
      {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)} (reference β (n - k.val))) ∧
      Tendsto (fun R => ZCutoffOn M.val K k R hi) atTop (𝓝 (ZOn M A hA hb K k)) := by
  intro hi
  -- Exhaust the same terminal cutoffs in the Banach space of compact profiles.
  obtain ⟨hcut, ht⟩ := tendsto_integral_terminal_truncation
    (reference β (n - k.val)) (expHOn K β.val M.val k) hi
  refine ⟨hcut, ?_⟩
  -- Evaluation identifies the normalized Bochner integral with the cutoff profile.
  have he R : ZCutoffOn M.val K k R hi = normalization β (n - k.val) •
      ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)}, expHOn K β.val M.val k γ
        ∂reference β (n - k.val) := by
    ext x
    rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply hi.integrableOn]
    rfl
  simp_rw [he]
  rw [(ZOn_integral M A hA hb K k).2]
  exact ht.const_smul _

/-- The logarithm of a strictly positive compact profile; R, `Z_low`.
The positivity witness is the domain guard for the logarithm. -/
noncomputable def logPositiveOn {K : Compacts ℝ} (f : C(K, ℝ)) (hf : ∀ x, 0 < f x) : C(K, ℝ) :=
  ⟨fun x => Real.log (f x), f.continuous.log (fun x => (hf x).ne')⟩

/-- The reciprocal of a strictly positive compact profile; R, `Z_low`. -/
noncomputable def invPositiveOn {K : Compacts ℝ} (f : C(K, ℝ)) (hf : ∀ x, 0 < f x) : C(K, ℝ) :=
  ⟨fun x => (f x)⁻¹, f.continuous.inv₀ (fun x => (hf x).ne')⟩

/-- Uniformly positive compact profiles have uniform log and reciprocal
limits; R, the step from `Z_low` to `Q_uc` and `LPcvg_eps`. -/
theorem positive_profile_transforms_tendsto {K : Compacts ℝ}
    (f : ℕ → C(K, ℝ)) (f₀ : C(K, ℝ)) (ht : Tendsto f atTop (𝓝 f₀))
    (c : ℝ) (hc : 0 < c) (hf : ∀ r x, c ≤ f r x) (hf₀ : ∀ x, c ≤ f₀ x) :
    Tendsto (fun r => logPositiveOn (f r) (fun x => hc.trans_le (hf r x))) atTop
      (𝓝 (logPositiveOn f₀ (fun x => hc.trans_le (hf₀ x)))) ∧
    Tendsto (fun r => invPositiveOn (f r) (fun x => hc.trans_le (hf r x))) atTop
      (𝓝 (invPositiveOn f₀ (fun x => hc.trans_le (hf₀ x)))) := by
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
      (by simpa only [mul_zero] using hn.const_mul c⁻¹)
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    exact (abs_log_sub_le hc (hf r x) (hf₀ x)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (f r - f₀) x) (by positivity))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
      (by simpa only [mul_zero] using hn.const_mul (c⁻¹ * c⁻¹))
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    change |(f r x)⁻¹ - (f₀ x)⁻¹| ≤ _
    rw [inv_sub_inv' (hc.trans_le (hf r x)).ne' (hc.trans_le (hf₀ x)).ne', abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (hc.trans_le (hf r x))),
      abs_of_pos (inv_pos.mpr (hc.trans_le (hf₀ x))), abs_sub_comm]
    calc
      _ ≤ c⁻¹ * ‖f r - f₀‖ * c⁻¹ :=
        mul_le_mul (mul_le_mul (inv_anti₀ hc (hf r x))
          (ContinuousMap.norm_coe_le_norm (f r - f₀) x) (abs_nonneg _) (by positivity))
          (inv_anti₀ hc (hf₀ x))
          (inv_pos.mpr (hc.trans_le (hf₀ x))).le
          (mul_nonneg (inv_pos.mpr hc).le (norm_nonneg _))
      _ = _ := by ring

/-- A single positive lower bound controls full and cutoff partitions on
a compact set for every cutoff at least one; R, `LP_logZRL`, `Z_low`. -/
theorem uniform_Z_and_cutoff_lower_bound {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) :
    let hi := integrable_expHOn β M.val A (zero_le_one.trans hA) hb K k β.val β.property.le
    ∃ c : ℝ, 0 < c ∧ (∀ x : K, c ≤ Z M x.val k) ∧
      ∀ (R : ℕ) (x : K), c ≤ ZCutoffOn M.val K k (R + 1) hi x := by
  intro hi
  obtain ⟨L, hL, hKL⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  obtain ⟨c, hc, hfull⟩ := uniform_Z_lower_bound β k A L hA hL.le
  obtain ⟨D, _, hcut⟩ := uniform_log_Z_cutoff_bound β k L hL.le
  let d := Real.exp (-(D * (1 + A ^ 4)))
  have hd : 0 < d := Real.exp_pos _
  have hx (x : K) : |x.val| ≤ L := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKL x.property
  refine ⟨min c d, lt_min hc hd, fun x => (min_le_left _ _).trans (hfull M hb x.val (hx x)),
    fun R x => (min_le_right _ _).trans ?_⟩
  have hR : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le R)
  obtain ⟨_, hpos, hlog⟩ := hcut M A hA hb x.val (hx x) ((R + 1 : ℕ) : ℝ) hR
  have hlo := (abs_le.mp hlog).1
  calc
    _ ≤ Real.exp (Real.log (ZCutoffOn M.val K k (R + 1) hi x)) := Real.exp_le_exp.mpr hlo
    _ = _ := Real.exp_log hpos

/-- Normalization preserves compact-uniform L1 convergence of integrable
profiles when the multiplier converges in the compact norm; R, `Q_uc`.
This is a Banach-algebra estimate, also used for terminal cutoff removal. -/
theorem integral_norm_mul_profiles_tendsto {K : Compacts ℝ} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (w : ℕ → E → C(K, ℝ)) (w₀ : E → C(K, ℝ))
    (hi : ∀ r, Integrable (w r) μ) (hi₀ : Integrable w₀ μ)
    (hw : Tendsto (fun r => ∫ z, ‖w r z - w₀ z‖ ∂μ) atTop (𝓝 0))
    (u : ℕ → C(K, ℝ)) (u₀ : C(K, ℝ)) (hu : Tendsto u atTop (𝓝 u₀)) :
    (∀ r, Integrable (fun z => ‖w r z - w₀ z‖) μ) ∧
    (∀ r, Integrable (fun z => ‖w r z * u r - w₀ z * u₀‖) μ) ∧
      Tendsto (fun r => ∫ z, ‖w r z * u r - w₀ z * u₀‖ ∂μ) atTop (𝓝 0) := by
  have hid (r : ℕ) : Integrable (fun z => ‖w r z * u r - w₀ z * u₀‖) μ :=
    ((hi r).mul_const (u r) |>.sub (hi₀.mul_const u₀)).norm
  have hdiff (r : ℕ) : Integrable (fun z => ‖w r z - w₀ z‖) μ := ((hi r).sub hi₀).norm
  have ht : Tendsto (fun r => (∫ z, ‖w r z - w₀ z‖ ∂μ) * ‖u r‖ +
      (∫ z, ‖w₀ z‖ ∂μ) * ‖u r - u₀‖) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_add] using (hw.mul hu.norm).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (∫ z, ‖w₀ z‖ ∂μ))
  refine ⟨hdiff, hid, squeeze_zero (fun r => integral_nonneg fun _ => norm_nonneg _) (fun r => ?_)
    ht⟩
  calc
    _ ≤ ∫ z, ‖w r z - w₀ z‖ * ‖u r‖ + ‖w₀ z‖ * ‖u r - u₀‖ ∂μ := by
      have hb : Integrable (fun z => ‖w r z - w₀ z‖ * ‖u r‖ + ‖w₀ z‖ * ‖u r - u₀‖) μ :=
        ((hdiff r).mul_const ‖u r‖).add (hi₀.norm.mul_const ‖u r - u₀‖)
      apply integral_mono (hid r) hb
      intro z
      change ‖w r z * u r - w₀ z * u₀‖ ≤ ‖w r z - w₀ z‖ * ‖u r‖ + ‖w₀ z‖ * ‖u r - u₀‖
      calc
        _ = ‖(w r z - w₀ z) * u r + w₀ z * (u r - u₀)‖ := by
          congr 1
          rw [sub_mul, mul_sub]
          abel
        _ ≤ ‖(w r z - w₀ z) * u r‖ + ‖w₀ z * (u r - u₀)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by
      rw [integral_add ((hdiff r).mul_const _) (hi₀.norm.mul_const _),
        integral_mul_const, integral_mul_const]

/-- Mollifying a polynomial environment at a scale at most one gives an
actual all-level model; R, `Beps_path`, `D_grow`. The constructor proves
the integral domain instead of introducing an off-domain partition. -/
noncomputable def mollifiedModel {β : PositiveReal} {n : ℕ} (B : Environment n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ)
    (ε : ℝ≥0) (hε : ε ≤ 1) : Model β n :=
  ⟨mollifiedEnvironment B φ hφ ε, by
    obtain ⟨C, hC, hc⟩ := mollification_polynomial_bound (n := n) φ hφ
    have hbd i t : |mollifiedEnvironment B φ hφ ε i t| ≤ C * A * (1 + |t| ^ (3 / 4 : ℝ)) :=
      (hc B A hA hb ε hε i t).2
    exact integral_domain_of_polynomial β _ (C * A) (mul_nonneg hC.le hA) hbd⟩

/-- Evaluation of the compact quenched density is the printed reference
density; Z, `eq:Q`, R, `Q_uc`. -/
theorem densityOn_apply {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) (x : K) :
    densityOn M A hA hb K k γ x =
      normalization β (n - k.val) * weight β M.val x.val k γ / Z M x.val k := by
  change normalization β (n - k.val) *
    (weight β M.val x.val k γ * (Z M x.val k)⁻¹) = _
  rw [div_eq_mul_inv, mul_assoc]

/-- Two quenched replicas have the product of their reference densities;
R, `prod_unif`, Z, `eq:Q`. -/
theorem integral_Q_prod {β : PositiveReal} {n : ℕ} (M N : Model β n)
    (x y : ℝ) (k l : Fin (n + 1))
    (g : JumpTimes (n - k.val) × JumpTimes (n - l.val) → ℝ)
    (hg : Integrable g ((Q M x k).prod (Q N y l))) :
    Integrable (fun z => g z *
      ((normalization β (n - k.val) * weight β M.val x k z.1 / Z M x k) *
       (normalization β (n - l.val) * weight β N.val y l z.2 / Z N y l)))
      ((reference β (n - k.val)).prod (reference β (n - l.val))) ∧
      (∫ z, g z ∂(Q M x k).prod (Q N y l)) = ∫ z, g z *
        ((normalization β (n - k.val) * weight β M.val x k z.1 / Z M x k) *
         (normalization β (n - l.val) * weight β N.val y l z.2 / Z N y l))
        ∂(reference β (n - k.val)).prod (reference β (n - l.val)) := by
  let p := fun γ => normalization β (n - k.val) * weight β M.val x k γ / Z M x k
  let q := fun γ => normalization β (n - l.val) * weight β N.val y l γ / Z N y l
  have hp' : Measurable p := by
    have hc := Real.continuous_exp.comp ((continuous_H M.val x k).const_mul β.val)
    exact (hc.measurable.const_mul _).div_const _
  have hq : Measurable q := by
    have hc := Real.continuous_exp.comp ((continuous_H N.val y l).const_mul β.val)
    exact (hc.measurable.const_mul _).div_const _
  have hnon (z : JumpTimes (n - k.val) × JumpTimes (n - l.val)) : 0 ≤ p z.1 * q z.2 :=
    mul_nonneg ((Q_is_probability_density M x k).1 _) ((Q_is_probability_density N y l).1 _)
  have hm : Measurable (fun z : JumpTimes (n - k.val) × JumpTimes (n - l.val) =>
      ENNReal.ofReal (p z.1 * q z.2)) :=
    ((hp'.comp measurable_fst).mul (hq.comp measurable_snd)).ennreal_ofReal
  have he : (Q M x k).prod (Q N y l) =
      ((reference β (n - k.val)).prod (reference β (n - l.val))).withDensity
        (fun z => ENNReal.ofReal (p z.1 * q z.2)) := by
    unfold Q
    rw [prod_withDensity hp'.ennreal_ofReal hq.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul ((Q_is_probability_density M x k).1 _)).symm
  rw [he] at hg ⊢
  have hi := (integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hg
  simp only [ENNReal.toReal_ofReal (hnon _), smul_eq_mul] at hi
  refine ⟨by simpa only [mul_comm] using hi, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _
    => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnon _), smul_eq_mul, mul_comm, p, q]

/-- At any compact starting point the scalar L1 density error is bounded
by the compact profile L1 error; R, `TV_unif`. -/
theorem integral_density_error_le_profile_error {β : PositiveReal} {n : ℕ} (M N : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb' : ∀ i t, |N.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) (x : K) :
    Integrable (fun γ => |normalization β (n - k.val) * weight β M.val x.val k γ / Z M x.val k -
      normalization β (n - k.val) * weight β N.val x.val k γ / Z N x.val k|) (reference β (n -
        k.val)) ∧
    Integrable (fun γ => ‖densityOn M A hA hb K k γ - densityOn N A hA hb' K k γ‖)
      (reference β (n - k.val)) ∧
    (∫ γ, |normalization β (n - k.val) * weight β M.val x.val k γ / Z M x.val k -
      normalization β (n - k.val) * weight β N.val x.val k γ / Z N x.val k| ∂reference β (n -
        k.val)) ≤
      ∫ γ, ‖densityOn M A hA hb K k γ - densityOn N A hA hb' K k γ‖ ∂reference β (n - k.val) := by
  have hi : Integrable (fun γ => |normalization β (n - k.val) * weight β M.val x.val k γ / Z M x.val
    k -
      normalization β (n - k.val) * weight β N.val x.val k γ / Z N x.val k|) (reference β (n -
        k.val)) :=
    ((Q_probability M x.val k).1.sub (Q_probability N x.val k).1).abs
  have hd := ((integrable_densityOn M A hA hb K k).sub (integrable_densityOn N A hA hb' K k)).norm
  refine ⟨hi, hd, integral_mono hi hd (fun γ => ?_)⟩
  have hh := ContinuousMap.norm_coe_le_norm (densityOn M A hA hb K k γ - densityOn N A hA hb' K k γ)
    x
  simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs, densityOn_apply] using hh


/-- The compact-kernel convolution is continuous in its input environment; R, `Beps_path`. -/
theorem continuous_mollifiedEnvironment_input {n : ℕ} (φ : ℝ → ℝ)
    (hφ : StationaryOneLevel.is_mollifier φ) (ε : ℝ≥0) :
    Continuous (fun B : Environment n => mollifiedEnvironment B φ hφ ε) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Environment n × ℝ => ∫ r,
    φ r * (z.1 i (z.2-ε.val*r)-z.1 i (-(ε.val*r))))
  have hφc := hφ.1.continuous
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support hφ.2.2.1 (by fun_prop)
  intro z r _ hr
  rw [image_eq_zero_of_notMem_tsupport hr,zero_mul]

/-- Signed Fubini for two probability-kernel disintegrations, commuting the first tail with the
second entrance; R, `sw_cond`. -/
theorem integral_bounded_compProd_pair {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel A B) (η : Kernel C D) [IsMarkovKernel κ] [IsMarkovKernel η]
    (f : (A × B) × (C × D) → ℝ) (hf : Measurable f)
    (L : ℝ) (hL : ∀ z, |f z| ≤ L) :
    Integrable f ((μ ⊗ₘ κ).prod (ν ⊗ₘ η)) ∧
    (∀ a c, Integrable (fun z => f ((a, z.1), (c, z.2))) ((κ a).prod (η c))) ∧
    (∀ a, Integrable (fun c => ∫ z, f ((a, z.1), (c, z.2)) ∂(κ a).prod (η c)) ν) ∧
    Integrable (fun a => ∫ c, ∫ z, f ((a, z.1), (c, z.2)) ∂(κ a).prod (η c) ∂ν) μ ∧
    (∫ z, f z ∂(μ ⊗ₘ κ).prod (ν ⊗ₘ η)) =
      ∫ a, ∫ c, ∫ z, f ((a, z.1), (c, z.2)) ∂(κ a).prod (η c) ∂ν ∂μ := by
  have hi (ρ : Measure ((A × B) × (C × D))) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    (integrable_const L).mono' hf.aestronglyMeasurable (Eventually.of_forall hL)
  have hinner : StronglyMeasurable (fun u : A × B => ∫ v, f (u, v) ∂ν ⊗ₘ η) :=
    hf.stronglyMeasurable.integral_prod_right'
  have houter : Integrable (fun u : A × B => ∫ v, f (u, v) ∂ν ⊗ₘ η) (μ ⊗ₘ κ) :=
    (integrable_const L).mono' hinner.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        have hb : ∀ᵐ v ∂ν ⊗ₘ η, ‖f (u,v)‖ ≤ L := Eventually.of_forall fun v => hL (u,v)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const hb)
  -- Bounded kernel sections and their successive signed integrals are integrable.
  have hsec (a : A) (c : C) : Integrable (fun z => f ((a,z.1),(c,z.2))) ((κ a).prod (η c)) :=
    (integrable_const L).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun z => hL ((a,z.1),(c,z.2)))
  let ξ : Kernel (A × C) (B × D) :=
    (κ.comap Prod.fst measurable_fst).prod (η.comap Prod.snd measurable_snd)
  have hI : StronglyMeasurable (fun ac : A × C =>
      ∫ z, f ((ac.1,z.1),(ac.2,z.2)) ∂(κ ac.1).prod (η ac.2)) := by
    have hm : Measurable (fun z : (A × C) × (B × D) => f ((z.1.1,z.2.1),(z.1.2,z.2.2))) :=
      hf.comp (by fun_prop)
    simpa only [ξ, Kernel.prod_apply, Kernel.comap_apply] using
      hm.stronglyMeasurable.integral_kernel_prod_right' (κ := ξ)
  have hIb (a : A) (c : C) : |∫ z, f ((a,z.1),(c,z.2)) ∂(κ a).prod (η c)| ≤ L := by
    have hb : ∀ᵐ z ∂(κ a).prod (η c), ‖f ((a,z.1),(c,z.2))‖ ≤ L :=
      Eventually.of_forall fun z => hL ((a,z.1),(c,z.2))
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb
  have hmid (a : A) : Integrable (fun c => ∫ z, f ((a,z.1),(c,z.2)) ∂(κ a).prod (η c)) ν :=
    (integrable_const L).mono' (hI.comp_measurable (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun c => hIb a c)
  have hout : Integrable (fun a => ∫ c, ∫ z, f ((a,z.1),(c,z.2)) ∂(κ a).prod (η c) ∂ν) μ :=
    (integrable_const L).mono' hI.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun a => by
        have hb : ∀ᵐ c ∂ν, ‖∫ z, f ((a,z.1),(c,z.2)) ∂(κ a).prod (η c)‖ ≤ L :=
          Eventually.of_forall fun c => by simpa only [Real.norm_eq_abs] using hIb a c
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const hb)
  refine ⟨hi _, hsec, hmid, hout, ?_⟩
  rw [integral_prod _ (hi _), Measure.integral_compProd houter]
  apply integral_congr_ae (Eventually.of_forall fun a => ?_)
  have hmeas : Measurable (fun z : (B × C) × D => f ((a,z.1.1),(z.1.2,z.2))) :=
    hf.comp (by fun_prop)
  let τ : Kernel (B × C) D := η.comap Prod.snd measurable_snd
  have hF : StronglyMeasurable (fun z : B × C => ∫ d, f ((a,z.1),(z.2,d)) ∂η z.2) :=
    hmeas.stronglyMeasurable.integral_kernel_prod_right' (κ := τ)
  have hbound (z : B × C) : |∫ d, f ((a,z.1),(z.2,d)) ∂η z.2| ≤ L := by
    have hb : ∀ᵐ d ∂η z.2, ‖f ((a,z.1),(z.2,d))‖ ≤ L :=
      Eventually.of_forall fun d => hL ((a,z.1),(z.2,d))
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb
  have hFint : Integrable (fun z : B × C => ∫ d, f ((a,z.1),(z.2,d)) ∂η z.2) ((κ a).prod ν) :=
    (integrable_const L).mono' hF.aestronglyMeasurable (Eventually.of_forall hbound)
  calc
    _ = ∫ b, ∫ c, ∫ d, f ((a,b),(c,d)) ∂η c ∂ν ∂κ a := by
      apply integral_congr_ae (Eventually.of_forall fun b => ?_)
      have hi' : Integrable (fun v : C × D => f ((a,b),v)) (ν ⊗ₘ η) :=
        (integrable_const L).mono' (hf.comp (measurable_const.prodMk
          measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun v => hL ((a,b),v))
      exact Measure.integral_compProd hi'
    _ = ∫ c, ∫ b, ∫ d, f ((a,b),(c,d)) ∂η c ∂κ a ∂ν := integral_integral_swap hFint
    _ = _ := by
      apply integral_congr_ae (Eventually.of_forall fun c => ?_)
      exact (integral_prod _ (hsec a c)).symm

end PathLaws.StationaryOCY
